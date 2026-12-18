"""Soundness tests for mamba_zonotope: every sampled point (shared ε, private η, any |e| < eps state
error) must lie inside the zonotope enclosure. NumPy only."""
import unittest

import numpy as np

from mamba_zonotope import curv_silu, curv_softplus, sigmoid, PointOps, Z, ZOps, certify, forward, forward_twopass, layer, margin_lower, rival_q

CFG = dict(num_hidden_layers=3, intermediate_size=8, state_size=4, time_step_rank=2, layer_norm_epsilon=1e-5)


def tiny_model(seed, d=6, V=12):
    g = np.random.default_rng(seed)
    DI, DS, R, K = CFG["intermediate_size"], CFG["state_size"], CFG["time_step_rank"], 4
    n = lambda *s, sc=1.0: g.normal(0, sc, s)
    W = {"backbone.embeddings.weight": n(V, d), "backbone.norm_f.weight": 1 + 0.1 * n(d)}
    for l in range(CFG["num_hidden_layers"]):
        p = f"backbone.layers.{l}."
        W |= {p + "norm.weight": 1 + 0.1 * n(d),
              p + "mixer.in_proj.weight": n(2 * DI, d, sc=d ** -0.5),
              p + "mixer.conv1d.weight": n(DI, 1, K, sc=0.5), p + "mixer.conv1d.bias": n(DI, sc=0.1),
              p + "mixer.x_proj.weight": n(R + 2 * DS, DI, sc=DI ** -0.5),
              p + "mixer.dt_proj.weight": n(DI, R, sc=R ** -0.5), p + "mixer.dt_proj.bias": np.log(np.expm1(g.uniform(0.01, 0.3, DI))),
              p + "mixer.A_log": np.log(g.uniform(0.5, 16, (DI, DS))), p + "mixer.D": n(DI),
              p + "mixer.out_proj.weight": n(d, DI, sc=DI ** -0.5)}
    return W


def random_z(g, shape, m, scale=0.1):
    return Z(g.normal(0, 1, shape), g.normal(0, scale / max(m, 1), shape + (m,)), np.abs(g.normal(0, scale / 4, shape)))


def sample(g, zs, m):
    """One point per zonotope, sharing ε across them; private η independent."""
    e = g.uniform(-1, 1, m)
    e = np.where(g.random(m) < 0.5, np.sign(e), e)  # push to vertices half the time
    return [z.c + z.G @ e[:z.m] + z.r * g.choice([-1.0, 1.0], z.r.shape) * g.uniform(0.5, 1, z.r.shape) for z in zs]


class Enclosure(unittest.TestCase):
    def assertInside(self, z, x, msg=""):
        slack = 1e-12 * (1 + np.abs(z.c))
        excess = np.abs(x - z.c) - (z.rad + slack)
        self.assertLessEqual(excess.max(), 0, f"{msg}: point outside enclosure by {excess.max():.3e}")

    def check_op(self, name, zop, pop, shapes, m=5, trials=200, seed=0, scale=0.3):
        g = np.random.default_rng(seed)
        for _ in range(20):
            zs = [random_z(g, s, m, scale) for s in shapes]
            out = zop(*zs)
            for _ in range(trials // 20):
                self.assertInside(out, pop(*sample(g, zs, m)), name)


class Primitives(Enclosure):
    def test_linear(self):
        W, b = np.random.default_rng(1).normal(size=(4, 3)), np.random.default_rng(2).normal(size=4)
        self.check_op("linear", lambda z: ZOps(0).linear(z, W, b), lambda x: x @ W.T + b, [(2, 3)])

    def test_linear_lift(self):
        W = np.random.default_rng(1).normal(size=(4, 3))
        self.check_op("lift", lambda z: ZOps(0).linear_lift(z, W), lambda x: x @ W.T, [(2, 3)])

    def test_lift(self):
        self.check_op("lift", ZOps(0).lift, lambda x: x, [(2, 3)])

    def test_conv(self):
        k, b = np.random.default_rng(3).normal(size=(3, 4)), np.ones(3)
        self.check_op("conv", lambda z: ZOps(0).conv(z, k, b), lambda x: PointOps.conv(x, k, b), [(5, 3)])

    def test_mul_broadcast(self):
        self.check_op("mul", ZOps(0).mul, np.multiply, [(2, 3), (2, 1)], scale=1.0)

    def test_nonlinear(self):
        ops, pts = ZOps(0), PointOps(None)
        for name in ("silu", "softplus"):
            self.check_op(name, getattr(ops, name), getattr(pts, name), [(3, 4)], scale=3.0)

    def test_silu_in_negative_curvature_region(self):
        """Centres in |x| > 2.4 where silu'' < 0, wide private radius, points at the vertices."""
        c = np.array([3.0, 4.0, -4.5, 5.0])
        out = ZOps(0).silu(Z(c, np.zeros((4, 0)), np.full(4, 1.5)))
        for sgn in (-1.0, 1.0):
            self.assertInside(out, PointOps.silu(c + sgn * 1.5), "silu, negative curvature")

    def test_curvature_intervals_enclose_dense_samples(self):
        g = np.random.default_rng(13)
        for _ in range(2000):
            c, w = g.normal(0, 6), abs(g.normal(0, 1)) * g.choice([1e-3, 0.1, 1, 5])
            xs = np.linspace(c - w, c + w, 2001)
            bell = sigmoid(xs) * sigmoid(-xs)
            for curv, true in ((curv_silu, bell * (2 - xs * np.tanh(xs / 2))), (curv_softplus, bell)):
                lo, hi = curv(np.array(c - w), np.array(c + w))
                self.assertLessEqual(lo, true.min())
                self.assertGreaterEqual(hi, true.max())

    def test_rmsnorm(self):
        w = np.array([1.0, -2.0, 0.5, 3.0])
        self.check_op("rmsnorm", lambda z: ZOps(0).rmsnorm(z, w, 1e-5),
                      lambda x: PointOps.rmsnorm(x, w, 1e-5), [(3, 4)], scale=2.0)


class Scan(Enclosure):
    def test_ssm_any_bounded_state_error(self):
        g = np.random.default_rng(5)
        T, DI, DS, m = 4, 3, 2, 6
        A = -g.uniform(0.5, 8, (DI, DS))
        Dv = g.normal(size=DI)
        for eps in (2.0 ** -3, 2.0 ** -8):
            for _ in range(10):
                delta = Z(g.uniform(0.05, 0.5, (T, DI)), g.normal(0, 0.02, (T, DI, m)), np.full((T, DI), 0.01))
                v, u = random_z(g, (T, DI), m, 0.5), random_z(g, (T, DI), m, 0.5)
                B, C = random_z(g, (T, DS), m, 0.5), random_z(g, (T, DS), m, 0.5)
                zs = [delta, v, B, C, u]
                out = ZOps(eps).ssm(delta, v, B, C, A, Dv, u)
                for _ in range(30):
                    pt = PointOps(lambda pre: pre + g.uniform(-eps, eps, pre.shape) * g.choice([0.999, 1], pre.shape))
                    dl, vv, BB, CC, uu = sample(g, zs, m)
                    self.assertInside(out, pt.ssm(dl, vv, BB, CC, A, Dv, uu), f"ssm eps={eps}")


    def vertex_check(self, eps, delta, v, B, C, A, trials=300, seed=6):
        """Points at vertices: every private η = ±1 and every state error = ±eps·(1 − 2^-30)."""
        g = np.random.default_rng(seed)
        u = Z.const(np.zeros(delta.c.shape))
        out = ZOps(eps).ssm(delta, v, B, C, A, np.zeros(A.shape[0]), u)
        pick = lambda z: z.c + z.r * g.choice([-1.0, 1.0], z.r.shape)
        for _ in range(trials):
            pt = PointOps(lambda pre: pre + eps * (1 - 2.0 ** -30) * g.choice([-1.0, 1.0], pre.shape))
            self.assertInside(out, pt.ssm(pick(delta), pick(v), pick(B), pick(C), A, np.zeros(A.shape[0]), u.c), "ssm vertex")

    def test_ssm_readout_radius_alone(self):
        g = np.random.default_rng(7)
        T, DI, DS = 3, 2, 3
        fixed = lambda s: Z.const(g.normal(0, 1, s))
        C = Z(g.normal(0, 1, (T, DS)), np.zeros((T, DS, 0)), np.full((T, DS), 0.3))
        self.vertex_check(2.0 ** -30, Z.const(g.uniform(0.1, 0.4, (T, DI))), fixed((T, DI)), fixed((T, DS)), C,
                          -g.uniform(1, 4, (DI, DS)))

    def test_ssm_step_size_times_state_error(self):
        g = np.random.default_rng(8)
        T, DI, DS = 4, 2, 2
        fixed = lambda s: Z.const(g.normal(0, 1, s))
        delta = Z(np.full((T, DI), 0.3), np.zeros((T, DI, 0)), np.full((T, DI), 0.25))
        self.vertex_check(0.5, delta, Z.const(np.zeros((T, DI))), Z.const(np.zeros((T, DS))), fixed((T, DS)),
                          -np.full((DI, DS), 6.0))

    def test_ssm_step_size_curvature(self):
        """Only Δ is uncertain and h_0 ≠ 0: at t = 1 the deviation is (exp(AδΔ) − 1)·dA·h_0, beyond linear."""
        g = np.random.default_rng(9)
        delta = Z(np.full((2, 2), 0.3), np.zeros((2, 2, 0)), np.full((2, 2), 0.25))
        self.vertex_check(2.0 ** -40, delta, Z.const(np.ones((2, 2))), Z.const(np.ones((2, 1))), Z.const(np.ones((2, 1))),
                          -np.full((2, 1), 6.0))

    def test_ssm_input_cross_term(self):
        """Only v and B are uncertain, one state dimension: the deviation includes δv·δB."""
        v = Z(np.ones((1, 2)), np.zeros((1, 2, 0)), np.full((1, 2), 0.5))
        B = Z(np.ones((1, 1)), np.zeros((1, 1, 0)), np.full((1, 1), 0.5))
        self.vertex_check(2.0 ** -40, Z.const(np.full((1, 2), 0.3)), v, B, Z.const(np.ones((1, 1))), -np.ones((2, 1)))


class Model(Enclosure):
    def run_model(self, seed, bits, chunk, samples=60):
        W, ids = tiny_model(seed), [1, 4, 7, 2]
        eps = 2.0 ** -bits
        z = forward_twopass(W, CFG, ids, eps, chunk)
        g = np.random.default_rng(seed + 100)
        q = rival_q(W, 3)
        lo, hi = margin_lower(q, z[-1]), -margin_lower(-q, z[-1])
        for i in range(samples):
            rnd = (lambda pre: np.floor(pre / eps) * eps) if i == 0 else (lambda pre: np.ceil(pre / eps) * eps) if i == 1 \
                else (lambda pre: pre + g.uniform(-eps, eps, pre.shape))
            x = forward(PointOps(rnd), W, CFG, ids)
            self.assertInside(z, x, f"model seed={seed} f={bits}")
            mg = q @ x[-1]
            self.assertTrue(np.all(mg >= lo - 1e-9) and np.all(mg <= hi + 1e-9), "margin bounds")

    def test_full_model_coarse_and_fine(self):
        for seed in (0, 1, 2):
            for bits, chunk in ((7, 5), (8, 3), (12, 1000), (20, 7)):
                self.run_model(seed, bits, chunk)

    def test_layer_with_private_input_only(self):
        """All input uncertainty private: first-order variation runs through the lifted local columns."""
        W, g = tiny_model(5), np.random.default_rng(11)
        c = W["backbone.embeddings.weight"][[2, 5, 7]]
        x = Z(c, np.zeros(c.shape + (0,)), np.full(c.shape, 0.05))
        out = layer(ZOps(2.0 ** -30), x, W, 1, CFG)
        for _ in range(200):
            pt = c + 0.05 * g.choice([-1.0, 1.0], c.shape)
            self.assertInside(out, layer(PointOps(lambda pre: pre), pt, W, 1, CFG), "layer, private input")

    def test_twopass_matches_one_pass(self):
        W, ids = tiny_model(4), [3, 1, 4, 1]
        eps = 2.0 ** -10
        one = forward(ZOps(eps), W, CFG, ids, start=Z.const)
        self.assertEqual(one.m, CFG["num_hidden_layers"] * len(ids) * CFG["intermediate_size"])
        for chunk in (1, 6, 10 ** 6):
            two = forward_twopass(W, CFG, ids, eps, chunk)
            np.testing.assert_allclose(two.c, one.c, rtol=0, atol=0)
            np.testing.assert_allclose(two.rad, one.rad, rtol=1e-6)

    def test_tight_xproj_lift_is_sound_and_consistent(self):
        cfg = dict(CFG, lift_xproj_input=True)
        W, ids = tiny_model(4), [3, 1, 4, 1]
        eps = 2.0 ** -10
        one = forward(ZOps(eps), W, cfg, ids, start=Z.const)
        two = forward_twopass(W, cfg, ids, eps, 5)
        np.testing.assert_allclose(two.rad, one.rad, rtol=1e-6)
        g = np.random.default_rng(12)
        for _ in range(40):
            x = forward(PointOps(lambda pre: pre + g.uniform(-eps, eps, pre.shape)), W, cfg, ids)
            self.assertInside(two, x, "tight x_proj lift")

    def test_centre_is_unrounded_forward(self):
        W, ids = tiny_model(7), [0, 5, 9]
        z = forward_twopass(W, CFG, ids, 2.0 ** -20, 4)
        x = forward(PointOps(lambda pre: pre), W, CFG, ids)
        np.testing.assert_allclose(z.c, x, rtol=1e-10, atol=1e-12)

    def test_accept_implies_no_sampled_flip_and_tightens(self):
        W, ids = tiny_model(3), [2, 6, 1, 8]
        nominal = forward(PointOps(lambda pre: pre), W, CFG, ids)[-1]
        target = int(np.argmax(W["backbone.embeddings.weight"] @ (W["backbone.norm_f.weight"] * nominal)))
        widths = []
        for bits in (8, 16, 24):
            res = certify(W, CFG, ids, target, bits, chunk=5)
            widths.append(res["worst_centre"] - res["worst_lower"])
            if res["accept"]:
                eps = 2.0 ** -bits
                g = np.random.default_rng(bits)
                for _ in range(30):
                    x = forward(PointOps(lambda pre: pre + g.uniform(-eps, eps, pre.shape)), W, CFG, ids)[-1]
                    self.assertGreater(np.delete(rival_q(W, target) @ x, target).min(), 0)
        self.assertTrue(certify(W, CFG, ids, target, 24, chunk=5)["accept"])
        self.assertGreater(widths[0], widths[1])
        self.assertGreater(widths[1], widths[2])


if __name__ == "__main__":
    unittest.main()
