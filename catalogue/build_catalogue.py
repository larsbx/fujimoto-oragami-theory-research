"""Generate twist-works.json: one row per work in Fujimoto, Twist Origami I.
Only classifications and book page references; no text from the book."""
import json
from pathlib import Path

FINISH = {1: "windmill", 2: "petals", 3: "thorns", 4: "scissors", 5: "hemp-leaf",
          6: "water-wheel", 7: "manji", 8: "centre-split", 9: "centre-split-hemp-leaf",
          10: "large-thorns", 11: "mixed"}
STD = [1, 2, 3, 4, 5, 6, 8, 9, 10, 11]          # the ten-finish sequence the book reuses
DOUBLE = {59, 60, 62, 64, 65, 69, 70, 77, 78}  # double-fold examples listed on p. 22


def unit(n, r, offset):
    return {"n": n, "r": r, "offset": offset}


def row(family, no, page, base, finish=None, name=None, *, n_inferred=False,
        modifiers=(), assembly="single", inferred=(), notes=(), shown=True, cls="I"):
    mods = sorted(set(modifiers) | ({"double"} if family.startswith(("A", "B")) and isinstance(no, int) and no in DOUBLE else set()))
    return {"key": f"{family}:{no}", "no": no, "family": family, "class": cls, "page": page,
            "name": name, "unit": base, "finish": FINISH.get(finish), "finish_no": finish,
            "modifiers": mods, "assembly": assembly, "shown": shown,
            "inferred": sorted(set(inferred) | ({"unit.n"} if n_inferred else set())),
            "notes": list(notes)}


def series(family, nos, page, base, finishes, names=None, **kw):
    names = names or {}
    return [row(family, no, page, base, f, names.get(no), **kw) for no, f in zip(nos, finishes)]


H = 6
works = [
    # I.A — regular hexagon, by inner-polygon ratio r = OB:OA
    *series("A.1/2", range(1, 12), 6, unit(H, "1/2", False), range(1, 12),
            {1: "Windmill", 2: "Petals", 3: "Thorns", 4: "Scissors", 5: "Hemp leaf",
             6: "Water wheel", 7: "Manji", 8: "Centre split", 9: "Centre-split hemp leaf",
             10: "Centre split, large thorns", 11: "Mixed"}),
    *[row("A.1/2", no, 8, unit(H, "1/2", False), shown=False, notes=["listed as 'others', not drawn"])
      for no in range(12, 16)],
    row("A.1/2", "4-1", 7, unit(H, "1/2", False), 4, "Thinning-out", modifiers=["thinning"], shown=False),
    row("A.1/3", 16, 9, unit(H, "1/3", False), name="1/3 base"),
    *series("A.1/3", range(17, 23), 9, unit(H, "1/3", False), range(1, 7), {17: "Narcissus"}),
    *series("A.1/3-star", range(23, 27), 10, unit(H, "1/3", False), [8, 9, 10, 11],
            modifiers=["inside-fold"], inferred=["unit"], notes=["star variant of the 1/3 unit"]),
    *series("A.1/3-star", range(27, 37), 10, unit(H, "1/3", False), STD,
            inferred=["unit"], notes=["No. 36 = No. 26 folded outside"]),
    row("A.1/3-star", 37, 10, unit(H, "1/3", False), inferred=["unit"], shown=False,
        notes=["shown only in another publication"]),
    row("A.1/2-offset", 38, 11, unit(H, "1/2", True), name="Snow flower"),
    *series("A.3/8-offset", range(39, 49), 12, unit(H, "3/8", True), STD,
            {39: "Omodaka", 45: "Centre-split omodaka"}),
    row("A.1/4", 49, 13, unit(H, "1/4", False), name="1/4 base"),
    *series("A.1/4", range(50, 58), 13, unit(H, "1/4", False), [1, 2, 3, 4, 5, 6, 8, 9],
            {50: "Handle"}),
    row("A.1/4-offset", 58, 14, unit(H, "1/4", True), name="Tea table"),
    row("A.1/4-offset", 59, 14, unit(H, "1/4", True), name="Chrysanthemum"),
    *series("A.1/4-offset", range(60, 68), 17, unit(H, "1/4", True), [1, 2, 3, 4, 5, 6, 8, 9],
            {60: "Dahlia"}, notes=["number reused on p. 19 (B family)"]),
    # I.B — other polygons, 1/4 offset; each k-th work mirrors No. 58/59/60
    row("B.1/4-offset", 61, 19, unit(3, "1/4", True), name="Triangle tea table", notes=["as No. 58"]),
    row("B.1/4-offset", 62, 19, unit(3, "1/4", True), name="Triangle chrysanthemum", notes=["as No. 59"]),
    row("B.1/4-offset", 63, 19, unit(4, "1/4", True), notes=["as No. 58"]),
    row("B.1/4-offset", 64, 19, unit(4, "1/4", True), notes=["as No. 59"]),
    row("B.1/4-offset", 65, 19, unit(4, "1/4", True), 2, notes=["as No. 60, includes finish 2"]),
    row("B.1/4-offset", 66, 19, unit(4, "1/4", True), 1),
    row("B.1/4-offset", 67, 19, unit(4, "1/4", True), 6),
    row("B.1/4-offset", 68, 20, unit(5, "1/4", True), name="Star coaster", notes=["as No. 58"]),
    row("B.1/4-offset", 69, 20, unit(5, "1/4", True), notes=["as No. 59"]),
    row("B.1/4-offset", 70, 20, unit(5, "1/4", True), 3, notes=["as No. 60, includes finish 3"]),
    *series("B.1/4-offset", range(71, 76), 20, unit(5, "1/4", True), [1, 2, 4, 5, 6]),
    row("B.1/4-offset", 76, 21, unit(7, "1/4", True)),
    row("B.1/4-offset", 77, 21, unit(7, "1/4", True)),
    row("B.1/4-offset", 78, 21, unit(7, "1/4", True), 6),
    *[row("B.1/4-offset", 79 + i, 21, unit(8 + i // 3, "1/4", True), n_inferred=True, shown=False,
          notes=["three kinds per polygon up to n = 11; split by n inferred"]) for i in range(12)],
    # I.C — one model carried across n (p. 22)
    *[row("C.handle", 91 + i, 22, unit(n, "1/2", True), name="Handle",
          inferred=["unit.r", "unit.offset"], notes=["base read as [1/2] offset; No. 50 is 1/4"])
      for i, n in enumerate([3, 4, 5, 7, 8, 9, 10])],
    *[row("C.snow-flower", 98 + i, 22, unit(n, "1/2", True), name="Snow flower")
      for i, n in enumerate([4, 5, 7, 8, 9, 10, 11])],
    *[row("C.lotus", 105 + i, 22 if i else 18, unit(n, "3/8", True), name="Lotus", modifiers=["3d-bowl"],
          notes=["n list as printed: 6,5,7,...,11; No. 105 photo is a heptagon"] if i == 0 else [])
      for i, n in enumerate([6, 5, 7, 8, 9, 10, 11])],
    row("C.three-leaf", 112, 47, None, name="Three-leaf", inferred=["unit"]),
    # I.D — recursive units
    row("D.recursive", "great-flower", 17, unit(H, "1/4 of 1/2", True), name="Great flower"),
    row("D.recursive", "5-2", 17, unit(H, "1/2", False), 5, "Triple petals", modifiers=["standing"]),
    # II — two-colour
    *[row("II.two-colour", f"E{k}", [23, 26], None, cls="II", modifiers=["two-colour"])
      for k in range(1, 12)],
    # IV — multi-unit
    *[row("IV.tessellation", f"C{k}", 33, None, cls="IV", assembly="tessellation") for k in range(1, 7)],
    row("IV.chain", "chain", 34, None, cls="IV", assembly="chain", modifiers=["alternating-chirality"]),
    row("IV.clover", "clover", 37, None, cls="IV", assembly="tessellation"),
    row("IV.carpet", "carpet", 38, None, cls="IV", assembly="tessellation"),
    # III — figurative / functional; V — 3D
    row("III.stem", "stem", 16, unit(H, "1/4", True), cls="III", assembly="stemmed"),
    row("III.maple", "maple-leaf", 27, None, cls="III"),
    row("III.coaster", "coaster", 29, None, cls="III"),
    row("III.gear", "chrysanthemum-gear", 31, unit(None, "1/2", True), cls="III",
        notes=["distinct from No. 59 Chrysanthemum"]),
    row("V.dancer", "dancer", 35, None, cls="V", assembly="solid"),
    row("V.boxes", "boxes-polyhedra", 57, None, cls="V", assembly="solid", modifiers=["twist-closure"]),
]

TRENDS = {  # remarks on how features change with n (page, n -> observation)
    "rim_protrusion_deg": {"page": 20, "data": {"4": 45, "5": 18, "6": 0}, "sign_for_n_ge_7": "inside"},
    "gear_teeth": {"page": 32, "data": {"5": "inside", "6": "on-edge", "7": "outside"}},
}

out = {"source": "Fujimoto, Twist Origami I (page numbers = book pages)",
       "finishes": FINISH, "trends": TRENDS, "works": works}
Path(__file__).with_name("twist-works.json").write_text(json.dumps(out, ensure_ascii=False, indent=1) + "\n")
print(len(works), "works")
