module

public import FujimotoOrigami.CalibrationProfiles
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Induction

/-! A finite, exact search semantics for the v2 calibration selector. Words
are chronological; the state carries the paid index (not the word length).
The profile and width hypothesis is fixed throughout one search. -/
@[expose] public section
namespace Fujimoto.Calibration.Search

inductive TargetKind
  | actualFraction | nominalDistance
  deriving DecidableEq, Repr

structure Settings where
  target : ℚ
  kind : TargetKind
  nominalLength : ℚ
  lengthLo : ℚ
  lengthHi : ℚ
  tolerance : ℚ
  halfProfile : List ℚ
  divisionProfile : List ℚ
  countBudget : ℕ
  paperBudget : ℕ
  divisionCost : ℕ
  halfCost : ℕ
  deriving Repr

def Settings.Valid (s : Settings) : Prop :=
  0 ≤ s.target ∧ s.target ≤ 1 ∧ 0 < s.lengthLo ∧ s.lengthLo ≤ s.nominalLength ∧
  s.nominalLength ≤ s.lengthHi ∧ 0 ≤ s.tolerance ∧ s.countBudget ≤ 8 ∧
  s.paperBudget ≤ 24 ∧ 1 ≤ s.divisionCost ∧ s.divisionCost ≤ 24 ∧
  1 ≤ s.halfCost ∧ s.halfCost ≤ 24 ∧
  s.halfProfile.length = s.countBudget ∧ s.divisionProfile.length = s.countBudget ∧
  (s.halfProfile.all fun e => decide (0 ≤ e)) = true ∧
  (s.divisionProfile.all fun e => decide (0 ≤ e)) = true

instance (s : Settings) : Decidable s.Valid := by unfold Settings.Valid; infer_instance

def Settings.residual (s : Settings) (n : ℕ) : Op → ℚ
  | .half => s.halfProfile.getD n 0
  | .near | .far => s.divisionProfile.getD n 0
  | .flip => 0

def Settings.mmStep (s : Settings) (n : ℕ) (op : Op) : Profile.Step ℚ :=
  ⟨op, s.residual n op⟩

def Settings.normStep (s : Settings) (n : ℕ) (op : Op) : Profile.Step ℚ :=
  ⟨op, s.residual n op / s.lengthLo⟩

def Settings.steps (s : Settings) : ℕ → List Op → List (Profile.Step ℚ)
  | _, [] => []
  | n, op :: w => s.mmStep n op :: s.steps (n + op.charge 1 1) w

theorem normalized_steps_cons (s : Settings) (n : ℕ) (a : Op) (w : List Op) :
    Profile.normalize s.lengthLo (s.steps n (a :: w)) =
      s.normStep n a :: Profile.normalize s.lengthLo (s.steps (n + a.charge 1 1) w) := rfl

structure State where
  ideal : ℚ
  box : Interval ℚ
  paid : ℕ
  paper : ℕ
  deriving DecidableEq, Repr

def State.initial : State := ⟨1, ⟨1, 1⟩, 0, 0⟩

def State.Valid (s : Settings) (x : State) : Prop :=
  x.box.Valid ∧ x.box.Contains x.ideal ∧ x.paid ≤ s.countBudget ∧ x.paper ≤ s.paperBudget

instance (s : Settings) (x : State) : Decidable (x.Valid s) := by
  unfold State.Valid Interval.Contains
  infer_instance

def State.raw (s : Settings) (x : State) (op : Op) : State :=
  ⟨op.eval x.ideal, (s.normStep x.paid op).advance x.box,
    x.paid + op.charge 1 1, x.paper + op.charge s.divisionCost s.halfCost⟩

def advance (s : Settings) (x : State) (op : Op) : Option State :=
  let y := x.raw s op
  if x.Valid s ∧ (s.normStep x.paid op).Valid ∧ y.Valid s then some y else none

def run (s : Settings) : State → List Op → Option State
  | x, [] => some x
  | x, op :: w => (advance s x op).bind fun y => run s y w

theorem initial_valid (s : Settings) : State.initial.Valid s := by
  simp [State.initial, State.Valid, Interval.Valid, Interval.Contains]

theorem advance_spec {s : Settings} {x y : State} {op : Op}
    (h : advance s x op = some y) :
    x.Valid s ∧ (s.normStep x.paid op).Valid ∧ y.Valid s ∧ y = x.raw s op := by
  simp only [advance] at h
  split_ifs at h with hv
  obtain rfl := Option.some.inj h
  exact ⟨hv.1, hv.2.1, hv.2.2, rfl⟩

theorem advance_paid_index {s : Settings} {x y : State} {op : Op}
    (h : advance s x op = some y) (hp : op ≠ .flip) : x.paid < s.countBudget := by
  obtain ⟨_, _, hy, rfl⟩ := advance_spec h
  have hc := hy.2.2.1
  cases op <;> simp_all [State.raw, Op.charge]

theorem advance_paid {s : Settings} {x y : State} {op : Op}
    (h : advance s x op = some y) (hop : op ≠ .flip) : y.paid = x.paid + 1 := by
  rw [(advance_spec h).2.2.2]
  cases op <;> simp_all [State.raw, Op.charge]

theorem run_singleton (s : Settings) (x : State) (op : Op) :
    run s x [op] = advance s x op := by
  cases ha : advance s x op <;> simp [run, ha]

theorem run_append (s : Settings) (x : State) (u v : List Op) :
    run s x (u ++ v) = (run s x u).bind fun y => run s y v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, run]
    cases advance s x a <;> simp [ih]

theorem run_valid {s : Settings} {x y : State} {w : List Op}
    (hx : x.Valid s) (h : run s x w = some y) : y.Valid s := by
  induction w generalizing x with
  | nil =>
    obtain rfl := Option.some.inj h
    exact hx
  | cons a w ih =>
    cases ha : advance s x a with
    | none => simp [run, ha] at h
    | some z => exact ih (advance_spec ha).2.2.1 (by simpa [run, ha] using h)

/-- The state key is continuation-complete: neither legality, allowance selection,
nor future state depends on the history by which the state was reached. -/
theorem continuation {s : Settings} {u v w : List Op} {x : State}
    (hu : run s State.initial u = some x) (hv : run s State.initial v = some x) :
    run s State.initial (u ++ w) = run s State.initial (v ++ w) := by
  simp [run_append, hu, hv]

def State.mirror (x : State) : State :=
  ⟨1 - x.ideal, ⟨1 - x.box.hi, 1 - x.box.lo⟩, x.paid, x.paper⟩

theorem mirror_valid {s : Settings} {x : State} (h : x.Valid s) : x.mirror.Valid s := by
  rcases h with ⟨⟨h₁,h₂,h₃⟩, ⟨h₄,h₅⟩, h₆,h₇⟩
  exact ⟨⟨by dsimp [State.mirror]; linarith, by dsimp [State.mirror]; linarith,
      by dsimp [State.mirror]; linarith⟩,
    ⟨by dsimp [State.mirror]; linarith, by dsimp [State.mirror]; linarith⟩, h₆,h₇⟩

theorem raw_flip (s : Settings) (x : State) : x.raw s .flip = x.mirror := by
  simp [State.raw, State.mirror, Settings.normStep, Profile.Step.advance, Interval.step,
    Op.eval, Op.charge]

theorem mirror_involution (x : State) : x.mirror.mirror = x := by
  rcases x with ⟨x, ⟨a,b⟩, n,c⟩
  simp [State.mirror]

theorem advance_flip {s : Settings} {x : State} (h : x.Valid s) :
    advance s x .flip = some x.mirror := by
  have hv : (s.normStep x.paid .flip).Valid := by
    simp [Settings.normStep, Settings.residual, Profile.Step.Valid]
  simp [advance, raw_flip, h, hv, mirror_valid h]

theorem run_flip_pair {s : Settings} {x : State} (h : x.Valid s) :
    run s x [.flip, .flip] = some x := by
  simp [run, advance_flip h, advance_flip (mirror_valid h), mirror_involution]

theorem cancel_flip_pair {s : Settings} {x : State} (hx : x.Valid s) (u v : List Op) :
    run s x (u ++ [.flip, .flip] ++ v) = run s x (u ++ v) := by
  simp only [List.append_assoc, run_append]
  cases h : run s x u with
  | none => rfl
  | some y =>
    have hy := run_valid hx h
    simp [run_flip_pair hy]

theorem checked_input_valid {p : List (Profile.Step ℚ)} {I J : Interval ℚ}
    (h : Profile.checked p I = some J) : I.Valid := by
  cases p with
  | nil =>
    simp only [Profile.checked] at h
    split_ifs at h with hv
    exact hv
  | cons a p =>
    simp only [Profile.checked] at h
    split_ifs at h with hv
    exact hv.1

/-- Bind a search word to the original checked profile, ideal source grammar,
and both charges. This also checks the final and every intermediate interval. -/
theorem run_spec {s : Settings} {x y : State} {w : List Op}
    (hx : x.Valid s) (h : run s x w = some y) :
    y.Valid s ∧ y.ideal = evalProgram w x.ideal ∧
    y.paid = x.paid + programCharge 1 1 w ∧
    y.paper = x.paper + programCharge s.divisionCost s.halfCost w ∧
    Profile.checked (Profile.normalize s.lengthLo (s.steps x.paid w)) x.box = some y.box := by
  induction w generalizing x with
  | nil =>
    have he : x = y := Option.some.inj h
    subst y
    simp [evalProgram, programCharge, Settings.steps, Profile.normalize, Profile.checked,
      hx.1, hx]
  | cons a w ih =>
    cases ha : advance s x a with
    | none => simp [run, ha] at h
    | some z =>
      obtain ⟨_, hstep, hz, rfl⟩ := advance_spec ha
      have hr : run s (x.raw s a) w = some y := by simpa [run, ha] using h
      obtain ⟨hy, hi, hn, hp, hc⟩ := ih hz hr
      refine ⟨hy, hi, ?_, ?_, ?_⟩
      · simpa [State.raw, programCharge, Nat.add_assoc] using hn
      · simpa [State.raw, programCharge, Nat.add_assoc] using hp
      · rw [normalized_steps_cons, Profile.checked, if_pos ⟨hx.1, hstep⟩]
        exact hc

/-- The converse has no additional legality restriction: if the original
checked profile succeeds and the two final charges fit, every running prefix
is legal. Nonnegative residuals ensure inclusion of the ideal mark. -/
theorem run_of_checked {s : Settings} {x : State} {w : List Op} {J : Interval ℚ}
    (hx : x.Valid s)
    (hc : Profile.checked (Profile.normalize s.lengthLo (s.steps x.paid w)) x.box = some J)
    (hn : x.paid + programCharge 1 1 w ≤ s.countBudget)
    (hp : x.paper + programCharge s.divisionCost s.halfCost w ≤ s.paperBudget) :
    ∃ y, run s x w = some y ∧ y.box = J := by
  induction w generalizing x with
  | nil =>
    refine ⟨x, rfl, ?_⟩
    simpa [Settings.steps, Profile.normalize, Profile.checked, hx.1] using hc
  | cons a w ih =>
    let z := x.raw s a
    rw [normalized_steps_cons, Profile.checked] at hc
    split_ifs at hc with hprefix
    have htail : Profile.checked (Profile.normalize s.lengthLo (s.steps z.paid w)) z.box = some J := hc
    have hbox : z.box.Valid := checked_input_valid htail
    have herr : 0 ≤ (s.normStep x.paid a).error := hprefix.2.1
    have hcontains : z.box.Contains z.ideal := by
      change (x.box.step a (s.normStep x.paid a).error
        (s.normStep x.paid a).error).Contains (a.eval x.ideal)
      apply Interval.step_contains hx.1 hx.2.1
      cases a <;> simp [Op.allowance, herr]
    have hpaid : z.paid + programCharge 1 1 w ≤ s.countBudget := by
      simpa [z, State.raw, programCharge, Nat.add_assoc] using hn
    have hpaper : z.paper + programCharge s.divisionCost s.halfCost w ≤ s.paperBudget := by
      simpa [z, State.raw, programCharge, Nat.add_assoc] using hp
    have hz : z.Valid s := ⟨hbox, hcontains, by omega, by omega⟩
    have ha : advance s x a = some z := by
      unfold advance
      exact if_pos ⟨hx, hprefix.2, hz⟩
    obtain ⟨y, hy, hj⟩ := ih hz htail hpaid hpaper
    exact ⟨y, by simpa [run, ha] using hy, hj⟩

/-- The state comparison key includes every value on which a continuation or
objective can depend. Its ordering is only for duplicate detection. -/
def State.key (x : State) : List ℚ :=
  [x.paid, x.paper, x.ideal, x.box.lo, x.box.hi]

theorem state_key_injective : Function.Injective State.key := by
  rintro ⟨v,⟨a,b⟩,n,p⟩ ⟨v',⟨a',b'⟩,n',p'⟩ h
  simp [State.key] at h
  obtain ⟨hn,hp,hv,ha,hb⟩ := h
  simp_all

/-- ASCII order of the Python op strings: far, flip, half, near. The length
prefix implements shortest-first; the tail is ordinary lexicographic order. -/
def digit : Op → ℚ
  | .far => 0
  | .flip => 1
  | .half => 2
  | .near => 3

def wordKey (w : List Op) : List ℚ := (w.length : ℚ) :: w.map digit

theorem digit_injective : Function.Injective digit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num [digit] at h

theorem wordKey_injective : Function.Injective wordKey := by
  intro u v h
  exact List.map_injective_iff.mpr digit_injective (List.cons.inj h).2

theorem lex_cons_lt {a b : ℚ} {u v : List ℚ} :
    a :: u < b :: v ↔ a < b ∨ (a = b ∧ u < v) := by
  change List.Lex (· < ·) (a :: u) (b :: v) ↔ _
  constructor
  · intro h
    cases h with
    | rel h => exact Or.inl h
    | cons h => exact Or.inr ⟨rfl, h⟩
  · rintro (h | ⟨rfl,h⟩)
    · exact .rel h
    · exact .cons h

theorem lex_append_same {u v : List ℚ} (h : u < v) (hlen : u.length = v.length)
    (suffix : List ℚ) : u ++ suffix < v ++ suffix := by
  change List.Lex (· < ·) u v at h
  induction h with
  | nil => simp at hlen
  | rel h => exact List.Lex.rel h
  | cons h ih => exact List.Lex.cons (ih (by simpa using hlen))

theorem wordKey_append_le {u v : List Op} (h : wordKey u ≤ wordKey v)
    (suffix : List Op) : wordKey (u ++ suffix) ≤ wordKey (v ++ suffix) := by
  rcases lt_or_eq_of_le h with h | h
  · unfold wordKey at h ⊢
    rcases lex_cons_lt.mp h with hlt | ⟨he, hlt⟩
    · apply le_of_lt
      apply lex_cons_lt.mpr
      left
      simpa [List.length_append, Nat.cast_add] using add_lt_add_right hlt (suffix.length : ℚ)
    · apply le_of_lt
      apply lex_cons_lt.mpr
      right
      have hn : u.length = v.length := by exact_mod_cast he
      refine ⟨by simp [List.length_append, hn], ?_⟩
      simpa [List.map_append] using lex_append_same hlt (by simp [hn]) (suffix.map digit)
  · rw [wordKey_injective h]

theorem shorter_word_lt {u v : List Op} (h : u.length < v.length) : wordKey u < wordKey v := by
  apply lex_cons_lt.mpr
  exact Or.inl (by exact_mod_cast h)

/-- A normalized witness uses at most one free flip in each gap between paid
operations, including both ends. Positive paid depth bounds its word length. -/
theorem normalized_length (w : List Op)
    (h : ∀ u v, w ≠ u ++ [.flip, .flip] ++ v) :
    w.length ≤ 2 * programCharge 1 1 w + 1 := by
  induction w using List.twoStepInduction with
  | nil => simp [programCharge]
  | singleton a => cases a <;> simp [programCharge, Op.charge]
  | cons_cons a b w ih₁ ih₂ =>
    have htail : ∀ u v, b :: w ≠ u ++ [.flip, .flip] ++ v := by
      intro u v he
      exact h (a :: u) v (by simpa using congrArg (List.cons a) he)
    have hrest : ∀ u v, w ≠ u ++ [.flip, .flip] ++ v := by
      intro u v he
      exact h (a :: b :: u) v (by simpa using congrArg (List.cons a ∘ List.cons b) he)
    have ht := ih₁ hrest
    have hb := ih₂ b htail
    cases a <;> cases b <;> simp [programCharge, Op.charge] at * <;> try omega
    exact (h [] w rfl).elim

/-- Every normalized word with positive paid depth has a last paid operation,
followed by at most one free read-end change. -/
theorem last_paid_form (w : List Op) (hn : 0 < programCharge 1 1 w)
    (h : ∀ u v, w ≠ u ++ [.flip, .flip] ++ v) :
    ∃ u op tail, op ≠ .flip ∧ (tail = [] ∨ tail = [.flip]) ∧ w = u ++ [op] ++ tail := by
  induction w using List.reverseRecOn with
  | nil => simp [programCharge] at hn
  | append_singleton w op ih =>
    by_cases hop : op = .flip
    · subst op
      induction w using List.reverseRecOn with
      | nil => simp [programCharge, Op.charge] at hn
      | append_singleton u a ih' =>
        have ha : a ≠ .flip := by
          intro he
          subst a
          exact h u [] (by simp [List.append_assoc])
        exact ⟨u,a,[.flip],ha,Or.inr rfl,rfl⟩
    · exact ⟨w,op,[],hop,Or.inl rfl,by simp⟩

theorem residual_nonneg {s : Settings} (h : s.Valid) (n : ℕ) (op : Op) :
    0 ≤ s.residual n op := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hh,hd⟩ := h
  have aux (xs : List ℚ) (hx : (xs.all fun e => decide (0 ≤ e)) = true) :
      0 ≤ xs.getD n 0 := by
    unfold List.getD
    cases he : xs[n]? with
    | none => simp
    | some e => exact of_decide_eq_true (List.all_eq_true.mp hx e (List.mem_of_getElem? he))
  cases op with
  | half => exact aux s.halfProfile hh
  | near | far => exact aux s.divisionProfile hd
  | flip => exact le_rfl

theorem steps_nonnegative {s : Settings} (h : s.Valid) (n : ℕ) (w : List Op) :
    ∀ a ∈ (s.steps n w).map Profile.Step.toReal, 0 ≤ a.error := by
  induction w generalizing n with
  | nil => simp [Settings.steps]
  | cons op w ih =>
    intro a ha
    simp only [Settings.steps, List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · change (0 : ℝ) ≤ (s.residual n op : ℝ)
      exact_mod_cast residual_nonneg h n op
    · exact ih _ a ha

end Fujimoto.Calibration.Search
end
