module

public import FujimotoOrigami.CalibrationSearch
public import Mathlib.Data.List.Chain

/-! Proof-carrying finite calibration search. No trust in the producer's hash
table, objective pruning, indexing, or asserted state counts. The checked
certificate is an ordered catalogue of reachable states with exact successor
references, shortlex comparisons, and Pareto coverage. Leaf checks and seams
can be reduced in separate small kernel computations. -/
@[expose] public section
namespace Fujimoto.Calibration.Search

structure Witness where
  state : State
  word : List Op
  deriving DecidableEq, Repr

structure Objective where
  paper : ℕ
  paid : ℕ
  bias : ℚ
  residual : ℚ
  total : ℚ
  deriving DecidableEq, Repr

def targetBound (s : Settings) (I : Interval ℚ) : ℚ :=
  match s.kind with
  | .actualFraction => Profile.fractionBound s.lengthHi I s.target
  | .nominalDistance =>
    (Profile.distanceBox s.lengthLo s.lengthHi I).worst (s.target * s.nominalLength)

def objective (s : Settings) (x : State) : Objective :=
  ⟨x.paper, x.paid, targetBound s ⟨x.ideal, x.ideal⟩,
    Profile.fractionBound s.lengthHi x.box x.ideal, targetBound s x.box⟩

def Objective.Weak (a b : Objective) : Prop :=
  a.paper ≤ b.paper ∧ a.paid ≤ b.paid ∧ a.bias ≤ b.bias ∧
  a.residual ≤ b.residual ∧ a.total ≤ b.total
instance (a b : Objective) : Decidable (a.Weak b) := by unfold Objective.Weak; infer_instance

def Objective.Strict (a b : Objective) : Prop := a.Weak b ∧ a ≠ b
instance (a b : Objective) : Decidable (a.Strict b) := by unfold Objective.Strict; infer_instance

theorem weak_trans {a b c : Objective} (h : a.Weak b) (k : b.Weak c) : a.Weak c := by
  exact ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.1.trans k.2.2.1,
    h.2.2.2.1.trans k.2.2.2.1, h.2.2.2.2.trans k.2.2.2.2⟩

theorem weak_antisymm {a b : Objective} (h : a.Weak b) (k : b.Weak a) : a = b := by
  rcases a with ⟨p,n,i,r,t⟩
  rcases b with ⟨p',n',i',r',t'⟩
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
  rcases k with ⟨k₁,k₂,k₃,k₄,k₅⟩
  simp only [Objective.mk.injEq]
  exact ⟨le_antisymm h₁ k₁, le_antisymm h₂ k₂, le_antisymm h₃ k₃,
    le_antisymm h₄ k₄, le_antisymm h₅ k₅⟩

/-- The producer's selection rank (not the serialized objective tuple order). -/
def Objective.rankPrefix (a : Objective) : List ℚ :=
  [a.paper, a.paid, a.total, a.bias, a.residual]

def rank (s : Settings) (w : Witness) : List ℚ :=
  (objective s w.state).rankPrefix ++ wordKey w.word

theorem rankPrefix_injective : Function.Injective Objective.rankPrefix := by
  rintro ⟨p,n,b,r,t⟩ ⟨p',n',b',r',t'⟩ h
  simp [Objective.rankPrefix] at h
  obtain ⟨hp,hn,ht,hb,hr⟩ := h
  simp_all

theorem rankPrefix_weak {a b : Objective} (h : a.Weak b) :
    List.Forall₂ (· ≤ ·) a.rankPrefix b.rankPrefix := by
  exact .cons (by exact_mod_cast h.1) (.cons (by exact_mod_cast h.2.1)
    (.cons h.2.2.2.2 (.cons h.2.2.1 (.cons h.2.2.2.1 .nil))))

theorem lex_weak_append {u v : List ℚ} (h : List.Forall₂ (· ≤ ·) u v)
    (hne : u ≠ v) (a b : List ℚ) : u ++ a < v ++ b := by
  induction h with
  | nil => exact (hne rfl).elim
  | @cons x y xs ys hxy htail ih =>
    rcases lt_or_eq_of_le hxy with hlt | rfl
    · exact List.Lex.rel hlt
    · exact List.Lex.cons (ih (fun h => hne (congrArg (List.cons x) h)))

theorem lex_prefix_le (p : List ℚ) {u v : List ℚ} (h : u ≤ v) :
    p ++ u ≤ p ++ v := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact le_of_lt (List.Lex.append_left _ h p)
  · rfl

/-- Weak coverage suffices even for equal objective vectors, but in that case
the covering witness must also be no worse in the original shortlex order. -/
def Covers (s : Settings) (f w : Witness) : Prop :=
  (objective s f.state).Weak (objective s w.state) ∧
  (objective s f.state = objective s w.state → wordKey f.word ≤ wordKey w.word)
instance (s : Settings) (f w : Witness) : Decidable (Covers s f w) := by
  unfold Covers; infer_instance

theorem covers_rank {s : Settings} {f w : Witness} (h : Covers s f w) :
    rank s f ≤ rank s w := by
  by_cases he : objective s f.state = objective s w.state
  · unfold rank
    rw [he]
    exact lex_prefix_le _ (h.2 he)
  · exact le_of_lt (lex_weak_append (rankPrefix_weak h.1)
      (fun hkey => he (rankPrefix_injective hkey)) _ _)

def Accepted (s : Settings) (w : Witness) : Prop := (objective s w.state).total ≤ s.tolerance
instance (s : Settings) (w : Witness) : Decidable (Accepted s w) := by
  unfold Accepted; infer_instance

theorem covers_accepted {s : Settings} {f w : Witness}
    (h : Covers s f w) (hw : Accepted s w) : Accepted s f :=
  h.1.2.2.2.2.trans hw

/-- A bounded pointer into an untrusted binary tree of small leaf blocks.
Lookup checks the path and index; there is no hash-based identity assumption. -/
structure Pointer where
  path : List Bool
  index : ℕ
  deriving DecidableEq, Repr

structure Ticket where
  entry : Witness
  parent : Option (Pointer × Op)
  half : Option Pointer
  near : Option Pointer
  far : Option Pointer
  flip : Option Pointer
  cover : ℕ
  deriving DecidableEq, Repr

def Ticket.link (r : Ticket) : Op → Option Pointer
  | .half => r.half
  | .near => r.near
  | .far => r.far
  | .flip => r.flip

def Ticket.key (r : Ticket) : List ℚ := r.entry.state.key

inductive Book
  | leaf (depth : ℕ) (tickets : List Ticket)
  | fork (left right : Book)
  deriving Repr

def Book.rows : Book → List Ticket
  | .leaf _ rows => rows
  | .fork l r => l.rows ++ r.rows

def Book.lookup : Book → List Bool → ℕ → Option Ticket
  | .leaf _ rows, [], i => rows[i]?
  | .fork l r, b :: p, i => (if b then r else l).lookup p i
  | _, _, _ => none

def Book.resolve (b : Book) (p : Pointer) : Option Ticket := b.lookup p.path p.index

theorem lookup_mem {b : Book} {p : List Bool} {i : ℕ} {r : Ticket}
    (h : b.lookup p i = some r) : r ∈ b.rows := by
  induction b generalizing p with
  | leaf d rows =>
    cases p with
    | nil => exact List.mem_of_getElem? h
    | cons a p => simp [Book.lookup] at h
  | fork l r ihl ihr =>
    cases p with
    | nil => simp [Book.lookup] at h
    | cons a p =>
      cases a
      · exact List.mem_append_left _ (ihl (by simpa [Book.lookup] using h))
      · exact List.mem_append_right _ (ihr (by simpa [Book.lookup] using h))

theorem resolve_mem {b : Book} {p : Pointer} {r : Ticket}
    (h : b.resolve p = some r) : r ∈ b.rows := lookup_mem h

def edgeCheck (s : Settings) (book : Book) (r : Ticket) (op : Op) : Bool :=
  match advance s r.entry.state op, r.link op with
  | none, none => true
  | some x, some p =>
    match book.resolve p with
    | some dest => decide (dest.entry.state = x ∧
        wordKey dest.entry.word ≤ wordKey (r.entry.word ++ [op]))
    | none => false
  | _, _ => false

theorem edge_checked {s : Settings} {b : Book} {r : Ticket} {op : Op} {x : State}
    (h : edgeCheck s b r op = true) (ha : advance s r.entry.state op = some x) :
    ∃ dest ∈ b.rows, dest.entry.state = x ∧
      wordKey dest.entry.word ≤ wordKey (r.entry.word ++ [op]) := by
  unfold edgeCheck at h
  rw [ha] at h
  cases hp : r.link op with
  | none => simp [hp] at h
  | some p =>
    cases hd : b.resolve p with
    | none => simp [hp, hd] at h
    | some dest =>
      have hh : dest.entry.state = x ∧
        wordKey dest.entry.word ≤ wordKey (r.entry.word ++ [op]) := by
        simpa [hp, hd] using h
      exact ⟨dest, resolve_mem hd, hh⟩

/-- Parent evidence proves reachability by strictly decreasing word length.
Only the root may have no parent. Each non-root points to an admitted prefix
with the exact final transition and the full chronological word. -/
def provenanceCheck (s : Settings) (book : Book) (r : Ticket) : Bool :=
  match r.parent with
  | none => decide (r.entry.state = State.initial ∧ r.entry.word = [])
  | some (p,op) =>
    match book.resolve p with
    | none => false
    | some a => decide (advance s a.entry.state op = some r.entry.state ∧
        r.entry.word = a.entry.word ++ [op])

theorem provenance_checked {s : Settings} {b : Book} {r : Ticket}
    (h : provenanceCheck s b r = true) :
    (r.entry.state = State.initial ∧ r.entry.word = []) ∨
    ∃ a ∈ b.rows, ∃ op, advance s a.entry.state op = some r.entry.state ∧
      r.entry.word = a.entry.word ++ [op] := by
  cases hp : r.parent with
  | none => exact Or.inl (by simpa [provenanceCheck,hp] using h)
  | some po =>
    obtain ⟨p,op⟩ := po
    cases ha : b.resolve p with
    | none => simp [provenanceCheck,hp,ha] at h
    | some a => exact Or.inr ⟨a,resolve_mem ha,op,by simpa [provenanceCheck,hp,ha] using h⟩

def rowCheck (s : Settings) (book : Book) (front : List Witness) (r : Ticket) : Bool :=
  provenanceCheck s book r &&
  ([Op.half, .near, .far, .flip].all fun op => edgeCheck s book r op) &&
  (match front[r.cover]? with
  | some f => decide (Covers s f r.entry)
  | none => false)

theorem row_provenance {s : Settings} {b : Book} {f : List Witness} {r : Ticket}
    (h : rowCheck s b f r = true) : provenanceCheck s b r = true := by
  simp only [rowCheck, Bool.and_eq_true] at h
  exact h.1.1

theorem row_edge {s : Settings} {b : Book} {f : List Witness} {r : Ticket}
    (h : rowCheck s b f r = true) (op : Op) : edgeCheck s b r op = true := by
  simp only [rowCheck, Bool.and_eq_true, List.all_eq_true] at h
  apply h.1.2
  cases op <;> simp

theorem row_cover {s : Settings} {b : Book} {f : List Witness} {r : Ticket}
    (h : rowCheck s b f r = true) : ∃ a ∈ f, Covers s a r.entry := by
  simp only [rowCheck, Bool.and_eq_true] at h
  have hc := h.2
  cases hf : f[r.cover]? with
  | none => simp [hf] at hc
  | some a => exact ⟨a, List.mem_of_getElem? hf, by simpa [hf] using hc⟩

def Book.firstKey : Book → Option (List ℚ)
  | .leaf _ rows => rows.head?.map Ticket.key
  | .fork l r => l.firstKey.or r.firstKey

def Book.lastKey : Book → Option (List ℚ)
  | .leaf _ rows => rows.getLast?.map Ticket.key
  | .fork l r => r.lastKey.or l.lastKey

theorem firstKey_eq (b : Book) : b.firstKey = (b.rows.map Ticket.key).head? := by
  induction b with
  | leaf => simp [Book.firstKey, Book.rows]
  | fork l r ih₁ ih₂ => simp [Book.firstKey, Book.rows, List.map_append, ← ih₁, ← ih₂]

theorem lastKey_eq (b : Book) : b.lastKey = (b.rows.map Ticket.key).getLast? := by
  induction b with
  | leaf => simp [Book.lastKey, Book.rows]
  | fork l r ih₁ ih₂ => simp [Book.lastKey, Book.rows, List.map_append, ← ih₁, ← ih₂]

def boundaryCheck (l r : Book) : Bool :=
  match l.lastKey, r.firstKey with
  | some a, some b => decide (a < b)
  | _, _ => true

theorem boundary_checked {l r : Book} (h : boundaryCheck l r = true) :
    ∀ a ∈ (l.rows.map Ticket.key).getLast?, ∀ b ∈ (r.rows.map Ticket.key).head?, a < b := by
  rw [← lastKey_eq, ← firstKey_eq]
  intro a ha b hb
  cases hl : l.lastKey with
  | none => simp [hl] at ha
  | some x =>
    cases hr : r.firstKey with
    | none => simp [hr] at hb
    | some y =>
      simp [hl] at ha
      simp [hr] at hb
      subst a; subst b
      simpa [boundaryCheck, hl, hr] using h

def checkPart (s : Settings) (book : Book) (front : List Witness) : Book → Bool
  | .leaf d rows =>
    (rows.all fun r => decide (r.entry.state.paid = d) && rowCheck s book front r) &&
    decide ((rows.map Ticket.key).IsChain (· < ·))
  | .fork l r => checkPart s book front l && checkPart s book front r && boundaryCheck l r

theorem check_fork {s : Settings} {b : Book} {f : List Witness} {l r : Book}
    (hl : checkPart s b f l = true) (hr : checkPart s b f r = true)
    (h : boundaryCheck l r = true) : checkPart s b f (.fork l r) = true := by
  simp [checkPart, hl, hr, h]

theorem checked_rows {s : Settings} {b t : Book} {f : List Witness}
    (h : checkPart s b f t = true) : ∀ r ∈ t.rows, rowCheck s b f r = true := by
  induction t with
  | leaf d rows =>
    simp only [checkPart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro r hr
    exact (h.1 r hr).2
  | fork l r ih₁ ih₂ =>
    simp only [checkPart, Bool.and_eq_true] at h
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ih₁ h.1.1 a ha
    · exact ih₂ h.1.2 a ha

theorem checked_order {s : Settings} {b t : Book} {f : List Witness}
    (h : checkPart s b f t = true) : (t.rows.map Ticket.key).IsChain (· < ·) := by
  induction t with
  | leaf d rows =>
    simp only [checkPart, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  | fork l r ih₁ ih₂ =>
    simp only [checkPart, Bool.and_eq_true] at h
    rw [Book.rows, List.map_append, List.isChain_append]
    exact ⟨ih₁ h.1.1, ih₂ h.1.2, boundary_checked h.2⟩

def Book.countAt (n : ℕ) : Book → ℕ
  | .leaf d rows => if d = n then rows.length else 0
  | .fork l r => l.countAt n + r.countAt n

theorem checked_counts {s : Settings} {b t : Book} {f : List Witness}
    (h : checkPart s b f t = true) (n : ℕ) :
    t.countAt n = (t.rows.filter fun r => decide (r.entry.state.paid = n)).length := by
  induction t with
  | leaf d rows =>
    simp only [checkPart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have hd : ∀ r ∈ rows, r.entry.state.paid = d := fun r hr => (h.1 r hr).1
    by_cases he : d = n
    · have hf : rows.filter (fun r => decide (r.entry.state.paid = n)) = rows :=
        List.filter_eq_self.mpr (fun r hr => by simp [hd r hr, he])
      simp [Book.countAt, Book.rows, he, hf]
    · have hf : rows.filter (fun r => decide (r.entry.state.paid = n)) = [] :=
        List.filter_eq_nil_iff.mpr (fun r hr => by simp [hd r hr, he])
      simp [Book.countAt, Book.rows, he, hf]
  | fork l r ih₁ ih₂ =>
    simp only [checkPart, Bool.and_eq_true] at h
    simp [Book.countAt, Book.rows, List.filter_append, ih₁ h.1.1, ih₂ h.1.2]

def rootCheck (b : Book) (p : Pointer) : Bool :=
  match b.resolve p with
  | some r => decide (r.entry.state = State.initial ∧ r.entry.word = [])
  | none => false

theorem root_checked {b : Book} {p : Pointer} (h : rootCheck b p = true) :
    ∃ r ∈ b.rows, r.entry.state = State.initial ∧ r.entry.word = [] := by
  cases hr : b.resolve p with
  | none => simp [rootCheck, hr] at h
  | some r => exact ⟨r, resolve_mem hr, by simpa [rootCheck, hr] using h⟩

def Anti (s : Settings) (a b : Witness) : Prop :=
  ¬ (objective s a.state).Weak (objective s b.state) ∧
  ¬ (objective s b.state).Weak (objective s a.state)
instance (s : Settings) (a b : Witness) : Decidable (Anti s a b) := by unfold Anti; infer_instance

def frontCheck (s : Settings) (f : List Witness) : Bool :=
  (f.all fun w => decide (run s State.initial w.word = some w.state)) &&
  decide (f.Pairwise (Anti s)) && decide (f.Pairwise (fun a b => rank s a < rank s b))

def selectionCheck (s : Settings) (f : List Witness) : Option Witness → Bool
  | none => f.all fun w => decide (¬ Accepted s w)
  | some chosen =>
    decide (chosen ∈ f ∧ Accepted s chosen) &&
    (f.all fun w => decide (Accepted s w → rank s chosen ≤ rank s w))

/-- Separated checks support small independently reducible certificate chunks. -/
structure Certificate (s : Settings) (book : Book) (front : List Witness)
    (chosen : Option Witness) : Prop where
  config : s.Valid
  root : ∃ p, rootCheck book p = true
  closed : checkPart s book front book = true
  frontier : frontCheck s front = true
  selection : selectionCheck s front chosen = true

theorem certificate_rows {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {r : Ticket} (hr : r ∈ b.rows) :
    run s State.initial r.entry.word = some r.entry.state := by
  have aux : ∀ n : ℕ, ∀ r ∈ b.rows, r.entry.word.length = n →
      run s State.initial r.entry.word = some r.entry.state := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r hr hn
      rcases provenance_checked (row_provenance (checked_rows h.closed r hr)) with hroot | hparent
      · rw [hroot.1,hroot.2]
        rfl
      · obtain ⟨a,ha,op,hs,hw⟩ := hparent
        have hlt : a.entry.word.length < n := by
          rw [hw, List.length_append] at hn
          simp at hn
          omega
        have hrun := ih a.entry.word.length hlt a ha rfl
        rw [hw,run_append,hrun]
        simpa [run_singleton] using hs
  exact aux _ r hr rfl

theorem certificate_unique {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) : (b.rows.map Ticket.key).Nodup :=
  (List.isChain_iff_pairwise.mp (checked_order h.closed)).nodup

theorem unique_row {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {r t : Ticket} (hr : r ∈ b.rows) (ht : t ∈ b.rows)
    (he : r.entry.state = t.entry.state) : r = t := by
  apply List.inj_on_of_nodup_map (certificate_unique h) hr ht
  exact congrArg State.key he

/-- Completeness with canonical witnesses: follow an arbitrary successful
word, replacing each prefix by the catalogue's no-worse representative.
Closure also covers free flips at the last paid depth. -/
theorem certificate_complete {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {w : List Op} {x : State}
    (hw : run s State.initial w = some x) :
    ∃ r ∈ b.rows, r.entry.state = x ∧ wordKey r.entry.word ≤ wordKey w := by
  induction w using List.reverseRecOn generalizing x with
  | nil =>
    obtain ⟨p,hp⟩ := h.root
    obtain ⟨r,hr,he,he'⟩ := root_checked hp
    have hx : State.initial = x := Option.some.inj hw
    exact ⟨r,hr,he.trans hx, by rw [he']⟩
  | append_singleton w op ih =>
    rw [run_append] at hw
    cases hz : run s State.initial w with
    | none => simp [hz] at hw
    | some z =>
      have ha : advance s z op = some x := by
        simpa [hz, run] using hw
      obtain ⟨r,hr,he,hkey⟩ := ih hz
      have he' : advance s r.entry.state op = some x := by rw [he]; exact ha
      obtain ⟨d,hd,hstate,hword⟩ := edge_checked
        (row_edge (checked_rows h.closed r hr) op) he'
      exact ⟨d,hd,hstate,hword.trans (wordKey_append_le hkey [op])⟩

theorem certificate_exact {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) (x : State) :
    (∃ r ∈ b.rows, r.entry.state = x) ↔ ∃ w, run s State.initial w = some x := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r.entry.word, certificate_rows h hr⟩
  · rintro ⟨w,hw⟩
    obtain ⟨r,hr,he,_⟩ := certificate_complete h hw
    exact ⟨r,hr,he⟩

theorem certificate_canonical {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {r : Ticket} (hr : r ∈ b.rows)
    {w : List Op} (hw : run s State.initial w = some r.entry.state) :
    wordKey r.entry.word ≤ wordKey w := by
  obtain ⟨d,hd,he,hkey⟩ := certificate_complete h hw
  rwa [unique_row h hd hr he] at hkey

theorem canonical_no_flip_pair {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {r : Ticket} (hr : r ∈ b.rows) (u v : List Op) :
    r.entry.word ≠ u ++ [.flip, .flip] ++ v := by
  intro he
  have hw := certificate_rows h hr
  rw [he, cancel_flip_pair (initial_valid s)] at hw
  have hm := certificate_canonical h hr hw
  have hlt : wordKey (u ++ v) < wordKey r.entry.word :=
    shorter_word_lt (by simp [he])
  exact (not_lt_of_ge hm) hlt

theorem canonical_length {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {r : Ticket} (hr : r ∈ b.rows) :
    r.entry.word.length ≤ 2 * r.entry.state.paid + 1 := by
  have hn := (run_spec (initial_valid s) (certificate_rows h hr)).2.2.1
  have hm := normalized_length r.entry.word (canonical_no_flip_pair h hr)
  simp [State.initial] at hn
  simpa [hn] using hm

def InLayer (book : Book) (n : ℕ) (x : State) : Prop :=
  x.paid = n ∧ ∃ r ∈ book.rows, r.entry.state = x

theorem layer_zero {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) (x : State) :
    InLayer b 0 x ↔ x = State.initial ∨ x = State.initial.mirror := by
  constructor
  · rintro ⟨hn,r,hr,rfl⟩
    have hlen := canonical_length h hr
    rw [hn] at hlen
    have hw := certificate_rows h hr
    cases he : r.entry.word with
    | nil =>
      left
      exact (Option.some.inj (by simpa [he,run] using hw)).symm
    | cons a w =>
      have he' : w = [] := by
        rw [he] at hlen
        simpa using hlen
      subst w
      have hp := (run_spec (initial_valid s) hw).2.2.1
      rw [he, hn] at hp
      have hzero : programCharge 1 1 [a] = 0 := by simpa [State.initial] using hp.symm
      have ha : a = .flip := by
        cases a <;> first | rfl | simp [programCharge, Op.charge] at hzero
      right
      rw [ha] at he
      rw [he, run_singleton, advance_flip (initial_valid s)] at hw
      exact (Option.some.inj hw).symm
  · intro hx
    rcases hx with rfl | rfl
    · exact ⟨rfl,(certificate_exact h _).mpr ⟨[],rfl⟩⟩
    · exact ⟨rfl,(certificate_exact h _).mpr
        ⟨[.flip],by rw [run_singleton, advance_flip (initial_valid s)]⟩⟩

/-- The literal enumerator recurrence: one paid transition from an exact
previous layer followed by zero or one free flip. The proof uses canonical
normal form to finish the reverse inclusion; forward closure uses all edges. -/
theorem layer_succ {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) (n : ℕ) (x : State) :
    InLayer b (n+1) x ↔ ∃ y, InLayer b n y ∧ ∃ op, op ≠ .flip ∧
      ∃ z, advance s y op = some z ∧ (x = z ∨ x = z.mirror) := by
  constructor
  · rintro ⟨hn,r,hr,rfl⟩
    have hw := certificate_rows h hr
    have hp := (run_spec (initial_valid s) hw).2.2.1
    have hpos : 0 < programCharge 1 1 r.entry.word := by
      simp [State.initial] at hp
      omega
    obtain ⟨u,op,tail,hop,htail,he⟩ :=
      last_paid_form _ hpos (canonical_no_flip_pair h hr)
    rw [he, List.append_assoc, run_append] at hw
    cases hu : run s State.initial u with
    | none => simp [hu] at hw
    | some y =>
      have hrun : run s y (op :: tail) = some r.entry.state := by simpa [hu] using hw
      cases hz : advance s y op with
      | none => simp [run,hz] at hrun
      | some z =>
        have ht : run s z tail = some r.entry.state := by simpa [run,hz] using hrun
        have hvalid := (advance_spec hz).2.2.1
        have hstate : r.entry.state = z ∨ r.entry.state = z.mirror := by
          rcases htail with rfl | rfl
          · exact Or.inl (Option.some.inj ht).symm
          · rw [run_singleton, advance_flip hvalid] at ht
            exact Or.inr (Option.some.inj ht).symm
        have hcount : y.paid = n := by
          have hpaid := advance_paid hz hop
          rcases hstate with he | he
          · rw [he] at hn; omega
          · rw [he] at hn; simp [State.mirror] at hn; omega
        exact ⟨y,⟨hcount,(certificate_exact h _).mpr ⟨u,hu⟩⟩,op,hop,z,hz,hstate⟩
  · rintro ⟨y,⟨hy,hy'⟩,op,hop,z,hz,hx⟩
    obtain ⟨u,hu⟩ := (certificate_exact h y).mp hy'
    have hzrun : run s State.initial (u ++ [op]) = some z := by
      simp [run_append,hu,run_singleton,hz]
    have hpaid := advance_paid hz hop
    rcases hx with rfl | rfl
    · exact ⟨hpaid.trans (by rw [hy]),(certificate_exact h _).mpr ⟨_,hzrun⟩⟩
    · have hm : run s State.initial ((u ++ [op]) ++ [.flip]) = some z.mirror := by
        rw [run_append s State.initial (u ++ [op]) [.flip], hzrun]
        simp [run_singleton,advance_flip (advance_spec hz).2.2.1]
      exact ⟨hpaid.trans (by rw [hy]),(certificate_exact h _).mpr ⟨_,hm⟩⟩

/-- Completeness stated in the original source evaluator and two budgets,
rather than only in the new executable search semantics. -/
theorem original_program_covered {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) (w : List Op) (J : Interval ℚ)
    (hc : Profile.checked (Profile.normalize s.lengthLo (s.steps 0 w)) ⟨1,1⟩ = some J)
    (hn : programCharge 1 1 w ≤ s.countBudget)
    (hp : programCharge s.divisionCost s.halfCost w ≤ s.paperBudget) :
    ∃ r ∈ b.rows, r.entry.state.box = J ∧ r.entry.state.ideal = evalProgram w (1 : ℚ) ∧
      r.entry.state.paid = programCharge 1 1 w ∧
      r.entry.state.paper = programCharge s.divisionCost s.halfCost w ∧ wordKey r.entry.word ≤ wordKey w := by
  obtain ⟨x,hx,hbox⟩ := run_of_checked (x := State.initial) (initial_valid s) hc
    (by simpa [State.initial] using hn) (by simpa [State.initial] using hp)
  obtain ⟨r,hr,he,hkey⟩ := certificate_complete h hx
  obtain ⟨_,hi,hcount,hpaper,_⟩ := run_spec (initial_valid s) hx
  exact ⟨r,hr,by rw [he,hbox],by simpa [he,State.initial] using hi,
    by simpa [he,State.initial] using hcount,by simpa [he,State.initial] using hpaper,hkey⟩

theorem certificate_paid_count {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) (n : ℕ) :
    b.countAt n = (b.rows.filter fun r => decide (r.entry.state.paid = n)).length :=
  checked_counts h.closed n

theorem front_replay {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {w : Witness} (hw : w ∈ f) :
    run s State.initial w.word = some w.state := by
  have hf := h.frontier
  simp only [frontCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
  exact hf.1.1 w hw

theorem front_cover_complete {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {w : Witness}
    (hw : run s State.initial w.word = some w.state) :
    ∃ a ∈ f, Covers s a w := by
  obtain ⟨r,hr,he,hword⟩ := certificate_complete h hw
  obtain ⟨a,ha,hcov⟩ := row_cover (checked_rows h.closed r hr)
  refine ⟨a,ha,?_,?_⟩
  · simpa [← he] using hcov.1
  · intro ho
    apply le_trans _ hword
    exact hcov.2 (by simpa [he] using ho)

theorem antichain_eq {s : Settings} {f : List Witness}
    (h : f.Pairwise (Anti s)) {a b : Witness} (ha : a ∈ f) (hb : b ∈ f)
    (hw : (objective s a.state).Weak (objective s b.state)) : a = b := by
  induction h with
  | nil => simp at ha
  | @cons x xs hx hp ih =>
    rcases List.mem_cons.mp ha with haeq | ha'
    · subst a
      rcases List.mem_cons.mp hb with hbeq | hb'
      · exact hbeq.symm
      · exact ((hx _ hb').1 hw).elim
    · rcases List.mem_cons.mp hb with hbeq | hb'
      · subst b
        exact ((hx _ ha').2 hw).elim
      · exact ih ha' hb'

theorem front_antichain {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) : f.Pairwise (Anti s) := by
  have hf := h.frontier
  simp only [frontCheck, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact hf.1.2

theorem front_no_dominated {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {a : Witness} (ha : a ∈ f) {w : Witness}
    (hw : run s State.initial w.word = some w.state) :
    ¬ (objective s w.state).Strict (objective s a.state) := by
  rintro ⟨hweak,hne⟩
  obtain ⟨g,hg,hcov⟩ := front_cover_complete h hw
  have hga := antichain_eq (front_antichain h) hg ha (weak_trans hcov.1 hweak)
  subst g
  exact hne (weak_antisymm hweak hcov.1)

/-- The frontier's objective vectors are exactly the nondominated attainable
vectors, without any assumption about the producer's pruning algorithm. -/
theorem frontier_exact {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) (o : Objective) :
    (∃ a ∈ f, objective s a.state = o) ↔
      ∃ w : Witness, run s State.initial w.word = some w.state ∧
        objective s w.state = o ∧
        ∀ v : Witness, run s State.initial v.word = some v.state → ¬ (objective s v.state).Strict o := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,front_replay h ha,rfl,fun _ hv => front_no_dominated h ha hv⟩
  · rintro ⟨w,hw,rfl,hn⟩
    obtain ⟨a,ha,hcov⟩ := front_cover_complete h hw
    refine ⟨a,ha,?_⟩
    by_contra hne
    exact hn a (front_replay h ha) ⟨hcov.1,hne⟩

theorem frontier_canonical {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {a : Witness} (ha : a ∈ f) {w : Witness}
    (hw : run s State.initial w.word = some w.state)
    (he : objective s w.state = objective s a.state) :
    wordKey a.word ≤ wordKey w.word := by
  obtain ⟨g,hg,hcov⟩ := front_cover_complete h hw
  have hga := antichain_eq (front_antichain h) hg ha (by simpa [he] using hcov.1)
  subst g
  exact hcov.2 he.symm

theorem frontier_distinct {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) : (f.map (fun w => objective s w.state)).Nodup := by
  have ha := front_antichain h
  change List.Pairwise (· ≠ ·) (f.map fun w => objective s w.state)
  rw [List.pairwise_map]
  apply ha.imp
  intro a b hab he
  exact hab.1 (by simp [he, Objective.Weak])

theorem selected_optimal {s : Settings} {b : Book} {f : List Witness} {chosen : Witness}
    (h : Certificate s b f (some chosen)) :
    run s State.initial chosen.word = some chosen.state ∧ Accepted s chosen ∧
    ∀ w : Witness, run s State.initial w.word = some w.state → Accepted s w → rank s chosen ≤ rank s w := by
  have hc := h.selection
  simp only [selectionCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  refine ⟨front_replay h hc.1.1,hc.1.2,?_⟩
  intro w hw ha
  obtain ⟨a,hm,hcov⟩ := front_cover_complete h hw
  exact (hc.2 a hm (covers_accepted hcov ha)).trans (covers_rank hcov)

theorem nothing_accepted {s : Settings} {b : Book} {f : List Witness}
    (h : Certificate s b f none) :
    ∀ w : Witness, run s State.initial w.word = some w.state → ¬ Accepted s w := by
  have hc := h.selection
  simp only [selectionCheck, List.all_eq_true, decide_eq_true_eq] at hc
  intro w hw ha
  obtain ⟨a,hm,hcov⟩ := front_cover_complete h hw
  exact hc a hm (covers_accepted hcov ha)

noncomputable def physicalTarget (s : Settings) (L : ℝ) : ℝ :=
  match s.kind with
  | .actualFraction => L * (s.target : ℝ)
  | .nominalDistance => ((s.target * s.nominalLength : ℚ) : ℝ)

/-- Conditional physical transfer, using the exact paid-indexed mm profile
from the search configuration. This does not validate the allowances or make
the conservative width enclosure an exact joint physical optimum. -/
theorem accepted_physical {s : Settings} {w : Witness}
    (hs : s.Valid) (hw : run s State.initial w.word = some w.state) (ha : Accepted s w)
    {L d : ℝ} (hL : (s.lengthLo : ℝ) ≤ L) (hu : L ≤ (s.lengthHi : ℝ))
    (hr : Profile.PhysicalRuns L ((s.steps 0 w.word).map Profile.Step.toReal) L d) :
    |d - physicalTarget s L| ≤ (s.tolerance : ℝ) := by
  have hc : Profile.checked (Profile.normalize s.lengthLo (s.steps 0 w.word)) ⟨1,1⟩ = some w.state.box :=
    (run_spec (initial_valid s) hw).2.2.2.2
  have hl : 0 < s.lengthLo := hs.2.2.1
  have hp := steps_nonnegative hs 0 w.word
  cases hk : s.kind with
  | actualFraction =>
    have hb : Profile.fractionBound s.lengthHi w.state.box s.target ≤ s.tolerance := by
      simpa [Accepted, objective, targetBound, hk] using ha
    simpa [physicalTarget,hk] using Profile.rational_physical_fraction hc hl hb hL hu hp hr
  | nominalDistance =>
    have hb : (Profile.distanceBox s.lengthLo s.lengthHi w.state.box).worst
        (s.target * s.nominalLength) ≤ s.tolerance := by
      simpa [Accepted, objective, targetBound, hk] using ha
    simpa [physicalTarget,hk] using Profile.rational_physical_distance hc hl hb hL hu hp hr

end Fujimoto.Calibration.Search
end
