module

public import FujimotoOrigami.CalibrationWidthObjective

/-! Exact width-aware catalogue verification. Reuse the conservative certificate's
shortlex/ordered objective lemmas and checked binary-tree pointer pattern.
Closure is checked on the full coefficient state. Stored objective vectors
are checked against BOTH ends of the rigorous enclosure before Pareto
coverage is allowed; an unresolved instance cannot become an exact frontier.
-/
@[expose] public section
namespace Fujimoto.Calibration.WidthSearch

abbrev Settings := Search.Settings
abbrev Objective := Search.Objective
abbrev Pointer := Search.Pointer
open Search (wordKey wordKey_append_le shorter_word_lt normalized_length last_paid_form)

set_option maxHeartbeats 2000000

structure Witness where
  state : State
  word : List Op
  value : Objective
  deriving DecidableEq, Repr

def valueCheck (s : Settings) (w : Witness) : Bool :=
  decide (objectiveLower s w.state = w.value ∧ objective s w.state = w.value)

theorem value_checked {s : Settings} {w : Witness} (h : valueCheck s w = true) :
    w.value = objective s w.state ∧ Exact s w.state := by
  obtain ⟨hlo,hhi⟩ := of_decide_eq_true h
  exact ⟨hhi.symm,hlo.trans hhi.symm⟩

def rank (w : Witness) : List ℚ := w.value.rankPrefix ++ wordKey w.word

def Covers (f w : Witness) : Prop :=
  f.value.Weak w.value ∧ (f.value = w.value → wordKey f.word ≤ wordKey w.word)
instance (f w : Witness) : Decidable (Covers f w) := by unfold Covers; infer_instance

theorem covers_rank {f w : Witness} (h : Covers f w) : rank f ≤ rank w := by
  by_cases he : f.value = w.value
  · unfold rank
    rw [he]
    exact Search.lex_prefix_le _ (h.2 he)
  · exact le_of_lt (Search.lex_weak_append (Search.rankPrefix_weak h.1)
      (fun hk => he (Search.rankPrefix_injective hk)) _ _)

def Accepted (s : Settings) (w : Witness) : Prop := w.value.total ≤ s.tolerance
instance (s : Settings) (w : Witness) : Decidable (Accepted s w) := by
  unfold Accepted; infer_instance

theorem covers_accepted {s : Settings} {f w : Witness}
    (h : Covers f w) (hw : Accepted s w) : Accepted s f :=
  h.1.2.2.2.2.trans hw

theorem source_spec {s : Settings} {w : List Op} {x : State}
    (hw : run s State.initial w = some x) :
    x.base.Valid s ∧ x.base.ideal = evalProgram w (1:ℚ) ∧
    x.base.paid = programCharge 1 1 w ∧
    x.base.paper = programCharge s.divisionCost s.halfCost w ∧
    Profile.checked (Profile.normalize s.lengthLo (s.steps 0 w)) ⟨1,1⟩ = some x.base.box := by
  have hh := run_base s State.initial w
  rw [hw] at hh
  simpa [State.initial,Search.State.initial] using Search.run_spec (Search.initial_valid s) hh.symm

theorem advance_paid {s : Settings} {x y : State} {op : Op}
    (h : advance s x op = some y) (hop : op ≠ .flip) : y.base.paid = x.base.paid + 1 :=
  Search.advance_paid (advance_spec h).1 hop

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

def Ticket.key (r : Ticket) : List (List ℚ) := r.entry.state.key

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
  | some f => decide (Covers f r.entry)
  | none => false) && valueCheck s r.entry

theorem row_provenance {s : Settings} {b : Book} {f : List Witness} {r : Ticket}
    (h : rowCheck s b f r = true) : provenanceCheck s b r = true := by
  simp only [rowCheck, Bool.and_eq_true] at h
  exact h.1.1.1

theorem row_edge {s : Settings} {b : Book} {f : List Witness} {r : Ticket}
    (h : rowCheck s b f r = true) (op : Op) : edgeCheck s b r op = true := by
  simp only [rowCheck, Bool.and_eq_true, List.all_eq_true] at h
  apply h.1.1.2
  cases op <;> simp

theorem row_cover {s : Settings} {b : Book} {f : List Witness} {r : Ticket}
    (h : rowCheck s b f r = true) : ∃ a ∈ f, Covers a r.entry := by
  simp only [rowCheck, Bool.and_eq_true] at h
  have hc := h.1.2
  cases hf : f[r.cover]? with
  | none => simp [hf] at hc
  | some a => exact ⟨a, List.mem_of_getElem? hf, by simpa [hf] using hc⟩

def Book.firstKey : Book → Option (List (List ℚ))
  | .leaf _ rows => rows.head?.map Ticket.key
  | .fork l r => l.firstKey.or r.firstKey

def Book.lastKey : Book → Option (List (List ℚ))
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
    (rows.all fun r => decide (r.entry.state.base.paid = d) && rowCheck s book front r) &&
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
    t.countAt n = (t.rows.filter fun r => decide (r.entry.state.base.paid = n)).length := by
  induction t with
  | leaf d rows =>
    simp only [checkPart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have hd : ∀ r ∈ rows, r.entry.state.base.paid = d := fun r hr => (h.1 r hr).1
    by_cases he : d = n
    · have hf : rows.filter (fun r => decide (r.entry.state.base.paid = n)) = rows :=
        List.filter_eq_self.mpr (fun r hr => by simp [hd r hr, he])
      simp [Book.countAt, Book.rows, he, hf]
    · have hf : rows.filter (fun r => decide (r.entry.state.base.paid = n)) = [] :=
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

def Anti (a b : Witness) : Prop :=
  ¬ a.value.Weak b.value ∧ ¬ b.value.Weak a.value
instance (a b : Witness) : Decidable (Anti a b) := by unfold Anti; infer_instance

def frontCheck (s : Settings) (f : List Witness) : Bool :=
  (f.all fun w => decide (run s State.initial w.word = some w.state) && valueCheck s w) &&
  decide (f.Pairwise Anti) && decide (f.Pairwise (fun a b => rank a < rank b))

def selectionCheck (s : Settings) (f : List Witness) : Option Witness → Bool
  | none => f.all fun w => decide (¬ Accepted s w)
  | some chosen =>
    decide (chosen ∈ f ∧ Accepted s chosen) &&
    (f.all fun w => decide (Accepted s w → rank chosen ≤ rank w))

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
  rw [he, cancel_flip_pair (Search.initial_valid s)] at hw
  have hm := certificate_canonical h hr hw
  have hlt : wordKey (u ++ v) < wordKey r.entry.word :=
    shorter_word_lt (by simp [he])
  exact (not_lt_of_ge hm) hlt

theorem canonical_length {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {r : Ticket} (hr : r ∈ b.rows) :
    r.entry.word.length ≤ 2 * r.entry.state.base.paid + 1 := by
  have hn := (source_spec (certificate_rows h hr)).2.2.1
  have hm := normalized_length r.entry.word (canonical_no_flip_pair h hr)
  simpa [hn] using hm

def InLayer (book : Book) (n : ℕ) (x : State) : Prop :=
  x.base.paid = n ∧ ∃ r ∈ book.rows, r.entry.state = x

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
      have hp := (source_spec hw).2.2.1
      rw [he, hn] at hp
      have hzero : programCharge 1 1 [a] = 0 := by simpa [State.initial,Search.State.initial] using hp.symm
      have ha : a = .flip := by
        cases a <;> first | rfl | simp [programCharge, Op.charge] at hzero
      right
      rw [ha] at he
      rw [he, run_singleton, advance_flip (x := State.initial) (Search.initial_valid s)] at hw
      exact (Option.some.inj hw).symm
  · intro hx
    rcases hx with rfl | rfl
    · exact ⟨rfl,(certificate_exact h _).mpr ⟨[],rfl⟩⟩
    · exact ⟨rfl,(certificate_exact h _).mpr
        ⟨[.flip],by rw [run_singleton, advance_flip (x := State.initial) (Search.initial_valid s)]⟩⟩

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
    have hp := (source_spec hw).2.2.1
    have hpos : 0 < programCharge 1 1 r.entry.word := by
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
        have hvalid := (Search.advance_spec (advance_spec hz).1).2.2.1
        have hstate : r.entry.state = z ∨ r.entry.state = z.mirror := by
          rcases htail with rfl | rfl
          · exact Or.inl (Option.some.inj ht).symm
          · rw [run_singleton, advance_flip (x := z) hvalid] at ht
            exact Or.inr (Option.some.inj ht).symm
        have hcount : y.base.paid = n := by
          have hpaid := advance_paid hz hop
          rcases hstate with he | he
          · rw [he] at hn; omega
          · rw [he] at hn; simp [State.mirror,Search.State.mirror] at hn; omega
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
        simp [run_singleton,advance_flip (x := z) (Search.advance_spec (advance_spec hz).1).2.2.1]
      exact ⟨hpaid.trans (by rw [hy]),(certificate_exact h _).mpr ⟨_,hm⟩⟩

/-- Completeness stated in the original source evaluator and two budgets,
rather than only in the new executable search semantics. -/
theorem original_program_covered {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) (w : List Op) (J : Interval ℚ)
    (hc : Profile.checked (Profile.normalize s.lengthLo (s.steps 0 w)) ⟨1,1⟩ = some J)
    (hn : programCharge 1 1 w ≤ s.countBudget)
    (hp : programCharge s.divisionCost s.halfCost w ≤ s.paperBudget) :
    ∃ r ∈ b.rows, run s State.initial w = some r.entry.state ∧ r.entry.state.base.box = J ∧
      wordKey r.entry.word ≤ wordKey w := by
  obtain ⟨x,hx,hbox⟩ := Search.run_of_checked (x := Search.State.initial) (Search.initial_valid s) hc
    (by simpa [Search.State.initial] using hn) (by simpa [Search.State.initial] using hp)
  obtain ⟨y,hy,hbase⟩ := run_lift (x := State.initial) hx
  obtain ⟨r,hr,he,hkey⟩ := certificate_complete h hy
  exact ⟨r,hr,by rwa [he],by rw [he,hbase,hbox],hkey⟩

theorem certificate_paid_count {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) (n : ℕ) :
    b.countAt n = (b.rows.filter fun r => decide (r.entry.state.base.paid = n)).length :=
  checked_counts h.closed n

theorem front_replay {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {w : Witness} (hw : w ∈ f) :
    run s State.initial w.word = some w.state := by
  have hf := h.frontier
  simp only [frontCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
  exact (hf.1.1 w hw).1

theorem front_value {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {w : Witness} (hw : w ∈ f) :
    w.value = objective s w.state ∧ Exact s w.state := by
  have hf := h.frontier
  simp only [frontCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
  exact value_checked (hf.1.1 w hw).2

theorem row_value {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {r : Ticket} (hr : r ∈ b.rows) :
    r.entry.value = objective s r.entry.state ∧ Exact s r.entry.state := by
  have hh := checked_rows h.closed r hr
  simp only [rowCheck,Bool.and_eq_true] at hh
  exact value_checked hh.2

theorem every_word_exact {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {w : List Op} {x : State}
    (hw : run s State.initial w = some x) : Exact s x := by
  obtain ⟨r,hr,he,_⟩ := certificate_complete h hw
  exact he ▸ (row_value h hr).2

def Admitted (s : Settings) (w : Witness) : Prop :=
  run s State.initial w.word = some w.state ∧ w.value = objective s w.state

theorem front_admitted {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {a : Witness} (ha : a ∈ f) : Admitted s a :=
  ⟨front_replay h ha,(front_value h ha).1⟩

theorem front_cover_complete {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {w : Witness} (hw : Admitted s w) :
    ∃ a ∈ f, Covers a w := by
  obtain ⟨r,hr,he,hword⟩ := certificate_complete h hw.1
  have heval : r.entry.value = w.value := by rw [(row_value h hr).1,he,hw.2]
  obtain ⟨a,ha,hcov⟩ := row_cover (checked_rows h.closed r hr)
  refine ⟨a,ha,?_,?_⟩
  · simpa [heval] using hcov.1
  · intro ho
    apply le_trans _ hword
    exact hcov.2 (by simpa [heval] using ho)

theorem antichain_eq {f : List Witness}
    (h : f.Pairwise (Anti)) {a b : Witness} (ha : a ∈ f) (hb : b ∈ f)
    (hw : a.value.Weak b.value) : a = b := by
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
    (h : Certificate s b f c) : f.Pairwise (Anti) := by
  have hf := h.frontier
  simp only [frontCheck, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact hf.1.2

theorem front_no_dominated {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {a : Witness} (ha : a ∈ f) {w : Witness}
    (hw : Admitted s w) :
    ¬ w.value.Strict a.value := by
  rintro ⟨hweak,hne⟩
  obtain ⟨g,hg,hcov⟩ := front_cover_complete h hw
  have hga := antichain_eq (front_antichain h) hg ha (Search.weak_trans hcov.1 hweak)
  subst g
  exact hne (Search.weak_antisymm hweak hcov.1)

/-- The frontier's objective vectors are exactly the nondominated attainable
vectors, without any assumption about the producer's pruning algorithm. -/
theorem frontier_exact {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) (o : Objective) :
    (∃ a ∈ f, a.value = o) ↔
      ∃ w : Witness, Admitted s w ∧
        w.value = o ∧
        ∀ v : Witness, Admitted s v → ¬ v.value.Strict o := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,front_admitted h ha,rfl,fun _ hv => front_no_dominated h ha hv⟩
  · rintro ⟨w,hw,rfl,hn⟩
    obtain ⟨a,ha,hcov⟩ := front_cover_complete h hw
    refine ⟨a,ha,?_⟩
    by_contra hne
    exact hn a (front_admitted h ha) ⟨hcov.1,hne⟩

theorem frontier_canonical {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {a : Witness} (ha : a ∈ f) {w : Witness}
    (hw : Admitted s w)
    (he : w.value = a.value) :
    wordKey a.word ≤ wordKey w.word := by
  obtain ⟨g,hg,hcov⟩ := front_cover_complete h hw
  have hga := antichain_eq (front_antichain h) hg ha (by simpa [he] using hcov.1)
  subst g
  exact hcov.2 he.symm

theorem frontier_distinct {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) : (f.map (fun w => w.value)).Nodup := by
  have ha := front_antichain h
  change List.Pairwise (· ≠ ·) (f.map fun w => w.value)
  rw [List.pairwise_map]
  apply ha.imp
  intro a b hab he
  exact hab.1 (by simp [he, Search.Objective.Weak])

theorem selected_optimal {s : Settings} {b : Book} {f : List Witness} {chosen : Witness}
    (h : Certificate s b f (some chosen)) :
    Admitted s chosen ∧ Accepted s chosen ∧
    ∀ w : Witness, Admitted s w → Accepted s w → rank chosen ≤ rank w := by
  have hc := h.selection
  simp only [selectionCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  refine ⟨front_admitted h hc.1.1,hc.1.2,?_⟩
  intro w hw ha
  obtain ⟨a,hm,hcov⟩ := front_cover_complete h hw
  exact (hc.2 a hm (covers_accepted hcov ha)).trans (covers_rank hcov)

theorem nothing_accepted {s : Settings} {b : Book} {f : List Witness}
    (h : Certificate s b f none) :
    ∀ w : Witness, Admitted s w → ¬ Accepted s w := by
  have hc := h.selection
  simp only [selectionCheck, List.all_eq_true, decide_eq_true_eq] at hc
  intro w hw ha
  obtain ⟨a,hm,hcov⟩ := front_cover_complete h hw
  exact hc a hm (covers_accepted hcov ha)

/-- Exact acceptance is equivalent to the physical robustness predicate under
the declared profile, including a counterexample trajectory upon refusal. -/
theorem admitted_robust_iff {s : Settings} {b : Book} {f : List Witness} {c : Option Witness}
    (h : Certificate s b f c) {w : Witness} (hw : Admitted s w) :
    Robust s w.word ↔ Accepted s w := by
  rw [Accepted,hw.2]
  exact exact_acceptance h.config hw.1 (every_word_exact h hw.1)

theorem selected_robust_optimal {s : Settings} {b : Book} {f : List Witness} {c : Witness}
    (h : Certificate s b f (some c)) :
    Admitted s c ∧ Robust s c.word ∧
      ∀ w : Witness, Admitted s w → Robust s w.word → rank c ≤ rank w := by
  obtain ⟨hc,ha,hm⟩ := selected_optimal h
  exact ⟨hc,(admitted_robust_iff h hc).mpr ha,fun w hw hr => hm w hw ((admitted_robust_iff h hw).mp hr)⟩

theorem nothing_robust {s : Settings} {b : Book} {f : List Witness}
    (h : Certificate s b f none) (w : List Op) (x : State)
    (hw : run s State.initial w = some x) : ¬ Robust s w := by
  let wit : Witness := ⟨x,w,objective s x⟩
  have ha : Admitted s wit := ⟨hw,rfl⟩
  intro hr
  exact nothing_accepted h wit ha ((admitted_robust_iff h ha).mp hr)

end Fujimoto.Calibration.WidthSearch
end
