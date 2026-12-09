module

public import FujimotoOrigami.CalibrationWidthActual

/-! The interval catalogue reuses the preceding full symbolic state, pointers and transition
checkers. Rows need only an attained sample lower vector; retained candidates
supply verified universal upper vectors. A guaranteed cover preserves every
true nondominated vector and its shortlex representative. The exact frontier
gate needs exactness only of the retained candidates, not of every row. A
separate tri-state decision gate can establish robust minimum rank even when
the exact frontier gate is inconclusive. -/
@[expose] public section
namespace Fujimoto.Calibration.WidthSearch
open Search (wordKey wordKey_append_le)

namespace IntervalCatalogue

set_option maxHeartbeats 2000000

/-- Same state (with no-worse word), or upper-vector/lower-vector separation.
Equality of interval endpoints alone is not a strict dominance proof. -/
def SafeCover (a r : Witness) : Prop :=
  (a.state=r.state ∧ wordKey a.word ≤ wordKey r.word) ∨ Covers a r

instance (a r : Witness) : Decidable (SafeCover a r) := by unfold SafeCover; infer_instance

def lowerCheck (s : Settings) (n : ℕ) (r : Witness) : Bool :=
  decide (r.value = sampledLower s r.state n)

def upperCheck (s : Settings) (n : ℕ) (a : Witness) : Bool :=
  decide (run s State.initial a.word = some a.state ∧ a.value = refinedUpper s a.state n)

def rowCheck (s : Settings) (n : ℕ) (book : Book) (front : List Witness) (r : Ticket) : Bool :=
  provenanceCheck s book r &&
    ([Op.half,.near,.far,.flip].all fun op => edgeCheck s book r op) &&
    lowerCheck s n r.entry &&
    (match front[r.cover]? with
    | some f => decide (SafeCover f r.entry)
    | none => false)

theorem row_provenance {s : Settings} {n : ℕ} {b : Book} {f : List Witness} {r : Ticket}
    (h : rowCheck s n b f r = true) : provenanceCheck s b r = true := by
  simp only [rowCheck,Bool.and_eq_true] at h
  exact h.1.1.1

theorem row_edge {s : Settings} {n : ℕ} {b : Book} {f : List Witness} {r : Ticket}
    (h : rowCheck s n b f r = true) (op : Op) : edgeCheck s b r op = true := by
  simp only [rowCheck,Bool.and_eq_true,List.all_eq_true] at h
  apply h.1.1.2
  cases op <;> simp

theorem row_lower {s : Settings} {n : ℕ} {b : Book} {f : List Witness} {r : Ticket}
    (h : rowCheck s n b f r = true) : r.entry.value = sampledLower s r.entry.state n := by
  simp only [rowCheck,Bool.and_eq_true,lowerCheck,decide_eq_true_eq] at h
  exact h.1.2

theorem row_cover {s : Settings} {n : ℕ} {b : Book} {f : List Witness} {r : Ticket}
    (h : rowCheck s n b f r = true) : ∃ a ∈ f, SafeCover a r.entry := by
  simp only [rowCheck,Bool.and_eq_true] at h
  have hc := h.2
  cases hf : f[r.cover]? with
  | none => simp [hf] at hc
  | some a => exact ⟨a,List.mem_of_getElem? hf,by simpa [hf] using hc⟩

def checkPart (s : Settings) (n : ℕ) (book : Book) (front : List Witness) : Book → Bool
  | .leaf d rows =>
    (rows.all fun r => decide (r.entry.state.base.paid = d) && rowCheck s n book front r) &&
    decide ((rows.map Ticket.key).IsChain (· < ·))
  | .fork l r => checkPart s n book front l && checkPart s n book front r && boundaryCheck l r

theorem check_fork {s : Settings} {n : ℕ} {b : Book} {f : List Witness} {l r : Book}
    (hl : checkPart s n b f l = true) (hr : checkPart s n b f r = true)
    (h : boundaryCheck l r = true) : checkPart s n b f (.fork l r) = true := by
  simp [checkPart,hl,hr,h]

theorem checked_rows {s : Settings} {n : ℕ} {b t : Book} {f : List Witness}
    (h : checkPart s n b f t = true) : ∀ r ∈ t.rows, rowCheck s n b f r = true := by
  induction t with
  | leaf d rows =>
    simp only [checkPart,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    intro r hr
    exact (h.1 r hr).2
  | fork l r ih₁ ih₂ =>
    simp only [checkPart,Bool.and_eq_true] at h
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact ih₁ h.1.1 a ha
    · exact ih₂ h.1.2 a ha

theorem checked_order {s : Settings} {n : ℕ} {b t : Book} {f : List Witness}
    (h : checkPart s n b f t = true) : (t.rows.map Ticket.key).IsChain (· < ·) := by
  induction t with
  | leaf d rows =>
    simp only [checkPart,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2
  | fork l r ih₁ ih₂ =>
    simp only [checkPart,Bool.and_eq_true] at h
    rw [Book.rows,List.map_append,List.isChain_append]
    exact ⟨ih₁ h.1.1,ih₂ h.1.2,boundary_checked h.2⟩

theorem checked_counts {s : Settings} {n : ℕ} {b t : Book} {f : List Witness}
    (h : checkPart s n b f t = true) (d : ℕ) :
    t.countAt d = (t.rows.filter fun r => decide (r.entry.state.base.paid = d)).length := by
  induction t with
  | leaf k rows =>
    simp only [checkPart,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    have hd : ∀ r ∈ rows, r.entry.state.base.paid=k := fun r hr => (h.1 r hr).1
    by_cases he : k=d
    · have hf : rows.filter (fun r => decide (r.entry.state.base.paid=d))=rows :=
        List.filter_eq_self.mpr (fun r hr => by simp [hd r hr,he])
      simp [Book.countAt,Book.rows,he,hf]
    · have hf : rows.filter (fun r => decide (r.entry.state.base.paid=d))=[] :=
        List.filter_eq_nil_iff.mpr (fun r hr => by simp [hd r hr,he])
      simp [Book.countAt,Book.rows,he,hf]
  | fork l r ih₁ ih₂ =>
    simp only [checkPart,Bool.and_eq_true] at h
    simp [Book.countAt,Book.rows,List.filter_append,ih₁ h.1.1,ih₂ h.1.2]

structure Certificate (s : Settings) (n : ℕ) (book : Book) (front : List Witness) : Prop where
  config : s.Valid
  root : ∃ p, rootCheck book p = true
  closed : checkPart s n book front book = true
  frontier : (front.all fun a => upperCheck s n a) = true

theorem certificate_rows {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) {r : Ticket} (hr : r ∈ b.rows) :
    run s State.initial r.entry.word = some r.entry.state := by
  have aux : ∀ k : ℕ, ∀ r ∈ b.rows, r.entry.word.length=k →
      run s State.initial r.entry.word = some r.entry.state := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro r hr hk
      rcases provenance_checked (row_provenance (checked_rows h.closed r hr)) with hroot | hparent
      · rw [hroot.1,hroot.2]; rfl
      · obtain ⟨a,ha,op,hs,hw⟩ := hparent
        have hlt : a.entry.word.length < k := by rw [hw,List.length_append] at hk; simp at hk; omega
        have hrun := ih a.entry.word.length hlt a ha rfl
        rw [hw,run_append,hrun]
        simpa [run_singleton] using hs
  exact aux _ r hr rfl

theorem certificate_complete {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) {w : List Op} {x : State}
    (hw : run s State.initial w = some x) :
    ∃ r ∈ b.rows, r.entry.state=x ∧ wordKey r.entry.word ≤ wordKey w := by
  induction w using List.reverseRecOn generalizing x with
  | nil =>
    obtain ⟨p,hp⟩ := h.root
    obtain ⟨r,hr,he,he'⟩ := root_checked hp
    exact ⟨r,hr,he.trans (Option.some.inj hw),by rw [he']⟩
  | append_singleton w op ih =>
    rw [run_append] at hw
    cases hz : run s State.initial w with
    | none => simp [hz] at hw
    | some z =>
      have ha : advance s z op = some x := by simpa [hz,run] using hw
      obtain ⟨r,hr,he,hkey⟩ := ih hz
      have he' : advance s r.entry.state op = some x := by rw [he]; exact ha
      obtain ⟨d,hd,hstate,hword⟩ := edge_checked
        (row_edge (checked_rows h.closed r hr) op) he'
      exact ⟨d,hd,hstate,hword.trans (wordKey_append_le hkey [op])⟩

theorem certificate_exact {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) (x : State) :
    (∃ r ∈ b.rows,r.entry.state=x) ↔ ∃ w,run s State.initial w=some x := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r.entry.word,certificate_rows h hr⟩
  · rintro ⟨w,hw⟩
    obtain ⟨r,hr,he,_⟩ := certificate_complete h hw
    exact ⟨r,hr,he⟩

theorem certificate_unique {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) : (b.rows.map Ticket.key).Nodup :=
  (List.isChain_iff_pairwise.mp (checked_order h.closed)).nodup

theorem certificate_canonical {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) {r : Ticket} (hr : r ∈ b.rows)
    {w : List Op} (hw : run s State.initial w=some r.entry.state) :
    wordKey r.entry.word ≤ wordKey w := by
  obtain ⟨d,hd,he,hkey⟩ := certificate_complete h hw
  have e : d=r := List.inj_on_of_nodup_map (certificate_unique h) hd hr (congrArg State.key he)
  rwa [e] at hkey

theorem certificate_paid_count {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) (d : ℕ) :
    b.countAt d = (b.rows.filter fun r => decide (r.entry.state.base.paid=d)).length :=
  checked_counts h.closed d

theorem original_program_covered {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) (w : List Op) (J : Interval ℚ)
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

theorem front_bound {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) {a : Witness} (ha : a ∈ f) :
    run s State.initial a.word=some a.state ∧ a.value=refinedUpper s a.state n := by
  have hh := List.all_eq_true.mp h.frontier a ha
  exact of_decide_eq_true hh

/-- Physical coverage, including canonical ties, through a genuine
upper-to-lower separation or the same state. -/
theorem cover_sound {s : Settings} {a r : Witness} {av rv : RealObjective}
    (hc : SafeCover a r) (ha : Actual s a.state av) (hr : Actual s r.state rv)
    (hu : av.Weak (RealObjective.ofRat a.value)) (hl : (RealObjective.ofRat r.value).Weak rv) :
    av.Weak rv ∧ (av=rv → wordKey a.word ≤ wordKey r.word) := by
  rcases hc with ⟨he,hw⟩ | hc
  · have heq : av=rv := actual_unique (he ▸ ha) hr
    exact ⟨heq ▸ realWeak_refl av,fun _ => hw⟩
  · have hm := castWeak.mpr hc.1
    refine ⟨realWeak_trans hu (realWeak_trans hm hl),?_⟩
    intro he
    have hh : (RealObjective.ofRat r.value).Weak (RealObjective.ofRat a.value) := by
      rw [← he] at hl
      exact realWeak_trans hl hu
    exact hc.2 (ofRat_injective (realWeak_antisymm hm hh))

/-- All true, possibly irrational, objective vectors are weakly covered by
retained witnesses. If equality occurs, the representative is no worse in
shortlex. This does not claim the outer frontier is itself an antichain. -/
theorem outer_cover {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) {w : List Op} {x : State} {v : RealObjective}
    (hw : run s State.initial w=some x) (hv : Actual s x v) :
    ∃ a ∈ f, ∃ av, Actual s a.state av ∧ av.Weak v ∧
      (av=v → wordKey a.word ≤ wordKey w) := by
  obtain ⟨r,hr,he,hkey⟩ := certificate_complete h hw
  have hh := checked_rows h.closed r hr
  obtain ⟨a,ha,hcov⟩ := row_cover hh
  obtain ⟨hprof,hupper⟩ := front_bound h ha
  obtain ⟨av,hav⟩ := actual_exists h.config hprof
  have hrval : Actual s r.entry.state v := by rwa [he]
  have hlow := actual_sampled_lower h.config (certificate_rows h hr) hrval n
  rw [← row_lower hh] at hlow
  have hau := (actual_refined h.config hprof hav n).2
  rw [← hupper] at hau
  obtain ⟨hd,ht⟩ := cover_sound hcov hav hrval hau hlow
  exact ⟨a,ha,av,hav,hd,fun hv' => (ht hv').trans hkey⟩

def Nondominated (s : Settings) (v : RealObjective) : Prop :=
  ∀ w x u, run s State.initial w=some x → Actual s x u → ¬ u.Strict v

theorem outer_contains_nondominated {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) {w : List Op} {x : State} {v : RealObjective}
    (hw : run s State.initial w=some x) (hv : Actual s x v) (hn : Nondominated s v) :
    ∃ a ∈ f, Actual s a.state v ∧ wordKey a.word ≤ wordKey w := by
  obtain ⟨a,ha,av,hav,hd,ht⟩ := outer_cover h hw hv
  have he : av=v := by
    by_contra hne
    exact hn a.word a.state av (front_bound h ha).1 hav ⟨hd,hne⟩
  exact ⟨a,ha,he ▸ hav,ht he⟩

/-- Exact global Pareto only requires exact retained candidates and their
antichain. Dominated rows may remain arbitrarily unresolved. -/
def exactFrontCheck (s : Settings) (n : ℕ) (f : List Witness) : Bool :=
  (f.all fun a => decide (refinedLower s a.state n = a.value)) &&
    decide (f.Pairwise WidthSearch.Anti)

theorem exact_front_value {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) (he : exactFrontCheck s n f = true)
    {a : Witness} (ha : a ∈ f) : Actual s a.state (RealObjective.ofRat a.value) := by
  obtain ⟨hw,hu⟩ := front_bound h ha
  simp only [exactFrontCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at he
  obtain ⟨v,hv⟩ := actual_exists h.config hw
  have hv' := actual_exact_of_refined h.config hw hv n ((he.1 a ha).trans hu)
  rwa [hv',← hu] at hv

theorem exact_front_antichain {s : Settings} {n : ℕ} {f : List Witness}
    (he : exactFrontCheck s n f = true) : f.Pairwise WidthSearch.Anti := by
  simp only [exactFrontCheck,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

theorem exact_frontier {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) (he : exactFrontCheck s n f = true) (v : RealObjective) :
    (∃ a ∈ f, RealObjective.ofRat a.value=v) ↔
      (∃ w x,run s State.initial w=some x ∧ Actual s x v) ∧ Nondominated s v := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨⟨a.word,a.state,(front_bound h ha).1,exact_front_value h he ha⟩,?_⟩
    intro w x u hw hu hstrict
    obtain ⟨g,hg,gv,hgv,hd,_⟩ := outer_cover h hw hu
    have hge : gv=RealObjective.ofRat g.value := actual_unique hgv (exact_front_value h he hg)
    rw [hge] at hd
    have hga : g=a := WidthSearch.antichain_eq (exact_front_antichain he) hg ha
      (castWeak.mp (realWeak_trans hd hstrict.1))
    rw [hga] at hd
    exact hstrict.2 (realWeak_antisymm hstrict.1 hd)
  · rintro ⟨⟨w,x,hw,hv⟩,hn⟩
    obtain ⟨a,ha,hav,_⟩ := outer_contains_nondominated h hw hv hn
    exact ⟨a,ha,actual_unique (exact_front_value h he ha) hav⟩

theorem exact_front_canonical {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) (he : exactFrontCheck s n f = true)
    {a : Witness} (ha : a ∈ f) {w : List Op} {x : State}
    (hw : run s State.initial w=some x) (hv : Actual s x (RealObjective.ofRat a.value)) :
    wordKey a.word ≤ wordKey w := by
  have hn := ((exact_frontier h he _).mp ⟨a,ha,rfl⟩).2
  obtain ⟨g,hg,hgv,hkey⟩ := outer_contains_nondominated h hw hv hn
  have hge := actual_unique (exact_front_value h he hg) hgv
  have hga : g=a := WidthSearch.antichain_eq (exact_front_antichain he) hg ha
    (castWeak.mp (by rw [hge]; exact realWeak_refl _))
  rwa [hga] at hkey

/-- Physical rank: the real-valued components, then the same literal
shortlex tie breaker as the previous rational exact catalogue. -/
def realPrefix (a : RealObjective) : List ℝ :=
  [a.paper,a.paid,a.total,a.bias,a.residual]

def RealRankLE (a : RealObjective) (aw : List Op) (b : RealObjective) (bw : List Op) : Prop :=
  realPrefix a < realPrefix b ∨ (a=b ∧ wordKey aw ≤ wordKey bw)

def RatRankLE (a : Objective) (aw : List Op) (b : Objective) (bw : List Op) : Prop :=
  a.rankPrefix < b.rankPrefix ∨ (a=b ∧ wordKey aw ≤ wordKey bw)

instance (a : Objective) (aw : List Op) (b : Objective) (bw : List Op) :
    Decidable (RatRankLE a aw b bw) := by unfold RatRankLE; infer_instance

theorem real_rank_trans {a b c : RealObjective} {aw bw cw : List Op}
    (h : RealRankLE a aw b bw) (k : RealRankLE b bw c cw) : RealRankLE a aw c cw := by
  rcases h with h | ⟨rfl,h⟩
  · rcases k with k | ⟨rfl,k⟩
    · exact Or.inl (h.trans k)
    · exact Or.inl h
  · rcases k with k | ⟨rfl,k⟩
    · exact Or.inl k
    · exact Or.inr ⟨rfl,h.trans k⟩

theorem real_prefix_injective : Function.Injective realPrefix := by
  rintro ⟨p,n,b,r,t⟩ ⟨p',n',b',r',t'⟩ h
  simp [realPrefix] at h
  simp_all

theorem weak_lex {u v : List ℝ} (h : List.Forall₂ (· ≤ ·) u v)
    (hne : u ≠ v) : u < v := by
  induction h with
  | nil => exact (hne rfl).elim
  | @cons x y xs ys hxy htail ih =>
    rcases lt_or_eq_of_le hxy with hlt | rfl
    · exact List.Lex.rel hlt
    · exact List.Lex.cons (ih (fun h => hne (congrArg (List.cons x) h)))

theorem real_weak_rank {a b : RealObjective} {aw bw : List Op}
    (h : a.Weak b) (ht : a=b → wordKey aw ≤ wordKey bw) : RealRankLE a aw b bw := by
  by_cases he : a=b
  · exact Or.inr ⟨he,ht he⟩
  · have hf : List.Forall₂ (· ≤ ·) (realPrefix a) (realPrefix b) :=
      .cons (by exact_mod_cast h.1) (.cons (by exact_mod_cast h.2.1)
        (.cons h.2.2.2.2 (.cons h.2.2.1 (.cons h.2.2.2.1 .nil))))
    exact Or.inl (weak_lex hf (fun h => he (real_prefix_injective h)))

theorem cast_lex {u v : List ℚ} (h : u < v) :
    u.map (fun q => (q:ℝ)) < v.map (fun q => (q:ℝ)) := by
  change List.Lex (· < ·) u v at h
  induction h with
  | nil => exact List.Lex.nil
  | rel h => exact List.Lex.rel (Rat.cast_lt.mpr h)
  | cons h ih => exact List.Lex.cons ih

theorem ofRat_prefix (a : Objective) :
    realPrefix (RealObjective.ofRat a) = a.rankPrefix.map (fun q => (q:ℝ)) := by
  simp [realPrefix,Search.Objective.rankPrefix,RealObjective.ofRat]

theorem rat_rank_cast {a b : Objective} {aw bw : List Op}
    (h : RatRankLE a aw b bw) : RealRankLE (RealObjective.ofRat a) aw (RealObjective.ofRat b) bw := by
  rcases h with h | ⟨rfl,h⟩
  · exact Or.inl (by simpa only [ofRat_prefix] using cast_lex h)
  · exact Or.inr ⟨rfl,h⟩

/-- A certified minimum rank doesn't require a fully exact frontier. All
competing outer candidates are either definitely refused or rank-separated
from the chosen upper, with a separate same-state tie case. -/
def CompetitorAfter (s : Settings) (n : ℕ) (chosen a : Witness) : Prop :=
  (chosen.state=a.state ∧ wordKey chosen.word ≤ wordKey a.word) ∨
    RatRankLE chosen.value chosen.word (sampledLower s a.state n) a.word

instance (s : Settings) (n : ℕ) (chosen a : Witness) :
    Decidable (CompetitorAfter s n chosen a) := by unfold CompetitorAfter; infer_instance

inductive Decision
  | unresolved
  | refused
  | chosen (w : Witness)
  deriving DecidableEq, Repr

def decisionCheck (s : Settings) (n : ℕ) (f : List Witness) : Decision → Bool
  | .unresolved => true
  | .refused => f.all fun a => decide (s.tolerance < (sampledLower s a.state n).total)
  | .chosen c =>
    decide (c∈f ∧ c.value.total ≤ s.tolerance) &&
    (f.all fun a => decide (s.tolerance < (sampledLower s a.state n).total ∨ CompetitorAfter s n c a))

theorem competitor_rank {s : Settings} {n : ℕ} {a c : Witness} {av cv : RealObjective}
    (h : CompetitorAfter s n c a)
    (ha : Actual s a.state av) (hc : Actual s c.state cv)
    (hl : (RealObjective.ofRat (sampledLower s a.state n)).Weak av)
    (hu : cv.Weak (RealObjective.ofRat c.value)) : RealRankLE cv c.word av a.word := by
  rcases h with ⟨he,hw⟩ | hr
  · exact Or.inr ⟨actual_unique (he ▸ hc) ha,hw⟩
  · exact real_rank_trans (real_weak_rank hu (fun _ => le_rfl))
      (real_rank_trans (rat_rank_cast hr) (real_weak_rank hl (fun _ => le_rfl)))

theorem selected_robust_optimal {s : Settings} {n : ℕ} {b : Book} {f : List Witness} {c : Witness}
    (h : Certificate s n b f) (hc : decisionCheck s n f (.chosen c) = true) :
    run s State.initial c.word=some c.state ∧ Robust s c.word ∧
      ∃ cv, Actual s c.state cv ∧
        ∀ w x v, run s State.initial w=some x → Actual s x v → Robust s w →
          RealRankLE cv c.word v w := by
  simp only [decisionCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hcw,hcu⟩ := front_bound h hc.1.1
  obtain ⟨cv,hcv⟩ := actual_exists h.config hcw
  have hcu' := (actual_refined h.config hcw hcv n).2
  rw [← hcu] at hcu'
  have ht : cv.total ≤ (s.tolerance:ℝ) :=
    hcu'.2.2.2.2.trans (by change (c.value.total:ℝ) ≤ (s.tolerance:ℝ); exact_mod_cast hc.1.2)
  refine ⟨hcw,(actual_robust_iff h.config hcw hcv).mpr ht,cv,hcv,?_⟩
  intro w x v hw hv hr
  obtain ⟨a,ha,av,hav,hd,htie⟩ := outer_cover h hw hv
  have haw := (front_bound h ha).1
  have hal := actual_sampled_lower h.config haw hav n
  have hvt := (actual_robust_iff h.config hw hv).mp hr
  have halt : (sampledLower s a.state n).total ≤ s.tolerance := by
    have hh : ((sampledLower s a.state n).total:ℝ) ≤ (s.tolerance:ℝ) :=
      hal.2.2.2.2.trans (hd.2.2.2.2.trans hvt)
    exact_mod_cast hh
  rcases hc.2 a ha with href | hafter
  · exact (not_lt_of_ge halt href).elim
  · exact real_rank_trans (competitor_rank hafter hav hcv hal hcu') (real_weak_rank hd htie)

/-- A safely feasible witness remains a useful certificate even if the
relative order of unresolved competitors is not established. -/
theorem retained_robust {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) {a : Witness} (ha : a ∈ f)
    (ht : a.value.total ≤ s.tolerance) : Robust s a.word := by
  obtain ⟨hw,hu⟩ := front_bound h ha
  obtain ⟨v,hv⟩ := actual_exists h.config hw
  have hupper := (actual_refined h.config hw hv n).2
  rw [← hu] at hupper
  apply (actual_robust_iff h.config hw hv).mpr
  exact hupper.2.2.2.2.trans (by change (a.value.total:ℝ) ≤ (s.tolerance:ℝ); exact_mod_cast ht)

theorem refused_all {s : Settings} {n : ℕ} {b : Book} {f : List Witness}
    (h : Certificate s n b f) (hc : decisionCheck s n f .refused = true)
    {w : List Op} {x : State} (hw : run s State.initial w=some x) : ¬ Robust s w := by
  intro hr
  obtain ⟨v,hv⟩ := actual_exists h.config hw
  obtain ⟨a,ha,av,hav,hd,_⟩ := outer_cover h hw hv
  have hal := actual_sampled_lower h.config (front_bound h ha).1 hav n
  have hvt := (actual_robust_iff h.config hw hv).mp hr
  have hle : (sampledLower s a.state n).total ≤ s.tolerance := by
    have hh : ((sampledLower s a.state n).total:ℝ) ≤ (s.tolerance:ℝ) :=
      hal.2.2.2.2.trans (hd.2.2.2.2.trans hvt)
    exact_mod_cast hh
  have hlt : s.tolerance < (sampledLower s a.state n).total :=
    of_decide_eq_true (List.all_eq_true.mp hc a ha)
  exact (not_lt_of_ge hle) hlt

end IntervalCatalogue
end Fujimoto.Calibration.WidthSearch
end
