module

public import ExactResults.LiouvillianClosure

/-!
# Finite exponential-logarithmic towers and arbitrary seed sets

Every log branch is included by using the fibre of the exponential.  Only
strict adjunctions are recorded. The directed-union proof is unconditional.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianTower
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure

open Set Cardinal Algebra

/-- a is the argument of exp. Of (a, exp a), the missing entry is b. -/
def Step (K : CField) (a b : ℂ) : Prop :=
  (a ∈ K ∧ b = Complex.exp a) ∨ (Complex.exp a ∈ K ∧ b = a)

inductive Tower (B : CField) : CField → Prop
  | start : Tower B B
  | extend {K : CField} {a b : ℂ} (earlier : Tower B K)
      (step : Step K a b) (strict : b ∉ K) : Tower B (hull K {b})

/-- Allow finitely many seeds from S, then take a finite strict tower. -/
def Reach (S : Set ℂ) (K : CField) : Prop :=
  ∃ t : Set ℂ, t ⊆ S ∧ t.Finite ∧ Tower (hull Qbar t) K

def liouvillianClosure (S : Set ℂ) : CField := sSup {K | Reach S K}

abbrev L := liouvillianClosure ∅

def ExpLogClosed (K : CField) : Prop := ∀ x : ℂ, x ∈ K ↔ Complex.exp x ∈ K

/-- Closure under field operations, exp and all logarithms, before imposing
algebraic closedness. -/
def EL : CField := sInf {K | ExpLogClosed K}

variable {S T : Set ℂ} {A B K F : CField} {a b : ℂ}

theorem step_mono (hs : Step K a b) (h : K ≤ F) : Step F a b :=
  hs.imp (And.imp_left (h ·)) (And.imp_left (h ·))

theorem step_mem (hs : Step K a b) : a ∈ hull K {b} ∧ Complex.exp a ∈ hull K {b} := by
  have hb : b ∈ hull K {b} := subset_hull _ _ (mem_singleton b)
  rcases hs with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · exact ⟨base_le_hull K _ ha, hb⟩
  · exact ⟨hb, base_le_hull K _ ha⟩

theorem tower_le (h : Tower B K) : B ≤ K := by
  induction h with
  | start => exact le_rfl
  | extend _ _ _ ih => exact ih.trans (base_le_hull ..)

theorem tower_closed (hB : Closed B) (h : Tower B K) : Closed K := by
  cases h with
  | start => exact hB
  | extend => exact closed_hull ..

/-- Replay over a larger base, omitting exactly the steps that have become
redundant. This proves amalgamation for finite towers in the given ℂ. -/
theorem tower_replay (h : Tower B K) (hA : Closed A) (hF : Tower A F) (hBF : B ≤ F) :
    ∃ G, Tower A G ∧ F ≤ G ∧ K ≤ G := by
  induction h with
  | start => exact ⟨F, hF, le_rfl, hBF⟩
  | @extend M a b _ hs _ ih =>
    obtain ⟨G, hG, hFG, hMG⟩ := ih
    by_cases hb : b ∈ G
    · exact ⟨G, hG, hFG, hull_le (tower_closed hA hG) hMG (singleton_subset_iff.mpr hb)⟩
    · exact ⟨_, hG.extend (step_mono hs hMG) hb, hFG.trans (base_le_hull ..),
        hull_mono hMG le_rfl⟩

theorem reach_closed (h : Reach S K) : Closed K := by
  obtain ⟨_, _, _, ht⟩ := h
  exact tower_closed (closed_hull ..) ht

theorem reach_start (s : Set ℂ) (hs : s ⊆ S) (hf : s.Finite) : Reach S (hull Qbar s) :=
  ⟨s, hs, hf, .start⟩

theorem reach_nonempty (S : Set ℂ) : {K | Reach S K}.Nonempty :=
  ⟨_, reach_start _ (empty_subset _) finite_empty⟩

theorem reach_directed (S : Set ℂ) : DirectedOn (· ≤ ·) {K | Reach S K} := by
  rintro K ⟨s, hs, hfs, hK⟩ F ⟨t, ht, hft, hF⟩
  let A := hull Qbar (s ∪ t)
  obtain ⟨G, hG, hAG, hKG⟩ := tower_replay hK (closed_hull Qbar (s ∪ t)) Tower.start
    (hull_mono le_rfl subset_union_left)
  obtain ⟨H, hH, hGH, hFH⟩ := tower_replay hF (closed_hull ..) hG
    ((hull_mono le_rfl subset_union_right).trans hAG)
  exact ⟨H, ⟨_, union_subset hs ht, hfs.union hft, hH⟩, hKG.trans hGH, hFH⟩

theorem reach_le (h : Reach S K) : K ≤ liouvillianClosure S :=
  le_sSup (s := {K | Reach S K}) h

theorem mem_liouvillianClosure :
    a ∈ liouvillianClosure S ↔ ∃ K, Reach S K ∧ a ∈ K := by
  refine ⟨fun h ↦ ?_, by rintro ⟨K, hK, ha⟩; exact reach_le hK ha⟩
  have := (reach_nonempty S).to_subtype
  rw [liouvillianClosure, sSup_eq_iSup', ← SetLike.mem_coe,
    IntermediateField.coe_iSup_of_directed (reach_directed S).directed_val,
    mem_iUnion, Subtype.exists] at h
  obtain ⟨K, hK, ha⟩ := h
  exact ⟨K, hK, ha⟩

/-- Coefficients of an arbitrary polynomial occur in a common tower. -/
theorem finite_tower_cover (h : T.Finite) (ht : T ⊆ liouvillianClosure S) :
    ∃ K, Reach S K ∧ T ⊆ K := by
  induction T, h using Set.Finite.induction_on with
  | empty => exact ⟨_, reach_start _ (empty_subset _) finite_empty, empty_subset _⟩
  | @insert x t _ _ ih =>
    obtain ⟨hx, ht⟩ := insert_subset_iff.mp ht
    obtain ⟨K, hK, htK⟩ := ih ht
    obtain ⟨F, hF, hxF⟩ := mem_liouvillianClosure.mp hx
    obtain ⟨G, hG, hKG, hFG⟩ := reach_directed S K hK F hF
    exact ⟨G, hG, insert_subset_iff.mpr ⟨hFG hxF, htK.trans hKG⟩⟩

theorem step_into_closure (h : Reach S K) (hs : Step K a b) :
    b ∈ liouvillianClosure S := by
  by_cases hb : b ∈ K
  · exact reach_le h hb
  obtain ⟨t, ht, hf, hK⟩ := h
  exact reach_le (S := S) ⟨t, ht, hf, hK.extend hs hb⟩ (subset_hull _ _ (mem_singleton b))

theorem expLogClosed_closure (S : Set ℂ) : ExpLogClosed (liouvillianClosure S) := by
  intro x
  constructor
  · intro hx
    obtain ⟨K, hK, h⟩ := mem_liouvillianClosure.mp hx
    exact step_into_closure (a := x) hK (Or.inl ⟨h, rfl⟩)
  · intro hx
    obtain ⟨K, hK, h⟩ := mem_liouvillianClosure.mp hx
    exact step_into_closure (a := x) hK (Or.inr ⟨h, rfl⟩)

theorem seed_le (S : Set ℂ) : S ⊆ liouvillianClosure S := by
  intro x hx
  exact reach_le (reach_start {x} (singleton_subset_iff.mpr hx) (finite_singleton x))
    (subset_hull _ _ (mem_singleton x))

theorem closure_minimal (hc : Closed F) (he : ExpLogClosed F) (hs : S ⊆ F) :
    liouvillianClosure S ≤ F := by
  apply sSup_le
  rintro K ⟨s, hs', _, h⟩
  induction h with
  | start => exact hull_le hc (qbar_le hc) (hs'.trans hs)
  | @extend M a b _ h _ ih =>
    apply hull_le hc ih
    apply singleton_subset_iff.mpr
    rcases h with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
    · exact (he a).mp (ih ha)
    · exact (he _).mpr (ih ha)

theorem el_closed : ExpLogClosed EL := by
  intro x
  simp only [EL, IntermediateField.mem_sInf, Set.mem_ofPred_eq]
  exact ⟨fun h K hk ↦ (hk x).mp (h K hk), fun h K hk ↦ (hk x).mpr (h K hk)⟩

theorem el_le : EL ≤ L := sInf_le (s := {K | ExpLogClosed K}) (expLogClosed_closure _)

end ExactResults.LiouvillianTower
