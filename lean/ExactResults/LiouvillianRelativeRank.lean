module

public import ExactResults.LiouvillianCovered

/-!
# Relative transcendence rank over an arbitrary complex subfield

Compare it with the number of parameters sufficient up to algebraic closure.
For a possibly infinite base, an algebraic dependence needs only finitely
many coefficients. No cancellation of infinite absolute ranks is used.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRelativeRank
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianBlock
open ExactResults.LiouvillianBlockProjection
open ExactResults.LiouvillianCharacter
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCovered
open ExactResults.LiouvillianDiamond
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianDisjoint
open ExactResults.LiouvillianDisjointBase
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianGraphJoin
open ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianMixedPower
open ExactResults.LiouvillianNoDiagonal
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianProjection
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianRoundField
open ExactResults.LiouvillianSchedule
open ExactResults.LiouvillianScheduleField
open ExactResults.LiouvillianShift
open ExactResults.LiouvillianTangent
open ExactResults.LiouvillianTangentAnalytic
open ExactResults.LiouvillianTangentFields
open ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianTensorDomain
open ExactResults.LiouvillianThreshold
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTrace
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTriangle

open Algebra Cardinal Set

variable {K F B : CField} {s t : Set ℂ} {ι : Type}

def relativeRank (K : CField) (s : Set ℂ) : Cardinal :=
  trdeg K (IntermediateField.adjoin K s)

theorem relativeRank_le {z : ι → ℂ} (h : s ⊆ hull K (range z)) : relativeRank K s ≤ #ι := by
  have hle : IntermediateField.adjoin K s ≤
      (algebraicClosure (IntermediateField.adjoin K (range z)) ℂ).restrictScalars K :=
    IntermediateField.adjoin_le_iff.mpr h
  refine (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion hle).injective).trans ?_
  change trdeg K (algebraicClosure (IntermediateField.adjoin K (range z)) ℂ) ≤ _
  rw [← trdeg_add_eq K (IntermediateField.adjoin K (range z)), trdeg_eq_zero
    (R := IntermediateField.adjoin K (range z)), add_zero]
  exact adjoin_rank_bound K z

theorem relativeRank_basis (K : CField) (s : Set ℂ) :
    ∃ (κ : Type) (w : κ → ℂ), #κ = relativeRank K s ∧ s ⊆ hull K (range w) := by
  let E := IntermediateField.adjoin K s
  obtain ⟨κ, v, hv⟩ := exists_isTranscendenceBasis' K E
  let w : κ → ℂ := E.val ∘ v
  refine ⟨κ, w, hv.cardinalMk_eq_trdeg, ?_⟩
  let R := IntermediateField.adjoin K (range v)
  let T := IntermediateField.adjoin K (range w)
  have hle : R ≤ T.comap E.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin K (range w) (mem_range_self i)
  let f : R →+* T := (E.val.toRingHom.comp R.subtype).codRestrict T.toSubring fun a ↦ hle a.2
  let : Algebra R T := f.toAlgebra
  have : IsScalarTower R T ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic R E := hv.isAlgebraic_field
  intro a ha
  let u : E := ⟨a, IntermediateField.subset_adjoin K _ ha⟩
  have hx : IsAlgebraic R u := Algebra.IsAlgebraic.isAlgebraic u
  have he : IsAlgebraic R a := hx.algHom (IsScalarTower.toAlgHom R E ℂ)
  exact mem_hull.mpr (he.tower_top T)

theorem directed_closed {P : CField → Prop} (hn : {K | P K}.Nonempty)
    (hd : DirectedOn (· ≤ ·) {K | P K}) (hc : ∀ K, P K → Closed K) :
    Closed (sSup {K | P K}) ∧
      ∀ t : Set ℂ, t.Finite → t ⊆ (sSup {K : CField | P K} : CField) → ∃ F, P F ∧ t ⊆ F := by
  have cov : ∀ t : Set ℂ, t.Finite → t ⊆ (sSup {K : CField | P K} : CField) → ∃ F, P F ∧ t ⊆ F := by
    intro t ht hs
    induction t, ht using Set.Finite.induction_on with
    | empty => exact ⟨_, hn.choose_spec, empty_subset _⟩
    | @insert a t _ _ ih =>
      obtain ⟨ha, ht⟩ := insert_subset_iff.mp hs
      obtain ⟨B, hb, ht'⟩ := ih ht
      have := hn.to_subtype
      rw [sSup_eq_iSup',
        IntermediateField.coe_iSup_of_directed hd.directed_val, mem_iUnion, Subtype.exists] at ha
      obtain ⟨A, ha', ha⟩ := ha
      obtain ⟨C, hC, hA, hB⟩ := hd A ha' B hb
      exact ⟨C, hC, insert_subset_iff.mpr ⟨hA ha, ht'.trans hB⟩⟩
  refine ⟨?_, cov⟩
  intro a ha
  by_contra nh
  apply (algebraicIndependent_iff_transcendental.mp
    (independent_of_cover (F := sSup {K | P K}) (x := ![a]) P ?_ ?_)) ha
  · intro t ht hs
    obtain ⟨B, hb, h⟩ := cov t ht hs
    exact ⟨B, hb, le_sSup (s := {K | P K}) hb, h⟩
  · intro B hb
    apply algebraicIndependent_iff_transcendental.mpr
    exact fun h ↦ nh (le_sSup (s := {K | P K}) hb (hc B hb h))

theorem hull_finite_coefficients (K : CField) (s : Set ℂ)
    (ht : t.Finite) (h : t ⊆ hull K s) :
    ∃ u : Set ℂ, u.Finite ∧ u ⊆ K ∧ t ⊆ hull (hull Qbar u) s := by
  let P : CField → Prop := fun F ↦ ∃ u : Set ℂ, u.Finite ∧ u ⊆ K ∧ F = hull (hull Qbar u) s
  have hn : {F | P F}.Nonempty := ⟨_, ∅, finite_empty, empty_subset _, rfl⟩
  have hd : DirectedOn (· ≤ ·) {F | P F} := by
    rintro _ ⟨u, hu, hu', rfl⟩ _ ⟨v, hv, hv', rfl⟩
    exact ⟨_, ⟨u ∪ v, hu.union hv, union_subset hu' hv', rfl⟩,
      hull_mono (hull_mono le_rfl subset_union_left) le_rfl,
      hull_mono (hull_mono le_rfl subset_union_right) le_rfl⟩
  obtain ⟨hc, cov⟩ := directed_closed hn hd (by rintro _ ⟨_, _, _, rfl⟩; exact closed_hull ..)
  have hle : hull K s ≤ sSup {F | P F} := by
    apply hull_le hc
    · intro a ha
      have hm : P (hull (hull Qbar {a}) s) :=
        ⟨_, finite_singleton a, singleton_subset_iff.mpr ha, rfl⟩
      exact le_sSup (s := {F | P F}) hm (base_le_hull _ _ (subset_hull _ _ (mem_singleton a)))
    · obtain ⟨F, hf⟩ := hn
      have hF := le_sSup hf
      obtain ⟨u, _, _, rfl⟩ := hf
      exact (subset_hull ..).trans hF
  obtain ⟨_, ⟨u, hu, h', rfl⟩, h''⟩ := cov t ht (h.trans hle)
  exact ⟨u, hu, h', h''⟩

end ExactResults.LiouvillianRelativeRank
