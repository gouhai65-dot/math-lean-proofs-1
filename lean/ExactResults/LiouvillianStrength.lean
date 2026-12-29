module

public import ExactResults.LiouvillianRelativeRank
public import ExactResults.LiouvillianDomains

/-!
# The relative Schanuel inequalities characterize the covered subfields

The ambient field is the closure of all finite graphs attaining equality.
We also identify it with the top of the complete lattice.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianStrength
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
open ExactResults.LiouvillianDomains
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
open ExactResults.LiouvillianRelativeRank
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

open Cardinal Set Algebra Submodule

def Strong (K : CField) : Prop :=
  ∀ U : Directions, Module.rank ℚ U < ℵ₀ →
    Module.rank ℚ U ≤ relativeRank K (graphOf U : Set ℂ) + Module.rank ℚ (traceIn U K)

def balancedField : CField := graphJoin Balanced

variable {K : CField} {U V : Directions}

theorem balancedField_covered (sc : SC) : Covered balancedField :=
  graphJoin_covered sc fun _ h ↦ h

theorem covered_le_balancedField (hk : Covered K) : K ≤ balancedField := by
  intro a ha
  obtain ⟨V, hv, hs, _⟩ := hk {a} (finite_singleton _) (singleton_subset_iff.mpr ha)
  exact le_graphJoin (P := Balanced) hv (singleton_subset_iff.mp hs)

theorem domain_top_val (sc : SC) : (⊤ : Domain sc).val = balancedField :=
  le_antisymm (covered_le_balancedField (⊤ : Domain sc).covered)
    (show (⟨balancedField, closed_closure _, expLogClosed_closure _,
      balancedField_covered sc⟩ : Domain sc) ≤ ⊤ from le_top)

theorem descend_graph (hk : Covered K) (hf : Module.rank ℚ U < ℵ₀) {s : Set ℂ}
    (h : graphOf U ≤ hull K s) :
    ∃ V, Balanced V ∧ graphOf V ≤ K ∧ graphOf U ≤ hull (graphOf V) s := by
  obtain ⟨ι, z, _, hs, he⟩ := directions_basis U
  have : Finite ι := mk_lt_aleph0_iff.mp (he.trans_lt hf)
  rw [← hs, graphOf_span] at h ⊢
  obtain ⟨u, hu, huK, hm⟩ := hull_finite_coefficients K s
    ((finite_range z).union (finite_range (Complex.exp ∘ z)))
    ((subset_hull Qbar (range z ∪ range (Complex.exp ∘ z))).trans h)
  obtain ⟨V, hv, hle, hV⟩ := hk u hu huK
  have h₁ := hull_le (graphOf_closed V) (qbar_le (graphOf_closed V)) hle
  exact ⟨_, hv, hV, hull_le (closed_hull ..) (qbar_le (closed_hull ..))
    (hm.trans (hull_mono h₁ le_rfl))⟩

theorem covered_strong (sc : SC) (hk : Covered K) : Strong K := by
  intro U hf
  obtain ⟨ι, w, he, hs⟩ := relativeRank_basis K (graphOf U : Set ℂ)
  obtain ⟨V, hv, hV, h⟩ := descend_graph hk hf (show graphOf U ≤ hull K (range w) from hs)
  have hint : U ⊓ V ≤ traceIn U K :=
    fun _ ha ↦ ⟨ha.1, hV (graphOf_pair ha.2).1⟩
  have hid := Submodule.rank_sup_add_rank_inf_eq U V
  have hf' : Module.rank ℚ (U ⊔ V : Directions) < ℵ₀ := by
    apply lt_of_le_of_lt (self_le_add_right _ (Module.rank ℚ (U ⊓ V : Directions)))
    rw [hid]
    exact add_lt_aleph0 hf hv.1
  have hsup : graphOf (U ⊔ V) ≤ hull (graphOf V) (range w) := by
    rw [graphOf_sup]
    exact hull_le (closed_hull ..) (base_le_hull ..) h
  have hb := (sc_space sc hf').trans (abs_trdeg_mono hsup)
  rw [hull_trdeg, hv.2] at hb
  rw [← he]
  apply (add_le_add_iff_of_lt_aleph0 hv.1).mp
  rw [← hid]
  refine (add_le_add (hb.trans (add_le_add le_rfl (adjoin_rank_bound _ _)))
    (Submodule.rank_mono hint)).trans ?_
  exact le_of_eq (by ac_rfl)

theorem strong_graph_trace (sc : SC) (hk : Strong K) (hc : Closed K) (he : ExpLogClosed K)
    (hu : Balanced U) : Balanced (traceIn U K) ∧ graphOf U ⊓ K = graphOf (traceIn U K) := by
  let B := graphOf U ⊓ K
  let D := traceIn U K
  have hB : Closed B := closed_inter (graphOf_closed U) hc
  have hF : graphOf D ≤ B := le_inf (graphOf_mono inf_le_left) (trace_field_le hc he)
  have hf : Module.rank ℚ D < ℵ₀ := (Submodule.rank_mono (show D ≤ U from inf_le_left)).trans_lt hu.1
  have h₁ := sc_space sc hf
  obtain ⟨ι, w, hr, hw⟩ := relative_basis (show B ≤ graphOf U from inf_le_left)
    (graphOf_closed _) (hu.2.trans_lt hu.1)
  have hh : graphOf U ≤ hull K (range w) := hw.ge.trans (hull_mono inf_le_right le_rfl)
  have hh' := (hk U hu.1).trans (add_le_add (relativeRank_le (s := (graphOf U : Set ℂ)) hh) le_rfl)
  have hb : trdeg ℚ B ≤ Module.rank ℚ D := by
    have hi : #ι < ℵ₀ := (self_le_add_left _ _).trans_lt (hr.symm.trans_lt (hu.2.trans_lt hu.1))
    apply (add_le_add_iff_of_lt_aleph0 hi).mp
    rw [← hr, hu.2, add_comm (Module.rank ℚ D)]
    exact hh'
  have h₂ := abs_trdeg_mono hF
  exact ⟨⟨hf, le_antisymm (h₂.trans hb) h₁⟩, (closed_eq_of_trdeg (graphOf_closed _) hB hF
    (le_antisymm h₂ (hb.trans h₁)) (hb.trans_lt hf)).symm⟩

theorem strong_covered (sc : SC) (h : K ≤ balancedField)
    (hc : Closed K) (he : ExpLogClosed K) (hk : Strong K) : Covered K := by
  intro t ht hs
  obtain ⟨U, hu, hU, _⟩ := balancedField_covered sc t ht (hs.trans h)
  obtain ⟨hd, hD⟩ := strong_graph_trace sc hk hc he hu
  exact ⟨_, hd, fun _ ha ↦ hD.le ⟨hU ha, hs ha⟩, hD.ge.trans inf_le_right⟩

theorem strong_iff_covered (sc : SC) (h : K ≤ balancedField) (hc : Closed K)
    (he : ExpLogClosed K) : Strong K ↔ Covered K :=
  ⟨strong_covered sc h hc he, covered_strong sc⟩

theorem domain_strong {sc : SC} (X : Domain sc) : Strong X.val :=
  covered_strong sc X.covered

end ExactResults.LiouvillianStrength
