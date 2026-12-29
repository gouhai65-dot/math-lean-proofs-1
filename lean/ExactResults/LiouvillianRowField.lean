module

public import ExactResults.LiouvillianObservation

/-!
# Additive coordinates and the test by rational rows

The finite table is specified only on exponential endpoints over additive
projections. Balance, ordinary closure and all costs are derived separately.
The construction of the table by divisors and ramification is in the paper.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRowField
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianAnyMeet
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianBlock
open ExactResults.LiouvillianBlockProjection
open ExactResults.LiouvillianCharacter
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCost
open ExactResults.LiouvillianCovered
open ExactResults.LiouvillianDiamond
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianDisjoint
open ExactResults.LiouvillianDisjointBase
open ExactResults.LiouvillianDomains
open ExactResults.LiouvillianDownsets
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianGraphJoin
open ExactResults.LiouvillianLayer
open ExactResults.LiouvillianLeast
open ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianMixedPower
open ExactResults.LiouvillianNoDiagonal
open ExactResults.LiouvillianNodes
open ExactResults.LiouvillianObservation
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianProjection
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianRelativeRank
open ExactResults.LiouvillianRoundField
open ExactResults.LiouvillianSchedule
open ExactResults.LiouvillianScheduleField
open ExactResults.LiouvillianShift
open ExactResults.LiouvillianSimple
open ExactResults.LiouvillianStrength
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

open Cardinal Algebra Set Submodule

def additiveField (V : Directions) : CField := hull Qbar (V : Set ℂ)

variable {U V W : Directions} {K : CField} {a : ℂ}

theorem additiveField_closed (V : Directions) : Closed (additiveField V) := closed_hull ..

theorem additiveField_mem (ha : a ∈ V) : a ∈ additiveField V := subset_hull _ _ ha

theorem additiveField_le (hc : Closed K) (h : V ≤ space K) : additiveField V ≤ K :=
  hull_le hc (qbar_le hc) h

theorem additiveField_in_graph (V : Directions) : additiveField V ≤ graphOf V :=
  additiveField_le (graphOf_closed _) fun _ h ↦ (graphOf_pair h).1

theorem additive_adjoin_bound (K : CField) (V : Directions) :
    trdeg ℚ (hull K (V : Set ℂ)) ≤ trdeg ℚ K + Module.rank ℚ V := by
  obtain ⟨ι, z, _, hz, hr⟩ := directions_basis V
  have h : V ≤ space (hull K (range z)) := by
    rw [← hz]
    exact span_le.mpr (subset_hull ..)
  apply (abs_trdeg_mono (hull_le (closed_hull ..) (base_le_hull K _) h)).trans
  rw [hull_trdeg, ← hr]
  exact add_le_add le_rfl (adjoin_rank_bound K z)

theorem additiveField_bound (V : Directions) :
    trdeg ℚ (additiveField V) ≤ Module.rank ℚ V := by
  have hh := additive_adjoin_bound Qbar V
  rw [trdeg_eq_zero (R := ℚ) (A := Qbar), zero_add] at hh
  exact hh

theorem additive_graph_of_exp (sc : SC) (h : Module.rank ℚ U < ℵ₀)
    (he : ∀ a ∈ U, Complex.exp a ∈ additiveField U) : AdditiveGraph U := by
  have hg : graphOf U ≤ additiveField U :=
    graphOf_le (additiveField_closed _) fun a ha ↦ ⟨additiveField_mem ha, he a ha⟩
  exact ⟨⟨h, le_antisymm ((abs_trdeg_mono hg).trans (additiveField_bound U))
    (sc_space sc h)⟩, hg⟩

theorem additive_subrank (h : AdditiveGraph U) (hv : V ≤ U) :
    trdeg ℚ (additiveField V) = Module.rank ℚ V := by
  obtain ⟨W, hw, hs, hd⟩ := inside_complement hv
  have hu : U ≤ space (hull (additiveField V) (W : Set ℂ)) :=
    hs.ge.trans (sup_le (fun _ ha ↦ base_le_hull _ _ (additiveField_mem ha)) (subset_hull ..))
  have hle := h.2.trans (additiveField_le (closed_hull ..) hu)
  have hr := (abs_trdeg_mono hle).trans (additive_adjoin_bound _ _)
  rw [h.1.2, ← hd] at hr
  exact le_antisymm (additiveField_bound V)
    ((add_le_add_iff_of_lt_aleph0 ((rank_mono hw).trans_lt h.1.1)).mp hr)

theorem additive_subfield (h : AdditiveGraph U) (hv : V ≤ U) (hb : Balanced V) :
    graphOf V = additiveField V :=
  (closed_eq_of_trdeg (additiveField_closed _) (graphOf_closed _) (additiveField_in_graph _)
    ((additive_subrank h hv).trans hb.2.symm) (hb.2.trans_lt hb.1)).symm

theorem additive_submem (h : AdditiveGraph U) (hv : V ≤ U) (ha : a ∈ U)
    (hx : a ∈ additiveField V) : a ∈ V := by
  by_contra hn
  have hg : grow V a ≤ space (additiveField V) :=
    grow_le (fun _ hh ↦ additiveField_mem hh) hx
  have hr := abs_trdeg_mono (additiveField_le (additiveField_closed V) hg)
  rw [additive_subrank h (grow_le hv ha), additive_subrank h hv, grow_rank hn, add_comm] at hr
  have hm : (1 : Cardinal) ≤ 0 :=
    (add_le_add_iff_of_lt_aleph0 ((rank_mono hv).trans_lt h.1.1)).mp (by rwa [zero_add])
  exact one_ne_zero (le_bot_iff.mp hm)

structure RowTable (U : Directions) (ι : Type) where
  cut : ι → Directions
  row : ι → ℂ
  small : Module.rank ℚ U < ℵ₀
  inside : ∀ i, row i ∈ U
  test : ∀ {S : Directions}, S ≤ U → ∀ a ∈ U,
    Complex.exp a ∈ additiveField S ↔ ∀ i, a ∉ cut i → row i ∈ S

variable {ι : Type} (T : RowTable U ι)

def rowHit (V : Directions) (i : ι) : Prop := ∃ a ∈ V, a ∉ T.cut i

include T in
theorem table_additive (sc : SC) : AdditiveGraph U := by
  exact additive_graph_of_exp sc T.small fun a ha ↦
    (T.test le_rfl a ha).mpr fun i _ ↦ T.inside i

theorem table_balance (sc : SC) (hv : V ≤ U) :
    Balanced V ↔ ∀ i, rowHit T V i → T.row i ∈ V := by
  constructor
  · rintro hb i ⟨a, ha, hn⟩
    have he := (graphOf_pair ha).2
    rw [additive_subfield (table_additive T sc) hv hb] at he
    exact (T.test hv a (hv ha)).mp he i hn
  · intro h
    apply (additive_graph_of_exp sc ((rank_mono hv).trans_lt T.small) ?_).1
    exact fun a ha ↦ (T.test hv a (hv ha)).mpr fun i hn ↦ h i ⟨a, ha, hn⟩

theorem table_saturated (sc : SC) (hv : V ≤ U) (hb : Balanced V) :
    SaturatedIn V U ↔ ∀ a ∈ U, (∀ i, a ∉ T.cut i → T.row i ∈ V) → a ∈ V := by
  have he := additive_subfield (table_additive T sc) hv hb
  constructor
  · intro h a ha hy
    apply h a ha
    exact .inr (he.ge ((T.test hv a ha).mpr hy))
  · rintro h a ha (hx | hy)
    · exact additive_submem (table_additive T sc) hv ha (he.le hx)
    · exact h a ha ((T.test hv a ha).mp (he.le hy))

end ExactResults.LiouvillianRowField
