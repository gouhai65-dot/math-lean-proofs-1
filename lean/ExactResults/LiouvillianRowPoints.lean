module

public import ExactResults.LiouvillianRowDomains
public import ExactResults.LiouvillianSerial

/-!
# Cyclic components give all points of a finite interval

A vertex on a cycle determines its own lower set and strict past.
Vertices on the same component give the same point. Every point below
the ambient graph field is obtained in this way.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRowPoints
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
open ExactResults.LiouvillianRowCycles
open ExactResults.LiouvillianRowDomains
open ExactResults.LiouvillianRowField
open ExactResults.LiouvillianRowPaths
open ExactResults.LiouvillianSchedule
open ExactResults.LiouvillianScheduleField
open ExactResults.LiouvillianSerial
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

open Relation Set

variable {U : Directions} {ι : Type} {i j : ι} {A B : Set ι}
variable (T : RowTable U ι)

def rowBelow (i : ι) : Set ι :=
  {j | rowPath T i j ∧ rowPath T j j}

def rowEarlier (i : ι) : Set ι :=
  {j | j ∈ rowBelow T i ∧ ¬rowPath T j i}

theorem row_below_ideal (i : ι) : RowIdeal T (rowBelow T i) :=
  fun _ h ↦ ⟨h.2, fun _ p q ↦ ⟨h.1.trans p, q⟩⟩

theorem row_earlier_ideal (i : ι) : RowIdeal T (rowEarlier T i) :=
  fun j h ↦ ⟨h.1.2, fun _ p q ↦
    ⟨(row_below_ideal T i j h.1).2 _ p q, fun b ↦ h.2 (p.trans b)⟩⟩

theorem row_below_subset (hA : RowIdeal T A) (hi : i ∈ A) : rowBelow T i ⊆ A :=
  fun j h ↦ (hA i hi).2 j h.1 h.2

theorem row_earlier_max (hA : RowIdeal T A) (h : A ⊆ rowBelow T i)
    (hn : ¬rowBelow T i ⊆ A) : A ⊆ rowEarlier T i := by
  intro j hj
  exact ⟨h hj, fun p ↦ hn (row_below_subset T hA ((hA j hj).2 i p ((h hj).1.trans p)))⟩

variable [Finite ι] (sc : SC) {X Y : Domain sc}

theorem row_domain_cases (h : X ≤ generated sc (table_additive T sc).1) :
    ∃ A, RowIdeal T A ∧ rowDomain T sc A = X :=
  ⟨_, row_past_ideal T sc inf_le_left
    (covered_trace sc (table_additive T sc).1 X.covered X.expLog), row_domain_recover T sc h⟩

theorem row_strict_past (hi : rowPath T i i) :
    StrictPast (rowDomain T sc (rowEarlier T i)) (rowDomain T sc (rowBelow T i)) := by
  have hb := row_below_ideal T i
  have he := row_earlier_ideal T i
  constructor
  · refine lt_of_le_not_ge (row_domain_mono T sc fun _ h ↦ h.1) ?_
    intro h
    exact ((row_domain_le T sc hb he).mp h (show i ∈ rowBelow T i from ⟨hi, hi⟩)).2 hi
  · intro Z hz
    obtain ⟨A, hA, rfl⟩ := row_domain_cases T sc (hz.le.trans (row_domain_upper T sc _))
    exact row_domain_mono T sc (row_earlier_max T hA ((row_domain_le T sc hA hb).mp hz.le)
      (fun h ↦ hz.not_ge (row_domain_mono T sc h)))

theorem row_node (hi : rowPath T i i) : IsNode (rowDomain T sc (rowBelow T i)) :=
  ⟨generated_principal sc _, _, row_strict_past T sc hi⟩

theorem row_node_le_iff (hi : rowPath T i i) (hA : RowIdeal T A) :
    rowDomain T sc (rowBelow T i) ≤ rowDomain T sc A ↔ i ∈ A := by
  rw [row_domain_le T sc (row_below_ideal T i) hA]
  exact ⟨fun h ↦ h ⟨hi, hi⟩, row_below_subset T hA⟩

theorem row_node_cases (hA : RowIdeal T A) (hx : IsNode X) (h : X ≤ rowDomain T sc A) :
    ∃ i ∈ A, rowDomain T sc (rowBelow T i) = X := by
  obtain ⟨B, hB, rfl⟩ := row_domain_cases T sc (h.trans (row_domain_upper T sc _))
  obtain ⟨P, hp, hm⟩ := hx.2
  obtain ⟨C, hC, rfl⟩ := row_domain_cases T sc (hp.le.trans (row_domain_upper T sc _))
  obtain ⟨i, hi, hn⟩ := Set.not_subset.mp
    (show ¬ B ⊆ C from fun h' ↦ hp.not_ge (row_domain_mono T sc h'))
  have hi' := (hB i hi).1
  have hz := (row_node_le_iff T sc hi' hB).mpr hi
  refine ⟨i, (row_domain_le T sc hB hA).mp h hi, ?_⟩
  exact hz.eq_or_lt.resolve_right fun he ↦ hn ((row_node_le_iff T sc hi' hC).mp (hm _ he))

theorem row_node_equal (hi : rowPath T i i) (hj : rowPath T j j) :
    rowDomain T sc (rowBelow T i) = rowDomain T sc (rowBelow T j) ↔
    rowPath T i j ∧ rowPath T j i := by
  rw [le_antisymm_iff, row_node_le_iff T sc hi (row_below_ideal T j),
    row_node_le_iff T sc hj (row_below_ideal T i)]
  exact ⟨fun h ↦ ⟨h.2.1, h.1.1⟩, fun h ↦ ⟨⟨h.2, hi⟩, h.1, hj⟩⟩

end ExactResults.LiouvillianRowPoints
