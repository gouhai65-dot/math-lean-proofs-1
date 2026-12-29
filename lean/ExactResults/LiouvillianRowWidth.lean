module

public import ExactResults.LiouvillianRowPoints

/-!
# Exact one-round and serial criteria for a table

These tests only quantify over vertices in the target. They allow
arbitrary auxiliary graphs and all ordinary operations between rounds.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRowWidth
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
open ExactResults.LiouvillianRowPoints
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

open Set

variable {U : Directions} {ι : Type} {i : ι} {A B : Set ι}
variable (T : RowTable U ι)

def rowPrice (B A : Set ι) : ℕ :=
  dimQ (rowSource T A) - dimQ (rowSource T A ⊓ rowWindow T B)

def rowWidth (i : ι) : ℕ := rowPrice T (rowEarlier T i) (rowBelow T i)

variable [Finite ι] (sc : SC)

theorem row_price_graphCost (hB : RowIdeal T B) (A : Set ι) :
    graphCost (rowDomain T sc B) (rowSource T A) = rowPrice T B A := by
  rw [graphCost, row_observation_trace T sc hB (row_source_le T A), rowPrice]

theorem row_node_round (hi : rowPath T i i) (hB : RowIdeal T B) (r : ℕ) :
    rowDomain T sc (rowBelow T i) ≤ nextDomain (rowDomain T sc B) r ↔
      rowPrice T B (rowBelow T i) ≤ r := by
  rw [node_one_system (row_node T sc hi), row_system_exact T sc (row_below_ideal T i) hB,
    rowPrice]

theorem row_parallel (hA : RowIdeal T A) (hB : RowIdeal T B) (r : ℕ) :
    rowDomain T sc A ≤ nextDomain (rowDomain T sc B) r ↔
      ∀ i ∈ A, rowPrice T B (rowBelow T i) ≤ r := by
  constructor
  · intro h i hi
    exact (row_node_round T sc (hA i hi).1 hB r).mp
      ((row_domain_mono T sc (row_below_subset T hA hi)).trans h)
  · intro h
    by_contra hn
    obtain ⟨Z, hz, hp⟩ := node_separates hn
    obtain ⟨i, hi, he⟩ := row_node_cases T sc hA Z.property hz
    exact hp (he.ge.trans ((row_node_round T sc (hA i hi).1 hB r).mpr (h i hi)))

theorem row_width_cost (i : ι) :
    graphCost (rowDomain T sc (rowEarlier T i)) (rowSource T (rowBelow T i)) =
    rowWidth T i := row_price_graphCost T sc (row_earlier_ideal T i) _

theorem row_serial (hA : RowIdeal T A) (hB : RowIdeal T B) (r : ℕ) :
    rowDomain T sc A ≤ boundedDomain (rowDomain T sc B) r ↔
      ∀ i ∈ A, i ∉ B → rowWidth T i ≤ r := by
  rw [serial_exact]
  constructor
  · intro h i hi hn
    have he := (hA i hi).1
    rw [← row_width_cost T sc i]
    exact h _ (row_node T sc he) ((row_node_le_iff T sc he hA).mpr hi)
      (fun ht ↦ hn ((row_node_le_iff T sc he hB).mp ht)) _ _ (row_strict_past T sc he)
      (row_source_least T sc (row_below_ideal T i))
  · intro h Z hz hz' hn P V hp hv
    obtain ⟨i, hi, rfl⟩ := row_node_cases T sc hA hz hz'
    have he := (hA i hi).1
    have hk := row_strict_past T sc he
    have heq := le_antisymm (hp.2 _ hk.1) (hk.2 _ hp.1)
    rw [← heq, least_unique hv (row_source_least T sc (row_below_ideal T i)),
      row_width_cost T sc i]
    exact h i hi fun hb ↦ hn ((row_node_le_iff T sc he hB).mpr hb)

end ExactResults.LiouvillianRowWidth
