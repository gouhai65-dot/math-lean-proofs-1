module

public import ExactResults.LiouvillianRowField

/-!
# The cyclic part of a table of rows

Paths here have positive length. A lower set is represented before
contracting the strongly connected components. It consists of vertices on
cycles and is closed under passage to any reachable vertex on a cycle.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRowPaths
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
open ExactResults.LiouvillianRowField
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

open Relation Set Submodule

variable {U V W : Directions} {ι : Type} {i j k : ι} {a : ℂ} {A B : Set ι}
variable (T : RowTable U ι)

def rowEdge (i j : ι) : Prop := T.row i ∉ T.cut j

abbrev rowPath : ι → ι → Prop := TransGen (rowEdge T)

def rowPast (V : Directions) : Set ι :=
  {i | rowHit T V i ∧ rowPath T i i}

def RowIdeal (A : Set ι) : Prop :=
  ∀ i ∈ A, rowPath T i i ∧ ∀ j, rowPath T i j → rowPath T j j → j ∈ A

def rowSource (A : Set ι) : Directions :=
  span ℚ (T.row '' {j | ∃ i ∈ A, rowPath T i j})

def rowWindow (A : Set ι) : Directions :=
  U ⊓ ⨅ i, ⨅ (_ : ∃ j, rowPath T i j ∧ rowPath T j j ∧ j ∉ A), T.cut i

theorem row_past_mono (hv : V ≤ W) : rowPast T V ⊆ rowPast T W := by
  rintro i ⟨⟨a, ha, hn⟩, hi⟩
  exact ⟨⟨a, hv ha, hn⟩, hi⟩

theorem row_path_last (hp : rowPath T i j) :
    ∃ k, (k = i ∨ rowPath T i k) ∧ rowEdge T k j := by
  cases hp with
  | single h => exact ⟨_, .inl rfl, h⟩
  | tail h e => exact ⟨_, .inr h, e⟩

theorem row_path_next (hp : rowPath T i j) :
    ∃ k, rowEdge T i k ∧ (k = j ∨ rowPath T k j) := by
  induction hp using TransGen.head_induction_on with
  | single h => exact ⟨_, h, .inl rfl⟩
  | head h p _ => exact ⟨_, h, .inr p⟩

theorem row_hit_path (sc : SC) (hv : V ≤ U) (hb : Balanced V) (hi : rowHit T V i)
    (hp : rowPath T i j) : rowHit T V j := by
  induction hp with
  | single h => exact ⟨_, (table_balance T sc hv).mp hb _ hi, h⟩
  | tail _ h ih => exact ⟨_, (table_balance T sc hv).mp hb _ ih, h⟩

theorem row_past_ideal (sc : SC) (hv : V ≤ U) (hb : Balanced V) :
    RowIdeal T (rowPast T V) :=
  fun _ h ↦ ⟨h.2, fun _ p q ↦ ⟨row_hit_path T sc hv hb h.1 p, q⟩⟩

theorem row_window_mem :
    a ∈ rowWindow T A ↔ a ∈ U ∧
      ∀ i, a ∉ T.cut i → ∀ j, rowPath T i j → rowPath T j j → j ∈ A := by
  simp only [rowWindow, mem_inf, mem_iInf]
  constructor
  · intro h
    refine ⟨h.1, fun i hi j p q ↦ ?_⟩
    by_contra hn
    exact hi (h.2 i ⟨j, p, q, hn⟩)
  · rintro ⟨ha, h⟩
    refine ⟨ha, ?_⟩
    rintro i ⟨j, p, q, hn⟩
    by_contra hi
    exact hn (h i hi j p q)

theorem row_window_le (A : Set ι) : rowWindow T A ≤ U := inf_le_left

theorem row_window_balanced (sc : SC) (A : Set ι) : Balanced (rowWindow T A) := by
  apply (table_balance T sc (row_window_le T A)).mpr
  rintro i ⟨a, ha, hn⟩
  exact (row_window_mem T).mpr ⟨T.inside i, fun j hj k pk hk ↦
    ((row_window_mem T).mp ha).2 i hn k (TransGen.head hj pk) hk⟩

theorem row_window_saturated (sc : SC) (A : Set ι) : SaturatedIn (rowWindow T A) U := by
  apply (table_saturated T sc (row_window_le T A) (row_window_balanced T sc A)).mpr
  intro a ha hh
  refine (row_window_mem T).mpr ⟨ha, fun i hi j p q ↦ ?_⟩
  obtain ⟨k, hk, hkj⟩ := row_path_next T p
  exact ((row_window_mem T).mp (hh i hi)).2 k hk j (hkj.elim (fun h ↦ h.symm ▸ q) id) q

theorem row_window_past_le (A : Set ι) : rowPast T (rowWindow T A) ⊆ A := by
  rintro i ⟨⟨a, ha, hn⟩, hp⟩
  exact ((row_window_mem T).mp ha).2 i hn i hp hp

theorem row_le_window (sc : SC) (hv : V ≤ U) (hb : Balanced V) :
    V ≤ rowWindow T (rowPast T V) := by
  intro a ha
  exact (row_window_mem T).mpr ⟨hv ha, fun i hi _ p q ↦
    ⟨row_hit_path T sc hv hb ⟨a, ha, hi⟩ p, q⟩⟩

theorem row_source_le (A : Set ι) : rowSource T A ≤ U := by
  apply span_le.mpr
  rintro _ ⟨i, _, rfl⟩
  exact T.inside i

theorem row_source_mem (hi : i ∈ A) (hp : rowPath T i j) :
    T.row j ∈ rowSource T A :=
  subset_span (mem_image_of_mem T.row (show j ∈ {j | ∃ i ∈ A, rowPath T i j}
    from ⟨i, hi, hp⟩))

theorem row_source_hit (hj : rowHit T (rowSource T A) j) : ∃ i ∈ A, rowPath T i j := by
  by_contra hn
  have hle : rowSource T A ≤ T.cut j := by
    apply span_le.mpr
    rintro _ ⟨k, ⟨i, hi, hik⟩, rfl⟩
    by_contra he
    exact hn ⟨i, hi, TransGen.tail hik he⟩
  obtain ⟨a, ha, h⟩ := hj
  exact h (hle ha)

theorem row_source_balanced (sc : SC) (A : Set ι) : Balanced (rowSource T A) := by
  apply (table_balance T sc (row_source_le T A)).mpr
  intro j hj
  obtain ⟨_, hi, p⟩ := row_source_hit T hj
  exact row_source_mem T hi p

theorem row_source_past (hA : RowIdeal T A) : rowPast T (rowSource T A) = A := by
  apply Set.Subset.antisymm
  · rintro j ⟨h, hj⟩
    obtain ⟨i, hi, p⟩ := row_source_hit T h
    exact (hA i hi).2 j p hj
  · intro i hi
    have hp := (hA i hi).1
    obtain ⟨k, hk, he⟩ := row_path_last T hp
    have p : rowPath T i k := hk.elim (fun e ↦ e.symm ▸ hp) id
    exact ⟨⟨_, row_source_mem T hi p, he⟩, hp⟩

theorem row_source_le_self (sc : SC) (hv : V ≤ U) (hb : Balanced V) :
    rowSource T (rowPast T V) ≤ V := by
  apply span_le.mpr
  rintro _ ⟨j, ⟨i, hi, p⟩, rfl⟩
  exact (table_balance T sc hv).mp hb j (row_hit_path T sc hv hb hi.1 p)

end ExactResults.LiouvillianRowPaths
