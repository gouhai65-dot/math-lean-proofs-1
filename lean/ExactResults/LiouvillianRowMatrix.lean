module

public import ExactResults.LiouvillianRowWidth

/-!
# Ranks of actual rational submatrices

When the cuts are kernels of linear functionals, the prices are ordinary
row ranks of submatrices of the pairing matrix. Extending the selected
rows by zeros outside the selected columns keeps one common codomain.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRowMatrix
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
open ExactResults.LiouvillianRowWidth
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

open Cardinal Set Submodule
open scoped Classical

variable {U V : Directions} {ι : Type} {i j : ι} {A B : Set ι}

theorem restricted_rank (V : Directions) (f : ℂ →ₗ[ℚ] (ι → ℚ)) :
    Module.rank ℚ (V.map f) + Module.rank ℚ (V ⊓ f.ker : Directions) = Module.rank ℚ V := by
  have he := (f.comp V.subtype).rank_range_add_rank_ker
  rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp,
    (V.equivSubtypeMap (f.ker.comap V.subtype)).rank_eq, map_comap_subtype] at he
  exact he

theorem restricted_dim (h : Module.rank ℚ V < ℵ₀) (f : ℂ →ₗ[ℚ] (ι → ℚ)) :
    dimQ V - dimQ (V ⊓ f.ker) = Module.finrank ℚ (V.map f) := by
  have he := restricted_rank V f
  have hl := (self_le_add_right _ _).trans_lt (he.trans_lt h)
  have hr := (rank_mono (show V ⊓ f.ker ≤ V from inf_le_left)).trans_lt h
  rw [dimQ, dimQ, ← he, toNat_add hl hr, Nat.add_sub_cancel]
  rfl

def rowColumns (L : ι → ℂ →ₗ[ℚ] ℚ) (O : Set ι) : ℂ →ₗ[ℚ] (ι → ℚ) :=
  LinearMap.pi fun i ↦ if i ∈ O then L i else 0

theorem row_columns_eval (L : ι → ℂ →ₗ[ℚ] ℚ) (O : Set ι) (x : ℂ) (i : ι) :
    rowColumns L O x i = if i ∈ O then L i x else 0 := by
  by_cases hi : i ∈ O <;> simp [rowColumns, hi]

variable (T : RowTable U ι)

def rowIncoming (A : Set ι) : Set ι := {j | ∃ i ∈ A, rowPath T i j}

def rowOutgoing (B : Set ι) : Set ι :=
  {i | ∃ j, rowPath T i j ∧ rowPath T j j ∧ j ∉ B}

def rowComponent (i : ι) : Set ι := {j | rowPath T i j ∧ rowPath T j i}

variable (L : ι → ℂ →ₗ[ℚ] ℚ)

def rowMatrixSpace (I O : Set ι) : Submodule ℚ (ι → ℚ) :=
  span ℚ ((fun i ↦ rowColumns L O (T.row i)) '' I)

def rowMatrixRank (I O : Set ι) : ℕ := Module.finrank ℚ (rowMatrixSpace T L I O)

variable (hc : ∀ i, T.cut i = (L i).ker)
include hc

theorem row_window_kernel (B : Set ι) :
    rowWindow T B = U ⊓ (rowColumns L (rowOutgoing T B)).ker := by
  apply congrArg (fun p : Directions ↦ U ⊓ p)
  ext x
  rw [LinearMap.mem_ker, funext_iff]
  simp only [mem_iInf, row_columns_eval, Pi.zero_apply, hc, LinearMap.mem_ker]
  constructor
  · intro h i
    split
    · exact h i (by assumption)
    · rfl
  · intro h i hi
    simpa [show i ∈ rowOutgoing T B from hi] using h i

theorem row_price_matrix (B A : Set ι) :
    rowPrice T B A = rowMatrixRank T L (rowIncoming T A) (rowOutgoing T B) := by
  rw [rowPrice, row_window_kernel T L hc B, ← inf_assoc, inf_eq_left.mpr (row_source_le T A)]
  rw [restricted_dim ((rank_mono (row_source_le T A)).trans_lt T.small)]
  unfold rowSource
  rw [Submodule.map_span, Set.image_image]
  rfl

theorem row_component_entry {k : ι} (hi : i ∈ rowIncoming T (rowBelow T k))
    (hj : j ∈ rowOutgoing T (rowEarlier T k)) (hn : L j (T.row i) ≠ 0) :
    i ∈ rowComponent T k ∧ j ∈ rowComponent T k := by
  obtain ⟨u, hu, p⟩ := hi
  obtain ⟨v, q, hv, hnv⟩ := hj
  have hk := hu.1.trans p
  have he : rowEdge T i j := by
    unfold rowEdge
    rw [hc, LinearMap.mem_ker]
    exact hn
  have hkj := hk.tail he
  have hvk : rowPath T v k := by
    by_contra h
    exact hnv ⟨⟨hkj.trans q, hv⟩, h⟩
  exact ⟨⟨hk, Relation.TransGen.head he (q.trans hvk)⟩, hkj, q.trans hvk⟩

theorem row_matrix_component (hk : rowPath T i i) :
    rowMatrixSpace T L (rowIncoming T (rowBelow T i)) (rowOutgoing T (rowEarlier T i)) =
      rowMatrixSpace T L (rowComponent T i) (rowComponent T i) := by
  have hi : rowComponent T i ⊆ rowIncoming T (rowBelow T i) :=
    fun _ h ↦ ⟨i, ⟨hk, hk⟩, h.1⟩
  have ho : rowComponent T i ⊆ rowOutgoing T (rowEarlier T i) :=
    fun _ h ↦ ⟨i, h.2, hk, fun h' ↦ h'.2 hk⟩
  have he : ∀ j ∈ rowIncoming T (rowBelow T i),
      rowColumns L (rowOutgoing T (rowEarlier T i)) (T.row j) =
      rowColumns L (rowComponent T i) (T.row j) := by
    intro j hj
    funext k
    rw [row_columns_eval, row_columns_eval]
    by_cases h : k ∈ rowComponent T i
    · simp [h, ho h]
    simp only [h, ↓reduceIte]
    split
    · rename_i h'
      exact Classical.byContradiction fun hn ↦ h (row_component_entry T L hc hj h' hn).2
    · rfl
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change rowColumns L (rowOutgoing T (rowEarlier T i)) (T.row j) ∈
      rowMatrixSpace T L (rowComponent T i) (rowComponent T i)
    by_cases h : j ∈ rowComponent T i
    · rw [he j hj]
      exact subset_span (mem_image_of_mem (fun u ↦ rowColumns L (rowComponent T i) (T.row u)) h)
    have hz : rowColumns L (rowOutgoing T (rowEarlier T i)) (T.row j) = 0 := by
      funext k
      rw [row_columns_eval, Pi.zero_apply]
      split
      · rename_i h'
        exact Classical.byContradiction fun hn ↦ h (row_component_entry T L hc hj h' hn).1
      · rfl
    rw [hz]
    exact zero_mem _
  · apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change rowColumns L (rowComponent T i) (T.row j) ∈
      rowMatrixSpace T L (rowIncoming T (rowBelow T i)) (rowOutgoing T (rowEarlier T i))
    rw [← he j (hi hj)]
    exact subset_span (mem_image_of_mem
      (fun u ↦ rowColumns L (rowOutgoing T (rowEarlier T i)) (T.row u)) (hi hj))

theorem row_width_matrix (hk : rowPath T i i) :
    rowWidth T i = rowMatrixRank T L (rowComponent T i) (rowComponent T i) := by
  rw [rowWidth, row_price_matrix T L hc, rowMatrixRank, row_matrix_component T L hc hk]
  rfl

variable [Finite ι] (sc : SC)

theorem row_system_matrix (hA : RowIdeal T A) (hB : RowIdeal T B) (r : ℕ) :
    oneSystem (rowDomain T sc B) (rowDomain T sc A) r ↔
      rowMatrixRank T L (rowIncoming T A) (rowOutgoing T B) ≤ r := by
  rw [← row_price_matrix T L hc]
  exact row_system_exact T sc hA hB r

theorem row_serial_matrix (hA : RowIdeal T A) (hB : RowIdeal T B) (r : ℕ) :
    rowDomain T sc A ≤ boundedDomain (rowDomain T sc B) r ↔
      ∀ i ∈ A, i ∉ B → rowMatrixRank T L (rowComponent T i) (rowComponent T i) ≤ r := by
  rw [row_serial T sc hA hB]
  exact ⟨fun h i hi hn ↦ (row_width_matrix T L hc (hA i hi).1).ge.trans (h i hi hn),
    fun h i hi hn ↦ (row_width_matrix T L hc (hA i hi).1).le.trans (h i hi hn)⟩

end ExactResults.LiouvillianRowMatrix
