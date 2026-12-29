module

public import ExactResults.LiouvillianRowCycles

/-!
# The interval of exponential subfields obtained from a finite table

A cyclic lower set gives a concrete least balanced generating space.
The same source and window formulas compute costs and observed ranks.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRowDomains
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
open ExactResults.LiouvillianRowField
open ExactResults.LiouvillianRowPaths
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

open Cardinal Set Submodule

variable {U V W S : Directions} {ι : Type} {i j : ι} {A B : Set ι}
variable (T : RowTable U ι) (sc : SC)

def rowDomain (A : Set ι) : Domain sc := generated sc (row_source_balanced T sc A)

theorem row_source_mono (h : A ⊆ B) : rowSource T A ≤ rowSource T B := by
  apply span_mono
  apply image_mono
  rintro _ ⟨i, hi, hp⟩
  exact ⟨i, h hi, hp⟩

theorem row_domain_mono (h : A ⊆ B) : rowDomain T sc A ≤ rowDomain T sc B :=
  principal_mono (row_source_mono T h) ..

theorem row_domain_upper (A : Set ι) :
    rowDomain T sc A ≤ generated sc (table_additive T sc).1 :=
  principal_mono (row_source_le T A) ..

variable [Finite ι]

theorem row_domain_trace (hA : RowIdeal T A) :
    traceIn U (rowDomain T sc A).val = rowWindow T A :=
  row_source_trace T sc hA

theorem row_domain_past (hA : RowIdeal T A) :
    rowPast T (traceIn U (rowDomain T sc A).val) = A := by
  rw [row_domain_trace T sc hA, row_window_past T sc hA]

theorem row_domain_le (hA : RowIdeal T A) (hB : RowIdeal T B) :
    rowDomain T sc A ≤ rowDomain T sc B ↔ A ⊆ B := by
  refine ⟨fun h ↦ ?_, row_domain_mono T sc⟩
  have hl : traceIn U (rowDomain T sc A).val ≤ traceIn U (rowDomain T sc B).val :=
    fun _ ha ↦ ⟨ha.1, h ha.2⟩
  simpa only [row_domain_past T sc hA, row_domain_past T sc hB] using row_past_mono T hl

theorem row_domain_recover {X : Domain sc} (h : X ≤ generated sc (table_additive T sc).1) :
    rowDomain T sc (rowPast T (traceIn U X.val)) = X := by
  have hv : traceIn U X.val ≤ U := inf_le_left
  have hb := covered_trace sc (table_additive T sc).1 X.covered X.expLog
  have he := row_domain_trace T sc (row_past_ideal T sc hv hb)
  rw [row_window_exact T sc hv hb (saturated_trace X.closed X.expLog)] at he
  apply domain_injective
  exact (domain_local _ (row_domain_upper T sc _)).trans
    ((congrArg graphClosure he).trans (domain_local _ h).symm)

def rowOrderIso :
    {A : Set ι // RowIdeal T A} ≃o Set.Iic (generated sc (table_additive T sc).1) where
  toFun A := ⟨rowDomain T sc A.val, row_domain_upper T sc _⟩
  invFun X := ⟨rowPast T (traceIn U X.val.val), row_past_ideal T sc inf_le_left
    (covered_trace sc (table_additive T sc).1 X.val.covered X.val.expLog)⟩
  left_inv A := Subtype.ext (row_domain_past T sc A.property)
  right_inv X := Subtype.ext (row_domain_recover T sc X.property)
  map_rel_iff' := row_domain_le T sc (Subtype.property _) (Subtype.property _)

theorem row_domain_order :
    Nonempty ({A : Set ι // RowIdeal T A} ≃o Set.Iic (generated sc (table_additive T sc).1)) :=
  ⟨rowOrderIso T sc⟩

theorem row_source_minimal (hA : RowIdeal T A) (hv : Balanced V)
    (h : (rowDomain T sc A).val ≤ graphClosure V) : rowSource T A ≤ V := by
  have hu := (table_additive T sc).1
  have hb := (balanced_sum_inter sc hu hv).2.1
  have hl : traceIn U (rowDomain T sc A).val ≤ saturate U (U ⊓ V) :=
    fun _ ha ↦ ⟨ha.1, saturate_projection sc hu hv ⟨ha.1, h ha.2⟩⟩
  have he := row_past_mono T hl
  rw [row_domain_past T sc hA, row_past_trace T sc inf_le_left hb] at he
  exact (row_source_mono T he).trans ((row_source_le_self T sc inf_le_left hb).trans inf_le_right)

theorem row_source_least (hA : RowIdeal T A) :
    LeastGraph (rowDomain T sc A) (rowSource T A) :=
  ⟨⟨row_source_balanced T sc A, rfl⟩, fun _ h ↦ row_source_minimal T sc hA h.1 h.2.le⟩

theorem row_observation_trace (hB : RowIdeal T B) (hs : S ≤ U) :
    traceIn S (rowDomain T sc B).val = S ⊓ rowWindow T B := by
  rw [← row_domain_trace T sc hB]
  unfold traceIn
  rw [← inf_assoc, inf_eq_left.mpr hs]

theorem row_system_exact (hA : RowIdeal T A) (hB : RowIdeal T B) (r : ℕ) :
    oneSystem (rowDomain T sc B) (rowDomain T sc A) r ↔
      dimQ (rowSource T A) - dimQ (rowSource T A ⊓ rowWindow T B) ≤ r := by
  rw [oneSystem_exact (row_source_least T sc hA), graphCost,
    row_observation_trace T sc hB (row_source_le T A)]

theorem row_observed_rank (hB : RowIdeal T B) (hs : S ≤ U) :
    relativeRank (rowDomain T sc B).val (S : Set ℂ) +
      Module.rank ℚ (S ⊓ rowWindow T B : Directions) = Module.rank ℚ S := by
  rw [← row_observation_trace T sc hB hs]
  exact observed_rank (table_additive T sc) hs _

end ExactResults.LiouvillianRowDomains
