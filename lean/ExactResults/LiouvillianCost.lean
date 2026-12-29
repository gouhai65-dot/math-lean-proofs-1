module

public import ExactResults.LiouvillianDownsets
public import ExactResults.LiouvillianAnyMeet

/-!
# Single-system cost and the entire parallel round

Costs count new rational directions. The certificate may contain any
finite balanced part of the old field. For a compact join-irreducible
target, allowing all the other systems in the same round does not lower
the cost. The old field is arbitrary and need not be compact.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianCost
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianAnyMeet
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
open ExactResults.LiouvillianDownsets
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianGraphJoin
open ExactResults.LiouvillianLeast
open ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianMixedPower
open ExactResults.LiouvillianNoDiagonal
open ExactResults.LiouvillianNodes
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

variable {sc : SC} {X Y Z : Domain sc} {i : ℕ} {U V W : Directions}

def graphCost (X : Domain sc) (U : Directions) : ℕ :=
  dimQ U - dimQ (traceIn U X.val)

def oneSystem (X Y : Domain sc) (i : ℕ) : Prop :=
  ∃ V, admissible X.val i V ∧ Y.val ≤ graphClosure V

def nextDomain (X : Domain sc) (i : ℕ) : Domain sc :=
  ⟨roundField X.val i, closed_closure _, expLogClosed_closure _, round_covered sc X.val i⟩

theorem graphCost_anti (hu : Balanced U) (h : X ≤ Y) : graphCost Y U ≤ graphCost X U := by
  have hm : traceIn U X.val ≤ traceIn U Y.val := fun _ ha ↦ ⟨ha.1, h ha.2⟩
  exact Nat.sub_le_sub_left (dimQ_mono hm (covered_trace sc hu Y.covered Y.expLog)) _

theorem graphCost_upper (hu : Balanced U) (hv : Balanced V) (hw : Balanced W)
    (h : U ≤ V) (hk : W ≤ V) (hm : graphOf W ≤ X.val)
    (hd : dimQ V ≤ dimQ W + i) : graphCost X U ≤ i := by
  have h₁ := dimQ_mono (sup_le h hk) hv
  have h₂ : U ⊓ W ≤ traceIn U X.val := fun _ ha ↦ ⟨ha.1, hm (graphOf_pair ha.2).1⟩
  have h₃ := dimQ_mono h₂ (covered_trace sc hu X.covered X.expLog)
  have h₄ := dimQ_modular sc hu hw
  unfold graphCost
  omega

theorem graphCost_admissible (hu : Balanced U) (h : graphCost X U ≤ i) :
    admissible X.val i U :=
  ⟨hu, traceIn U X.val, covered_trace sc hu X.covered X.expLog, inf_le_left,
    trace_field_le X.closed X.expLog, by unfold graphCost at h; omega⟩

theorem oneSystem_exact (hy : LeastGraph Y U) :
    oneSystem X Y i ↔ graphCost X U ≤ i := by
  refine ⟨?_, fun h ↦ ⟨_, graphCost_admissible hy.1.1 h, hy.1.2.le⟩⟩
  rintro ⟨V, ⟨hv, W, hw, hk, hm, hd⟩, hle⟩
  have h : U ≤ V :=
    least_le_generating hy (show Generates (generated sc hv) V from ⟨hv, rfl⟩) hle
  exact graphCost_upper hy.1.1 hv hw h hk hm hd

theorem system_to_round (h : oneSystem X Y i) : Y ≤ nextDomain X i := by
  obtain ⟨V, hv, hle⟩ := h
  exact hle.trans (closure_minimal (closed_closure _) (expLogClosed_closure _)
    (le_graphJoin hv))

def roundPieces (X : Domain sc) (i : ℕ) : Set (Domain sc) :=
  {Y | oneSystem X Y i}

theorem round_as_join (X : Domain sc) (i : ℕ) : nextDomain X i = sSup (roundPieces X i) := by
  refine le_antisymm ?_ (sSup_le fun _ h ↦ system_to_round h)
  apply graphJoin_le (sSup (roundPieces X i)).closed (sSup (roundPieces X i)).expLog
  intro V hv
  have hl : generated sc hv.1 ≤ sSup (roundPieces X i) :=
    le_sSup (show generated sc hv.1 ∈ roundPieces X i from ⟨V, hv, le_rfl⟩)
  exact fun a ha ↦ hl (seed_le _ ha)

theorem node_one_system (hy : IsNode Y) : Y ≤ nextDomain X i ↔ oneSystem X Y i := by
  refine ⟨fun h ↦ ?_, system_to_round⟩
  rw [round_as_join] at h
  obtain ⟨Z, ⟨V, hv, hZ⟩, hle⟩ := node_prime hy h
  exact ⟨V, hv, (show Y.val ≤ Z.val from hle).trans hZ⟩

theorem node_exact_cost (hy : IsNode Y) (hm : LeastGraph Y U) :
    Y ≤ nextDomain X i ↔ graphCost X U ≤ i :=
  (node_one_system hy).trans (oneSystem_exact hm)

theorem round_all_costs :
    Y ≤ nextDomain X i ↔
      ∀ Z : Domain sc, IsNode Z → Z ≤ Y → ∀ U, LeastGraph Z U → graphCost X U ≤ i := by
  refine ⟨fun h Z hz hle U hu ↦ (node_exact_cost hz hu).mp (hle.trans h), fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨j, hj, hnot⟩ := node_separates hn
  obtain ⟨V, hv⟩ := least_graph_exists j.property.1
  exact hnot ((node_exact_cost j.property hv).mpr (h _ j.property hj _ hv))

end ExactResults.LiouvillianCost
