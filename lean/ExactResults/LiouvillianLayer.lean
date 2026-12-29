module

public import ExactResults.LiouvillianSimple

/-!
# A non-ordinary layer with a largest proper balanced subspace

A maximal subspace is not enough. We require every proper balanced
subspace to lie in D. The resulting assertion also covers systems with
nonzero shared predecessors.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianLayer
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
open ExactResults.LiouvillianSimple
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

open Set Submodule

def EssentialLayer (D U : Directions) : Prop :=
  Balanced U ∧ Balanced D ∧ D < U ∧ SaturatedIn D U ∧
    ∀ V : Directions, V < U → Balanced V → V ≤ D

variable {sc : SC} {D U V W : Directions} {X Y : Domain sc}

theorem layer_of_simple (h : SimpleGraph U) : EssentialLayer ⊥ U := by
  refine ⟨h.1, balanced_bot, bot_lt_iff_ne_bot.mpr h.2.1, h.2.2.1, fun V hv hb ↦ ?_⟩
  exact ((h.2.2.2 _ hv.le hb).resolve_right hv.ne).le

theorem layer_unique (h : EssentialLayer D U) (k : EssentialLayer V U) : D = V :=
  le_antisymm (k.2.2.2.2 _ h.2.2.1 h.2.1) (h.2.2.2.2 _ k.2.2.1 k.2.1)

theorem layer_strict (sc : SC) (h : EssentialLayer D U) :
    generated sc h.2.1 < generated sc h.1 := by
  refine lt_of_le_not_ge (principal_mono h.2.2.1.le ..) fun he ↦ ?_
  have hg : graphOf U ≤ graphClosure D :=
    (show graphOf U ≤ graphClosure U from seed_le _).trans he
  have hi := saturated_inter sc h.1 h.2.1 h.2.2.1.le h.2.2.2.1
  rw [inf_eq_left.mpr hg] at hi
  exact h.2.2.1.not_ge ((graphOf_order sc h.2.1).mp hi.le)

theorem layer_least (sc : SC) (h : EssentialLayer D U) :
    LeastGraph (generated sc h.1) U := by
  have hg : Generates (generated sc h.1) U := ⟨h.1, rfl⟩
  refine ⟨hg, ?_⟩
  intro V hv
  by_contra hn
  have hm : Generates (generated sc h.1) (U ⊓ V) := by
    simpa only [inf_idem] using generates_inter hg hv
  have ht : U ⊓ V < U := lt_of_le_not_ge inf_le_left (fun k ↦ hn (k.trans inf_le_right))
  have hb := h.2.2.2.2 _ ht hm.1
  exact (layer_strict sc h).not_ge (hm.2.le.trans (graphClosure_mono hb))

theorem layer_trace_le (h : EssentialLayer D U) (hn : ¬ generated sc h.1 ≤ X) :
    traceIn U X.val ≤ D := by
  apply h.2.2.2.2 _ _ (covered_trace sc h.1 X.covered X.expLog)
  exact lt_of_le_not_ge inf_le_left fun hk ↦ hn ((generated_le _).mpr (hk.trans inf_le_right))

theorem layer_trace (h : EssentialLayer D U) (hd : generated sc h.2.1 ≤ X)
    (hn : ¬ generated sc h.1 ≤ X) : traceIn U X.val = D :=
  le_antisymm (layer_trace_le h hn) (le_inf h.2.2.1.le ((generated_le _).mp hd))

theorem layer_node (sc : SC) (h : EssentialLayer D U) :
    IsNode (generated sc h.1) := by
  refine ⟨generated_principal .., _, layer_strict sc h, ?_⟩
  intro Y hy
  exact (domain_local h.1 hy.le).le.trans (graphClosure_mono (layer_trace_le h hy.not_ge))

theorem layer_cost (h : EssentialLayer D U) (hd : generated sc h.2.1 ≤ X)
    (hn : ¬ generated sc h.1 ≤ X) {r : ℕ} :
    generated sc h.1 ≤ nextDomain X r ↔ dimQ U - dimQ D ≤ r := by
  rw [node_exact_cost (layer_node sc h) (layer_least sc h), graphCost, layer_trace h hd hn]

theorem layer_ranks (h : EssentialLayer D U) (hn : ¬ generated sc h.1 ≤ X) :
    RankIndependent (graphOf D) (graphOf U) X.val := by
  apply covered_ranks sc h.1 X.covered
  rw [covered_inter_graph sc h.1 X.covered X.closed X.expLog]
  exact graphOf_mono (layer_trace_le h hn)

theorem layer_excludes_smaller (sc : SC) (h : EssentialLayer D U) (hv : Balanced V)
    (hl : dimQ V < dimQ U) : ¬ generated sc h.1 ≤ generated sc hv := by
  intro he
  have hg : Generates (generated sc hv) V := ⟨hv, rfl⟩
  exact hl.not_ge (dimQ_mono (least_le_generating (layer_least sc h) hg he) hv)

theorem layer_excludes_peer (sc : SC) (h : EssentialLayer D U) (hv : Balanced V)
    (hl : dimQ V ≤ dimQ U) (hne : U ≠ V) : ¬ generated sc h.1 ≤ generated sc hv := by
  intro he
  have hg : Generates (generated sc hv) V := ⟨hv, rfl⟩
  exact (dimQ_strict hv h.1 (lt_of_le_of_ne
    (least_le_generating (layer_least sc h) hg he) hne)).not_ge hl

theorem layer_against_family (h : EssentialLayer D U) (hn : ¬ generated sc h.1 ≤ X)
    (S : Set Directions) (hd : ∀ V ∈ S, dimQ V ≤ dimQ U) (hu : U ∉ S) :
    ¬ generated sc h.1 ≤ X ⊔ sSup {Y | ∃ V ∈ S, ∃ k : Balanced V, Y = generated sc k} := by
  intro he
  obtain ⟨_, ⟨V, hv, k, rfl⟩, hle⟩ :=
    node_prime (layer_node sc h) ((node_binary (layer_node sc h) he).resolve_left hn)
  exact layer_excludes_peer sc h k (hd V hv) (fun e ↦ hu (e.symm ▸ hv)) hle

end ExactResults.LiouvillianLayer
