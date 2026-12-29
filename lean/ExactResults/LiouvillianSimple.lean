module

public import ExactResults.LiouvillianCost

/-!
# Minimal balanced spaces with no ordinary direction

Numerical condition for a free, strictly rotund point at equality.
Any two such spans are equal or generate distinct atoms. An atom cannot
be assembled from other atoms and arbitrary lower-width systems.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianSimple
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

def SimpleGraph (U : Directions) : Prop :=
  Balanced U ∧ U ≠ ⊥ ∧ SaturatedIn ⊥ U ∧
    ∀ W : Directions, W ≤ U → Balanced W → W = ⊥ ∨ W = U

variable {U V W : Directions} {sc : SC} {X Y : Domain sc} {r : ℕ}

theorem simple_not_bottom (sc : SC) (h : SimpleGraph U) : ¬ generated sc h.1 ≤ ⊥ := by
  intro hb
  have hg : graphOf U ≤ L := (show graphOf U ≤ graphClosure U from seed_le _).trans hb
  rw [← graphClosure_bot] at hg
  have hh := saturated_inter sc h.1 balanced_bot bot_le h.2.2.1
  rw [inf_eq_left.mpr hg] at hh
  exact h.2.1 (le_bot_iff.mp ((graphOf_order sc balanced_bot).mp hh.le))

theorem simple_least (sc : SC) (h : SimpleGraph U) : LeastGraph (generated sc h.1) U := by
  have hg : Generates (generated sc h.1) U := ⟨h.1, rfl⟩
  refine ⟨hg, ?_⟩
  intro V hv
  have hm : Generates (generated sc h.1) (U ⊓ V) := by
    simpa only [inf_idem] using generates_inter hg hv
  rcases h.2.2.2 _ inf_le_left hm.1 with he | he
  · have hb := hm.2
    rw [he, graphClosure_bot] at hb
    exact (simple_not_bottom sc h hb.le).elim
  · exact he.ge.trans inf_le_right

theorem simple_trace (h : SimpleGraph U) (hn : ¬ generated sc h.1 ≤ X) :
    traceIn U X.val = ⊥ := by
  refine (h.2.2.2 _ inf_le_left (covered_trace sc h.1 X.covered X.expLog)).resolve_right ?_
  exact fun he ↦ hn ((generated_le _).mpr (he.ge.trans inf_le_right))

theorem simple_node (sc : SC) (h : SimpleGraph U) : IsNode (generated sc h.1) := by
  refine ⟨generated_principal .., ⊥, lt_of_le_not_ge bot_le (simple_not_bottom sc h), ?_⟩
  intro X hx
  have he := domain_local h.1 hx.le
  rw [simple_trace h hx.not_ge, graphClosure_bot] at he
  exact he.le

theorem simple_order (sc : SC) (h : SimpleGraph U) (k : SimpleGraph V) :
    generated sc h.1 ≤ generated sc k.1 ↔ U = V := by
  rw [least_order (simple_least sc h) (simple_least sc k)]
  exact ⟨fun he ↦ (k.2.2.2 U he h.1).resolve_left h.2.1, fun he ↦ he.le⟩

theorem simple_round (h : SimpleGraph U) (X : Domain sc) (r : ℕ) :
    generated sc h.1 ≤ nextDomain X r ↔ generated sc h.1 ≤ X ∨ dimQ U ≤ r := by
  by_cases hn : generated sc h.1 ≤ X
  · exact iff_of_true (hn.trans (show X ≤ nextDomain X r from le_round X.covered _)) (.inl hn)
  rw [node_exact_cost (simple_node sc h) (simple_least sc h), or_iff_right hn, graphCost,
    simple_trace h hn]
  have h0 : dimQ ⊥ = 0 := by simp [dimQ]
  rw [h0, Nat.sub_zero]

def execute (X : Domain sc) (s : List ℕ) : Domain sc :=
  runSchedule nextDomain X s

theorem execute_val (X : Domain sc) (s : List ℕ) :
    (execute X s).val = runSchedule roundField X.val s := by
  induction s generalizing X with
  | nil => rfl
  | cons i s ih => exact ih (nextDomain X i)

theorem simple_execute (h : SimpleGraph U) (X : Domain sc) (s : List ℕ) :
    generated sc h.1 ≤ execute X s ↔ generated sc h.1 ≤ X ∨ ∃ i ∈ s, dimQ U ≤ i := by
  induction s generalizing X with
  | nil => simp [execute, runSchedule]
  | cons i s ih =>
    change generated sc h.1 ≤ execute (nextDomain X i) s ↔ _
    rw [ih, simple_round h, or_assoc]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

def boundedDomain (X : Domain sc) (r : ℕ) : Domain sc :=
  sSup {Y | ∃ s : List ℕ, (∀ i ∈ s, i ≤ r) ∧ Y = execute X s}

theorem simple_bounded (h : SimpleGraph U) (X : Domain sc) (r : ℕ) :
    generated sc h.1 ≤ boundedDomain X r ↔ generated sc h.1 ≤ X ∨ dimQ U ≤ r := by
  constructor
  · intro ha
    obtain ⟨_, ⟨s, hs, rfl⟩, hle⟩ := node_prime (simple_node sc h) ha
    rcases (simple_execute h X s).mp hle with hX | ⟨i, hi, hm⟩
    · exact .inl hX
    · exact .inr (hm.trans (hs i hi))
  · intro ha
    apply ((simple_round h X r).mpr ha).trans
    exact le_sSup (show nextDomain X r ∈ {Y | ∃ s : List ℕ, (∀ i ∈ s, i ≤ r) ∧
      Y = execute X s} from ⟨[r], by simp, rfl⟩)

theorem simple_field_trace (h : SimpleGraph U) (hn : ¬ generated sc h.1 ≤ X) :
    graphOf U ⊓ X.val = Qbar := by
  rw [covered_inter_graph sc h.1 X.covered X.closed X.expLog, simple_trace h hn, graphOf_bot]

theorem simple_field_cost (h : SimpleGraph U) {z : ℂ} (hz : z ∈ graphOf U) (hk : z ∉ Qbar)
    (X : Domain sc) (r : ℕ) :
    z ∈ (boundedDomain X r).val ↔ z ∈ X.val ∨ dimQ U ≤ r := by
  have aux : ∀ Y : Domain sc, z ∈ Y.val ↔ generated sc h.1 ≤ Y := by
    intro Y
    refine ⟨fun hy ↦ ?_, fun hh ↦ hh (seed_le _ hz)⟩
    by_contra hn
    exact hk ((simple_field_trace h hn).le ⟨hz, hy⟩)
  rw [aux, aux, simple_bounded h]

end ExactResults.LiouvillianSimple
