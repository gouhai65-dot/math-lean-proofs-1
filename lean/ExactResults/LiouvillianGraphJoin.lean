module

public import ExactResults.LiouvillianBlockProjection

/-!
# Arbitrary families of external balanced graphs

The index predicate has no cardinality bound. For each finite set of
coefficients one balanced cover suffices, and it respects any fixed
saturated projection bound inside U.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianGraphJoin
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianBlock
open ExactResults.LiouvillianBlockProjection
open ExactResults.LiouvillianCharacter
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianDiamond
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianDisjoint
open ExactResults.LiouvillianDisjointBase
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianMixedPower
open ExactResults.LiouvillianNoDiagonal
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianProjection
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianSchedule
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

open Set

def graphSeeds (P : Directions → Prop) : Set ℂ := {a | ∃ V, P V ∧ a ∈ graphOf V}

def graphJoin (P : Directions → Prop) : CField := liouvillianClosure (graphSeeds P)

def Covered (K : CField) : Prop :=
  ∀ t : Set ℂ, t.Finite → t ⊆ K → ∃ V : Directions, Balanced V ∧ t ⊆ graphOf V ∧ graphOf V ≤ K

variable {U V W B : Directions} {P : Directions → Prop} {K F : CField} {s t : Set ℂ}

theorem le_graphJoin (h : P V) : graphOf V ≤ graphJoin P :=
  fun _ ha ↦ seed_le _ ⟨V, h, ha⟩

theorem graphJoin_le (hc : Closed K) (he : ExpLogClosed K) (h : ∀ V, P V → graphOf V ≤ K) :
    graphJoin P ≤ K := by
  apply closure_minimal hc he
  rintro a ⟨V, hv, ha⟩
  exact h _ hv ha

theorem tower_into_closed (hc : Closed F) (he : ExpLogClosed F)
    (ht : Tower K (graphOf V)) (hk : K ≤ F) : graphOf V ≤ F := by
  generalize h : graphOf V = M at ht ⊢
  clear h
  induction ht with
  | start => exact hk
  | extend _ hs _ ih =>
    refine hull_le hc ih (singleton_subset_iff.mpr ?_)
    rcases hs with ⟨ha, rfl⟩|⟨ha, rfl⟩
    · exact (he _).mp (ih ha)
    · exact (he _).mpr (ih ha)

theorem finite_seed_sum (sc : SC) (hu : Balanced U) (hs : SaturatedIn B U)
    (hp : ∀ V, P V → Balanced V) (hm : ∀ V, P V → U ⊓ V ≤ B)
    (hf : s.Finite) (ht : s ⊆ graphSeeds P) :
    ∃ V, Balanced V ∧ U ⊓ V ≤ B ∧ s ⊆ graphOf V ∧ graphOf V ≤ graphJoin P := by
  induction s, hf using Set.Finite.induction_on with
  | empty =>
    refine ⟨⊥, balanced_bot, inf_le_right.trans bot_le, empty_subset _, ?_⟩
    rw [graphOf_bot]
    exact qbar_le (closed_closure _)
  | @insert a s _ _ ih =>
    obtain ⟨⟨W, hw, ha⟩, h⟩ := insert_subset_iff.mp ht
    obtain ⟨V, hv, h', hsub, hle⟩ := ih h
    refine ⟨V ⊔ W, (balanced_sum_inter sc hv (hp _ hw)).1,
      project_external_sum sc hu hv (hp _ hw) hs h' (hm _ hw),
      insert_subset_iff.mpr ⟨graphOf_mono le_sup_right ha,
        hsub.trans (graphOf_mono le_sup_left)⟩, ?_⟩
    rw [graphOf_sup]
    exact hull_le (closed_closure _) (le_graphJoin hw) hle

theorem joined_cover_bound (sc : SC) (hu : Balanced U) (hs : SaturatedIn B U)
    (hp : ∀ V, P V → Balanced V) (hm : ∀ V, P V → U ⊓ V ≤ B)
    (hf : t.Finite) (ht : t ⊆ graphJoin P) :
    ∃ W, Balanced W ∧ U ⊓ W ≤ B ∧ t ⊆ graphOf W ∧ graphOf W ≤ graphJoin P := by
  obtain ⟨K, ⟨s, hsub, hfin, hK⟩, htk⟩ := finite_tower_cover hf ht
  obtain ⟨V, hv, h, hsub', hv'⟩ := finite_seed_sum sc hu hs hp hm hfin hsub
  obtain ⟨M, hM, _, hkm⟩ := tower_replay hK (graphOf_closed V) Tower.start
    (hull_le (graphOf_closed V) (qbar_le (graphOf_closed V)) hsub')
  obtain ⟨W, hw, rfl, he⟩ := project_tower sc hu hv h hs hM
  exact ⟨W, hw, he, htk.trans hkm,
    tower_into_closed (closed_closure _) (expLogClosed_closure _) hM hv'⟩

theorem graphJoin_covered (sc : SC) (hp : ∀ V, P V → Balanced V) :
    Covered (graphJoin P) := by
  intro t hf ht
  obtain ⟨W, hw, _, ht', h⟩ := joined_cover_bound sc balanced_bot
    (B := ⊥) (fun _ ha _ ↦ ha) hp (fun _ _ ↦ inf_le_left) hf ht
  exact ⟨W, hw, ht', h⟩

theorem graphJoin_project (sc : SC) (hu : Balanced U) (hs : SaturatedIn B U)
    (hp : ∀ V, P V → Balanced V) (hm : ∀ V, P V → U ⊓ V ≤ B) :
    graphOf U ⊓ graphJoin P ≤ graphOf B := by
  intro a ha
  obtain ⟨W, hw, h, hsub, _⟩ := joined_cover_bound sc hu hs hp hm (finite_singleton a)
    (singleton_subset_iff.mpr ha.2)
  apply graphOf_mono h
  rw [(balanced_sum_inter sc hu hw).2.2]
  exact ⟨ha.1, singleton_subset_iff.mp hsub⟩

theorem covered_ranks (sc : SC) (hu : Balanced U)
    (hc : Covered K) (h : graphOf U ⊓ K ≤ graphOf B) :
    RankIndependent (graphOf B) (graphOf U) K := by
  intro ι x hx hi
  apply independent_of_cover (fun F ↦ ∃ W, Balanced W ∧ F = graphOf W ∧ F ≤ K)
  · intro t ht h'
    obtain ⟨W, hw, ht', he⟩ := hc _ ht h'
    exact ⟨_, ⟨W, hw, rfl, he⟩, he, ht'⟩
  rintro _ ⟨W, hw, rfl, hle⟩
  have hsub : graphOf (U ⊓ W) ≤ graphOf B :=
    (le_inf (graphOf_mono inf_le_left) ((graphOf_mono inf_le_right).trans hle)).trans h
  exact balanced_relative sc hu hw rfl hx (restrict_independent hsub hi)

end ExactResults.LiouvillianGraphJoin
