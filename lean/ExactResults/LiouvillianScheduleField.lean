module

public import ExactResults.LiouvillianRoundField

/-!
# Projection and linear disjointness for arbitrary families of schedules
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianScheduleField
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
open ExactResults.LiouvillianGraphJoin
open ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianMixedPower
open ExactResults.LiouvillianNoDiagonal
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianProjection
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianRoundField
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

variable {U : Directions} {K : CField} {a : ℂ} {s r : List ℕ} {P : Set (List ℕ)}
  {sc : SC} {hu : Balanced U}

theorem L_covered (sc : SC) : Covered L := by
  have h := graphJoin_covered sc (P := fun _ ↦ False) (fun _ h ↦ h.elim)
  have he : graphSeeds (fun _ ↦ False) = ∅ := by ext; simp [graphSeeds]
  simpa only [graphJoin, he] using h

theorem schedule_properties (sc : SC) (s : List ℕ) :
    Closed (scheduleField s) ∧ ExpLogClosed (scheduleField s) ∧ Covered (scheduleField s) := by
  have h : ∀ t : List ℕ, ∀ F : CField, Closed F → ExpLogClosed F → Covered F →
      Closed (runSchedule roundField F t) ∧ ExpLogClosed (runSchedule roundField F t) ∧
        Covered (runSchedule roundField F t) := by
    intro t
    induction t with
    | nil => exact fun _ hc he hv ↦ ⟨hc, he, hv⟩
    | cons i t ih =>
      intro F _ _ _
      exact ih (roundField F i) (closed_closure _) (expLogClosed_closure _) (round_covered sc F i)
  exact h s L (closed_closure _) (expLogClosed_closure _) (L_covered sc)

theorem schedule_block_le (sc : SC) (hu : Balanced U) (s : List ℕ) :
    graphOf (scheduleBlock sc hu s).val ≤ scheduleField s :=
  (schedule_exact sc hu s).ge.trans inf_le_right

theorem schedule_mem_iff (sc : SC) (hu : Balanced U) (ha : a ∈ graphOf U) (s : List ℕ) :
    a ∈ scheduleField s ↔ a ∈ graphOf (scheduleBlock sc hu s).val :=
  ⟨fun h ↦ (schedule_exact sc hu s).le ⟨ha, h⟩, fun h ↦ schedule_block_le sc hu s h⟩

theorem schedule_mono (sc : SC) (h : Fits r s) : scheduleField r ≤ scheduleField s := by
  intro a ha
  obtain ⟨U, hu, ht, _⟩ := (schedule_properties sc r).2.2 {a} (finite_singleton _)
    (singleton_subset_iff.mpr ha)
  have he : a ∈ graphOf U := singleton_subset_iff.mp ht
  have hm : scheduleBlock sc hu r ≤ scheduleBlock sc hu s :=
    batch_run_mono _ _ blockRank_strict.monotone (fun x y ↦ (block_rank_modular x y).le) le_rfl h
  exact schedule_block_le sc hu s (graphOf_mono hm ((schedule_mem_iff sc hu he r).mp ha))

theorem schedule_disjoint (sc : SC) (hu : Balanced U) (s : List ℕ) :
    (IntermediateField.extendScalars
      (graphOf_mono (scheduleBlock sc hu s).below)).LinearDisjoint
      (IntermediateField.extendScalars (schedule_block_le sc hu s)) :=
  disjoint_of_ranks (graphOf_closed _) _ _
    (covered_ranks sc hu (schedule_properties sc s).2.2 (schedule_exact sc hu s).le)

def familyField (P : Set (List ℕ)) : CField :=
  liouvillianClosure {a | ∃ s ∈ P, a ∈ scheduleField s}

def fromFamily (P : Set (List ℕ)) (V : Directions) : Prop :=
  Balanced V ∧ ∃ s ∈ P, graphOf V ≤ scheduleField s

def familyBlock (sc : SC) (hu : Balanced U) (P : Set (List ℕ)) : Block sc hu :=
  ordinary sc hu (sSup (scheduleBlock sc hu '' P))

theorem le_familyField (hs : s ∈ P) : scheduleField s ≤ familyField P :=
  fun _ ha ↦ seed_le _ ⟨s, hs, ha⟩

theorem familyField_le (hc : Closed K) (he : ExpLogClosed K)
    (h : ∀ s ∈ P, scheduleField s ≤ K) : familyField P ≤ K := by
  apply closure_minimal hc he
  rintro a ⟨s, hs, ha⟩
  exact h _ hs ha

theorem family_eq_join (sc : SC) (P : Set (List ℕ)) :
    familyField P = graphJoin (fromFamily P) := by
  refine le_antisymm (familyField_le (closed_closure _) (expLogClosed_closure _) ?_)
    (graphJoin_le (closed_closure _) (expLogClosed_closure _) ?_)
  · intro s hs a ha
    obtain ⟨V, hv, h, hle⟩ := (schedule_properties sc s).2.2 {a} (finite_singleton _)
      (singleton_subset_iff.mpr ha)
    exact le_graphJoin (P := fromFamily P) ⟨hv, s, hs, hle⟩ (singleton_subset_iff.mp h)
  · rintro V ⟨_, s, hs, h⟩
    exact h.trans (le_familyField hs)

theorem family_covered (sc : SC) (P : Set (List ℕ)) : Covered (familyField P) := by
  rw [family_eq_join sc]
  exact graphJoin_covered sc fun _ h ↦ h.1

theorem family_inclusion (sc : SC) (hu : Balanced U) (P : Set (List ℕ)) :
    graphOf (familyBlock sc hu P).val ≤ familyField P := by
  let y := sSup (scheduleBlock sc hu '' P)
  have hy : y.val ≤ space (familyField P) := by
    unfold y
    rw [block_sSup_val]
    apply sSup_le
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact fun _ h ↦ le_familyField hs (schedule_block_le sc hu s (graphOf_pair h).1)
  have h : graphOf (saturate U y.val) ≤ graphClosure y.val :=
    trace_field_le (closed_closure _) (expLogClosed_closure _)
  exact h.trans (graphClosure_le (closed_closure _) (expLogClosed_closure _) hy)

theorem family_exact (sc : SC) (hu : Balanced U) (P : Set (List ℕ)) :
    graphOf U ⊓ familyField P = graphOf (familyBlock sc hu P).val := by
  refine le_antisymm ?_ (le_inf (graphOf_mono (familyBlock sc hu P).below)
    (family_inclusion sc hu P))
  rw [family_eq_join sc]
  have hs : SaturatedIn (familyBlock sc hu P).val U := (ordinary sc hu).isClosed_closure _
  refine graphJoin_project sc hu hs (fun _ h ↦ h.1) ?_
  rintro V ⟨_, s, h, hle⟩
  have hp : U ⊓ V ≤ (scheduleBlock sc hu s).val := by
    apply (graphOf_order sc (scheduleBlock sc hu s).balanced).mp
    exact (le_inf (graphOf_mono inf_le_left) ((graphOf_mono inf_le_right).trans hle)).trans
      (schedule_exact sc hu s).le
  have hh : scheduleBlock sc hu s ≤ familyBlock sc hu P :=
    (le_sSup (mem_image_of_mem (scheduleBlock sc hu) h)).trans ((ordinary sc hu).le_closure _)
  exact hp.trans hh

theorem family_disjoint (sc : SC) (hu : Balanced U) (P : Set (List ℕ)) :
    (IntermediateField.extendScalars
      (graphOf_mono (familyBlock sc hu P).below)).LinearDisjoint
      (IntermediateField.extendScalars (family_inclusion sc hu P)) :=
  disjoint_of_ranks (graphOf_closed _) _ _
    (covered_ranks sc hu (family_covered sc P) (family_exact sc hu P).le)

end ExactResults.LiouvillianScheduleField
