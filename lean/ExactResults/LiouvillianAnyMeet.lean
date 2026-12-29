module

public import ExactResults.LiouvillianDomains

/-!
# Least finite supports and arbitrary intersections
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianAnyMeet
open ExactResults.LiouvillianAmalgam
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

open Set

def MinimumCover (t : Set ℂ) (U : Directions) : Prop :=
  Balanced U ∧ t ⊆ graphOf U ∧ ∀ W, Balanced W → t ⊆ graphOf W → U ≤ W

variable {sc : SC} {X : Domain sc} {t : Set ℂ} {U : Directions}

theorem minimum_cover (ht : t.Finite) (h : t ⊆ X.val) : ∃ U, MinimumCover t U := by
  classical
  let p := fun n ↦ ∃ V, Balanced V ∧ t ⊆ graphOf V ∧ dimQ V = n
  have hp : ∃ n, p n := by
    obtain ⟨V, hv, hm, _⟩ := X.covered _ ht h
    exact ⟨_, V, hv, hm, rfl⟩
  obtain ⟨U, hu, he, hd⟩ := Nat.find_spec hp
  refine ⟨U, hu, he, fun V hv hm ↦ ?_⟩
  obtain ⟨_, hb, hl⟩ := balanced_sum_inter sc hu hv
  have h' : t ⊆ graphOf (U ⊓ V) := by
    rw [hl]
    exact fun a ha ↦ ⟨he ha, hm ha⟩
  have hk := Nat.find_min' hp (show p (dimQ (U ⊓ V)) from ⟨_, hb, h', rfl⟩)
  by_contra hn
  have hf : U ⊓ V < U := lt_of_le_not_ge inf_le_left (fun k ↦ hn (k.trans inf_le_right))
  exact (dimQ_strict hu hb hf).not_ge (hd.le.trans hk)

theorem minimum_domain (ht : t.Finite) (hm : MinimumCover t U) :
    t ⊆ X.val ↔ generated sc hm.1 ≤ X := by
  refine ⟨fun h ↦ ?_, fun h ↦ fun a ha ↦ h (seed_le _ (hm.2.1 ha))⟩
  obtain ⟨V, hv, he, hle⟩ := X.covered t ht h
  exact closure_minimal X.closed X.expLog ((graphOf_mono (hm.2.2 V hv he)).trans hle)

theorem domain_intersections {s : Set (Domain sc)} (hs : s.Nonempty) :
    (sInf s).val = sInf (Domain.val '' s) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨X, hx, rfl⟩
    exact (show sInf s ≤ X from sInf_le hx)
  intro a ha
  have hall : ∀ X ∈ s, a ∈ X.val := fun X hx ↦
    IntermediateField.mem_sInf.mp ha X.val (mem_image_of_mem _ hx)
  obtain ⟨X, hx⟩ := hs
  obtain ⟨U, hm⟩ := minimum_cover (X := X) (finite_singleton a)
    (singleton_subset_iff.mpr (hall X hx))
  have h : generated sc hm.1 ≤ sInf s := le_sInf fun Y hy ↦
    (minimum_domain (finite_singleton _) hm).mp (singleton_subset_iff.mpr (hall Y hy))
  exact singleton_subset_iff.mp ((minimum_domain (finite_singleton _) hm).mpr h)

theorem domain_join_mem (s : Set (Domain sc)) (a : ℂ) :
    a ∈ (sSup s).val ↔ a ∈ liouvillianClosure {x | ∃ Y ∈ s, x ∈ Y.val} := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have h : (sSup s).val ≤ liouvillianClosure {x | ∃ Y ∈ s, x ∈ Y.val} := by
      apply graphJoin_le (closed_closure _) (expLogClosed_closure _)
      rintro U ⟨_, Y, hy, hu⟩ b hb
      exact seed_le _ ⟨Y, hy, hu hb⟩
    exact h ha
  · apply closure_minimal (sSup s).closed (sSup s).expLog _ ha
    rintro b ⟨Y, hy, hb⟩
    exact domain_contains hy hb

end ExactResults.LiouvillianAnyMeet
