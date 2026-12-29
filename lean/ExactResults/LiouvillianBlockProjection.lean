module

public import ExactResults.LiouvillianBlock

/-!
# Projection of arbitrary joins for the actual complex exponential

This discharges the two local geometric hypotheses of the lattice
calculation. External auxiliary graphs can be combined before projecting.
-/

public section
noncomputable section
namespace ExactResults.LiouvillianBlockProjection
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianBlock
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

variable {U B V W : Directions}

theorem ordinary_projects (sc : SC) (hu : Balanced U) : ProjectsClosure (ordinary sc hu) := by
  intro x y
  change x.val ⊓ saturate U y.val ≤ saturate U (x.val ⊓ y.val)
  exact fun _ h ↦ ⟨h.2.1, saturate_projection sc x.balanced y.balanced ⟨h.1, h.2.2⟩⟩

theorem ordinary_meet (sc : SC) (hu : Balanced U) (x y : Block sc hu) :
    ordinary sc hu x ⊓ ordinary sc hu y = ordinary sc hu (x ⊓ y) :=
  project_meet _ (ordinary_projects sc hu) x y

theorem ordinary_diamond (sc : SC) (hu : Balanced U) : NoClosedDiamond (ordinary sc hu) := by
  intro b p q r h hpq hpr hqr he _
  exact no_diagonal sc b.balanced p.balanced q.balanced r.balanced h q.below
    (congrArg Block.val hpq) (congrArg Block.val hpr) (congrArg Block.val hqr)
    (show r ≤ p ⊔ q from le_sup_right.trans he.ge)

theorem ordinary_joins (sc : SC) (hu : Balanced U) : ProjectsJoins (ordinary sc hu) :=
  projectsJoins_of_noClosedDiamond _ blockRank blockRank_strict (ordinary_projects sc hu)
    (ordinary_diamond sc hu)

theorem ordinary_distrib (sc : SC) (hu : Balanced U) (x y z : Block sc hu)
    (hx : (ordinary sc hu).IsClosed x) :
    x ⊓ ordinary sc hu (y ⊔ z) = ordinary sc hu ((x ⊓ y) ⊔ (x ⊓ z)) := by
  refine le_antisymm
    (project_binary _ (ordinary_projects sc hu) (ordinary_diamond sc hu) x y z) ?_
  rw [← hx.closure_eq, ordinary_meet]
  exact (ordinary sc hu).monotone
    (sup_le (inf_le_inf (hx.closure_eq.le) le_sup_left) (inf_le_inf (hx.closure_eq.le) le_sup_right))

/-- Projection through an external binary sum, with the closed bound
required only inside U. -/
theorem project_external_sum (sc : SC) (hu : Balanced U) (hv : Balanced V)
    (hw : Balanced W) (hs : SaturatedIn B U) (h₁ : U ⊓ V ≤ B) (h₂ : U ⊓ W ≤ B) :
    U ⊓ (V ⊔ W) ≤ B := by
  let T := U ⊔ (V ⊔ W)
  have ht : Balanced T := (balanced_sum_inter sc hu (balanced_sum_inter sc hv hw).1).1
  let u : Block sc ht := ⟨U, hu, le_sup_left⟩
  let v : Block sc ht := ⟨V, hv, le_sup_left.trans le_sup_right⟩
  let w : Block sc ht := ⟨W, hw, le_sup_right.trans le_sup_right⟩
  have h := project_binary _ (ordinary_projects sc ht) (ordinary_diamond sc ht) u v w
  let D := (U ⊓ V) ⊔ (U ⊓ W)
  have hd : Balanced D := ((u ⊓ v) ⊔ (u ⊓ w)).balanced
  have hp : U ⊓ (V ⊔ W) ≤ saturate T D :=
    (show u ⊓ (v ⊔ w) ≤ ordinary sc ht ((u ⊓ v) ⊔ (u ⊓ w)) from
      (inf_le_inf_left u ((ordinary sc ht).le_closure _)).trans h)
  intro a ha
  have hg := project_closure_le sc hu hd (inf_le_right.trans (sup_le h₁ h₂)) hs
  exact hs _ ha.1 (.inl (hg ⟨(graphOf_pair ha.1).1, (hp ha).2⟩))

theorem concrete_threshold (sc : SC) (hu : Balanced U) (x : Block sc hu)
    (hx : SaturatedIn x.val U) {b : ℕ} {r : List ℕ}
    (hne : r ≠ []) (hp : ∀ a ∈ r, 0 < a) (hr : ∀ a ∈ r, a ≤ b) :
    ∃ s : List ℕ, (∀ a ∈ s, a ≤ b) ∧ ¬ Fits r s ∧
      ∀ m < minSupport b r,
        runSchedule (batch (ordinary sc hu) blockRank) x r ⊓ batch (ordinary sc hu) blockRank x m ≤
          runSchedule (batch (ordinary sc hu) blockRank) x s :=
  below_threshold (ordinary sc hu) blockRank blockRank_strict block_rank_modular
    (ordinary_joins sc hu) x hx hne hp hr

end ExactResults.LiouvillianBlockProjection
