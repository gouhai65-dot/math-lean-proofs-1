module

public import ExactResults.LiouvillianAmalgam

/-!
# The fields of arbitrary, possibly overlapping sets of positive roots
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianTangentFields
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianTangent
open ExactResults.LiouvillianTangentAnalytic
open ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTrace
open ExactResults.LiouvillianTransfer

open Set

def tangentField (s : Set ℕ) :=
  liouvillianClosure ((fun i ↦ (tangentRoot i : ℂ)) '' s)

def tangentArgument (i : ℕ) := 2 * Complex.I * (tangentRoot i : ℂ)

theorem tangentField_arguments (s : Set ℕ) :
    tangentField s = liouvillianClosure (tangentArgument '' s) := by
  apply le_antisymm
  · apply closure_minimal (closed_closure _) (expLogClosed_closure _)
    rintro _ ⟨i, hi, rfl⟩
    have hh : tangentArgument i ∈ liouvillianClosure (tangentArgument '' s) :=
      seed_le _ (mem_image_of_mem _ hi)
    have hn : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    change (tangentRoot i : ℂ) ∈ liouvillianClosure (tangentArgument '' s)
    simpa only [tangentArgument, mul_div_cancel_left₀ _ hn] using
      (liouvillianClosure (tangentArgument '' s)).div_mem hh (two_I_mem (closed_closure _))
  · apply closure_minimal (closed_closure _) (expLogClosed_closure _)
    rintro _ ⟨i, hi, rfl⟩
    exact (tangentField s).mul_mem (two_I_mem (closed_closure _))
      (seed_le _ (mem_image_of_mem _ hi))

theorem tangentArgument_paired (i : ℕ) : Paired (tangentArgument i) :=
  cayley_paired (exp_of_tan_eq (tangentRoot_pos i) (tan_tangentRoot i))

theorem tangentArgument_linear (sc : SC) : LinearIndependent ℚ tangentArgument :=
  tangent_arguments_independent sc _ strictMono_tangentRoot.injective tangentRoot_pos tan_tangentRoot

theorem tangent_fields_inf (sc : SC) (s t : Set ℕ) :
    tangentField s ⊓ tangentField t = tangentField (s ∩ t) := by
  simp only [tangentField_arguments]
  exact paired_family_inf sc tangentArgument_paired (tangentArgument_linear sc) s t

theorem tangent_fields_ranks (sc : SC) (s t : Set ℕ) :
    RankIndependent (tangentField (s ∩ t)) (tangentField s) (tangentField t) := by
  simp only [tangentField_arguments]
  exact paired_family_ranks sc tangentArgument_paired (tangentArgument_linear sc) s t

end ExactResults.LiouvillianTangentFields
