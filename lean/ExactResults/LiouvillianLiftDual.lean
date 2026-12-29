module

public import ExactResults.LiouvillianDisjoint

/-!
# Coordinate projections across a linearly disjoint pair

A functional on the first field may be extended linearly over the second
field. In particular it still takes values in the base on the first field.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianDisjoint
open ExactResults.LiouvillianDisjointBase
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
open ExactResults.LiouvillianTangentFields
open ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianTensorDomain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTrace
open ExactResults.LiouvillianTransfer

open Set Submodule

variable {B F K : CField} {ι : Type}

def LiftDual (B F K : CField) : Prop :=
  ∀ f : ℂ →ₗ[B] B, ∃ g : ℂ →ₗ[K] ℂ, ∀ x ∈ F, g x = (f x : ℂ)

theorem extend_from_independent {v : ι → ℂ} (hi : LinearIndependent K v) (y : ι → ℂ) :
    ∃ g : ℂ →ₗ[K] ℂ, ∀ i, g (v i) = y i := by
  let u := Finsupp.linearCombination K v
  have hx : LinearMap.ker u = ⊥ := LinearMap.ker_eq_bot.mpr hi
  refine ⟨(Finsupp.linearCombination K y).comp u.leftInverse, fun i ↦ ?_⟩
  have hv : u (Finsupp.single i 1) = v i := by simp [u]
  rw [LinearMap.comp_apply, ← hv, LinearMap.leftInverse_apply_of_inj hx]
  simp

theorem liftDual_of_disjoint (hf : B ≤ F) (hk : B ≤ K)
    (h : (IntermediateField.extendScalars hf).LinearDisjoint (IntermediateField.extendScalars hk)) :
    LiftDual B F K := by
  let F' := IntermediateField.extendScalars hf
  let b := Module.Free.chooseBasis B F'
  intro f
  obtain ⟨g, hg⟩ := extend_from_independent (K := K) (h.linearIndependent_left b.linearIndependent)
    (fun i ↦ (f (b i) : ℂ))
  let : Algebra B K := (IntermediateField.inclusion hk).toAlgebra
  have : IsScalarTower B K ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have he : (g.restrictScalars B).comp F'.val.toLinearMap =
      (Algebra.linearMap B ℂ).comp (f.comp F'.val.toLinearMap) := by
    apply b.ext
    exact hg
  exact ⟨g, fun x hx ↦ LinearMap.congr_fun he (⟨x, hx⟩ : F')⟩

theorem lift_coordinate {v : ι → ℂ} {s : Set ι} (h : LiftDual B F K)
    (hf : ∀ i, v i ∈ F) (hs : LinearIndepOn B v s) {i : ι} (hi : i ∈ s) :
    ∃ g : ℂ →ₗ[K] ℂ, (∀ x ∈ F, g x ∈ B) ∧ g (v i) = 1 ∧
      ∀ j ∈ s, j ≠ i → g (v j) = 0 := by
  obtain ⟨f, he, he'⟩ := LinearMap.exists_extend_of_notMem
    (0 : (span B (v '' (s \ {i}))) →ₗ[B] B) (hs.notMem_span hi) 1
  obtain ⟨g, hg⟩ := h f
  refine ⟨g, fun x hx ↦ by rw [hg x hx]; exact (f x).property,
    by rw [hg _ (hf i), he']; rfl, ?_⟩
  intro j hj hn
  have hm : v j ∈ span B (v '' (s \ {i})) := subset_span (mem_image_of_mem _ ⟨hj, hn⟩)
  have hz : f (v j) = 0 := LinearMap.congr_fun he ⟨_, hm⟩
  rw [hg _ (hf j), hz]
  rfl

theorem map_mul_mem (g : ℂ →ₗ[K] ℂ) {x : ℂ} (h : x ∈ K) (y : ℂ) :
    g (x * y) = x * g y := g.map_smul (⟨x, h⟩ : K) y

theorem map_smul_subfield (g : ℂ →ₗ[K] ℂ) (hk : B ≤ K) (x : B) (y : ℂ) :
    g (x • y) = (x : ℂ) * g y := map_mul_mem g (hk x.2) y

end ExactResults.LiouvillianLiftDual
