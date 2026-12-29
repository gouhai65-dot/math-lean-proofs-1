module

public import ExactResults.LiouvillianDisjointBase
public import ExactResults.LiouvillianTangentFields

/-!
# Linear disjointness, in the sense of the Mathlib tensor-product definition
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianDisjoint
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianDirections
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

open scoped TensorProduct
open Set IntermediateField

variable {k E ι : Type} [Field k] [Field E] [Algebra k E]

theorem disjoint_of_basis [IsAlgClosed k] (K F : IntermediateField k E)
    {t : ι → F} (ht : IsTranscendenceBasis k t)
    (hi : AlgebraicIndependent K (fun i ↦ (t i : E))) : F.LinearDisjoint K := by
  let f : K ⊗[k] F →ₐ[K] E := AlgHom.liftEquiv k K F E F.val
  have hv : (fun i ↦ f (1 ⊗ₜ[k] t i)) = fun i ↦ (t i : E) := by
    funext i
    rw [show f (1 ⊗ₜ[k] t i) = (1 : K) • (t i : E) by rfl, one_smul]
  have hf : Function.Injective f := tensor_injective ht f (by rwa [hv])
  apply IntermediateField.LinearDisjoint.symm
  rw [IntermediateField.linearDisjoint_iff', Subalgebra.linearDisjoint_iff_injective]
  have he : ∀ z : K ⊗[k] F, K.toSubalgebra.mulMap F.toSubalgebra z = f z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  exact fun x y h ↦ hf ((he x).symm.trans (h.trans (he y)))

variable {B F K : CField} {S T : Set ℂ}

theorem disjoint_of_ranks (hc : Closed B) (hf : B ≤ F) (hk : B ≤ K)
    (h : RankIndependent B F K) :
    (IntermediateField.extendScalars hf).LinearDisjoint (IntermediateField.extendScalars hk) := by
  let F' := IntermediateField.extendScalars hf
  let K' := IntermediateField.extendScalars hk
  have : IsAlgClosed B := (closed_iff_isAlgClosed B).mp hc
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B F'
  have hi : AlgebraicIndependent B (fun i : s ↦ (i.val : ℂ)) :=
    hs.1.map' (f := F'.val) Subtype.val_injective
  exact disjoint_of_basis K' F' hs (h _ _ (fun i ↦ i.val.property) hi)

theorem paired_closures_disjoint (sc : SC) (hp : ∀ a ∈ S, Paired a)
    (hq : ∀ a ∈ T, Paired a) :
    (IntermediateField.extendScalars
      (inf_le_left : liouvillianClosure S ⊓ liouvillianClosure T ≤ liouvillianClosure S)).LinearDisjoint
      (IntermediateField.extendScalars
        (inf_le_right : liouvillianClosure S ⊓ liouvillianClosure T ≤ liouvillianClosure T)) := by
  have h : Closed (liouvillianClosure S ⊓ liouvillianClosure T) :=
    closed_inter (closed_closure _) (closed_closure _)
  apply disjoint_of_ranks h
  rw [paired_closures_inf sc hp hq]
  exact paired_closures_rank sc hp hq (closed_closure _) (expLogClosed_closure _) (seed_le _)

theorem tangentField_mono {s t : Set ℕ} (h : s ⊆ t) : tangentField s ≤ tangentField t :=
  closure_mono (image_mono h)

theorem tangent_fields_disjoint (sc : SC) (s t : Set ℕ) :
    (IntermediateField.extendScalars
      (tangentField_mono (inter_subset_left (s := s) (t := t)))).LinearDisjoint
      (IntermediateField.extendScalars
        (tangentField_mono (inter_subset_right (s := s) (t := t)))) :=
  disjoint_of_ranks (closed_closure _) _ _ (tangent_fields_ranks sc s t)

theorem balanced_fields_disjoint (sc : SC) {U V : Directions}
    (hu : Balanced U) (hv : Balanced V) :
    (IntermediateField.extendScalars (graphOf_mono
      (inf_le_left : U ⊓ V ≤ U))).LinearDisjoint
      (IntermediateField.extendScalars (graphOf_mono (inf_le_right : U ⊓ V ≤ V))) :=
  disjoint_of_ranks (graphOf_closed _) _ _ fun _ _ ↦ balanced_relative sc hu hv rfl

end ExactResults.LiouvillianDisjoint
