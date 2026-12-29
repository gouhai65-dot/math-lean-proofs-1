module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# A numerical hypothesis and finite transcendence-degree tests

The hypothesis is the ordinary absolute statement, with precisely the quantifiers
and the generated field in the complex Schanuel challenge. It is a proposition,
not an extra declaration of a proof.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianBasic

open Set Cardinal Algebra
open scoped IntermediateField.algebraAdjoinAdjoin

abbrev CField := IntermediateField ℚ ℂ

def SC : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (range z ∪ range (Complex.exp ∘ z)))

variable {ι : Type} {K E : Type} [Field K] [Field E] [Algebra K E]

theorem sc_finite (sc : SC) [Finite ι] {z : ι → ℂ} (hz : LinearIndependent ℚ z) :
    #ι ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (range z ∪ range (Complex.exp ∘ z))) := by
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  have h := sc _ _ (hz.comp e e.injective)
  rw [mk_fintype]
  have he : IntermediateField.adjoin ℚ (range (z ∘ e) ∪ range (Complex.exp ∘ z ∘ e)) ≤
      IntermediateField.adjoin ℚ (range z ∪ range (Complex.exp ∘ z)) := by
    apply IntermediateField.adjoin.mono
    exact union_subset_union (range_comp_subset_range _ _) (range_comp_subset_range e (Complex.exp ∘ z))
  exact h.trans (trdeg_le_of_injective (IntermediateField.inclusion he)
    (IntermediateField.inclusion he).injective)

theorem trdeg_generated {x : ι → E} (h : AlgebraicIndependent K x) :
    trdeg K (IntermediateField.adjoin K (range x)) = #ι := by
  rw [← trdeg_add_eq K (Algebra.adjoin K (range x)),
    trdeg_eq_zero (R := Algebra.adjoin K (range x)), add_zero]
  simpa using h.aevalEquiv.symm.lift_trdeg_eq

theorem independent_of_trdeg [Finite ι] {x : ι → E}
    (h : #ι ≤ trdeg K (IntermediateField.adjoin K (range x))) :
    AlgebraicIndependent K x := by
  rw [← trdeg_add_eq K (Algebra.adjoin K (range x)),
    trdeg_eq_zero (R := Algebra.adjoin K (range x)), add_zero] at h
  let A := Algebra.adjoin K (range x)
  let y : ι → A := fun i ↦ ⟨x i, Algebra.subset_adjoin (mem_range_self i)⟩
  have hrg : range y = ((↑) : A → E) ⁻¹' range x := by
    ext a
    exact ⟨by rintro ⟨i, rfl⟩; exact mem_range_self i,
      by rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (range y)) A := by
    rw [hrg, Algebra.adjoin_adjoin_coe_preimage]
    exact ⟨fun a ↦ isAlgebraic_algebraMap (A := A) (⟨a, trivial⟩ : (⊤ : Subalgebra K A))⟩
  have ht := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K y h
  exact ht.1.map' (f := A.val) Subtype.val_injective

/-- Compare the field in SC with an arbitrary larger field, including a finite
tower. No relative Schanuel bound is invoked. -/
theorem sc_bound (sc : SC) [Finite ι] {z : ι → ℂ} (hz : LinearIndependent ℚ z)
    (F : CField) (hx : ∀ i, z i ∈ F) (hy : ∀ i, Complex.exp (z i) ∈ F) :
    #ι ≤ trdeg ℚ F := by
  have hle : IntermediateField.adjoin ℚ (range z ∪ range (Complex.exp ∘ z)) ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    exact union_subset (range_subset_iff.mpr hx) (range_subset_iff.mpr hy)
  exact (sc_finite sc hz).trans (trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion hle).injective)

theorem trdeg_acl (K : Type) [Field K] [Algebra ℚ K] [Algebra K ℂ]
    [IsScalarTower ℚ K ℂ] :
    trdeg ℚ (algebraicClosure K ℂ) = trdeg ℚ K := by
  rw [← trdeg_add_eq ℚ K, trdeg_eq_zero (R := K), add_zero]

end ExactResults.LiouvillianBasic
