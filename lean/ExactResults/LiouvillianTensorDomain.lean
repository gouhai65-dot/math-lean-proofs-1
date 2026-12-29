module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# A domain lemma over an algebraically closed base

Two nonzero tensors have a simultaneous nonzero specialization. Everything
is done in finitely generated subalgebras of one factor. No algebraicity of
the field extensions is required.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianTensorDomain

open scoped TensorProduct
open Module

variable {k A D H : Type} [Field k] [CommRing A] [CommRing D] [CommRing H]
  [Algebra k A] [Algebra k D] [Algebra k H] {ι : Type}

theorem nonzero_specialization (k : Type) [Field k] [IsAlgClosed k]
    {R : Type} [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    {x : R} (hx : x ≠ 0) : ∃ φ : R →ₐ[k] k, φ x ≠ 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  by_contra! h
  have hm : x ∈ (⊥ : Ideal R).jacobson := by
    apply Ideal.mem_sInf.mpr
    rintro I ⟨_, hI⟩
    let := Ideal.Quotient.field I
    have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ I)
    let f : (R ⧸ I) →ₐ[k] k := IsAlgClosed.lift
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply f.injective
    rw [map_zero]
    exact h (f.comp (Ideal.Quotient.mkₐ k I))
  rw [← Ideal.radical_eq_jacobson] at hm
  obtain ⟨n, hn⟩ := hm
  exact (pow_ne_zero n hx) (Ideal.mem_bot.mp hn)

def tensorLeft (D : Type) [CommRing D] [Algebra k D] (f : A →ₐ[k] H) :
    A ⊗[k] D →ₐ[k] H ⊗[k] D :=
  Algebra.TensorProduct.map f (AlgHom.id k D)

theorem tensorLeft_tmul (f : A →ₐ[k] H) (x : A) (y : D) :
    tensorLeft D f (x ⊗ₜ[k] y) = f x ⊗ₜ[k] y := Algebra.TensorProduct.map_tmul ..

theorem tensor_coord_map [DecidableEq ι] (b : Basis ι k D) (f : A →ₐ[k] H)
    (z : A ⊗[k] D) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight b (tensorLeft D f z) i =
      f (TensorProduct.equivFinsuppOfBasisRight b z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [tensorLeft_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
  | add x y hx hy => simp [hx, hy]

theorem tensorLeft_injective (D : Type) [CommRing D] [Algebra k D]
    (f : A →ₐ[k] H) (hf : Function.Injective f) : Function.Injective (tensorLeft D f) := by
  classical
  let b := Module.Free.chooseBasis k D
  intro x y he
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  apply hf
  rw [← tensor_coord_map b f, ← tensor_coord_map b f, he]

theorem tensor_some_coord [DecidableEq ι] (b : Basis ι k D)
    (z : A ⊗[k] D) (hz : z ≠ 0) : ∃ i, TensorProduct.equivFinsuppOfBasisRight b z i ≠ 0 := by
  by_contra! h
  apply hz
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  rw [map_zero]
  exact Finsupp.ext h

theorem tensor_fg_noZeroDivisors [IsAlgClosed k] [IsDomain A] [IsDomain D]
    [Algebra.FiniteType k A] : NoZeroDivisors (A ⊗[k] D) := by
  classical
  let b := Module.Free.chooseBasis k D
  constructor
  intro x y h
  by_contra! hn
  obtain ⟨i, hi⟩ := tensor_some_coord b x hn.1
  obtain ⟨j, hj⟩ := tensor_some_coord b y hn.2
  obtain ⟨φ, hφ⟩ := nonzero_specialization k (mul_ne_zero hi hj)
  have : NoZeroDivisors (k ⊗[k] D) :=
    (Algebra.TensorProduct.lid k D).injective.noZeroDivisors _ (map_zero _) (map_mul _)
  have hh : tensorLeft D φ x * tensorLeft D φ y = 0 := by rw [← map_mul, h, map_zero]
  apply hφ
  rw [map_mul, ← tensor_coord_map, ← tensor_coord_map]
  rcases mul_eq_zero.mp hh with h₁|h₂
  · simp [h₁]
  · simp [h₂]

theorem tensor_enlarge {P Q : Subalgebra k A} (hpq : P ≤ Q)
    {z : A ⊗[k] D} (h : z ∈ Set.range (tensorLeft D P.val)) :
    z ∈ Set.range (tensorLeft D Q.val) := by
  obtain ⟨x, rfl⟩ := h
  refine ⟨tensorLeft D (Subalgebra.inclusion hpq) x, ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [tensorLeft_tmul, tensorLeft_tmul, tensorLeft_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem tensor_finite_support (z : A ⊗[k] D) :
    ∃ P : Subalgebra k A, P.FG ∧ z ∈ Set.range (tensorLeft D P.val) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    let P := Algebra.adjoin k ({a} : Set A)
    have ha : a ∈ P := Algebra.subset_adjoin (Set.mem_singleton _)
    refine ⟨P, ⟨{a}, by simp [P]⟩, ⟨(⟨a, ha⟩ : P) ⊗ₜ[k] b, ?_⟩⟩
    rw [tensorLeft_tmul]; rfl
  | add x y hx hy =>
    obtain ⟨P, hp, h⟩ := hx
    obtain ⟨Q, hq, h'⟩ := hy
    obtain ⟨u, hu⟩ := tensor_enlarge (show P ≤ P ⊔ Q from le_sup_left) h
    obtain ⟨v, hv⟩ := tensor_enlarge (show Q ≤ P ⊔ Q from le_sup_right) h'
    exact ⟨P ⊔ Q, hp.sup hq, u + v, by rw [map_add, hu, hv]⟩

theorem tensor_noZeroDivisors [IsAlgClosed k] [IsDomain A] [IsDomain D] :
    NoZeroDivisors (A ⊗[k] D) := by
  constructor
  intro x y h
  obtain ⟨P, hp, hx⟩ := tensor_finite_support x
  obtain ⟨Q, hq, hy⟩ := tensor_finite_support y
  obtain ⟨u, rfl⟩ := tensor_enlarge (show P ≤ P ⊔ Q from le_sup_left) hx
  obtain ⟨v, rfl⟩ := tensor_enlarge (show Q ≤ P ⊔ Q from le_sup_right) hy
  have : Algebra.FiniteType k ↥(P ⊔ Q) := (Subalgebra.fg_iff_finiteType _).mp (hp.sup hq)
  have : NoZeroDivisors (↥(P ⊔ Q) ⊗[k] D) := tensor_fg_noZeroDivisors
  rw [← map_mul, ← map_zero (tensorLeft D (P ⊔ Q).val)] at h
  rcases mul_eq_zero.mp (tensorLeft_injective _ _ Subtype.val_injective h) with h₁|h₂
  · left; rw [h₁, map_zero]
  · right; rw [h₂, map_zero]

end ExactResults.LiouvillianTensorDomain
