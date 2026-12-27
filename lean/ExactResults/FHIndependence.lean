module

public import ExactResults.FHSecants
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! Almost-everywhere algebraic independence over a fixed countable field. -/

@[expose] public section

namespace ExactResults.FHIndependence

open MeasureTheory Set Filter Polynomial
open FHPoles FHClipping FHTail FHConvex FHPeak FHDensity FHContact FHGlobal FHSlopes FHSecants

noncomputable section

variable {K : Type*} [Field K]

lemma countablePoly (R : Type*) [Semiring R] [Countable R] : Countable R[X] :=
  Function.Injective.countable
    (AddMonoidAlgebra.coeff_injective (R := R) (M := ℕ))

def twoVar (p : MvPolynomial (Fin 2) K) : K[X][X] :=
  Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toAlgHom.toRingHom
    (MvPolynomial.finSuccEquiv K 1 p)

lemma twoVar_inj : Function.Injective (twoVar (K := K)) :=
  (Polynomial.map_injective _ (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective).comp
    (MvPolynomial.finSuccEquiv K 1).injective

variable [Algebra K ℝ]

lemma twoVar_eval (p : MvPolynomial (Fin 2) K) (x y : ℝ) :
    ev2 (twoVar p) (x,y) = MvPolynomial.aeval ![y,x] p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [twoVar,ev2,MvPolynomial.finSuccEquiv_apply,MvPolynomial.uniqueAlgEquiv_apply]
  | add p q hp hq =>
    rw [map_add,← hp,← hq]
    simp [twoVar,ev2]
  | mul_X p i hp =>
    rw [map_mul,← hp]
    have hm : twoVar (p * MvPolynomial.X i) = twoVar p * twoVar (MvPolynomial.X i) := by
      simp [twoVar,Polynomial.map_mul]
    rw [hm]
    unfold ev2
    rw [eval₂_mul]
    apply congrArg (fun r : ℝ => ev2 (twoVar p) (x,y) * r)
    cases i using Fin.cases with
    | zero =>
      unfold twoVar
      rw [MvPolynomial.finSuccEquiv_X_zero]
      simp
    | succ i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      unfold twoVar
      rw [MvPolynomial.finSuccEquiv_X_succ]
      simp [MvPolynomial.uniqueAlgEquiv_apply]

/-- The basis field is fixed before taking the exceptional null set. -/
theorem ae_independent (K : Type*) [Field K] [Countable K] [Algebra K ℝ] :
    ∀ᵐ x : ℝ, Irrational x ∧ Summable (fun n => term n x) ∧
      AlgebraicIndependent K ![x,value x] := by
  have : Countable K[X] := countablePoly K
  have : Countable K[X][X] := countablePoly K[X]
  have ha : ∀ᵐ x : ℝ, ∀ p : K[X][X], ev2 p (graphPoint x) = 0 → p = 0 :=
    ae_all_iff.mpr ae_polynomial
  filter_upwards [ae_finite,ha] with x h1 hx
  refine ⟨h1.1,h1.2,?_⟩
  have hrev : AlgebraicIndependent K ![value x,x] := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply twoVar_inj
    have he : twoVar (0 : MvPolynomial (Fin 2) K) = 0 := by simp [twoVar]
    rw [he]
    apply hx
    exact (twoVar_eval p x (value x)).trans hp
  have heq : ![x,value x] = ![value x,x] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext i
    fin_cases i <;> simp
  rw [heq]
  exact hrev.comp _ (Equiv.injective _)

theorem ae_independent_rat :
    ∀ᵐ x : ℝ, Irrational x ∧ Summable (fun n => term n x) ∧
      AlgebraicIndependent ℚ ![x,value x] :=
  ae_independent ℚ

theorem ae_transcendental :
    ∀ᵐ x : ℝ, Irrational x ∧ Summable (fun n => term n x) ∧ Transcendental ℚ (value x) := by
  filter_upwards [ae_independent_rat] with x hx
  exact ⟨hx.1,hx.2.1,hx.2.2.transcendental (1 : Fin 2)⟩

end

end ExactResults.FHIndependence
