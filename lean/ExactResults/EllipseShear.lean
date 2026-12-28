module

public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! Numerical vanishing and the sufficient shear condition.
The hypothesis concerns the actual kernel of evaluation. -/
public section
namespace ExactResults.EllipseShear

open MvPolynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem specialize_eval (f : MvPolynomial (Fin 2) K) (p t : E) :
    Polynomial.eval t (Polynomial.map (aeval ![p]).toRingHom
      (MvPolynomial.finSuccEquiv K 1 f)) = aeval ![t, p] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.finSuccEquiv_apply]
  | add f g hf hg => rw [map_add, Polynomial.map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hf, map_mul, aeval_X]
    rcases Fin.eq_zero_or_eq_succ i with (rfl | ⟨j, rfl⟩)
    · rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X]
      rfl
    · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.eval_C]
      fin_cases j
      simp

/-- A nonzero bivariate polynomial cannot vanish on an infinite vertical
subset over a transcendental first coordinate. -/
theorem vertical_infinite {p : E} (hp : Transcendental K p)
    (f : MvPolynomial (Fin 2) K) (hf : Set.Infinite {t : E | aeval ![p, t] f = 0}) :
    f = 0 := by
  let σ : Fin 2 → Fin 2 := ![1, 0]
  let g := rename σ f
  let q := MvPolynomial.finSuccEquiv K 1 g
  let e : MvPolynomial (Fin 1) K →+* E := (aeval ![p]).toRingHom
  have he : Function.Injective e := algebraicIndependent_iff_transcendental.mpr hp
  have hq : Polynomial.map e q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hf.mono
    intro t ht
    change Polynomial.eval t (Polynomial.map e q) = 0
    rw [specialize_eval]
    have hσ : ![t, p] ∘ σ = ![p, t] := by funext i; fin_cases i <;> rfl
    rw [show g = rename σ f from rfl, aeval_rename, hσ]
    exact ht
  apply MvPolynomial.rename_injective σ (by decide)
  apply (MvPolynomial.finSuccEquiv K 1).injective
  apply Polynomial.map_injective e he
  rw [map_zero, map_zero, Polynomial.map_zero]
  exact hq

/-- The integer shear condition. Characteristic zero guarantees an infinite
orbit. This theorem supplies no assertion of stability for a period point. -/
theorem shear_independent [CharZero E] {p u d : E}
    (hp : Transcendental K p) (hd : d ≠ 0)
    (stable : ∀ f : MvPolynomial (Fin 2) K, aeval ![p, u] f = 0 →
      ∀ n : ℕ, aeval ![p, u + (n : E) * d] f = 0) :
    AlgebraicIndependent K ![p, u] := by
  apply algebraicIndependent_iff.mpr
  intro f hf
  apply vertical_infinite hp f
  have hi : Function.Injective (fun n : ℕ ↦ u + (n : E) * d) := by
    intro m n h
    exact Nat.cast_injective (R := E) (mul_right_cancel₀ hd (add_left_cancel h))
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  exact stable f hf n

/-- With p transcendental and d nonzero the stability of this *numerical*
kernel is equivalent to independence. It still requires a separate argument. -/
theorem shear_iff [CharZero E] {p u d : E} (hp : Transcendental K p) (hd : d ≠ 0) :
    AlgebraicIndependent K ![p, u] ↔
      ∀ f : MvPolynomial (Fin 2) K, aeval ![p, u] f = 0 →
      ∀ n : ℕ, aeval ![p, u + (n : E) * d] f = 0 := by
  refine ⟨?_, shear_independent hp hd⟩
  intro h f hf n
  rw [h.eq_zero_of_aeval_eq_zero f hf, map_zero]

/-- Stability of the full four-coordinate kernel under *one* shear suffices.
At each step we apply the same premise at the original point to a different
four-variable polynomial, namely the pullback of the bivariate relation. -/
theorem shear_step_four [CharZero E] {x y u v : E} (c : K)
    (hp : Transcendental K (y * u - x * v))
    (hd : v + algebraMap K E c * y ≠ 0)
    (step : ∀ g : MvPolynomial (Fin 4) K, aeval ![x, y, u, v] g = 0 →
      aeval ![x + y, y, u + v, v] g = 0) :
    AlgebraicIndependent K ![y * u - x * v, u + algebraMap K E c * x] := by
  apply shear_independent hp hd
  intro f hf n
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    let W : Fin 2 → MvPolynomial (Fin 4) K :=
      ![X 1 * X 2 - X 0 * X 3, X 2 + C c * X 0 + C (n : K) * (X 3 + C c * X 1)]
    have ev (a b : E) :
        (aeval (R := K) ![a, y, b, v]).comp (aeval W) =
          aeval ![y * b - a * v,
            b + algebraMap K E c * a + (n : E) * (v + algebraMap K E c * y)] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [W]
    have h0 : aeval ![x, y, u, v] (aeval W f) = 0 := by
      rw [← AlgHom.comp_apply, ev]
      exact ih
    have h1 := step _ h0
    rw [← AlgHom.comp_apply, ev] at h1
    rw [show y * (u + v) - (x + y) * v = y * u - x * v by ring,
        show u + v + algebraMap K E c * (x + y) + (n : E) * (v + algebraMap K E c * y) =
          u + algebraMap K E c * x + ((n + 1 : ℕ) : E) * (v + algebraMap K E c * y) by
          rw [Nat.cast_succ]; ring] at h1
    exact h1

end ExactResults.EllipseShear
