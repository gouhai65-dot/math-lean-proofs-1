module

public import ExactResults.EllipseAlgebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! Polynomial observations with a polynomial section, and the CM five-tuple. -/
@[expose] public section

namespace ExactResults.EllipseCMKernel
open ExactResults.EllipseAlgebra
noncomputable section

open MvPolynomial

variable {K E ι κ : Type*} [Field K] [CommRing E] [Algebra K E]

/-- Once independent coordinates x can be recovered polynomially from the
observations u, all relations on u follow from the round-trip substitutions.
The indices need not be finite. -/
theorem substitution_kernel {x : κ → E} (h : AlgebraicIndependent K x)
    (u : ι → E) (f : ι → MvPolynomial κ K) (g : κ → MvPolynomial ι K)
    (hf : ∀ i, aeval x (f i) = u i) (hg : ∀ j, aeval u (g j) = x j) :
    RingHom.ker (aeval (R := K) u).toRingHom =
      Ideal.span (Set.range fun i ↦ X i - aeval g (f i)) := by
  let I := Ideal.span (Set.range fun i ↦ X i - aeval g (f i))
  let q := Ideal.Quotient.mkₐ K I
  have ev : (aeval (R := K) x).comp (aeval f) = aeval u := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X, hf]
  have back : (aeval (R := K) u).comp (aeval g) = aeval x := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, aeval_X, aeval_X, hg]
  have factor : q = (q.comp (aeval g)).comp (aeval f) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  apply le_antisymm
  · intro F hF
    rw [RingHom.mem_ker, ← ev] at hF
    have hF' : aeval f F = 0 := h.eq_zero_of_aeval_eq_zero (aeval f F) hF
    change F ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q F = 0
    rw [factor, AlgHom.comp_apply, hF', map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change aeval u (X i - aeval g (f i)) = 0
    rw [map_sub, aeval_X, ← AlgHom.comp_apply, back, hf, sub_self]

/-- Full non-CM relation polynomial in the same five variables. -/
def noncmGenerator (K : Type*) [Field K] : MvPolynomial (Fin 5) K :=
  X 0 - 2 * (X 1 * X 4 + X 3 * X 2 - X 1 * X 2)

/-- The order π, K, K', E, E' is shared with the CM case below. -/
theorem noncm_five_kernel {p k k' e e' : E}
    (h : AlgebraicIndependent K ![k, k', e, e'])
    (hp : p = 2 * (k * e' + e * k' - k * k')) :
    RingHom.ker (aeval (R := K) ![p, k, k', e, e']).toRingHom =
      Ideal.span {noncmGenerator K} := by
  let f : Fin 5 → MvPolynomial (Fin 4) K :=
    ![2 * (X 0 * X 3 + X 2 * X 1 - X 0 * X 1), X 0, X 1, X 2, X 3]
  let g : Fin 4 → MvPolynomial (Fin 5) K := ![X 1, X 2, X 3, X 4]
  have hf : ∀ i, aeval ![k, k', e, e'] (f i) = ![p, k, k', e, e'] i := by
    intro i
    fin_cases i <;> simp [f, hp]
  have hg : ∀ j, aeval ![p, k, k', e, e'] (g j) = ![k, k', e, e'] j := by
    intro j
    fin_cases j <;> simp [g]
  rw [substitution_kernel h _ f g hf hg]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [g, f, noncmGenerator]
  · apply Ideal.span_mono
    rintro z (rfl : z = noncmGenerator K)
    exact ⟨0, by simp [g, f, noncmGenerator]⟩

theorem noncm_five_prime (K : Type*) [Field K] :
    (Ideal.span {noncmGenerator K}).IsPrime := by
  let k : Fin 4 → MvPolynomial (Fin 4) K := X
  have hi : AlgebraicIndependent K ![k 0, k 1, k 2, k 3] := by
    have heq : ![k 0, k 1, k 2, k 3] = k := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact MvPolynomial.algebraicIndependent_X _ _
  rw [← noncm_five_kernel hi rfl]
  exact RingHom.ker_isPrime _

/-- Order of variables is π, K, K', E, E'. Parameters satisfy K' = r K
and π = 4 r K (E - α K). -/
def cmIdeal (r α : K) : Ideal (MvPolynomial (Fin 5) K) :=
  Ideal.span {X 0 - 4 * C r * X 1 * (X 3 - C α * X 1),
    X 2 - C r * X 1,
    X 4 - C r * (X 3 + (1 - 2 * C α) * X 1)}

local notation "φ" => algebraMap K E

/-- The entire CM kernel, with three explicit generators. -/
theorem cm_five_kernel {p k k' e e' : E} (h : AlgebraicIndependent K ![k, e])
    (r α : K) (hp : p = 4 * φ r * k * (e - φ α * k))
    (hk : k' = φ r * k) (he : e' = φ r * (e + (1 - 2 * φ α) * k)) :
    RingHom.ker (aeval (R := K) ![p, k, k', e, e']).toRingHom = cmIdeal r α := by
  let f : Fin 5 → MvPolynomial (Fin 2) K :=
    ![4 * C r * X 0 * (X 1 - C α * X 0), X 0, C r * X 0, X 1,
      C r * (X 1 + (1 - 2 * C α) * X 0)]
  let g : Fin 2 → MvPolynomial (Fin 5) K := ![X 1, X 3]
  have hf : ∀ i, aeval ![k, e] (f i) = ![p, k, k', e, e'] i := by
    intro i
    fin_cases i <;> simp [f, hp, hk, he]
  have hg : ∀ j, aeval ![p, k, k', e, e'] (g j) = ![k, e] j := by
    intro j
    fin_cases j <;> simp [g]
  rw [substitution_kernel h _ f g hf hg]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [g, f]
    all_goals apply Ideal.subset_span
    all_goals simp
  · unfold cmIdeal
    apply Ideal.span_le.mpr
    intro z hz
    apply Ideal.subset_span
    rcases hz with (rfl | rfl | rfl)
    · exact ⟨0, by simp [g, f]⟩
    · exact ⟨2, by simp [g, f]⟩
    · exact ⟨4, by simp [g, f]⟩

/-- Primality holds for all parameters without a numerical realization. -/
theorem cm_five_prime (r α : K) : (cmIdeal r α).IsPrime := by
  let k := (X (0 : Fin 2) : MvPolynomial (Fin 2) K)
  let e := (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
  have hi : AlgebraicIndependent K ![k, e] := by
    have heq : ![k, e] = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
      funext i
      fin_cases i <;> rfl
    rw [heq]
    exact MvPolynomial.algebraicIndependent_X _ _
  rw [← cm_five_kernel hi r α rfl rfl rfl]
  exact RingHom.ker_isPrime _

/-- Starting from the classical independent pair K, π, the CM equation
identifies π as a polynomial in K,E. Legendre then determines E'. -/
theorem cm_kernel_of_legendre {L : Type*} [Field L] [Algebra K L] [CharZero L]
    {p k k' e e' : L} (h : AlgebraicIndependent K ![k, p])
    (r α : K) (hp : p = 4 * algebraMap K L r * k * (e - algebraMap K L α * k))
    (hk : k' = algebraMap K L r * k) (hleg : p = 2 * (k * e' + e * k' - k * k')) :
    RingHom.ker (aeval (R := K) ![p, k, k', e, e']).toRingHom = cmIdeal r α := by
  have hk0 : k ≠ 0 := (h.transcendental 0).ne_zero
  have hi : AlgebraicIndependent K ![k, e] := by
    let t := ![k, e]
    let R := Algebra.adjoin K (Set.range t)
    have ak : IsAlgebraic R k := coordinate_alg K t 0
    have ae : IsAlgebraic R e := coordinate_alg K t 1
    have ar : IsAlgebraic R (algebraMap K L r) := coefficient_alg _ _
    have aa : IsAlgebraic R (algebraMap K L α) := coefficient_alg _ _
    have a4 : IsAlgebraic R (4 : L) := by
      simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := L) (4 : R))
    apply independent_of_recovery h
    intro i
    fin_cases i
    · exact ak
    · change IsAlgebraic R p
      rw [hp]
      exact ((a4.mul ar).mul ak).mul (ae.sub (aa.mul ak))
  apply cm_five_kernel hi r α hp hk
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : L) ≠ 0) hk0)
  rw [hp, hk] at hleg
  calc
    _ = 2 * (k * e' + e * (algebraMap K L r * k) - k * (algebraMap K L r * k)) -
        2 * (e * (algebraMap K L r * k) - k * (algebraMap K L r * k)) := by ring
    _ = _ := by rw [← hleg]; ring

end
end ExactResults.EllipseCMKernel
