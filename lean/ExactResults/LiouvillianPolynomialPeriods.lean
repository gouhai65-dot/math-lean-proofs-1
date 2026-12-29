module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Periods of gcds of polynomial values

The certificate is an identity of integer polynomials, checked before
evaluation. A nonzero integer in the ideal supplies a period, not
necessarily the least period. A common polynomial factor is restored
after the periodic part is extracted.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianPolynomialPeriods

open Finset Polynomial
variable {ι : Type} [Fintype ι]

def valueGCD (f : ι → ℤ[X]) (m : ℤ) : ℤ :=
  univ.gcd fun i => (f i).eval m

variable {f t : ι → ℤ[X]} {L : ℤ}

theorem valueGCD_nonneg (f : ι → ℤ[X]) (m : ℤ) :
    0 ≤ valueGCD f m :=
  Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

theorem valueGCD_dvd (f : ι → ℤ[X]) (m : ℤ) (i : ι) :
    valueGCD f m ∣ (f i).eval m :=
  Finset.gcd_dvd (f := fun j => (f j).eval m) (mem_univ i)

theorem valueGCD_dvd_const (h : ∑ i, f i * t i = C L) (m : ℤ) :
    valueGCD f m ∣ L := by
  have he := congrArg (Polynomial.evalRingHom m) h
  rw [map_sum] at he
  simp only [coe_evalRingHom, eval_C, eval_mul] at he
  rw [← he]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (valueGCD_dvd _ _ i) _

theorem valueGCD_pos (h : ∑ i, f i * t i = C L) (hn : L ≠ 0) (m : ℤ) :
    0 < valueGCD f m := by
  refine lt_of_le_of_ne (valueGCD_nonneg f m) (fun he => hn ?_)
  exact zero_dvd_iff.mp (he.symm ▸ valueGCD_dvd_const h m)

theorem valueGCD_dvd_of_sub (h : ∑ i, f i * t i = C L) {m n : ℤ}
    (hsub : L ∣ m - n) : valueGCD f m ∣ valueGCD f n := by
  apply Finset.dvd_gcd
  intro i _
  have hd : valueGCD f m ∣ (f i).eval m - (f i).eval n :=
    (valueGCD_dvd_const h m).trans (hsub.trans (sub_dvd_eval_sub m n (f i)))
  exact (dvd_sub_right (valueGCD_dvd _ _ i)).mp hd

theorem valueGCD_congr (h : ∑ i, f i * t i = C L) {m n : ℤ}
    (hsub : L ∣ m - n) : valueGCD f m = valueGCD f n :=
  Int.dvd_antisymm (valueGCD_nonneg f m) (valueGCD_nonneg f n)
    (valueGCD_dvd_of_sub h hsub) (valueGCD_dvd_of_sub h ((dvd_neg.mpr hsub).trans
      (by rw [neg_sub])))

theorem valueGCD_periodic (h : ∑ i, f i * t i = C L) :
    Function.Periodic (valueGCD f) L := by
  intro m
  apply valueGCD_congr h
  simp

theorem valueGCD_mul (D : ℤ[X]) (f : ι → ℤ[X]) (m : ℤ) :
    valueGCD (fun i => D * f i) m = |D.eval m| * valueGCD f m := by
  unfold valueGCD
  simp only [eval_mul, Finset.gcd_mul_left, Int.abs_eq_normalize]

theorem valueGCD_factor_on_class (h : ∑ i, f i * t i = C L)
    (D : ℤ[X]) {m r : ℤ} (hsub : L ∣ m - r) :
    valueGCD (fun i => D * f i) m = |D.eval m| * valueGCD f r := by
  rw [valueGCD_mul, valueGCD_congr h hsub]

/-- The normalized column has an integral linear combination equal to one. -/
theorem primitiveColumn_of_gcd (a : ι → ℤ) (hn : univ.gcd a ≠ 0) :
    ∃ t : ι → ℤ, ∑ i, a i / univ.gcd a * t i = 1 := by
  obtain ⟨t, ht⟩ := univ.gcd_eq_sum_mul a
  refine ⟨t, mul_left_cancel₀ hn ?_⟩
  rw [Finset.mul_sum, mul_one]
  conv_rhs => rw [ht]
  apply sum_congr rfl
  intro i hi
  rw [← mul_assoc, Int.mul_ediv_cancel' (Finset.gcd_dvd hi)]

open scoped nonZeroDivisors

theorem clearIntegerPolynomial (p : ℚ[X]) :
    ∃ L : ℤ, L ≠ 0 ∧ ∃ P : ℤ[X], P.map (algebraMap ℤ ℚ) = L • p := by
  obtain ⟨b, hb, he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ p
  exact ⟨b, mem_nonZeroDivisors_iff_ne_zero.mp hb, _, he⟩

theorem clearIntegerPolynomials (p : ι → ℚ[X]) :
    ∃ L : ℤ, L ≠ 0 ∧ ∃ P : ι → ℤ[X], ∀ i, (P i).map (algebraMap ℤ ℚ) = L • p i := by
  classical
  choose a ha P hP using fun i => clearIntegerPolynomial (p i)
  let L := ∏ i, a i
  have hd : ∀ i, ∃ k, L = a i * k :=
    fun i => Finset.dvd_prod_of_mem a (mem_univ i)
  choose k hk using hd
  refine ⟨L, Finset.prod_ne_zero_iff.mpr fun i _ => ha i, fun i => k i • P i, fun i => ?_⟩
  change Polynomial.mapRingHom (algebraMap ℤ ℚ) (k i • P i) = _
  rw [map_zsmul]
  change k i • (P i).map (algebraMap ℤ ℚ) = _
  rw [hP i, hk i, mul_comm, mul_smul]

theorem valueGCD_certificate
    (hf : univ.gcd (fun i => (f i).map (algebraMap ℤ ℚ)) = 1) :
    ∃ L : ℤ, L ≠ 0 ∧ ∃ t : ι → ℤ[X], ∑ i, f i * t i = C L := by
  obtain ⟨p, hp⟩ := univ.gcd_eq_sum_mul (fun i => (f i).map (algebraMap ℤ ℚ))
  rw [hf] at hp
  obtain ⟨L, hL, P, hP⟩ := clearIntegerPolynomials p
  refine ⟨L, hL, P, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (by exact Int.cast_injective)
  rw [Polynomial.map_sum, Polynomial.map_C]
  simp only [Polynomial.map_mul, hP, mul_smul_comm, ← Finset.smul_sum, ← hp]
  simp

theorem valueGCD_period_of_coprime
    (hf : univ.gcd (fun i => (f i).map (algebraMap ℤ ℚ)) = 1) :
    ∃ M : ℤ, 0 < M ∧ Function.Periodic (valueGCD f) M ∧
        ∀ m, 0 < valueGCD f m ∧ valueGCD f m ∣ M := by
  obtain ⟨L, hL, t, ht⟩ := valueGCD_certificate hf
  refine ⟨|L|, abs_pos.mpr hL, ?_, fun m => ⟨valueGCD_pos ht hL m,
    by rw [← Int.natCast_natAbs, Int.dvd_natAbs]; exact valueGCD_dvd_const ht m⟩⟩
  intro m
  apply valueGCD_congr ht
  rw [add_sub_cancel_left, ← Int.natCast_natAbs, Int.dvd_natAbs]

end ExactResults.LiouvillianPolynomialPeriods
