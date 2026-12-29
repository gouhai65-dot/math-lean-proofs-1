module

public import ExactResults.LiouvillianPolynomialPeriods
public import Mathlib.Analysis.Polynomial.Basic

/-!
# Rational phase tests on integer parameters

The eventual integrality test includes nonconstant denominators.
After Euclidean division, a nonzero proper fraction eliminates all
large integer parameters. In the polynomial case clearing denominators
gives a period. The periodicity predicate also allows a finite list
of tests and changing the criterion on a bounded initial range.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRationalPhase
open ExactResults.LiouvillianPolynomialPeriods

open Filter Polynomial
open scoped Topology

def stableResidues (p : ℤ → Prop) : Prop :=
  ∃ L : ℤ, L ≠ 0 ∧ ∃ B : ℤ, ∀ m n : ℤ, B ≤ m → B ≤ n → L ∣ m - n → (p m ↔ p n)

theorem stableResidues_of_const {p : ℤ → Prop} {q : Prop} (h : ∀ᶠ m in atTop, p m ↔ q) :
    stableResidues p := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp h
  exact ⟨1, one_ne_zero, B, fun m n hm hn _ => (hB m hm).trans (hB n hn).symm⟩

theorem stableResidues_congr {p q : ℤ → Prop}
    (hp : stableResidues p) (h : ∀ᶠ m in atTop, p m ↔ q m) :
    stableResidues q := by
  obtain ⟨L, hL, M, hM⟩ := hp
  obtain ⟨B, hB⟩ := eventually_atTop.mp h
  refine ⟨L, hL, max M B, fun m n hm hn hd => ?_⟩
  obtain ⟨hmM, hmB⟩ := max_le_iff.mp hm
  obtain ⟨hnM, hnB⟩ := max_le_iff.mp hn
  exact (hB m hmB).symm.trans ((hM m n hmM hnM hd).trans (hB n hnB))

theorem stableResidues_and {p q : ℤ → Prop}
    (hp : stableResidues p) (hq : stableResidues q) :
    stableResidues fun m => p m ∧ q m := by
  obtain ⟨L, hL, M, hM⟩ := hp
  obtain ⟨K, hK, B, hB⟩ := hq
  refine ⟨L * K, mul_ne_zero hL hK, max M B, fun m n hm hn hd => ?_⟩
  obtain ⟨hmM, hmB⟩ := max_le_iff.mp hm
  obtain ⟨hnM, hnB⟩ := max_le_iff.mp hn
  exact and_congr (hM m n hmM hnM ((dvd_mul_right _ _).trans hd))
    (hB m n hmB hnB ((dvd_mul_left _ _).trans hd))

theorem stableResidues_all {ι : Type} [Fintype ι] {p : ι → ℤ → Prop}
    (h : ∀ i, stableResidues (p i)) : stableResidues fun m => ∀ i, p i m := by
  classical
  suffices ∀ s : Finset ι, stableResidues fun m => ∀ i ∈ s, p i m by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact stableResidues_of_const (q := True) (by simp)
  | insert i s _ ih =>
    simpa only [Finset.forall_mem_insert] using stableResidues_and (h i) ih

def rationalIntegral (x : ℚ) : Prop := ∃ z : ℤ, x = (z : ℚ)

theorem eval_clear_integer (p : ℚ[X]) :
    ∃ L : ℤ, L ≠ 0 ∧ ∃ F : ℤ[X], ∀ m : ℤ, (L : ℚ) * p.eval (m : ℚ) = ((F.eval m : ℤ) : ℚ) := by
  obtain ⟨L, hn, F, hF⟩ := clearIntegerPolynomial p
  refine ⟨L, hn, F, fun m => ?_⟩
  have he := eval_map_apply (p := F) (algebraMap ℤ ℚ) m
  rw [hF, eval_smul, zsmul_eq_mul] at he
  exact he

theorem polynomialIntegral_period (p : ℚ[X]) :
    stableResidues fun m => rationalIntegral (p.eval (m : ℚ)) := by
  obtain ⟨L, hn, F, hF⟩ := eval_clear_integer p
  have hiff (m : ℤ) : rationalIntegral (p.eval (m : ℚ)) ↔ L ∣ F.eval m := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, Int.cast_injective (α := ℚ) ?_⟩
      rw [← hF, hz, Int.cast_mul]
    · rintro ⟨z, hz⟩
      refine ⟨z, mul_left_cancel₀ (Int.cast_ne_zero.mpr hn : (L : ℚ) ≠ 0) ?_⟩
      rw [hF, hz, Int.cast_mul]
  refine ⟨L, hn, 0, fun m n _ _ hd => ?_⟩
  dsimp only
  rw [hiff m, hiff n]
  have hs := hd.trans (sub_dvd_eval_sub m n F)
  exact ⟨fun hm => (dvd_sub_right hm).mp hs, fun hn' => (dvd_sub_left hn').mp hs⟩

theorem integer_eval_eventually_ne {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ m : ℤ in atTop, p.eval (m : ℚ) ≠ 0 :=
  (tendsto_intCast_atTop_atTop (R := ℚ)).eventually (eventually_atTop_not_isRoot hp)

theorem properFraction_not_integral (p q : ℚ[X]) (hq : q ≠ 0) (hr : p % q ≠ 0) :
    ∀ᶠ m : ℤ in atTop, ¬rationalIntegral (p.eval (m : ℚ) / q.eval (m : ℚ)) := by
  obtain ⟨L, hn, F, hF⟩ := eval_clear_integer (p / q)
  let error : ℤ → ℚ := fun m => L * ((p % q).eval (m : ℚ) / q.eval (m : ℚ))
  have ht : Tendsto error atTop (𝓝 0) := by
    have h := (div_tendsto_atTop_zero_of_degree_lt (degree_mod_lt p hq)).comp
      (tendsto_intCast_atTop_atTop (R := ℚ))
    simpa [error, Function.comp_def] using h.const_mul (L : ℚ)
  filter_upwards [integer_eval_eventually_ne hq, integer_eval_eventually_ne hr,
    (tendsto_order.mp ht).1 (-1) (neg_one_lt_zero), (tendsto_order.mp ht).2 1 zero_lt_one]
      with m hm hrm hlo hhi
  rintro ⟨z, hz⟩
  have he : error m = ((L * z - F.eval m : ℤ) : ℚ) := by
    have hsum := congrArg (eval (m : ℚ)) (EuclideanDomain.mod_add_div p q)
    rw [eval_add, eval_mul] at hsum
    have hdiv : (p % q).eval (m : ℚ) / q.eval (m : ℚ) =
        (z : ℚ) - (p / q).eval (m : ℚ) := by
      rw [← hz, ← hsum, add_div, mul_div_cancel_left₀ _ hm, add_sub_cancel_right]
    dsimp [error]
    rw [hdiv, mul_sub, hF, Int.cast_sub, Int.cast_mul]
  have hem : error m ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hn) (div_ne_zero hrm hm)
  rw [he, Int.cast_ne_zero] at hem
  have hlt := abs_lt.mpr (And.intro hlo hhi)
  rw [he, ← Int.cast_abs] at hlt
  exact (not_lt_of_ge (Int.one_le_abs hem)) (by exact_mod_cast hlt)

theorem rationalIntegral_period (p q : ℚ[X]) (hq : q ≠ 0) :
    stableResidues fun m => rationalIntegral (p.eval (m : ℚ) / q.eval (m : ℚ)) := by
  by_cases hr : p % q = 0
  · refine stableResidues_congr (polynomialIntegral_period (p / q)) ?_
    filter_upwards [integer_eval_eventually_ne hq] with m hm
    have he := congrArg (eval (m : ℚ)) (EuclideanDomain.mod_add_div p q)
    rw [hr, eval_add, eval_zero, zero_add, eval_mul] at he
    rw [← he, mul_div_cancel_left₀ _ hm]
  · exact stableResidues_of_const (q := False)
      ((properFraction_not_integral p q hq hr).mono fun m hm => iff_false_intro hm)

end ExactResults.LiouvillianRationalPhase
