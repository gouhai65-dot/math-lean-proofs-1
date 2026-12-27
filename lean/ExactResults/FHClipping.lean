module

public import ExactResults.FHPoles
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The integral of a single clipped reciprocal square. -/

@[expose] public section

namespace ExactResults.FHClipping

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
open FHPoles

noncomputable section

def sine (n : ℕ) (x : ℝ) := Real.sin (Real.pi * ((n : ℝ)*x))

def term (n : ℕ) (x : ℝ) := 1 / ((n : ℝ)^3 * (sine n x)^2)

lemma term_nonneg (n : ℕ) (x : ℝ) : 0 ≤ term n x := by
  unfold term
  positivity

lemma sin_abs_shift (u : ℝ) (k : ℤ) :
    |Real.sin (Real.pi * (u - k))| = |Real.sin (Real.pi * u)| := by
  rw [mul_sub, mul_comm Real.pi (k : ℝ), Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
  simp

lemma sine_bounds (n : ℕ) (x : ℝ) :
    2 * res n x ≤ |sine n x| ∧ |sine n x| ≤ Real.pi * res n x := by
  have hπ := Real.pi_pos
  unfold sine
  rw [← sin_abs_shift _ (round ((n : ℝ)*x))]
  have hh : |Real.pi * ((n : ℝ)*x - round ((n : ℝ)*x))| = Real.pi * res n x := by
    rw [abs_mul, abs_of_pos hπ]
    rfl
  have h := Real.mul_abs_le_abs_sin (hh.trans_le
     (show Real.pi * res n x ≤ Real.pi / 2 from
        by nlinarith [mul_le_mul_of_nonneg_left (res_le n x) hπ.le]))
  rw [hh, ← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at h
  exact ⟨h,Real.abs_sin_le_abs.trans hh.le⟩

lemma sine_ne {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 0 < n) : sine n x ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num) (res_pos hn hx)) (sine_bounds n x).1)

def cap (n : ℕ) (b x : ℝ) := min 1 (b^2 / (sine n x)^2)

lemma cap_meas (n : ℕ) (b : ℝ) : Measurable (cap n b) := by
  unfold cap sine
  fun_prop

lemma cap_nonneg (n : ℕ) (b x : ℝ) : 0 ≤ cap n b x :=
  le_min zero_le_one (by positivity)

lemma cap_sublevel {n : ℕ} (hn : 0 < n) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    (volume.restrict unit) {x | t ≤ cap n b x}
       ≤ ENNReal.ofReal (4*b) * ENNReal.ofReal (t ^ (-(1/2 : ℝ))) := by
  rw [Measure.restrict_apply' (show MeasurableSet unit from measurableSet_Icc), Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← div_eq_mul_inv]
  apply le_trans _ (small_residue hn (by positivity : 0 ≤ b / Real.sqrt t))
  apply measure_mono
  rintro x ⟨hx, hxu⟩
  refine ⟨hxu, ?_⟩
  have h1 : t ≤ b^2 / (sine n x)^2 := (le_min_iff.mp hx).2
  have hs : sine n x ≠ 0 := by
    intro hz
    simp [hz] at h1
    linarith
  have h2 := (le_div_iff₀ (sq_pos_of_ne_zero hs)).mp h1
  have hs' : |sine n x| * Real.sqrt t ≤ b := by
    have hsq : (|sine n x| * Real.sqrt t)^2 ≤ b^2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt ht.le, mul_comm]
      exact h2
    nlinarith
  have ht' := Real.sqrt_pos_of_pos ht
  have hr : res n x ≤ |sine n x| := by linarith [(sine_bounds n x).1,res_nonneg n x]
  exact hr.trans ((le_div_iff₀ ht').mpr hs')

lemma power_integral :
    (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal (t ^ (-(1/2 : ℝ)))) = ENNReal.ofReal 2 := by
  have h : (-1 : ℝ) < -(1/2 : ℝ) := by norm_num
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (a := (0 : ℝ)) (b := 1)
    zero_le_one).mp (intervalIntegral.intervalIntegrable_rpow' h)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun t => t ^ (-(1/2 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl h), Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

/-- A clipped single-term integral. Division at a pole uses the real-field
convention. The exceptional rationals are removed in the a.e. conclusions. -/
theorem clipped_estimate {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    (∫⁻ x in unit, ENNReal.ofReal (min 1 (b^2 / (sine n x)^2))) ≤
       ENNReal.ofReal (8*b) := by
  change (∫⁻ x in unit, ENNReal.ofReal (cap n b x)) ≤ _
  have hnn : 0 ≤ᵐ[volume.restrict unit] cap n b :=
    Eventually.of_forall (cap_nonneg n b)
  rw [lintegral_eq_lintegral_meas_le _ hnn (cap_meas n b).aemeasurable]
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (4*b) *
                                 ENNReal.ofReal (t ^ (-(1/2 : ℝ)))
  calc
    _ ≤ ∫⁻ t : ℝ in Ioi 0, (Ioc (0 : ℝ) 1).indicator f t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases h : t ≤ 1
      · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht,h⟩)]
        exact cap_sublevel hn hb ht
      · have hem : {x | t ≤ cap n b x} = ∅ := by
          ext x
          simp [cap,h]
        rw [hem,measure_empty]
        exact zero_le
    _ ≤ ∫⁻ t : ℝ, (Ioc (0 : ℝ) 1).indicator f t := by
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc]
      unfold f
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, power_integral,
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end

end ExactResults.FHClipping
