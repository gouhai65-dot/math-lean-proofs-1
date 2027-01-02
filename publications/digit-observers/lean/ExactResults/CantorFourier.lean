module

public import ExactResults.DigitPlane
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Rational projections of the four-symbol Cantor law

The proof does not evaluate an infinite product. A zero of a Fourier
coefficient at a resonant frequency would descend along the sequence
of ternary divisions to zero frequency, where the value is one.
-/

@[expose] public section

namespace ExactResults.CantorFourier

open ExactResults.DigitPlane MeasureTheory Real Filter Set Topology
open scoped ENNReal FourierTransform

noncomputable section

def expTurn (x : ℝ) : ℂ := (𝐞 x : ℂ)

theorem expTurn_continuous : Continuous expTurn :=
  continuous_subtypeVal.comp Real.continuous_fourierChar

theorem expTurn_mul (x y : ℝ) : expTurn (x+y) = expTurn x * expTurn y := by
  unfold expTurn
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

theorem expTurn_nat_mul (m : ℕ) (x : ℝ) : expTurn (m*x) = expTurn x ^ m := by
  unfold expTurn
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_pow]

theorem expTurn_int (m : ℤ) : expTurn m = 1 := by
  rw [expTurn, Real.fourierChar_apply]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  ring

theorem split_nonzero {x : ℝ} (n : ℕ) (h : ∃ m : ℤ, (3:ℝ)^n*x = m) :
    1 + expTurn x ≠ 0 := by
  obtain ⟨m,hm⟩ := h
  intro he
  have hneg : expTurn x = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
  have hr := expTurn_nat_mul (3^n) x
  push_cast at hr
  rw [hm, expTurn_int, hneg, (show Odd (3^n : ℕ) from (by decide : Odd 3).pow).neg_one_pow] at hr
  norm_num at hr

def coeff (t u : ℝ) : ℂ := ∫ w, expTurn (-(line t w * u)) ∂law

theorem coeff_integrable (t u : ℝ) :
    Integrable (fun w => expTurn (-(line t w * u))) law := by
  have hm := expTurn_continuous.measurable.comp
    (((line_measurable t).mul (measurable_const (a := u))).neg)
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun w => (Circle.norm_coe _).le)

theorem coeff_scale (t u : ℝ) :
    coeff t (3*u) = (1 + expTurn (-2*u)) * (1 + expTurn (2*t*u)) / 4 * coeff t u := by
  have sub (i : Digit) :
      (∫ w, expTurn (-(line t (cons i w) * (3*u))) ∂law) =
      expTurn (-(step t i*u)) * coeff t u := by
    rw [coeff, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    rw [line_cons, ← expTurn_mul]
    congr 1
    ring
  rw [coeff, integral_first _ (coeff_integrable t (3*u))]
  change (∑ i : Fin 4, (1/4 : ℂ) * ∫ w, expTurn (-(line t (cons i w) * (3*u))) ∂law) = _
  rw [Fin.sum_univ_four, sub, sub, sub, sub]
  have h0 : expTurn 0 = 1 := by simpa using expTurn_int 0
  norm_num [step, dx, dy, h0]
  rw [show -(2 * u) = -2 * u by ring, show t * 2 * u = 2*t*u by ring,
    show -((2 - t * 2)*u) = -2*u + 2*t*u by ring, expTurn_mul]
  ring

theorem coeff_zero_limit (t q : ℝ) :
    Tendsto (fun n : ℕ => coeff t (q / 3^n)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => q / (3:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hzero : expTurn 0 = 1 := by simpa using expTurn_int 0
  have H := tendsto_integral_of_dominated_convergence (μ := law)
    (F := fun n : ℕ => fun w => expTurn (-(line t w * (q / 3^n))))
    (f := fun _ => (1:ℂ)) (fun _ => 1)
    (fun n => (coeff_integrable t _).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun w => (Circle.norm_coe _).le)
    (Eventually.of_forall fun w => by
      simpa only [mul_zero, neg_zero, hzero, Function.comp_def] using!
        (expTurn_continuous.tendsto _).comp (hlim.const_mul (line t w)).neg)
  simpa [coeff] using H

/-- If both coordinates are resonant at q, ternary descent prevents cancellation. -/
theorem coeff_ne_zero {t q : ℝ} (hq : ∃ j : ℤ, q = j)
    (ht : ∃ j : ℤ, t*q = j) : coeff t q ≠ 0 := by
  obtain ⟨a,ha⟩ := hq
  obtain ⟨b,hb⟩ := ht
  intro he
  have h : ∀ n : ℕ, coeff t (q / 3^n) = 0 := by
    intro n
    induction n with
    | zero => simpa using he
    | succ n ih =>
      let v := q / (3:ℝ)^(n+1)
      have hv : (3:ℝ)^(n+1) * v = q := by unfold v; field_simp
      have h₁ : 1 + expTurn (-2*v) ≠ 0 := by
        apply split_nonzero (n+1)
        refine ⟨-2*a, ?_⟩
        push_cast
        rw [← ha, ← hv]
        ring
      have h₂ : 1 + expTurn (2*t*v) ≠ 0 := by
        apply split_nonzero (n+1)
        refine ⟨2*b, ?_⟩
        push_cast
        rw [← hb, ← hv]
        ring
      rw [show q/(3:ℝ)^n = 3*v by unfold v; rw [pow_succ]; field_simp, coeff_scale] at ih
      exact (mul_eq_zero.mp ih).resolve_left (div_ne_zero (mul_ne_zero h₁ h₂) (by norm_num))
  have hl := coeff_zero_limit t q
  simp_rw [h] at hl
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hl)

theorem coeff_powers {t q : ℝ} (hq : ∃ j : ℤ, q = j)
    (ht : ∃ j : ℤ, t*q = j) (n : ℕ) :
    coeff t (3^n*q) = coeff t q := by
  obtain ⟨a,ha⟩ := hq
  obtain ⟨b,hb⟩ := ht
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, coeff_scale, ih,
      show (-2:ℝ) * (3^n*q) = ((-2*3^n*a : ℤ):ℝ) by push_cast; rw [← ha]; ring,
      show (2:ℝ) * t * (3^n*q) = ((2*3^n*b : ℤ):ℝ) by push_cast; rw [← hb]; ring,
      expTurn_int, expTurn_int]
    ring

/-- Riemann–Lebesgue for a finite absolutely continuous law, in the convention
of the Fourier transform used here. -/
theorem decay {ν : Measure ℝ} [IsFiniteMeasure ν] (hac : ν ≪ volume) :
    Tendsto (fun u : ℝ => ∫ x, expTurn (-(x*u)) ∂ν) atTop (𝓝 0) := by
  let f := fun x => ((ν.rnDeriv volume x).toReal : ℂ)
  have h := (Real.tendsto_integral_exp_smul_cocompact f).mono_left
    (atTop_le_cocompact (α := ℝ))
  refine h.congr' (Eventually.of_forall fun u => ?_)
  change (∫ x : ℝ, 𝐞 (-(x*u)) • f x) = ∫ x, expTurn (-(x*u)) ∂ν
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq ν volume hac]
  rw [integral_withDensity_eq_integral_toReal_smul (ν.measurable_rnDeriv volume)
    (ν.rnDeriv_lt_top volume)]
  apply integral_congr_ae
  filter_upwards with x
  rw [Circle.smul_def, smul_eq_mul, Complex.real_smul, mul_comm]
  rfl

/-- No absolute continuity for rational slopes, even with unreduced denominators. -/
theorem rational_projection {t : ℝ} (p : ℤ) (q : ℕ) (hq : 0 < q)
    (ht : t*q = (p:ℝ)) : ¬imageLine t ≪ volume := by
  intro hac
  have hu : ∃ j : ℤ, (q:ℝ) = j := ⟨q,by simp⟩
  have hv : ∃ j : ℤ, t*q = j := ⟨p,ht⟩
  have hlim : Tendsto (fun n : ℕ => (3:ℝ)^n*q) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).atTop_mul_const
      (by exact_mod_cast hq : (0:ℝ)<q)
  have he (u : ℝ) : (∫ x, expTurn (-(x*u)) ∂(imageLine t)) = coeff t u := by
    have hm : Continuous (fun x : ℝ => expTurn (-(x*u))) :=
      expTurn_continuous.comp (continuous_id.mul continuous_const).neg
    rw [imageLine, integral_map (line_measurable t).aemeasurable hm.aestronglyMeasurable]
    rfl
  have hg := (decay hac).comp hlim
  simp only [Function.comp_def, he, coeff_powers hu hv] at hg
  exact coeff_ne_zero hu hv (tendsto_nhds_unique tendsto_const_nhds hg)

end

end ExactResults.CantorFourier
