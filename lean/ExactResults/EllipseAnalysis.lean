module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Complete elliptic integrals and ascending Landen transformation

Conventions: the argument is the modulus, not its square. We substitute
φ = (θ + arcsin (k sin θ))/2 on [0,π]. There is no singular inverse
at either endpoint. The explicit example concerns integrals of the
Euclidean speeds of actual parametrized ellipses.
-/

@[expose] public section
noncomputable section

open Real intervalIntegral
open MeasureTheory (volume)

namespace ExactResults.EllipseAnalysis

def D (k t : ℝ) : ℝ := √(1 - (k * sin t)^2)
def K (k : ℝ) : ℝ := ∫ t in 0..π/2, 1 / D k t
def E (k : ℝ) : ℝ := ∫ t in 0..π/2, D k t

def up (k : ℝ) : ℝ := 2 * √k / (1 + k)

private def phi (k t : ℝ) : ℝ := (t + arcsin (k * sin t)) / 2
private def dphi (k t : ℝ) : ℝ := (D k t + k * cos t) / (2 * D k t)

variable {k : ℝ}

private theorem range_sin (h₀ : 0 ≤ k) (h₁ : k < 1) (t : ℝ) :
    -1 < k * sin t ∧ k * sin t < 1 := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_sin t) h₀]
  · nlinarith [mul_le_mul_of_nonneg_left (sin_le_one t) h₀]

theorem D_pos (h₀ : 0 ≤ k) (h₁ : k < 1) (t : ℝ) : 0 < D k t := by
  obtain ⟨ha, hb⟩ := range_sin h₀ h₁ t
  exact sqrt_pos.mpr (by nlinarith)

theorem D_sq (h₀ : 0 ≤ k) (h₁ : k < 1) (t : ℝ) :
    (D k t)^2 = 1 - (k * sin t)^2 := by
  obtain ⟨ha, hb⟩ := range_sin h₀ h₁ t
  exact sq_sqrt (by nlinarith)

theorem continuous_D (k : ℝ) : Continuous (D k) := by
  unfold D
  fun_prop

theorem continuous_inv_D (h₀ : 0 ≤ k) (h₁ : k < 1) :
    Continuous (fun t => 1 / D k t) :=
  continuous_const.div (continuous_D k) (fun t => (D_pos h₀ h₁ t).ne')

theorem integrable_E (k a b : ℝ) : IntervalIntegrable (D k) volume a b :=
  (continuous_D k).intervalIntegrable _ _

theorem integrable_K (h₀ : 0 ≤ k) (h₁ : k < 1) (a b : ℝ) :
    IntervalIntegrable (fun t => 1 / D k t) volume a b :=
  (continuous_inv_D h₀ h₁).intervalIntegrable _ _

theorem up_mem (h₀ : 0 ≤ k) (h₁ : k < 1) : 0 ≤ up k ∧ up k < 1 := by
  have hk := sq_sqrt h₀
  have hn : √k ≠ 1 := by intro hx; rw [hx] at hk; linarith
  unfold up
  exact ⟨by positivity, (div_lt_one (by linarith : 0 < 1 + k)).mpr
    (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)])⟩

theorem up_sq (h₀ : 0 ≤ k) : up k ^ 2 = 4 * k / (1 + k)^2 := by
  rw [up, div_pow, mul_pow, sq_sqrt h₀]
  norm_num

set_option maxHeartbeats 800000 in
private theorem deriv_phi (h₀ : 0 ≤ k) (h₁ : k < 1) (t : ℝ) :
    HasDerivAt (phi k) (dphi k t) t := by
  obtain ⟨ha, hb⟩ := range_sin h₀ h₁ t
  have hd := (hasDerivAt_arcsin ha.ne' hb.ne).comp t
    ((hasDerivAt_sin t).const_mul k)
  have he : dphi k t = (1 + 1 / D k t * (k * cos t)) / 2 := by
    have hn := (D_pos h₀ h₁ t).ne'
    unfold dphi
    field_simp
  rw [he]
  unfold phi D
  simpa only [Function.comp_def, Pi.add_apply] using! ((hasDerivAt_id' t).add hd).div_const 2

private theorem D_cos_sq (h₀ : 0 ≤ k) (h₁ : k < 1) (t : ℝ) :
    (D k t)^2 - (k * cos t)^2 = 1 - k^2 := by
  rw [D_sq h₀ h₁]
  linear_combination -k^2 * sin_sq_add_cos_sq t

private theorem D_add_pos (h₀ : 0 ≤ k) (h₁ : k < 1) (t : ℝ) :
    0 < D k t + k * cos t := by
  have hp := D_pos h₀ h₁ t
  have hq := D_cos_sq h₀ h₁ t
  by_contra! he
  nlinarith [mul_nonpos_of_nonpos_of_nonneg he
    (show 0 ≤ D k t - k * cos t by linarith)]

private theorem cos_two_phi (h₀ : 0 ≤ k) (h₁ : k < 1) (t : ℝ) :
    cos (2 * phi k t) = cos t * D k t - k * sin t ^ 2 := by
  obtain ⟨ha, hb⟩ := range_sin h₀ h₁ t
  rw [phi, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), cos_add, cos_arcsin,
    sin_arcsin ha.le hb.le, D]
  ring

private theorem D_change (h₀ : 0 ≤ k) (h₁ : k < 1) (t : ℝ) :
    D (up k) (phi k t) = (D k t + k * cos t) / (1 + k) := by
  have hu := up_mem h₀ h₁
  have hp := D_pos hu.1 hu.2 (phi k t)
  have hq := div_pos (D_add_pos h₀ h₁ t) (show 0 < 1 + k by linarith)
  apply (sq_eq_sq₀ hp.le hq.le).mp
  rw [D_sq hu.1 hu.2, mul_pow, up_sq h₀, div_pow]
  have he := cos_two_phi h₀ h₁ t
  rw [cos_two_mul_eq_one_sub] at he
  have hn : 0 < 1 + k := by linarith
  field_simp
  linear_combination 2 * k * he - D_cos_sq h₀ h₁ t - 2 * k^2 * sin_sq_add_cos_sq t

private theorem substitution (h₀ : 0 ≤ k) (h₁ : k < 1) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in 0..π/2, f t) = ∫ t in 0..π, f (phi k t) * dphi k t := by
  have hcont : Continuous (dphi k) := by
    unfold dphi
    exact ((continuous_D k).add (continuous_const.mul continuous_cos)).div
      (continuous_const.mul (continuous_D k))
      (fun t => mul_ne_zero (by norm_num) (D_pos h₀ h₁ t).ne')
  have hh := integral_comp_mul_deriv (a := 0) (b := π)
    (fun t _ => deriv_phi h₀ h₁ t) hcont.continuousOn hf
  have hs : phi k 0 = 0 := by simp [phi]
  have ht : phi k π = π/2 := by simp [phi]
  rw [hs, ht] at hh
  exact hh.symm

private theorem half_twice {f : ℝ → ℝ} (hf : Continuous f)
    (hs : ∀ t, f (π - t) = f t) :
    (∫ t in 0..π, f t) = 2 * ∫ t in 0..π/2, f t := by
  have h := integral_comp_sub_left (a := 0) (b := π/2) f π
  simp_rw [hs, show π - π/2 = π/2 by ring, sub_zero] at h
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 (π/2))
    (hf.intervalIntegrable (π/2) π), ← h]
  ring

theorem K_full (h₀ : 0 ≤ k) (h₁ : k < 1) :
    (∫ t in 0..π, 1 / D k t) = 2 * K k :=
  half_twice (continuous_inv_D h₀ h₁) (by intro t; simp [D, sin_pi_sub])

theorem E_full (k : ℝ) : (∫ t in 0..π, D k t) = 2 * E k :=
  half_twice (continuous_D k) (by intro t; simp [D, sin_pi_sub])

theorem landen_K (h₀ : 0 ≤ k) (h₁ : k < 1) : K (up k) = (1 + k) * K k := by
  obtain ⟨hu, hv⟩ := up_mem h₀ h₁
  change (∫ t in 0..π/2, 1 / D (up k) t) = _
  rw [substitution h₀ h₁ (continuous_inv_D hu hv)]
  calc
    _ = ∫ t in 0..π, ((1 + k)/2) * (1 / D k t) := by
      apply integral_congr
      intro t _
      dsimp only
      rw [D_change h₀ h₁, dphi]
      have ha := (D_add_pos h₀ h₁ t).ne'
      have hb := (D_pos h₀ h₁ t).ne'
      have hc : 0 < 1 + k := by linarith
      field_simp
    _ = _ := by rw [integral_const_mul, K_full h₀ h₁]; ring

private theorem E_change (h₀ : 0 ≤ k) (h₁ : k < 1) (t : ℝ) :
    D (up k) (phi k t) * dphi k t =
      (2 * D k t - (1 - k^2) * (1 / D k t) + (2 * k) * cos t) / (2 * (1 + k)) := by
  rw [D_change h₀ h₁, dphi]
  have hb := (D_pos h₀ h₁ t).ne'
  have hc : 0 < 1 + k := by linarith
  field_simp
  linear_combination -D_cos_sq h₀ h₁ t

theorem landen_E (h₀ : 0 ≤ k) (h₁ : k < 1) :
    E (up k) = (2 * E k - (1 - k^2) * K k) / (1 + k) := by
  change (∫ t in 0..π/2, D (up k) t) = _
  rw [substitution h₀ h₁ (continuous_D (up k))]
  simp_rw [E_change h₀ h₁]
  have ha := (integrable_E k 0 π).const_mul (2 : ℝ)
  have hb := (integrable_K h₀ h₁ 0 π).const_mul (1 - k^2)
  have hc := (continuous_cos.intervalIntegrable (μ := volume) 0 π).const_mul (2 * k)
  rw [integral_div, integral_add (ha.sub hb) hc, integral_sub ha hb,
    integral_const_mul, integral_const_mul, integral_const_mul, E_full, K_full h₀ h₁,
    integral_cos, sin_zero, sin_pi]
  have ha₁ : 0 < 1 + k := by linarith
  field_simp
  ring

theorem landen_three (h₀ : 0 ≤ k) (h₁ : k < 1) :
    2 * (1 - k) * E k - (3 + k) * (1 + k) * E (up k) +
      (1 + up k) * (1 + k)^2 * E (up (up k)) = 0 := by
  obtain ⟨hu, hv⟩ := up_mem h₀ h₁
  have ha : 0 < 1 + k := by linarith
  have hb : 0 < 1 + up k := by linarith
  rw [landen_E hu hv, landen_K h₀ h₁, landen_E h₀ h₁, up_sq h₀]
  field_simp
  ring

def orbit (k : ℝ) : ℕ → ℝ
  | 0 => k
  | n+1 => up (orbit k n)

theorem orbit_mem (h₀ : 0 ≤ k) (h₁ : k < 1) (n : ℕ) :
    0 ≤ orbit k n ∧ orbit k n < 1 := by
  induction n with
  | zero => exact ⟨h₀, h₁⟩
  | succ n ih => exact up_mem ih.1 ih.2

theorem landen_orbit (h₀ : 0 ≤ k) (h₁ : k < 1) (n : ℕ) :
    2 * (1 - orbit k n) * E (orbit k n) -
      (3 + orbit k n) * (1 + orbit k n) * E (orbit k (n+1)) +
      (1 + orbit k (n+1)) * (1 + orbit k n)^2 * E (orbit k (n+2)) = 0 :=
  landen_three (orbit_mem h₀ h₁ n).1 (orbit_mem h₀ h₁ n).2

theorem landen_example :
    18 * E (1/9) - 35 * E (3/5) + 20 * E (√15/4) = 0 := by
  have ha : up (1/9) = 3/5 := by
    apply (sq_eq_sq₀ (up_mem (by norm_num : (0 : ℝ) ≤ 1/9) (by norm_num)).1
      (by norm_num : (0 : ℝ) ≤ 3/5)).mp
    rw [up_sq (by norm_num)]
    norm_num
  have hb : up (3/5) = √15/4 := by
    apply (sq_eq_sq₀ (up_mem (by norm_num : (0 : ℝ) ≤ 3/5) (by norm_num)).1
      (by positivity : (0 : ℝ) ≤ √15/4)).mp
    rw [up_sq (by norm_num), div_pow, sq_sqrt (by norm_num)]
    norm_num
  have h := landen_three (by norm_num : (0 : ℝ) ≤ 1/9) (by norm_num)
  rw [ha, hb] at h
  linear_combination 81/8 * h

end ExactResults.EllipseAnalysis
