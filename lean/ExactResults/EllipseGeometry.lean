module

public import ExactResults.EllipseAnalysis

/-!
# Measuring the parametrized ellipse

The perimeter is the full-turn integral of the Euclidean speed. The
oriented area integral is evaluated separately from the length integral.
-/

@[expose] public section
noncomputable section
open Real intervalIntegral
open MeasureTheory (volume)
namespace ExactResults.EllipseGeometry
open ExactResults.EllipseAnalysis

def xCoord (a t : ℝ) := a * sin t
def yCoord (b t : ℝ) := -b * cos t

theorem on_ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (xCoord a t / a)^2 + (yCoord b t / b)^2 = 1 := by
  rw [xCoord, yCoord, neg_mul, neg_div, mul_div_cancel_left₀ _ ha.ne',
    mul_div_cancel_left₀ _ hb.ne', neg_sq, sin_sq_add_cos_sq]

theorem dxCoord (a t : ℝ) : HasDerivAt (xCoord a) (a * cos t) t :=
  (hasDerivAt_sin t).const_mul a

theorem dyCoord (b t : ℝ) : HasDerivAt (yCoord b) (b * sin t) t := by
  simpa only [neg_mul_neg] using! (hasDerivAt_cos t).const_mul (-b)

def speed (a b t : ℝ) : ℝ := √((deriv (xCoord a) t)^2 + (deriv (yCoord b) t)^2)
def perimeter (a b : ℝ) := ∫ t in 0..2*π, speed a b t
def orientedArea (a b : ℝ) :=
  (∫ t in 0..2*π, xCoord a t * deriv (yCoord b) t -
    yCoord b t * deriv (xCoord a) t) / 2

theorem area_eq (a b : ℝ) : orientedArea a b = π * a * b := by
  have he (t : ℝ) : xCoord a t * deriv (yCoord b) t -
      yCoord b t * deriv (xCoord a) t = a * b := by
    rw [(dxCoord a t).deriv, (dyCoord b t).deriv, xCoord, yCoord]
    linear_combination a * b * sin_sq_add_cos_sq t
  unfold orientedArea
  simp_rw [he, integral_const, smul_eq_mul]
  ring

theorem speed_eq {a b k : ℝ} (ha : 0 < a) (hm : b^2 = a^2 * (1-k^2))
    (t : ℝ) : speed a b t = a * D k t := by
  rw [speed, (dxCoord a t).deriv, (dyCoord b t).deriv, D]
  have he : (a * cos t)^2 + (b * sin t)^2 = a^2 * (1 - (k * sin t)^2) := by
    rw [mul_pow b, hm]
    linear_combination a^2 * sin_sq_add_cos_sq t
  rw [he, sqrt_mul (sq_nonneg a), sqrt_sq ha.le]

theorem E_turn (k : ℝ) : (∫ t in 0..2*π, D k t) = 4 * E k := by
  have h := integral_comp_add_right (a := 0) (b := π) (D k) π
  have hs (t : ℝ) : D k (t + π) = D k t := by simp [D, sin_add_pi]
  simp_rw [hs, zero_add, ← two_mul] at h
  rw [← integral_add_adjacent_intervals (integrable_E k 0 π) (integrable_E k π (2*π)),
    ← h, E_full]
  ring

theorem perimeter_eq {a b k : ℝ} (ha : 0 < a) (hm : b^2 = a^2 * (1-k^2)) :
    perimeter a b = 4 * a * E k := by
  unfold perimeter
  simp_rw [speed_eq ha hm, integral_const_mul, E_turn]
  ring

theorem perimeter_modulus {a : ℝ} (b : ℝ) (ha : 0 < a) (hb : 0 < b) (hle : b ≤ a) :
    perimeter a b = 4 * a * E (√(1-b^2/a^2)) := by
  apply perimeter_eq ha
  have hn : 0 ≤ 1-b^2/a^2 := sub_nonneg.mpr
    ((div_le_one (sq_pos_of_pos ha)).mpr (by nlinarith))
  rw [sq_sqrt hn]
  field_simp
  ring

theorem circle (a : ℝ) (ha : 0 < a) : perimeter a a = 2 * π * a := by
  have hm : a^2 = a^2 * (1 - (0:ℝ)^2) := by ring
  rw [perimeter_eq ha hm]
  simp [E, D]
  ring

theorem perimeter_example :
    18 * perimeter 1 (4 * √5/9) - 35 * perimeter 1 (4/5) + 20 * perimeter 1 (1/4) = 0 := by
  have h₀ : (4 * √5/9)^2 = (1:ℝ)^2 * (1 - (1/9)^2) := by
    rw [div_pow, mul_pow, sq_sqrt (by norm_num)]
    norm_num
  have h₁ : ((4:ℝ)/5)^2 = (1:ℝ)^2 * (1 - (3/5)^2) := by norm_num
  have h₂ : ((1:ℝ)/4)^2 = (1:ℝ)^2 * (1 - (√15/4)^2) := by
    rw [div_pow (√15), sq_sqrt (by norm_num)]
    norm_num
  rw [perimeter_eq (by norm_num) h₀, perimeter_eq (by norm_num) h₁,
    perimeter_eq (by norm_num) h₂]
  linear_combination 4 * landen_example

end ExactResults.EllipseGeometry
end
