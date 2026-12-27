module

public import ExactResults.FHTail

/-! Nonnegative symmetric differences inside a gap between poles. -/

@[expose] public section

namespace ExactResults.FHConvex

open Real Set
open scoped BigOperators
open FHPoles FHClipping FHTail

noncomputable section

def diff₂ (f : ℝ → ℝ) (x h : ℝ) := f (x+h) + f (x-h) - 2 * f x

lemma sine_exact (n : ℕ) (x : ℝ) : |sine n x| = sin (π * res n x) := by
  have hp : π * res n x ≤ π / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (res_le n x) pi_pos.le]
  have hn : 0 ≤ π * res n x := mul_nonneg pi_pos.le (res_nonneg n x)
  have hs := sin_nonneg_of_nonneg_of_le_pi hn (by linarith [pi_pos])
  unfold sine
  rw [← sin_abs_shift _ (round ((n : ℝ)*x))]
  unfold res at hs ⊢
  rcases le_total 0 ((n : ℝ)*x - round ((n : ℝ)*x)) with h | h
  · rw [abs_of_nonneg h] at hs ⊢
    exact abs_of_nonneg hs
  · rw [abs_of_nonpos h, mul_neg, sin_neg] at hs ⊢
    exact abs_of_nonpos (by linarith)

lemma sine_product (n : ℕ) (x h : ℝ) :
    sine n (x+h) * sine n (x-h) = sine n x ^ 2 - sine n h ^ 2 := by
  let a := π * ((n : ℝ)*x)
  let b := π * ((n : ℝ)*h)
  unfold sine
  rw [mul_add, mul_sub, mul_add, mul_sub, sin_add, sin_sub]
  change (sin a * cos b + cos a * sin b) * (sin a * cos b - cos a * sin b) = _
  rw [← sq_sub_sq, mul_pow, mul_pow, cos_sq', cos_sq']
  change _ = sin a ^ 2 - sin b ^ 2
  ring

lemma sine_sides {n : ℕ} (hn : 0 < n) {x h : ℝ} (hp : 0 < h) (hh : h < distQ n x) :
    0 < sine n (x+h) * sine n (x-h) := by
  have hπ := pi_pos
  have hr : (n : ℝ)*h < res n x := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < (n : ℝ))).mp hh
  have ha : 0 ≤ π*((n : ℝ)*h) := by positivity
  have hb : π * res n x ≤ π / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (res_le n x) hπ.le]
  have hc := mul_lt_mul_of_pos_left hr hπ
  have hsin := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith : -(π/2) ≤ π*((n : ℝ)*h)) hb hc
  have hs : 0 ≤ sine n h := sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
  rw [sine_product]
  apply sub_pos.mpr
  rw [sq_lt_sq, abs_of_nonneg hs, sine_exact]
  exact hsin

lemma inv_pair {u v w z : ℝ} (hz : 0 < z) (h : 0 < u*v) (hh : u*v ≤ w^2) :
    2 * (1 / (z*w^2)) ≤ 1 / (z*u^2) + 1 / (z*v^2) := by
  have hu : u ≠ 0 := left_ne_zero_of_mul h.ne'
  have hv : v ≠ 0 := right_ne_zero_of_mul h.ne'
  have h1 : 2 * (1 / (z*w^2)) ≤ 2 * (1 / (z*(u*v))) :=
    mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (mul_pos hz h) (mul_le_mul_of_nonneg_left hh hz.le)) (by norm_num)
  apply h1.trans
  have he : 1 / (z*u^2) + 1 / (z*v^2) - 2 * (1 / (z*(u*v))) =
      (u-v)^2 / (z*u^2*v^2) := by
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ (show 0 ≤ (u-v)^2 / (z*u^2*v^2) by positivity))

theorem term_convex {n : ℕ} (hn : 0 < n) {x h : ℝ} (hp : 0 < h) (hh : h < distQ n x) :
    0 ≤ diff₂ (term n) x h := by
  have ht := sine_sides hn hp hh
  have hu : sine n (x+h) * sine n (x-h) ≤ sine n x ^ 2 := by
    rw [sine_product]; exact sub_le_self _ (sq_nonneg _)
  exact sub_nonneg.mpr (inv_pair (by positivity : 0 < (n : ℝ)^3) ht hu)

lemma small_side {n : ℕ} (hn : 0 < n) {x h e : ℝ}
    (h1 : (1-e)*distQ n x < h) (h2 : h < distQ n x) :
    res n (x+h) ≤ e * res n x ∨ res n (x-h) ≤ e * res n x := by
  have hn' : (0 : ℝ) < n := by positivity
  let k := round ((n : ℝ)*x)
  have ha : (1-e)*res n x < (n : ℝ)*h := by
    unfold distQ at h1
    rw [← mul_div_assoc, div_lt_iff₀ hn', mul_comm h] at h1
    exact h1
  have hb : (n : ℝ)*h < res n x := by
    rw [mul_comm]; exact (lt_div_iff₀ hn').mp h2
  change (1-e) * |(n : ℝ)*x-k| < _ at ha
  change _ < |(n : ℝ)*x-k| at hb
  rcases le_total 0 ((n : ℝ)*x-k) with he | he
  · right
    apply (res_round _ _ k).trans
    change _ ≤ e * |(n : ℝ)*x-k|
    rw [abs_of_nonneg he] at ha hb ⊢
    rw [abs_of_nonneg (by linarith : (n : ℝ)*(x-h)-k ≥ 0)]
    linarith
  · left
    apply (res_round _ _ k).trans
    change _ ≤ e * |(n : ℝ)*x-k|
    rw [abs_of_nonpos he] at ha hb ⊢
    rw [abs_of_nonpos (by linarith : (n : ℝ)*(x+h)-k ≤ 0)]
    linarith

end

end ExactResults.FHConvex
