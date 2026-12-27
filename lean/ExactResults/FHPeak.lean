module

public import ExactResults.FHConvex

/-! A quantitative symmetric difference at a nearest pole. -/

@[expose] public section

namespace ExactResults.FHPeak

open Real Set
open FHPoles FHClipping FHTail FHConvex

noncomputable section

lemma big_side {q : ℕ} (hq : 0 < q) {x y e : ℝ} (_he : 0 < e)
    (hy : sine q y ≠ 0) (h : res q y ≤ e * res q x) :
    1 / ((π*e)^2 * ((q : ℝ)^3 * (res q x)^2)) ≤ term q y := by
  have hp := pi_pos
  have h1 := (sine_bounds q y).2.trans (mul_le_mul_of_nonneg_left h hp.le)
  have h2 : sine q y ^ 2 ≤ (π * (e * res q x))^2 := by
    rw [← sq_abs (sine q y)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 _
  apply one_div_le_one_div_of_le (mul_pos (by positivity) (sq_pos_of_ne_zero hy))
  apply (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (q : ℝ)^3)).trans
  exact le_of_eq (by ring)

lemma center_est {q : ℕ} (hq : 0 < q) {x e : ℝ} (hr : 0 < res q x)
    (he : 0 < e) (hpe : (π*e)^2 ≤ 1) :
    2 * term q x ≤ 1/(2*(π*e)^2*((q : ℝ)^3 * (res q x)^2)) := by
  have hp := pi_pos
  have h1 : (2*res q x)^2 ≤ (sine q x)^2 := by
    rw [← sq_abs (sine q x)]
    exact pow_le_pow_left₀ (by positivity) (sine_bounds q x).1 _
  have h2 : 1/((q : ℝ)^3*sine q x^2) ≤ 1/((q : ℝ)^3*(2*res q x)^2) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h1 (by positivity))
  apply (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)).trans
  calc
    _ = 1 / (2 * ((q : ℝ)^3 * res q x^2)) := by field_simp
    _ ≤ _ := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hpe) (by norm_num)

lemma single_peak {q : ℕ} (hq : 0 < q) {x h e : ℝ} (he : 0 < e)
    (hpe : (π*e)^2 ≤ 1) (hp : 0 < h)
    (h1 : (1-e)*distQ q x < h) (h2 : h < distQ q x) :
    1/(2*(π*e)^2*((q : ℝ)^3 * (res q x)^2)) ≤ diff₂ (term q) x h := by
  have hr : 0 < res q x := by
    have hc := (lt_div_iff₀ (by positivity : 0 < (q : ℝ))).mp h2
    exact (mul_pos hp (by positivity)).trans hc
  have hs := sine_sides hq hp h2
  have ht : 1 / ((π*e)^2 * ((q : ℝ)^3 * (res q x)^2)) ≤
      term q (x+h) + term q (x-h) := by
    rcases small_side hq h1 h2 with hb|hb
    · exact (big_side hq he (left_ne_zero_of_mul hs.ne') hb).trans
        (le_add_of_nonneg_right (term_nonneg _ _))
    · exact (big_side hq he (right_ne_zero_of_mul hs.ne') hb).trans
        (le_add_of_nonneg_left (term_nonneg _ _))
  have hc := center_est hq hr he hpe
  have hπ := pi_pos
  unfold diff₂
  rw [le_sub_iff_add_le]
  apply (add_le_add le_rfl hc).trans
  apply le_trans _ ht
  field_simp
  norm_num

/-- The whole head has a uniform lower second difference throughout
the specified relative window at any nearest pole. -/
theorem peak_bound {N q : ℕ} {C x e h : ℝ} (hq : 0 < q) (hqN : q ≤ N)
    (hne : distQ q x ≤ C / (N : ℝ)^2)
    (hmin : ∀ n : ℕ, 0 < n → n ≤ N → distQ q x ≤ distQ n x)
    (he : 0 < e) (hpe : (π*e)^2 ≤ 1) (hp : 0 < h)
    (h1 : (1-e)*distQ q x < h) (h2 : h < distQ q x) :
    1/(2*(π*e)^2*C^2*N) ≤ diff₂ (headSum N) x h := by
  have hπ := pi_pos
  have hq' : (0 : ℝ) < q := by positivity
  have hN : (0 : ℝ) < N := hq'.trans_le (by exact_mod_cast hqN)
  have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
  have hr : 0 < res q x := (mul_pos hp hq').trans ((lt_div_iff₀ hq').mp h2)
  have hb : (q : ℝ)^3 * res q x^2 ≤ C^2*N := by
    calc
      _ = (q : ℝ)^5 * distQ q x ^ 2 := by unfold distQ; field_simp
      _ ≤ (N : ℝ)^5 * (C / (N : ℝ)^2)^2 := by
        exact mul_le_mul (pow_le_pow_left₀ hq'.le hqN' _) (pow_le_pow_left₀
          (hp.trans h2).le hne _) (sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hm : q ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
  have hn : ∀ n ∈ Finset.range (N+1), 0 ≤ diff₂ (term n) x h := by
    intro n hn
    by_cases nz : n = 0
    · simp [nz,diff₂,term]
    · have hp' := Nat.pos_of_ne_zero nz
      exact term_convex hp' hp (h2.trans_le (hmin n hp'
        (Nat.le_of_lt_succ (Finset.mem_range.mp hn))))
  calc
    _ ≤ 1/(2*(π*e)^2*((q : ℝ)^3 * res q x^2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [mul_assoc (2*(π*e)^2)]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ diff₂ (term q) x h := single_peak hq he hpe hp h1 h2
    _ ≤ ∑ n ∈ Finset.range (N+1), diff₂ (term n) x h :=
      Finset.single_le_sum hn hm
    _ = diff₂ (headSum N) x h := by
      simp only [diff₂,headSum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]

end

end ExactResults.FHPeak
