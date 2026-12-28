module
public import ExactResults.EllipseAnalysis
@[expose] public section

/-! Strict separation of perimeter directions using the integrals themselves. -/
open Real intervalIntegral
namespace ExactResults.EllipseShape
open ExactResults.EllipseAnalysis
noncomputable section

private theorem d_mono {k l : ℝ} (hk : 0 ≤ k) (hkl : k ≤ l) (t : ℝ) :
    D l t ≤ D k t := by
  apply Real.sqrt_le_sqrt
  simp only [mul_pow]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by nlinarith : k^2 ≤ l^2) (sq_nonneg _)) _

private theorem d_end {k l : ℝ} (hk : 0 ≤ k) (hkl : k < l) (hl : l < 1) :
    D l (π/2) < D k (π/2) := by
  apply Real.sqrt_lt_sqrt (by rw [sin_pi_div_two, mul_one]; nlinarith)
  rw [sin_pi_div_two, mul_one, mul_one]
  nlinarith

theorem strict_E {k l : ℝ} (hk : 0 ≤ k) (hkl : k < l) (hl : l < 1) :
    E l < E k := by
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_div_two_pos
    (continuous_D l).continuousOn (continuous_D k).continuousOn
  · exact fun t _ => d_mono hk hkl.le t
  · exact ⟨π/2, ⟨pi_div_two_pos.le, le_rfl⟩, d_end hk hkl hl⟩

theorem strict_K {k l : ℝ} (hk : 0 ≤ k) (hkl : k < l) (hl : l < 1) :
    K k < K l := by
  have h₀ := hk.trans hkl.le
  apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_div_two_pos
    (continuous_inv_D hk (hkl.trans hl)).continuousOn (continuous_inv_D h₀ hl).continuousOn
  · exact fun t _ => one_div_le_one_div_of_le (D_pos h₀ hl t) (d_mono hk hkl.le t)
  · exact ⟨π/2, ⟨pi_div_two_pos.le, le_rfl⟩,
      one_div_lt_one_div_of_lt (D_pos h₀ hl _) (d_end hk hkl hl)⟩

theorem shape_E_gt_one {k : ℝ} (hk : 0 ≤ k) (hl : k < 1) : 1 < E k := by
  have h : (∫ t in (0:ℝ)..π/2, cos t) < E k := by
    apply integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_div_two_pos
      continuous_cos.continuousOn (continuous_D k).continuousOn
    · intro t _
      have hs : (k * sin t)^2 ≤ sin t ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      nlinarith [sin_sq_add_cos_sq t, D_pos hk hl t, D_sq hk hl t]
    · exact ⟨π/2, ⟨pi_div_two_pos.le, le_rfl⟩, by simpa using D_pos hk hl (π/2)⟩
  simpa [integral_cos] using h

theorem shape_K_gt_half_pi {k : ℝ} (hk : 0 < k) (hl : k < 1) : π/2 < K k := by
  have h0 : K 0 = π/2 := by simp [K, D]
  rw [← h0]
  exact strict_K le_rfl hk hl

def shapeF (k : ℝ) := E k * K (√(1-k^2))

theorem shapeF_strict : StrictAntiOn shapeF (Set.Ioo 0 1) := by
  intro k hk l hl hkl
  obtain ⟨hk₀,hk₁⟩ := hk
  obtain ⟨hl₀,hl₁⟩ := hl
  have hc : √(1-l^2) < √(1-k^2) := sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hc' : √(1-k^2) < 1 := by
    rw [sqrt_lt' (by norm_num)]
    nlinarith
  have h₁ := strict_E hk₀.le hkl hl₁
  have h₂ := strict_K (sqrt_nonneg _) hc hc'
  have h₃ := shape_E_gt_one hl₀.le hl₁
  have h₄ := shape_K_gt_half_pi (sqrt_pos.mpr (show 0 < 1-l^2 by nlinarith)) (hc.trans hc')
  unfold shapeF
  exact (mul_lt_mul_of_pos_right h₁ (pi_div_two_pos.trans h₄)).trans
    (mul_lt_mul_of_pos_left h₂ (by linarith : 0 < E k))

theorem shapeF_gt_half_pi {k : ℝ} (hk : 0 < k) (hl : k < 1) : π/2 < shapeF k := by
  have hc : √(1-k^2) < 1 := by
    rw [sqrt_lt' (by norm_num)]
    nlinarith
  have hm := shape_K_gt_half_pi (sqrt_pos.mpr (show 0 < 1-k^2 by nlinarith)) hc
  unfold shapeF
  nlinarith [shape_E_gt_one hk.le hl, pi_div_two_pos]
end
end ExactResults.EllipseShape
