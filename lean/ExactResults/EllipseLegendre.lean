module

public import ExactResults.EllipseAnalysis

/-!
# Legendre's relation for complementary real moduli

We use invariance under an ascending and descending Landen step on
opposite arguments and elementary integral bounds. No complex-analysis
or special-value formula is needed.
-/

@[expose] public section
noncomputable section
open Real intervalIntegral
open MeasureTheory (volume)
namespace ExactResults.EllipseLegendre
open ExactResults.EllipseAnalysis

variable {k c : ℝ}

private theorem lt_unit (hk : 0 < k) (hc : 0 < c) (h : k^2 + c^2 = 1) :
    k < 1 := by nlinarith [sq_pos_of_pos hc]

private theorem D_bounds (hk : 0 < k) (hc : 0 < c) (h : k^2 + c^2 = 1)
    (t : ℝ) : c ≤ D k t ∧ D k t ≤ 1 := by
  have hd := D_pos hk.le (lt_unit hk hc h) t
  have he : (D k t)^2 - (k * cos t)^2 = 1 - k^2 := by
    rw [D_sq hk.le (lt_unit hk hc h)]
    linear_combination -k^2 * sin_sq_add_cos_sq t
  constructor
  · nlinarith [sq_nonneg (k * cos t)]
  · nlinarith [D_sq hk.le (lt_unit hk hc h) t, sq_nonneg (k * sin t)]

private theorem integral_one : (∫ _ : ℝ in 0..π/2, (1:ℝ)) = π/2 := by
  simp

private theorem K_bounds (hk : 0 < k) (hc : 0 < c) (h : k^2 + c^2 = 1) :
    π/2 ≤ K k ∧ c * K k ≤ π/2 := by
  have hk' := lt_unit hk hc h
  have hf := integrable_K hk.le hk' 0 (π/2)
  have hg : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 (π/2) :=
    intervalIntegrable_const
  constructor
  · change π/2 ≤ ∫ t in 0..π/2, 1 / D k t
    exact integral_one.symm.le.trans (integral_mono_on (by positivity) hg hf
      (fun t _ => (le_div_iff₀ (D_pos hk.le hk' t)).mpr
        (by simpa using (D_bounds hk hc h t).2)))
  · unfold K
    rw [← integral_const_mul]
    refine le_trans (integral_mono_on (by positivity) (hf.const_mul c) hg ?_) integral_one.le
    intro t _
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (D_pos hk.le hk' t)).mpr (D_bounds hk hc h t).1

private theorem E_K_bounds (hk : 0 < k) (hc : 0 < c) (h : k^2 + c^2 = 1) :
    c^2 * K k ≤ E k ∧ E k ≤ K k := by
  have hk' := lt_unit hk hc h
  have hf := integrable_K hk.le hk' 0 (π/2)
  have hg := integrable_E k 0 (π/2)
  unfold K E
  constructor
  · rw [← integral_const_mul]
    refine integral_mono_on (by positivity) (hf.const_mul (c^2)) hg ?_
    intro t _
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (D_pos hk.le hk' t)).mpr
    nlinarith [(D_bounds hk hc h t).1]
  · refine integral_mono_on (by positivity) hg hf ?_
    intro t _
    apply (le_div_iff₀ (D_pos hk.le hk' t)).mpr
    nlinarith [(D_bounds hk hc h t).2, D_pos hk.le hk' t]

private theorem E_bounds (hk : 0 < k) (hc : 0 < c) (h : k^2 + c^2 = 1) :
    1 ≤ E k ∧ E k ≤ 1 + c * (π/2) := by
  have hf := integrable_E k 0 (π/2)
  have hg := continuous_cos.intervalIntegrable (μ := volume) 0 (π/2)
  have hj : IntervalIntegrable (fun _ => c) volume 0 (π/2) := intervalIntegrable_const
  have hi : (∫ t in 0..π/2, cos t) = 1 := by rw [integral_cos]; simp
  have he (t : ℝ) : (D k t)^2 = cos t ^ 2 + (c * sin t)^2 := by
    rw [D_sq hk.le (lt_unit hk hc h)]
    linear_combination -sin t ^ 2 * h - sin_sq_add_cos_sq t
  constructor
  · exact hi.symm.le.trans (integral_mono_on (by positivity) hg hf (by
      intro t _
      nlinarith [he t, D_pos hk.le (lt_unit hk hc h) t, sq_nonneg (c * sin t)]))
  · refine le_trans (integral_mono_on (by positivity) hf (hg.add hj) ?_) ?_
    · intro t ht
      have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [ht.1, pi_pos] : -(π/2) ≤ t) ht.2
      have hs : (c * sin t)^2 ≤ c^2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sin_sq_add_cos_sq t])
      nlinarith [he t, mul_nonneg hcos hc.le]
    · rw [integral_add hg hj, hi, integral_const, smul_eq_mul]
      exact le_of_eq (by ring)

/-- The bilinear form occurring in the complete Legendre relation. -/
def pairing (k c : ℝ) := K k * E c + E k * K c - K k * K c

private theorem pair_bound (hk : 0 < k) (hc : 0 < c) (h : k^2 + c^2 = 1) :
    c * |pairing k c - π/2| ≤ k * (π/2 * (1 + π/2)) := by
  have hs : c^2 + k^2 = 1 := by linarith
  have hp : 0 < π/2 := by positivity
  obtain ⟨h₁,h₂⟩ := K_bounds hk hc h
  obtain ⟨h₃,h₄⟩ := K_bounds hc hk hs
  obtain ⟨h₅,h₆⟩ := E_K_bounds hk hc h
  obtain ⟨h₇,h₈⟩ := E_bounds hc hk hs
  have hm : 0 < K k := hp.trans_le h₁
  have hn : 0 < K c := hp.trans_le h₃
  have hkc : 1 - c ≤ k := by nlinarith [mul_pos hk hc]
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc]
  apply abs_le.mpr
  constructor
  · have he : k * (c * K k * (k * K c)) ≤ k * (π/2 * (π/2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h₂ h₄ (by positivity) hp.le) hk.le
    unfold pairing
    have hw : c^2 * K k = K k - k^2 * K k := by linear_combination K k * h
    rw [hw] at h₅
    linarith [mul_le_mul_of_nonneg_left h₁ hc.le,
      mul_le_mul_of_nonneg_left h₇ (show 0 ≤ c * K k by positivity),
      mul_le_mul_of_nonneg_right h₅ (show 0 ≤ c * K c by positivity),
      mul_nonneg hk.le hp.le]
  · have he := mul_le_mul h₂ h₈ (by linarith : 0 ≤ E c) hp.le
    unfold pairing
    linarith [mul_le_mul_of_nonneg_right h₆ (show 0 ≤ c * K c by positivity),
      mul_le_mul_of_nonneg_right hkc hp.le]

private def down (c : ℝ) := (1-c)/(1+c)

private theorem step (hk : 0 < k) (hc : 0 < c) (h : k^2 + c^2 = 1) :
    0 < down c ∧ 0 < up c ∧ (down c)^2 + (up c)^2 = 1 ∧
    up (down c) = k ∧ down c ≤ k^2 ∧ c ≤ up c := by
  have hc' := lt_unit hc hk (by linarith)
  have h₁ : 0 < 1+c := by linarith
  have h₂ : 0 < down c := div_pos (sub_pos.mpr hc') h₁
  have h₃ : 0 < up c := by unfold up; positivity
  have h₄ : (down c)^2 + (up c)^2 = 1 := by
    rw [up_sq hc.le, down, div_pow]
    field_simp
    ring
  have h₅ : down c ≤ k^2 := by
    apply (div_le_iff₀ h₁).mpr
    have hx : 1 - c ≤ k^2 := by nlinarith
    nlinarith [mul_nonneg hc.le (sq_nonneg k)]
  refine ⟨h₂, h₃, h₄, ?_, h₅, ?_⟩
  · apply (sq_eq_sq₀ (show 0 ≤ up (down c) by unfold up; positivity) hk.le).mp
    rw [up_sq h₂.le]
    have hx : 1 + down c = 2 / (1+c) := by unfold down; field_simp; ring
    rw [hx, down]
    field_simp
    nlinarith
  · have hx : down c ≤ k := h₅.trans (by nlinarith [lt_unit hk hc h])
    nlinarith

theorem pairing_step {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1)
    (hc : 0 ≤ c) (hc' : c < 1) (ht : (1+v)*(1+c) = 2) :
    pairing (up v) c = pairing v (up c) := by
  have h₁ : 0 < 1+v := by linarith
  have h₂ : 0 < 1+c := by linarith
  have hx : 1+v = 2/(1+c) := (eq_div_iff h₂.ne').mpr ht
  have hy : 1+c = 2/(1+v) := (eq_div_iff h₁.ne').mpr (by linarith)
  unfold pairing
  rw [landen_K hv hv', landen_E hv hv', landen_K hc hc', landen_E hc hc']
  have h₃ : (2 * E v - (1-v^2) * K v) / (1+v) =
      (1+c) * E v - (1-v) * K v := by
    apply (div_eq_iff h₁.ne').mpr
    linear_combination -E v * ht
  have h₄ : (2 * E c - (1-c^2) * K c) / (1+c) =
      (1+v) * E c - (1-c) * K c := by
    apply (div_eq_iff h₂.ne').mpr
    linear_combination -E c * ht
  rw [h₃, h₄]
  ring

private theorem pair_bound_pow (n : ℕ) (hk : 0 < k) (hc : 0 < c) (h : k^2 + c^2 = 1) :
    c * |pairing k c - π/2| ≤ k^n * k * (π/2 * (1 + π/2)) := by
  induction n generalizing k c with
  | zero => simpa only [pow_zero, one_mul] using pair_bound hk hc h
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := step hk hc h
    have hv := lt_unit h₁ h₂ h₃
    have hc' := lt_unit hc hk (by linarith)
    have ht : (1 + down c) * (1 + c) = 2 := by
      have ha : 0 < 1+c := by linarith
      unfold down
      field_simp
      ring
    have he := pairing_step h₁.le hv hc.le hc' ht
    rw [h₄] at he
    rw [he]
    have hd : down c ≤ k := h₅.trans (by nlinarith [lt_unit hk hc h])
    refine le_trans (mul_le_mul_of_nonneg_right h₆ (abs_nonneg _))
      ((ih h₁ h₂ h₃).trans ?_)
    rw [pow_succ, mul_assoc (k^n) k, ← sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ h₁.le hd n) h₅ h₁.le (by positivity)) (by positivity)

/-- Legendre relation proved directly for real integrals in the modulus convention. -/
theorem legendre (hk : 0 < k) (hc : 0 < c) (h : k^2 + c^2 = 1) :
    K k * E c + E k * K c - K k * K c = π/2 := by
  change pairing k c = π/2
  by_contra he
  have hp : 0 < c * |pairing k c - π/2| :=
    mul_pos hc (abs_pos.mpr (sub_ne_zero.mpr he))
  have hq : 0 < k * (π/2 * (1 + π/2)) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hp hq) (lt_unit hk hc h)
  rw [lt_div_iff₀ hq, ← mul_assoc] at hn
  exact (pair_bound_pow n hk hc h).not_gt hn

end ExactResults.EllipseLegendre
end
