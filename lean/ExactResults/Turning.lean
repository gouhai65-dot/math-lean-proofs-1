module

public import ExactResults.Resonance
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantitative obstruction at any fixed even power

The two small sums force two short angular displacements. The angle
obstruction uses only a nonnegative real part of the unit shift.
No division by a weight or by a possibly vanishing sum is required.
-/

@[expose] public section

namespace ExactResults.Turning

open Complex ComplexConjugate
open scoped Real

variable {a b d θ : ℝ} {w y z v s : ℂ} {N : ℕ}

/-- Both the boundary and the interior are allowed for the second weight. -/
lemma short_argument (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hw : ‖w‖ = 1) (ht : 0 < θ) (ht' : θ < π / 2)
    (h : ‖(b : ℂ) - (d : ℂ) * w‖ < b * Real.sin θ) :
    |w.arg| < θ := by
  have hb' : 0 < b := hb.lt_of_ne (by
    intro he
    rw [← he, zero_mul] at h
    exact (norm_nonneg _).not_gt h)
  have sq : b*b + d*d - 2*b*d*w.re < b^2 * Real.sin θ ^ 2 := by
    have f := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, map_mul,
      Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hw, map_mul,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, Complex.conj_re] at f
    linarith
  have eq := Real.sin_sq_add_cos_sq θ
  have he : 0 < w.re := by
    by_contra! hn
    have he' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*b*d by positivity) hn
    nlinarith only [sq, he', sq_nonneg d, sq_nonneg (b*Real.cos θ),
      congrArg (fun x : ℝ => b^2*x) eq]
  have hr : Real.cos θ < w.re := by
    by_contra! hn
    have h1 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ he.le hn 2) (sq_nonneg b)
    nlinarith only [sq, h1, sq_nonneg (d - b*w.re),
      congrArg (fun x : ℝ => b^2*x) eq]
  have h0 : w ≠ 0 := by intro hf; simp [hf] at hw
  by_contra! hx
  have f := Real.strictAntiOn_cos.antitoneOn
    (show θ ∈ Set.Icc 0 π from ⟨ht.le, by linarith⟩)
    (show |w.arg| ∈ Set.Icc 0 π from ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩) hx
  rw [Real.cos_abs, Complex.cos_arg h0, hw, div_one] at f
  exact hr.not_ge f

lemma unit_exp (hw : ‖w‖ = 1) : Complex.exp (w.arg * I) = w := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  rwa [hw, Complex.ofReal_one, one_mul] at h

lemma incompatible (hw : ‖w‖ = 1) (hy : ‖y‖ = 1)
    (hp : 0 ≤ s.re) (hpw : w^N = -s*y) (hθ : (N+1 : ℝ)*θ = π/2)
    (h : |w.arg| < θ) (k : |y.arg| < θ) : False := by
  have ha : |(N : ℝ)*w.arg - y.arg| < π/2 := by
    have hg := abs_sub (N*w.arg : ℝ) y.arg
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at hg
    linarith [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) N)]
  have he : Complex.exp (((N : ℝ)*w.arg-y.arg : ℝ) * (I : ℂ)) = -s := by
    push_cast
    rw [sub_mul, mul_assoc, Complex.exp_sub, Complex.exp_natCast_mul,
      unit_exp hw, unit_exp hy, hpw, mul_div_cancel_right₀]
    intro hz
    simp [hz] at hy
  have hf := Real.cos_pos_of_mem_Ioo (abs_lt.mp ha)
  have f := congrArg Complex.re he
  rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re] at f
  linarith

lemma normalize_sum (ha : 0 ≤ a) (hz : ‖z‖ = 1) :
    ‖(b : ℂ) - (d : ℂ) * (-(v * conj z))‖ ≤
      ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖ + a := by
  have he : (b : ℂ) - (d : ℂ) * (-(v * conj z)) =
      ((a : ℂ) + (b : ℂ)*z + (d : ℂ)*v - a) * conj z := by
    linear_combination -(b : ℂ) * Resonance.unit_conj hz
  rw [he, norm_mul, Complex.norm_conj, hz, mul_one]
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] using
    norm_sub_le ((a : ℂ) + (b : ℂ)*z + (d : ℂ)*v) (a : ℂ)

/-- For every even power, the common angle bound is explicit.
No positivity of the weights beyond nonnegativity is needed. -/
theorem phase_bound (hN : Even N) (hN' : 0 < N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hs : ‖s‖ = 1) (hp : 0 ≤ s.re) :
    b * Real.sin (π / (2*(N+1 : ℝ))) ≤
      max ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖
          ‖s*((a : ℂ) + (b : ℂ)*z^N) + (d : ℂ)*v^N‖ + a := by
  let w := -(v * conj z)
  let y := -(conj s * v^N * conj (z^N))
  let θ : ℝ := π / (2*(N+1 : ℝ))
  have hw : ‖w‖ = 1 := by simp [w, hv, hz]
  have hy : ‖y‖ = 1 := by simp [y, norm_pow, hs, hv, hz]
  have hpw : w^N = -s*y := by
    dsimp [w,y]
    rw [hN.neg_pow, mul_pow, map_pow, neg_mul_neg, ← mul_assoc, ← mul_assoc,
      Resonance.unit_conj hs, one_mul]
  have hθ : (N+1 : ℝ)*θ = π/2 := by unfold θ; field_simp
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ < π/2 := by
    have hn : 0 < (N : ℝ) := by positivity
    nlinarith
  by_contra! h
  apply incompatible hw hy hp hpw hθ
  · apply short_argument hb hd hw ht ht'
    exact lt_of_le_of_lt (normalize_sum ha hz)
      (lt_of_le_of_lt (add_le_add_left (le_max_left _ _) _) h)
  · apply short_argument hb hd hy ht ht'
    have h' := normalize_sum (b := b) (d := d) (v := conj s * v^N) ha
      (show ‖z^N‖ = 1 by rw [norm_pow, hz, one_pow])
    have e : ‖(a : ℂ) + (b : ℂ)*z^N + (d : ℂ)*(conj s*v^N)‖ =
        ‖s*((a : ℂ) + (b : ℂ)*z^N) + (d : ℂ)*v^N‖ := by
      conv_lhs => rw [← one_mul ‖_‖, ← hs, ← norm_mul]
      congr 1
      linear_combination (d : ℂ) * v^N * Resonance.unit_conj hs
    rw [e] at h'
    exact lt_of_le_of_lt h' (lt_of_le_of_lt (add_le_add_left (le_max_right _ _) _) h)

lemma mass_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) :
    d ≤ ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖ + (a+b) := by
  calc
    d = ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v - (a + (b : ℂ)*z)‖ := by
      rw [add_sub_cancel_left, norm_mul, hv, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hd]
    _ ≤ _ := by
      apply le_trans (norm_sub_le _ _)
      apply add_le_add le_rfl
      apply le_trans (norm_add_le _ _)
      rw [norm_mul, hz, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]

lemma normalized_bound {R q t : ℝ} (hR : 0 < R) (hq : 1 < R*q)
    (h : R*a ≤ b) (h1 : 1 ≤ 2*(a+b)+t) (h2 : b*q ≤ t+a) :
    (R*q-1) / (2*(R+1)+(R*q-1)) ≤ t := by
  have hq' : 0 < q := pos_of_mul_pos_right (by linarith : 0 < R*q) hR.le
  apply (div_le_iff₀ (by linarith)).mpr
  linarith only [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2*(q+1)),
    mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ R*q-1),
    mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2*(R+1))]

/-- An explicit uniform gap for every admissible phase, including all
limiting choices of zero weights. This specializes to the linear
bound (R - 2)/(5R + 2) at the first doubling. -/
theorem quantitative_gap {R : ℝ} (hN : Even N) (hN' : 0 < N)
    (hR : 0 < R) (hq : 1 < R * Real.sin (π / (2*(N+1 : ℝ))))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : R*a ≤ b) (he : a+b+d = 1)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hs : ‖s‖ = 1) (hp : 0 ≤ s.re) :
    (R * Real.sin (π / (2*(N+1 : ℝ))) - 1) /
      (2*(R+1)+(R * Real.sin (π / (2*(N+1 : ℝ))) - 1)) ≤
      max ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖
          ‖s*((a : ℂ) + (b : ℂ)*z^N) + (d : ℂ)*v^N‖ := by
  apply normalized_bound hR hq hr _ (phase_bound hN hN' ha hb hd hz hv hs hp)
  have h := mass_bound ha hb hd hz hv
  have f := le_max_left ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖
      ‖s*((a : ℂ) + (b : ℂ)*z^N) + (d : ℂ)*v^N‖
  linarith

theorem explicit_doubling {R : ℝ} (hR : 2 < R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : R*a ≤ b) (he : a+b+d = 1)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hs : ‖s‖ = 1) (hp : 0 ≤ s.re) :
    (R-2)/(5*R+2) ≤ max ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖
      ‖s*((a : ℂ) + (b : ℂ)*z^2) + (d : ℂ)*v^2‖ := by
  have h : 1 < R * Real.sin (π / (2*((2 : ℕ)+1 : ℝ))) := by
    norm_num [Real.sin_pi_div_six]
    linarith
  have f := quantitative_gap even_two (by decide) (by linarith : 0 < R) h ha hb hd hr he hz hv hs hp
  norm_num [Real.sin_pi_div_six] at f
  apply le_trans _ (le_max_iff.mpr f)
  apply le_of_eq
  have h1 : 0 < 5*R+2 := by linarith
  have h2 : 0 < 2*(R+1)+(R*(1/2)-1) := by linarith
  field_simp
  ring

end ExactResults.Turning
