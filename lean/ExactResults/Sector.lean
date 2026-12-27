module

public import ExactResults.Turning
public import ExactResults.Recurrence

/-!
# Sharp separation of power fibres

The shifted power is constrained to the closed right half-circle. A
quarter-turn attains the maximal second weight. A parity correction is
necessary when the odd fibre order is congruent to one modulo four.
-/

@[expose] public section

namespace ExactResults.Sector

open Complex ComplexConjugate ExactResults.Resonance
open scoped Real

variable {L : ℕ} {z v w s : ℂ} {r u t : ℝ}

/-- The angle of one quarter of one sector. -/
noncomputable def angle (L : ℕ) : ℝ := π / (2 * (L : ℝ))

/-- Numerator of the best weight ratio in a single odd fibre. -/
noncomputable def factor (L : ℕ) : ℝ :=
  if L % 4 = 1 then Real.cos (2 * angle L) else 1

noncomputable def threshold (L : ℕ) : ℝ := factor L / Real.sin (angle L)

lemma angle_bounds (hL : 0 < L) : 0 < angle L ∧ angle L ≤ π/2 := by
  have hn : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold angle
  exact ⟨by positivity, div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)⟩

lemma angle_mul (hL : 0 < L) : (L : ℝ) * angle L = π/2 := by
  unfold angle
  field_simp

lemma sin_pos (hL : 0 < L) : 0 < Real.sin (angle L) := by
  obtain ⟨h,h'⟩ := angle_bounds hL
  exact Real.sin_pos_of_pos_of_lt_pi h (by linarith)

lemma unit_part (hw : ‖w‖ = 1) : w.re^2 + w.im^2 = 1 := by
  have he := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at he
  linarith

lemma arg_power (hw : ‖w‖ = 1) (L : ℕ) :
    Real.cos (L * w.arg) = (w^L).re := by
  rw [← Complex.exp_ofReal_mul_I_re]
  push_cast
  rw [mul_assoc, Complex.exp_natCast_mul, Turning.unit_exp hw]

lemma sector_re (hw : ‖w‖ = 1) (hL : 0 < L)
    (ht : 0 < t) (ht' : (L : ℝ)*t ≤ π)
    (hp : (w^L).re ≤ Real.cos (L*t)) : w.re ≤ Real.cos t := by
  have hn : (0 : ℝ) < L := by positivity
  have hang : t ≤ |w.arg| := by
    by_contra! h
    have h₁ := mul_lt_mul_of_pos_left h hn
    have f := Real.strictAntiOn_cos
      (show (L : ℝ)*|w.arg| ∈ Set.Icc 0 π from ⟨by positivity, h₁.le.trans ht'⟩)
      (show (L : ℝ)*t ∈ Set.Icc 0 π from ⟨by positivity, ht'⟩) h₁
    rw [← abs_of_nonneg hn.le, ← abs_mul, Real.cos_abs, abs_of_pos hn, arg_power hw] at f
    exact hp.not_gt f
  have hf := Real.strictAntiOn_cos.antitoneOn
    (show t ∈ Set.Icc 0 π from ⟨ht.le, hang.trans (abs_arg_le_pi w)⟩)
    (show |w.arg| ∈ Set.Icc 0 π from ⟨abs_nonneg _, abs_arg_le_pi w⟩) hang
  have hn' : w ≠ 0 := by intro e; simp [e] at hw
  rwa [Real.cos_abs, Complex.cos_arg hn', hw, div_one] at hf

lemma sine_test (hw : ‖w‖ = 1) (hL : 0 < L) (hp : (w^L).re ≤ 0) :
    w.re * Real.sin (angle L) ≤ |w.im| * Real.cos (angle L) := by
  obtain ⟨h,h'⟩ := angle_bounds hL
  have hc := Real.cos_nonneg_of_mem_Icc (show angle L ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith,h'⟩)
  have hs := sin_pos hL
  rcases le_or_gt w.re 0 with hh | hh
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hh hs.le) (by positivity)
  have he := angle_mul hL
  have hw' := sector_re hw hL h (by linarith) (by rwa [he, Real.cos_pi_div_two])
  have sq := pow_le_pow_left₀ hh.le hw' 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_abs]
  linarith only [sq, congrArg (fun x : ℝ => x * Real.cos (angle L)^2) (unit_part hw),
    congrArg (fun x : ℝ => x * w.re^2) (Real.sin_sq_add_cos_sq (angle L))]

lemma I_residue (h : L % 4 = 1) : I^L = I := by
  have he : L = L%4 + 4*(L/4) := (Nat.mod_add_div L 4).symm
  conv_lhs => rw [he]
  rw [pow_add, h, pow_one, pow_mul, show I^4 = 1 by
    rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, Complex.I_sq]; norm_num,
    one_pow, mul_one]

lemma exp_angle (hL : 0 < L) :
    Complex.exp (angle L * I)^L = I := by
  rw [← Complex.exp_natCast_mul, ← mul_assoc,
    ← ofReal_natCast, ← ofReal_mul, angle_mul hL, ofReal_div, ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

lemma bound_vertex (hL : 0 < L) (ho : Odd L) (hz : ‖z‖ = 1) (hz' : z^L = 1) :
    z.im * Real.cos (angle L) - z.re * Real.sin (angle L) ≤ factor L := by
  let e := Complex.exp (angle L * I)
  let y := -I * z * conj e
  have hn : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hy : ‖y‖ = 1 := by simp [y, hz, hn]
  have f : y.re = z.im * Real.cos (angle L) - z.re * Real.sin (angle L) := by
    simp only [y, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, e,
      Complex.neg_im, Complex.neg_re, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  rw [← f, factor]
  split
  next h =>
    have hY : y^L = -1 := by
      unfold y e
      rw [mul_pow, mul_pow, ho.neg_pow, I_residue h, hz', mul_one, ← map_pow,
        exp_angle hL, Complex.conj_I, neg_mul_neg, ← sq, Complex.I_sq]
    have hπ : (L : ℝ)*(2*angle L) = π := by linarith [angle_mul hL]
    apply sector_re hy hL (mul_pos (by norm_num) (angle_bounds hL).1) hπ.le
    rw [hY, hπ, Real.cos_pi, Complex.neg_re, Complex.one_re]
  next =>
    exact (Complex.re_le_norm y).trans hy.le

lemma bound_abs (hL : 0 < L) (ho : Odd L) (hz : ‖z‖ = 1) (hz' : z^L = 1) :
    |z.im| * Real.cos (angle L) - z.re * Real.sin (angle L) ≤ factor L := by
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h]
    exact bound_vertex hL ho hz hz'
  · rw [abs_of_nonpos h]
    simpa only [Complex.conj_im, Complex.conj_re] using bound_vertex hL ho
      (show ‖conj z‖ = 1 by rw [norm_conj, hz]) (by rw [← map_pow, hz', map_one])

/-- Necessary ratio for the odd order L. L = 1 is allowed and
gives a negative upper bound, excluding positive weights there. -/
theorem fibre_bound (hL : 0 < L) (ho : Odd L) (hu : 0 < u)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (hz' : z^L = 1) (hv' : 0 ≤ (v^L).re)
    (h : 1 + (r : ℂ) * z + (u : ℂ) * v = 0) :
    r ≤ threshold L := by
  let w := -(v * conj z)
  have hw : ‖w‖ = 1 := by simp [w, hv, hz]
  have hp : (w^L).re ≤ 0 := by
    unfold w
    rw [ho.neg_pow, mul_pow, ← map_pow, hz', map_one, mul_one, Complex.neg_re]
    linarith
  have f : (u : ℂ) * w = (r : ℂ) + conj z := by
    unfold w
    linear_combination -(conj z) * h + (r : ℂ) * unit_conj hz
  have hf := congrArg Complex.re f
  have hg := congrArg Complex.im f
  simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.conj_re] at hf
  simp only [Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im, Complex.conj_im,
    zero_add] at hg
  have h₁ := congrArg (fun x : ℝ => |x|) hg
  rw [abs_mul, abs_of_pos hu, abs_neg] at h₁
  rw [threshold, le_div_iff₀ (sin_pos hL)]
  have h₂ := mul_le_mul_of_nonneg_left (sine_test hw hL hp) hu.le
  rw [← mul_assoc, hf, ← mul_assoc, h₁] at h₂
  linarith [bound_abs hL ho hz hz']

lemma residue_three (ho : Odd L) (hh : L % 4 ≠ 1) : I^L = -I := by
  have he : L = L%4 + 4*(L/4) := (Nat.mod_add_div L 4).symm
  have h3 : L%4 = 3 := by
    obtain ⟨k,hk⟩ := ho
    omega
  conv_lhs => rw [he]
  rw [pow_add, h3, pow_mul, show I^4 = 1 by
    rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, Complex.I_sq]; norm_num,
    one_pow, mul_one, show I^3 = I^2*I by ring, Complex.I_sq, neg_one_mul]

lemma factor_pos (hL : 3 ≤ L) : 0 < factor L := by
  have hn : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have he := angle_mul (L := L) (by omega)
  have ht := (angle_bounds (L := L) (by omega)).1
  unfold factor
  split
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith⟩
  · norm_num

lemma extremal_vertex (hL : 0 < L) (ho : Odd L) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^L = 1 ∧ z.im = Real.cos (angle L) ∧
      Real.cos (angle L)^2 = factor L + z.re * Real.sin (angle L) := by
  let e := Complex.exp (angle L * I)
  have hn : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hr : e.re = Real.cos (angle L) := Complex.exp_ofReal_mul_I_re _
  have hi : e.im = Real.sin (angle L) := Complex.exp_ofReal_mul_I_im _
  have he : e^L = I := exp_angle hL
  have hf := Real.sin_sq_add_cos_sq (angle L)
  by_cases h : L%4 = 1
  · refine ⟨I * conj e, by simp [hn], ?_, ?_, ?_⟩
    · rw [mul_pow, I_residue h, ← map_pow, he, Complex.conj_I, mul_neg, ← sq,
        Complex.I_sq, neg_neg]
    · simp [hr]
    · simp [factor, h, Real.cos_two_mul, hi]
      linarith
  · refine ⟨I * e, by simp [hn], ?_, ?_, ?_⟩
    · rw [mul_pow, residue_three ho h, he, neg_mul, ← sq, Complex.I_sq, neg_neg]
    · simp [hr]
    · simp [factor, h, hi]
      linarith

/-- Attainment uses the multiplier i and strictly positive weights. -/
theorem attain_fibre (hL : 3 ≤ L) (ho : Odd L) :
    0 < threshold L ∧ ∃ (u : ℝ) (z v : ℂ), 0 < u ∧ ‖z‖ = 1 ∧ ‖v‖ = 1 ∧
      z^L = 1 ∧ v^L = I ∧ 1 + (threshold L : ℂ)*z + (u : ℂ)*v = 0 := by
  have hl : 0 < L := by omega
  let e := Complex.exp (angle L * I)
  have hn : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hr : e.re = Real.cos (angle L) := Complex.exp_ofReal_mul_I_re _
  have hi : e.im = Real.sin (angle L) := Complex.exp_ofReal_mul_I_im _
  have he : e^L = I := exp_angle hl
  obtain ⟨z,hz,hz',hf,hg⟩ := extremal_vertex hl ho
  let u := Real.cos (angle L) / Real.sin (angle L)
  have hs := sin_pos hl
  have ht := (angle_bounds hl).1
  have hc : 0 < Real.cos (angle L) := by
    have hn' : (3 : ℝ) ≤ L := by exact_mod_cast hL
    have hi' := angle_mul hl
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith⟩
  refine ⟨div_pos (factor_pos hL) hs, u, z, -(z*conj e), div_pos hc hs, hz,
    by simp [hz, hn], hz', ?_, ?_⟩
  · rw [ho.neg_pow, mul_pow, hz', one_mul, ← map_pow, he, Complex.conj_I, neg_neg]
  · have f : (u : ℂ) * conj e = (threshold L : ℂ) + conj z := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.conj_re, hr, Complex.add_re,
          Complex.ofReal_re, Complex.conj_re]
        unfold u threshold
        field_simp
        linarith only [hg]
      · rw [Complex.im_ofReal_mul, Complex.conj_im, hi, Complex.add_im,
          Complex.ofReal_im, Complex.conj_im, hf]
        unfold u
        field_simp
        ring
    linear_combination -z*f - unit_conj hz

variable {N : ℕ}

noncomputable def peak (N : ℕ) : ℝ := max (threshold (N-1)) (threshold (N+1))

lemma odd_neighbours (hN : Even N) (hn : 0 < N) :
    Odd (N-1) ∧ Odd (N+1) ∧ 0 < N-1 ∧ 3 ≤ N+1 := by
  obtain ⟨m,h⟩ := hN
  refine ⟨⟨m-1, by omega⟩, ⟨m, by omega⟩, by omega, by omega⟩

lemma first_threshold : threshold 1 = -1 := by
  unfold threshold factor angle
  norm_num [show 2 * (π / 2) = π by ring, Real.cos_pi, Real.sin_pi_div_two]

lemma winning_order (hN : Even N) (hn : 0 < N) :
    ∃ L : ℕ, (L = N-1 ∨ L = N+1) ∧ 3 ≤ L ∧ Odd L ∧ threshold L = peak N := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := odd_neighbours hN hn
  rcases le_total (threshold (N-1)) (threshold (N+1)) with h | h
  · exact ⟨N+1, Or.inr rfl, h₄, h₂, (max_eq_right h).symm⟩
  · have ht := (attain_fibre h₄ h₂).1
    have hne : N-1 ≠ 1 := by
      intro he
      rw [he, first_threshold] at h
      linarith
    obtain ⟨k,hk⟩ := h₁
    exact ⟨N-1, Or.inl rfl, by omega, ⟨k,hk⟩, (max_eq_left h).symm⟩

/-- The maximum over the closed right half-circle of unit multipliers.
The same optimum is attained with a single quarter-turn. -/
theorem sharp_peak (hN : Even N) (hn : 0 < N) :
    (∀ (r u : ℝ) (z v s : ℂ), 0 < r → 0 < u → ‖z‖ = 1 → ‖v‖ = 1 →
        ‖s‖ = 1 → 0 ≤ s.re → 1 + (r : ℂ)*z + (u : ℂ)*v = 0 →
        s*(1 + (r : ℂ)*z^N) + (u : ℂ)*v^N = 0 → r ≤ peak N) ∧
    0 < peak N ∧ ∃ (u : ℝ) (z v : ℂ), 0 < u ∧ ‖z‖ = 1 ∧ ‖v‖ = 1 ∧
      1 + (peak N : ℂ)*z + (u : ℂ)*v = 0 ∧
      I*(1 + (peak N : ℂ)*z^N) + (u : ℂ)*v^N = 0 := by
  constructor
  · intro r u z v s hr hu hz hv hs hp h k
    obtain ⟨h₁,h₂,h₃,_⟩ := odd_neighbours hN hn
    rcases (Recurrence.two_fibres hn hr hu hs hz hv h).mp k with ⟨a,b⟩ | ⟨a,b⟩
    · exact le_max_of_le_left (fibre_bound h₃ h₁ hu hz hv a (by rwa [b]) h)
    · exact le_max_of_le_right (fibre_bound (by omega) h₂ hu hz hv a (by rwa [b]) h)
  · obtain ⟨L,he,hL,ho,hp⟩ := winning_order hN hn
    rw [← hp]
    obtain ⟨hr,u,z,v,hu,hz,hv,hz',hv',h⟩ := attain_fibre hL ho
    refine ⟨hr,u,z,v,hu,hz,hv,h, (Recurrence.two_fibres hn hr hu norm_I hz hv h).mpr ?_⟩
    rcases he with h'|h' <;> subst L
    · exact Or.inl ⟨hz',hv'⟩
    · exact Or.inr ⟨hz',hv'⟩

end ExactResults.Sector
