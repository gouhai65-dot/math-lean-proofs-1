module

public import ExactResults.PhaseChoice

/-!
# Extremal phase profiles

Both branches have the same norm at the chosen roots. We keep the signed
correction explicit to account for both configurations at the threshold.
-/

@[expose] public section

namespace ExactResults.GapProfiles

open Real ComplexConjugate PhaseResidues RotationFrame PhaseChoice Balance

variable {N : ℕ} {R g a b d : ℝ} {z v s : ℂ}

noncomputable def lengthD (n : ℕ) (r g : ℝ) := r*cos (θ n) + sin g

noncomputable def lengthT (n : ℕ) (r g : ℝ) := 1 + r + lengthD n r g

noncomputable def ratioD (n : ℕ) (r g : ℝ) :=
  lengthD n r g + excess n r ^ 2 / lengthT n r g

lemma D_pos (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R) (g : ℝ) :
    0 < lengthD N R g := by
  have hh := Incline.cos_short (θ_pos N).le (θ_small hN hn)
  have hh' := mul_le_mul_of_nonneg_right ((two_le_cutoff hN hn).trans hr)
    (by linarith : 0 ≤ cos (θ N))
  unfold lengthD
  linarith [neg_one_le_sin g]

lemma T_pos (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R) (g : ℝ) :
    0 < lengthT N R g := by
  unfold lengthT
  linarith [two_le_cutoff hN hn,D_pos hN hn hr g]

lemma ratioD_pos (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R) (g : ℝ) :
    0 < ratioD N R g :=
  add_pos_of_pos_of_nonneg (D_pos hN hn hr g)
    (div_nonneg (sq_nonneg _) (T_pos hN hn hr g).le)

lemma gap_signed (hc : Choice N R g) :
    gap N R = excess N R / √(lengthT N R g ^ 2 + excess N R ^ 2) := by
  rcases hc with e | ⟨e,_,_⟩
  · subst g
    rfl
  · subst R
    simp [gap,excess_zero]

lemma choice_cos (hc : Choice N R g) : cos g = cos (γ N) := by
  rcases hc with e | ⟨_,_,e⟩ <;> simp [e]

lemma choice_power (hN : Even N) (hc : Choice N R g) :
    cis ((N+1:ℝ)*g) = cis ((N+2:ℝ)*(π/2)) := by
  have he := phase_offset hN 0
  simp only [mul_zero, zero_sub, mul_neg, cis_neg] at he
  have he' := congrArg (fun z : ℂ => conj z) he
  simp only [starRingEnd_self_apply] at he'
  rw [he']
  rcases hc with e | ⟨_,h,e⟩
  · rw [e]
  · rw [e, mul_neg, cis_neg, show γ N = 2*θ N by unfold γ; rw [ite_eq_left (by omega)],
      show (N+1:ℝ)*(2*θ N) = π by linarith [θ_prod N], cis_half]
    simp

lemma root_order (hN : Even N) (hc : Choice N R g) :
    cis (-((N:ℝ)*(π/2 + (θ N-g)))) = cis (π/2 + (θ N-g)) := by
  have he : cis ((N+1:ℝ)*(π/2 + (θ N-g))) = 1 := by
    rw [show (N+1:ℝ)*(π/2 + (θ N-g)) = (N+2:ℝ)*(π/2) - (N+1:ℝ)*g by
      linarith [θ_prod N], cis_sub, choice_power hN hc, Resonance.unit_conj (cis_norm _)]
  have hx : -((N:ℝ)*(π/2 + (θ N-g))) =
      π/2 + (θ N-g) - (N+1:ℝ)*(π/2 + (θ N-g)) := by ring
  rw [hx, cis_sub, he, map_one, mul_one]

lemma pattern_frame (h : Pattern N g z v s) :
    Frame N z v s (π/2 + (θ N-g)) (θ N) (θ N) := by
  obtain ⟨hs,hz,hv⟩ := h
  refine ⟨by rw [hz,cis_add,cis_quarter],hv,?_⟩
  rw [hs, show (N:ℝ)*θ N+θ N = π/2 by linarith [θ_prod N],
    cis_neg,cis_quarter,Complex.conj_I,neg_neg]

lemma pattern_norm (hN : Even N) (hc : Choice N R g) (h : Pattern N g z v s) (a b d : ℝ) :
    score N a b d z v s = ‖branch a b d (π/2 + (θ N-g)) (θ N)‖ := by
  rw [score_branches hN (pattern_frame h)]
  unfold branch
  rw [cis_neg (-((N:ℝ)*_)),root_order hN hc,cis_neg (π/2+_),max_self]

lemma coordinates (hc : Choice N R g) (a d : ℝ) :
    branch a (R*a) d (π/2 + (θ N-g)) (θ N) * cis (θ N) =
      ((a * lengthD N R g - d : ℝ) : ℂ) + (a * excess N R : ℝ) * Complex.I := by
  have e := rotated a (R*a) d (π/2 + (θ N-g)) (θ N) 0
  rw [sub_zero, add_zero,neg_zero,cis_zero, mul_one,show π/2 + (θ N-g) - θ N = π/2 - g by ring] at e
  rw [e]
  unfold lengthD excess
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.I_re, cis_re, cos_neg,cos_pi_div_two_sub]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im,
      Complex.I_im, cis_im, sin_neg,sin_pi_div_two_sub, choice_cos hc]
    ring

lemma score_squared (hN : Even N) (hc : Choice N R g)
    (h : Pattern N g z v s ∨ Pattern N g (conj z) (conj v) (conj s)) (a d : ℝ) :
    score N a (R*a) d z v s ^ 2 =
      (d-a*lengthD N R g)^2 + (a*excess N R)^2 := by
  have e : score N a (R*a) d z v s = ‖branch a (R*a) d (π/2 + (θ N-g)) (θ N)‖ := by
    rcases h with h|h
    · exact pattern_norm hN hc h _ _ _
    · rw [← score_conj]
      exact pattern_norm hN hc h _ _ _
  rw [e, ← mul_one ‖_‖, ← cis_norm (θ N), ← norm_mul, coordinates hc, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma gap_nonneg (n : ℕ) {r : ℝ} (hr : cutoff n ≤ r) : 0 ≤ gap n r :=
  div_nonneg (excess_nonneg hr) (Real.sqrt_nonneg _)

lemma score_nonneg (n : ℕ) (a b d : ℝ) (z v s : ℂ) : 0 ≤ score n a b d z v s :=
  le_max_of_le_left (norm_nonneg _)

lemma optimal_offset {m T X y : ℝ} (ht : 0 < T) (hm : 0 ≤ m)
    (hy : 0 ≤ y) (h : y^2 = X^2 + (a*m)^2) (hn : T*a+X = 1) :
    y = m / √(T^2+m^2) ↔ X = a * (m^2 / T) := by
  have hp : 0 < T^2 + m^2 := by positivity
  have hi : y^2 * (T^2+m^2) - m^2 = (T*X - a*m^2)^2 := by
    rw [h]
    linear_combination m^2 * (T*a+X+1) * hn
  have he : (m / √(T^2+m^2))^2 = m^2 / (T^2+m^2) := by
    rw [div_pow, Real.sq_sqrt hp.le]
  constructor
  · intro h₀
    rw [h₀, he, div_mul_cancel₀ _ hp.ne', sub_self] at hi
    have h₁ := sq_eq_zero_iff.mp hi.symm
    field_simp
    linarith
  · intro h₀
    have h₁ : T*X - a*m^2 = 0 := by rw [h₀]; field_simp; ring
    rw [h₁] at hi
    have h₂ : y^2 = (m / √(T^2+m^2))^2 := by
      rw [he,eq_div_iff hp.ne']
      linarith
    have h₃ : 0 ≤ m / √(T^2+m^2) := by positivity
    exact (sq_eq_sq₀ hy h₃).mp h₂

theorem optimal_ratio (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R)
    (hc : Choice N R g) (h : Pattern N g z v s ∨ Pattern N g (conj z) (conj v) (conj s))
    (hnorm : a + R*a + d = 1) :
    score N a (R*a) d z v s = gap N R ↔ d = ratioD N R g * a := by
  have e : lengthT N R g * a + (d - a * lengthD N R g) = 1 := by
    unfold lengthT
    linarith
  rw [gap_signed hc, optimal_offset (T_pos hN hn hr g) (excess_nonneg hr)
    (score_nonneg _ _ _ _ _ _ _) (score_squared hN hc h a d) e]
  unfold ratioD
  constructor <;> intro hi <;> linarith

end ExactResults.GapProfiles
