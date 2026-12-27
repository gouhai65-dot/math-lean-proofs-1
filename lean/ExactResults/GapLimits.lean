module

public import ExactResults.Trinomial

/-!
# Endpoint behavior of the optimal gap

These limits concern a fixed positive even exponent. The face with a zero
first weight attains the large-ratio limit. We also give the equality
condition in the supporting inequality at every projection angle.
-/

@[expose] public section

namespace ExactResults.GapLimits

open Real ComplexConjugate PhaseResidues RotationFrame Balance PhaseChoice BranchComparison
open SharpGap Filter Topology

variable {N : ℕ} {σ a b d R : ℝ} {z v s : ℂ}

theorem support_equality (hN : Even N) (hn : 0 < N) (ha : 0 < a) (hd : 0 ≤ d)
    (hab : 2*a ≤ b) (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hr : 0 ≤ s.re)
    (he : score N a b d z v s = support N a b d σ) :
    ∃ g, (g = γ N ∨ (σ = 0 ∧ 4 ∣ N ∧ g = -γ N)) ∧
      (Pattern N g z v s ∨ Pattern N g (conj z) (conj v) (conj s)) := by
  obtain ⟨_,x,hf,hg⟩ := rigidity hN hn ha.le (by linarith) hd hab hσ hs hz hv hc hr he.le
  obtain ⟨h₁,h₂⟩ := hg ha
  rcases sign_of_residual hN hn hσ hs h₁ h₂ with e | ⟨e,h₀,h₃⟩
  · exact ⟨γ N, Or.inl rfl, hf.imp (fun f => shifted_phase f e) (fun f => shifted_phase f e)⟩
  · have hh : rep (delta x (θ N) σ) = σ - -γ N := by linarith
    exact ⟨-γ N, Or.inr ⟨h₀,h₃,rfl⟩,
      hf.imp (fun f => shifted_phase f hh) (fun f => shifted_phase f hh)⟩

lemma branch_face (hN : Even N) (hn : 0 < N) (x : ℝ) :
    ‖branch 0 (1/2) (1/2) x (θ N)‖ = sin (θ N / 2) := by
  have hi : branch 0 (1/2) (1/2) x (θ N) * cis (θ N - θ N/2) =
      (sin (θ N/2) : ℂ)*Complex.I := by
    rw [rotated, show θ N-θ N/2 = θ N/2 by ring, Complex.ofReal_zero,zero_mul,zero_add]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, cis_re,cis_re,cos_neg,Complex.I_re]
      ring
    · rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
        Complex.im_ofReal_mul,cis_im,cis_im,sin_neg,Complex.I_im]
      ring
  have hsin : 0 ≤ sin (θ N/2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [θ_pos N]) (by linarith [θ_small hN hn,pi_pos])
  have e := congrArg norm hi
  rw [norm_mul,cis_norm,mul_one,norm_mul,Complex.norm_I,mul_one, Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hsin] at e
  exact e

theorem face_minimum (hN : Even N) (hn : 0 < N) :
    IsLeast {t : ℝ | ∃ (b d : ℝ) (z v s : ℂ),
      0 ≤ b ∧ 0 ≤ d ∧ b+d = 1 ∧ ‖z‖ = 1 ∧ ‖v‖ = 1 ∧ ‖s‖ = 1 ∧ 0 ≤ s.re ∧
      t = score N 0 b d z v s} (sin (θ N/2)) := by
  constructor
  · have hf : Frame N 1 (-cis (-θ N)) Complex.I 0 (θ N) (θ N) := by
      refine ⟨cis_zero.symm,by simp,?_⟩
      rw [show (N:ℝ)*θ N + θ N = π/2 by linarith [θ_prod N],
        cis_neg,cis_quarter,Complex.conj_I,neg_neg]
    refine ⟨1/2,1/2,1,-cis (-θ N),Complex.I,by norm_num,by norm_num,by norm_num,
      norm_one,by rw [norm_neg,cis_norm],Complex.norm_I,by simp,?_⟩
    rw [score_branches hN hf,branch_face hN hn,branch_face hN hn,max_self]
  · rintro _ ⟨b,d,z,v,s,hb,hd,he,hz,hv,hc,hr,rfl⟩
    have h := supporting_bound hN hn (le_refl 0) hb hd (by linarith) (σ := θ N/2)
      (by linarith [θ_pos N]) le_rfl hz hv hc hr
    rw [support,zero_mul,sub_zero,show θ N-θ N/2 = θ N/2 by ring,← add_mul,he,one_mul] at h
    exact h

lemma excess_factor (n : ℕ) (r : ℝ) :
    excess n r = (r-cutoff n)*sin (θ n) := by
  unfold excess cutoff
  rw [sub_mul,div_mul_cancel₀ _ (sin_posθ n).ne']

theorem right_slope (hN : Even N) (hn : 0 < N) :
    Tendsto (fun r => minimum N r / (r - cutoff N)) (𝓝[>] (cutoff N))
      (𝓝 (sin (θ N) / (1+cutoff N*(1+cos (θ N))+sin (γ N)))) := by
  let F := fun r => sin (θ N) / √(spanT N r ^ 2 + excess N r ^ 2)
  have ht := span_pos hN hn (R := cutoff N) le_rfl
  have hz : √(spanT N (cutoff N) ^ 2 + excess N (cutoff N) ^ 2) = spanT N (cutoff N) := by
    rw [excess_zero,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq ht.le]
  have hc : ContinuousAt F (cutoff N) := by
    have hd : √(spanT N (cutoff N) ^ 2 + excess N (cutoff N) ^ 2) ≠ 0 := by rw [hz]; exact ht.ne'
    exact continuousAt_const.div (ContinuousAt.sqrt (by unfold spanT base excess; fun_prop)) hd
  have hv : F (cutoff N) = sin (θ N) / (1+cutoff N*(1+cos (θ N))+sin (γ N)) := by
    dsimp [F]
    rw [hz]
    unfold spanT base
    ring
  rw [← hv]
  refine Tendsto.congr' ?_ (tendsto_nhdsWithin_of_tendsto_nhds hc)
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  change cutoff N < r at hr
  dsimp [F]
  rw [upper_formula hr.le,gap,excess_factor N r]
  have hne : r - cutoff N ≠ 0 := (sub_pos.mpr hr).ne'
  field_simp

noncomputable def rescaled (n : ℕ) (u : ℝ) :=
  (sin (θ n)-u*cos (γ n)) /
    √((1+cos (θ n)+u*(1+sin (γ n)))^2 + (sin (θ n)-u*cos (γ n))^2)

lemma rescaled_equal (n : ℕ) (hr : 0 < R) :
    rescaled n R⁻¹ = gap n R := by
  have he : sin (θ n)-R⁻¹*cos (γ n) = excess n R / R := by
    unfold excess
    field_simp
  have ht : 1+cos (θ n)+R⁻¹*(1+sin (γ n)) = spanT n R / R := by
    unfold spanT base
    field_simp
    ring
  unfold rescaled gap
  rw [he,ht,div_pow,div_pow,← add_div,Real.sqrt_div (by positivity),Real.sqrt_sq hr.le]
  field_simp

lemma rescaled_zero (hN : Even N) (hn : 0 < N) : rescaled N 0 = sin (θ N/2) := by
  have hc : 0 < cos (θ N/2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [θ_pos N,pi_pos],by linarith [θ_small hN hn,pi_pos]⟩
  have he : (1+cos (θ N))^2 + sin (θ N)^2 = (2*cos (θ N/2))^2 := by
    have h := cos_two_mul (θ N/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    linarith [sin_sq_add_cos_sq (θ N)]
  have hs := sin_two_mul (θ N/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hs
  rw [rescaled,zero_mul,zero_mul,sub_zero,add_zero,he,Real.sqrt_sq (by positivity),hs]
  field_simp

theorem limiting_gap (hN : Even N) (hn : 0 < N) :
    Tendsto (minimum N) atTop (𝓝 (sin (θ N/2))) := by
  have hp := sin_posθ N
  have hd : √((1+cos (θ N)+0*(1+sin (γ N)))^2 +
      (sin (θ N)-0*cos (γ N))^2) ≠ 0 := by
    rw [zero_mul,zero_mul,sub_zero,add_zero]
    positivity
  have hc : ContinuousAt (rescaled N) 0 :=
    ContinuousAt.div (by fun_prop) (ContinuousAt.sqrt (by fun_prop)) hd
  rw [← rescaled_zero hN hn]
  refine Tendsto.congr' ?_ (hc.tendsto.comp tendsto_inv_atTop_zero)
  filter_upwards [eventually_ge_atTop (cutoff N)] with r hr
  exact (rescaled_equal N (by linarith [two_le_cutoff hN hn] : 0 < r)).trans
    (upper_formula hr).symm

end ExactResults.GapLimits
