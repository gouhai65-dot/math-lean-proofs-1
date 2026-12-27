module

public import ExactResults.BranchComparison

/-!
# Rotating an even-power pair

The second residual is conjugated after the first unit normalization.
A simultaneous reflection is used only to orient the combined angle.
-/

@[expose] public section

namespace ExactResults.RotationFrame

open ComplexConjugate Real PhaseResidues BranchComparison

variable {N : ℕ} {x p q a b d σ : ℝ} {z v s : ℂ}

noncomputable def score (n : ℕ) (a b d : ℝ) (z v s : ℂ) :=
  max ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖
    ‖s*((a : ℂ) + (b : ℂ)*z^n) + (d : ℂ)*v^n‖

noncomputable def branch (a b d x p : ℝ) : ℂ :=
  (a : ℂ)*cis (-x) + b - (d : ℂ)*cis (-p)

def Frame (n : ℕ) (z v s : ℂ) (x p q : ℝ) : Prop :=
  z = cis x ∧ v = -z * cis (-p) ∧ s = -cis (-((n:ℝ)*p + q))

lemma get_frame (n : ℕ) (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hs : ‖s‖ = 1) :
    ∃ x p q, Frame n z v s x p q ∧ |p| ≤ π ∧ |q| ≤ π := by
  let w := -v * conj z
  let p := -w.arg
  let y := -conj s * cis (-((n:ℝ)*p))
  have hw : ‖w‖ = 1 := by simp [w, hz, hv]
  have hy : ‖y‖ = 1 := by simp [y, hs, cis_norm]
  refine ⟨z.arg,p,y.arg,⟨(cis_arg hz).symm,?_,?_⟩,?_,Complex.abs_arg_le_pi _⟩
  · unfold p
    rw [neg_neg,cis_arg hw]
    dsimp [w]
    linear_combination -v * Resonance.unit_conj hz
  · rw [cis_neg, cis_add, cis_arg hy]
    dsimp [y]
    rw [cis_neg, ← mul_assoc, mul_comm (cis _), mul_assoc, Resonance.unit_conj (cis_norm _)]
    simp
  · simpa [p] using Complex.abs_arg_le_pi w

lemma reflect_frame (h : Frame N z v s x p q) :
    Frame N (conj z) (conj v) (conj s) (-x) (-p) (-q) := by
  obtain ⟨hz,hv,hs⟩ := h
  refine ⟨by rw [hz,cis_neg],?_,?_⟩
  · rw [hv, map_mul, map_neg, ← cis_neg]
  · rw [hs, map_neg, ← cis_neg]
    congr 2
    ring

lemma oriented (n : ℕ) (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hs : ‖s‖ = 1) (hr : 0 ≤ s.re) :
    ∃ x p q, (Frame n z v s x p q ∨ Frame n (conj z) (conj v) (conj s) x p q) ∧
      |p| ≤ π ∧ |q| ≤ π ∧ π/2 ≤ (n:ℝ)*p + q := by
  obtain ⟨x,p,q,h,hp,hq⟩ := get_frame n hz hv hs
  have he : π/2 ≤ |(n:ℝ)*p + q| := by
    by_contra! he
    rw [h.2.2, Complex.neg_re, cis_re, cos_neg] at hr
    linarith [cos_pos_of_mem_Ioo (abs_lt.mp he)]
  rcases le_total 0 ((n:ℝ)*p+q) with ha | ha
  · rw [abs_of_nonneg ha] at he
    exact ⟨x,p,q,Or.inl h,hp,hq,he⟩
  rw [abs_of_nonpos ha] at he
  exact ⟨-x,-p,-q,Or.inr (reflect_frame h), by rwa [abs_neg], by rwa [abs_neg],by linarith⟩

lemma score_conj (n : ℕ) (a b d : ℝ) (z v s : ℂ) :
    score n a b d (conj z) (conj v) (conj s) = score n a b d z v s := by
  have e₁ := Complex.norm_conj ((a : ℂ) + (b : ℂ)*z + (d : ℂ)*v)
  have e₂ := Complex.norm_conj (s*((a : ℂ) + (b : ℂ)*z^n) + (d : ℂ)*v^n)
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal] at e₁ e₂
  unfold score
  rw [e₁,e₂]

lemma branch_one (h : Frame N z v s x p q) (a b d : ℝ) :
    (a : ℂ) + (b : ℂ)*z + (d : ℂ)*v = z * branch a b d x p := by
  obtain ⟨hz,hv,_⟩ := h
  unfold branch
  rw [hv, hz, cis_neg x]
  linear_combination -(a : ℂ) * Resonance.unit_conj (cis_norm x)

lemma branch_two (hN : Even N) (h : Frame N z v s x p q) (a b d : ℝ) :
    s*((a : ℂ) + (b : ℂ)*z^N) + (d : ℂ)*v^N =
      s*z^N * conj (branch a b d (-((N:ℝ)*x)) q) := by
  obtain ⟨hz,hv,hs⟩ := h
  have he : v^N = -s*z^N*cis q := by
    rw [hv, mul_pow, hN.neg_pow, ← cis_mul, mul_neg, hs, neg_neg, neg_add, cis_add,
      cis_neg q]
    linear_combination -(z^N * cis (-((N:ℝ)*p))) * Resonance.unit_conj (cis_norm q)
  unfold branch
  rw [he, neg_neg, cis_mul, ← hz, cis_neg q, map_sub, map_add, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, starRingEnd_self_apply]
  have hn : ‖z^N‖ = 1 := by rw [norm_pow, hz, cis_norm, one_pow]
  linear_combination -(a : ℂ) * s * Resonance.unit_conj hn

lemma score_branches (hN : Even N) (h : Frame N z v s x p q) (a b d : ℝ) :
    score N a b d z v s = max ‖branch a b d x p‖ ‖branch a b d (-((N:ℝ)*x)) q‖ := by
  have hz : ‖z‖ = 1 := h.1 ▸ cis_norm _
  have hs : ‖s‖ = 1 := by rw [h.2.2, norm_neg, cis_norm]
  unfold score
  rw [branch_one h, branch_two hN h, norm_mul, norm_mul (s*z^N), norm_mul, norm_pow,
    hz,hs,Complex.norm_conj]
  simp

lemma rotated (a b d x p σ : ℝ) :
    branch a b d x p * cis (p-σ) =
      (a : ℂ)*cis (-(x-p+σ)) + b*cis (p-σ) - d*cis (-σ) := by
  unfold branch
  rw [sub_mul, add_mul, mul_assoc, ← cis_add, mul_assoc, ← cis_add,
    show -x + (p-σ) = -(x-p+σ) by ring, show -p + (p-σ) = -σ by ring]

lemma height_bound (a b d x p σ : ℝ) :
    height a b d p (rad (delta x p σ)) σ ≤ ‖branch a b d x p‖ := by
  have hi := Complex.im_le_norm (branch a b d x p * cis (p-σ))
  rw [norm_mul, cis_norm, mul_one, rotated, Complex.sub_im, Complex.add_im,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
    cis_im,cis_im,cis_im,sin_neg,sin_neg] at hi
  unfold height delta
  rw [rad_cos, cos_sub_pi_div_two]
  linarith

lemma short (hb : 0 < b) (hd : 0 ≤ d) (ha : 0 ≤ a) (hp : |p| ≤ π)
    (h : ‖branch a b d x p‖ + a ≤ 3*b/4+d/2) : |p| < π/2 := by
  have hv : ‖(b : ℂ) - (d : ℂ)*cis (-p)‖ ≤ 3*b/4+d/2 := by
    have he : (b : ℂ) - (d : ℂ)*cis (-p) =
        branch a b d x p - (a : ℂ)*cis (-x) := by unfold branch; ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rwa [norm_mul, cis_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal, map_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, cis_norm, map_mul,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    Complex.conj_re, cis_re, cos_neg] at hh
  by_contra! he
  have hc := strictAntiOn_cos.antitoneOn
    (show π/2 ∈ Set.Icc 0 π by constructor <;> linarith [pi_pos])
    ⟨abs_nonneg _,hp⟩ he
  rw [cos_abs, cos_pi_div_two] at hc
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*b*d by positivity) hc
  nlinarith only [hh,h₁,sq_nonneg (b-2*d),sq_pos_of_pos hb]

lemma force_angles (hN : Even N) (hn : 0 < N) (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d)
    (hab : a ≤ b) (hbnd : kappa N a b σ ≤ 7/20) (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2) (hp : |p| ≤ π) (hq : |q| ≤ π)
    (hpq : π/2 ≤ (N:ℝ)*p + q) (hf : Frame N z v s x p q)
    (h : score N a b d z v s ≤ support N a b d σ) :
    score N a b d z v s = support N a b d σ ∧
    Frame N z v s x (θ N) (θ N) ∧
    (0 < a → rad (delta x (θ N) σ) = |γ N-σ| ∧
      rad (delta (-((N:ℝ)*x)) (θ N) σ) = |γ N-σ|) := by
  rw [score_branches hN hf] at h ⊢
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have h₃ := upper_support hN hn ha hb.le hd hab hσ hs
  have hp' := short hb hd ha hp ((add_le_add_left h₁ a).trans h₃)
  have hq' := short hb hd ha hq ((add_le_add_left h₂ a).trans h₃)
  obtain ⟨he,_,e,f,hg⟩ := compare_pair hN hn ha hb hbnd hσ hs (abs_lt.mp hp').2.le
    (abs_lt.mp hq').2.le hpq ((height_bound _ _ _ _ _ _).trans h₁)
    ((height_bound _ _ _ _ _ _).trans h₂)
  rw [e,f] at hf hg
  refine ⟨le_antisymm h ?_, hf, hg⟩
  rw [← he]
  exact le_max_of_le_left (height_bound _ _ _ _ _ _)

theorem rigidity_of_slope (hN : Even N) (hn : 0 < N) (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d)
    (hab : a ≤ b) (hbnd : kappa N a b σ ≤ 7/20) (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hr : 0 ≤ s.re)
    (h : score N a b d z v s ≤ support N a b d σ) :
    score N a b d z v s = support N a b d σ ∧
    ∃ x, (Frame N z v s x (θ N) (θ N) ∨ Frame N (conj z) (conj v) (conj s) x (θ N) (θ N)) ∧
    (0 < a → rad (delta x (θ N) σ) = |γ N-σ| ∧
      rad (delta (-((N:ℝ)*x)) (θ N) σ) = |γ N-σ|) := by
  obtain ⟨x,p,q,hf,hp,hq,hpq⟩ := oriented N hz hv hc hr
  rcases hf with hf | hf
  · obtain ⟨he,hf',ha'⟩ := force_angles hN hn ha hb hd hab hbnd hσ hs hp hq hpq hf h
    exact ⟨he,x,Or.inl hf',ha'⟩
  · rw [← score_conj] at h ⊢
    obtain ⟨he,hf',ha'⟩ := force_angles hN hn ha hb hd hab hbnd hσ hs hp hq hpq hf h
    exact ⟨he,x,Or.inr hf',ha'⟩

theorem rigidity (hN : Even N) (hn : 0 < N) (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d)
    (hab : 2*a ≤ b) (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hr : 0 ≤ s.re)
    (h : score N a b d z v s ≤ support N a b d σ) :
    score N a b d z v s = support N a b d σ ∧
    ∃ x, (Frame N z v s x (θ N) (θ N) ∨ Frame N (conj z) (conj v) (conj s) x (θ N) (θ N)) ∧
    (0 < a → rad (delta x (θ N) σ) = |γ N-σ| ∧
      rad (delta (-((N:ℝ)*x)) (θ N) σ) = |γ N-σ|) := by
  have ht' : a/b ≤ 1/2 := (div_le_iff₀ hb).mpr (by linarith)
  have hη' : θ N-σ ≤ π/6 := by linarith [θ_small hN hn]
  have hk := (Incline.slope_bounds (div_nonneg ha hb.le) (by linarith) hη' (abs_nonneg _)
    (residue_range hN hn hσ hs).1).2
  exact rigidity_of_slope hN hn ha hb hd (by linarith)
    (by unfold kappa; linarith) hσ hs hz hv hc hr h

/-- No normalization of the weights is needed for the supporting functional. -/
theorem supporting_bound (hN : Even N) (hn : 0 < N) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hab : 2*a ≤ b) (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hr : 0 ≤ s.re) :
    support N a b d σ ≤ score N a b d z v s := by
  rcases hb.eq_or_lt with he | hb'
  · have he' : a = 0 := by linarith
    apply le_max_of_le_left
    simp only [← he, he', support, zero_mul, zero_add, sub_zero, Complex.ofReal_zero, norm_mul,
      hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
    simpa using mul_le_mul_of_nonneg_left (sin_le_one σ) hd
  by_contra! h
  exact h.ne (rigidity hN hn ha hb' hd hab hσ hs hz hv hc hr h.le).1

end ExactResults.RotationFrame
