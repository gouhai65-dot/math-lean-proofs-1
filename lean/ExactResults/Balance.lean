module

public import ExactResults.RotationFrame

/-!
# Choosing the optimal supporting angle

The upper odd order gives the threshold. At and beyond it the minimizing
weight ratio is forced. The proof uses the balance equation to locate the
angle without any half-angle denominator.
-/

@[expose] public section

namespace ExactResults.Balance

open Real PhaseResidues BranchComparison RotationFrame Sector

variable {N : ℕ} {a b d R : ℝ} {z v s : ℂ}

/-- Weight threshold of the upper odd order. -/
noncomputable def cutoff (n : ℕ) := cos (γ n) / sin (θ n)
noncomputable def excess (n : ℕ) (r : ℝ) := r * sin (θ n) - cos (γ n)
noncomputable def base (n : ℕ) (r : ℝ) := r * cos (θ n) + sin (γ n)
noncomputable def spanT (n : ℕ) (r : ℝ) := 1 + r + base n r
noncomputable def tilt (n : ℕ) (r : ℝ) := arctan (excess n r / spanT n r)
noncomputable def gap (n : ℕ) (r : ℝ) :=
  excess n r / √(spanT n r ^ 2 + excess n r ^ 2)

lemma cutoff_eq (n : ℕ) : cutoff n = threshold (n+1) := by
  unfold cutoff θ threshold
  rw [γ_cos]

lemma sin_posθ (n : ℕ) : 0 < sin (θ n) := Sector.sin_pos (Nat.succ_pos n)

lemma two_le_cutoff (hN : Even N) (hn : 0 < N) : 2 ≤ cutoff N := by
  unfold cutoff
  apply (le_div_iff₀ (sin_posθ _)).mpr
  by_cases he : N = 2
  · subst N
    have h : θ 2 = π/6 := by unfold θ angle; norm_num
    rw [h, sin_pi_div_six]
    norm_num [γ]
  have hh := Nat.even_iff.mp hN
  have ht := θ_smaller (N := N) (by omega)
  obtain ⟨hg,_,hg'⟩ := γ_range hN hn
  linarith [pi_lt_d2, Real.sin_le (θ_pos N).le, Incline.cos_fifth hg hg']

theorem peak_eq (hN : Even N) (hn : 0 < N) : peak N = cutoff N := by
  have hr : cutoff N ≤ peak N := by rw [cutoff_eq]; exact le_max_right _ _
  obtain ⟨_,_,u,z,v,hu,hz,hv,h₁,h₂⟩ := sharp_peak hN hn
  have hp := two_le_cutoff hN hn
  have h := supporting_bound hN hn (a := 1) (by norm_num) (b := peak N) (by linarith)
    hu.le (by linarith) (σ := 0) le_rfl (by linarith [θ_pos N])
    hz hv Complex.norm_I (by simp)
  simp only [support, score, Complex.ofReal_one, sub_zero, sin_zero, mul_zero, add_zero, one_mul,
    h₁,h₂, norm_zero, max_self] at h
  exact le_antisymm ((le_div_iff₀ (sin_posθ _)).mpr (by linarith)) hr

lemma excess_nonneg (hr : cutoff N ≤ R) : 0 ≤ excess N R :=
  sub_nonneg.mpr ((div_le_iff₀ (sin_posθ _)).mp hr)

lemma excess_zero (n : ℕ) : excess n (cutoff n) = 0 := by
  unfold excess cutoff
  rw [div_mul_cancel₀ _ (sin_posθ n).ne', sub_self]

lemma base_pos (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R) :
    0 < base N R := by
  have hp : 0 < R := by linarith [two_le_cutoff hN hn]
  obtain ⟨hg,_,hg'⟩ := γ_range hN hn
  have hc := Incline.cos_short (θ_pos N).le (θ_small hN hn)
  exact add_pos_of_pos_of_nonneg (mul_pos hp (by linarith : 0 < cos (θ N)))
    (sin_nonneg_of_nonneg_of_le_pi hg (by linarith))

lemma span_pos (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R) :
    0 < spanT N R := by
  unfold spanT
  linarith [two_le_cutoff hN hn, base_pos hN hn hr]

lemma tilt_value (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R) :
    sin (tilt N R) = gap N R := by
  have ht := span_pos hN hn hr
  unfold tilt gap
  rw [sin_arctan, show 1+(excess N R / spanT N R)^2 =
      (spanT N R ^ 2 + excess N R ^ 2) / spanT N R ^ 2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  field_simp

lemma balance (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R) :
    R * (sin (θ N - tilt N R) - sin (tilt N R)) =
      cos (γ N - tilt N R) + sin (tilt N R) := by
  have ht := span_pos hN hn hr
  have he : excess N R * cos (tilt N R) = spanT N R * sin (tilt N R) := by
    unfold tilt
    rw [sin_arctan, cos_arctan]
    field_simp
  unfold excess spanT base at he
  rw [sin_sub,cos_sub]
  linarith

lemma tilt_bounds (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R) :
    0 ≤ tilt N R ∧ tilt N R < θ N/2 ∧ sin (tilt N R) < sin (θ N - tilt N R) := by
  have hp := pi_pos
  have ht := θ_pos N
  have ht' := θ_small hN hn
  have hσ : 0 ≤ tilt N R :=
    arctan_nonneg.mpr (div_nonneg (excess_nonneg hr) (span_pos hN hn hr).le)
  have hs : tilt N R < π/2 := arctan_lt_pi_div_two _
  obtain ⟨hg,_,hg'⟩ := γ_range hN hn
  have hc : 0 < cos (γ N - tilt N R) :=
    cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hb : sin (tilt N R) < sin (θ N - tilt N R) := by
    by_contra! hf
    have he := mul_nonpos_of_nonneg_of_nonpos
      (by linarith [two_le_cutoff hN hn] : 0 ≤ R) (sub_nonpos.mpr hf)
    rw [balance hN hn hr] at he
    linarith [sin_nonneg_of_nonneg_of_le_pi hσ (by linarith)]
  refine ⟨hσ,?_,hb⟩
  by_contra! hf
  exact hb.not_ge (strictMonoOn_sin.monotoneOn
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith))

lemma support_balance (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R)
    (hnorm : a+b+d = 1) :
    support N a b d (tilt N R) = gap N R +
      (b-R*a) * (sin (θ N - tilt N R) - sin (tilt N R)) := by
  unfold support
  rw [← tilt_value hN hn hr]
  linear_combination a * balance hN hn hr + sin (tilt N R) * hnorm

theorem optimal_bound (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hnorm : a+b+d = 1) (hab : R*a ≤ b)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hs : 0 ≤ s.re) :
    gap N R ≤ score N a b d z v s ∧
    (score N a b d z v s = gap N R → b = R*a ∧ 0 < a) := by
  obtain ⟨hσ,hσ',hσ''⟩ := tilt_bounds hN hn hr
  have hw := (mul_le_mul_of_nonneg_right ((two_le_cutoff hN hn).trans hr) ha).trans hab
  have h := supporting_bound hN hn ha hb hd hw hσ hσ'.le hz hv hc hs
  rw [support_balance hN hn hr hnorm] at h
  refine ⟨by linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hσ''.le)], fun he => ?_⟩
  have e : b = R*a := by
    by_contra! hm
    have hg := mul_pos (sub_pos.mpr (lt_of_le_of_ne hab hm.symm)) (sub_pos.mpr hσ'')
    linarith
  refine ⟨e,ha.lt_of_ne ?_⟩
  intro h₀
  have hb' : b = 0 := by rw [e,← h₀,mul_zero]
  have hd' : d = 1 := by linarith
  have hl : sin (tilt N R) < 1 := hσ''.trans_le (sin_le_one _)
  rw [tilt_value hN hn hr] at hl
  simp [score,← h₀,hb',hd',hv] at he
  linarith

end ExactResults.Balance
