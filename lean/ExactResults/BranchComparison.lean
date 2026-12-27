module

public import ExactResults.PhaseResidues

/-!
# Comparing the two angular displacements

In the small-norm regime both angular inequalities must be equalities.
A strict gain in either one contradicts the combined constraint. In
particular a zero first weight is allowed in the lower bound.
-/

@[expose] public section

namespace ExactResults.BranchComparison

open Real PhaseResidues Incline

variable {N : ℕ} {p q σ a b d t η U u : ℝ}

lemma compare_angle (ht : 0 ≤ t) (ht' : slopeK t η U ≤ 7/20)
    (hη : 0 ≤ η) (hη' : η ≤ π/6) (hU : 0 ≤ U) (hU' : U ≤ π/5)
    (hu : 0 ≤ u) (hu' : u ≤ π) (hp : p ≤ π/2)
    (h : sin p ≤ sin η + t * (cos u - cos U)) :
    p ≤ lineH t η U u ∧
      (p = lineH t η U u → sin p = sin η + t * (cos u - cos U) ∧
        (0 < t → u = U) ∧ p = η) := by
  have h₁ := incline ht ht' hη hη' hU hU' hu hu'
  constructor
  · by_contra! he
    obtain ⟨ha,hb⟩ := lineH_bounds ht ht' hη hη' hU hU' hu hu'
    have h₂ := strictMonoOn_sin ⟨ha.le, hb.le⟩ ⟨(ha.trans he).le, hp⟩ he
    exact h₂.not_ge (h.trans h₁)
  intro he
  have hh : 0 < t → u = U := by
    intro ht₀
    by_contra hn
    have h₂ := incline_strict ht₀ ht' hη hη' hU hU' hu hu' hn
    rw [he] at h
    exact h₂.not_ge h
  refine ⟨le_antisymm h (he.symm ▸ h₁), hh, ?_⟩
  rw [he]
  rcases ht.eq_or_lt with e | ht₀
  · simp [← e, lineH, slopeK]
  · simp [hh ht₀, lineH]

noncomputable def support (n : ℕ) (a b d σ : ℝ) :=
  b*sin (θ n-σ) + d*sin σ - a*cos (γ n-σ)

noncomputable def height (a b d p u σ : ℝ) :=
  b*sin (p-σ) - a*cos u + d*sin σ

noncomputable def kappa (n : ℕ) (a b σ : ℝ) :=
  slopeK (a/b) (θ n-σ) |γ n-σ|

lemma compare_one (hN : Even N) (hn : 0 < N) (ha : 0 ≤ a) (hb : 0 < b)
    (hbnd : kappa N a b σ ≤ 7/20) (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2) (hp : p ≤ π/2)
    (hu : 0 ≤ u) (hu' : u ≤ π)
    (h : height a b d p u σ ≤ support N a b d σ) :
    p ≤ θ N - kappa N a b σ * (u - |γ N-σ|) ∧
      (p = θ N - kappa N a b σ * (u - |γ N-σ|) →
        height a b d p u σ = support N a b d σ ∧ (0 < a → u = |γ N-σ|) ∧ p = θ N) := by
  have hη : 0 ≤ θ N-σ := by linarith
  have hη' : θ N-σ ≤ π/6 := by linarith [θ_small hN hn]
  have hu₀ := (residue_range hN hn hσ hs).1
  have h₁ : sin (p-σ) ≤ sin (θ N-σ) + a/b * (cos u - cos |γ N-σ|) := by
    rw [cos_abs]
    unfold height support at h
    field_simp
    linarith
  obtain ⟨h₂,h₃⟩ := compare_angle (div_nonneg ha hb.le) hbnd hη hη' (abs_nonneg _) hu₀ hu hu'
    (by linarith : p-σ ≤ π/2) h₁
  have he : lineH (a/b) (θ N-σ) |γ N-σ| u =
      θ N - kappa N a b σ * (u - |γ N-σ|) - σ := by
    unfold lineH kappa
    ring
  rw [he] at h₂ h₃
  refine ⟨by linarith, fun e => ?_⟩
  obtain ⟨hj,hk,hl⟩ := h₃ (by linarith)
  refine ⟨?_,fun f => hk (div_pos f hb),by linarith⟩
  rw [cos_abs] at hj
  field_simp at hj
  unfold height support
  linarith

/-- Both linear bounds must be tight. The sign of the correction in the
joint residue constraint is essential. -/
lemma force_pair {k v : ℝ} (hn : 0 < N)
    (hk : 0 ≤ k) (hk' : k < 1) (hpq : π/2 ≤ (N:ℝ)*p + q)
    (huv : (N+1 : ℝ)*U ≤ (N:ℝ)*u + v + ((N:ℝ)*p + q - π/2))
    (hp : p ≤ θ N - k * (u-U)) (hq : q ≤ θ N - k * (v-U)) :
    p = θ N - k * (u-U) ∧ q = θ N - k * (v-U) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hg : (N:ℝ)*(θ N - k * (u-U)) + (θ N - k * (v-U)) ≤ (N:ℝ)*p + q := by
    linarith only [θ_prod N, mul_le_mul_of_nonneg_left huv hk,
      mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hk'.le)]
  constructor
  · by_contra! he
    exact hg.not_gt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (lt_of_le_of_ne hp he) hn') hq)
  · by_contra! he
    exact hg.not_gt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp hn'.le)
      (lt_of_le_of_ne hq he))

theorem compare_pair (hN : Even N) (hn : 0 < N) (ha : 0 ≤ a) (hb : 0 < b)
    (hbnd : kappa N a b σ ≤ 7/20) (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2) {x : ℝ} (hp : p ≤ π/2) (hq : q ≤ π/2)
    (hpq : π/2 ≤ (N:ℝ)*p + q)
    (h₁ : height a b d p (rad (delta x p σ)) σ ≤ support N a b d σ)
    (h₂ : height a b d q (rad (delta (-((N:ℝ)*x)) q σ)) σ ≤ support N a b d σ) :
    height a b d p (rad (delta x p σ)) σ = support N a b d σ ∧
    height a b d q (rad (delta (-((N:ℝ)*x)) q σ)) σ = support N a b d σ ∧
    p = θ N ∧ q = θ N ∧
    (0 < a → rad (delta x p σ) = |γ N-σ| ∧ rad (delta (-((N:ℝ)*x)) q σ) = |γ N-σ|) := by
  have hη' : θ N-σ ≤ π/6 := by linarith [θ_small hN hn]
  obtain ⟨hk,_⟩ := slope_bounds (div_nonneg ha hb.le) (by linarith) hη' (abs_nonneg _)
    (residue_range hN hn hσ hs).1
  obtain ⟨hp',hp''⟩ := compare_one hN hn ha hb hbnd hσ hs hp (rad_bounds _).1 (rad_bounds _).2 h₁
  obtain ⟨hq',hq''⟩ := compare_one hN hn ha hb hbnd hσ hs hq (rad_bounds _).1 (rad_bounds _).2 h₂
  obtain ⟨e,f⟩ := force_pair hn hk (by unfold kappa at hbnd; linarith) hpq (residue_bound hN hn hσ hs hpq x) hp' hq'
  obtain ⟨h₃,h₄,h₅⟩ := hp'' e
  obtain ⟨h₆,h₇,h₈⟩ := hq'' f
  exact ⟨h₃,h₆,h₅,h₈,fun h => ⟨h₄ h,h₇ h⟩⟩

lemma upper_support (hN : Even N) (hn : 0 < N) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hab : a ≤ b) (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2) :
    support N a b d σ + a ≤ 3*b/4+d/2 := by
  have hp := pi_pos
  have ht := θ_small hN hn
  have hg := Incline.cos_fifth (abs_nonneg _) (residue_range hN hn hσ hs).1
  rw [cos_abs] at hg
  have hsmall : ∀ y, 0 ≤ y → y ≤ π/6 → sin y ≤ 1/2 := by
    intro y hy hy'
    rw [← sin_pi_div_six]
    exact strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith,by linarith⟩ hy'
  have h₁ := hsmall (θ N-σ) (by linarith) (by linarith)
  have h₂ := hsmall σ hσ (by linarith)
  unfold support
  linarith [mul_le_mul_of_nonneg_left h₁ hb, mul_le_mul_of_nonneg_left h₂ hd,
    mul_le_mul_of_nonneg_left hg.le ha]

end ExactResults.BranchComparison
