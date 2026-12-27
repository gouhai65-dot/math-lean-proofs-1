module

public import ExactResults.GapLimits

/-!
# Supporting inequality on the whole nonnegative cone

We use the more general slope hypothesis in the angular comparison.
The mass bound forces it automatically whenever the proposed lower bound
is at least the observed value.
-/

@[expose] public section

namespace ExactResults.GlobalSupport

open Real ComplexConjugate PhaseResidues RotationFrame Balance PhaseChoice BranchComparison Incline

variable {N : ℕ} {x σ a b d g : ℝ} {z v s : ℂ}

lemma necessary_mass (hN : Even N) (hn : 0 < N) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (ha : 0 ≤ a)
    (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (h : score N a b d z v s ≤ support N a b d σ) :
    a * (cos (γ N-σ)-σ) ≤ b*θ N := by
  have hm := Turning.mass_bound ha hb hd hz hv
  have hρ : d ≤ a+b+score N a b d z v s := by
    have hf : ‖(a : ℂ) + (b:ℂ)*z + (d:ℂ)*v‖ ≤ score N a b d z v s := le_max_left _ _
    linarith
  have ht := θ_small hN hn
  have h₁ := mul_le_mul_of_nonneg_left (sin_le (by linarith : 0 ≤ θ N-σ)) hb
  have h₂ := mul_le_mul_of_nonneg_left (sin_le hσ) hd
  have h₃ := mul_le_mul_of_nonneg_right hρ hσ
  have h₄ := mul_nonneg (GapProfiles.score_nonneg N a b d z v s)
    (by linarith [pi_lt_d2] : 0 ≤ 1-σ)
  unfold support at h
  linarith

lemma mass_implies_slope (hN : Even N) (hn : 0 < N) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (hm : a * (cos (γ N-σ)-σ) ≤ b*θ N) :
    a ≤ b ∧ kappa N a b σ ≤ 7/20 := by
  have ht := θ_small hN hn
  have hη : 0 ≤ θ N - σ := by linarith
  have hη' : θ N - σ ≤ π/6 := by linarith
  have hu := (residue_range hN hn hσ hs).1
  have hc := cos_fifth (abs_nonneg _) hu
  rw [cos_abs] at hc
  have hg : θ N < 21/40 := by linarith [pi_lt_d2]
  have h₀ : a ≤ b := by
    by_contra! h
    have hf : θ N < cos (γ N-σ) - σ := by linarith
    linarith [mul_lt_mul_of_pos_right h (θ_pos N), mul_le_mul_of_nonneg_left hf.le ha]
  refine ⟨h₀,?_⟩
  rcases hb.eq_or_lt with e | hb
  · norm_num [kappa,slopeK,← e]
  by_cases he : N = 2
  · have h₁ : |γ N-σ| = σ := by
      rw [show γ N = 0 by rw [he]; norm_num [γ], zero_sub, abs_neg,abs_of_nonneg hσ]
    have h₂ : a/b ≤ 1 := (div_le_one hb).mpr h₀
    have h₃ := cos_short hη hη'
    have h₄ := mul_le_mul_of_nonneg_left (sin_le hσ) (div_nonneg ha hb.le)
    have h₅ := mul_le_mul_of_nonneg_right h₂ hσ
    unfold kappa slopeK
    rw [h₁,div_le_iff₀ (by linarith : 0 < cos (θ N-σ))]
    linarith
  · have hh := Nat.even_iff.mp hN
    have ht' : θ N ≤ π/10 := θ_smaller (by omega)
    have h₁ : a/b ≤ 1/2 := by
      apply (div_le_iff₀ hb).mpr
      by_contra! h
      have hf : 2*θ N < cos (γ N-σ)-σ := by linarith [pi_lt_d2]
      linarith [mul_lt_mul_of_pos_right h (θ_pos N),mul_le_mul_of_nonneg_left hf.le ha]
    have hk := (slope_bounds (div_nonneg ha hb.le) hη hη' (abs_nonneg _) hu).2
    unfold kappa
    linarith

theorem global_support (hN : Even N) (hn : 0 < N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hr : 0 ≤ s.re) :
    support N a b d σ ≤ score N a b d z v s := by
  by_contra! h
  obtain ⟨hw,hk⟩ := mass_implies_slope hN hn hb ha hσ hs
    (necessary_mass hN hn hb hd hz hv ha hσ hs h.le)
  rcases hb.eq_or_lt with e | hb'
  · exact h.not_ge (supporting_bound hN hn ha hb hd (by linarith) hσ hs hz hv hc hr)
  exact h.ne (rigidity_of_slope hN hn ha hb' hd hw hk hσ hs hz hv hc hr h.le).1

def Signed (n : ℕ) (σ g : ℝ) : Prop :=
  g = γ n ∨ (σ = 0 ∧ 4 ∣ n ∧ g = -γ n)

/-- The first direction is free when the first weight is zero. -/
def Profile (n : ℕ) (a g : ℝ) (z v s : ℂ) : Prop :=
  s = Complex.I ∧ v = -z * cis (-θ n) ∧ (a = 0 ∨ z = Complex.I * cis (θ n - g))

noncomputable def axis (n : ℕ) (a b g : ℝ) := b*cos (θ n) + a*sin g

noncomputable def gain (n : ℕ) (a b : ℝ) := b*sin (θ n) - a*cos (γ n)

lemma critical_choice (hg : Signed N σ g) : Choice N (cutoff N) g := by
  rcases hg with e|⟨_,h,e⟩
  · exact Or.inl e
  · exact Or.inr ⟨rfl,h,e⟩

lemma profile_of_frame (h : Frame N z v s x (θ N) (θ N))
    (he : a = 0 ∨ rep (delta x (θ N) σ) = σ-g) : Profile N a g z v s := by
  rcases he with he | he
  · refine ⟨?_,h.2.1,Or.inl he⟩
    rw [h.2.2, show (N:ℝ)*θ N+θ N = π/2 by linarith [θ_prod N],
      cis_neg,cis_quarter,Complex.conj_I,neg_neg]
  · obtain ⟨hs,hz,hv⟩ := shifted_phase h he
    exact ⟨hs,hv,Or.inr hz⟩

lemma profile_necessary (hN : Even N) (hn : 0 < N)
    (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d)
    (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hr : 0 ≤ s.re)
    (h : score N a b d z v s ≤ support N a b d σ) :
    ∃ g, Signed N σ g ∧
      (Profile N a g z v s ∨ Profile N a g (conj z) (conj v) (conj s)) := by
  obtain ⟨hw,hk⟩ := mass_implies_slope hN hn hb.le ha hσ hs
    (necessary_mass hN hn hb.le hd hz hv ha hσ hs h)
  obtain ⟨_,x,hf,hg⟩ := rigidity_of_slope hN hn ha hb hd hw hk hσ hs hz hv hc hr h
  have hh : ∃ g, Signed N σ g ∧ (a = 0 ∨ rep (delta x (θ N) σ) = σ-g) := by
    rcases ha.eq_or_lt with e|ha'
    · exact ⟨γ N,Or.inl rfl,Or.inl e.symm⟩
    obtain ⟨h₁,h₂⟩ := hg ha'
    rcases sign_of_residual hN hn hσ hs h₁ h₂ with e | ⟨e,h₀,h₃⟩
    · exact ⟨γ N,Or.inl rfl,Or.inr e⟩
    · exact ⟨-γ N,Or.inr ⟨h₀,h₃,rfl⟩,Or.inr (by linarith)⟩
  obtain ⟨g,h₁,h₂⟩ := hh
  exact ⟨g,h₁,hf.imp (fun f => profile_of_frame f h₂) (fun f => profile_of_frame f h₂)⟩

lemma profile_norm (hN : Even N) (hz : ‖z‖ = 1) (hg : Signed N σ g)
    (hf : Profile N a g z v s) (b d : ℝ) :
    score N a b d z v s = ‖branch a b d (π/2+(θ N-g)) (θ N)‖ := by
  obtain ⟨hs,hv,h⟩ := hf
  rcases h with e|e
  · have hh : Frame N z v s z.arg (θ N) (θ N) := by
      refine ⟨(cis_arg hz).symm,hv,?_⟩
      rw [hs,show (N:ℝ)*θ N+θ N = π/2 by linarith [θ_prod N],
        cis_neg,cis_quarter,Complex.conj_I,neg_neg]
    rw [score_branches hN hh]
    simp [branch,e]
  · exact GapProfiles.pattern_norm hN (critical_choice hg) ⟨hs,e,hv⟩ a b d

lemma profile_squared (hN : Even N) (hz : ‖z‖ = 1) (hg : Signed N σ g)
    (hf : Profile N a g z v s ∨ Profile N a g (conj z) (conj v) (conj s)) (b d : ℝ) :
    score N a b d z v s ^ 2 = (axis N a b g - d)^2 + gain N a b ^2 := by
  have he : score N a b d z v s = ‖branch a b d (π/2+(θ N-g)) (θ N)‖ := by
    rcases hf with hf | hf
    · exact profile_norm hN hz hg hf b d
    · rw [← score_conj]
      exact profile_norm hN (by rwa [Complex.norm_conj]) hg hf b d
  have e := rotated a b d (π/2+(θ N-g)) (θ N) 0
  rw [sub_zero,add_zero,neg_zero,cis_zero,mul_one,show π/2+(θ N-g)-θ N = π/2-g by ring] at e
  rw [he, ← mul_one ‖_‖, ← cis_norm (θ N), ← norm_mul,e,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.ofReal_re,Complex.ofReal_im,
    cis_im,cis_re,cos_neg,sin_neg,cos_pi_div_two_sub,sin_pi_div_two_sub,
    GapProfiles.choice_cos (critical_choice hg)]
  unfold axis gain
  ring

lemma support_axis (hg : Signed N σ g) (a b d : ℝ) :
    support N a b d σ = gain N a b*cos σ - (axis N a b g-d)*sin σ := by
  unfold support gain axis
  rcases hg with e|⟨e,_,_⟩
  · rw [e,sin_sub,cos_sub]
    ring
  · simp [e]

lemma projection_test {X Y ρ : ℝ} (hs : 0 < cos σ) (hρ : 0 ≤ ρ) (h : ρ^2 = X^2+Y^2) :
    ρ = Y*cos σ - X*sin σ ↔ 0 ≤ Y ∧ X = -Y*tan σ := by
  have he : ρ^2 - (Y*cos σ - X*sin σ)^2 = (X*cos σ + Y*sin σ)^2 := by
    rw [h]
    linear_combination -(X^2+Y^2) * sin_sq_add_cos_sq σ
  have hi : X = -Y*tan σ ↔ X*cos σ + Y*sin σ = 0 := by
    rw [tan_eq_sin_div_cos, ← mul_div_assoc,eq_div_iff hs.ne']
    constructor <;> intro hj <;> linarith
  have hj : X*cos σ + Y*sin σ = 0 →
      (Y*cos σ - X*sin σ)*cos σ = Y := by
    intro h₀
    linear_combination Y * sin_sq_add_cos_sq σ - sin σ * h₀
  rw [hi]
  constructor
  · intro e
    have h₀ : X*cos σ + Y*sin σ = 0 := by
      rw [← e,sub_self] at he
      exact sq_eq_zero_iff.mp he.symm
    have hl := hj h₀
    rw [← e] at hl
    exact ⟨hl ▸ mul_nonneg hρ hs.le,h₀⟩
  · rintro ⟨hy,h₀⟩
    rw [h₀] at he
    have hl : 0 ≤ Y*cos σ - X*sin σ := nonneg_of_mul_nonneg_left ((hj h₀).symm ▸ hy) hs
    exact (sq_eq_sq₀ hρ hl).mp (by linarith)

theorem equality_all (hN : Even N) (hn : 0 < N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hr : 0 ≤ s.re) :
    score N a b d z v s = support N a b d σ ↔
      (a = 0 ∧ b = 0 ∧ d = 0) ∨
      (0 < b ∧ 0 ≤ gain N a b ∧ ∃ g, Signed N σ g ∧
        (Profile N a g z v s ∨ Profile N a g (conj z) (conj v) (conj s)) ∧
        d = axis N a b g + gain N a b * tan σ) := by
  have hcos : 0 < cos σ :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [θ_small hN hn,pi_pos]⟩
  have ht : ∀ g, Signed N σ g →
      (Profile N a g z v s ∨ Profile N a g (conj z) (conj v) (conj s)) →
      (score N a b d z v s = support N a b d σ ↔
        0 ≤ gain N a b ∧ d = axis N a b g + gain N a b * tan σ) := by
    intro g hg hf
    rw [support_axis hg,projection_test hcos (GapProfiles.score_nonneg _ _ _ _ _ _ _)
      (profile_squared hN hz hg hf b d)]
    constructor <;> rintro ⟨hy,hx⟩ <;> exact ⟨hy,by linarith⟩
  constructor
  · intro he
    rcases hb.eq_or_lt with e|hb'
    · obtain ⟨hw,_⟩ := mass_implies_slope hN hn hb ha hσ hs
        (necessary_mass hN hn hb hd hz hv ha hσ hs he.le)
      have e₁ : a = 0 := by linarith
      refine Or.inl ⟨e₁,e.symm,?_⟩
      have h₁ := upper_support hN hn ha hb hd hw hσ hs
      rw [← he] at h₁
      have h₂ : ‖(a:ℂ)+b*z+d*v‖ ≤ score N a b d z v s := le_max_left _ _
      have eq : ‖(a:ℂ)+b*z+d*v‖ = d := by
        simp [e₁,← e,hv,abs_of_nonneg hd]
      linarith
    obtain ⟨g,hg,hf⟩ := profile_necessary hN hn ha hb' hd hσ hs hz hv hc hr he.le
    obtain ⟨hy,hx⟩ := (ht g hg hf).mp he
    exact Or.inr ⟨hb',hy,g,hg,hf,hx⟩
  · rintro (⟨rfl,rfl,rfl⟩|⟨_,hy,g,hg,hf,hx⟩)
    · simp [score,support]
    · exact (ht g hg hf).mpr ⟨hy,hx⟩

theorem strict_below (hN : Even N) (hn : 0 < N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (h : b < cutoff N * a)
    (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hr : 0 ≤ s.re) :
    support N a b d σ < score N a b d z v s := by
  apply (global_support hN hn ha hb hd hσ hs hz hv hc hr).lt_of_ne
  intro e
  rcases (equality_all hN hn ha hb hd hσ hs hz hv hc hr).mp e.symm with ⟨f,_,_⟩ | ⟨_,hg,_⟩
  · rw [f,mul_zero] at h
    exact h.not_ge hb
  · have he := mul_lt_mul_of_pos_right h (sin_posθ N)
    rw [mul_right_comm (cutoff N),cutoff,div_mul_cancel₀ _ (sin_posθ N).ne'] at he
    unfold gain at hg
    linarith

end ExactResults.GlobalSupport
