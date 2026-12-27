module

public import ExactResults.SharpGap

/-!
# Sharp sampling for two values of a trigonometric trinomial

The admissible phases are fixed before sampling at x and N x. An integer
frequency pair realizing the optimum may depend on N. We also prove the
strict comparison of the two neighboring odd orders by equality rigidity.
-/

@[expose] public section

namespace ExactResults.Trinomial

open Real ComplexConjugate PhaseResidues RotationFrame Balance PhaseChoice GapProfiles
open SharpGap Resonance BranchComparison Sector

variable {N : ℕ} {a b d R x : ℝ} {z v s c : ℂ}

lemma lower_impossible (hn : 0 < N) (ho : Odd (N-1))
    (hz : z^(N-1) = 1) (hv : (v^(N-1)).re = 0)
    (hf : Frame N z v s x (θ N) (θ N)) : False := by
  have hN' : ((N-1:ℕ) : ℝ) = (N:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hp : 0 ≤ (↑(N-1:ℕ):ℝ) * θ N := mul_nonneg (Nat.cast_nonneg _) (θ_pos _).le
  have hl : (↑(N-1:ℕ):ℝ) * θ N < π/2 := by
    rw [hN']
    linarith [θ_prod N,θ_pos N]
  rw [hf.2.1, mul_pow, ho.neg_pow,hz,neg_one_mul,Complex.neg_re,← cis_mul,
    cis_re, mul_neg, cos_neg] at hv
  have ff := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hl⟩
  linarith

/-- The other odd order has strictly smaller threshold, including N = 2. -/
theorem strict_peak (hN : Even N) (hn : 0 < N) :
    threshold (N-1) < threshold (N+1) := by
  have hp := two_le_cutoff hN hn
  rw [← cutoff_eq]
  by_cases h₂ : N = 2
  · subst N
    change threshold 1 < _
    rw [first_threshold]
    linarith
  obtain ⟨ho,_,_,_⟩ := odd_neighbours hN hn
  have hL : 3 ≤ N-1 := by have := Nat.even_iff.mp hN; omega
  obtain ⟨hr,u,w,y,hu,hw,hy,hw',hy',h₁⟩ := attain_fibre hL ho
  have h₂' := (Recurrence.two_fibres hn hr hu Complex.norm_I hw hy h₁).mpr (Or.inl ⟨hw',hy'⟩)
  have hh : threshold (N-1) ≤ cutoff N :=
    (le_max_left _ _ : threshold (N-1) ≤ peak N).trans_eq (peak_eq hN hn)
  apply hh.lt_of_ne
  intro he
  rw [he] at h₁ h₂'
  have h₃ : score N 1 (cutoff N) u w y Complex.I ≤ support N 1 (cutoff N) u 0 := by
    have he' := excess_zero N
    unfold excess at he'
    simp only [support,score,Complex.ofReal_one,h₁,h₂',norm_zero,max_self,sub_zero,
      sin_zero,mul_zero,add_zero,one_mul]
    exact he'.symm.le
  obtain ⟨_,x,hf,_⟩ := rigidity hN hn (by norm_num : (0:ℝ) ≤ 1)
    (by linarith : 0 < cutoff N) hu.le (by linarith) (σ := 0) le_rfl (by linarith [θ_pos N])
    hw hy Complex.norm_I (by simp) h₃
  rcases hf with hf | hf
  · exact lower_impossible hn ho hw' (by rw [hy', Complex.I_re]) hf
  · exact lower_impossible hn ho (by rw [← map_pow, hw',map_one])
      (by rw [← map_pow, hy', Complex.conj_re,Complex.I_re]) hf

theorem doubling (hr : 2 ≤ R) :
    minimum 2 R = (R-2) / √((2+(2+√3)*R)^2+(R-2)^2) := by
  have hθ : θ 2 = π/6 := by unfold θ angle; norm_num
  have hγ : γ 2 = 0 := by norm_num [γ]
  have he : cutoff 2 = 2 := by norm_num [cutoff,hθ,hγ,sin_pi_div_six]
  rw [upper_formula (he.le.trans hr)]
  have hm : excess 2 R = (R-2)/2 := by
    rw [excess,hθ,hγ,sin_pi_div_six,cos_zero]
    ring
  have ht : spanT 2 R = (2+(2+√3)*R)/2 := by
    rw [spanT,base,hθ,hγ,cos_pi_div_six,sin_zero]
    ring
  rw [gap, hm, ht, show ((2+(2+√3)*R)/2)^2+((R-2)/2)^2 =
    ((2+(2+√3)*R)^2+(R-2)^2)/2^2 by ring, Real.sqrt_div (by positivity),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

noncomputable def trinomial (j l : ℕ) (c : ℂ) (a b d x : ℝ) : ℂ :=
  a + b*cis (j*x) + (d:ℂ)*(c * cis (l*x))

lemma sample_pair (j l : ℕ) (hc : Shift c) (hn : 0 < N) (a b d x : ℝ) :
    max ‖trinomial j l c a b d x‖ ‖trinomial j l c a b d (N*x)‖ =
      score N a b d (cis (j*x)) (c*cis (l*x)) (c^(N-1)) := by
  have e : c^(N-1) * c = c^N := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hh : c^(N-1) * trinomial j l c a b d (N*x) =
      c^(N-1) * ((a : ℂ) + b*cis (j*x)^N) + (d:ℂ)*(c*cis (l*x))^N := by
    unfold trinomial
    rw [mul_left_comm (j:ℝ) (N:ℝ), mul_left_comm (l:ℝ) (N:ℝ), cis_mul N, cis_mul N,
      mul_pow]
    linear_combination (d : ℂ)*(cis (l*x))^N * e
  unfold score
  rw [← hh,norm_mul (c^(N-1)),norm_pow,shift_norm hc,one_pow,one_mul]
  rfl

theorem sample_bound (hN : Even N) (hn : 0 < N) (hc : Shift c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hnorm : a+b+d = 1) (hab : R*a ≤ b)
    (j l : ℕ) (x : ℝ) :
    minimum N R ≤ max ‖trinomial j l c a b d x‖ ‖trinomial j l c a b d (N*x)‖ := by
  obtain ⟨he,hr⟩ := OptimalGap.shifted_powers hc (odd_neighbours hN hn).1
  rw [sample_pair j l hc hn]
  exact (exact_minimum hN hn R).2
    ⟨a,b,d,cis (j*x),c*cis (l*x),c^(N-1),ha,hb,hd,hnorm,hab,cis_norm _,
      by rw [norm_mul,shift_norm hc,cis_norm,one_mul],he,hr,rfl⟩

/-- Explicit compatible integer frequencies, including the phase of the
last coefficient, for the positive signed choice. -/
theorem frequencies (hN : Even N) (hn : 0 < N) :
    ∃ (j l : ℕ) (c : ℂ), 0 < j ∧ j < l ∧ Shift c ∧
      Pattern N (γ N) (cis (j*θ N)) (c*cis (l*θ N)) (c^(N-1)) := by
  have he := Nat.even_iff.mp hN
  have ho := (odd_neighbours hN hn).1
  have ht := θ_prod N
  by_cases h : (N+1)%4 = 1
  · refine ⟨N,4*N+2,-Complex.I,hn,by omega,Or.inr (Or.inr rfl),?_,?_,?_⟩
    · rw [ho.neg_pow, residue_three ho (by omega), neg_neg]
    · rw [← cis_quarter, ← cis_add, γ, ite_eq_left h]
      congr 1
      linarith
    · push_cast
      rw [← cis_quarter, neg_mul, neg_mul, ← cis_add, ← cis_add,
        show π/2 + (4*N+2:ℝ)*θ N = (N:ℝ)*θ N + -θ N + π + π by linarith,
        cis_add _ π,cis_add _ π,cis_half]
      ring
  · refine ⟨N+2,2*(N+1),Complex.I,by omega,by omega,Or.inr (Or.inl rfl),?_,?_,?_⟩
    · exact I_residue (by omega)
    · rw [← cis_quarter, ← cis_add, γ, ite_eq_right h]
      push_cast
      congr 1
      linarith
    · push_cast
      rw [neg_mul, ← cis_add,show (N+2:ℝ)*θ N + -θ N = π/2 by linarith,
        show 2*(N+1:ℝ)*θ N = π by linarith,cis_quarter,cis_half]
      ring

/-- At these frequencies the same sampling argument works for all R,
with weights chosen after R. -/
theorem sharp_sampling (hN : Even N) (hn : 0 < N) :
    ∃ (j l : ℕ) (c : ℂ), 0 < j ∧ j < l ∧ Shift c ∧
      ∀ r : ℝ, ∃ a b d : ℝ, 0 < a ∧ 0 < b ∧ 0 < d ∧ a+b+d = 1 ∧ r*a ≤ b ∧
        max ‖trinomial j l c a b d (θ N)‖ ‖trinomial j l c a b d (N*θ N)‖ = minimum N r := by
  obtain ⟨j,l,c,hj,hl,hc,hp⟩ := frequencies hN hn
  refine ⟨j,l,c,hj,hl,hc,fun r => ?_⟩
  let t := max r (cutoff N)
  have ht : cutoff N ≤ t := le_max_right _ _
  have hr : r ≤ t := le_max_left _ _
  have hg : Choice N t (γ N) := Or.inl rfl
  obtain ⟨a,d,_,_,ha,hb,hd,he,hf,_⟩ := witness hN hn ht hg
  refine ⟨a,t*a,d,ha,hb,hd,he,mul_le_mul_of_nonneg_right hr ha.le,?_⟩
  rw [sample_pair j l hc hn, (optimal_ratio hN hn ht hg (Or.inl hp) he).mpr hf]
  rcases le_total (cutoff N) r with h | h
  · rw [upper_formula h, show t = r by exact max_eq_left h]
  · rw [show t = cutoff N by exact max_eq_right h, at_threshold]
    simp [minimum,h]

end ExactResults.Trinomial
