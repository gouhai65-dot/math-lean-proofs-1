module

public import ExactResults.Balance

/-!
# The two signed residuals at equality

The antipodal ambiguity occurs only at the critical ratio and with
power divisible by four. Here we derive the necessity of the phase
configuration, before choosing the third weight.
-/

@[expose] public section

namespace ExactResults.PhaseChoice

open Real ComplexConjugate PhaseResidues BranchComparison RotationFrame Balance

variable {N : ℕ} {σ x g a b d R : ℝ} {z v s : ℂ}

def Choice (n : ℕ) (r g : ℝ) : Prop :=
  g = γ n ∨ (r = cutoff n ∧ 4 ∣ n ∧ g = -γ n)

def Pattern (n : ℕ) (g : ℝ) (z v s : ℂ) : Prop :=
  s = Complex.I ∧ z = Complex.I * cis (θ n - g) ∧ v = -z * cis (-θ n)

lemma tilt_zero (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R)
    (hs : tilt N R = 0) : R = cutoff N := by
  by_contra! e
  have he : 0 < excess N R := by
    unfold excess
    exact sub_pos.mpr ((div_lt_iff₀ (sin_posθ N)).mp (lt_of_le_of_ne hr e.symm))
  have h : 0 < tilt N R := arctan_pos.mpr (div_pos he (span_pos hN hn hr))
  exact h.ne' hs

lemma prod_small (hN : Even N) (hn : 0 < N) (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2) :
    |(N+1:ℝ)*(σ-γ N)| ≤ π := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N+1:ℝ)), abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left (residue_range hN hn hσ hs).2
    (by positivity : 0 ≤ (N+1:ℝ)), θ_prod N]

lemma common_sign {r t u : ℝ} (hn : 0 < N) (hr : |r| = |u|) (ht : |t| = |u|)
    (hu : |(N+1:ℝ)*u| ≤ π) (hj : cis ((N:ℝ)*r+t) = cis ((N+1:ℝ)*u)) :
    r = u ∨ (r = -u ∧ |(N+1:ℝ)*u| = π) := by
  have h₀ : (1:ℝ) ≤ N := by exact_mod_cast hn
  rcases abs_eq_abs.mp hr with h | h
  · exact Or.inl h
  by_cases he : u = 0
  · exact Or.inl (by linarith)
  right
  refine ⟨h,?_⟩
  subst r
  rcases abs_eq_abs.mp ht with ht | ht
  · rw [ht, show (N:ℝ) * -u + u = -(((N:ℝ)-1)*u) by ring] at hj
    have he' := shortest hu hj.symm
    rw [abs_neg, abs_mul,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (N+1:ℝ)),
      abs_of_nonneg (by linarith : 0 ≤ (N:ℝ)-1)] at he'
    linarith [abs_pos.mpr he]
  · rw [ht,show (N:ℝ)* -u + -u = -((N+1:ℝ)*u) by ring] at hj
    have hi := congrArg Complex.im hj
    rw [cis_im,cis_im,sin_neg] at hi
    apply le_antisymm hu
    by_contra! h
    have hz := (sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp h).1 (abs_lt.mp h).2).mp (by linarith)
    exact (mul_ne_zero (by linarith : (N+1:ℝ) ≠ 0) he) hz

lemma sign_of_residual (hN : Even N) (hn : 0 < N)
    (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2)
    (h₁ : rad (delta x (θ N) σ) = |γ N - σ|)
    (h₂ : rad (delta (-((N:ℝ)*x)) (θ N) σ) = |γ N - σ|) :
    rep (delta x (θ N) σ) = σ-γ N ∨
    (rep (delta x (θ N) σ) = γ N ∧ σ = 0 ∧ 4 ∣ N) := by
  have ht := θ_pos N
  have hj := joint hN x (θ N) (θ N) σ
  rw [show (N:ℝ)*θ N+θ N-π/2 = 0 by linarith [θ_prod N], add_zero] at hj
  rw [abs_sub_comm (γ N)] at h₁ h₂
  rcases common_sign hn h₁ h₂ (prod_small hN hn hσ hs) hj with h | ⟨h,h'⟩
  · exact Or.inl h
  right
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N+1:ℝ))] at h'
  have he : |σ-γ N| = 2*θ N :=
    mul_left_cancel₀ (by positivity : (N+1:ℝ) ≠ 0) (by linarith [θ_prod N])
  obtain ⟨hg,hg',_⟩ := γ_range hN hn
  rw [abs_of_nonpos (by by_contra! h; rw [abs_of_pos h] at he; linarith : σ-γ N ≤ 0)] at he
  refine ⟨by linarith,by linarith,?_⟩
  unfold γ at he
  split at he
  · omega
  · linarith

lemma shifted_phase (hf : Frame N z v s x (θ N) (θ N))
    (he : rep (delta x (θ N) σ) = σ-g) : Pattern N g z v s := by
  obtain ⟨hz,hv,hs⟩ := hf
  refine ⟨?_,?_,hv⟩
  · rw [hs, show (N:ℝ)*θ N + θ N = π/2 by linarith [θ_prod N],
      cis_neg,cis_quarter,Complex.conj_I,neg_neg]
  · have hi := rep_cis (delta x (θ N) σ)
    rw [he] at hi
    rw [hz, ← cis_quarter, ← cis_add]
    calc
      _ = cis (delta x (θ N) σ + (π/2 + θ N - σ)) := by unfold delta; congr 1; ring
      _ = _ := by rw [cis_add, ← hi, ← cis_add]; congr 1; ring

lemma equality_phases (hN : Even N) (hn : 0 < N) (hr : cutoff N ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hnorm : a+b+d = 1) (hab : R*a ≤ b)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (hc : ‖s‖ = 1) (hs : 0 ≤ s.re)
    (he : score N a b d z v s = gap N R) :
    b = R*a ∧ 0 < a ∧ ∃ g, Choice N R g ∧
      (Pattern N g z v s ∨ Pattern N g (conj z) (conj v) (conj s)) := by
  obtain ⟨hw,ha'⟩ := (optimal_bound hN hn hr ha hb hd hnorm hab hz hv hc hs).2 he
  have hb' : 0 < b := by
    rw [hw]
    exact mul_pos (by linarith [two_le_cutoff hN hn]) ha'
  obtain ⟨hσ,hσ',_⟩ := tilt_bounds hN hn hr
  have h₁ := (mul_le_mul_of_nonneg_right ((two_le_cutoff hN hn).trans hr) ha).trans hab
  have h₂ : score N a b d z v s ≤ support N a b d (tilt N R) := by
    rw [he,support_balance hN hn hr hnorm,hw,sub_self,zero_mul,add_zero]
  obtain ⟨_,x,hf,hg⟩ := rigidity hN hn ha hb' hd h₁ hσ hσ'.le hz hv hc hs h₂
  obtain ⟨h₃,h₄⟩ := hg ha'
  refine ⟨hw,ha',?_⟩
  rcases sign_of_residual hN hn hσ hσ'.le h₃ h₄ with e | ⟨e,h₀,h₅⟩
  · exact ⟨γ N, Or.inl rfl, hf.imp (fun f => shifted_phase f e) (fun f => shifted_phase f e)⟩
  · have hh : rep (delta x (θ N) (tilt N R)) = tilt N R - -γ N := by linarith
    exact ⟨-γ N, Or.inr ⟨tilt_zero hN hn hr h₀,h₅,rfl⟩,
      hf.imp (fun f => shifted_phase f hh) (fun f => shifted_phase f hh)⟩

end ExactResults.PhaseChoice
