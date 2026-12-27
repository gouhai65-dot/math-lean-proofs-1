module

public import ExactResults.KernelIntegral
public import ExactResults.FractionCopies

/-!
# Reassembling the integral on one fraction

The normalized integral is the same for all numerators and denominators
representing this fraction. The combined error is summable in the
multiplicity, even for a moving phase.
-/

@[expose] public section

namespace ExactResults.IntegralCopies

open Real Finset DivisorBlocks BlockBound ResonantBlock PhaseRounding FractionCopies KernelIntegral

noncomputable section

variable {α s C : ℝ} {r : ℚ} {N q h : ℕ}

lemma member_den (hq : 0 < q) (hc : 1 ≤ C) (hn : 76*C^2*q ≤ (N:ℝ))
    (hu : (N:ℝ)*gap α q ≤ C) :
    (nearest α q).den ∈ family α N (nearest α q) := by
  let r := nearest α q
  have hr := r.den_pos
  have hh : r.den ≤ q := den_le α hq
  have hd : (r.den:ℝ) ≤ q := by exact_mod_cast hh
  have hk : 76*C*r.den ≤ (N:ℝ) := by
    apply le_trans _ hn
    exact mul_le_mul (by nlinarith) hd (by positivity) (by positivity)
  have hdef : r.den ≤ N := by
    have : (r.den:ℝ) ≤ N := (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 76*C)).trans hk
    exact_mod_cast this
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,hdef⟩,?_⟩
  have hf : 0 ≤ gap α q := abs_nonneg _
  have hg : (r.den:ℝ)*|α-(r.num:ℝ)/r.den| < 1/2 := by
    rw [←Rat.cast_def]
    change (r.den:ℝ)*gap α q < 1/2
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ C)
    linarith [mul_le_mul_of_nonneg_right hk hf]
  exact (nearest_of_close hr hg).trans (Rat.num_div_den _)

lemma block_one_sided (hs : |s|=1) (hc : 1 ≤ C) (hh : h ∈ family α N r)
    (hu : (N:ℝ)*|α-(r:ℝ)| ≤ C)
    (hm : 1/C ≤ s*signAt α r*transform ((N:ℝ)*|α-(r:ℝ)|)) :
    gain (N:ℝ)/(h:ℝ)^3*(1/C) ≤ s*block α N h + 19*C*√(N:ℝ)/(h:ℝ)^2 := by
  obtain ⟨hp,hn,hf,_⟩ := members hh
  have he := block_integral α hp hn
  rw [gap,hf] at he
  have hw := mul_le_mul_of_nonneg_left he (abs_nonneg (s*signAt α r))
  have hv : signAt α r ^ 2=1 := by rw [←sq_abs,sign_abs]; norm_num
  conv_rhs at hw => rw [abs_mul,hs,sign_abs,one_mul,one_mul]
  rw [←abs_mul,mul_sub,
    show s*signAt α r*(signAt α r*block α N h)=s*block α N h by
      rw [mul_assoc s,←mul_assoc (signAt α r),←pow_two,hv,one_mul]] at hw
  have hg := gain_nonneg (Nat.cast_nonneg N)
  have h₁ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ gain (N:ℝ)/(h:ℝ)^3)
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 3+16*((N:ℝ)*|α-(r:ℝ)|) ≤ 19*C by linarith) (sqrt_nonneg (N:ℝ)))
    (by positivity : 0 ≤ (h:ℝ)^2)
  linarith [(abs_le.mp hw).1]

lemma reciprocal_copy (hh : h ∈ family α N r) (x : ℝ) :
    x/(h:ℝ)^2=x/(r.den:ℝ)^2 * inverseSquare (copies α h) := by
  have he : (r.den:ℝ)*copies α h=h := by exact_mod_cast (members hh).2.2.2
  rw [inverseSquare,←he,mul_pow,div_mul_eq_div_div]
  ring

lemma integral_family (hs : |s|=1) (hc : 1 ≤ C) (hd : r.den ∈ family α N r)
    (hu : (N:ℝ)*|α-(r:ℝ)| ≤ C)
    (hm : 1/C ≤ s*signAt α r*transform ((N:ℝ)*|α-(r:ℝ)|)) :
    gain (N:ℝ)/(r.den:ℝ)^3*(1/C) ≤
      (∑ h ∈ family α N r, s*block α N h) + 38*C*√(N:ℝ)/(r.den:ℝ)^2 := by
  have hp : 0 < C := by linarith
  have hg := gain_nonneg (Nat.cast_nonneg N)
  have hw : (∑ h ∈ family α N r, 19*C*√(N:ℝ)/(h:ℝ)^2) ≤
      38*C*√(N:ℝ)/(r.den:ℝ)^2 := by
    calc
      _ = ∑ h ∈ family α N r, 19*C*√(N:ℝ)/(r.den:ℝ)^2 * inverseSquare (copies α h) :=
        sum_congr rfl fun _ hh => reciprocal_copy hh _
      _ ≤ 19*C*√(N:ℝ)/(r.den:ℝ)^2*2 := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_copies _ _ _) (by positivity)
      _ = _ := by ring
  apply le_trans _ (add_le_add le_rfl hw)
  rw [←sum_add_distrib]
  apply le_trans _ (sum_le_sum fun _ hh => block_one_sided hs hc hh hu hm)
  exact single_le_sum (f:=fun h : ℕ => gain (N:ℝ)/(h:ℝ)^3*(1/C))
    (fun _ _ => by positivity) hd

lemma cost_small (hc : 1 ≤ C) (hd : 0 < h) (hn : 76*C^2*h ≤ (N:ℝ)) :
    38*C*√(N:ℝ)/(h:ℝ)^2 ≤ gain (N:ℝ)/(h:ℝ)^3*(1/C)/2 := by
  have hp : 0 < C := by linarith
  unfold gain
  field_simp
  linarith [mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg N)]

theorem signed_family (hs : |s|=1) (hc : 1 ≤ C) (hq : 0 < q)
    (hn : 76*C^2*q ≤ (N:ℝ)) (hu : (N:ℝ)*gap α q ≤ C)
    (hm : 1/C ≤ s*signAt α (nearest α q)*transform ((N:ℝ)*gap α q)) :
    gain (N:ℝ)/(q:ℝ)^3*(1/C)/2 ≤
      ∑ h ∈ family α N (nearest α q), s*block α N h := by
  let r := nearest α q
  have hp : 0 < C := by linarith
  have hr := r.den_pos
  have h₁ : (r.den:ℝ) ≤ q := by exact_mod_cast den_le α hq
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 76*C^2)).trans hn
  have he := cost_small hc hr h₂
  have hw := integral_family hs hc (member_den hq hc hn hu) hu hm
  have hg := gain_nonneg (Nat.cast_nonneg N)
  have ht := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hg
    (by positivity) (pow_le_pow_left₀ (by positivity) h₁ 3)) (by positivity : 0 ≤ 1/C)
  unfold r at he ht
  linarith

end

end ExactResults.IntegralCopies
