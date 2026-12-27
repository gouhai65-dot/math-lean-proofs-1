module

public import ExactResults.PowerEnvelope

/-!
# Arbitrarily large dyadic samples from good approximations

Use a denominator at least 64 and take the largest power of two no
greater than a quarter of the inverse error. The chosen fraction will
be the nearest one and the time will be at least eight denominators.
-/

@[expose] public section

namespace ExactResults.ResonantScales

open Real Finset Filter DivisorBlocks BlockBound ApproximationOrder PowerEnvelope

noncomputable section

variable {α a b K t : ℝ} {q l : ℕ}

lemma power_min (hb : 0 < b) (hu : b ≤ 1/2) (hq : 64 ≤ q) :
    64*(q:ℝ) ≤ (q:ℝ)^(1/b) := by
  have hd : (64:ℝ) ≤ q := by exact_mod_cast hq
  calc
    _ ≤ (q:ℝ)^((2:ℝ)) := by rw [Real.rpow_two]; nlinarith
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by rw [le_div_iff₀ hb]; linarith)

lemma pick_dyadic (ht : 0 < t) (hu : t ≤ 1/4) :
    ∃ l : ℕ, 1/8 ≤ dy l*t ∧ dy l*t ≤ 1/4 := by
  have he : 1 ≤ 1/(4*t) := by rw [le_div_iff₀ (by positivity)]; linarith
  obtain ⟨l,h₁,h₂⟩ := exists_nat_pow_near he (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ (by positivity)] at h₁
  rw [div_lt_iff₀ (by positivity),pow_succ] at h₂
  refine ⟨l,?_⟩
  rw [dy_eq]
  constructor <;> linarith

lemma good_scale (hα : Irrational α) (hb : 0 < b) (hu : b ≤ 1/2) (hq : 64 ≤ q)
    {p : ℤ} (he : |α-(p:ℝ)/q| < (q:ℝ)^(-(1/b))) :
    ∃ l : ℕ, 8*q ≤ 2^l ∧ (q:ℝ) ≤ 8*dy l^b ∧
      1/8 ≤ dy l*gap α q ∧ dy l*gap α q ≤ 1/4 := by
  have hp : 0 < q := by omega
  have hd : (64:ℝ) ≤ q := by exact_mod_cast hq
  have ht := power_min hb hu hq
  rw [Real.rpow_neg (by positivity),←one_div,lt_div_iff₀ (by positivity)] at he
  have hm := (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_lt he
  have hg : gap α q=|α-(p:ℝ)/q| := by
    rw [gap,nearest_of_close (p:=p) hp (by linarith)]
    push_cast
    rfl
  rw [←hg] at he hm
  have hd' := gap_pos hα q
  have ht' : gap α q ≤ 1/4 := by nlinarith
  obtain ⟨l,h₁,h₂⟩ := pick_dyadic hd' ht'
  have hl : (q:ℝ)^(1/b) ≤ 8*dy l := by
    apply le_of_mul_le_mul_left _ hd'
    linarith
  have hN : 8*q ≤ 2^l := by
    have : 8*(q:ℝ) ≤ ((2^l:ℕ):ℝ) := by change 8*(q:ℝ) ≤ dy l; linarith
    exact_mod_cast this
  refine ⟨l,hN,?_,h₁,h₂⟩
  have hy := Real.rpow_le_rpow (by positivity) hl hb.le
  rw [one_div,Real.rpow_inv_rpow (by positivity) hb.ne',Real.mul_rpow
    (by norm_num) (dy_pos l).le] at hy
  have hw : (8:ℝ)^b ≤ 8 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 8) (show b ≤ 1 by linarith)
  exact hy.trans (mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (dy_pos l).le _))

theorem frequent_bound (hα : Irrational α) (hK : admissible α a K)
    (hb : rho α < b) (hu : b ≤ 1/2) :
    ∃ᶠ l : ℕ in atTop, dy l^rate b/262144 ≤ |sample α l| +
      480*gain (K*16^gamma a)*((l:ℝ)+1)^3*dy l^loss a b := by
  rw [frequently_atTop]
  intro L
  obtain ⟨q,hp,hq,p,he⟩ := below_order hα hb (max 64 (2^L))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hq
  obtain ⟨l,hn,hq',hl,ht⟩ := good_scale hα ((rho_range hα).1.trans_lt hb) hu h₁ he
  refine ⟨l,?_,competing_bound hα hK hp hn hq' hl ht⟩
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (by omega)

end

end ExactResults.ResonantScales
