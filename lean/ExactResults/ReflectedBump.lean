module

public import ExactResults.ResonantBlock

/-!
# Pairing the two ends of a sampled square-root weight

Reflection in the midpoint of an integer progression increases the weight
on the first half. The increase is uniform on a smaller interval.
-/

@[expose] public section

namespace ExactResults.ReflectedBump

open Real Finset RieszBump BlockBound ResonantBlock

noncomputable section

variable {N q m L : ℕ} {n x y : ℝ}

lemma bump_difference (hx : 0 ≤ x) (hxy : x ≤ y) (hn : x+y ≤ n) :
    (y-x)*x*y ≤ bump n y ^ 2 - bump n x ^ 2 := by
  have hy := hx.trans hxy
  rw [bump,bump,mul_pow,mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx hy))
    (sub_nonneg.mpr hn)
  linarith

lemma bump_order (hx : 0 ≤ x) (hxy : x ≤ y) (hn : x+y ≤ n) :
    bump n x ≤ bump n y := by
  apply (sq_le_sq₀ (bump_ge hx) (bump_ge (hx.trans hxy))).mp
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) hx) (hx.trans hxy)
  linarith [bump_difference hx hxy hn]

lemma bump_increase (hp : 0 < n) (hx : n/16 ≤ x) (hy : 3*n/8 ≤ y)
    (hd : n/4 ≤ y-x) (hn : x+y ≤ n) :
    gain n/1024 ≤ bump n y-bump n x := by
  have hx' : 0 ≤ x := by linarith
  have hy' : 0 ≤ y := by linarith
  have hl : x ≤ y := by linarith
  have hm := bump_difference hx' hl hn
  have hu : bump n x+bump n y ≤ 2*gain n := by
    have h₁ := bump_small hp.le hx' (Or.inl (show x ≤ n by linarith))
    have h₂ := bump_small hp.le hy' (Or.inl (show y ≤ n by linarith))
    unfold gain
    linarith
  have hg : (gain n)^2=n^3 := by rw [gain,mul_pow,Real.sq_sqrt hp.le]; ring
  have h₁ := mul_le_mul (mul_le_mul hd hx (by positivity) (by linarith))
    hy (by positivity) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (bump_order hx' hl hn))
  apply le_of_mul_le_mul_right _ (gain_pos hp)
  linarith [pow_pos hp 3]

def tone (L m : ℕ) : ℝ := sin (2*π*((m:ℝ)/L))
def term (N q L m : ℕ) := f N q m * tone L m
def pair (N q L m : ℕ) := -(term N q L m + term N q L (L-m))

lemma tone_flip (hl : 0 < L) (hm : m ≤ L) : tone L (L-m) = -tone L m := by
  rw [tone,tone,Nat.cast_sub hm,show 2*π*(((L:ℝ)-m)/L) = 2*π-2*π*((m:ℝ)/L)
    by field_simp,Real.sin_two_pi_sub]

lemma pair_eq (N q : ℕ) (hl : 0 < L) (hm : m ≤ L) :
    pair N q L m=(f N q (L-m)-f N q m)*tone L m := by
  rw [pair,term,term,tone_flip hl hm]
  ring

lemma pair_left (hl : 0 < L) (hn : q*L ≤ N) (hm : m ≤ L-m) :
    0 ≤ pair N q L m := by
  rw [pair_eq _ _ hl (by omega)]
  apply mul_nonneg
  · apply sub_nonneg.mpr
    apply bump_order (by positivity)
    · exact_mod_cast (Nat.mul_le_mul_left q hm)
    · have he : q*m + q*(L-m) ≤ N := by rwa [←Nat.mul_add,show m+(L-m)=L by omega]
      exact_mod_cast he
  · have he : 2*((m:ℝ)/L) ≤ 1 := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast (show 2*m ≤ L by omega)
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    linarith [mul_le_mul_of_nonneg_left he pi_pos.le]

lemma pair_ge (hl : 0 < L) (hn : q*L ≤ N) (hm : m ≤ L) :
    0 ≤ pair N q L m := by
  rcases le_total m (L-m) with h|h
  · exact pair_left hl hn h
  have hh := pair_left hl hn (show L-m ≤ L-(L-m) by omega)
  rwa [pair,show L-(L-m)=m by omega,add_comm] at hh

lemma pair_lower (hN : 0 < N) (hl : 0 < L) (hn : q*L ≤ N) (hr : N ≤ 2*(q*L))
    (hm : m ∈ Icc (L/8+1) (2*(L/8))) :
    gain (N:ℝ)/2048 ≤ pair N q L m := by
  obtain ⟨hp,h₁,h₂⟩ := middle_indices (N:=L) (by decide : 0 < 2) hm
  have hml := Nat.le_of_lt_succ (mem_range.mp hp)
  have h₃ : (q:ℝ)*L ≤ N := by exact_mod_cast hn
  have h₄ : (N:ℝ) ≤ 2*((q:ℝ)*L) := by exact_mod_cast hr
  norm_num at h₁ h₂
  have hk : 1/2 ≤ tone L m := by
    have hw : (m:ℝ)/L ≤ 1/4 := by rw [div_le_iff₀ (by positivity)]; linarith
    apply le_trans _ (sin_bound (by positivity) hw)
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  have he : gain (N:ℝ)/1024 ≤ f N q (L-m)-f N q m := by
    rw [f,f,Nat.cast_sub hml]
    have hw := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) q)
    have hv := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) q)
    apply bump_increase (by positivity) <;> linarith
  rw [pair_eq _ _ hl hml,show gain (N:ℝ)/2048=gain N/1024*(1/2) by ring]
  have hg := gain_pos (by positivity : 0 < (N:ℝ))
  exact mul_le_mul he hk (by norm_num) (by linarith)

def reflection (N q L : ℕ) := ∑ m ∈ range (L+1), term N q L m

lemma reflection_identity (N q L : ℕ) :
    ∑ m ∈ range (L+1), pair N q L m = -2*reflection N q L := by
  have hs := sum_range_reflect (term N q L) (L+1)
  rw [Nat.add_sub_cancel] at hs
  simp only [pair,sum_neg_distrib,sum_add_distrib,hs,reflection]
  ring

lemma reflection_le (hl : 0 < L) (hn : q*L ≤ N) : reflection N q L ≤ 0 := by
  have h : 0 ≤ ∑ m ∈ range (L+1), pair N q L m :=
    sum_nonneg fun _ hm => pair_ge hl hn (Nat.le_of_lt_succ (mem_range.mp hm))
  rw [reflection_identity] at h
  linarith

theorem reflection_lower (hq : 0 < q) (hn : 16*q ≤ N) :
    ((N:ℝ)/q)*gain (N:ℝ)/131072 ≤ -reflection N q (N/q) := by
  let L := N/q
  let s := Icc (L/8+1) (2*(L/8))
  have hc : s.card=L/8 := by unfold s; rw [Nat.card_Icc]; omega
  have hL : 16 ≤ L := (Nat.le_div_iff_mul_le hq).mpr hn
  have hl : 0 < L := by omega
  have hN : 0 < N := by omega
  have hr : N ≤ 2*(q*L) := by
    have ha : N < q*(L+1) := Nat.lt_mul_div_succ _ hq
    nlinarith
  have hw : (N:ℝ)/q ≤ 2*L := by
    have hr' : (N:ℝ) ≤ 2*((q:ℝ)*L) := by exact_mod_cast hr
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hu : (L:ℝ)/16 ≤ ((L/8:ℕ):ℝ) := by
    have h := middle_count (N:=L) (q:=2) (by decide) hL
    norm_num at h
    exact h
  have hg := gain_pos (by positivity : 0 < (N:ℝ))
  have hb : ((N:ℝ)/q)*gain (N:ℝ)/65536 ≤ -2*reflection N q L := by
    calc
      _ ≤ ∑ _m ∈ s, gain (N:ℝ)/2048 := by
        rw [sum_const,nsmul_eq_mul,hc]
        linarith [mul_le_mul_of_nonneg_right (show (N:ℝ)/q ≤ 32*((L/8:ℕ):ℝ) by linarith) hg.le]
      _ ≤ ∑ m ∈ s, pair N q L m :=
        sum_le_sum fun _ hm => pair_lower hN hl (Nat.mul_div_le _ _) hr hm
      _ ≤ ∑ m ∈ range (L+1), pair N q L m := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun _ hm => (middle_indices (N:=L) (by decide : 0 < 2) hm).1
        · exact fun _ hm _ => pair_ge hl (Nat.mul_div_le _ _) (Nat.le_of_lt_succ (mem_range.mp hm))
      _ = _ := reflection_identity _ _ _
  change _ ≤ -reflection N q L
  linarith

end

end ExactResults.ReflectedBump
