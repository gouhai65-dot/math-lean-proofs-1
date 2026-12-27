module

public import ExactResults.RieszBump

/-!
# A finite sine sum at a nonintegral frequency

Multiplication by a squared geometric difference controls the oscillatory
sum. An integer stride can always be chosen to put the phase in a half-circle
on which the real part is nonpositive.
-/

@[expose] public section

namespace ExactResults.StrideEstimate

open Real Finset RieszBump

noncomputable section

def poly (N q : ℕ) (z : ℂ) := ∑ m ∈ range (N+1), (f N q m:ℂ)*z^m
def phase (x : ℝ) := Complex.exp (↑(2*π*x)*Complex.I)
def wave (N q : ℕ) (x : ℝ) := ∑ m ∈ range (N+1), f N q m * sin (2*π*x*m)

lemma poly_long (N q : ℕ) (hq : 0 < q) (z : ℂ) (k : ℕ) :
    ∑ m ∈ range (N+1+k), (f N q m:ℂ)*z^m = poly N q z := by
  rw [sum_range_add,poly]
  have hz : ∑ m ∈ range k, (f N q (N+1+m):ℂ)*z^(N+1+m) = 0 := by
    apply sum_eq_zero
    intro m _
    rw [f_end hq (by omega : N ≤ N+1+m),Complex.ofReal_zero,zero_mul]
  rw [hz,add_zero]

lemma shifted (N q : ℕ) (hq : 0 < q) (z : ℂ) (k b : ℕ) (hb : b ≤ k) :
    ∑ m ∈ range (N+1+k), (f N q (m-b):ℂ)*z^m = z^b*poly N q z := by
  rw [show N+1+k=b+(N+1+(k-b)) by omega,sum_range_add]
  have hz : ∑ m ∈ range b, (f N q (m-b):ℂ)*z^m=0 := by
    apply sum_eq_zero
    intro m hm
    rw [Nat.sub_eq_zero_of_le (mem_range.mp hm).le,f_zero,Complex.ofReal_zero,zero_mul]
  rw [hz,zero_add,←poly_long N q hq z (k-b),mul_sum]
  apply sum_congr rfl
  intro m _
  rw [Nat.add_sub_cancel_left,pow_add]
  ring

lemma second (N q h : ℕ) (hq : 0 < q) (z : ℂ) :
    ∑ m ∈ range (N+1+2*h), (diff N q h m:ℂ)*z^m = (1-z^h)^2*poly N q z := by
  simp only [diff,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_ofNat,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [poly_long N q hq,shifted N q hq z _ h (by omega),
    shifted N q hq z _ (2*h) le_rfl,mul_comm 2 h,pow_mul]
  ring

lemma zero_sum (N q h : ℕ) (hq : 0 < q) :
    ∑ m ∈ range (N+1+2*h), diff N q h m=0 := by
  have he := second N q h hq 1
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_zero,one_pow,mul_one,sub_self,
    zero_pow (by decide : 2≠0),zero_mul] using he

theorem poly_bound (N q h : ℕ) (hq : 0 < q) (z : ℂ) (hz : ‖z‖=1)
    (hsep : 1 ≤ ‖1-z^h‖) : ‖poly N q z‖ ≤ 8*h*edge N q h := by
  have h₀ := variation hq _ (zero_sum N q h hq)
  calc
    _ ≤ ‖(1-z^h)^2*poly N q z‖ := by
      rw [norm_mul,norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hsep)
    _ = _ := congrArg norm (second N q h hq z).symm
    _ ≤ _ := by
      have hb := norm_sum_le (range (N+1+2*h)) (fun m => (diff N q h m:ℂ)*z^m)
      simp only [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs] at hb
      exact hb.trans h₀

lemma phase_pow (x : ℝ) (h : ℕ) :
    phase x ^ h = Complex.exp (↑(2*π*x*h:ℝ)*Complex.I) := by
  rw [phase,←Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

lemma phase_re (x : ℝ) (h : ℕ) : (phase x ^ h).re = cos (2*π*x*h) := by
  rw [phase_pow,Complex.exp_re]
  simp

lemma phase_im (x : ℝ) (h : ℕ) : (phase x ^ h).im = sin (2*π*x*h) := by
  rw [phase_pow,Complex.exp_im]
  simp

lemma wave_eq (N q : ℕ) (x : ℝ) : wave N q x = (poly N q (phase x)).im := by
  rw [poly,wave,Complex.im_sum]
  apply sum_congr rfl
  intro m _
  simp [Complex.mul_im,phase_im]

lemma stride {x : ℝ} (hp : 0 < |x|) (hx : |x| ≤ 1/2) :
    ∃ h : ℕ, (h:ℝ)*|x| ≤ 1 ∧ 1 ≤ ‖1-phase x^h‖ := by
  let h := ⌈1/(4*|x|)⌉₊
  have hu : 1/(4*|x|) ≤ (h:ℝ) := Nat.le_ceil _
  have hl : (h:ℝ) < 1/(4*|x|)+1 := Nat.ceil_lt_add_one (by positivity)
  have h₁ : 1/4 ≤ (h:ℝ)*|x| := by
    rw [div_le_iff₀ (by positivity)] at hu
    linarith
  have h₂ : (h:ℝ)*|x| ≤ 3/4 := by
    have he := (lt_div_iff₀ (by positivity : 0 < 4*|x|)).mp
      (show (h:ℝ)-1<1/(4*|x|) by linarith)
    linarith
  refine ⟨h,by linarith,?_⟩
  have hc : cos (2*π*x*h) ≤ 0 := by
    have ht : cos (2*π*x*h) = cos (2*π*|x| * h) := by
      rcases le_total 0 x with he|he
      · rw [abs_of_nonneg he]
      · rw [abs_of_nonpos he,mul_neg,neg_mul,Real.cos_neg]
    rw [ht]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · nlinarith [mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le]
    · nlinarith [mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le]
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re,Complex.one_re,phase_re]
  exact le_trans (by linarith : 1 ≤ 1-cos (2*π*x*h)) (le_abs_self _)

theorem wave_stride (N q : ℕ) (hq : 0 < q) {x : ℝ} (hp : 0 < |x|) (hx : |x| ≤ 1/2) :
    ∃ h : ℕ, (h:ℝ)*|x| ≤ 1 ∧ |wave N q x| ≤ 8*h*edge N q h := by
  obtain ⟨h,hh,hs⟩ := stride hp hx
  rw [wave_eq]
  exact ⟨h,hh,(Complex.abs_im_le_norm _).trans
    (poly_bound N q h hq (phase x) (Complex.norm_exp_ofReal_mul_I _) hs)⟩

lemma wave_abs (N q : ℕ) (x : ℝ) :
    |wave N q x| ≤ ∑ m ∈ range (N+1), f N q m := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro m _
  rw [abs_mul,abs_of_nonneg (f_ge N q m)]
  exact mul_le_of_le_one_right (f_ge N q m) (Real.abs_sin_le_one _)

theorem wave_trivial (N q : ℕ) (hq : 0 < q) (x : ℝ) :
    |wave N q x| ≤ (N:ℝ)/q*((N:ℝ)*√(N:ℝ)) := by
  let T := Icc 1 (N/q)
  have he := f_le N q
  have hb : ∑ m ∈ range (N+1), f N q m ≤
      ∑ m ∈ range (N+1), if m ∈ T then (N:ℝ)*√(N:ℝ) else 0 := by
    apply sum_le_sum
    intro m _
    split
    · exact he m
    · rename_i h
      rcases Nat.eq_zero_or_pos m with hm|hm
      · simp [hm,f_zero]
      · have hh : N < q*m := lt_of_not_ge fun hq' => h
          (mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm])⟩)
        exact (f_cut hh.le).le
  apply ((wave_abs N q x).trans hb).trans
  apply (strip_bound _ T (by positivity : 0 ≤ (N:ℝ)*√(N:ℝ))).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show T.card = N/q by unfold T;rw [Nat.card_Icc,Nat.add_sub_cancel],le_div_iff₀ (by positivity)]
  exact_mod_cast (show N/q*q ≤ N by rw [mul_comm];exact Nat.mul_div_le N q)

end

end ExactResults.StrideEstimate
