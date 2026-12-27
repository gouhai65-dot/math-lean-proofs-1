module

public import ExactResults.ReflectedBump

/-!
# Rounding a negative resonance

For a time just short of one full turn replace the phase at a multiple of
q by the corresponding phase on the grid of length floor(N/q).
The error estimate is uniform, including progressions with only one term.
-/

@[expose] public section

namespace ExactResults.PhaseRounding

open Real Finset RieszBump StrideEstimate DivisorBlocks BlockBound ResonantBlock ReflectedBump

noncomputable section

def tol : ℝ := 1/16777216
def deviation (N q : ℕ) := 8*(tol+(q:ℝ)/N)
def ideal (N q : ℕ) := reflection N q (N/q) / ((N:ℝ)*q^2)

variable {N q m : ℕ} {t α : ℝ}

lemma tol_pos : 0 < tol := by norm_num [tol]
lemma deviation_nonneg (N q : ℕ) : 0 ≤ deviation N q := by unfold deviation tol; positivity

lemma rounding (hq : 0 < q) (hn : q ≤ N) (ht : 0 ≤ t)
    (hl : 1-tol ≤ (N:ℝ)*t) (hu : (N:ℝ)*t ≤ 1) :
    0 ≤ 1-((N/q:ℕ):ℝ)*q*t ∧ 1-((N/q:ℕ):ℝ)*q*t ≤ tol+(q:ℝ)/N := by
  have hN : 0 < N := by omega
  have he : ((N/q:ℕ):ℝ)*q ≤ N := by exact_mod_cast Nat.div_mul_le_self N q
  have hf : (N:ℝ) < ((N/q:ℕ):ℝ)*q+q := by exact_mod_cast Nat.lt_div_mul_add (a:=N) hq
  have hg : (q:ℝ)*t ≤ (q:ℝ)/N := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) q)]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right he ht],
    by linarith [mul_le_mul_of_nonneg_right hf.le ht]⟩

lemma tone_close (hq : 0 < q) (hn : q ≤ N) (ht : 0 ≤ t)
    (hl : 1-tol ≤ (N:ℝ)*t) (hu : (N:ℝ)*t ≤ 1) (hm : m ≤ N/q) :
    sin (2*π*((q:ℝ)*t)*m) ≤ tone (N/q) m + deviation N q := by
  let L := N/q
  have hL : 0 < L := Nat.div_pos hn hq
  have h₁ : (m:ℝ)/L ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact_mod_cast hm
  obtain ⟨h₂,h₃⟩ := rounding hq hn ht hl hu
  have hx : 0 ≤ 1-(L:ℝ)*q*t := h₂
  have he : 2*π*((m:ℝ)/L) - 2*π*((q:ℝ)*t)*m = 2*π*((m:ℝ)/L)*(1-(L:ℝ)*q*t) := by
    field_simp
  have hp : 2*π*((m:ℝ)/L) ≤ 8 := by
    linarith [Real.pi_le_four,mul_le_mul_of_nonneg_left h₁ pi_pos.le]
  have hw := Real.abs_sin_sub_sin_le (2*π*((m:ℝ)/L)) (2*π*((q:ℝ)*t)*m)
  rw [he,abs_of_nonneg (by positivity : 0 ≤ 2*π*((m:ℝ)/L)*(1-(L:ℝ)*q*t))] at hw
  have hs := hw.trans (mul_le_mul hp h₃ hx (by norm_num))
  change _ ≤ sin (2*π*((m:ℝ)/L)) + 8*(tol+(q:ℝ)/N)
  linarith [(abs_sub_le_iff.mp hs).2]

lemma wave_short (N : ℕ) (hq : 0 < q) (x : ℝ) :
    wave N q x = ∑ m ∈ range (N/q+1), f N q m * sin (2*π*x*m) := by
  symm
  apply sum_subset (range_mono (Nat.add_le_add_right (Nat.div_le_self N q) 1))
  intro m _ hm
  have hl : N/q < m := by rw [mem_range] at hm; omega
  have he := (Nat.div_lt_iff_lt_mul hq).mp hl
  rw [mul_comm] at he
  rw [f_cut he.le,zero_mul]

lemma wave_compare (hq : 0 < q) (hn : q ≤ N) (ht : 0 ≤ t)
    (hl : 1-tol ≤ (N:ℝ)*t) (hu : (N:ℝ)*t ≤ 1) :
    wave N q ((q:ℝ)*t) ≤ reflection N q (N/q) +
      (N:ℝ)/q*(gain (N:ℝ)*deviation N q) := by
  have hd := deviation_nonneg N q
  have hg := gain_nonneg (Nat.cast_nonneg N)
  have hf : ((N/q:ℕ):ℝ) ≤ (N:ℝ)/q := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N q
  rw [wave_short _ hq,reflection,sum_range_succ',sum_range_succ' (term N q (N/q))]
  simp only [term,f_zero,zero_mul,add_zero]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hf (mul_nonneg hg hd)))
  rw [show ((N/q:ℕ):ℝ)*(gain (N:ℝ)*deviation N q)=
      ∑ _m ∈ range (N/q), gain (N:ℝ)*deviation N q by rw [sum_const,card_range,nsmul_eq_mul],
    ←sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have hc := tone_close hq hn ht hl hu (Nat.succ_le_of_lt (mem_range.mp hm))
  apply (mul_le_mul_of_nonneg_left hc (f_ge N q (m+1))).trans
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (f_le N q _) hd)

lemma ideal_le (hq : 0 < q) (hn : q ≤ N) :
    ideal N q ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (reflection_le (Nat.div_pos hn hq) (Nat.mul_div_le _ _))
    (by positivity)

lemma ideal_lower (hq : 0 < q) (hn : 16*q ≤ N) :
    gain (N:ℝ)/(131072*(q:ℝ)^3) ≤ -ideal N q := by
  have hp : 0 < N := by omega
  rw [ideal,←neg_div,le_div_iff₀ (by positivity)]
  apply le_trans _ (reflection_lower hq hn)
  apply le_of_eq
  field_simp

lemma block_compare (hq : 0 < q) (hn : q ≤ N)
    (hl : 1-tol ≤ (N:ℝ)*gap α q) (hu : (N:ℝ)*gap α q ≤ 1) :
    signAt α (nearest α q)*block α N q ≤
      ideal N q + gain (N:ℝ)/(q:ℝ)^3*deviation N q := by
  have hp : 0 < N := by omega
  rw [sign_block,ideal]
  apply (div_le_div_of_nonneg_right (wave_compare hq hn (abs_nonneg _) hl hu)
    (by positivity : 0 ≤ (N:ℝ)*q^2)).trans_eq
  rw [add_div]
  congr 1
  field_simp

end

end ExactResults.PhaseRounding
