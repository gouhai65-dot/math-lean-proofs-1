module

public import ExactResults.BlockBound

/-!
# Separating reduced fractions on each side

Record the dyadic band of the reduced denominator, the multiplicity,
a distance bin at the separation scale, and the side of the centre.
The combined code is injective on the positive denominators.
-/

@[expose] public section

namespace ExactResults.FractionBins

open Real Finset DivisorBlocks BlockBound

noncomputable section

variable {q k N l : ℕ} {α x y : ℝ}

lemma separation (r s : ℚ) (h : r ≠ s) :
    1 ≤ (r.den:ℝ)*s.den*|(r:ℝ)-(s:ℝ)| := by
  have hr := r.den_pos
  have hs := s.den_pos
  let z : ℤ := r.num*s.den-s.num*r.den
  have he : (z:ℝ)=(r.den:ℝ)*s.den*((r:ℝ)-(s:ℝ)) := by
    unfold z
    rw [Rat.cast_def r,Rat.cast_def s]
    push_cast
    field_simp
  have hz : z ≠ 0 := by
    have hh : (r:ℝ) ≠ (s:ℝ) := Rat.cast_injective.ne h
    have ht := mul_ne_zero (by positivity : (r.den:ℝ)*s.den ≠ 0) (sub_ne_zero.mpr hh)
    rw [←he] at ht
    exact_mod_cast ht
  have hl : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rwa [he,abs_mul,abs_of_pos (by positivity : 0 < (r.den:ℝ)*s.den)] at hl

def band (r : ℚ) := Nat.log 2 r.den
def scale (i : ℕ) := 4*((2:ℝ)^i)^2
def bin (α : ℝ) (r : ℚ) := ⌊scale (band r)*|α-(r:ℝ)|⌋₊
def side (α : ℝ) (r : ℚ) : ℕ := if (r:ℝ) ≤ α then 0 else 1

lemma scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity

lemma band_le (r : ℚ) : 2^band r ≤ r.den := Nat.pow_log_le_self _ r.den_pos.ne'

lemma band_lt (r : ℚ) : r.den < 2*2^band r := by
  have h := Nat.lt_pow_succ_log_self (show 1 < (2:ℕ) by decide) r.den
  rw [pow_succ,mul_comm] at h
  exact h

lemma scale_le (r : ℚ) : scale (band r) ≤ 4*(r.den:ℝ)^2 := by
  have h : (2:ℝ)^band r ≤ r.den := by exact_mod_cast band_le r
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) (by norm_num)

lemma scale_ge (r s : ℚ) (h : band r=band s) :
    (r.den:ℝ)*s.den ≤ scale (band r) := by
  have h₁ : (r.den:ℝ) ≤ 2*2^band r := by exact_mod_cast (band_lt r).le
  have h₂ : (s.den:ℝ) ≤ 2*2^band r := by rw [h]; exact_mod_cast (band_lt s).le
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
  unfold scale
  ring

lemma same_side (r s : ℚ) (h : side α r=side α s) :
    |(r:ℝ)-(s:ℝ)|=abs (|α-(r:ℝ)|-|α-(s:ℝ)|) := by
  unfold side at h
  split at h <;> split at h <;> try contradiction
  · rename_i hr hs
    rw [abs_of_nonneg (sub_nonneg.mpr hr),abs_of_nonneg (sub_nonneg.mpr hs),
      show α-(r:ℝ)-(α-(s:ℝ))=(s:ℝ)-(r:ℝ) by ring,abs_sub_comm]
  · rename_i hr hs
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hr)),
      abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hs))]
    congr 1
    ring

lemma bin_unique (r s : ℚ) (h₁ : band r=band s)
    (h₂ : bin α r=bin α s) (h₃ : side α r=side α s) : r=s := by
  have hp := scale_pos (band r)
  unfold bin at h₂
  rw [←h₁] at h₂
  have h₄ := Nat.floor_le (by positivity : 0 ≤ scale (band r)*|α-(r:ℝ)|)
  have h₅ := Nat.floor_le (by positivity : 0 ≤ scale (band r)*|α-(s:ℝ)|)
  have h₆ := Nat.lt_floor_add_one (scale (band r)*|α-(r:ℝ)|)
  have h₇ := Nat.lt_floor_add_one (scale (band r)*|α-(s:ℝ)|)
  rw [h₂] at h₄ h₆
  by_contra he
  have hu : 1 ≤ scale (band r)*|(r:ℝ)-(s:ℝ)| :=
    (separation r s he).trans (mul_le_mul_of_nonneg_right (scale_ge r s h₁) (abs_nonneg _))
  rw [same_side r s h₃,←abs_of_pos hp,←abs_mul, mul_sub] at hu
  exact (not_lt_of_ge hu) (abs_lt.mpr ⟨by linarith,by linarith⟩)

abbrev Code := ℕ × ℕ × ℕ × ℕ

def code (α : ℝ) (q : ℕ) : Code :=
  (band (nearest α q), copies α q-1, bin α (nearest α q), side α (nearest α q))

def box (l : ℕ) : Finset Code :=
  range (l+1) ×ˢ range (2^l) ×ˢ range (2^(2*l+3)) ×ˢ range 2

lemma code_unique (hq : 0 < q) (hk : 0 < k) (h : code α q=code α k) : q=k := by
  simp only [code,Prod.mk.injEq] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hr := bin_unique _ _ h₁ h₃ h₄
  have he : copies α q=copies α k := by
    have := copies_ge α hq
    have := copies_ge α hk
    omega
  exact (copies_eq α q).symm.trans (by rw [hr,he,copies_eq])

lemma bin_lt (α : ℝ) (hq : 0 < q) (hN : q ≤ 2^l) :
    bin α (nearest α q) < 2^(2*l+3) := by
  have hf := gap_le α hq
  have hd : ((nearest α q).den:ℝ) ≤ 2^l := by
    exact_mod_cast (den_le α hq).trans hN
  have hs := scale_pos (band (nearest α q))
  unfold bin
  rw [Nat.floor_lt (by positivity)]
  calc
    _ ≤ scale (band (nearest α q)) := mul_le_of_le_one_right hs.le hf
    _ ≤ _ := scale_le _
    _ ≤ 4*((2:ℝ)^l)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (by norm_num)
    _ < _ := by
      push_cast
      rw [pow_add,mul_comm 2 l,pow_mul]
      linarith [show 0 < ((2:ℝ)^l)^2 by positivity]

theorem code_mem (α : ℝ) (hq : 0 < q) (hN : q ≤ 2^l) : code α q ∈ box l := by
  simp only [code,box,mem_product,mem_range]
  refine ⟨?_,?_,bin_lt α hq hN,?_⟩
  · have ht := Nat.log_mono_right (b:=2) ((den_le α hq).trans hN)
    rw [Nat.log_pow (by decide)] at ht
    exact Nat.lt_succ_of_le ht
  · have ht := (copies_le α q).trans hN
    have := copies_ge α hq
    omega
  · unfold side
    split <;> decide

def harmonicTerm (i : ℕ) : ℝ := 1/((i:ℝ)+1)

def weight (z : Code) : ℝ := harmonicTerm z.2.1 * harmonicTerm z.2.2.1

lemma weight_pos (z : Code) : 0 < weight z := by
  unfold weight harmonicTerm
  positivity

lemma weight_block {a : ℝ} (hα : Irrational α) (hn : 0 < N) (hq : 0 < q)
    (ha : reduced α N q ≤ a) (ha1 : 1 ≤ a) :
    |block α N q| ≤ 60*gain a*weight (code α q) := by
  have hk : 1 ≤ copies α q := copies_ge α hq
  have hk' : 0 < (copies α q:ℝ) := by exact_mod_cast hk
  have he : ((copies α q-1:ℕ):ℝ)+1=copies α q := by rw [Nat.cast_sub hk]; push_cast; ring
  have hp := scale_pos (band (nearest α q))
  have hb : (bin α (nearest α q):ℝ) ≤ 4*((nearest α q).den:ℝ)^2*gap α q :=
    (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right (scale_le _) (abs_nonneg _))
  simp only [weight,code,harmonicTerm,he]
  rw [←mul_div_mul_comm,one_mul,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    ←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (show (bin α (nearest α q):ℝ)+1 ≤
    1+4*((nearest α q).den:ℝ)^2*gap α q by linarith) (by positivity)).trans
      (weighted_block hα hn hq ha ha1)

end

end ExactResults.FractionBins
