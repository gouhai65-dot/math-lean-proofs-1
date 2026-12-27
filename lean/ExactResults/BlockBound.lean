module

public import ExactResults.DivisorBlocks

/-!
# Two bounds on a divisor block

The size parameter is the reciprocal of the squared denominator times
the larger of the distance and the inverse observation time.
-/

@[expose] public section

namespace ExactResults.BlockBound

open Real Finset RieszBump StrideEstimate DivisorBlocks

noncomputable section

def gain (u : ℝ) := u*√u
def reach (N d : ℕ) (t : ℝ) := 1/((d:ℝ)^2*max (1/(N:ℝ)) t)
def gap (α : ℝ) (q : ℕ) := |α-(nearest α q:ℝ)|
def size (α : ℝ) (N q : ℕ) := reach N q (gap α q)

variable {N q : ℕ} {α a b : ℝ}

lemma gain_nonneg (ha : 0 ≤ a) : 0 ≤ gain a := mul_nonneg ha (sqrt_nonneg _)
lemma gain_pos (ha : 0 < a) : 0 < gain a := mul_pos ha (Real.sqrt_pos.2 ha)

lemma gain_mono (ha : 0 ≤ a) (hab : a ≤ b) : gain a ≤ gain b :=
  mul_le_mul hab (sqrt_le_sqrt hab) (sqrt_nonneg _) (ha.trans hab)

lemma gain_mul (ha : 0 ≤ a) (b : ℝ) : gain (a*b)=gain a*gain b := by
  rw [gain,gain,gain,Real.sqrt_mul ha]
  ring

lemma gain_div (ha : 0 ≤ a) (b : ℝ) : gain (a/b)=gain a/gain b := by
  rw [gain,gain,gain,Real.sqrt_div ha]
  ring

lemma gain_sq (ha : 0 ≤ a) : gain (a^2)=a^3 := by
  rw [gain,Real.sqrt_sq ha]
  ring

lemma reach_pos (hn : 0 < N) (hq : 0 < q) (t : ℝ) : 0 < reach N q t := by
  unfold reach
  have hm : 0 < max (1/(N:ℝ)) t := lt_max_of_lt_left (by positivity)
  positivity

lemma reach_time (hn : 0 < N) (hq : 0 < q) (t : ℝ) :
    reach N q t ≤ (N:ℝ)/q^2 := by
  calc
    _ ≤ 1/((q:ℝ)^2*(1/(N:ℝ))) := by
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    _ = _ := by field_simp

lemma reach_dist (hn : 0 < N) (hq : 0 < q) (t : ℝ) :
    reach N q t * (q:ℝ)^2 * t ≤ 1 := by
  have he : 0 < max (1/(N:ℝ)) t := lt_max_of_lt_left (by positivity)
  rw [reach]
  field_simp
  exact le_max_right _ _

lemma offset_abs (α : ℝ) (q : ℕ) : |offset α q|=(q:ℝ)*gap α q := by
  rw [offset,abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
  rfl

lemma block_time (α : ℝ) (hn : 0 < N) (hq : 0 < q) :
    |block α N q| ≤ gain ((N:ℝ)/q^2) := by
  rw [block,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)*q^2)]
  apply (div_le_div_of_nonneg_right (wave_trivial N q hq _) (by positivity : 0 ≤ (N:ℝ)*q^2)).trans_eq
  rw [gain_div (Nat.cast_nonneg _),gain_sq (Nat.cast_nonneg q),gain]
  field_simp

lemma edge_quot (N q h : ℕ) (hn : 0 < N) (hq : 0 < q) :
    8*h*edge N q h/((N:ℝ)*q^2)=8*√2*gain ((h:ℝ)/q) := by
  have he : √((q:ℝ)*(2*h))=q*√2*√((h:ℝ)/q) := by
    rw [show (q:ℝ)*(2*h)=(q:ℝ)^2*2*((h:ℝ)/q) by field_simp,
      Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  rw [edge,he,gain]
  field_simp

theorem block_bound (hα : Irrational α) (hn : 0 < N) (hq : 0 < q) :
    |block α N q| ≤ 12 * gain (size α N q) := by
  rcases le_total (gap α q) (1/(N:ℝ)) with h|h
  · have he : size α N q=(N:ℝ)/q^2 := by
      rw [size,reach,max_eq_left h]
      field_simp
    rw [he]
    exact (block_time α hn hq).trans (le_mul_of_one_le_left
      (gain_nonneg (by positivity)) (by norm_num))
  obtain ⟨s,hs,hw⟩ := wave_stride N q hq (abs_pos.mpr (offset_ne hα hq)) (offset_le α hq)
  have ht : 0 < gap α q := lt_of_lt_of_le (by positivity) h
  have hr : (s:ℝ)/q ≤ size α N q := by
    rw [offset_abs] at hs
    rw [size,reach,max_eq_right h]
    field_simp
    linarith
  rw [block,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)*q^2)]
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)*q^2)).trans
  rw [edge_quot N q s hn hq]
  have hb : 8*√(2:ℝ) ≤ 12 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  exact mul_le_mul hb (gain_mono (by positivity) hr) (gain_nonneg (by positivity)) (by norm_num)

def reduced (α : ℝ) (N q : ℕ) := reach N (nearest α q).den (gap α q)
def copies (α : ℝ) (q : ℕ) := q/(nearest α q).den

lemma den_le (α : ℝ) (hq : 0 < q) : (nearest α q).den ≤ q :=
  Nat.le_of_dvd hq (den_dvd α q)

lemma copies_eq (α : ℝ) (q : ℕ) : (nearest α q).den * copies α q=q :=
  Nat.mul_div_cancel' (den_dvd α q)

lemma copies_ge (α : ℝ) (hq : 0 < q) : 1 ≤ copies α q :=
  (Nat.le_div_iff_mul_le (nearest α q).den_pos).mpr (by rw [one_mul];exact den_le α hq)

lemma copies_le (α : ℝ) (q : ℕ) : copies α q ≤ q := Nat.div_le_self _ _

lemma gap_le (α : ℝ) (hq : 0 < q) : gap α q ≤ 1 := by
  have hv := offset_le α hq
  rw [offset_abs] at hv
  have hf : 0 ≤ gap α q := abs_nonneg _
  have hl : (1:ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

lemma size_eq (α : ℝ) (hn : 0 < N) (hq : 0 < q) :
    size α N q = reduced α N q/(copies α q:ℝ)^2 := by
  have he : ((nearest α q).den:ℝ) * copies α q=(q:ℝ) := by exact_mod_cast copies_eq α q
  have hk : 0 < copies α q := copies_ge α hq
  have hd := (nearest α q).den_pos
  have hh : 0 < max (1/(N:ℝ)) (gap α q) := lt_max_of_lt_left (by positivity)
  unfold size reduced reach
  field_simp
  nlinarith [congrArg (fun x : ℝ => x^2) he]

lemma gain_size (α : ℝ) (hn : 0 < N) (hq : 0 < q) :
    gain (size α N q) = gain (reduced α N q)/(copies α q:ℝ)^3 := by
  have hr : 0 < reduced α N q := reach_pos hn (nearest α q).den_pos _
  rw [size_eq α hn hq,gain_div hr.le,gain_sq (by positivity)]

lemma weighted_block (hα : Irrational α) (hn : 0 < N) (hq : 0 < q)
    (ha : reduced α N q ≤ a) (ha1 : 1 ≤ a) :
    |block α N q| * copies α q * (1+4*((nearest α q).den:ℝ)^2*gap α q) ≤ 60*gain a := by
  have hb := block_bound hα hn hq
  have hr : 0 < reduced α N q := reach_pos hn (nearest α q).den_pos _
  have hp : 0 ≤ gap α q := abs_nonneg _
  have hk : (1:ℝ) ≤ copies α q := by exact_mod_cast copies_ge α hq
  have hs : 0 < (copies α q:ℝ) := by linarith
  have he : |block α N q| * copies α q ≤ 12 * gain (reduced α N q) := by
    rw [gain_size α hn hq] at hb
    refine (mul_le_mul_of_nonneg_right hb hs.le).trans ?_
    have hu := gain_pos hr
    field_simp
    nlinarith
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1+
    4*((nearest α q).den:ℝ)^2*gap α q)).trans ?_
  have ht : reduced α N q * ((nearest α q).den:ℝ)^2*gap α q ≤ 1 :=
    reach_dist hn (nearest α q).den_pos _
  have hu := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (reduced α N q))
  have hh := gain_mono hr.le ha
  have hi := Real.sqrt_le_sqrt ha
  have hv := mul_le_mul_of_nonneg_right ha1 (Real.sqrt_nonneg a)
  unfold gain at *
  linarith

end

end ExactResults.BlockBound
