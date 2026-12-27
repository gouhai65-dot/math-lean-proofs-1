module

public import ExactResults.StrideEstimate
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Divisor blocks of the half-order Riesz sum

The sum is finite at every cutoff. Grouping by a divisor gives the weight
from RieszBump. Subtracting the nearest integral frequency costs no error.
-/

@[expose] public section

namespace ExactResults.DivisorBlocks

open Real Finset RieszBump StrideEstimate

noncomputable section

def sigma (n : ℕ) := ∑ q ∈ n.divisors, 1/(q:ℝ)^2

def S (α : ℝ) (N : ℕ) :=
  (∑ n ∈ Icc 1 N, (n:ℝ)*√(1-(n:ℝ)/N)*sigma n*sin (2*π*n*α)) / √(N:ℝ)

def summand (α : ℝ) (N n : ℕ) := bump N n * sin (2*π*n*α)
def nearest (α : ℝ) (q : ℕ) : ℚ := (round ((q:ℝ)*α):ℚ) / q
def offset (α : ℝ) (q : ℕ) := (q:ℝ)*(α-(nearest α q:ℝ))
def block (α : ℝ) (N q : ℕ) := wave N q (offset α q) / ((N:ℝ)*q^2)

variable {N q : ℕ} {α : ℝ}

lemma frac_cast (α : ℝ) (q : ℕ) : (nearest α q:ℝ) = (round ((q:ℝ)*α):ℝ) / q := by
  unfold nearest
  push_cast
  rfl

lemma offset_eq (α : ℝ) (hq : 0 < q) :
    offset α q=(q:ℝ)*α-(round ((q:ℝ)*α):ℝ) := by
  rw [offset,frac_cast]
  field_simp

lemma offset_le (α : ℝ) (hq : 0 < q) : |offset α q| ≤ 1/2 := by
  rw [offset_eq α hq]
  exact abs_sub_round _

lemma offset_ne (hα : Irrational α) (hq : 0 < q) : offset α q ≠ 0 :=
  mul_ne_zero (by positivity) (sub_ne_zero.mpr (hα.ne_rat _))

lemma sin_offset (α : ℝ) (hq : 0 < q) (m : ℕ) :
    sin (2*π*offset α q*m)=sin (2*π*((q*m:ℕ):ℝ)*α) := by
  rw [←Real.sin_add_int_mul_two_pi (2*π*offset α q*m) (round ((q:ℝ)*α)*m)]
  rw [offset_eq α hq]
  push_cast
  ring_nf

lemma wave_expand (α : ℝ) (N : ℕ) (hq : 0 < q) :
    wave N q (offset α q)=∑ m ∈ range (N+1), summand α N (q*m) := by
  apply sum_congr rfl
  intro m _
  rw [sin_offset α hq,summand,f,Nat.cast_mul]

lemma summand_zero (α : ℝ) {N n : ℕ} (h : N ≤ n) : summand α N n=0 := by
  rw [summand,bump_zero (by exact_mod_cast h : (N:ℝ) ≤ n),zero_mul]

lemma wave_filter (α : ℝ) (N : ℕ) (hq : 0 < q) :
    wave N q (offset α q)=∑ n ∈ (Icc 1 N).filter (q ∣ ·), summand α N n := by
  rw [wave_expand α N hq]
  let M := (range (N+1)).filter (fun m => 1 ≤ q*m ∧ q*m ≤ N)
  have he : ∑ m ∈ M, summand α N (q*m) = ∑ m ∈ range (N+1), summand α N (q*m) := by
    apply sum_subset (filter_subset _ _)
    intro m hm h
    rw [mem_filter] at h
    by_cases hn : 1 ≤ q*m
    · exact summand_zero α (le_of_not_ge (fun ht => h ⟨hm,hn,ht⟩))
    · have hz : q*m=0 := by omega
      simp [hz,summand,bump]
  rw [←he]
  apply sum_nbij' (fun m => q*m) (fun n => n/q)
  · intro m hm
    exact mem_filter.mpr ⟨mem_Icc.mpr (mem_filter.mp hm).2,dvd_mul_right q m⟩
  · intro n hn
    obtain ⟨hs,hq'⟩ := mem_filter.mp hn
    have hh := mem_Icc.mp hs
    exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.div_le_self n q; omega),
      by rwa [Nat.mul_div_cancel' hq']⟩
  · exact fun m _ => Nat.mul_div_cancel_left m hq
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun _ _ => rfl

lemma divisors (hn : 0 < N) {M : ℕ} (hl : N ≤ M) :
    N.divisors = (Icc 1 M).filter (· ∣ N) := by
  ext m
  rw [mem_filter,mem_Icc,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,(Nat.le_of_dvd hn h.1).trans hl⟩,h.1⟩,
    fun h => ⟨h.2,hn.ne'⟩⟩

lemma summand_eq (α : ℝ) (hN : 0 < N) (n : ℕ) (hn : n ≤ N) :
    (n:ℝ)*√(1-(n:ℝ)/N)*sigma n*sin (2*π*n*α) / √(N:ℝ) =
    summand α N n * sigma n / N := by
  have ht : 0 < (N:ℝ) := by positivity
  have he : 1-(n:ℝ)/N=((N:ℝ)-n)/N := by field_simp
  rw [he,Real.sqrt_div (sub_nonneg.mpr (show (n:ℝ)≤N by exact_mod_cast hn)),
    summand,bump]
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

lemma sum_quot (s : Finset ℕ) (g : ℕ → ℝ) (x : ℝ) :
    (∑ a ∈ s, g a) / x = ∑ a ∈ s, g a / x := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem expansion (α : ℝ) (hN : 0 < N) :
    S α N=∑ q ∈ Icc 1 N, block α N q := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ q ∈ Icc 1 N,
        if q ∣ n then summand α N n / ((N:ℝ)*q^2) else 0 := by
      rw [S,sum_quot]
      apply sum_congr rfl
      intro n hn
      obtain ⟨hp,hl⟩ := mem_Icc.mp hn
      rw [summand_eq α hN n hl,sigma,divisors hp hl,←sum_filter,mul_sum,sum_quot]
      apply sum_congr rfl
      intro q _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      rw [←sum_filter,block,wave_filter α N (mem_Icc.mp hq).1,sum_quot]

lemma den_dvd (α : ℝ) (q : ℕ) : (nearest α q).den ∣ q := by
  have hh := Rat.den_dvd (round ((q:ℝ)*α)) (q:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast] at hh
  unfold nearest
  exact_mod_cast hh

lemma nearest_of_close {p : ℤ} (hq : 0 < q)
    (hh : (q:ℝ)*|α-(p:ℝ)/q| < 1/2) : nearest α q = (p:ℚ)/q := by
  have he : |(q:ℝ)*α-(p:ℝ)| < 1/2 := by
    rw [show (q:ℝ)*α-(p:ℝ)=(q:ℝ)*(α-(p:ℝ)/q) by field_simp,abs_mul,abs_of_pos
      (by positivity : (0:ℝ)<q)]
    exact hh
  have hr : round ((q:ℝ)*α)=p := by
    rw [round_eq_iff,Set.mem_Ico]
    obtain ⟨hl,hu⟩ := abs_lt.mp he
    constructor <;> linarith
  rw [nearest,hr]

end

end ExactResults.DivisorBlocks
