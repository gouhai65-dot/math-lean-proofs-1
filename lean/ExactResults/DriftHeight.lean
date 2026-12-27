module

public import ExactResults.DriftFamilies
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# The exact side of the height boundary

For each of the two Pell families we compare H with its own boundary for every
index d ≥ 1. We use the exact formula for 4q² and split by the parity sign.
-/

@[expose] public section

namespace ExactResults.DriftHeight

open Real PellIndex DriftFamilies PellSquare

noncomputable def B : ℝ := 1+1/√2
noncomputable def limitHeight (ν n : ℝ) : ℝ :=
  √ν * (2 : ℝ)^((1:ℝ)/8) * √B * n^((3:ℝ)/4)

noncomputable def lhs (J Q δ n : ℝ) : ℝ := J+Q+(J+2*Q+δ)/(4*n)
noncomputable def rhs (n : ℝ) : ℝ := B * √(√2 * n)

variable {J Q δ n ν H : ℝ}

lemma B_eq : B=1+√2/2 := by
  have h : 0 < √(2:ℝ) := by positivity
  unfold B
  congr 1
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma B_pos : 0 < B := by unfold B; positivity

lemma root_gap (hj : 7 ≤ J) (hq : 5 ≤ Q) (he : J^2+1=2*Q^2) :
    J < √2*Q ∧ √2*Q < J+1 ∧ (√2/2)*J < Q ∧ Q < (√2/2)*J + 1/12 := by
  have ht : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hr : 1 < √(2:ℝ) := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hh : (√2*Q)^2 = J^2+1 := by rw [mul_pow,ht,he]
  have hw : ((√2/2)*J)^2=J^2/2 := by rw [mul_pow,div_pow,ht]; ring
  have hl : 0 < (√2/2)*J := by nlinarith
  have hv : 0 < √2*Q := by nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · exact (sq_lt_sq₀ (by linarith) hv.le).mp (by linarith)
  · exact (sq_lt_sq₀ hv.le (by linarith)).mp (by nlinarith)
  · exact (sq_lt_sq₀ hl.le (by linarith)).mp (by linarith)
  · apply (sq_lt_sq₀ (by linarith : 0 ≤ Q) (by linarith)).mp
    nlinarith [show (7:ℝ)/2 < (√2/2)*J by nlinarith]


lemma plus_side (hj : 7 ≤ J) (hq : 5 ≤ Q) (he : J^2+1=2*Q^2)
    (hn : n=Q*(J-1)) : rhs n < lhs J Q 1 n := by
  obtain ⟨_,hu,hl,_⟩ := root_gap hj hq he
  have hn' : 0 < n := by rw [hn]; exact mul_pos (by linarith) (by linarith)
  have ht : √(√2*n) < J := by
    rw [Real.sqrt_lt (by positivity) (by linarith),hn,←mul_assoc]
    nlinarith [mul_lt_mul_of_pos_right hu (by linarith : 0 < J-1)]
  apply lt_trans (mul_lt_mul_of_pos_left ht B_pos)
  rw [B_eq,lhs]
  linarith [div_pos (by linarith : 0 < J+2*Q+1) (by positivity : 0 < 4*n)]

lemma minus_side (hj : 7 ≤ J) (hq : 5 ≤ Q) (he : J^2+1=2*Q^2)
    (hn : n=Q*(J- -1)) : lhs J Q (-1) n < rhs n := by
  obtain ⟨hu,_,_,hl⟩ := root_gap hj hq he
  have hn' : 0 < n := by rw [hn]; exact mul_pos (by linarith) (by linarith)
  have ht : J+1/3 < √(√2*n) := by
    rw [Real.lt_sqrt (by linarith),hn,←mul_assoc]
    nlinarith [mul_lt_mul_of_pos_right hu (by linarith : 0 < J- -1)]
  have hw : Q < J :=
    (sq_lt_sq₀ (by linarith) (by linarith)).mp (by nlinarith)
  have hc : (J+2*Q+ -1)/(4*n)<1/4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ J)]
  apply lt_trans _ (mul_lt_mul_of_pos_left ht B_pos)
  rw [B_eq,lhs]
  linarith [Real.sqrt_nonneg (2:ℝ)]

lemma limit_sq (hv : 0 < ν) (hn : 0 < n) :
    (limitHeight ν n)^2 = (ν*n) * rhs n := by
  have h8 : ((2:ℝ)^((1:ℝ)/8))^2=√(√2) := by
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h4 : (n^((3:ℝ)/4))^2=n*√n := by
    rw [←Real.rpow_mul_natCast hn.le,show (3:ℝ)/4 * ↑(2:ℕ)=1+1/2 by norm_num,
      Real.rpow_add hn,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [limitHeight,rhs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hv.le,h8,
    Real.sq_sqrt B_pos.le,h4,Real.sqrt_mul (Real.sqrt_nonneg 2)]
  ring


lemma height_split (hj : 7 ≤ J) (hq : 5 ≤ Q) (he : J^2+1=2*Q^2)
    (hd : δ=1 ∨ δ= -1) (hn : n=Q*(J-δ)) (hv : 0 < ν) (hh : 0 ≤ H)
    (ht : 4*H^2 = ν*(4*(J+Q)*n+J+2*Q+δ)) :
    (H < limitHeight ν n ↔ δ= -1) ∧ (H ≤ limitHeight ν n ↔ δ= -1) := by
  have hn' : 0 < n := by
    rw [hn]
    exact mul_pos (by linarith) (by rcases hd with h|h <;> linarith)
  have hw : H^2 = (ν*n)*lhs J Q δ n := by
    unfold lhs
    field_simp
    linarith
  have hc : 0 ≤ limitHeight ν n := by unfold limitHeight B; positivity
  rw [←sq_lt_sq₀ hh hc,←sq_le_sq₀ hh hc,hw,limit_sq hv hn',
    mul_lt_mul_iff_right₀ (mul_pos hv hn'),mul_le_mul_iff_right₀ (mul_pos hv hn')]
  rcases hd with rfl|rfl
  · have hu := plus_side hj hq he hn
    simp [hu.not_ge,hu.not_gt,show (1:ℝ) ≠ -1 by norm_num]
  · have hu := minus_side hj hq he hn
    simp [hu,hu.le]

theorem exact_side {d : ℕ} {v : ℤ} (hd : 0 < d) (hv : v=1 ∨ v=2) :
    let h : ℝ := height (numer d v) (denom d v)
    let c := limitHeight v (level d v)
    (h < c ↔ signAt d v= -1) ∧ (h ≤ c ↔ signAt d v= -1) := by
  obtain ⟨hh,he⟩ := height_formula hd hv
  have hq := (realization d hv).1
  dsimp only
  rw [hh]
  have he' : 4*((denom d v:ℤ):ℝ)^2 =
      (v:ℝ)*(4*(((term d).re:ℝ)+(term d).im)*level d v+(term d).re+
        2*(term d).im+signAt d v) := by exact_mod_cast he
  have hδ : ((signAt d v:ℤ):ℝ)=1 ∨ ((signAt d v:ℤ):ℝ)= -1 := by
    exact_mod_cast sign_alt d v
  have hh' := height_split (by exact_mod_cast (large_term hd).1)
    (by exact_mod_cast (large_term hd).2) (by exact_mod_cast pell d) hδ
    (by unfold level; push_cast; rfl) (by exact_mod_cast (show 0 < v by omega))
    (by exact_mod_cast hq.le) he'
  simpa only [←Int.cast_neg,←Int.cast_one (R:=ℝ),Int.cast_inj] using hh'


theorem boundary_parity {d : ℕ} {v : ℤ} (hd : 0 < d) (hv : v=1 ∨ v=2) :
    (height (numer d v) (denom d v) : ℝ) ≤ limitHeight v (level d v) ↔
    Odd (d+v.toNat-1) := by
  rw [(exact_side hd hv).2, sign_formula _ hv, neg_one_pow_eq_neg_one_iff_odd (by decide : (-1:ℤ) ≠ 1)]

theorem boundary_not_hit {d : ℕ} {v : ℤ} (hd : 0 < d) (hv : v=1 ∨ v=2) :
    (height (numer d v) (denom d v) : ℝ) ≠ limitHeight v (level d v) := by
  intro he
  have hh := exact_side hd hv
  exact ((hh.1).mpr (hh.2.mp he.le)).ne he

end ExactResults.DriftHeight
