module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# A finite second-difference bound

For fixed N and q, the weights are concave up to the cutoff. At an arbitrary
integer stride h the positive part of the second difference is supported
in two strips of length 2h. This controls the full sum of absolute values.
-/

@[expose] public section

namespace ExactResults.RieszBump

open Real Finset

noncomputable section

def bump (n x : ℝ) := x * √(n-x)
def f (N q m : ℕ) := bump N ((q:ℝ)*m)
def diff (N q h m : ℕ) := f N q m - 2*f N q (m-h) + f N q (m-2*h)

lemma bump_zero {n x : ℝ} (h : n ≤ x) : bump n x=0 := by
  rw [bump,Real.sqrt_eq_zero_of_nonpos (by linarith),mul_zero]

lemma bump_ge {n x : ℝ} (hx : 0 ≤ x) : 0 ≤ bump n x :=
  mul_nonneg hx (Real.sqrt_nonneg _)

lemma bump_small {n x t : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (ht : x ≤ t ∨ n-x ≤ t) :
    bump n x ≤ n*√t := by
  by_cases hh : n ≤ x
  · rw [bump_zero hh]
    positivity
  unfold bump
  rcases ht with hl|hr
  · have he : x*√n ≤ n*√x := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hx]
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge hh) (mul_nonneg hx hn)]
    exact le_trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (sub_le_self n hx)) hx)
      (he.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) hn))
  · exact mul_le_mul (le_of_not_ge hh) (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _) hn

lemma midpoint {n x y z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z)
    (hz : z ≤ n) (hy : 2*y=x+z) :
    bump n x + bump n z ≤ 2*bump n y := by
  have hu : 0 ≤ y := by linarith
  have hav : √(n-x)+√(n-z) ≤ 2*√(n-y) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ n-x),
      Real.sq_sqrt (by linarith : 0 ≤ n-y),Real.sq_sqrt (by linarith : 0 ≤ n-z),
      sq_nonneg (√(n-x)-√(n-z))]
  have hw := Real.sqrt_le_sqrt (show n-z ≤ n-x by linarith)
  unfold bump
  nlinarith [mul_le_mul_of_nonneg_left hav hu,congrArg (fun t => t*√(n-z)) hy,
    mul_nonneg (show 0 ≤ y-x by linarith) (sub_nonneg.mpr hw)]

lemma f_zero (N q : ℕ) : f N q 0=0 := by simp [f,bump]
lemma f_ge (N q m : ℕ) : 0 ≤ f N q m := bump_ge (by positivity)

lemma f_cut {N q m : ℕ} (h : N ≤ q*m) : f N q m=0 := by
  apply bump_zero
  exact_mod_cast h

lemma f_end {N q m : ℕ} (hq : 0 < q) (h : N ≤ m) : f N q m=0 :=
  f_cut (le_trans h (Nat.le_mul_of_pos_left _ hq))

lemma f_le (N q m : ℕ) : f N q m ≤ (N:ℝ)*√(N:ℝ) := by
  apply bump_small (by positivity) (by positivity)
  exact Or.inr (sub_le_self _ (by positivity))

lemma interior {N q h m : ℕ} (hl : 2*h ≤ m) (hr : q*m ≤ N) :
    diff N q h m ≤ 0 := by
  have hb : 2*((q:ℝ)*(m-h:ℕ)) = (q:ℝ)*(m-2*h:ℕ) + (q:ℝ)*m := by
    exact_mod_cast (show 2*(q*(m-h))=q*(m-2*h)+q*m by
      rw [mul_left_comm,←mul_add,show 2*(m-h)=m-2*h+m by omega])
  have he := midpoint (n:=(N:ℝ)) (x:=(q:ℝ)*(m-2*h:ℕ)) (y:=(q:ℝ)*(m-h:ℕ))
    (z:=(q:ℝ)*m) (by positivity)
    (by exact_mod_cast Nat.mul_le_mul_left q (Nat.sub_le m (2*h))) (by exact_mod_cast hr) hb
  unfold diff f
  linarith

def edge (N q h : ℕ) : ℝ := (N:ℝ)*√((q:ℝ)*(2*h))

lemma edge_ge (N q h : ℕ) : 0 ≤ edge N q h := by unfold edge; positivity

lemma first {N q h m : ℕ} (hl : m < 2*h) : diff N q h m ≤ edge N q h := by
  rw [diff,Nat.sub_eq_zero_of_le hl.le,f_zero]
  have he : f N q m ≤ edge N q h := by
    apply bump_small (by positivity) (by positivity)
    exact Or.inl (by exact_mod_cast Nat.mul_le_mul_left q hl.le)
  linarith [f_ge N q (m-h)]

lemma last {N q h m : ℕ} (hr : N < q*m) : diff N q h m ≤ edge N q h := by
  rw [diff,f_cut hr.le]
  have he : f N q (m-2*h) ≤ edge N q h := by
    apply bump_small (by positivity) (by positivity)
    refine Or.inr (sub_le_iff_le_add.mpr ?_)
    have ha : N ≤ q*(2*h)+q*(m-2*h) := by
      rw [←mul_add]
      exact hr.le.trans (Nat.mul_le_mul_left q (by omega))
    exact_mod_cast ha
  linarith [f_ge N q (m-h)]

lemma bound_diff (N q h m : ℕ) (hq : 0 < q) :
    diff N q h m ≤ (if m ∈ range (2*h) then edge N q h else 0) +
      (if m ∈ Ico (N/q+1) (N/q+1+2*h) then edge N q h else 0) := by
  have hp := edge_ge N q h
  by_cases hl : m < 2*h
  · rw [ite_eq_left (mem_range.mpr hl)]
    exact (first (q:=q) (N:=N) hl).trans (le_add_of_nonneg_right (by split <;> simp [hp]))
  rw [ite_eq_right (mt mem_range.mp hl),zero_add]
  by_cases hr : q*m ≤ N
  · exact (interior (not_lt.mp hl) hr).trans (by split <;> simp [hp])
  have ha : N/q < m := lt_of_not_ge (fun hm => hr (by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp hm))
  split
  · exact last (not_le.mp hr)
  · rename_i hm
    rw [mem_Ico] at hm
    have hb : N/q < m-2*h := by omega
    have hc : N < q*(m-2*h) := by
      rw [mul_comm]
      exact lt_of_not_ge fun hh => hb.not_ge ((Nat.le_div_iff_mul_le hq).mpr hh)
    rw [diff,f_cut (not_le.mp hr).le,f_cut hc.le]
    linarith [f_ge N q (m-h)]

lemma strip_bound (S T : Finset ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ m ∈ S, (if m ∈ T then a else 0) ≤ (T.card:ℝ)*a := by
  rw [←Finset.sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card (show S.filter (· ∈ T) ⊆ T from
      fun _ h => (mem_filter.mp h).2)) ha

theorem variation {N q h : ℕ} (hq : 0 < q) (S : Finset ℕ)
    (hz : ∑ m ∈ S, diff N q h m=0) :
    ∑ m ∈ S, |diff N q h m| ≤ 8*h*edge N q h := by
  have he := edge_ge N q h
  have ht := sum_le_sum (s:=S) fun m _ => show
      |diff N q h m|+diff N q h m ≤ 2*((if m ∈ range (2*h) then edge N q h else 0) +
        (if m ∈ Ico (N/q+1) (N/q+1+2*h) then edge N q h else 0)) by
    rcases le_total 0 (diff N q h m) with hm|hm
    · rw [abs_of_nonneg hm]
      linarith [bound_diff N q h m hq]
    · rw [abs_of_nonpos hm,neg_add_cancel]
      split <;> split <;> linarith
  rw [sum_add_distrib,hz,add_zero,←mul_sum,sum_add_distrib] at ht
  have h₁ := strip_bound S (range (2*h)) he
  have h₂ := strip_bound S (Ico (N/q+1) (N/q+1+2*h)) he
  rw [card_range] at h₁
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at h₂
  push_cast at h₁ h₂
  linarith

end

end ExactResults.RieszBump
