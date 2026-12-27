module

public import ExactResults.Chains
public import ExactResults.Returns

/-!
# Necessary conditions for escape

We assume a sum of explicit exponential upper bounds in the sampling
window. The results below recover an earlier large digit and a restriction
on all sufficiently late growth ratios. No lower bound on the signal
is part of the window estimate.
-/

@[expose] public section

namespace ExactResults.Escape

open Finset Real ExactResults.Chains ExactResults.Returns

noncomputable section

variable {X U Z Y : ℕ → ℝ} {D E L K g h β H : ℝ}

/-- A test at the scale preceding the main peak. Only an upper estimate
on samples inside this closed window is required. -/
def Window (X U Z Y : ℕ → ℝ) (D K g h : ℝ) : Prop :=
  ∀ j k, 2*X j + 2*U j/5 ≤ Z k → Z k ≤ 2*X j + 2*U j/5 + D →
    |Y k| ≤ K * (1 + ∑ i ∈ range j, exp (g*(h*U i - (X j-X (i+1)) - U j/5)))

/-- Earlier terms separated by a gap at least every two indices. -/
def tail (X : ℕ → ℝ) (c : ℝ) (j : ℕ) :=
  ∑ i ∈ range j, exp (-c*(X j-X (i+1)))

theorem tail_step (hm : Monotone X) (hs : ∀ i, X i + L ≤ X (i+2))
    {c : ℝ} (hc : 0 < c) (j : ℕ) :
    tail X c (j+2) ≤ exp (-c*L) * tail X c j + 2 := by
  have ht : ∑ i ∈ range j, exp (-c*(X (j+2)-X (i+1))) ≤
      exp (-c*L) * tail X c j := by
    rw [tail, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hs j) hc.le]
  have he : exp (-c*(X (j+2)-X (j+1))) ≤ 1 := by
    apply exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (sub_nonneg.mpr (hm (Nat.le_succ _)))
  rw [tail, sum_range_succ, sum_range_succ, sub_self, mul_zero, exp_zero]
  linarith only [ht,he]

theorem tail_bound (hm : Monotone X) (hL : 0 < L)
    (hs : ∀ i, X i + L ≤ X (i+2)) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    tail X c j ≤ 2 / (1-exp (-c*L)) := by
  have hr : 0 < 1-exp (-c*L) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hL))
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 =>
      rw [tail, range_zero, sum_empty]
      exact div_nonneg (by norm_num) hr.le
    | 1 =>
      simp only [tail, sum_range_one, zero_add, sub_self, mul_zero, exp_zero]
      apply (le_div_iff₀ hr).mpr
      linarith only [exp_pos (-c*L)]
    | n+2 =>
      apply (tail_step hm hs hc n).trans
      have h₁ := mul_le_mul_of_nonneg_left (ih n (by omega)) (exp_pos (-c*L)).le
      have h₂ := div_mul_cancel₀ (2:ℝ) hr.ne'
      linarith only [h₁,h₂]

/-- If a single earlier index is ineligible, its exponential factor
is bounded by a fixed multiple of a decreasing geometric weight. -/
theorem small_entry {u x v c : ℝ} (hg : 0 < g) (hh : 0 ≤ h) (hH : 0 ≤ H)
    (hb : h < β) (hx : 0 ≤ x) (hv : 0 ≤ v)
    (hc : c = g*(1-h/β)) (hn : H < u → β*u ≤ x+v) :
    exp (g*(h*u-x-v)) ≤ exp (g*h*H) * exp (-c*x) := by
  have hp := hh.trans_lt hb
  have hd : 0 ≤ h/β := div_nonneg hh hp.le
  have he : h/β ≤ 1 := (div_le_one hp).mpr hb.le
  rw [← exp_add, exp_le_exp, hc]
  rcases le_or_gt u H with hu | hu
  · have hz := mul_le_mul_of_nonneg_left hu hh
    have hx' := mul_nonneg hd hx
    have : h*u-x-v ≤ h*H - (1-h/β)*x := by linarith only [hz,hx',hv]
    linarith only [mul_le_mul_of_nonneg_left this hg.le]
  · have hz := mul_le_mul_of_nonneg_left (hn hu) hd
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hz
    have : h*u-x-v ≤ h*H - (1-h/β)*x := by
      linarith only [hz,mul_nonneg hh hH,mul_le_mul_of_nonneg_right he hv]
    linarith only [mul_le_mul_of_nonneg_left this hg.le]

theorem missing_link (hm : Monotone X) (hL : 0 < L)
    (hs : ∀ i, X i + L ≤ X (i+2)) (hu : ∀ i, 0 ≤ U i)
    (hg : 0 < g) (hh : 0 ≤ h) (hH : 0 ≤ H) (hb : h < β)
    (j : ℕ) (hn : ∀ i, i < j → H < U i → X (i+1) + β*U i ≤ X j + U j/5) :
    ∑ i ∈ range j, exp (g*(h*U i - (X j-X (i+1)) - U j/5)) ≤
      exp (g*h*H) * (2 / (1-exp (-(g*(1-h/β))*L))) := by
  have hc : 0 < g*(1-h/β) :=
    mul_pos hg (sub_pos.mpr ((div_lt_one (hh.trans_lt hb)).mpr hb))
  apply le_trans _ (mul_le_mul_of_nonneg_left (tail_bound hm hL hs hc j) (exp_pos _).le)
  rw [tail,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hij := mem_range.mp hi
  apply small_entry hg hh hH hb (sub_nonneg.mpr (hm hij)) (div_nonneg (hu j)
    (by norm_num : (0:ℝ) ≤ 5)) rfl
  intro hi'
  linarith only [hn i hij hi']

/-- Cofinal growth of the absolute values through all samples. -/
def Escapes (Y : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, ∃ n : ℕ, ∀ k, n ≤ k → A < |Y k|

theorem force_links (grid : Grid Z D) (hm : Monotone X) (hL : 0 < L)
    (hs : ∀ i, X i + L ≤ X (i+2)) (hx : ∀ z : ℝ, ∃ j, z < X j)
    (hu : ∀ i, 0 ≤ U i) (hg : 0 < g) (hh : 0 ≤ h)
    (hK : 0 ≤ K) (win : Window X U Z Y D K g h) (esc : Escapes Y)
    (hH : 0 ≤ H) (hb : h < β) :
    ∃ J : ℕ, HasLinks X U H β 0 (1/5) 0 J := by
  obtain ⟨n,hn⟩ := esc (K * (1 + exp (g*h*H) * (2 / (1-exp (-(g*(1-h/β))*L)))))
  obtain ⟨J,hJ⟩ := hx (Z n/2)
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨k,hk,hl,hr⟩ := grid.hit (n := n)
    (show Z n ≤ 2*X j + 2*U j/5 by linarith only [hJ,hm hj,hu j])
  by_contra! hd
  have hm' : ∀ i, i < j → H < U i → X (i+1) + β*U i ≤ X j + U j/5 := by
    intro i hij hi
    linarith only [hd i hij hi (by simp)]
  have hsum := missing_link hm hL hs hu hg hh hH hb j hm'
  exact (hn k hk).not_ge ((win j k hl hr).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hsum 1) hK))

/-- The charge lost to the bounded error in the increment can be paid
from the portion of each selected digit above a sufficiently large cutoff. -/
theorem cost_bound (hm : Monotone X) (he : ∀ i, X i + U i - E ≤ X (i+1))
    {q : ℝ} (hq : 1 < q) (hH : q*E ≤ (q-1)*H) (j : ℕ) :
    cost U H j ≤ q * (X j-X 0) := by
  have hq' : 0 < q := by linarith
  induction j with
  | zero => simp [cost]
  | succ j ih =>
    rw [cost, sum_range_succ]
    rw [cost] at ih
    split
    next hj =>
      have ht := mul_le_mul_of_nonneg_left hj.le (sub_nonneg.mpr hq.le)
      linarith only [ht,ih,hH,mul_le_mul_of_nonneg_left (he j) hq'.le]
    next =>
      linarith only [ih,mul_le_mul_of_nonneg_left (hm (Nat.le_succ j)) hq'.le]

theorem choose_slack {τ : ℝ} (hh : 0 ≤ h) (ht : 5*h - 1 < τ) :
    ∃ β q : ℝ, h < β ∧ 1 < q ∧ (1+β-1/5)*q < 1+τ/5 := by
  obtain ⟨β,h₁,h₂⟩ := exists_between (show h < (τ+1)/5 by linarith)
  have hp : 0 < 1+β-1/5 := by linarith
  obtain ⟨q,h₃,h₄⟩ := exists_between
    (show 1 < (1+τ/5)/(1+β-1/5) from (lt_div_iff₀ hp).mpr (by linarith))
  exact ⟨β,q,h₁,h₃,by rw [mul_comm];exact (lt_div_iff₀ hp).mp h₄⟩

/-- Exclusion of all growth ratios above the sharp endpoint, under
the explicit window estimate. It does not exclude equality at the limit. -/
theorem growth_ceiling (grid : Grid Z D) (hm : Monotone X) (hL : 0 < L)
    (hs : ∀ i, X i + L ≤ X (i+2)) (hx : ∀ z : ℝ, ∃ j, z < X j)
    (hu : ∀ i, 0 ≤ U i) (he : ∀ i, X i + U i - E ≤ X (i+1))
    (hX : ∀ i, X (i+1) ≤ X i + U i)
    (hg : 0 < g) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (win : Window X U Z Y D K g h) (esc : Escapes Y)
    {τ : ℝ} (ht : 5*h - 1 < τ) :
    ∃ n : ℕ, ∀ j, n ≤ j → U j < τ * X j := by
  obtain ⟨b,q,hb,hq,hsl⟩ := choose_slack hh ht
  let H := max 0 (q * E / (q - 1))
  have hH : q * E ≤ (q-1)*H := by
    rw [mul_comm (q-1)]
    exact (div_le_iff₀ (sub_pos.mpr hq)).mp (le_max_right _ _)
  obtain ⟨J,hJ⟩ := force_links grid hm hL hs hx hu hg hh hK win esc (le_max_left 0
    (q * E / (q - 1))) hb
  obtain ⟨C,hC⟩ := chain_bound hu hX (by linarith only [hb,hh]) hJ
  obtain ⟨n,hn⟩ := hx ((C-(1+b-1/5)*q*X 0) / (1+τ/5-(1+b-1/5)*q))
  refine ⟨n, fun j hj => ?_⟩
  have hδ := (div_lt_iff₀ (sub_pos.mpr hsl)).mp (hn.trans_le (hm hj))
  have hcost := mul_le_mul_of_nonneg_left (cost_bound hm he hq hH j)
    (show 0 ≤ 1+b-1/5 by linarith only [hb,hh])
  have hfinal : (1+0)*X j + 1/5*U j ≤ (1+b-1/5-0)*cost U H j + C := hC j
  linarith only [hfinal,hcost,hδ]

end

end ExactResults.Escape
