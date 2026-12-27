module

public import ExactResults.GrowthParameters

/-!
# The larger signed growth exponent on the dyadic grid

For every irrational centre the maximum of the two real limsups equals
three halves times one minus twice the reciprocal irrationality exponent.
We compare the two signed sequences directly, without specifying a sign
on the subsequence of good rational approximations.
-/

@[expose] public section

namespace ExactResults.DirectionalGrowth

open Real Filter DivisorBlocks BlockBound ApproximationOrder PowerEnvelope
open GrowthParameters ResonantScales
open scoped Topology

noncomputable section

def score (α s : ℝ) (l : ℕ) :=
  log (1+max (s*sample α l) 0)/((l:ℝ)*log 2)

def exponent (α s : ℝ) := limsup (score α s) atTop

variable {α s u a K : ℝ} {l : ℕ}

lemma duration_pos (hl : 0 < l) : 0 < (l:ℝ)*log 2 :=
  mul_pos (by positivity) (Real.log_pos (by norm_num))

lemma score_nonneg (α s : ℝ) (l : ℕ) : 0 ≤ score α s l := by
  have h := le_max_right (s*sample α l) 0
  exact div_nonneg (Real.log_nonneg (by linarith))
    (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))

lemma score_le_iff (hl : 0 < l) :
    score α s l ≤ u ↔ 1+max (s*sample α l) 0 ≤ dy l^u := by
  have h := le_max_right (s*sample α l) 0
  rw [score,div_le_iff₀ (duration_pos hl),Real.le_rpow_iff_log_le (by linarith) (dy_pos l),
    dy_eq,Real.log_pow]

lemma score_bound (hα : Irrational α) (hs : |s|=1) (hK : admissible α a K)
    (hu : rate a < u) : ∀ᶠ l in atTop, score α s l ≤ u := by
  have hk : 0 < K := by linarith [hK.1]
  have hg := gain_pos hk
  have hr : 0 ≤ rate a := by unfold rate; linarith [hK.2.2.1]
  have he := absorb (by positivity : 0 ≤ 1+480*gain K) (by norm_num : (0:ℝ)<1) hu
  refine ((eventually_gt_atTop 0).and he).mono ?_
  rintro l ⟨hl,ht⟩
  rw [score_le_iff hl]
  have hw : max (s*sample α l) 0 ≤ |sample α l| := by
    refine max_le ?_ (abs_nonneg _)
    apply (le_abs_self _).trans_eq
    rw [abs_mul,hs,one_mul]
  have hf := hw.trans (global_bound hα hK l)
  have hp := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) l] : 1 ≤ (l:ℝ)+1) (n:=3))
    (Real.one_le_rpow (dy_ge l) hr)
  linarith

lemma score_bounded (hα : Irrational α) (hs : |s|=1) :
    IsBoundedUnder (· ≤ ·) atTop (score α s) :=
  isBoundedUnder_of_eventually_le (score_bound hα hs (admissible_zero α)
    (show rate 0 < 2 by norm_num [rate]))

lemma exponent_nonneg (hα : Irrational α) (hs : |s|=1) : 0 ≤ exponent α s :=
  le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall (score_nonneg α s)))
    (score_bounded hα hs)

theorem exponent_upper (hα : Irrational α) (hs : |s|=1) :
    exponent α s ≤ rate (rho α) := by
  by_contra! hh
  obtain ⟨u,hr,hu⟩ := exists_between hh
  have he : ∀ᶠ a in 𝓝 (rho α), rate a < u :=
    (rate_cont _).eventually_lt continuousAt_const hr
  obtain ⟨a,K,hK,ha⟩ := choose_left hα he
  exact hu.not_ge (limsup_le_of_le (isCoboundedUnder_le_of_le atTop (score_nonneg α s))
    (score_bound hα hs hK ha))

lemma absolute_bound (hα : Irrational α)
    (hu : max (exponent α 1) (exponent α (-1)) < u) :
    ∀ᶠ l : ℕ in atTop, |sample α l| ≤ dy l^u := by
  obtain ⟨hp,hm⟩ := max_lt_iff.mp hu
  have he := eventually_lt_of_limsup_lt hp (score_bounded hα (by norm_num : |(1:ℝ)|=1))
  have hf := eventually_lt_of_limsup_lt hm (score_bounded hα (by norm_num : |(-1:ℝ)|=1))
  refine ((eventually_gt_atTop 0).and (he.and hf)).mono ?_
  rintro l ⟨hl,h₁,h₂⟩
  have hw := (score_le_iff hl).mp h₁.le
  have ht := (score_le_iff hl).mp h₂.le
  rw [one_mul] at hw
  rw [neg_one_mul] at ht
  rw [abs_le]
  constructor
  · linarith [le_max_left (-sample α l) 0]
  · linarith [le_max_left (sample α l) 0]

theorem exponent_lower (hα : Irrational α) :
    rate (rho α) ≤ max (exponent α 1) (exponent α (-1)) := by
  by_contra! hh
  obtain ⟨u,hu,hr⟩ := exists_between hh
  have hρ : rho α < 1/2 := by
    have he := exponent_nonneg hα (by norm_num : |(1:ℝ)|=1)
    have hf := le_max_left (exponent α 1) (exponent α (-1))
    unfold rate at hr
    linarith
  obtain ⟨a,K,b,hK,hb,hb',h₁,h₂⟩ := choose_lower hα hρ hr
  have hk : 0 < K := by linarith [hK.1]
  have hg := gain_pos (by positivity : 0 < K*16^gamma a)
  have h₃ := absorb (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ)<1/524288) h₁
  have h₄ := absorb (by positivity : 0 ≤ 480*gain (K*16^gamma a))
    (by norm_num : (0:ℝ)<1/524288) h₂
  obtain ⟨l,hg',hs,ht,hw⟩ := ((frequent_bound hα hK hb hb').and_eventually
    ((absolute_bound hα hu).and (h₃.and h₄))).exists
  have hp := Real.rpow_pos_of_pos (dy_pos l) u
  have hm : 1 ≤ ((l:ℝ)+1)^3 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) l])
  have hx := mul_le_mul_of_nonneg_right hm hp.le
  linarith

theorem larger_exponent (hα : Irrational α) :
    max (exponent α 1) (exponent α (-1)) = 3/2*(1-2*rho α) :=
  le_antisymm (max_le (exponent_upper hα (by norm_num)) (exponent_upper hα (by norm_num)))
    (exponent_lower hα)

theorem finite_exponent (hα : Irrational α) (h : BddAbove (orders α)) :
    max (exponent α 1) (exponent α (-1)) = 3/2*(1-2/sSup (orders α)) := by
  rw [larger_exponent hα,rho_bounded h]
  ring

theorem infinite_exponent (hα : Irrational α) (h : ¬ BddAbove (orders α)) :
    max (exponent α 1) (exponent α (-1)) = 3/2 := by
  rw [larger_exponent hα,rho_unbounded h]
  ring

end

end ExactResults.DirectionalGrowth
