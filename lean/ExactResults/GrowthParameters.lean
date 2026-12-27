module

public import ExactResults.ResonantScales

/-!
# Choosing exponents and absorbing logarithmic factors

The exponents on the two sides of the approximation threshold can be
chosen strictly apart whenever the predicted growth is positive. There
is no assumption at the critical exponent itself.
-/

@[expose] public section

namespace ExactResults.GrowthParameters

open Real Filter ApproximationOrder PowerEnvelope
open scoped Topology

noncomputable section

variable {α a b u v δ C : ℝ}

lemma dy_power (l : ℕ) (v : ℝ) : dy l^v=((2:ℝ)^v)^l := by
  rw [dy_eq,←Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

lemma absorb (hC : 0 ≤ C) (hδ : 0 < δ) (h : u < v) :
    ∀ᶠ l : ℕ in atTop, C*((l:ℝ)+1)^3*dy l^u < δ*dy l^v := by
  have hr := Real.one_lt_rpow (by norm_num : 1 < (2:ℝ)) (sub_pos.mpr h)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 3 hr).const_mul (C*8)
  rw [mul_zero] at ht
  refine ((eventually_ge_atTop 1).and (ht.eventually_lt_const hδ)).mono ?_
  rintro l ⟨hl,he⟩
  have hd : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hp := dy_pos l
  have hw : ((l:ℝ)+1)^3 ≤ 8*(l:ℝ)^3 := by
    have he' := pow_le_pow_left₀ (by positivity) (show (l:ℝ)+1 ≤ 2*l by linarith) 3
    linarith
  rw [←dy_power,Real.rpow_sub hp,div_div_eq_mul_div,←mul_div_assoc,div_lt_iff₀
    (by positivity)] at he
  apply lt_of_le_of_lt _ he
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC)
    (Real.rpow_nonneg hp.le u)
  linarith

lemma rate_cont (x : ℝ) : ContinuousAt rate x := by
  unfold rate
  exact continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))

lemma loss_left (x y : ℝ) (hx : x < 1) :
    ContinuousAt (fun a => loss a y) x := by
  unfold loss gamma
  exact continuousAt_const.mul (continuousAt_const.mul
    ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (by change (1:ℝ)-x ≠ 0; linarith)))

lemma loss_right (x y : ℝ) : ContinuousAt (loss x) y := by
  unfold loss
  exact continuousAt_const.mul (continuousAt_id.mul continuousAt_const)

lemma loss_strict (h : a < 1/2) : loss a a < rate a := by
  have hx : a/(1-a) < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hy := mul_lt_mul_of_pos_right hx (show 0 < 1-2*a by linarith)
  rw [loss,gamma,rate]
  rw [div_mul_eq_mul_div,mul_comm a (1-2*a)] at hy
  rw [←mul_div_assoc,mul_comm a (1-2*a)]
  linarith

lemma choose_left (hα : Irrational α) {P : ℝ → Prop} (hP : ∀ᶠ a in 𝓝 (rho α), P a)
    : ∃ a K, admissible α a K ∧ P a := by
  rcases (rho_range hα).1.eq_or_lt with h|h
  · have h₀ := hP.self_of_nhds
    rw [←h] at h₀
    exact ⟨0,1,admissible_zero α,h₀⟩
  have hp : ∀ᶠ a in 𝓝 (rho α), 0 < a := Ioi_mem_nhds h
  have hl : ∀ᶠ a in 𝓝[<] (rho α), a < rho α := self_mem_nhdsWithin
  obtain ⟨a,ha,ht,he⟩ := (hl.and ((hp.and hP).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨K,hK⟩ := admissible_lt hα ht.le ha
  exact ⟨a,K,hK,he⟩

lemma choose_lower (hα : Irrational α) (hρ : rho α < 1/2) (hu : u < rate (rho α)) :
    ∃ a K b, admissible α a K ∧ rho α < b ∧ b ≤ 1/2 ∧
      u < rate b ∧ loss a b < rate b := by
  have he : ∀ᶠ a in 𝓝 (rho α), loss a (rho α) < rate (rho α) :=
    (loss_left _ _ (by linarith : rho α < 1)).eventually_lt continuousAt_const (loss_strict hρ)
  obtain ⟨a,K,hK,ha⟩ := choose_left hα he
  have h₁ : ∀ᶠ b in 𝓝 (rho α), u < rate b :=
    continuousAt_const.eventually_lt (rate_cont _) hu
  have h₂ : ∀ᶠ b in 𝓝 (rho α), loss a b < rate b :=
    (loss_right _ _).eventually_lt (rate_cont _) ha
  have h₃ : ∀ᶠ b in 𝓝 (rho α), b < 1/2 := Iio_mem_nhds hρ
  have hl : ∀ᶠ b in 𝓝[>] (rho α), rho α < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hb',hh⟩ := (hl.and ((h₃.and (h₁.and h₂)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a,K,b,hK,hb,hb'.le,hh⟩

end

end ExactResults.GrowthParameters
