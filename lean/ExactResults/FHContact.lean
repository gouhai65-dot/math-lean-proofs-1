module

public import ExactResults.FHDensity
public import ExactResults.FHPeak

/-! Null contact at the square-root threshold on the unit interval. -/

@[expose] public section

namespace ExactResults.FHContact

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
open FHPoles FHClipping FHTail FHConvex FHPeak FHDensity

noncomputable section

lemma measurable_value : Measurable value := by
  unfold value
  apply Measurable.tsum
  intro n
  unfold term sine
  fun_prop

lemma epsilon_choice {a L : ℝ} (_ha : 0 < a) (_hL : 0 ≤ L) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/2 ∧ (Real.pi*e)^2 ≤ 1 ∧
      (2*(Real.pi*e)^2*a^2)*(2*L*Real.sqrt a + 2*a^2) < 1 := by
  have ht : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo (0 : ℝ) (1/2) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, (Real.pi*e)^2 < 1 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt (f := fun e => (Real.pi*e)^2) (g := fun _ => (1:ℝ))
      (by fun_prop) continuousAt_const (by norm_num)
  have hq : ∀ᶠ e : ℝ in 𝓝[>] 0, (2*(Real.pi*e)^2*a^2)*(2*L*Real.sqrt a+2*a^2) < 1 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact ContinuousAt.eventually_lt
      (f := fun e => (2*(Real.pi*e)^2*a^2)*(2*L*Real.sqrt a+2*a^2))
      (g := fun _ => (1:ℝ)) (by fun_prop) continuousAt_const (by norm_num)
  obtain ⟨e,h1,h2,h3⟩ := (ht.and (hp.and hq)).exists
  exact ⟨e,h1.1,h1.2.le,h2.le,h3⟩

lemma large_cutoff {a x u : ℝ} (_ha : 0 < a) (hu : 0 < u) (hr : Recurrent a x) :
    ∃ N : ℕ, 0 < N ∧ near N a x ∧ tailOK N a x ∧ a / (N:ℝ)^2 < u := by
  obtain ⟨m,hm⟩ := exists_nat_gt (a/u)
  obtain ⟨N,hmN,hN,hn,ht⟩ := hr m
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h : a/u < (N:ℝ)^2 := hm.trans_le (le_trans (Nat.cast_le.mpr hmN) (by nlinarith))
  refine ⟨N,hN,hn,ht,?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [mul_comm]
  exact (div_lt_iff₀ hu).mp h

/-- Sharp null contact on the unit interval, allowing constants and radii
depending on the point. No regularity is imposed off the coincidence set. -/
theorem holder_null {E : Set ℝ} (hE : MeasurableSet E) (hu : E ⊆ unit)
    (hi : ∀ x ∈ E, Irrational x)
    (hf : ∀ x ∈ E, Summable (fun n => term n x))
    (hc : ∀ x ∈ E, ∃ L : ℝ, 0 ≤ L ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ E, |y-x| < r →
        |value y - value x| ≤ L * Real.sqrt |y-x|) :
    volume E = 0 := by
  by_contra he
  obtain ⟨a,ha,x,hx,hd,hr⟩ := common_center hE hu he
  obtain ⟨L,hL,r,hR,hg⟩ := hc x hx
  obtain ⟨e,h0,he1,he2,he3⟩ := epsilon_choice ha hL
  obtain ⟨u,hup,hwin⟩ := paired_window hE hd h0 he1
  obtain ⟨N,hN,hn,ht,hsm⟩ := large_cutoff ha (lt_min hup hR) hr
  obtain ⟨q,hq,hqN,hne,hmin⟩ := closest hn
  have hd0 : 0 < distQ q x := div_pos (res_pos hq (hi x hx)) (by positivity)
  have hdu := hne.trans_lt (lt_min_iff.mp hsm).1
  obtain ⟨h,hl,hh,hp,hm⟩ := hwin _ hd0 hdu
  have hpos : 0 < h := lt_trans (mul_pos (by linarith) hd0) hl
  have hlt : h < distQ q x := hh.trans (mul_lt_of_lt_one_left hd0 (by linarith))
  have hlow := peak_bound hq hqN hne hmin h0 he2 hpos hl hlt
  have hle : h ≤ a / (N:ℝ)^2 := hlt.le.trans hne
  have hhr := hle.trans_lt (lt_min_iff.mp hsm).2
  have hlg : value (x+h) - value x ≤ L * Real.sqrt h := by
    have hgg := hg _ hp
    rw [add_sub_cancel_left, abs_of_pos hpos] at hgg
    exact (le_abs_self _).trans (hgg hhr)
  have hrg : value (x-h) - value x ≤ L * Real.sqrt h := by
    have hgg := hg _ hm
    rw [show x-h-x = -h by ring, abs_neg, abs_of_pos hpos] at hgg
    exact (le_abs_self _).trans (hgg hhr)
  have hs := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_div ha.le, Real.sqrt_sq (by positivity)] at hs
  have hhi : diff₂ (headSum N) x h ≤ (2*L*Real.sqrt a + 2*a^2) / N := by
    have h1 := headSum_le_value _ (hf _ hp) N
    have h2 := headSum_le_value _ (hf _ hm) N
    have h3 := (value_bounds ht).2.2
    have h4 := mul_le_mul_of_nonneg_left hs hL
    unfold diff₂
    rw [add_div, mul_div_assoc, mul_div_assoc]
    linarith
  have hπ := Real.pi_pos
  have hN0 : (0:ℝ) < N := by positivity
  have hineq := (div_le_div_iff₀ (by positivity) hN0).mp (hlow.trans hhi)
  apply not_le.mpr he3
  apply le_of_mul_le_mul_right _ hN0
  linarith

theorem lipschitz_null {E : Set ℝ} (hE : MeasurableSet E) (hu : E ⊆ unit)
    (hi : ∀ x ∈ E, Irrational x)
    (hf : ∀ x ∈ E, Summable (fun n => term n x))
    (hc : ∀ x ∈ E, ∃ L : ℝ, 0 ≤ L ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ E, |y-x| < r →
        |value y - value x| ≤ L * |y-x|) :
    volume E = 0 := by
  apply holder_null hE hu hi hf
  intro x hx
  obtain ⟨L,hL,r,hr,hg⟩ := hc x hx
  refine ⟨L,hL,min r 1,lt_min hr zero_lt_one,?_⟩
  intro y hy hxy
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hxy
  apply (hg y hy h1).trans
  apply mul_le_mul_of_nonneg_left _ hL
  exact (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mpr (by nlinarith [abs_nonneg (y-x)])

end

end ExactResults.FHContact
