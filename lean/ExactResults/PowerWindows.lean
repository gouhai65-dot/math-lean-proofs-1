module

public import ExactResults.RatioCriterion

/-!
# Power windows and the rescaled integral

The conditions use the same integer for both location and sign.
The centres are arbitrary sufficiently large real numbers.
-/

@[expose] public section

namespace ExactResults.PowerWindows

open Real Set Filter intervalIntegral DivisorBlocks BlockBound ResonantBlock
open KernelIntegral ApproximationOrder GridGrowth SampleTests RatioCriterion

noncomputable section

def kernel (t : ℝ) := gain t * transform t

def inWindow (x ε : ℝ) (N : ℕ) : Prop :=
  x^(1-ε) ≤ (N:ℝ) ∧ (N:ℝ) ≤ x^(1+ε)

def logDense (E : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∃ N ∈ E, inWindow x ε N

def sees (E : Set ℕ) (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∃ N ∈ E, inWindow x ε N ∧
    1/x^ε ≤ v*kernel ((N:ℝ)/x)

def tests (E : Set ℕ) (v : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ L : ℕ, ∀ᶠ x : ℝ in atTop, testAt E η L x v

variable {E : Set ℕ} {N : ℕ} {x t v η ε M : ℝ}

lemma position (hx : 0 < x) :
    inWindow x ε N ↔ 1/x^ε ≤ (N:ℝ)/x ∧ (N:ℝ)/x ≤ x^ε := by
  rw [inWindow,Real.rpow_sub hx,Real.rpow_add hx,Real.rpow_one,
    div_le_div_iff₀ (by positivity) hx,one_mul,div_le_iff₀ (by positivity),
    div_le_iff₀ hx,mul_comm (x^ε)]

lemma lower_sample (hx : 1 ≤ x) (hε : ε ≤ 1/2)
    (hn : inWindow x ε N) : x^(1/2:ℝ) ≤ N :=
  (Real.rpow_le_rpow_of_exponent_le hx (by linarith : 1/2 ≤ 1-ε)).trans hn.1

lemma small_transform (ht : 0 ≤ t) (hu : t ≤ 1/4) :
    t*(1/262144) ≤ transform t := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (IntegralSigns.positive (by norm_num : (1:ℝ)/8 ≤ 1/4) le_rfl) ht)
  rw [transform,transform,←integral_const_mul]
  apply integral_mono_on zero_le_one ((integrand_int _ _ _).const_mul t) (integrand_int _ _ _)
  intro u hu'
  have hp := hu'.1
  rw [integrand,integrand,mul_left_comm t, mul_assoc (2*π) t u]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp (root_ge _))
  apply le_trans _ (sin_bound (mul_nonneg ht hp) ((mul_le_of_le_one_right ht hu'.2).trans hu))
  have hs := Real.sin_le (show 0 ≤ 2*π*(1/4)*u by positivity)
  have hh : sin (2*π*(1/4)*u) ≤ 4*u := by
    linarith [mul_le_mul_of_nonneg_right Real.pi_le_four hp]
  linarith [mul_le_mul_of_nonneg_left hh ht]

lemma gain_up (hm : 1 ≤ M) (ht : 0 ≤ t) (hu : t ≤ M) : gain t ≤ M^2 := by
  have hg : √M ≤ M := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  exact (gain_mono ht hu).trans (by rw [gain,sq]; gcongr)

lemma gain_down (hm : 1 ≤ M) (hl : 1/M ≤ t) : 1/M^2 ≤ gain t := by
  have hp : 0 < M := by linarith
  have hg := gain_up hm hp.le le_rfl
  apply le_trans _ (gain_mono (by positivity) hl)
  rw [gain_div zero_le_one,show gain 1=1 by simp [gain]]
  exact one_div_le_one_div_of_le (gain_pos hp) hg

lemma recover_transform (hm : 1 ≤ M) (hl : 1/M ≤ t) (hu : t ≤ M)
    (hk : 1/M ≤ v*kernel t) : 1/M^3 ≤ v*transform t := by
  have hp : 0 < M := by linarith
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hl
  rw [kernel,mul_left_comm] at hk
  apply le_of_mul_le_mul_left _ (gain_pos ht)
  apply le_trans _ hk
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (gain_up hm ht.le hu) hp.le]

lemma recover_kernel (hm : 1 ≤ M) (hl : 1/M ≤ t)
    (hi : 1/M ≤ v*transform t) : 1/M^3 ≤ v*kernel t := by
  have hp : 0 < M := by linarith
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hl
  rw [kernel,mul_left_comm]
  convert mul_le_mul (gain_down hm hl) hi (by positivity) (gain_nonneg ht.le) using 1
  field_simp

lemma transfer_power {y : ℝ} (hx : 1 ≤ x) (hy : x^(1/2:ℝ) ≤ y)
    (hε : 0 < ε) (h : 6*ε ≤ η) :
    x^ε ≤ y^η ∧ (x^ε)^3 ≤ y^η := by
  have hp : 0 < x := by linarith
  have he : (x^ε)^3 ≤ y^η := by
    rw [←Real.rpow_mul_natCast hp.le]
    apply le_trans _ (Real.rpow_le_rpow (by positivity) hy (by linarith : 0 ≤ η))
    rw [←Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
  exact ⟨(le_self_pow₀ (Real.one_le_rpow hx hε.le) (by decide : (3:ℕ) ≠ 0)).trans he, he⟩

lemma tests_of_sees (hv : sees E v) : tests E v := by
  intro η hη L
  obtain ⟨ε,hε,he⟩ := exists_between (show (0:ℝ) < min (1/2) (η/6) by positivity)
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  have hh := (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).eventually
    (eventually_ge_atTop (L:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ),hh,hv ε hε] with x hx hL hz
  obtain ⟨N,hN,hw,hk⟩ := hz
  have hp : 0 < x := by linarith
  have hb := lower_sample hx he₁.le hw
  have hn : 1 ≤ N := by
    have : (1:ℝ) ≤ N := (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/2)).trans hb
    exact_mod_cast this
  have hL' : L ≤ N := by exact_mod_cast (le_trans hL hb)
  obtain ⟨hl,hu⟩ := (position hp).mp hw
  obtain ⟨ha,hc⟩ := transfer_power hx hb hε (show 6*ε ≤ η by linarith)
  exact ⟨N,hN,hn,hL',(one_div_le_one_div_of_le (by positivity) ha).trans hl,
    hu.trans ha,(one_div_le_one_div_of_le (by positivity) hc).trans
      (recover_transform (Real.one_le_rpow hx hε.le) hl hu hk)⟩

lemma sees_of_tests (hv : tests E v) : sees E v := by
  intro ε hε
  obtain ⟨η,hη,he⟩ := exists_between (show (0:ℝ) < min (1/2) (ε/6) by positivity)
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  filter_upwards [eventually_gt_atTop (0:ℝ),hv η hη 1] with x hx hz
  obtain ⟨N,hN,hn,_,hl,hu,hi⟩ := hz
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hnp : (0:ℝ) < N := by linarith
  have hb : (N:ℝ)^(1/2:ℝ) ≤ x := by
    apply (Real.rpow_le_rpow_of_exponent_le hn' (show 1/2 ≤ 1-η by linarith)).trans
    rw [Real.rpow_sub hnp,Real.rpow_one,div_le_iff₀ (by positivity),mul_comm x]
    exact (div_le_iff₀ hx).mp hu
  obtain ⟨ha,hc⟩ := transfer_power hn' hb hη (show 6*η ≤ ε by linarith)
  exact ⟨N,hN,(position hx).mpr
    ⟨(one_div_le_one_div_of_le (by positivity) ha).trans hl,hu.trans ha⟩,
    (one_div_le_one_div_of_le (by positivity) hc).trans
      (recover_kernel (Real.one_le_rpow hn' hη.le) hl hi)⟩

lemma early_sample (hE : logDense E) (hε : 0 < ε) (he : ε ≤ 1/2) :
    ∀ᶠ x : ℝ in atTop, ∃ N ∈ E, inWindow x ε N ∧ (N:ℝ)/x ≤ 1/4 := by
  have ht := (tendsto_rpow_atTop (by linarith : 0 < 1-ε/2)).eventually
    (hE (ε/4) (by positivity))
  have hh := (tendsto_rpow_atTop (show 0 < ε/4 by positivity)).eventually
    (eventually_ge_atTop 4)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht,hh] with x hx hw hh'
  obtain ⟨N,hN,hl,hu⟩ := hw
  have hp : 0 < x := by linarith
  rw [←Real.rpow_mul hp.le] at hl hu
  have h : (N:ℝ) ≤ x^(1-ε/4) := hu.trans (Real.rpow_le_rpow_of_exponent_le hx (by nlinarith))
  refine ⟨N,hN,⟨(Real.rpow_le_rpow_of_exponent_le hx ?_).trans hl,
    h.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))⟩,?_⟩
  · nlinarith
  · rw [Real.rpow_sub hp,Real.rpow_one] at h
    have h' : 4 ≤ x^(ε/4) := hh'
    rw [div_le_iff₀ hp]
    exact h.trans ((div_le_div_of_nonneg_left hp.le (by norm_num) h').trans_eq (by ring))

lemma small_kernel (hm : 262144 ≤ M) (hl : 1/M ≤ t) (hu : t ≤ 1/4) :
    1/M^4 ≤ kernel t := by
  have hp : 0 < M := by linarith
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hl
  have h₁ : 1/M^2 ≤ transform t := by
    apply le_trans _ (small_transform ht.le hu)
    rw [sq,←one_mul (1:ℝ),mul_div_mul_comm,one_mul]
    exact mul_le_mul hl (one_div_le_one_div_of_le (by norm_num) hm) (by positivity) ht.le
  rw [kernel,show M^4=M^2*M^2 by ring,←one_mul (1:ℝ),mul_div_mul_comm]
  exact mul_le_mul (gain_down (by linarith) hl) h₁ (by positivity) (gain_nonneg ht.le)

theorem positive_of_dense (hE : logDense E) : sees E 1 := by
  intro ε hε
  let δ := min (1/2) (ε/4)
  have hp : 0 < δ := by unfold δ; positivity
  have he : δ ≤ ε/4 := min_le_right _ _
  have hh := (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop 262144)
  filter_upwards [eventually_ge_atTop (1:ℝ),hh,early_sample hE hp (min_le_left _ _)]
    with x hx hM hz
  obtain ⟨N,hN,hw,hu⟩ := hz
  have hx' : 0 < x := by linarith
  have hl := ((position hx').mp hw).1
  refine ⟨N,hN,⟨(Real.rpow_le_rpow_of_exponent_le hx ?_).trans hw.1,
    hw.2.trans (Real.rpow_le_rpow_of_exponent_le hx ?_)⟩,?_⟩
  · linarith
  · linarith
  · rw [one_mul]
    apply le_trans _ (small_kernel hM hl hu)
    apply one_div_le_one_div_of_le (by positivity)
    rw [←Real.rpow_mul_natCast hx'.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)

lemma dense_of_sees (hE : sees E v) : logDense E := by
  intro ε hε
  filter_upwards [hE ε hε] with x hx
  obtain ⟨N,hn,hw,_⟩ := hx
  exact ⟨N,hn,hw⟩

theorem detects_iff_negative : detects E ↔ sees E (-1) := by
  constructor
  · intro hE
    apply sees_of_tests
    intro η hη L
    obtain ⟨X,hX⟩ := hE η hη L
    exact eventually_atTop.mpr ⟨X,fun x hx => hX x hx (-1) (by norm_num)⟩
  · intro hE η hη L
    have hh := tests_of_sees (positive_of_dense (dense_of_sees hE)) η hη L
    obtain ⟨X,hX⟩ := eventually_atTop.mp (hh.and (tests_of_sees hE η hη L))
    refine ⟨X,fun x hx v hv => ?_⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hv with h|h
    · subst v
      exact (hX _ hx).1
    · subst v
      exact (hX _ hx).2

theorem growth_of_negative {α s : ℝ} (hα : Irrational α) (hs : |s|=1)
    (hE : sees E (-1)) : growth α s E = 3/2*(1-2*rho α) :=
  growth_of_tests hα hs (detects_iff_negative.mpr hE)

end

end ExactResults.PowerWindows
