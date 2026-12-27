module

public import ExactResults.IntegralSigns

/-!
# A sampling ratio from a negative interval of the kernel

Whenever a closed interval of strict negativity has endpoint ratio R,
a grid meeting every sufficiently late interval [x/R,x] detects both
signs. This theorem uses the actual real integral and its continuity.
Identifying the widest connected component is a separate question.
-/

@[expose] public section

namespace ExactResults.RatioCriterion

open Real Filter Set intervalIntegral KernelIntegral ApproximationOrder SampleTests GridGrowth

noncomputable section

def covers (E : Set ℕ) (R : ℝ) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∃ N ∈ E, x/R ≤ (N:ℝ) ∧ (N:ℝ) ≤ x

def negativeRatios : Set ℝ :=
  {R | 1 < R ∧ ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Set.Icc (b/R) b, transform t < 0}

variable {E : Set ℕ} {α R v t s b : ℝ}

lemma transform_lipschitz (s t : ℝ) : |transform s-transform t| ≤ 8*|s-t| := by
  rw [transform,transform,←integral_sub (integrand_int _ _ _) (integrand_int _ _ _),
    ←Real.norm_eq_abs]
  apply le_trans (b:=8*|s-t| * |(1:ℝ)-0|) _ (by simp)
  apply norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  have hn := hx.1.le
  rw [Real.norm_eq_abs,integrand,integrand,←mul_sub,abs_mul,
    abs_of_nonneg (mul_nonneg hn (root_ge x))]
  apply (mul_le_of_le_one_left (abs_nonneg _) (bump_unit hn)).trans
  apply (Real.abs_sin_sub_sin_le _ _).trans
  rw [show 2*π*s*x-2*π*t*x=2*π*x*(s-t) by ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*π*x)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le,Real.pi_le_four]

lemma transform_continuous : Continuous transform := by
  have hl : LipschitzWith 8 transform := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,Real.dist_eq]
    norm_num
    exact transform_lipschitz _ _
  exact hl.continuous

lemma early_positive (ht : 0 < t) (hu : t ≤ 1/4) : 0 < transform t := by
  apply integral_pos zero_lt_one (integrand_continuous t).continuousOn
  · intro x hx
    have hp := hx.1
    have hn : 0 ≤ 2*π*t*x := by positivity
    exact mul_nonneg (mul_nonneg hp.le (root_ge _))
      (Real.sin_nonneg_of_nonneg_of_le_pi hn (by
        linarith [mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ 2*π*t),
          mul_le_mul_of_nonneg_left hu pi_pos.le,pi_pos]))
  refine ⟨1/2,by constructor <;> norm_num,?_⟩
  unfold integrand root
  exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left hu pi_pos.le,pi_pos]))

lemma sign_margin (hR : 1 < R) (hb : 0 < b)
    (h : ∀ t ∈ Set.Icc (b/R) b, 0 < v*transform t) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (b/R) b, c ≤ v*transform t := by
  have hi : (Set.Icc (b/R) b).Nonempty :=
    nonempty_Icc.mpr (div_le_self hb.le hR.le)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn hi
    ((continuous_const (y:=v)).mul transform_continuous).continuousOn
  exact ⟨_,h t ht,isMinOn_iff.mp hm⟩

def testAt (E : Set ℕ) (η : ℝ) (L : ℕ) (x v : ℝ) : Prop :=
  ∃ N ∈ E, 1 ≤ N ∧ L ≤ N ∧ 1/(N:ℝ)^η ≤ (N:ℝ)/x ∧ (N:ℝ)/x ≤ (N:ℝ)^η ∧
    1/(N:ℝ)^η ≤ v*transform ((N:ℝ)/x)

lemma ratio_test (hR : 1 < R) (hE : covers E R) (hb : 0 < b)
    (h : ∀ t ∈ Set.Icc (b/R) b, 0 < v*transform t)
    {η : ℝ} (hη : 0 < η) (L : ℕ) :
    ∀ᶠ x : ℝ in atTop, testAt E η L x v := by
  obtain ⟨c,hc,hc'⟩ := sign_margin hR hb h
  obtain ⟨X,hX⟩ := hE
  have hr : 0 < R := by linarith
  obtain ⟨M,hM⟩ := power_eventually hη (max b (max (1/c) (1/(b/R))))
  let A : ℕ := max 1 (max L M)
  have hA : (1:ℝ) ≤ A := by exact_mod_cast (le_max_left 1 (max L M))
  apply eventually_atTop.mpr
  refine ⟨max X ((A:ℝ)*R)/b,fun x hx => ?_⟩
  rw [div_le_iff₀ hb,max_le_iff] at hx
  have hx' : 0 < x := pos_of_mul_pos_left
    ((by positivity : 0 < (A:ℝ)*R).trans_le hx.2) hb.le
  obtain ⟨N,hN,hl,hu⟩ := hX (x*b) hx.1
  have hn : A ≤ N := by
    have hw := ((le_div_iff₀ hr).mpr hx.2).trans hl
    exact_mod_cast hw
  obtain ⟨hp,hg⟩ := max_le_iff.mp hn
  obtain ⟨hL,hm⟩ := max_le_iff.mp hg
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hM N hm)
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  have hs : (N:ℝ)/x ∈ Set.Icc (b/R) b := by
    constructor
    · rw [div_le_iff₀ hr] at hl
      rw [div_le_div_iff₀ hr hx']
      linarith
    · rw [div_le_iff₀ hx',mul_comm]
      exact hu
  refine ⟨N,hN,hp,hL,le_trans ?_ hs.1,hs.2.trans h₁,le_trans ?_ (hc' _ hs)⟩
  · rw [div_le_iff₀ (by positivity)] at h₄
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact h₄
  · rw [div_le_iff₀ hc] at h₃
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact h₃

theorem detect_ratio (hR : R ∈ negativeRatios) (hE : covers E R) : detects E := by
  obtain ⟨hr,b,hb,h⟩ := hR
  intro η hη L
  have he : ∀ t ∈ Set.Icc ((1/4:ℝ)/R) (1/4), 0 < 1*transform t := by
    intro t ht
    rw [one_mul]
    have : 0 < R := by linarith
    exact early_positive (lt_of_lt_of_le (by positivity) ht.1) ht.2
  have hf : ∀ t ∈ Set.Icc (b/R) b, 0 < -1*transform t := by
    intro t ht
    rw [neg_one_mul]
    exact neg_pos.mpr (h t ht)
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((ratio_test hr hE (by norm_num) he hη L).and
    (ratio_test hr hE hb hf hη L))
  refine ⟨X,fun x hx v hv => ?_⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hv with h|h
  · subst v
    exact (hX _ hx).1
  · subst v
    exact (hX _ hx).2

theorem ratio_growth (hα : Irrational α) (hs : |s|=1)
    (hR : R ∈ negativeRatios) (hE : covers E R) :
    growth α s E = 3/2*(1-2*rho α) :=
  growth_of_tests hα hs (detect_ratio hR hE)

lemma concrete_ratio : 1/(1-PhaseRounding.tol) ∈ negativeRatios := by
  refine ⟨by norm_num [PhaseRounding.tol],1,one_pos,?_⟩
  intro t ht
  have hl := ht.1
  rw [one_div_one_div] at hl
  exact lt_of_le_of_lt (IntegralSigns.negative hl ht.2) (by norm_num)

lemma inside_component {a : ℝ} (hR : 1 < R) (ha : 0 < a)
    (hl : a*R < b) (h : ∀ t ∈ Set.Ioo a b, transform t < 0) :
    R ∈ negativeRatios := by
  obtain ⟨y,hy,hy'⟩ := exists_between hl
  have hr : 0 < R := by linarith
  have hp : 0 < y := (by positivity : 0 < a*R).trans hy
  exact ⟨hR,y,hp,fun t ht =>
    h t ⟨((lt_div_iff₀ hr).mpr hy).trans_le ht.1,ht.2.trans_lt hy'⟩⟩

theorem below_ratio (hα : Irrational α) (hs : |s|=1) (hR : 1 < R) (hE : covers E R)
    {a : ℝ} (ha : 0 < a) (hl : R < b/a) (h : ∀ t ∈ Set.Ioo a b, transform t < 0) :
    growth α s E = 3/2*(1-2*rho α) := by
  rw [lt_div_iff₀ ha,mul_comm] at hl
  exact ratio_growth hα hs (inside_component hR ha hl h) hE

end

end ExactResults.RatioCriterion
