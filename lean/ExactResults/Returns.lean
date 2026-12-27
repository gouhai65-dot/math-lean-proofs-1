module

public import ExactResults.Records

/-!
# Return estimates for a radial envelope

The assumption on the observed sequence is the explicit four-term bound,
not a hypothesis on its return times. The analytic reduction to this bound
is separate. All sample coordinates and scales in this file are logarithmic.
-/

@[expose] public section

namespace ExactResults.Returns

open Real Filter ExactResults.Records

noncomputable section

variable {X U Y Z : ℕ → ℝ} {D E K γ : ℝ}

/-- Logarithmic samples are unbounded, nondecreasing and have bounded gaps. -/
structure Grid (Z : ℕ → ℝ) (D : ℝ) : Prop where
  mono : Monotone Z
  gap : ∀ k, Z (k+1) ≤ Z k + D
  high : ∀ t : ℝ, ∃ k, t < Z k

theorem Grid.hit (hg : Grid Z D) {n : ℕ} {t : ℝ} (ht : Z n ≤ t) :
    ∃ k, n ≤ k ∧ t ≤ Z k ∧ Z k ≤ t + D := by
  classical
  have ha := hg.high t
  let k := Nat.find ha
  have hk : t < Z k := Nat.find_spec ha
  have hn : n < k := lt_of_not_ge (fun h => hk.not_ge ((hg.mono h).trans ht))
  refine ⟨k,hn.le,hk.le,?_⟩
  have hp : k-1 < k := by omega
  have hq : Z (k-1) ≤ t := le_of_not_gt (Nat.find_min ha hp)
  have hr := hg.gap (k-1)
  rw [show k-1+1=k by omega] at hr
  linarith only [hq,hr]

theorem Grid.nonneg (hg : Grid Z D) : 0 ≤ D := by
  linarith only [hg.gap 0, hg.mono (show 0 ≤ 0+1 from Nat.zero_le _)]

/-- This condition is needed only between the starting scale X j and
the small-argument cutoff. There is no lower estimate or sign assumption. -/
def Envelope (X U Z Y : ℕ → ℝ) (E K γ : ℝ) : Prop :=
  ∀ j k t, t = Z k - 2*X j → 0 ≤ t → t ≤ U j →
    |Y k| ≤ K * (exp ((3/2-γ)*before U E j - γ*t) +
                  exp (5*t/2-U j) + exp (3*t/2-3*U j) + exp (-t/2))

/-- The cofinal version of return to zero. -/
def ZeroReturn (Y : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ k, n ≤ k ∧ |Y k| < ε

theorem four_bounds {u m t s : ℝ} (hK : 0 ≤ K)
    (hh : (3/2-γ)*m - γ*t ≤ s) (hc : 5*t/2-u ≤ s)
    (hf : 3*t/2-3*u ≤ s) (he : -t/2 ≤ s) :
    K * (exp ((3/2-γ)*m - γ*t) + exp (5*t/2-u) + exp (3*t/2-3*u) + exp (-t/2)) ≤
    4*K*exp s := by
  have h : exp ((3/2-γ)*m - γ*t) + exp (5*t/2-u) + exp (3*t/2-3*u) + exp (-t/2)
      ≤ 4*exp s := by
    linarith only [exp_le_exp.mpr hh, exp_le_exp.mpr hc, exp_le_exp.mpr hf,
      exp_le_exp.mpr he]
  linarith only [mul_le_mul_of_nonneg_left h hK]

theorem bounded_return (hg : Grid Z D) (hx : ∀ j, 0 ≤ X j) (hK : 0 ≤ K)
    (hγ : 15/14 ≤ γ) (hγ' : γ ≤ 3/2) (hen : Envelope X U Z Y E K γ)
    (hU : ∀ A : ℝ, ∃ i, A < U i) (n : ℕ) :
    ∃ k, n ≤ k ∧ |Y k| ≤ 4*K*exp (5*D/2) := by
  have hD := hg.nonneg
  obtain ⟨j,hj,hm⟩ := large_record hU E (max (5*D) (5*Z n))
  obtain ⟨hd,hz⟩ := max_lt_iff.mp hj
  obtain ⟨k,hk,hl,hr⟩ := hg.hit
    (show Z n ≤ 2*X j + 2*U j/5 by linarith only [hz,hd,hD,hx j])
  let t := Z k - 2*X j
  have ht : 2*U j/5 ≤ t := by unfold t; linarith only [hl]
  have ht' : t ≤ 2*U j/5+D := by unfold t; linarith only [hr]
  have hu : 0 ≤ U j := by linarith
  have h₀ : 0 ≤ t := by linarith
  refine ⟨k,hk,(hen j k t rfl h₀ (by linarith)).trans (four_bounds hK ?_ ?_ ?_ ?_)⟩
  · have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 3/2-γ by linarith)
    have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ γ by linarith)
    have h₃ := mul_le_mul_of_nonneg_right hγ hu
    linarith only [h₁,h₂,h₃,hD]
  all_goals linarith only [h₀,hu,hD,hd,ht']

theorem small_sample (hg : Grid Z D) (hx : ∀ j, 0 ≤ X j) (hK : 0 ≤ K)
    (hγ : 0 ≤ γ) (hen : Envelope X U Z Y E K γ)
    {B : ℝ} {n j : ℕ} (hd : D ≤ B) (hz : Z n ≤ B) (hu : 10*B ≤ U j)
    (hs : (1+2*γ)*B ≤ 2*γ*U j/5 - (3/2-γ)*before U E j) :
    ∃ k, n ≤ k ∧ |Y k| ≤ 4*K*exp (-B) := by
  have hb := hg.nonneg.trans hd
  obtain ⟨k,hk,hl,hr⟩ := hg.hit
    (show Z n ≤ 2*X j + 2*U j/5 - 2*B by linarith only [hz,hu,hb,hx j])
  let t := Z k - 2*X j
  have ht : 2*U j/5 - 2*B ≤ t := by unfold t; linarith only [hl]
  have ht' : t ≤ 2*U j/5 - B := by unfold t; linarith only [hr,hd]
  refine ⟨k,hk,(hen j k t rfl (by linarith) (by linarith)).trans (four_bounds hK ?_ ?_ ?_ ?_)⟩
  · linarith only [mul_le_mul_of_nonneg_left ht hγ,hs]
  all_goals linarith only [hu,hb,ht,ht']

theorem small_exponential (K A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ B, A ≤ B ∧ 4*K*exp (-B) < ε := by
  have hf := tendsto_exp_neg_atTop_nhds_zero.const_mul (4*K)
  rw [mul_zero] at hf
  exact ((eventually_ge_atTop A).and (hf.eventually (Iio_mem_nhds he))).exists

theorem above_threshold (hg : Grid Z D) (hx : ∀ j, 0 ≤ X j) (hK : 0 ≤ K)
    (hγ : 15/14 < γ) (hγ' : γ ≤ 3/2) (hen : Envelope X U Z Y E K γ)
    (hU : ∀ A : ℝ, ∃ i, A < U i) : ZeroReturn Y := by
  intro ε he n
  obtain ⟨B,hb,hε⟩ := small_exponential K (max D (Z n)) he
  have hd := max_le_iff.mp hb
  have hp : 0 < 7*γ/5-3/2 := by linarith
  obtain ⟨j,hj,hm⟩ := large_record hU E (max (10*B) ((1+2*γ)*B/(7*γ/5-3/2)))
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hj
  have hs : (1+2*γ)*B ≤ 2*γ*U j/5 - (3/2-γ)*before U E j := by
    linarith only [(div_lt_iff₀ hp).mp hv,
      mul_le_mul_of_nonneg_left hm (show 0 ≤ 3/2-γ by linarith)]
  obtain ⟨k,hk,hk'⟩ := small_sample hg hx hK (by linarith) hen hd.1 hd.2 hu.le hs
  exact ⟨k,hk,hk'.trans_lt hε⟩

/-- At the endpoint, failure of return gives a *uniform* bound on all
record jumps, even when the sequence of digit costs is unbounded. -/
theorem bounded_jumps (hg : Grid Z D) (hx : ∀ j, 0 ≤ X j) (hK : 0 ≤ K)
    (hE : 0 ≤ E) (hen : Envelope X U Z Y E K (15/14))
    (hnr : ¬ZeroReturn Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, U j ≤ before U E j + C := by
  unfold ZeroReturn at hnr
  push Not at hnr
  obtain ⟨ε,he,n,hn⟩ := hnr
  obtain ⟨B,hb,hε⟩ := small_exponential K (max D (Z n)) he
  obtain ⟨hd,hz⟩ := max_le_iff.mp hb
  have hp := hg.nonneg.trans hd
  refine ⟨10*B,by positivity,fun j => ?_⟩
  by_contra! hj
  have hm := hE.trans (before_base U E j)
  have hu : 10*B ≤ U j := by linarith only [hj,hm]
  have hs : (1+2*(15/14))*B ≤ 2*(15/14)*U j/5 - (3/2-15/14)*before U E j := by
    linarith only [hj,hp]
  obtain ⟨k,hk,hk'⟩ := small_sample hg hx hK (by norm_num) hen hd hz hu hs
  exact (hn k hk).not_gt (hk'.trans_lt hε)

theorem critical_growth (hg : Grid Z D) (hx : ∀ j, 0 ≤ X j) (hK : 0 ≤ K)
    (hE : 0 ≤ E) (hen : Envelope X U Z Y E K (15/14))
    (hm : Monotone X) (he : ∀ i, X i + U i - E ≤ X (i+1))
    (hnr : ¬ZeroReturn Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, U j ≤ E+C+√(2*C*(X j-X 0)) := by
  obtain ⟨C,hc,hj⟩ := bounded_jumps hg hx hK hE hen hnr
  exact ⟨C,hc,sqrt_bound hc hm he hj⟩

end

end ExactResults.Returns
