module

public import ExactResults.PowerWindows

/-!
# The larger exponent on a logarithmically dense set of integers

Positive kernel tests suffice since the direction can be selected after
choosing a rational approximation. No bound on consecutive ratios is needed.
-/

@[expose] public section

namespace ExactResults.LogDense

open Real Filter DivisorBlocks BlockBound ResonantBlock
open ApproximationOrder PowerEnvelope GrowthParameters SignedGroups DenseSamples GridGrowth
open SampleTests PowerWindows

noncomputable section

variable {E : Set ℕ} {α a b K u : ℝ}

lemma along_dense (hE : logDense E) : (along E).NeBot := by
  rw [along,inf_principal_neBot_iff]
  intro U hU
  obtain ⟨L,hL⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, n ∈ U from hU)
  obtain ⟨x,N,he,_,hn,_⟩ :=
    (tests_of_sees (positive_of_dense hE) 1 one_pos L).exists
  exact ⟨N,hL N hn,he⟩

lemma absolute_frequent (hα : Irrational α) (hE : logDense E)
    (hK : admissible α a K) (hb : rho α < b) (hb' : b ≤ 1/2) :
    ∃ᶠ N : ℕ in along E, (N:ℝ)^rate b/2 ≤ |S α N| +
      480*gain (K*16^gamma a)*((height N:ℝ)+1)^3*(N:ℝ)^loss a b := by
  refine selective_bound hα (fun z => |z|) ?_ hK hb hb'
  intro η hη L
  obtain ⟨X,hX⟩ := eventually_atTop.mp (tests_of_sees (positive_of_dense hE) η hη L)
  refine ⟨X,fun x hx q => ⟨signAt α (nearest α q),sign_abs _ _,?_,?_⟩⟩
  · intro z
    apply (le_abs_self _).trans_eq
    rw [abs_mul,sign_abs,one_mul]
  · have hs : signAt α (nearest α q)*signAt α (nearest α q)=1 := by
      rw [←sq,←sq_abs,sign_abs]
      norm_num
    simp only [hs]
    exact hX x hx

lemma absolute_bound (hα : Irrational α)
    (hu : max (growth α 1 E) (growth α (-1) E) < u) :
    ∀ᶠ N : ℕ in along E, |S α N| ≤ (N:ℝ)^u := by
  obtain ⟨hp,hm⟩ := max_lt_iff.mp hu
  have he := eventually_lt_of_limsup_lt hp (value_bounded hα (by norm_num : |(1:ℝ)|=1) E)
  have hf := eventually_lt_of_limsup_lt hm (value_bounded hα (by norm_num : |(-1:ℝ)|=1) E)
  have hn := (eventually_gt_atTop 1).filter_mono (show along E ≤ atTop from inf_le_left)
  filter_upwards [he,hf,hn] with N h₁ h₂ hl
  have hw := (value_le_iff hl).mp h₁.le
  have ht := (value_le_iff hl).mp h₂.le
  rw [one_mul] at hw
  rw [neg_one_mul] at ht
  rw [abs_le]
  constructor
  · linarith [le_max_left (-S α N) 0]
  · linarith [le_max_left (S α N) 0]

theorem larger_lower (hα : Irrational α) (hE : logDense E) :
    rate (rho α) ≤ max (growth α 1 E) (growth α (-1) E) := by
  have := along_dense hE
  by_contra! hh
  obtain ⟨u,hu,hr⟩ := exists_between hh
  have hρ : rho α < 1/2 := by
    have he : 0 ≤ growth α 1 E :=
      le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall (value_nonneg α 1)))
        (value_bounded hα (by norm_num) E)
    have hf := le_max_left (growth α 1 E) (growth α (-1) E)
    unfold rate at hr
    linarith
  obtain ⟨a,K,b,hK,hb,hb',h₁,h₂⟩ := choose_lower hα hρ hr
  have hk : 0 < K := by linarith [hK.1]
  have hg := gain_pos (by positivity : 0 < K*16^gamma a)
  have h₃ := absorb_height (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ)<1/4) h₁
  have h₄ := absorb_height (by positivity : 0 ≤ 480*gain (K*16^gamma a))
    (by norm_num : (0:ℝ)<1/4) h₂
  have hf := (h₃.and h₄).filter_mono (show along E ≤ atTop from inf_le_left)
  obtain ⟨N,hg',ht,ha,hw⟩ := ((absolute_frequent hα hE hK hb hb').and_eventually
    ((absolute_bound hα hu).and hf)).exists
  have hm : 1 ≤ ((height N:ℝ)+1)^3 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (height N)])
  have hx := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (Nat.cast_nonneg N) u)
  linarith

theorem larger_of_dense (hα : Irrational α) (hE : logDense E) :
    max (growth α 1 E) (growth α (-1) E) = 3/2*(1-2*rho α) := by
  have := along_dense hE
  exact le_antisymm (max_le (growth_upper hα (by norm_num)) (growth_upper hα (by norm_num)))
    (larger_lower hα hE)

end

end ExactResults.LogDense
