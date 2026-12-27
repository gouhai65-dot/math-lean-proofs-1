module

public import ExactResults.DenseSamples
public import ExactResults.GrowthParameters

/-!
# Each signed exponent on a sufficiently dense grid

The hypothesis asks only that every sufficiently late real interval
[(1 − 2⁻²⁴)x,x] meet the sample set. This explicit width is sufficient
for the finite proof. In particular both signs attain the same exponent
when all positive integers are used.
-/

@[expose] public section

namespace ExactResults.GridGrowth

open Real Filter DivisorBlocks BlockBound PhaseRounding SignedGroups DenseSamples
open ApproximationOrder PowerEnvelope GrowthParameters
open scoped Topology

noncomputable section

variable {E : Set ℕ} {α s a b K u v C δ : ℝ} {N : ℕ}

lemma absorb_height (hC : 0 ≤ C) (hδ : 0 < δ) (h : u < v) :
    ∀ᶠ N : ℕ in atTop, C*((height N:ℝ)+1)^3*(N:ℝ)^u < δ*(N:ℝ)^v := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (absorb (by positivity : 0 ≤ 8*C) hδ h)
  apply eventually_atTop.mpr
  refine ⟨2^L,fun N hN => ?_⟩
  have hp : 0 < N := (by positivity : 0 < (2:ℕ)^L).trans_le hN
  let l := Nat.log 2 N
  have hl : L ≤ l := Nat.le_log_of_pow_le (by decide) hN
  have ht := hL l hl
  have hd := dy_pos l
  have hr : dy l ≤ (N:ℝ) := by unfold dy l; exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have hw : ((height N:ℝ)+1)^3 ≤ 8*((l:ℝ)+1)^3 := by
    have he : (height N:ℝ)+1 ≤ 2*((l:ℝ)+1) := by
      unfold height l
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)]
    linarith [pow_le_pow_left₀ (by positivity) he 3]
  have hx : 8*C*((l:ℝ)+1)^3 < δ*dy l^(v-u) := by
    rw [Real.rpow_sub hd,←mul_div_assoc,lt_div_iff₀ (by positivity)]
    exact ht
  have hy := hx.trans_le (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hd.le hr (sub_nonneg.mpr h.le)) hδ.le)
  rw [Real.rpow_sub (by positivity : (0:ℝ)<N),←mul_div_assoc,lt_div_iff₀ (by positivity)] at hy
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC)
    (Real.rpow_nonneg (Nat.cast_nonneg N) u)]

def value (α s : ℝ) (N : ℕ) := log (1+max (s*S α N) 0) / log (N:ℝ)
def growth (α s : ℝ) (E : Set ℕ) := limsup (value α s) (along E)

lemma value_nonneg (α s : ℝ) (N : ℕ) : 0 ≤ value α s N := by
  rcases Nat.eq_zero_or_pos N with h|h
  · simp [value,h]
  have he := le_max_right (s*S α N) 0
  exact div_nonneg (Real.log_nonneg (by linarith))
    (Real.log_nonneg (by exact_mod_cast h))

lemma value_le_iff (hn : 1 < N) :
    value α s N ≤ u ↔ 1+max (s*S α N) 0 ≤ (N:ℝ)^u := by
  have h := le_max_right (s*S α N) 0
  rw [value,div_le_iff₀ (Real.log_pos (by exact_mod_cast hn)),
    Real.le_rpow_iff_log_le (by linarith) (by positivity)]

lemma value_bound (hα : Irrational α) (hs : |s|=1) (hK : admissible α a K)
    (hu : rate a < u) (E : Set ℕ) : ∀ᶠ N in along E, value α s N ≤ u := by
  have hk : 0 < K := by linarith [hK.1]
  have hg := gain_pos hk
  have hr : 0 ≤ rate a := by unfold rate; linarith [hK.2.2.1]
  have he := absorb_height (by positivity : 0 ≤ 1+480*gain K) (by norm_num : (0:ℝ)<1) hu
  apply Eventually.filter_mono (show along E ≤ atTop from inf_le_left)
  refine ((eventually_gt_atTop 1).and he).mono ?_
  rintro N ⟨hn,ht⟩
  rw [value_le_iff hn]
  have hw : max (s*S α N) 0 ≤ |S α N| := by
    refine max_le ?_ (abs_nonneg _)
    apply (le_abs_self _).trans_eq
    rw [abs_mul,hs,one_mul]
  have hf := hw.trans (general_upper hα hK (by omega) (height_ge N))
  have hp := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (height N)] : 1 ≤ (height N:ℝ)+1) (n:=3))
    (Real.one_le_rpow (by exact_mod_cast hn.le : (1:ℝ) ≤ N) hr)
  linarith

lemma value_bounded (hα : Irrational α) (hs : |s|=1) (E : Set ℕ) :
    IsBoundedUnder (· ≤ ·) (along E) (value α s) :=
  isBoundedUnder_of_eventually_le
    (value_bound hα hs (admissible_zero α) (show rate 0 < 2 by norm_num [rate]) E)

lemma growth_upper (hα : Irrational α) (hs : |s|=1) [NeBot (along E)] :
    growth α s E ≤ rate (rho α) := by
  by_contra! hh
  obtain ⟨u,hr,hu⟩ := exists_between hh
  have he : ∀ᶠ a in 𝓝 (rho α), rate a < u :=
    (rate_cont _).eventually_lt continuousAt_const hr
  obtain ⟨a,K,hK,ha⟩ := choose_left hα he
  exact hu.not_ge (limsup_le_of_le (isCoboundedUnder_le_of_le (along E) (value_nonneg α s))
    (value_bound hα hs hK ha E))

lemma growth_lower (hα : Irrational α) (hs : |s|=1) [NeBot (along E)]
    (hfq : ∀ a K b : ℝ, admissible α a K → rho α < b → b ≤ 1/2 →
      ∃ᶠ N : ℕ in along E, (N:ℝ)^rate b/134217728 ≤ s*S α N +
        480*gain (K*16^gamma a)*((height N:ℝ)+1)^3*(N:ℝ)^loss a b) :
    rate (rho α) ≤ growth α s E := by
  have hf := value_bounded hα hs E
  by_contra! hh
  obtain ⟨u,hu,hr⟩ := exists_between hh
  have hρ : rho α < 1/2 := by
    have he : 0 ≤ growth α s E :=
      le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall (value_nonneg α s))) hf
    unfold rate at hr
    linarith
  obtain ⟨a,K,b,hK,hb,hb',h₁,h₂⟩ := choose_lower hα hρ hr
  have hk : 0 < K := by linarith [hK.1]
  have hg := gain_pos (by positivity : 0 < K*16^gamma a)
  have h₃ := absorb_height (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ)<1/268435456) h₁
  have h₄ := absorb_height (by positivity : 0 ≤ 480*gain (K*16^gamma a))
    (by norm_num : (0:ℝ)<1/268435456) h₂
  have he := ((eventually_gt_atTop 1).and (h₃.and h₄)).filter_mono
    (show along E ≤ atTop from inf_le_left)
  obtain ⟨N,hg',ht,hn,ha,hw⟩ := ((hfq a K b hK hb hb').and_eventually
    ((eventually_lt_of_limsup_lt hu hf).and he)).exists
  have hp := (value_le_iff hn).mp ht.le
  have hm : 1 ≤ ((height N:ℝ)+1)^3 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (height N)])
  have hx := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (Nat.cast_nonneg N) u)
  linarith [le_max_left (s*S α N) 0]

theorem signed_growth (hα : Irrational α) (hs : |s|=1) (hE : hits E) :
    growth α s E = 3/2*(1-2*rho α) := by
  have := along_neBot hE
  exact le_antisymm (growth_upper hα hs) (growth_lower hα hs
    fun _ _ _ => frequent_signed hα hE hs)

theorem all_integers (hα : Irrational α) (hs : |s|=1) :
    limsup (fun N : ℕ => log (1+max (s*S α N) 0)/log (N:ℝ)) atTop =
      3/2*(1-2*rho α) := by
  have he := signed_growth hα hs hits_univ
  rw [growth,along,principal_univ,inf_top_eq] at he
  exact he

end

end ExactResults.GridGrowth
