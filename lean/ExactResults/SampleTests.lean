module

public import ExactResults.GridGrowth
public import ExactResults.IntegralCopies

/-!
# Moving phases on an arbitrary set of lengths

A test supplies, for every sufficiently large scale x, a length N from
the set at which N/x and the signed sine integral have only subpower
losses. Both signs are tested, possibly at different lengths.
-/

@[expose] public section

namespace ExactResults.SampleTests

open Real Finset Filter DivisorBlocks BlockBound ResonantBlock FractionCopies KernelIntegral
open ApproximationOrder PowerEnvelope SignedGroups DenseSamples GridGrowth IntegralCopies

noncomputable section

def detects (E : Set ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ L : ℕ, ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ v : ℝ, |v|=1 →
    ∃ N ∈ E, 1 ≤ N ∧ L ≤ N ∧ 1/(N:ℝ)^η ≤ (N:ℝ)/x ∧ (N:ℝ)/x ≤ (N:ℝ)^η ∧
      1/(N:ℝ)^η ≤ v*transform ((N:ℝ)/x)

variable {E : Set ℕ} {N q : ℕ} {α s a b K C η u : ℝ}

lemma detects_neBot (hE : detects E) : (along E).NeBot := by
  rw [along,inf_principal_neBot_iff]
  intro U hU
  obtain ⟨L,hL⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, n ∈ U from hU)
  obtain ⟨X,hX⟩ := hE 1 one_pos L
  obtain ⟨N,he,_,hn,_⟩ := hX X le_rfl 1 (by norm_num)
  exact ⟨N,hL N hn,he⟩

lemma detect_main (hn : 0 < N) (hq : 0 < q) (hc : 1 ≤ C)
    (h : (q:ℝ)*C ≤ (N:ℝ)^b) :
    (N:ℝ)^rate b/2 ≤ gain (N:ℝ)/(q:ℝ)^3*(1/C)/2 := by
  have hp : 0 < C := by linarith
  have ht : 0 < (N:ℝ) := by positivity
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [rate,show 3/2*(1-2*b)=3/2*1-b*(↑(3:ℕ):ℝ) by norm_num; ring,
    Real.rpow_sub ht,Real.rpow_mul_natCast ht.le,←gain_pow ht,Real.rpow_one,
    ←mul_div_mul_comm,mul_one]
  apply div_le_div_of_nonneg_left (gain_nonneg ht.le) (by positivity)
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h 3)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hc (by decide)) (by positivity)

lemma detect_bound (hα : Irrational α) (hs : |s|=1) (hK : admissible α a K)
    (hn : 0 < N) (hq : 0 < q) (hc : 1 ≤ C) (he : (q:ℝ)*C ≤ (N:ℝ)^b)
    (hN : 76*C^2*q ≤ (N:ℝ)) (hu : (N:ℝ)*gap α q ≤ C)
    (hm : 1/C ≤ s*signAt α (nearest α q)*transform ((N:ℝ)*gap α q)) :
    (N:ℝ)^rate b/2 ≤ s*S α N +
      480*gain (K*16^gamma a)*((height N:ℝ)+1)^3*(N:ℝ)^loss a b := by
  apply (detect_main hn hq hc he).trans
  apply (signed_family hs hc hq hN hu hm).trans
  apply (signed_error hs hn _).trans
  have hw : (q:ℝ)*C ≤ 8*(N:ℝ)^b := by linarith [show 0 < (N:ℝ)^b by positivity]
  exact add_le_add le_rfl (range_error hα hK hq hn hc hw hu (height_ge N))

lemma power_size (hn : 1 ≤ N) (hq : 0 < q) (hu : 0 < u) (hb : u < b) (hb' : b ≤ 1/2)
    (hη : η = (b-u)/4) (hx : (q:ℝ)^(1/u) ≤ (N:ℝ)*(N:ℝ)^η) :
    (q:ℝ)*(N:ℝ)^η ≤ (N:ℝ)^b := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hd : 0 < (N:ℝ) := by linarith
  have he := Real.rpow_le_rpow (by positivity) hx hu.le
  rw [one_div,Real.rpow_inv_rpow (by positivity) hu.ne',
    Real.mul_rpow hd.le (by positivity),←Real.rpow_mul hd.le,←Real.rpow_add hd] at he
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (N:ℝ)^η)).trans
  rw [←Real.rpow_add hd]
  apply Real.rpow_le_rpow_of_exponent_le hp
  nlinarith

lemma power_large (hn : 1 ≤ N) (hη : η ≤ 1/4) (hb : b ≤ 1/2)
    (hx : (q:ℝ)*(N:ℝ)^η ≤ (N:ℝ)^b) (hl : 76 ≤ (N:ℝ)^(1/4:ℝ)) :
    76*((N:ℝ)^η)^2*q ≤ (N:ℝ) := by
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hd : 0 < (N:ℝ) := by linarith
  calc
    _ = 76*(N:ℝ)^η*((q:ℝ)*(N:ℝ)^η) := by ring
    _ ≤ (N:ℝ)^(1/4:ℝ)*(N:ℝ)^η*(N:ℝ)^b :=
      mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity)) hx (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_add hd,←Real.rpow_add hd]
      exact (Real.rpow_le_rpow_of_exponent_le hp
        (show 1/4+η+b ≤ 1 by linarith)).trans_eq (Real.rpow_one _)

lemma power_eventually {t : ℝ} (ht : 0 < t) (u : ℝ) :
    ∃ L : ℕ, ∀ N : ℕ, L ≤ N → u ≤ (N:ℝ)^t := by
  have he := (tendsto_rpow_atTop ht).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact eventually_atTop.mp (he.eventually (eventually_ge_atTop u))

lemma good_approximation (hα : Irrational α) (hu : rho α < u) (hu' : u < 1) (X : ℝ) :
    ∃ q : ℕ, 0 < q ∧ X ≤ 1/gap α q ∧ (q:ℝ)^(1/u) ≤ 1/gap α q := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt X
  obtain ⟨q,hp,hq,p,he⟩ := below_order hα hu Q
  have hx := (rho_range hα).1.trans_lt hu
  have hx' := gap_pos hα q
  have hh : (q:ℝ)^(1/u) ≤ 1/gap α q := by
    rw [Real.rpow_neg (by positivity),←one_div,lt_div_iff₀ (by positivity)] at he
    rw [le_div_iff₀ hx',mul_comm]
    exact (mul_le_mul_of_nonneg_right (gap_min α hp p) (by positivity)).trans he.le
  have hd : X ≤ q := hQ.le.trans (by exact_mod_cast hq)
  have hg : (q:ℝ) ≤ (q:ℝ)^(1/u) := by
    exact (Real.rpow_one (q:ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hp) (by rw [le_div_iff₀ hx]; linarith))
  exact ⟨q,hp,hd.trans (hg.trans hh),hh⟩

lemma selective_bound (hα : Irrational α) (F : ℝ → ℝ)
    (hE : ∀ η : ℝ, 0 < η → ∀ L : ℕ, ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      ∃ s : ℝ, |s|=1 ∧ (∀ z : ℝ, s*z ≤ F z) ∧
        ∃ N ∈ E, 1 ≤ N ∧ L ≤ N ∧ 1/(N:ℝ)^η ≤ (N:ℝ)/x ∧ (N:ℝ)/x ≤ (N:ℝ)^η ∧
          1/(N:ℝ)^η ≤ s*signAt α (nearest α q)*transform ((N:ℝ)/x))
    (hK : admissible α a K) (hb : rho α < b) (hb' : b ≤ 1/2) :
    ∃ᶠ N : ℕ in along E, (N:ℝ)^rate b/2 ≤ F (S α N) +
      480*gain (K*16^gamma a)*((height N:ℝ)+1)^3*(N:ℝ)^loss a b := by
  obtain ⟨u,hu,hub⟩ := exists_between hb
  have hu' := (rho_range hα).1.trans_lt hu
  let η := (b-u)/4
  have hp : 0 < η := by unfold η; linarith
  obtain ⟨L,hL⟩ := power_eventually (show (0:ℝ)<1/4 by norm_num) 76
  rw [along,frequently_inf_principal,frequently_atTop]
  intro M
  obtain ⟨X,hX⟩ := hE η hp (max L M)
  obtain ⟨q,hq,hx,he⟩ := good_approximation hα hu (by linarith) X
  obtain ⟨s,hs,hg,N,heN,hn,hn',hl,ht,hm⟩ := hX _ hx q
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn'
  have hC := Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ N) hp.le
  have hw : 1/gap α q ≤ (N:ℝ)*(N:ℝ)^η := by
    rw [div_le_div_iff₀ (by positivity) (by have := gap_pos hα q; positivity),one_mul] at hl
    exact hl
  have hv := power_size hn hq hu' hub hb' (show η=(b-u)/4 by rfl) (he.trans hw)
  have hz := power_large hn (show η ≤ 1/4 by unfold η; linarith) hb' hv (hL _ h₁)
  rw [one_div (gap α q),div_inv_eq_mul] at ht hm
  exact ⟨N,h₂,heN,(detect_bound hα hs hK hn hq hC hv hz ht hm).trans
    (add_le_add (hg _) le_rfl)⟩

theorem detect_frequent (hα : Irrational α) (hs : |s|=1) (hE : detects E)
    (hK : admissible α a K) (hb : rho α < b) (hb' : b ≤ 1/2) :
    ∃ᶠ N : ℕ in along E, (N:ℝ)^rate b/2 ≤ s*S α N +
      480*gain (K*16^gamma a)*((height N:ℝ)+1)^3*(N:ℝ)^loss a b := by
  refine selective_bound hα (fun z => s*z) ?_ hK hb hb'
  intro η hη L
  obtain ⟨X,hX⟩ := hE η hη L
  exact ⟨X,fun x hx q => ⟨s,hs,fun _ => le_rfl,hX x hx (s*signAt α (nearest α q))
    (by rw [abs_mul,hs,sign_abs,one_mul])⟩⟩

theorem growth_of_tests (hα : Irrational α) (hs : |s|=1) (hE : detects E) :
    growth α s E = 3/2*(1-2*rho α) := by
  have := detects_neBot hE
  refine le_antisymm (growth_upper hα hs) (growth_lower hα hs ?_)
  intro a K b hK hb hb'
  apply (detect_frequent hα hs hE hK hb hb').mono
  intro N hn
  apply le_trans _ hn
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

end

end ExactResults.SampleTests
