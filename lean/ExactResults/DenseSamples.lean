module

public import ExactResults.SignedGroups
public import ExactResults.ResonantScales

/-!
# Finding prescribed signs in a set of sample lengths

Every sufficiently large multiplicative window of the stated width
contains a sample. No enumeration, monotonicity assumption on a sequence,
or asymptotic density of the set is needed.
-/

@[expose] public section

namespace ExactResults.DenseSamples

open Real Filter DivisorBlocks BlockBound ResonantBlock PhaseRounding SignedGroups
open ApproximationOrder PowerEnvelope ResonantScales

noncomputable section

def hits (E : Set ℕ) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∃ N ∈ E, (1-tol)*x ≤ (N:ℝ) ∧ (N:ℝ) ≤ x

def along (E : Set ℕ) : Filter ℕ := atTop ⊓ 𝓟 E

variable {E : Set ℕ} {α s a b K : ℝ} {q : ℕ}

lemma hits_univ : hits Set.univ := by
  refine ⟨16777216,fun x hx => ⟨⌊x⌋₊,Set.mem_univ _,?_,Nat.floor_le (by linarith)⟩⟩
  rw [tol]
  linarith [Nat.lt_floor_add_one x]

lemma along_neBot (hE : hits E) : (along E).NeBot := by
  obtain ⟨X,hX⟩ := hE
  rw [along,inf_principal_neBot_iff]
  intro U hU
  obtain ⟨L,hL⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, n ∈ U from hU)
  obtain ⟨N,hN,hl,_⟩ := hX (max X (2*L)) (le_max_left _ _)
  refine ⟨N,hL _ ?_,hN⟩
  rw [tol] at hl
  have he : (L:ℝ) ≤ N := by
    linarith [le_max_right X (2*L),Nat.cast_nonneg (α:=ℝ) L]
  exact_mod_cast he

lemma approximation_size (hb : 0 < b) (hu : b ≤ 1/2) (hq : 134217728 ≤ q)
    {p : ℤ} (he : |α-(p:ℝ)/q| < (q:ℝ)^(-(1/b))) :
    (q:ℝ)^(1/b)*gap α q < 1 ∧ 134217728*(q:ℝ) ≤ (q:ℝ)^(1/b) := by
  have hp : 0 < q := by omega
  rw [Real.rpow_neg (by positivity),←one_div,lt_div_iff₀ (by positivity)] at he
  constructor
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (gap_min α hp p) (by positivity)).trans_lt he
  · have hd : (134217728:ℝ) ≤ q := by exact_mod_cast hq
    calc
      _ ≤ (q:ℝ)^(2:ℝ) := by rw [Real.rpow_two]; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by rw [le_div_iff₀ hb]; linarith)

lemma sample_choice (hα : Irrational α) (hE : hits E) (s : ℝ)
    (hb : rho α < b) (hu : b ≤ 1/2) :
    ∃ᶠ N : ℕ in along E, ∃ q : ℕ, 0 < q ∧ 16777216*q ≤ N ∧ (q:ℝ) ≤ 8*(N:ℝ)^b ∧
      (1-tol)*target α s q ≤ (N:ℝ)*gap α q ∧ (N:ℝ)*gap α q ≤ target α s q := by
  obtain ⟨X,hX⟩ := hE
  obtain ⟨Q,hQ⟩ := exists_nat_gt X
  have hb' := ((rho_range hα).1.trans_lt hb)
  rw [along,frequently_inf_principal,frequently_atTop]
  intro M
  obtain ⟨q,hp,hq,p,he⟩ := below_order hα hb (max 134217728 (max Q M))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hq
  obtain ⟨hq',hm⟩ := max_le_iff.mp h₂
  obtain ⟨h₃,h₄⟩ := approximation_size hb' hu h₁ he
  have ht := gap_pos hα q
  have h₅ := (mul_le_mul_of_nonneg_right h₄ ht.le).trans_lt h₃
  have hx : X ≤ target α s q/gap α q := by
    apply le_trans (hQ.le.trans (by exact_mod_cast hq' : (Q:ℝ) ≤ q))
    rw [le_div_iff₀ ht]
    linarith [(target_range α s q).1]
  obtain ⟨N,hn,hl,hh⟩ := hX _ hx
  rw [←mul_div_assoc,div_le_iff₀ ht] at hl
  rw [le_div_iff₀ ht] at hh
  have h₆ : (q:ℝ)^(1/b) ≤ 8*(N:ℝ) := by
    apply le_of_mul_le_mul_right _ ht
    linarith [(window_range hl hh).1]
  have hN : 16777216*q ≤ N := by
    have : 16777216*(q:ℝ) ≤ N := by linarith
    exact_mod_cast this
  refine ⟨N,by omega,hn,q,hp,hN,?_,hl,hh⟩
  have hy := Real.rpow_le_rpow (by positivity) h₆ hb'.le
  rw [one_div,Real.rpow_inv_rpow (by positivity) hb'.ne',Real.mul_rpow
    (by norm_num) (Nat.cast_nonneg N)] at hy
  have hw : (8:ℝ)^b ≤ 8 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 8) (show b ≤ 1 by linarith)
  exact hy.trans (mul_le_mul_of_nonneg_right hw (by positivity))

lemma frequent_signed (hα : Irrational α) (hE : hits E) (hs : |s|=1)
    (hK : admissible α a K) (hb : rho α < b) (hu : b ≤ 1/2) :
    ∃ᶠ N : ℕ in along E, (N:ℝ)^rate b/134217728 ≤ s*S α N +
      480*gain (K*16^gamma a)*((height N:ℝ)+1)^3*(N:ℝ)^loss a b := by
  apply (sample_choice hα hE s hb hu).mono
  rintro N ⟨q,hq,hn,he,hl,ht⟩
  exact signed_bound hα hs hK hq hn he hl ht

end

end ExactResults.DenseSamples
