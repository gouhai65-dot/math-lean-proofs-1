module

public import ExactResults.FractionCopies
public import ExactResults.PowerEnvelope

/-!
# A signed lower bound on either of two time intervals

When the phase has made between one eighth and one quarter of a turn,
all the copies have the original sign. As it approaches one full turn
they have a net contribution of the opposite sign.
-/

@[expose] public section

namespace ExactResults.SignedGroups

open Real Finset DivisorBlocks BlockBound ResonantBlock PhaseRounding FractionCopies
open ApproximationOrder PowerEnvelope

noncomputable section

def height (N : ℕ) := Nat.log 2 N+1

def target (α s : ℝ) (q : ℕ) : ℝ :=
  if s=signAt α (nearest α q) then 1/4 else 1

variable {α s a b K : ℝ} {q N : ℕ}

lemma height_ge (N : ℕ) : N ≤ 2^height N :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) N).le

lemma target_range (α s : ℝ) (q : ℕ) : 1/4 ≤ target α s q ∧ target α s q ≤ 1 := by
  unfold target
  split <;> norm_num

lemma window_range (hl : (1-tol)*target α s q ≤ (N:ℝ)*gap α q)
    (hu : (N:ℝ)*gap α q ≤ target α s q) :
    1/8 ≤ (N:ℝ)*gap α q ∧ (N:ℝ)*gap α q ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := target_range α s q
  rw [tol] at hl
  exact ⟨by linarith,hu.trans h₂⟩

lemma family_positive (hq : 0 < q) (hn : 8*q ≤ N)
    (hl : 1/8 ≤ (N:ℝ)*gap α q) (hu : (N:ℝ)*gap α q ≤ 1/4) :
    gain (N:ℝ)/(262144*(q:ℝ)^3) ≤
      ∑ d ∈ family α N (nearest α q), signAt α (nearest α q)*block α N d := by
  have hm : q ∈ family α N (nearest α q) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,by omega⟩,rfl⟩
  apply le_trans _ (single_le_sum (fun _ hd => block_nonneg (mem_filter.mp hd).2 hu) hm)
  apply le_trans _ (block_lower hq hn hl hu)
  exact div_le_div_of_nonneg_left (gain_nonneg (by positivity)) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

lemma family_target (hs : |s|=1) (hq : 0 < q) (hn : 16777216*q ≤ N)
    (hl : (1-tol)*target α s q ≤ (N:ℝ)*gap α q)
    (hu : (N:ℝ)*gap α q ≤ target α s q) :
    gain (N:ℝ)/(262144*(q:ℝ)^3) ≤
      ∑ d ∈ family α N (nearest α q), s*block α N d := by
  have h := (window_range hl hu).1
  by_cases he : s=signAt α (nearest α q)
  · rw [target,ite_eq_left he] at hu
    rw [he]
    exact family_positive hq (by omega) h hu
  rw [target,ite_eq_right he] at hl hu
  rw [mul_one] at hl
  have hf : s= -signAt α (nearest α q) :=
    (abs_eq_abs.mp (hs.trans (sign_abs α (nearest α q)).symm)).resolve_left he
  rw [hf]
  exact family_negative hq hn hl hu

lemma signed_error (hs : |s|=1) (hN : 0 < N) (r : ℚ) :
    (∑ d ∈ family α N r, s*block α N d) ≤
      s*S α N + ∑ d ∈ others α N r, |block α N d| := by
  have he : ∑ d ∈ family α N r, s*block α N d + ∑ d ∈ others α N r, s*block α N d = s*S α N := by
    rw [expansion α hN,mul_sum]
    exact sum_filter_add_sum_filter_not (Icc 1 N) (fun d => nearest α d = r)
      (fun d => s*block α N d)
  have hh : -∑ d ∈ others α N r, |block α N d| ≤ ∑ d ∈ others α N r, s*block α N d := by
    rw [←sum_neg_distrib]
    apply sum_le_sum
    intro d _
    have h := neg_abs_le (s*block α N d)
    rwa [abs_mul,hs,one_mul] at h
  linarith

lemma target_error (hs : |s|=1) (hq : 0 < q) (hn : 16777216*q ≤ N)
    (hl : (1-tol)*target α s q ≤ (N:ℝ)*gap α q)
    (hu : (N:ℝ)*gap α q ≤ target α s q) :
    gain (N:ℝ)/(262144*(q:ℝ)^3) ≤
      s*S α N + ∑ d ∈ others α N (nearest α q), |block α N d| := by
  exact (family_target hs hq hn hl hu).trans (signed_error hs (by omega) _)

theorem signed_bound (hα : Irrational α) (hs : |s|=1) (hK : admissible α a K)
    (hq : 0 < q) (hn : 16777216*q ≤ N) (he : (q:ℝ) ≤ 8*(N:ℝ)^b)
    (hl : (1-tol)*target α s q ≤ (N:ℝ)*gap α q)
    (hu : (N:ℝ)*gap α q ≤ target α s q) :
    (N:ℝ)^rate b/134217728 ≤ s*S α N +
      480*gain (K*16^gamma a)*((height N:ℝ)+1)^3*(N:ℝ)^loss a b := by
  have hN : 0 < N := by omega
  rw [show (134217728:ℝ)=262144*512 by norm_num]
  apply (general_main (by positivity) (by norm_num) hq he).trans
  apply (target_error hs hq hn hl hu).trans
  exact add_le_add le_rfl (general_error hα hK hq hN he (window_range hl hu).2 (height_ge N))

end

end ExactResults.SignedGroups
