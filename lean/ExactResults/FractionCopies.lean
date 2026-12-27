module

public import ExactResults.PhaseRounding

/-!
# All copies of one fraction

On a fixed fraction the original denominators are distinct multiples of
the reduced denominator. A telescoping upper bound for the sum of the
reciprocal squares controls the total error from rounding their phases.
-/

@[expose] public section

namespace ExactResults.FractionCopies

open Real Finset DivisorBlocks BlockBound ResonantBlock PhaseRounding

noncomputable section

def family (α : ℝ) (N : ℕ) (r : ℚ) := (Icc 1 N).filter fun d => nearest α d=r

def inverseSquare (k : ℕ) : ℝ := 1/(k:ℝ)^2

variable {α : ℝ} {N q h : ℕ} {r : ℚ}

lemma reciprocal_diff (k : ℕ) :
    inverseSquare (k+1) ≤ (-2/((k:ℝ)+1+1)) - (-2/((k:ℝ)+1)) := by
  rw [inverseSquare,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) k]

lemma reciprocal_sum (N : ℕ) :
    ∑ k ∈ range (N+1), inverseSquare k ≤ 2 := by
  rw [sum_range_succ',show inverseSquare 0=0 by simp [inverseSquare],add_zero]
  let g := fun k : ℕ => -2/((k:ℝ)+1)
  calc
    _ ≤ ∑ k ∈ range N, (g (k+1)-g k) := by
      apply sum_le_sum
      intro k _
      simp only [g,Nat.cast_add,Nat.cast_one]
      exact reciprocal_diff k
    _ = g N-g 0 := sum_range_sub g N
    _ ≤ _ := by
      simp only [g,Nat.cast_zero]
      have he : 0 ≤ 2/((N:ℝ)+1) := by positivity
      rw [neg_div]
      linarith

lemma members (hh : h ∈ family α N r) :
    0 < h ∧ h ≤ N ∧ nearest α h=r ∧ r.den*copies α h=h := by
  obtain ⟨ht,he⟩ := mem_filter.mp hh
  exact ⟨(mem_Icc.mp ht).1,(mem_Icc.mp ht).2,he,by rw [←he,copies_eq]⟩

lemma sum_copies (α : ℝ) (N : ℕ) (r : ℚ) :
    ∑ h ∈ family α N r, inverseSquare (copies α h) ≤ 2 := by
  have hi : Set.InjOn (copies α) ↑(family α N r) := by
    intro h hh k hk he
    exact (members hh).2.2.2.symm.trans (by rw [he,(members hk).2.2.2])
  have hb : (family α N r).image (copies α) ⊆ range (N+1) := by
    intro k hk
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le ((copies_le _ _).trans (members hh).2.1))
  rw [←sum_image hi]
  exact (sum_le_sum_of_subset_of_nonneg hb
    (fun _ _ _ => by unfold inverseSquare; positivity)).trans (reciprocal_sum N)

lemma den_member (hq : 0 < q) (hn : 16777216*q ≤ N)
    (hu : (N:ℝ)*gap α q ≤ 1) :
    (nearest α q).den ∈ family α N (nearest α q) := by
  let r := nearest α q
  have hd := den_le α hq
  have hr : 0 < r.den := r.den_pos
  have hh : r.den ≤ q := hd
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,by omega⟩,?_⟩
  have hx : 16777216*(r.den:ℝ) ≤ N := by exact_mod_cast (show 16777216*r.den ≤ N by omega)
  have hf : 0 ≤ gap α q := abs_nonneg _
  have hg : (r.den:ℝ)*|α-(r.num:ℝ)/r.den| < 1/2 := by
    rw [←Rat.cast_def]
    change (r.den:ℝ)*gap α q < 1/2
    linarith [mul_le_mul_of_nonneg_right hx hf]
  exact (nearest_of_close hr hg).trans (Rat.num_div_den _)

lemma deviation_copy (hN : 0 < N) (hh : h ∈ family α N r) :
    gain (N:ℝ)/(h:ℝ)^3*deviation N h ≤
      gain (N:ℝ)/(r.den:ℝ)^3*deviation N r.den*inverseSquare (copies α h) := by
  obtain ⟨hp,_,_,he⟩ := members hh
  have hd := r.den_pos
  have hk : (1:ℝ) ≤ copies α h := by exact_mod_cast copies_ge α hp
  have hc : 0 < (copies α h:ℝ) := by linarith
  have hw : (h:ℝ)=(r.den:ℝ)*copies α h := by exact_mod_cast he.symm
  have hl : deviation N h ≤ deviation N r.den*copies α h := by
    rw [deviation,deviation,hw,←div_mul_eq_mul_div]
    linarith [mul_le_mul_of_nonneg_left hk tol_pos.le]
  have hg := gain_pos (by positivity : 0 < (N:ℝ))
  apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ gain (N:ℝ)/(h:ℝ)^3)).trans_eq
  rw [hw,inverseSquare]
  field_simp

lemma deviation_total (hN : 0 < N) (r : ℚ) (α : ℝ) :
    (∑ h ∈ family α N r, gain (N:ℝ)/(h:ℝ)^3*deviation N h) ≤
      gain (N:ℝ)/(r.den:ℝ)^3*deviation N r.den*2 := by
  have hn := deviation_nonneg N r.den
  have hg := gain_pos (by positivity : 0 < (N:ℝ))
  apply le_trans (sum_le_sum (fun _ hh => deviation_copy hN hh))
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_copies α N r) (by positivity)

lemma sum_ideal (hd : r.den ∈ family α N r) (hn : 16*r.den ≤ N) :
    gain (N:ℝ)/(131072*(r.den:ℝ)^3) ≤ - ∑ h ∈ family α N r, ideal N h := by
  rw [←sum_neg_distrib]
  apply (ideal_lower r.den_pos hn).trans
  exact single_le_sum (fun _ hh =>
    neg_nonneg.mpr (ideal_le (members hh).1 (members hh).2.1)) hd

lemma family_negative (hq : 0 < q) (hn : 16777216*q ≤ N)
    (hl : 1-tol ≤ (N:ℝ)*gap α q) (hu : (N:ℝ)*gap α q ≤ 1) :
    gain (N:ℝ)/(262144*(q:ℝ)^3) ≤
      ∑ h ∈ family α N (nearest α q), -signAt α (nearest α q)*block α N h := by
  let r := nearest α q
  have he : r.den ≤ q := den_le α hq
  have hd := r.den_pos
  have hp : 0 < N := by omega
  have h₁ := sum_ideal (den_member hq hn hu) (by change 16*r.den ≤ N; omega)
  have h₂ := deviation_total hp r α
  have h₃ : deviation N r.den ≤ 16*tol := by
    have hs : 16777216*(r.den:ℝ) ≤ N := by exact_mod_cast (show 16777216*r.den ≤ N by omega)
    rw [deviation,tol]
    have ht : (r.den:ℝ)/N ≤ 1/16777216 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hg := gain_pos (by positivity : 0 < (N:ℝ))
  have hc : (∑ h ∈ family α N r, signAt α r*block α N h) ≤
      (∑ h ∈ family α N r, ideal N h) + ∑ h ∈ family α N r, gain (N:ℝ)/(h:ℝ)^3*deviation N h := by
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro h hh
    obtain ⟨hpos,hle,hfrac,_⟩ := members hh
    have hgap : gap α h = gap α q := by rw [gap,hfrac]; rfl
    rw [←hfrac]
    exact block_compare hpos hle (by rwa [hgap]) (by rwa [hgap])
  have hs : (r.den:ℝ) ≤ q := by exact_mod_cast he
  apply (div_le_div_of_nonneg_left hg.le (by positivity : (0:ℝ) < 262144*(r.den:ℝ)^3)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 3) (by norm_num))).trans
  simp only [neg_mul,sum_neg_distrib]
  have ht := mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ gain (N:ℝ)/(r.den:ℝ)^3)
  rw [tol] at ht
  change gain (N:ℝ)/(131072*(r.den:ℝ)^3) ≤ -∑ h ∈ family α N r, ideal N h at h₁
  change _ ≤ -∑ h ∈ family α N r, signAt α r*block α N h
  rw [mul_comm (131072:ℝ),←div_div] at h₁
  rw [mul_comm (262144:ℝ),←div_div]
  linarith [show 0 < gain (N:ℝ)/(r.den:ℝ)^3 by positivity]

end

end ExactResults.FractionCopies
