module

public import ExactResults.FractionBins

/-!
# A uniform sum over any family of blocks

On a dyadic sample the sum over an arbitrary subset is bounded using two
harmonic sums and the number of denominator bands. The bound can thus be
used for the whole sum or after removing one rational resonance.
-/

@[expose] public section

namespace ExactResults.BlockSum

open Real Finset DivisorBlocks BlockBound FractionBins

noncomputable section

variable {α a : ℝ} {q l : ℕ}

lemma harmonic_tail (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ range n, harmonicTerm (n+i) ≤ 1 := by
  calc
    _ ≤ ∑ _i ∈ range n, 1/(n:ℝ) := by
      refine sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) ?_
      rw [Nat.cast_add]
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      field_simp

lemma harmonic_bound (l : ℕ) :
    ∑ i ∈ range (2^l), harmonicTerm i ≤ (l:ℝ)+1 := by
  induction l with
  | zero => simp [harmonicTerm]
  | succ l ih =>
    rw [pow_succ,mul_two,sum_range_add,Nat.cast_succ]
    linarith [harmonic_tail (2^l) (by positivity)]

lemma weight_sum (l : ℕ) :
    ∑ z ∈ box l, weight z =
      ((l:ℝ)+1)*(∑ i ∈ range (2^l), harmonicTerm i)*
      (∑ j ∈ range (2^(2*l+3)), harmonicTerm j)*2 := by
  simp only [box,sum_product,weight,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one,←sum_mul,←mul_sum]
  ring

lemma weight_bound (l : ℕ) :
    ∑ z ∈ box l, weight z ≤ 8*((l:ℝ)+1)^3 := by
  rw [weight_sum]
  have he : (∑ j ∈ range (2^(2*l+3)), harmonicTerm j) ≤ 4*((l:ℝ)+1) := by
    apply (harmonic_bound _).trans
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) l]
  have hn : 0 ≤ (∑ j ∈ range (2^(2*l+3)), harmonicTerm j) := by
    apply sum_nonneg
    intro i _
    unfold harmonicTerm
    positivity
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
    (harmonic_bound l) (by positivity : 0 ≤ (l:ℝ)+1)) he hn (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

theorem subset_bound {N : ℕ} (hα : Irrational α) (hn : 0 < N) (s : Finset ℕ) (hs : s ⊆ Icc 1 (2^l))
    (ha : 1 ≤ a) (hu : ∀ q ∈ s, reduced α N q ≤ a) :
    ∑ q ∈ s, |block α N q| ≤ 480*((l:ℝ)+1)^3*gain a := by
  have hp : 0 ≤ 60*gain a := mul_nonneg (by norm_num) (gain_nonneg (by linarith))
  have hi : Set.InjOn (code α) ↑s := fun _ h₁ _ h₂ he =>
    code_unique (mem_Icc.mp (hs h₁)).1 (mem_Icc.mp (hs h₂)).1 he
  have hc : s.image (code α) ⊆ box l := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs hq)
    exact code_mem α h₁ h₂
  calc
    _ ≤ ∑ q ∈ s, 60*gain a*weight (code α q) := by
      exact sum_le_sum fun q hq =>
        weight_block hα hn (mem_Icc.mp (hs hq)).1 (hu q hq) ha
    _ = 60*gain a*∑ z ∈ s.image (code α), weight z := by rw [sum_image hi,mul_sum]
    _ ≤ 60*gain a*(8*((l:ℝ)+1)^3) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hc
        fun z _ _ => (weight_pos z).le).trans (weight_bound l)) hp
    _ = _ := by ring

end

end ExactResults.BlockSum
