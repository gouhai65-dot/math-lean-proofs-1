module

public import ExactResults.SampleTests

/-!
# Two explicit tests for the integral

The integral hypotheses can be witnessed without a sign oracle. Use
finite progressions of step one, the reflected weight, and a rigorous
bound for the difference between the integral and the sum.
-/

@[expose] public section

namespace ExactResults.IntegralSigns

open Real Finset RieszBump StrideEstimate BlockBound ResonantBlock ReflectedBump
open PhaseRounding KernelIntegral DenseSamples SampleTests

noncomputable section

variable {E : Set ℕ} {N : ℕ} {t x v : ℝ}

lemma normalized (hn : 0 < N) (t : ℝ) :
    wave N 1 (t/(N:ℝ))=(N:ℝ)*gain (N:ℝ)*approx t (1/(N:ℝ)) N := by
  have he := wave_exact hn (show 0 < (1:ℕ) by decide) (t/(N:ℝ))
  rw [Nat.cast_one,one_mul,one_pow,one_pow,mul_one,div_one,
    mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),Nat.div_one] at he
  rw [div_eq_iff (by positivity)] at he
  rw [he]
  ring

lemma unit_error (hn : 16777216 ≤ N) (ht : 0 ≤ t) (hu : t ≤ 1) :
    |approx t (1/(N:ℝ)) N-transform t| ≤ 19*tol := by
  have hN : (16777216:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < N := by omega
  have he : mesh (1/(N:ℝ)) N=1 := by unfold mesh; field_simp
  have hf : 1/(N:ℝ) ≤ tol := one_div_le_one_div_of_le (by norm_num) hN
  apply (mesh_error ht (by positivity : 0 ≤ 1/(N:ℝ))
    (by rw [div_le_iff₀ (by positivity)]; linarith) he.le ?_).trans
  · exact mul_le_mul (by linarith) hf (by positivity) (by norm_num)
  · linarith [mesh_step (1/(N:ℝ)) N,show 0 < 1/(N:ℝ) by positivity]

lemma early (hn : 16777216 ≤ N) (hl : 1/8 ≤ t) (hu : t ≤ 1/4) :
    1/512 ≤ approx t (1/(N:ℝ)) N := by
  have hp : 0 < N := by omega
  have ht : 0 ≤ t := by linarith
  have he : (N:ℝ)*(t/N)=t := by field_simp
  have hb := wave_lower (show 0 < (1:ℕ) by decide) (show 8*1 ≤ N by omega)
    (show 0 ≤ t/(N:ℝ) by positivity) (by rwa [he]) (by rwa [he])
  rw [Nat.cast_one,one_mul,normalized hp] at hb
  apply le_of_mul_le_mul_left _ (mul_pos (by positivity : (0:ℝ) < N)
    (gain_pos (by positivity : (0:ℝ) < N)))
  unfold gain at *
  linarith

lemma late (hn : 16777216 ≤ N) (hl : 1-tol ≤ t) (hu : t ≤ 1) :
    approx t (1/(N:ℝ)) N ≤ -1/131072+16*tol := by
  have hN : (16777216:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < N := by omega
  have ht : 0 ≤ t := by unfold tol at hl; linarith
  have he : (N:ℝ)*(t/N)=t := by field_simp
  have hb := wave_compare (show 0 < (1:ℕ) by decide) (show 1 ≤ N by omega)
    (show 0 ≤ t/(N:ℝ) by positivity) (by rwa [he]) (by rwa [he])
  have hr := reflection_lower (show 0 < (1:ℕ) by decide) (show 16*1 ≤ N by omega)
  have hf : 1/(N:ℝ) ≤ tol := one_div_le_one_div_of_le (by norm_num) hN
  rw [Nat.cast_one,one_mul,normalized hp,div_one,deviation,Nat.cast_one] at hb
  rw [Nat.cast_one,div_one] at hr
  have hg := mul_pos (by positivity : (0:ℝ) < N) (gain_pos (by positivity : (0:ℝ) < N))
  apply le_of_mul_le_mul_left _ hg
  linarith [mul_le_mul_of_nonneg_left hf hg.le]

lemma positive (hl : 1/8 ≤ t) (hu : t ≤ 1/4) :
    1/262144 ≤ transform t := by
  have h := unit_error (le_refl 16777216) (by linarith : 0 ≤ t) (by linarith : t ≤ 1)
  have he := early (le_refl 16777216) hl hu
  have hx := (abs_le.mp h).2
  unfold tol at hx
  linarith only [he,hx]

lemma negative (hl : 1-tol ≤ t) (hu : t ≤ 1) :
    transform t ≤ -1/262144 := by
  have ht : 0 ≤ t := by unfold tol at hl; linarith
  have h := unit_error (le_refl 16777216) ht hu
  have he := late (le_refl 16777216) hl hu
  have hx := (abs_le.mp h).1
  unfold tol at hx he
  linarith only [he,hx]

lemma sign_interval (hv : |v|=1) :
    ∃ y : ℝ, 1/4 ≤ y ∧ y ≤ 1 ∧ ∀ t : ℝ, (1-tol)*y ≤ t → t ≤ y →
      1/262144 ≤ v*transform t := by
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hv with h|h
  · subst v
    refine ⟨1/4,le_rfl,by norm_num,fun t ht hu => ?_⟩
    rw [one_mul]
    exact positive (by unfold tol at ht; linarith) hu
  · subst v
    refine ⟨1,by norm_num,le_rfl,fun t ht hu => ?_⟩
    rw [mul_one] at ht
    linarith [negative ht hu]

theorem hits_detect (hE : hits E) : detects E := by
  intro η hη L
  obtain ⟨X,hX⟩ := hE
  obtain ⟨M,hM⟩ := power_eventually hη 262144
  let A : ℕ := max 1 (max L M)
  have hA : (1:ℝ) ≤ A := by exact_mod_cast (le_max_left 1 (max L M))
  refine ⟨max (4*X) (8*A),fun x hx v hv => ?_⟩
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  have hx' : 0 < x := by linarith
  obtain ⟨y,h₁,h₂,hy⟩ := sign_interval hv
  have hh := mul_le_mul_of_nonneg_right h₁ hx'.le
  obtain ⟨N,hN,hl,hu⟩ := hX (y*x) (by linarith)
  have ht : (1-tol)*y ≤ (N:ℝ)/x := by rw [le_div_iff₀ hx']; linarith
  have hs : (N:ℝ)/x ≤ y := by rwa [div_le_iff₀ hx']
  have hn : A ≤ N := by
    have : (A:ℝ) ≤ N := by unfold tol at hl; linarith
    exact_mod_cast this
  obtain ⟨hp,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hL,hm⟩ := max_le_iff.mp hn'
  have hg := hM N hm
  have hb := one_div_le_one_div_of_le (by norm_num) hg
  exact ⟨N,hN,hp,hL,hb.trans (by unfold tol at ht; linarith),by linarith,
    hb.trans (hy _ ht hs)⟩

theorem all_detect : detects Set.univ := hits_detect hits_univ

end

end ExactResults.IntegralSigns
