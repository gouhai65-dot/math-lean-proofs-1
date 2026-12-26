module

public import ExactResults.Phase
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The actual Fourier transform of a nonnegative window

The spacing is allowed to match any upper bound on the support width.
The statement concerns the dyadic phase criterion.
-/

@[expose] public section

namespace ExactResults.Weight

open ExactResults.Phase MeasureTheory Set Real
noncomputable section

def phase (x : ℝ) := Complex.exp ((2*π*x : ℝ) * Complex.I)

def integralPhase (W : ℝ → ℝ) (t : ℝ) := ∫ x, (W x : ℂ) * phase (t*x)

def kernel (W : ℝ → ℝ) (t : ℝ) := ((t ^ (3/2:ℝ) : ℝ) : ℂ) * integralPhase W t

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [mul_add,Complex.ofReal_add,add_mul, Complex.exp_add]

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_re (x : ℝ) : (phase x).re = cos (2*π*x) :=
  Complex.exp_ofReal_mul_I_re _

variable {W : ℝ → ℝ} {a D t : ℝ}

theorem support_compact (hs : Function.support W ⊆ Icc a (a+D)) : HasCompactSupport W :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs

theorem rotated_norm (W : ℝ → ℝ) (m t : ℝ) :
    ‖∫ x, (W x : ℂ) * phase (t*(x-m))‖ = ‖integralPhase W t‖ := by
  have he (x : ℝ) : (W x : ℂ) * phase (t*(x-m)) =
      (W x : ℂ) * phase (t*x) * phase (-(t*m)) := by
    rw [mul_sub,sub_eq_add_neg,phase_add,mul_assoc]
  simp_rw [he]
  rw [integral_mul_const, norm_mul,phase_norm,mul_one]
  rfl

theorem rotated_bound (hc : Continuous W) (hw : 0 ≤ W)
    (hs : Function.support W ⊆ Icc a (a+D))
    (ht : 0 < t) (hu : t*D ≤ 2/5) :
    cos (2*π/5) * (∫ x, W x) ≤ ‖integralPhase W t‖ := by
  let m := a+D/2
  let f := fun x => (W x : ℂ) * phase (t*(x-m))
  have hW := support_compact hs
  have hf : Integrable f := by
    have h₁ : Continuous f := by unfold f phase; fun_prop
    apply h₁.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro x hx
    apply hs
    exact fun hz => hx (by simp [f,hz])
  have hr : (∫ x, (f x).re) = (∫ x, f x).re := integral_re hf
  rw [← rotated_norm W m t]
  apply le_trans _ (Complex.re_le_norm (∫ x, f x))
  rw [← hr, ← integral_const_mul]
  apply integral_mono ((hc.integrable_of_hasCompactSupport hW).const_mul _) hf.re
  intro x
  change cos (2*π/5) * W x ≤ ((W x : ℂ) * phase (t*(x-m))).re
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,phase_re,mul_comm]
  by_cases hx : W x = 0
  · simp [hx]
  obtain ⟨h₁,h₂⟩ := hs (show x ∈ Function.support W from hx)
  apply mul_le_mul_of_nonneg_left _ (hw x)
  apply cosine_lower
  rw [abs_le]
  unfold m
  constructor <;> nlinarith

theorem kernel_lower (hc : Continuous W) (hw : 0 ≤ W)
    (hs : Function.support W ⊆ Icc a (a+D))
    (ht : 0 < t) (hu : t*D ≤ 2/5) :
    t ^ (3/2:ℝ) * (cos (2*π/5) * ∫ x, W x) ≤ ‖kernel W t‖ := by
  rw [kernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (rotated_bound hc hw hs ht hu) (by positivity)

theorem kernel_ne (hc : Continuous W) (hw : 0 ≤ W) (hne : ∃ x, W x ≠ 0)
    (hs : Function.support W ⊆ Icc a (a+D))
    (ht : 0 < t) (hu : t*D ≤ 2/5) : kernel W t ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  have hi : 0 < ∫ x, W x :=
    hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (support_compact hs) hw hx
  exact norm_pos_iff.mp ((mul_pos (Real.rpow_pos_of_pos ht _)
    (mul_pos margin_positive hi)).trans_le (kernel_lower hc hw hs ht hu))

def spaced (D : ℝ) : Finset ℝ := four.image (fun p => D*p)

theorem scaled_outside (h : t*D ∈ Icc (1/5:ℝ) (2/5)) : ¬ InHalf (spaced D) t := by
  rintro ⟨c,hc⟩
  apply four_outside_half h
  refine ⟨c,fun p hp => ?_⟩
  rw [mul_assoc]
  exact hc _ (Finset.mem_image_of_mem _ hp)

theorem spaced_detects (hc : Continuous W) (hw : 0 ≤ W) (hne : ∃ x, W x ≠ 0)
    (hs : Function.support W ⊆ Icc a (a+D)) (hd : 0 < D) :
    Detects (spaced D) (kernel W) := by
  intro x hx
  have hx₀ : 0 < x := by linarith [hx.1]
  obtain ⟨n,hn⟩ := choose_band (mul_pos hx₀ hd)
  rw [← mul_assoc] at hn
  exact ⟨n,kernel_ne hc hw hne hs (by positivity) hn.2,scaled_outside hn⟩

/-- Minimum for the phase criterion with arbitrary nonnegative positions. -/
theorem minimum_spaced (hc : Continuous W) (hw : 0 ≤ W) (hne : ∃ x, W x ≠ 0)
    (hs : Function.support W ⊆ Icc a (a+D)) (hd : 0 < D) :
    IsLeast {k : ℕ | ∃ P : Finset ℝ, (∀ p ∈ P, 0 ≤ p) ∧
      P.card = k ∧ Detects P (kernel W)} 4 := by
  constructor
  · refine ⟨spaced D,?_,?_,spaced_detects hc hw hne hs hd⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      apply mul_nonneg hd.le
      simp only [four,Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    · rw [spaced,Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne')]
      norm_num [four]
  · rintro k ⟨P,_,rfl,h⟩
    exact lower_bound h

open scoped ComplexConjugate

def oriented (W : ℝ → ℝ) (t : ℝ) : ℂ :=
  if 0 ≤ t then kernel W t else conj (kernel W (-t))

theorem oriented_norm (W : ℝ → ℝ) (t : ℝ) : ‖oriented W t‖ = ‖kernel W |t|‖ := by
  by_cases h : 0 ≤ t
  · simp [oriented,h,abs_of_nonneg h]
  · simp [oriented,h,abs_of_neg (lt_of_not_ge h)]

theorem imaginary (z : ℂ) (s : ℝ) :
    (z * phase s).im = ‖z‖ * Real.sin (2*π*(z.arg/(2*π)+s)) := by
  have hz : (‖z‖ : ℂ) * phase (z.arg/(2*π)) = z := by
    unfold phase
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0)]
    exact Complex.norm_mul_exp_arg_mul_I z
  have he : z * phase s = (‖z‖ : ℂ) * phase (z.arg/(2*π)+s) := by
    rw [phase_add,← mul_assoc,hz]
  rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact congrArg (fun x => ‖z‖ * x) (Complex.exp_ofReal_mul_I_im _)

/-- Uniform positive factor independent of the weight translation. -/
def gain (W : ℝ → ℝ) (D : ℝ) :=
  (1/(5*D)) ^ (3/2:ℝ) * (cos (2*π/5) * ∫ x, W x) * cos (2*π/5)

theorem gain_pos (hc : Continuous W) (hw : 0 ≤ W) (hne : ∃ x, W x ≠ 0)
    (hs : Function.support W ⊆ Icc a (a+D)) (hd : 0 < D) : 0 < gain W D := by
  obtain ⟨x,hx⟩ := hne
  have hi : 0 < ∫ x, W x :=
    hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (support_compact hs) hw hx
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (mul_pos margin_positive hi)) margin_positive

/-- A finite perturbation bound for any common phase, either sign of the frequency
and any nonnegative scale factor. The error may depend on the position. -/
theorem weighted_signs (hc : Continuous W) (hw : 0 ≤ W)
    (hs : Function.support W ⊆ Icc a (a+D)) (hd : 0 < D)
    (ht : |t| * D ∈ Icc (1/5:ℝ) (2/5)) (φ A B : ℝ) (ha : 0 ≤ A) (F : ℝ → ℝ)
    (hF : ∀ p ∈ spaced D, |F p - A * (oriented W t * phase (φ+t*p)).im| ≤ B) :
    (∃ p ∈ spaced D, A*gain W D - B ≤ F p) ∧
    (∃ p ∈ spaced D, F p ≤ -(A*gain W D - B)) := by
  let z := oriented W t
  have ht' : |t*D| ∈ Icc (1/5:ℝ) (2/5) := by rwa [abs_mul,abs_of_pos hd]
  have hp p (h : p ∈ four) : D*p ∈ spaced D := Finset.mem_image_of_mem _ h
  have hf : ∀ p ∈ four, |F (D*p) - A * ‖z‖ *
      sin (2*π*(z.arg/(2*π)+φ+t*D*p))| ≤ B := by
    intro p h
    have h' := hF _ (hp p h)
    rw [imaginary,← mul_assoc] at h'
    rw [add_assoc (z.arg/(2*π)), mul_assoc t]
    exact h'
  have hsmall : 1/(5*D) ≤ |t| := (div_le_iff₀ (by positivity)).mpr (by linarith [ht.1])
  have hpos : 0 < |t| := (show (0:ℝ) < 1/(5*D) by positivity).trans_le hsmall
  have hl : gain W D ≤ ‖z‖ * cos (2*π/5) := by
    unfold z gain
    rw [oriented_norm]
    apply mul_le_mul_of_nonneg_right _ margin_positive.le
    apply le_trans _ (kernel_lower hc hw hs hpos ht.2)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hsmall (by norm_num))
      (mul_nonneg margin_positive.le (integral_nonneg hw))
  obtain ⟨⟨p,h,hu⟩,⟨q,h',hv⟩⟩ := perturbed ht' (z.arg/(2*π)+φ)
    (mul_nonneg ha (norm_nonneg z)) (fun p => F (D*p)) hf
  have hmul := mul_le_mul_of_nonneg_left hl ha
  exact ⟨⟨_,hp p h,by linarith⟩,⟨_,hp q h',by linarith⟩⟩

end
end ExactResults.Weight
