module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Consecutive zeros of three rotating unit vectors

The first two phases double without a relative shift. The third has a fixed
relative shift c, so its next unit vector is v²/c. We take the first vector
to be 1 and its weight to be 1. The other weights are strictly positive.
-/

@[expose] public section

namespace ExactResults.Resonance

open Complex ComplexConjugate

/-- Relative phase shifts arising from the two signs. -/
def Shift (c : ℂ) : Prop := c = 1 ∨ c = I ∨ c = -I

variable {z v c : ℂ} {r u : ℝ}

lemma shift_norm (hc : Shift c) : ‖c‖ = 1 := by
  rcases hc with rfl | rfl | rfl <;> simp

lemma shift_ne_neg_one (hc : Shift c) : c ≠ -1 := by
  intro h
  have w := congrArg Complex.re h
  rcases hc with rfl | rfl | rfl <;> norm_num at w

lemma unit_conj (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

lemma weighted_norm (hz : ‖z‖ = 1) (r : ℝ) :
    ‖1 + (r : ℂ) * z‖ ^ 2 = 1 + r*r + 2*r*z.re := by
  rw [Complex.sq_norm, Complex.normSq_add, map_one, map_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, hz, one_mul, Complex.conj_re, Complex.re_ofReal_mul]
  ring

lemma real_coordinate (hr : 0 < r) (hc : Shift c)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (h : 1 + (r : ℂ) * z + (u : ℂ) * v = 0)
    (k : c * (1 + (r : ℂ) * z^2) + (u : ℂ) * v^2 = 0) :
    z.re = (z^2).re := by
  have e := congrArg (fun t : ℂ => ‖t‖) (eq_neg_of_add_eq_zero_left h)
  have f := congrArg (fun t : ℂ => ‖t‖) (eq_neg_of_add_eq_zero_left k)
  simp only [norm_neg, norm_mul, hv, norm_pow, one_pow, mul_one, shift_norm hc, one_mul] at e f
  have he := weighted_norm hz r
  have hf := weighted_norm (z := z^2) (by rw [norm_pow, hz, one_pow]) r
  rw [e] at he
  rw [f] at hf
  apply mul_left_cancel₀ hr.ne'
  linarith

lemma coordinate_cases (hz : ‖z‖ = 1) (he : z.re = (z^2).re) :
    z = 1 ∨ (2*z.re = -1 ∧ z.im ≠ 0 ∧ conj z = z^2) := by
  have en := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at en
  have hr := he
  rw [pow_two, Complex.mul_re] at hr
  have eq : (z.re-1)*(2*z.re+1) = 0 := by linarith
  rcases mul_eq_zero.mp eq with h | h
  · left
    have ha : z.re = 1 := by linarith
    rw [ha] at en
    apply Complex.ext
    · simpa using ha
    · simp only [Complex.one_im]
      nlinarith
  · right
    have ha : 2*z.re = -1 := by linarith
    refine ⟨ha, ?_, ?_⟩
    · intro him
      rw [him] at en
      nlinarith
    · apply Complex.ext
      · simpa using he
      · rw [Complex.conj_im, pow_two, Complex.mul_im]
        linear_combination -z.im * ha

lemma unit_cube (hu : 0 < u) (hv : ‖v‖ = 1) (hz : conj z = z^2)
    (h : 1 + (r : ℂ) * z + (u : ℂ) * v = 0)
    (k : c * (1 + (r : ℂ) * z^2) + (u : ℂ) * v^2 = 0) :
    v^3 = c := by
  have f := congrArg (starRingEnd ℂ) h
  simp only [map_add, map_mul, map_one, Complex.conj_ofReal, hz, map_zero] at f
  have hvv : v^2 = c * conj v := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hu.ne')
    linear_combination k - c * f
  calc
    v^3 = v^2 * v := by ring
    _ = c := by rw [hvv, mul_assoc, mul_comm (conj v), unit_conj hv, mul_one]

lemma third_length (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (h : 1 + (r : ℂ) * z + (u : ℂ) * v = 0) :
    u^2 = 1 + r*r + 2*r*z.re := by
  have e := congrArg (fun t : ℂ => ‖t‖ ^ 2) (eq_neg_of_add_eq_zero_left h)
  simp only [weighted_norm hz, norm_neg, norm_mul, hv, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at e
  exact e.symm

lemma distinct_units (hr : 0 < r) (hu : 0 < u) (hc : Shift c)
    (hv : ‖v‖ = 1) (h : 1 + (r : ℂ) * z + (u : ℂ) * v = 0)
    (k : c * (1 + (r : ℂ) * z^2) + (u : ℂ) * v^2 = 0) :
    z ≠ 1 := by
  rintro rfl
  have ht := third_length (norm_one (α := ℂ)) hv h
  rw [Complex.one_re] at ht
  have he : u = 1+r := by nlinarith
  have hv' : v = -1 := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hu.ne')
    rw [he, Complex.ofReal_add, Complex.ofReal_one] at h ⊢
    linear_combination h
  have hf := unit_cube hu hv (by simp) h k
  rw [hv'] at hf
  apply shift_ne_neg_one hc
  rw [← hf]
  ring

lemma root_equation (hz : 2*z.re = -1) (hf : conj z = z^2) :
    z^2 + z + 1 = 0 := by
  rw [← hf]
  apply Complex.ext <;> simp
  linarith

lemma cubic_relation (hf : z^2 + z + 1 = 0)
    (h : 1 + (r : ℂ) * z + (u : ℂ) * v = 0) (hw : v^3 = c) :
    ((1-3*r^2+r^3 : ℝ) : ℂ) + ((3*r-3*r^2 : ℝ) : ℂ) * z + ((u^3 : ℝ) : ℂ) * c = 0 := by
  have ha : (1 + (r : ℂ)*z)^3 + (u : ℂ)^3*c = 0 := by
    rw [eq_neg_of_add_eq_zero_left h, ← hw, ← mul_pow]
    ring
  push_cast
  linear_combination ha - ((r : ℂ)^3*(z-1)+3*(r : ℂ)^2)*hf

lemma three_ratios (hr : 0 < r) (hc : Shift c)
    (hz : 2*z.re = -1) (hi : z.im ≠ 0)
    (hf : ((1-3*r^2+r^3 : ℝ) : ℂ) + ((3*r-3*r^2 : ℝ) : ℂ) * z +
      ((u^3 : ℝ) : ℂ) * c = 0) :
    (c = 1 ∧ r = 1) ∨ (c ≠ 1 ∧ (2*r = 1 ∨ r = 2)) := by
  by_cases ho : c = 1
  · have h := congrArg Complex.im hf
    simp only [ho, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.one_im,
      Complex.zero_im, mul_zero, add_zero, zero_add] at h
    have hn := (mul_eq_zero.mp h).resolve_right hi
    exact Or.inl ⟨ho, by nlinarith⟩
  · have h := congrArg Complex.re hf
    have ce : c.re = 0 := by
      rcases hc with rfl | rfl | rfl
      · exact (ho rfl).elim
      · simp
      · simp
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.zero_re,
      ce, mul_zero, add_zero] at h
    have he : (r+1)*(2*r-1)*(r-2) = 0 := by
      linear_combination 2 * h - (3*r-3*r^2) * hz
    right
    refine ⟨ho, ?_⟩
    rcases mul_eq_zero.mp he with hh | hh
    · left
      have ht := (mul_eq_zero.mp hh).resolve_left (by positivity)
      linarith
    · right
      linarith

/-- If a first cancellation occurs, the next is exactly a pair of cubic relations. -/
theorem next_iff (hr : 0 < r) (hu : 0 < u) (hc : Shift c)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (h : 1 + (r : ℂ) * z + (u : ℂ) * v = 0) :
    c * (1 + (r : ℂ) * z^2) + (u : ℂ) * v^2 = 0 ↔
      (z^2 + z + 1 = 0 ∧ v^3 = c) := by
  constructor
  · intro k
    obtain ⟨he, _, hf⟩ :=
      (coordinate_cases hz (real_coordinate hr hc hz hv h k)).resolve_left
        (distinct_units hr hu hc hv h k)
    exact ⟨root_equation he hf, unit_cube hu hv hf h k⟩
  · rintro ⟨he, hh⟩
    have hzz : conj z = z^2 := by
      apply mul_left_cancel₀ (show z ≠ 0 by intro h0; simp [h0] at hz)
      rw [unit_conj hz]
      linear_combination (1-z)*he
    have hvv : c * conj v = v^2 := by
      rw [← hh, show v^3 = v^2*v by ring, mul_assoc, unit_conj hv, mul_one]
    have f := congrArg (starRingEnd ℂ) h
    simp only [map_add, map_mul, map_one, Complex.conj_ofReal, hzz, map_zero] at f
    linear_combination c * f - (u : ℂ) * hvv

/-- Complete restriction on the permitted weight ratio for two successive zeros. -/
theorem ratio_cases (hr : 0 < r) (hu : 0 < u) (hc : Shift c)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (h : 1 + (r : ℂ) * z + (u : ℂ) * v = 0)
    (k : c * (1 + (r : ℂ) * z^2) + (u : ℂ) * v^2 = 0) :
    (c = 1 ∧ r = 1) ∨ (c ≠ 1 ∧ (2*r = 1 ∨ r = 2)) := by
  obtain ⟨hrz, hi, _⟩ :=
    (coordinate_cases hz (real_coordinate hr hc hz hv h k)).resolve_left
      (distinct_units hr hu hc hv h k)
  obtain ⟨he, hw⟩ := (next_iff hr hu hc hz hv h).mp k
  exact three_ratios hr hc hrz hi (cubic_relation he h hw)

/-- No two successive zeros if the second weight exceeds twice the first. -/
theorem exclusion (hr : 2 < r) (hu : 0 < u) (hc : Shift c)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (h : 1 + (r : ℂ) * z + (u : ℂ) * v = 0) :
    c * (1 + (r : ℂ) * z^2) + (u : ℂ) * v^2 ≠ 0 := by
  intro k
  rcases ratio_cases (by linarith) hu hc hz hv h k with ⟨_,h'⟩ | ⟨_,h'|h'⟩ <;> linarith

/-- The third step uses the fourth powers with relative shift multiplier c⁻³. -/
theorem three_iff (hr : 0 < r) (hu : 0 < u) (hc : Shift c)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) :
    (1 + (r : ℂ) * z + (u : ℂ) * v = 0 ∧
        c * (1 + (r : ℂ) * z^2) + (u : ℂ) * v^2 = 0 ∧
        c^3 * (1 + (r : ℂ) * z^4) + (u : ℂ) * v^4 = 0) ↔
      (c = 1 ∧ r = 1 ∧ u = 1 ∧ z^2 + z + 1 = 0 ∧ v = z^2) := by
  constructor
  · rintro ⟨h,k,m⟩
    obtain ⟨he, hw⟩ := (next_iff hr hu hc hz hv h).mp k
    have h4 : z^4 = z := by linear_combination z*(z-1)*he
    have hv4 : v^4 = c*v := by linear_combination v*hw
    rw [h4, hv4] at m
    have ha : c^3 = c := by
      apply mul_left_cancel₀ (show (u : ℂ)*v ≠ 0 from
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne') (by intro h0; simp [h0] at hv))
      linear_combination c^3*h - m
    have hn : c ≠ 0 := by
      intro h0
      have f := shift_norm hc
      simp [h0] at f
    have ht : (c-1)*(c+1) = 0 := by
      apply mul_left_cancel₀ hn
      linear_combination ha
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right
      (fun h0 => shift_ne_neg_one hc (eq_neg_of_add_eq_zero_left h0)))
    have hr1 := ((ratio_cases hr hu hc hz hv h k).resolve_right
      (fun w => w.1 h1)).2
    have hf := third_length hz hv h
    obtain ⟨hrz, _, _⟩ :=
      (coordinate_cases hz (real_coordinate hr hc hz hv h k)).resolve_left
        (distinct_units hr hu hc hv h k)
    rw [hr1] at hf
    have hu1 : u = 1 := by nlinarith
    refine ⟨h1, hr1, hu1, he, ?_⟩
    rw [hr1, hu1, Complex.ofReal_one] at h
    linear_combination h - he
  · rintro ⟨rfl,rfl,rfl,he,rfl⟩
    push_cast
    have h4 : z^4 = z := by linear_combination z*(z-1)*he
    have h8 : z^8 = z^2 := by rw [show z^8 = (z^4)^2 by ring, h4]
    rw [← pow_mul, ← pow_mul, show 2*2 = 4 by rfl, show 2*4 = 8 by rfl, h8, h4]
    exact ⟨by linear_combination he, by linear_combination he, by linear_combination he⟩

end ExactResults.Resonance
