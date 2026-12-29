module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# A polynomial specialization proof for tangent roots

An independent subfamily of nonzero solutions of
`exp z = (2+z)/(2-z)` spans no further solutions except for changes of sign,
provided that the independent subfamily is algebraically independent.
The final theorems use this finite consequence of Schanuel's conjecture
as an explicit parameter.
-/

public section

noncomputable section

namespace ExactResults.LiouvillianTangent

open MvPolynomial Finset

/-- The positive-root hypothesis also excludes poles under Lean's total division. -/
theorem exp_of_tan_eq {x : ℝ} (hx : 0 < x) (ht : Real.tan x = x) :
    Complex.exp (2 * Complex.I * (x : ℂ)) =
      (2 + 2 * Complex.I * (x : ℂ)) / (2 - 2 * Complex.I * (x : ℂ)) := by
  have hc : Real.cos x ≠ 0 := by
    intro h
    rw [Real.tan_eq_sin_div_cos, h, div_zero] at ht
    exact hx.ne ht
  have hs : Complex.sin (x : ℂ) = (x : ℂ) * Complex.cos (x : ℂ) := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal ((div_eq_iff hc).mp ((Real.tan_eq_sin_div_cos x).symm.trans ht))
  have hd : 2 - 2 * Complex.I * (x : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [Complex.mul_re, Complex.mul_im] at this
  have e : (2 : ℂ) * Complex.I * x = (x : ℂ) * Complex.I - (-(x : ℂ)) * Complex.I := by
    ring
  rw [e, Complex.exp_sub, div_eq_div_iff (Complex.exp_ne_zero _) (by rw [← e]; exact hd),
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.sin_neg, Complex.cos_neg, hs]
  ring

private theorem cayley_sub_ne {z : ℂ} (he : Complex.exp z = (2+z)/(2-z)) : 2 - z ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero z (by rw [he, h, div_zero])

private theorem cayley_add_ne {z : ℂ} (he : Complex.exp z = (2+z)/(2-z)) : 2 + z ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero z (by rw [he, h, zero_div])

private theorem cayley_neg {z : ℂ} (he : Complex.exp z = (2+z)/(2-z)) :
    Complex.exp (-z) = (2 + -z) / (2 - -z) := by
  rw [Complex.exp_neg, he, inv_div, sub_neg_eq_add, ← sub_eq_add_neg]

variable {ι : Type*}

private theorem clear_signed_coefficients [Fintype ι] (c : ι → ℚ) :
    ∃ (q : ℕ) (n : ι → ℕ) (ε : ι → ℚˣ), q ≠ 0 ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∀ i, (q : ℚ) * c i = n i * (ε i : ℚ)) := by
  let q := ∏ i, (c i).den
  have hq : q ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (c i).den_nz
  have intCoeff (i : ι) : ∃ m : ℤ, (q : ℚ) * c i = (m : ℚ) := by
    obtain ⟨k, hk⟩ : (c i).den ∣ q :=
      dvd_prod_of_mem (fun i => (c i).den) (mem_univ i)
    refine ⟨(k : ℤ) * (c i).num, ?_⟩
    rw [hk, Nat.cast_mul, mul_comm, ← mul_assoc, mul_comm (c i),
      Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast, mul_comm]
  have coeff (i : ι) : ∃ (a : ℕ) (e : ℚˣ), (e = 1 ∨ e = -1) ∧
      (q : ℚ) * c i = (a : ℚ) * (e : ℚ) := by
    obtain ⟨m, hm⟩ := intCoeff i
    obtain ⟨a, rfl | rfl⟩ := m.eq_nat_or_neg
    · exact ⟨a, 1, Or.inl rfl, by simp [hm]⟩
    · exact ⟨a, -1, Or.inr rfl, by simp [hm]⟩
  choose n ε hε using coeff
  exact ⟨q, n, ε, hq, fun i => (hε i).1, fun i => (hε i).2⟩

private theorem signed_sum [Fintype ι] (x : ι → ℂ) (c : ι → ℚ) {w : ℂ}
    (hw : ∑ i, c i • x i = w) :
    ∃ (q : ℕ) (n : ι → ℕ) (ε : ι → ℚˣ), q ≠ 0 ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∑ i, (n i : ℂ) * (ε i • x i) = (q : ℂ) * w := by
  obtain ⟨q, n, ε, hq, hε, hc⟩ := clear_signed_coefficients c
  refine ⟨q, n, ε, hq, hε, ?_⟩
  rw [← hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun r : ℚ => (r : ℂ)) (hc i)
  simp only [Rat.cast_mul, Rat.cast_natCast] at h
  rw [Units.smul_def, Rat.smul_def, Rat.smul_def, ← mul_assoc, ← mul_assoc, h]

/-- Clear both denominators before varying the arguments. -/
private theorem polynomial_specialization [Fintype ι] {u : ι → ℂ}
    (ha : AlgebraicIndependent ℚ u) (n : ι → ℕ) (q : ℕ)
    (h : (2 * (q : ℂ) + ∑ i, (n i : ℂ) * u i) ^ q * (∏ i, (2 - u i) ^ n i) =
         (2 * (q : ℂ) - ∑ i, (n i : ℂ) * u i) ^ q * (∏ i, (2 + u i) ^ n i))
    (v : ι → ℂ) :
    (2 * (q : ℂ) + ∑ i, (n i : ℂ) * v i) ^ q * (∏ i, (2 - v i) ^ n i) =
    (2 * (q : ℂ) - ∑ i, (n i : ℂ) * v i) ^ q * (∏ i, (2 + v i) ^ n i) := by
  let H : MvPolynomial ι ℚ := ∑ i, (n i : MvPolynomial ι ℚ) * X i
  have hp : (2 * (q : MvPolynomial ι ℚ) + H) ^ q * (∏ i, (2 - X i) ^ n i) =
      (2 * (q : MvPolynomial ι ℚ) - H) ^ q * (∏ i, (2 + X i) ^ n i) := by
    apply (algebraicIndependent_iff_injective_aeval.mp ha)
    simpa only [H, map_mul, map_ofNat, map_add, map_sub, map_pow, map_natCast, map_sum,
      map_prod, aeval_X] using h
  simpa only [H, map_mul, map_ofNat, map_add, map_sub, map_pow, map_natCast, map_sum,
    map_prod, aeval_X] using congrArg (aeval v) hp

private theorem cayley_specialization [Fintype ι] {u : ι → ℂ}
    (ha : AlgebraicIndependent ℚ u)
    (he : ∀ i, Complex.exp (u i) = (2 + u i) / (2 - u i))
    {w : ℂ} (hwe : Complex.exp w = (2 + w) / (2 - w))
    {q : ℕ} (hq : q ≠ 0) {n : ι → ℕ}
    (hs : ∑ i, (n i : ℂ) * u i = (q : ℂ) * w)
    (v : ι → ℂ) :
    (2 * (q : ℂ) + ∑ i, (n i : ℂ) * v i) ^ q * (∏ i, (2 - v i) ^ n i) =
    (2 * (q : ℂ) - ∑ i, (n i : ℂ) * v i) ^ q * (∏ i, (2 + v i) ^ n i) := by
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hwden : 2 * (q : ℂ) - (q : ℂ) * w ≠ 0 := by
    rw [mul_comm 2, ← mul_sub]
    exact mul_ne_zero hqc (cayley_sub_ne hwe)
  have hwq : (2 * (q : ℂ) + (q : ℂ) * w) / (2 * (q : ℂ) - (q : ℂ) * w) =
      Complex.exp w := by
    rw [hwe, mul_comm 2, ← mul_add, ← mul_sub, mul_div_mul_left _ _ hqc]
  have hprod : (∏ i, (2 - u i) ^ n i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (cayley_sub_ne (he i))
  refine polynomial_specialization ha n q ?_ v
  rw [hs, mul_comm ((2 * (q : ℂ) - _) ^ q), ← div_eq_div_iff (pow_ne_zero _ hwden) hprod,
    ← div_pow, hwq, ← Complex.exp_natCast_mul, ← hs, Complex.exp_sum, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_natCast_mul, he i, div_pow]

/-- Every nonzero solution represented by a nonnegative integral combination
of independent coordinates, up to a common denominator, is one of them. -/
theorem cayley_eq_of_sum [Fintype ι] {u : ι → ℂ}
    (ha : AlgebraicIndependent ℚ u)
    (he : ∀ i, Complex.exp (u i) = (2 + u i) / (2 - u i))
    {w : ℂ} (hw : w ≠ 0) (hwe : Complex.exp w = (2 + w) / (2 - w))
    {q : ℕ} (hq : q ≠ 0) {n : ι → ℕ}
    (hs : ∑ i, (n i : ℂ) * u i = (q : ℂ) * w) :
    ∃ k, w = u k := by
  classical
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  obtain ⟨k, hk⟩ : ∃ k, n k ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hqc hw (hs.symm.trans (by simp [h]))
  have force (v : ι → ℂ) (hv : v k = 2) (hne : ∀ i, 2 + v i ≠ 0) :
      ∑ i, (n i : ℂ) * v i = 2 * (q : ℂ) := by
    have hz : (∏ i, (2 - v i) ^ n i) = 0 :=
      prod_eq_zero (mem_univ k) (by rw [hv, sub_self, zero_pow hk])
    have hn : (∏ i, (2 + v i) ^ n i) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hne i)
    have H := cayley_specialization ha he hwe hq hs v
    rw [hz, mul_zero, eq_comm, mul_eq_zero] at H
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero (H.resolve_right hn))).symm
  have hn : (n k : ℂ) = q := by
    have h := force (fun i => if i = k then 2 else 0) (by simp)
      (by intro i; split <;> norm_num)
    rw [Finset.sum_eq_single k (by intro i _ hi; simp [hi]) (by simp), ite_eq_left rfl,
      mul_comm 2] at h
    exact mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h
  have h := force (Function.update u k 2) (by simp) (by
    intro i
    by_cases hi : i = k
    · subst i
      norm_num
    · rw [Function.update_of_ne hi]
      exact cayley_add_ne (he i))
  have hs' : ∑ i, (n i : ℂ) * Function.update u k 2 i - ∑ i, (n i : ℂ) * u i =
      (q : ℂ) * 2 - (q : ℂ) * u k := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k _ (by simp), Function.update_self, hn]
    intro i _ hi
    rw [Function.update_of_ne hi, sub_self]
  rw [h, hs, mul_comm 2] at hs'
  exact ⟨k, mul_left_cancel₀ hqc (sub_right_inj.mp hs')⟩

/-- Given the special case of Schanuel for finite independent subfamilies,
the rational span of a finite independent family has no further nonzero
solutions except for sign changes. -/
theorem cayley_eq_or_neg_of_mem_span
    (hfree : ∀ (s : Set ℂ), s.Finite →
      (∀ z ∈ s, Complex.exp z = (2 + z) / (2 - z)) →
      LinearIndepOn ℚ id s → AlgebraicIndependent ℚ (fun z : s => (z : ℂ)))
    {s : Set ℂ} (hs : s.Finite) (he : ∀ z ∈ s, Complex.exp z = (2+z)/(2-z))
    (hl : LinearIndepOn ℚ id s) {w : ℂ} (hw : w ≠ 0)
    (hwe : Complex.exp w = (2+w)/(2-w)) (hm : w ∈ Submodule.span ℚ s) :
    w ∈ s ∨ -w ∈ s := by
  classical
  let := hs.fintype
  obtain ⟨c, hc⟩ := Submodule.mem_span_iff_of_fintype.mp hm
  obtain ⟨q, n, ε, hq, hε, hsum⟩ := signed_sum (fun i : s => (i : ℂ)) c hc
  let u : s → ℂ := fun i => ε i • (i : ℂ)
  have hlu : LinearIndependent ℚ u := LinearIndependent.units_smul hl ε
  have heu (i : s) : Complex.exp (u i) = (2 + u i) / (2 - u i) := by
    rcases hε i with h | h
    · simpa [u, h] using he i i.property
    · simpa [u, h, Units.smul_def] using cayley_neg (he i i.property)
  have hu : AlgebraicIndependent ℚ u := by
    have ha := hfree (Set.range u) (Set.finite_range u)
      (by rintro z ⟨i, rfl⟩; exact heu i) hlu.linearIndepOn_id
    exact ha.comp (Set.rangeFactorization u) (Set.rangeFactorization_injective.mpr hlu.injective)
  obtain ⟨k, hk⟩ := cayley_eq_of_sum hu heu hw hwe hq hsum
  rcases hε k with h | h
  · left
    simp [hk, u, h]
  · right
    simp [hk, u, h, Units.smul_def]

/-- For arbitrary complex solutions, delete zero and keep at most one sign.
No assumption on enumeration or real parts is needed. -/
theorem cayley_algebraicIndependent
    (hfree : ∀ (s : Set ℂ), s.Finite →
      (∀ z ∈ s, Complex.exp z = (2 + z) / (2 - z)) →
      LinearIndepOn ℚ id s → AlgebraicIndependent ℚ (fun z : s => (z : ℂ)))
    (s : Set ℂ) (he : ∀ z ∈ s, Complex.exp z = (2+z)/(2-z))
    (hn : ∀ z ∈ s, -z ∉ s) :
    AlgebraicIndependent ℚ (fun z : s => (z : ℂ)) := by
  refine algebraicIndependent_of_finite s ?_
  intro t hts ht
  refine hfree t ht (fun z hz => he z (hts hz)) ?_
  obtain ⟨b, hbt, hsp, hli⟩ := exists_linearIndependent ℚ t
  have hb : t ⊆ b := by
    intro w hw
    have hw' : w ≠ 0 := by
      intro hz
      exact hn w (hts hw) (by simpa [hz] using hts hw)
    have hm : w ∈ Submodule.span ℚ b := by
      rw [hsp]
      exact Submodule.subset_span hw
    have hor := cayley_eq_or_neg_of_mem_span hfree (ht.subset hbt)
      (fun z hz => he z (hts (hbt hz))) hli hw' (he w (hts hw)) hm
    exact hor.resolve_right (fun hwneg => hn w (hts hw) (hts (hbt hwneg)))
  rw [Set.Subset.antisymm hb hbt]
  exact hli

/-- The exponent arguments of any injectively indexed family of distinct
positive tangent fixed points are rationally linearly independent. -/
theorem tangent_linearIndependent
    (hfree : ∀ (s : Set ℂ), s.Finite →
      (∀ z ∈ s, Complex.exp z = (2 + z) / (2 - z)) →
      LinearIndepOn ℚ id s → AlgebraicIndependent ℚ (fun z : s => (z : ℂ)))
    (x : ι → ℝ) (hx : Function.Injective x) (hp : ∀ i, 0 < x i)
    (ht : ∀ i, Real.tan (x i) = x i) :
    LinearIndependent ℚ (fun i => 2 * Complex.I * (x i : ℂ)) := by
  let z : ι → ℂ := fun i => 2 * Complex.I * x i
  have hc : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hz : Function.Injective z := by
    intro i j h
    exact hx (Complex.ofReal_injective (mul_left_cancel₀ hc h))
  have he : ∀ a ∈ Set.range z, Complex.exp a = (2 + a) / (2 - a) := by
    rintro _ ⟨i, rfl⟩
    exact exp_of_tan_eq (hp i) (ht i)
  have hn : ∀ a ∈ Set.range z, -a ∉ Set.range z := by
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    change 2 * Complex.I * (x j : ℂ) = -(2 * Complex.I * (x i : ℂ)) at h
    rw [← mul_neg, ← Complex.ofReal_neg] at h
    have hji := Complex.ofReal_injective (mul_left_cancel₀ hc h)
    exact (hp j).not_ge (hji.trans_le (neg_nonpos.mpr (hp i).le))
  have hu := cayley_algebraicIndependent hfree (Set.range z) he hn
  exact hu.linearIndependent.comp (Set.rangeFactorization z)
    (Set.rangeFactorization_injective.mpr hz)

end ExactResults.LiouvillianTangent

end
