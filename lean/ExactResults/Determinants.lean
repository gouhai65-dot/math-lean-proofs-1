module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting the numerators lost at one competing denominator

A collision with an approximation of denominator b gives an integer
determinant p*b - a*q in a symmetric interval. Excluding the zero
determinant removes the entire gcd loss in the count. All numerators
in one residue range are allowed. No coprimality is assumed here.
-/

@[expose] public section

namespace ExactResults.Determinants

variable {q b p p' a a' g n n' k k' : ℤ}

lemma gcd_positive (b : ℤ) (hq : 0 < q) : 0 < (b.gcd q : ℤ) := by
  have h := Int.gcd_dvd_right b q
  by_contra! h'
  have he : (b.gcd q : ℤ) = 0 := by omega
  rw [he, zero_dvd_iff] at h
  omega

lemma det_divisible (p b a q : ℤ) : (b.gcd q : ℤ) ∣ p*b-a*q :=
  Int.dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left b q) p)
    (dvd_mul_of_dvd_right (Int.gcd_dvd_right b q) a)

lemma block (hg : 0 < g) (hp : 0 ≤ p) (hp' : p < q) :
    0 ≤ g*p/q ∧ g*p/q < g := by
  have hq : 0 < q := by omega
  exact ⟨Int.ediv_nonneg (by positivity) hq.le,
    Int.ediv_lt_of_lt_mul hq (mul_lt_mul_of_pos_left hp' hg)⟩

/-- The index g*p/q distinguishes the possible numerators for each
fixed determinant. Division is Euclidean throughout this lemma. -/
lemma identify (hq : 0 < q) (he : p*b-a*q = p'*b-a'*q)
    (hk : (b.gcd q : ℤ)*p/q = (b.gcd q : ℤ)*p'/q) : p = p' := by
  have hf : q ∣ (b.gcd q : ℤ)*p' - (b.gcd q : ℤ)*p := by
    refine ⟨(a'-a)*b.gcdA q + (p'-p)*b.gcdB q, ?_⟩
    rw [Int.gcd_eq_gcd_ab]
    linear_combination -(b.gcdA q)*he
  have hm : (b.gcd q : ℤ)*p % q = (b.gcd q : ℤ)*p' % q := Int.modEq_iff_dvd.mpr hf
  have ht := Int.ediv_mul_add_emod ((b.gcd q : ℤ)*p) q
  rw [hk, hm, Int.ediv_mul_add_emod] at ht
  exact mul_left_cancel₀ (gcd_positive b hq).ne' ht.symm

def encode (g n k : ℤ) : ℤ := (if 0 < n then n else n+g) - k

lemma bounds (hd : g ∣ n) (hn : n ≠ 0) (hk : 0 ≤ k ∧ k < g) :
    (-|n| < encode g n k ∧ encode g n k ≤ |n|) ∧
    (0 < encode g n k ↔ 0 < n) := by
  unfold encode
  by_cases h : 0 < n
  · rw [ite_eq_left h, abs_of_pos h]
    have := Int.le_of_dvd h hd
    omega
  · rw [ite_eq_right h, abs_of_neg (by omega)]
    have hneg : g ∣ -n := by
      obtain ⟨z,rfl⟩ := hd
      exact ⟨-z,(mul_neg g z).symm⟩
    have := Int.le_of_dvd (by omega : 0 < -n) hneg
    omega

lemma inject (hd : g ∣ n) (hn : n ≠ 0) (hk : 0 ≤ k ∧ k < g)
    (hd' : g ∣ n') (hn' : n' ≠ 0) (hk' : 0 ≤ k' ∧ k' < g)
    (h : encode g n k = encode g n' k') : n = n' ∧ k = k' := by
  have e : 0 < n ↔ 0 < n' := by rw [← (bounds hd hn hk).2, h, (bounds hd' hn' hk').2]
  unfold encode at h
  simp only [e] at h
  have he : n - n' = k - k' := by split at h <;> omega
  have hf := Int.dvd_sub hd hd'
  rw [he] at hf
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hf (by omega)
  omega

/-- The sharp integral bound needs no additive term per denominator. -/
theorem integer_count (b : ℤ) {H : ℤ} (hq : 0 < q) (hH : 0 ≤ H)
    (P : Finset ℤ)
    (hit : ∀ p ∈ P, 0 ≤ p ∧ p < q ∧
      ∃ a : ℤ, p*b-a*q ≠ 0 ∧ |p*b-a*q| ≤ H) :
    (P.card : ℤ) ≤ 2*H := by
  classical
  let g : ℤ := b.gcd q
  have hg : 0 < g := gcd_positive b hq
  let f : ℤ → ℤ := fun p =>
    if hp : p ∈ P then Classical.choose (hit p hp).2.2 else 0
  have hf (p : ℤ) (hp : p ∈ P) : p*b-f p*q ≠ 0 ∧ |p*b-f p*q| ≤ H := by
    unfold f
    simp only [hp, ↓reduceDIte]
    exact Classical.choose_spec (hit p hp).2.2
  have hk (p : ℤ) (hp : p ∈ P) : 0 ≤ g*p/q ∧ g*p/q < g :=
    block hg (hit p hp).1 (hit p hp).2.1
  let F : ℤ → ℤ := fun p => encode g (p*b-f p*q) (g*p/q)
  have h : P.card ≤ (Finset.Ioc (-H) H).card := by
    apply Finset.card_le_card_of_injOn F
    · intro p hp
      obtain ⟨hne,hle⟩ := hf p hp
      obtain ⟨ht,hb⟩ := (bounds (det_divisible p b (f p) q) hne (hk p hp)).1
      exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (neg_le_neg hle) ht, hb.trans hle⟩
    · intro p hp p' hp' e
      obtain ⟨he,he'⟩ := inject (det_divisible p b (f p) q) (hf p hp).1 (hk p hp)
        (det_divisible p' b (f p') q) (hf p' hp').1 (hk p' hp') e
      exact identify hq he he'
  rw [Int.card_Ioc] at h
  omega

/-- Real height, with the full factor two and both signs of the determinant. -/
theorem real_count (b : ℤ) {H : ℝ} (hq : 0 < q) (hH : 0 ≤ H)
    (P : Finset ℤ)
    (hit : ∀ p ∈ P, 0 ≤ p ∧ p < q ∧
      ∃ a : ℤ, p*b-a*q ≠ 0 ∧ |((p*b-a*q : ℤ) : ℝ)| ≤ H) :
    (P.card : ℝ) ≤ 2*H := by
  have h : (P.card : ℤ) ≤ 2*⌊H⌋ := by
    apply integer_count b hq (Int.floor_nonneg.mpr hH) P
    intro p hp
    obtain ⟨h₁,h₂,a,h₃,h₄⟩ := hit p hp
    exact ⟨h₁,h₂,a,h₃,Int.le_floor.mpr (by rwa [Int.cast_abs])⟩
  calc
    (P.card : ℝ) ≤ 2*(⌊H⌋ : ℝ) := by exact_mod_cast h
    _ ≤ 2*H := by linarith [Int.floor_le H]

lemma distinct (hp : p.gcd q = 1) (hb : 0 < b) (hb' : b < q) :
    p*b-a*q ≠ 0 := by
  intro he
  have f : (1 : ℤ) = p*p.gcdA q + q*p.gcdB q := by
    simpa [hp] using Int.gcd_eq_gcd_ab p q
  have h : q ∣ b := by
    refine ⟨a*p.gcdA q + b*p.gcdB q, ?_⟩
    linear_combination b*f + p.gcdA q*he
  exact hb'.not_ge (Int.le_of_dvd hb h)

lemma collision {L R x : ℝ} (hb : 0 < b) (hb' : b < q)
    (h₁ : |x - p/(q : ℝ)| ≤ L) (h₂ : |x - a/(b : ℝ)| ≤ R) :
    |((p*b-a*q : ℤ) : ℝ)| ≤ (q : ℝ)*b*(R+L) := by
  have hq : 0 < q := hb.trans hb'
  have he : ((p*b-a*q : ℤ) : ℝ) =
      (q : ℝ)*b*((x - a/(b : ℝ)) - (x - p/(q : ℝ))) := by
    push_cast
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < (q : ℝ)*b)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_sub _ _).trans (add_le_add h₂ h₁)

/-- Loss at a fixed competing denominator. P may be any finite
subfamily, and the intersection point and second numerator may vary. -/
theorem lost_numerators {L R : ℝ} (hb : 0 < b) (hb' : b < q)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (P : Finset ℤ)
    (hit : ∀ p ∈ P, 0 ≤ p ∧ p < q ∧ p.gcd q = 1 ∧
      ∃ (a : ℤ) (x : ℝ), |x - p/(q : ℝ)| ≤ L ∧ |x - a/(b : ℝ)| ≤ R) :
    (P.card : ℝ) ≤ 2*((q : ℝ)*b*(R+L)) := by
  have hq : 0 < q := hb.trans hb'
  apply real_count b hq (by positivity) P
  intro p hp
  obtain ⟨h₁,h₂,he,a,x,h₃,h₄⟩ := hit p hp
  exact ⟨h₁,h₂,a,distinct he hb hb',collision hb hb' h₃ h₄⟩

/-- For every integral height there is an extremizer. In this example
q = 2H+1, so no extra smallness condition on H is needed. -/
theorem sharp_integer {H : ℤ} (hH : 0 ≤ H) :
    ∃ P : Finset ℤ, (P.card : ℤ) = 2*H ∧
      ∀ p ∈ P, 0 ≤ p ∧ p < 2*H+1 ∧
        ∃ a : ℤ, p*1-a*(2*H+1) ≠ 0 ∧ |p*1-a*(2*H+1)| ≤ H := by
  refine ⟨Finset.Ioc 0 (2*H), ?_, ?_⟩
  · rw [Int.card_Ioc]
    omega
  · intro p hp
    have hh := Finset.mem_Ioc.mp hp
    refine ⟨hh.1.le, by omega, ?_⟩
    by_cases he : p ≤ H
    · refine ⟨0, ?_, ?_⟩ <;> simp only [mul_one, zero_mul, sub_zero, abs_of_pos hh.1] <;> omega
    · refine ⟨1, ?_, ?_⟩ <;> simp only [mul_one, one_mul, abs_of_neg
        (show p-(2*H+1) < 0 by omega)] <;> omega

/-- Any finite range of smaller denominators. Each p need only be
lost at one of them. A common point is required within the two radii. -/
theorem total_loss {L : ℝ} (hL : 0 ≤ L) (R : ℤ → ℝ)
    (B P : Finset ℤ) (range_ok : ∀ b ∈ B, 0 < b ∧ b < q ∧ 0 ≤ R b)
    (hit : ∀ p ∈ P, 0 ≤ p ∧ p < q ∧ p.gcd q = 1 ∧
      ∃ b ∈ B, ∃ (a : ℤ) (x : ℝ),
        |x - p/(q : ℝ)| ≤ L ∧ |x - a/(b : ℝ)| ≤ R b) :
    (P.card : ℝ) ≤ ∑ b ∈ B, 2*((q : ℝ)*b*(R b+L)) := by
  classical
  let F : ℤ → Finset ℤ := fun b => P.filter fun p =>
    ∃ (a : ℤ) (x : ℝ), |x - p/(q : ℝ)| ≤ L ∧ |x - a/(b : ℝ)| ≤ R b
  have h : P ⊆ B.biUnion F := by
    intro p hp
    obtain ⟨_,_,_,b,hb,e⟩ := hit p hp
    exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨hp,e⟩⟩
  have ht : P.card ≤ ∑ b ∈ B, (F b).card :=
    (Finset.card_le_card h).trans Finset.card_biUnion_le
  have ht' := Nat.cast_le (α := ℝ) |>.mpr ht
  rw [Nat.cast_sum] at ht'
  apply le_trans ht'
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨h₁,h₂,h₃⟩ := range_ok b hb
  apply lost_numerators h₁ h₂ hL h₃
  intro p hp
  obtain ⟨h₄,h₅⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₆,h₇,h₈,_⟩ := hit p h₄
  exact ⟨h₆,h₇,h₈,h₅⟩

end ExactResults.Determinants
