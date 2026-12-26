module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# A sharp position count for dyadic phase tests

All angles in the geometric predicates are measured in turns.
The endpoint of a closed semicircle belongs to the semicircle.
-/

@[expose] public section

namespace ExactResults.Phase

open Real

/-- Distance at most `r` on the circle, expressed using a lift. -/
def Near (x y r : ℝ) : Prop := ∃ k : ℤ, |x - y - k| ≤ r

/-- All selected points lie in one closed semicircle. -/
def InHalf (P : Finset ℝ) (t : ℝ) : Prop :=
  ∃ c : ℝ, ∀ p ∈ P, Near (t * p) c (1 / 4)

/-- Every dyadic orbit has a non-vanishing weight at a scale with no such semicircle. -/
def Detects {E : Type*} [Zero E] (P : Finset ℝ) (H : ℝ → E) : Prop :=
  ∀ x ∈ Set.Icc (1 : ℝ) 2, ∃ n : ℤ, H (2 ^ n * x) ≠ 0 ∧ ¬InHalf P (2 ^ n * x)

noncomputable def four : Finset ℝ := {0, 1, 2, 3}

/-- The four equally spaced lifts cover the circle to radius a fifth of a turn. -/
theorem four_cover {t : ℝ} (ht : t ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) (y : ℝ) :
    ∃ p ∈ four, Near (t * p) y (1 / 5) := by
  obtain ⟨hl, hu⟩ := ht
  have hy := Int.floor_le y
  have hz := Int.lt_floor_add_one y
  by_cases h₀ : y - ⌊y⌋ ≤ 1 / 5
  · refine ⟨0, by simp [four], -⌊y⌋, ?_⟩
    rw [Int.cast_neg, abs_le]
    constructor <;> linarith
  by_cases h₁ : y - ⌊y⌋ ≤ t + 1 / 5
  · refine ⟨1, by simp [four], -⌊y⌋, ?_⟩
    rw [Int.cast_neg, abs_le]
    constructor <;> linarith
  by_cases h₂ : y - ⌊y⌋ ≤ 2 * t + 1 / 5
  · refine ⟨2, by simp [four], -⌊y⌋, ?_⟩
    rw [Int.cast_neg, abs_le]
    constructor <;> linarith
  by_cases h₃ : y - ⌊y⌋ ≤ 3 * t + 1 / 5
  · refine ⟨3, by simp [four], -⌊y⌋, ?_⟩
    rw [Int.cast_neg, abs_le]
    constructor <;> linarith
  refine ⟨0, by simp [four], -⌊y⌋ - 1, ?_⟩
  rw [Int.cast_sub, Int.cast_neg, Int.cast_one, abs_le]
  constructor <;> linarith

theorem four_outside_half {t : ℝ} (ht : t ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) :
    ¬InHalf four t := by
  rintro ⟨c, h⟩
  obtain ⟨p, hp, n, hn⟩ := four_cover ht (c + 1 / 2)
  obtain ⟨m, hm⟩ := h p hp
  rw [abs_le] at hn hm
  have h₁ : (n : ℝ) < m := by linarith
  have h₂ : (m : ℝ) < ↑(n + 1) := by push_cast; linarith
  have h₃ : n < m := by exact_mod_cast h₁
  have h₄ : m < n + 1 := by exact_mod_cast h₂
  omega

theorem normalize {x : ℝ} (hx : 0 < x) :
    ∃ n : ℤ, 2 ^ n * x ∈ Set.Ico (1 : ℝ) 2 := by
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow hx (show (1 : ℝ) < 2 by norm_num)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hn'
  refine ⟨-n, ?_⟩
  rw [zpow_neg, inv_mul_eq_div]
  exact ⟨(one_le_div (by positivity)).mpr hn,
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem choose_band {x : ℝ} (hx : 0 < x) :
    ∃ n : ℤ, 2 ^ n * x ∈ Set.Icc (1 / 5 : ℝ) (2 / 5) := by
  obtain ⟨n, h₁, h₂⟩ := normalize (show 0 < 5 * x by positivity)
  exact ⟨n, by constructor <;> linarith⟩

theorem four_detects {E : Type*} [Zero E] (H : ℝ → E)
    (hH : ∀ t ∈ Set.Icc (1 / 5 : ℝ) (2 / 5), H t ≠ 0) :
    Detects four H := by
  intro x hx
  obtain ⟨n, hn⟩ := choose_band (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1)
  exact ⟨n, hH _ hn, four_outside_half hn⟩

/-- Two points always fit in a closed half-turn. Antipodal points allow equality. -/
theorem two_in_half (x y : ℝ) :
    ∃ c : ℝ, Near x c (1 / 4) ∧ Near y c (1 / 4) := by
  let k : ℤ := ⌊y - x + 1 / 2⌋
  have hl : (k : ℝ) ≤ y - x + 1 / 2 := Int.floor_le _
  have hu : y - x + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨(x + y - k) / 2, ⟨0, ?_⟩, ⟨k, ?_⟩⟩
  · rw [Int.cast_zero, abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

theorem near_of_integer_shift {x y r : ℝ} (h : Near x y r) (k : ℤ) :
    Near (x + k) y r := by
  obtain ⟨m, hm⟩ := h
  refine ⟨k + m, ?_⟩
  rwa [Int.cast_add, show x + k - y - ((k : ℝ) + m) = x - y - m by ring]

theorem half_short {P : Finset ℝ} {a b t : ℝ}
    (hb : ∀ p ∈ P, a ≤ p ∧ p ≤ b) (ht : 0 ≤ t) (hs : t * (b - a) ≤ 1 / 2) :
    InHalf P t := by
  refine ⟨(t * a + t * b) / 2, ?_⟩
  intro p hp
  have hlo := mul_le_mul_of_nonneg_left (hb p hp).1 ht
  have hup := mul_le_mul_of_nonneg_left (hb p hp).2 ht
  refine ⟨0, ?_⟩
  rw [Int.cast_zero, abs_le]
  constructor <;> linarith

/-- When the endpoints coincide modulo one, at most two image points remain. -/
theorem half_integer {P : Finset ℝ} {a b t : ℝ}
    (hc : P.card ≤ 3) (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (hint : ∃ k : ℤ, t * (b - a) = k) :
    InHalf P t := by
  have hcard : ((P.erase a).erase b).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩),
      Finset.card_erase_of_mem ha]
    omega
  obtain ⟨z, hz⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
  obtain ⟨c, h₁, h₂⟩ := two_in_half (t * a) (t * z)
  obtain ⟨k, hk⟩ := hint
  refine ⟨c, ?_⟩
  intro p hp
  by_cases hpa : p = a
  · exact hpa.symm ▸ h₁
  by_cases hpb : p = b
  · rw [hpb, show t * b = t * a + (k : ℝ) by linarith]
    exact near_of_integer_shift h₁ k
  have hpz : p = z := Finset.mem_singleton.mp (hz
    (Finset.mem_erase.mpr ⟨hpb, Finset.mem_erase.mpr ⟨hpa, hp⟩⟩))
  rw [hpz]
  exact h₂

/-- On the dyadic orbit of the reciprocal diameter, either the image is short
or its two endpoint images agree. -/
theorem three_bad_orbit (P : Finset ℝ) (hc : P.card ≤ 3) :
    ∃ x ∈ Set.Icc (1 : ℝ) 2, ∀ n : ℤ, InHalf P (2 ^ n * x) := by
  by_cases hP : P.Nonempty
  · let a := P.min' hP
    let b := P.max' hP
    have ha : a ∈ P := Finset.min'_mem _ _
    have hb : b ∈ P := Finset.max'_mem _ _
    have bounds : ∀ p ∈ P, a ≤ p ∧ p ≤ b :=
      fun p hp => ⟨P.min'_le p hp, P.le_max' p hp⟩
    rcases (bounds b hb).1.eq_or_lt with hab | hab
    · refine ⟨1, by constructor <;> norm_num, fun n => half_short bounds (by positivity) ?_⟩
      rw [hab, sub_self, mul_zero]
      norm_num
    have hd : 0 < b - a := sub_pos.mpr hab
    obtain ⟨m, hm, hm'⟩ := normalize (inv_pos.mpr hd)
    refine ⟨2 ^ m * (b - a)⁻¹, ⟨hm, hm'.le⟩, ?_⟩
    intro n
    have heq : 2 ^ n * (2 ^ m * (b - a)⁻¹) * (b - a) = (2 : ℝ) ^ (n + m) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      field_simp
    rcases lt_or_ge (n + m) 0 with h | h
    · apply half_short bounds (by positivity)
      rw [heq]
      have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show n + m ≤ -1 by omega)
      norm_num at hz ⊢
      exact hz
    apply half_integer hc ha hb hab.ne
    refine ⟨(2 : ℤ) ^ (n + m).toNat, ?_⟩
    rw [heq, Int.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg h]
    norm_num
  refine ⟨1, by constructor <;> norm_num, fun n => ⟨0, ?_⟩⟩
  exact fun p hp => (hP ⟨p, hp⟩).elim

theorem lower_bound {E : Type*} [Zero E] {P : Finset ℝ} {H : ℝ → E}
    (h : Detects P H) : 4 ≤ P.card := by
  by_contra! hc
  obtain ⟨x, hx, hbad⟩ := three_bad_orbit P (by omega)
  obtain ⟨n, _, hn⟩ := h x hx
  exact hn (hbad n)

/-- The minimum number of nonnegative positions is exactly four. -/
theorem minimum_four {E : Type*} [Zero E] (H : ℝ → E)
    (hH : ∀ t ∈ Set.Icc (1 / 5 : ℝ) (2 / 5), H t ≠ 0) :
    IsLeast {k : ℕ | ∃ P : Finset ℝ, (∀ p ∈ P, 0 ≤ p) ∧ P.card = k ∧ Detects P H} 4 := by
  constructor
  · refine ⟨four, ?_, ?_, four_detects H hH⟩
    · intro p hp
      simp only [four, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [four]
  · rintro k ⟨P, _, rfl, h⟩
    exact lower_bound h

/-- Cosine in turns at an angular error of at most one fifth. -/
theorem cosine_lower {x : ℝ} (h : |x| ≤ 1 / 5) :
    Real.cos (2 * π / 5) ≤ Real.cos (2 * π * x) := by
  rw [← Real.cos_abs (2 * π * x)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * π)]

theorem margin_positive : 0 < Real.cos (2 * π / 5) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- A common arbitrary phase is allowed, with both
signs obtained at the very same scale. Phase and step are in turns. -/
theorem both_signs {t : ℝ} (ht : t ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) (φ : ℝ) :
    (∃ p ∈ four, Real.cos (2 * π / 5) ≤ Real.sin (2 * π * (φ + t * p))) ∧
    (∃ p ∈ four, Real.sin (2 * π * (φ + t * p)) ≤ -Real.cos (2 * π / 5)) := by
  constructor
  · obtain ⟨p, hp, k, hk⟩ := four_cover ht (1 / 4 - φ)
    refine ⟨p, hp, ?_⟩
    have h := cosine_lower hk
    rw [show 2 * π * (φ + t * p) =
      2 * π * (t * p - (1 / 4 - φ) - k) + π / 2 + k * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two]
    exact h
  · obtain ⟨p, hp, k, hk⟩ := four_cover ht (-1 / 4 - φ)
    refine ⟨p, hp, ?_⟩
    have h := cosine_lower hk
    rw [show 2 * π * (φ + t * p) =
      2 * π * (t * p - (-1 / 4 - φ) - k) - π / 2 + k * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_sub_pi_div_two]
    exact neg_le_neg h

/-- The sign estimate survives either orientation of the step. -/
theorem oriented_both_signs {t : ℝ} (ht : |t| ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) (φ : ℝ) :
    (∃ p ∈ four, Real.cos (2 * π / 5) ≤ Real.sin (2 * π * (φ + t * p))) ∧
    (∃ p ∈ four, Real.sin (2 * π * (φ + t * p)) ≤ -Real.cos (2 * π / 5)) := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    exact both_signs ht φ
  rw [abs_of_nonpos h] at ht
  obtain ⟨⟨p, hp, h₁⟩, ⟨q, hq, h₂⟩⟩ := both_signs ht (-φ)
  rw [show 2 * π * (-φ + -t * p) = -(2 * π * (φ + t * p)) by ring, Real.sin_neg] at h₁
  rw [show 2 * π * (-φ + -t * q) = -(2 * π * (φ + t * q)) by ring, Real.sin_neg] at h₂
  exact ⟨⟨q, hq, by linarith⟩, ⟨p, hp, by linarith⟩⟩

/-- Closed semicircles model a failure of strict sign detection, including
the endpoint case in which a sine vanishes. -/
theorem inHalf_iff (P : Finset ℝ) (t : ℝ) :
    InHalf P t ↔ ∃ φ : ℝ, ∀ p ∈ P, Real.sin (2 * π * (φ + t * p)) ≤ 0 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨-c - 1 / 4, ?_⟩
    intro p hp
    obtain ⟨k, hk⟩ := hc p hp
    rw [show 2 * π * (-c - 1 / 4 + t * p) =
      2 * π * (t * p - c - k) - π / 2 + k * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_sub_pi_div_two, neg_nonpos]
    rw [abs_le] at hk
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hk.1 Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hk.2 Real.pi_pos.le]
  · rintro ⟨φ, hφ⟩
    refine ⟨3 / 4 - φ, ?_⟩
    intro p hp
    let k := ⌊φ + t * p⌋
    have hl : (k : ℝ) ≤ φ + t * p := Int.floor_le _
    have hu : φ + t * p < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rcases hl.eq_or_lt with h | h
    · refine ⟨k - 1, ?_⟩
      rw [Int.cast_sub, Int.cast_one, abs_le]
      constructor <;> linarith
    by_cases hh : (k : ℝ) + 1 / 2 ≤ φ + t * p
    · refine ⟨k, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    have hs := hφ p hp
    rw [show 2 * π * (φ + t * p) =
        2 * π * (φ + t * p - k) + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi] at hs
    exfalso
    apply (not_lt_of_ge hs)
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by positivity) (sub_pos.mpr h)
    · nlinarith [Real.pi_pos, mul_lt_mul_of_pos_left (not_le.mp hh) Real.pi_pos]

/-- A single orbit defeats at most three positions at *all* integral
dyadic scales, with the phase allowed to depend on the scale. -/
theorem three_fail (P : Finset ℝ) (hc : P.card ≤ 3) :
    ∃ x ∈ Set.Icc (1 : ℝ) 2, ∀ n : ℤ, ∃ φ : ℝ, ∀ p ∈ P,
      Real.sin (2 * π * (φ + 2 ^ n * x * p)) ≤ 0 := by
  obtain ⟨x, hx, hbad⟩ := three_bad_orbit P hc
  exact ⟨x, hx, fun n => (inHalf_iff _ _).mp (hbad n)⟩

/-- Radius 1/5 cannot be lowered uniformly on the band. -/
theorem lt_of_uncovered {r : ℝ} (h : ∀ p ∈ four, ¬Near ((1 / 5) * p) (4 / 5) r) :
    r < 1 / 5 := by
  by_contra! hr
  apply h 0 (by simp [four])
  refine ⟨-1, ?_⟩
  norm_num
  linarith

theorem uncovered {r : ℝ} (hr : r < 1 / 5) :
    ∀ p ∈ four, ¬Near ((1 / 5) * p) (4 / 5) r := by
  rintro p hp ⟨k, hk⟩
  rw [abs_le] at hk
  have hb : 0 ≤ p ∧ p ≤ 3 := by
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hl : (-1 : ℝ) < k := by linarith
  have hu : (k : ℝ) < 0 := by linarith
  have hl' : (-1 : ℤ) < k := by exact_mod_cast hl
  have hu' : k < 0 := by exact_mod_cast hu
  omega

/-- The exact covering radius for the four points at the lower endpoint. -/
theorem radius_is_sharp (r : ℝ) :
    (∀ p ∈ four, ¬Near ((1 / 5) * p) (4 / 5) r) ↔ r < 1 / 5 :=
  ⟨lt_of_uncovered, uncovered⟩

/-- A single common phase is chosen before either sign. Perturbations may
depend on the position. This is the quantitative step used for signed sums. -/
theorem perturbed {t A B : ℝ} (ht : |t| ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)) (φ : ℝ)
    (hA : 0 ≤ A) (F : ℝ → ℝ)
    (hF : ∀ p ∈ four, |F p - A * Real.sin (2 * π * (φ + t * p))| ≤ B) :
    (∃ p ∈ four, A * Real.cos (2 * π / 5) - B ≤ F p) ∧
    (∃ p ∈ four, F p ≤ -(A * Real.cos (2 * π / 5) - B)) := by
  obtain ⟨⟨p, hp, h₁⟩, ⟨q, hq, h₂⟩⟩ := oriented_both_signs ht φ
  exact ⟨⟨p, hp, by linarith [(abs_le.mp (hF p hp)).1, mul_le_mul_of_nonneg_left h₁ hA]⟩,
         ⟨q, hq, by linarith [(abs_le.mp (hF q hq)).2, mul_le_mul_of_nonneg_left h₂ hA]⟩⟩

end ExactResults.Phase
