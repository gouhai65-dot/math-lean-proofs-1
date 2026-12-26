module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Angular concentration for independent digit streams

The angle is measured in the arctangent chart based at (-1,0).
The chart uses radians, so its Lebesgue measure is angular length.
-/

@[expose] public section

namespace ExactResults.Angular

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

noncomputable section

/-- Base `b`, digits 0 through `m-1`, indexed starting at zero. -/
def value {m : ℕ} (b : ℝ) (w : ℕ → Fin m) : ℝ :=
  ∑' i : ℕ, (w i).val * b⁻¹ ^ (i + 1)

theorem value_nonneg {m : ℕ} {b : ℝ} (hb : 0 < b) (w : ℕ → Fin m) :
    0 ≤ value b w := by
  exact tsum_nonneg fun i => by positivity

theorem measurable_value (m : ℕ) (b : ℝ) :
    Measurable (value (m := m) b) := by
  unfold value
  apply Measurable.tsum
  intro i
  exact ((measurable_of_countable (fun d : Fin m => (d.val : ℝ))).comp
    (measurable_pi_apply i)).mul measurable_const

theorem summable_value {m : ℕ} {b : ℝ} (hb : 1 < b) (w : ℕ → Fin m) :
    Summable (fun i : ℕ => ((w i).val : ℝ) * b⁻¹ ^ (i + 1)) := by
  have hb₀ : 0 < b := by linarith
  have hs := (summable_geometric_of_lt_one (inv_nonneg.mpr hb₀.le)
    (inv_lt_one_of_one_lt₀ hb)).mul_left ((m : ℝ) * b⁻¹)
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ hs
  intro i
  have hle : ((w i).val : ℝ) ≤ m := by exact_mod_cast (w i).isLt.le
  rw [pow_succ]
  change _ ≤ (m : ℝ) * b⁻¹ * b⁻¹ ^ i
  rw [mul_assoc, mul_comm (b⁻¹) (b⁻¹ ^ i)]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- Digits taking only 0 or 1 have value at most one after rescaling
away an initial zero block. -/
theorem zero_tail {b : ℝ} (hb : 2 ≤ b) {w : ℕ → Fin 2} {n : ℕ}
    (hw : ∀ i < n, w i = 0) : value b w ≤ b⁻¹ ^ n := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 < b := by linarith
  have hi : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb₁
  have h : 0 ≤ b⁻¹ := by positivity
  have hv := summable_value hb₁ w
  have hz : ∑ i ∈ Finset.range n, ((w i).val : ℝ) * b⁻¹ ^ (i + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi'
    simp [hw i (Finset.mem_range.mp hi')]
  unfold value
  rw [← hv.sum_add_tsum_nat_add n, hz, zero_add]
  have hs := (summable_geometric_of_lt_one h hi).mul_left (b⁻¹ ^ n * b⁻¹)
  have hterm : ∀ i : ℕ, ((w (i+n)).val : ℝ) * b⁻¹ ^ (i+n+1) ≤
      (b⁻¹ ^ n * b⁻¹) * b⁻¹ ^ i := by
    intro i
    have he : ((w (i+n)).val : ℝ) ≤ 1 := by
      have he' : (w (i+n)).val ≤ 1 := by omega
      exact_mod_cast he'
    calc
      _ ≤ 1 * b⁻¹ ^ (i+n+1) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by rw [pow_succ, pow_add]; ring
  apply le_trans (Summable.tsum_le_tsum hterm ((summable_nat_add_iff n).mpr hv) hs)
  rw [tsum_mul_left, tsum_geometric_of_lt_one h hi, mul_assoc]
  have hhalf : b⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  have hr : b⁻¹ * (1 - b⁻¹)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 1 - b⁻¹)]
    linarith
  exact mul_le_of_le_one_right (by positivity) hr

/-- All digits in one coordinate are independent and uniform. -/
def stream (m : ℕ) [NeZero m] : Measure (ℕ → Fin m) :=
  Measure.infinitePi (fun _ : ℕ => uniformOn (Set.univ : Set (Fin m)))

instance stream_probability (m : ℕ) [NeZero m] : IsProbabilityMeasure (stream m) := by
  unfold stream
  infer_instance

def zeros (n : ℕ) : Set (ℕ → Fin 2) :=
  Set.pi (Finset.range n : Set ℕ) (fun _ => {0})

theorem zeros_mass (n : ℕ) :
    stream 2 (zeros n) = (1 / 2 : ℝ≥0∞) ^ n := by
  unfold stream zeros
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton (0 : Fin 2))]
  simp [uniformOn_univ]

abbrev Sample (m : ℕ) := (ℕ → Fin m) × (ℕ → Fin 2)

/-- The two coordinates are independent. -/
def law (m : ℕ) [NeZero m] : Measure (Sample m) := (stream m).prod (stream 2)

instance law_probability (m : ℕ) [NeZero m] : IsProbabilityMeasure (law m) := by
  unfold law
  infer_instance

def angle {m : ℕ} (b : ℝ) (w : Sample m) : ℝ :=
  arctan (value b w.2 / (1 + value b w.1))

theorem measurable_angle (m : ℕ) (b : ℝ) : Measurable (angle (m := m) b) := by
  exact Real.continuous_arctan.measurable.comp (((measurable_value 2 b).comp measurable_snd).div
    (measurable_const.add ((measurable_value m b).comp measurable_fst)))

def angles (m : ℕ) [NeZero m] (b : ℝ) : Measure ℝ :=
  (law m).map (angle b)

instance angles_probability (m : ℕ) [NeZero m] (b : ℝ) :
    IsProbabilityMeasure (angles m b) := by
  constructor
  rw [angles, Measure.map_apply (measurable_angle m b) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem zeros_subset (m : ℕ) {b : ℝ} (hb : 2 ≤ b) (n : ℕ) :
    (Set.univ ×ˢ zeros n : Set (Sample m)) ⊆
      (angle b) ⁻¹' Set.Icc 0 (b⁻¹ ^ n) := by
  intro w hw
  have hy : ∀ i < n, w.2 i = 0 := by
    intro i hi
    exact hw.2 i (Finset.mem_range.mpr hi)
  have hpos : 0 < b := by linarith
  have hx₀ := value_nonneg hpos w.1
  have hy₀ := value_nonneg hpos w.2
  have hr : 0 ≤ value b w.2 / (1 + value b w.1) := by positivity
  exact ⟨Real.arctan_nonneg.mpr hr, (Real.arctan_le_self hr).trans
    ((div_le_self hy₀ (by linarith)).trans (zero_tail hb hy))⟩

/-- The exact lower bound does not use a density or an asymptotic estimate. -/
theorem arc_lower (m : ℕ) [NeZero m] {b : ℝ} (hb : 2 ≤ b) (n : ℕ) :
    (1 / 2 : ℝ) ^ n ≤ (angles m b).real (Set.Icc 0 (b⁻¹ ^ n)) := by
  rw [measureReal_def, angles, Measure.map_apply (measurable_angle m b) measurableSet_Icc]
  have h := measureReal_mono (μ := law m) (zeros_subset m hb n)
  rw [measureReal_def, law, Measure.prod_prod, measure_univ, one_mul, zeros_mass,
    ENNReal.toReal_pow, ENNReal.toReal_div] at h
  simpa [measureReal_def, law] using h

/-- A nonnegative Lᵖ density with respect to angular length, characterized
on all finite-length measurable sets. -/
def HasDensity (ν : Measure ℝ) (p : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, 0 ≤ᵐ[volume] f ∧ MemLp f (ENNReal.ofReal p) volume ∧
    ∀ s : Set ℝ, MeasurableSet s → volume s ≠ ∞ →
      ν.real s = ∫ x in s, f x

/-- Hölder's inequality gives a uniform small-interval bound. -/
theorem density_bound {ν : Measure ℝ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hd : HasDensity ν p) : ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r →
      ν.real (Set.Icc 0 r) ≤ C * r ^ (1 / q) := by
  obtain ⟨f, hpos, hmem, hf⟩ := hd
  refine ⟨(∫ x, f x ^ p) ^ (1 / p), ?_⟩
  intro r hr
  let s := Set.Icc (0 : ℝ) r
  have hs : MeasurableSet s := measurableSet_Icc
  have hfin : volume s ≠ ∞ := by simp [s, Real.volume_Icc]
  let g := s.indicator (fun _ : ℝ => (1 : ℝ))
  have hg : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall
    (Set.indicator_nonneg (fun _ _ => zero_le_one))
  have hgm : MemLp g (ENNReal.ofReal q) volume :=
    memLp_indicator_const _ hs.nullMeasurableSet _ (Or.inr hfin)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hpos hg hmem hgm
  have hmul : (fun x => f x * g x) = s.indicator f := by
    ext x
    by_cases hx : x ∈ s <;> simp [g, hx]
  have hpow : (fun x => g x ^ q) = s.indicator (1 : ℝ → ℝ) := by
    ext x
    by_cases hx : x ∈ s <;> simp [g, hx, Real.zero_rpow hpq.right_pos.ne']
  rw [hmul, integral_indicator hs, hpow, integral_indicator_one hs, Real.volume_real_Icc,
    sub_zero, max_eq_left hr] at h
  rw [hf s hs hfin]
  exact h

/-- Quantitative obstruction, for any first digit alphabet of the indicated form. -/
theorem no_density (m : ℕ) [NeZero m] {b p q : ℝ} (hb : 2 ≤ b)
    (hpq : p.HolderConjugate q) (hgap : (2 : ℝ) ^ q < b) :
    ¬HasDensity (angles m b) p := by
  intro hd
  obtain ⟨C, hC⟩ := density_bound hpq hd
  have hb₀ : 0 < b := by linarith
  have hq := hpq.right_pos
  have hroot := Real.rpow_lt_rpow (by positivity) hgap (one_div_pos.mpr hq)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hq.ne',
    Real.rpow_one] at hroot
  have hbase : 1 < b ^ (1 / q) / 2 := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hbase
  have hh := (arc_lower m hb n).trans (hC _ (by positivity))
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ b⁻¹), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by positivity : 0 ≤ b⁻¹), Real.inv_rpow hb₀.le, inv_pow,
    ← div_eq_mul_inv] at hh
  have hle := (le_div_iff₀ (by positivity : 0 < (b ^ (1 / q)) ^ n)).mp hh
  apply (not_lt_of_ge hle)
  rw [← mul_pow, show (1 / 2 : ℝ) * b ^ (1 / q) = b ^ (1 / q) / 2 by ring]
  exact hn

/-- The fixed example with 10 planar digits in base nine. -/
theorem base_nine :
    1 < Real.log (5 * 2) / Real.log 9 ∧ ¬HasDensity (angles 5 9) 2 := by
  constructor
  · exact (one_lt_div (Real.log_pos (by norm_num : (1 : ℝ) < 9))).mpr
      (Real.log_lt_log (by norm_num) (by norm_num))
  · exact no_density 5 (by norm_num) Real.HolderConjugate.two_two
      (by norm_num [Real.rpow_two])

/-- There is no exponent above one which works for the whole family.
The digit count is exactly one larger than the integer base. -/
theorem no_uniform_exponent {p : ℝ} (hp : 1 < p) :
    ∃ n : ℕ, 1 < Real.log ((n + 2 : ℕ) * (2 : ℝ)) / Real.log (2 * (n : ℝ) + 3) ∧
      ¬HasDensity (angles (n + 2) (2 * (n : ℝ) + 3)) p := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ Real.conjExponent p)
  have hn₀ : (0 : ℝ) ≤ n := by positivity
  refine ⟨n, ?_, no_density (n + 2) (by linarith)
    (Real.HolderConjugate.conjExponent hp) (by linarith)⟩
  apply (one_lt_div (Real.log_pos (by linarith : (1 : ℝ) < 2 * n + 3))).mpr
  apply Real.log_lt_log (by positivity)
  push_cast
  linarith

end

end ExactResults.Angular
