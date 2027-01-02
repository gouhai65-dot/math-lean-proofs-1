module

public import ExactResults.Angular
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The uniform product of two middle-thirds Cantor measures

Each of four symbols encodes a pair of digits in {0,2}². The full word
law is an infinite product, including the tail after any initial letter.
-/

@[expose] public section

namespace ExactResults.DigitPlane

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal

noncomputable section

abbrev Digit := Fin 4
abbrev Words := ℕ → Digit
def coin : Measure Digit := uniformOn Set.univ
instance coin_probability : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

def law : Measure Words := Measure.infinitePi fun _ : ℕ => coin
instance law_probability : IsProbabilityMeasure law := by
  unfold law
  infer_instance

def cons (i : Digit) (w : Words) : Words
  | 0 => i
  | n+1 => w n

def prepend (p : Digit × Words) := cons p.1 p.2

theorem measurable_prepend : Measurable prepend := by
  apply Measurable.of_eval
  rintro (_|n)
  · exact measurable_fst
  · exact (measurable_pi_apply n).comp measurable_snd

/-- Splitting off the first letter preserves the joint product law. -/
theorem prepend_law : (coin.prod law).map prepend = law := by
  refine Measure.eq_infinitePi (fun _ : ℕ => coin) ?_
  intro s t ht
  rw [Measure.map_apply measurable_prepend (MeasurableSet.pi s.countable_toSet ht)]
  let u := s.preimage Nat.succ (Nat.succ_injective.injOn)
  have hu : u.image Nat.succ = s.erase 0 := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp [u]
  let A := if 0 ∈ s then t 0 else Set.univ
  let T : ℕ → Set Digit := fun n => t (n+1)
  have ha : prepend ⁻¹' Set.pi (↑s) t = A ×ˢ Set.pi (↑u) T := by
    ext ⟨i,w⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, prepend]
    constructor
    · intro h
      constructor
      · unfold A
        split
        · exact h 0 (by assumption)
        · exact Set.mem_univ _
      · intro n hn
        exact h (n+1) (by simpa [u, Nat.succ_eq_add_one] using hn)
    · rintro ⟨hi,hw⟩ (_|n) hn
      · simpa [A, hn, cons] using hi
      · exact hw n (Finset.mem_preimage.mpr hn)
  have hT : ∀ i ∈ u, MeasurableSet (T i) :=
    fun i hi => ht (i+1) (by simpa [u, Nat.succ_eq_add_one] using hi)
  rw [ha, Measure.prod_prod]
  unfold law
  rw [Measure.infinitePi_pi _ hT]
  have htail : ∏ i ∈ u, coin (T i) = ∏ j ∈ s.erase 0, coin (t j) := by
    rw [← hu, Finset.prod_image Nat.succ_injective.injOn]
  rw [htail]
  by_cases h : 0 ∈ s
  · rw [show A = t 0 by simp [A,h]]
    exact Finset.mul_prod_erase s (fun i => coin (t i)) h
  · simp [A, h]

theorem coin_singleton (i : Digit) : coin {i} = (4 : ℝ≥0∞)⁻¹ := by
  simp [coin, uniformOn_univ, Digit]

theorem coin_real (i : Digit) : coin.real {i} = 1/4 := by
  simp [Measure.real, coin_singleton, one_div]

/-- Cylinder transport in one step, without any restriction on the set of tails. -/
theorem cons_mass (i : Digit) {s : Set Words} (hs : MeasurableSet s) :
    (4 : ℝ≥0∞)⁻¹ * law ((cons i) ⁻¹' s) ≤ law s := by
  rw [← coin_singleton, ← Measure.prod_prod, ← prepend_law, Measure.map_apply measurable_prepend hs]
  rw [prepend_law]
  apply measure_mono
  rintro ⟨j,w⟩ ⟨hj,hw⟩
  change j = i at hj
  subst j
  exact hw

def dx (i : Digit) : ℝ := if i.val < 2 then 0 else 2
def dy (i : Digit) : ℝ := if i.val % 2 = 0 then 0 else 2

theorem digit_box (i : Digit) : dx i ∈ Icc (0 : ℝ) 2 ∧ dy i ∈ Icc (0 : ℝ) 2 := by
  simp only [dx, dy, mem_Icc]
  split_ifs <;> norm_num

def coord (d : Digit → ℝ) (w : Words) : ℝ :=
  ∑' n : ℕ, d (w n) * (1/3 : ℝ) ^ (n+1)

theorem coord_measurable (d : Digit → ℝ) : Measurable (coord d) := by
  unfold coord
  apply Measurable.tsum
  intro n
  exact ((measurable_of_countable d).comp (measurable_pi_apply n)).mul measurable_const

theorem coord_series (d : Digit → ℝ) (hd : ∀ i, d i ∈ Icc (0 : ℝ) 2) (w : Words) :
    Summable (fun n : ℕ => d (w n) * (1/3 : ℝ) ^ (n+1)) ∧ coord d w ∈ Icc (0 : ℝ) 1 := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num)).mul_left (2/3 : ℝ)
  have h0 : ∀ n : ℕ, 0 ≤ d (w n) * (1/3 : ℝ) ^ (n+1) :=
    fun n => mul_nonneg (hd _).1 (by positivity)
  have hl : ∀ n : ℕ, d (w n) * (1/3 : ℝ) ^ (n+1) ≤ (2/3) * (1/3 : ℝ) ^ n := by
    intro n
    calc
      _ ≤ 2 * (1/3 : ℝ) ^ (n+1) := mul_le_mul_of_nonneg_right (hd _).2 (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hf := Summable.of_nonneg_of_le h0 hl hs
  refine ⟨hf, tsum_nonneg h0, (Summable.tsum_le_tsum hl hf hs).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem coord_cons (d : Digit → ℝ) (hd : ∀ i, d i ∈ Icc (0 : ℝ) 2)
    (i : Digit) (w : Words) : coord d (cons i w) = (d i + coord d w)/3 := by
  unfold coord
  rw [((coord_series d hd (cons i w)).1).tsum_eq_zero_add]
  simp only [cons, zero_add, pow_one]
  have he : (fun n : ℕ => d (w n) * (1/3 : ℝ) ^ (n+1+1)) =
      fun n : ℕ => d (w n) * (1/3 : ℝ) ^ (n+1) * (1/3) := by
    funext n
    rw [pow_succ _ (n+1), mul_assoc]
  rw [he, tsum_mul_right]
  ring

abbrev X := coord dx
abbrev Y := coord dy

theorem unit_box (w : Words) : X w ∈ Icc (0 : ℝ) 1 ∧ Y w ∈ Icc (0 : ℝ) 1 :=
  ⟨(coord_series dx (fun i => (digit_box i).1) w).2,
   (coord_series dy (fun i => (digit_box i).2) w).2⟩

def line (t : ℝ) (w : Words) : ℝ := Y w - t * X w
def step (t : ℝ) (i : Digit) : ℝ := dy i - t * dx i

theorem line_measurable (t : ℝ) : Measurable (line t) :=
  (coord_measurable dy).sub (measurable_const.mul (coord_measurable dx))

theorem line_cons (t : ℝ) (i : Digit) (w : Words) :
    line t (cons i w) = (step t i + line t w) / 3 := by
  unfold line step X Y
  rw [coord_cons dy (fun i => (digit_box i).2), coord_cons dx (fun i => (digit_box i).1)]
  ring

/-- Condition a complex integral on the first letter. -/
theorem integral_first (f : Words → ℂ) (hf : Integrable f law) :
    ∫ w, f w ∂law = ∑ i : Digit, (1/4 : ℂ) * ∫ w, f (cons i w) ∂law := by
  have hp : MeasurePreserving prepend (coin.prod law) law :=
    ⟨measurable_prepend, prepend_law⟩
  have hi := hp.integrable_comp_of_integrable hf
  have hm : AEStronglyMeasurable f ((coin.prod law).map prepend) := by
    rw [prepend_law]
    exact hf.aestronglyMeasurable
  calc
    _ = ∫ p, (f ∘ prepend) p ∂(coin.prod law) := by
      simpa only [prepend_law, Function.comp_apply] using! integral_map measurable_prepend.aemeasurable hm
    _ = _ := by
      rw [integral_prod _ hi, integral_fintype hi.integral_prod_left]
      simp only [coin_real, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, Function.comp_apply, prepend]

def imageLine (t : ℝ) : Measure ℝ := law.map (line t)
instance imageLine_probability (t : ℝ) : IsProbabilityMeasure (imageLine t) := by
  constructor
  rw [imageLine, Measure.map_apply (line_measurable t) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem line_box {t : ℝ} (ht : 0 ≤ t) (w : Words) :
    line t w ∈ Icc (-t) 1 := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := unit_box w
  unfold line
  constructor <;> nlinarith

end

end ExactResults.DigitPlane
