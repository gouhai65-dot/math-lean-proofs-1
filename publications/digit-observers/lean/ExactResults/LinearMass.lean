module

public import ExactResults.CantorFourier
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Local concentration of rational line projections

Linear bounds at all small radii imply absolute continuity by domination
by one-dimensional Hausdorff measure. The ternary maps transport a large
mass ratio down any branch of the interval attractor.
-/

@[expose] public section

namespace ExactResults.LinearMass

open ExactResults.DigitPlane ExactResults.CantorFourier
open MeasureTheory Real Filter Set Topology Metric
open scoped ENNReal

noncomputable section

/-- One-dimensional upper mass bounds imply absolute continuity. -/
theorem linear_ac {ν : Measure ℝ} [IsFiniteMeasure ν] {A δ : ℝ}
    (ha : 0 < A) (hd : 0 < δ)
    (hb : ∀ x : ℝ, ∀ r ∈ Icc (0:ℝ) δ, ν.real (closedBall x r) ≤ A*r) :
    ν ≪ volume := by
  let k := ENNReal.ofReal A
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hk' : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hle : k⁻¹ • ν ≤ Measure.hausdorffMeasure 1 := by
    apply Measure.le_hausdorffMeasure 1 _ (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hd)
    intro s hs
    rw [ENNReal.rpow_one, smul_apply, smul_eq_mul]
    rcases s.eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    have hf := ne_of_lt (hs.trans_lt ENNReal.ofReal_lt_top)
    have hd' : diam s ≤ δ := by
      unfold diam
      simpa [ENNReal.toReal_ofReal hd.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
    have hdiam : s ⊆ closedBall x (diam s) :=
      fun y hy => dist_le_diam_of_mem' hf hy hx
    have hm := (measureReal_mono (μ := ν) hdiam).trans (hb x _ ⟨diam_nonneg,hd'⟩)
    have hν : ν s ≤ k * ediam s := by
      simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν s), k,
        ENNReal.ofReal_mul ha.le, diam, ENNReal.ofReal_toReal hf]
        using ENNReal.ofReal_le_ofReal hm
    exact (mul_le_mul_right hν _).trans_eq (by rw [← mul_assoc, ENNReal.inv_mul_cancel hk hk',one_mul])
  rw [hausdorffMeasure_real] at hle
  intro s hs
  have h := hle s
  rw [hs, smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at h
  exact h.resolve_left (by simpa using hk')

theorem large_closed {ν : Measure ℝ} [IsFiniteMeasure ν] (hn : ¬ν ≪ volume)
    {A δ : ℝ} (ha : 0 < A) (hd : 0 < δ) :
    ∃ x : ℝ, ∃ r ∈ Icc (0:ℝ) δ, A*r < ν.real (closedBall x r) := by
  by_contra! h
  exact hn (linear_ac ha hd h)

/-- Use a slightly larger open ball so that the inequality is strict throughout
a whole interval of nearby centres. -/
theorem large_open {ν : Measure ℝ} [IsFiniteMeasure ν] (hn : ¬ν ≪ volume)
    {A δ : ℝ} (ha : 0 < A) (hd : 0 < δ) :
    ∃ x : ℝ, ∃ r ∈ Ioo (0:ℝ) δ, A*r < ν.real (ball x r) := by
  obtain ⟨x,r,⟨hr,hr'⟩,hm⟩ := large_closed hn ha (half_pos hd)
  have ht : r < min δ (ν.real (closedBall x r)/A) :=
    lt_min (by linarith) ((lt_div_iff₀ ha).mpr (by linarith))
  obtain ⟨u,hu,hu'⟩ := exists_between ht
  have hmu := (lt_div_iff₀ ha).mp (lt_min_iff.mp hu').2
  refine ⟨x,u,⟨hr.trans_lt hu,(lt_min_iff.mp hu').1⟩,?_⟩
  rw [mul_comm]
  exact hmu.trans_le (measureReal_mono (closedBall_subset_ball hu))

/-- The four images of the proposed support cover that whole interval. -/
theorem backward {t z : ℝ} (ht : t ∈ Icc (1:ℝ) (3/2)) (hz : z ∈ Icc (-t) 1) :
    ∃ i : Digit, ∃ y ∈ Icc (-t) 1, z = (step t i + y)/3 := by
  obtain ⟨ht₁,ht₂⟩ := ht
  obtain ⟨hz₁,hz₂⟩ := hz
  by_cases h₂ : 3*z ≤ 1-2*t
  · refine ⟨2, 3*z+2*t, ?_, ?_⟩
    · constructor <;> linarith
    · norm_num [step,dx,dy]
      ring
  by_cases h₃ : 3*z ≤ 3-2*t
  · refine ⟨3,3*z-2+2*t,?_,?_⟩
    · constructor <;> linarith
    · norm_num [step,dx,dy]
      ring
  by_cases h₀ : 3*z ≤ 1
  · refine ⟨0,3*z,?_,?_⟩
    · constructor <;> linarith
    · norm_num [step,dx,dy]
  refine ⟨1,3*z-2,?_,?_⟩
  · constructor <;> linarith
  · norm_num [step,dx,dy]

/-- Push a ball through an individual similarity, retaining at least a quarter
of its mass. This does not require the projected pieces to be disjoint. -/
theorem ball_transfer (t x r : ℝ) (i : Digit) :
    (imageLine t).real (ball x r)/4 ≤
    (imageLine t).real (ball ((step t i + x)/3) (r/3)) := by
  let s := line t ⁻¹' ball ((step t i + x)/3) (r/3)
  have hsub : line t ⁻¹' ball x r ⊆ cons i ⁻¹' s := by
    intro w hw
    change line t (cons i w) ∈ ball _ _
    rw [mem_ball, Real.dist_eq, line_cons,
        show (step t i + line t w)/3 - (step t i + x)/3 =
          (line t w - x)/3 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact div_lt_div_of_pos_right (by simpa [mem_ball, Real.dist_eq] using hw) (by norm_num)
  have hc := cons_mass i (s := s) (line_measurable t isOpen_ball.measurableSet)
  have h : (4:ℝ≥0∞)⁻¹ * law (line t ⁻¹' ball x r) ≤ law s :=
    (mul_le_mul_right (measure_mono hsub) _).trans hc
  have ht := ENNReal.toReal_mono (measure_ne_top law s) h
  rw [measureReal_def, measureReal_def, imageLine,
    Measure.map_apply (line_measurable t) isOpen_ball.measurableSet,
    Measure.map_apply (line_measurable t) isOpen_ball.measurableSet]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, mul_comm] at ht
  rw [div_eq_mul_inv]
  exact ht

/-- Concentration at any prescribed resolution, with the centre close to z. -/
theorem near_step {t : ℝ} (ht : t ∈ Icc (1:ℝ) (3/2)) (hn : ¬imageLine t ≪ volume)
    (k : ℕ) (z : ℝ) (hz : z ∈ Icc (-t) 1) (A : ℝ) (ha : 0 < A) :
    ∃ x : ℝ, |x-z| < 4*(1/3:ℝ)^k ∧ ∃ r ∈ Ioo (0:ℝ) ((1/3:ℝ)^k),
      A*r < (imageLine t).real (ball x r) := by
  induction k generalizing z A with
  | zero =>
    obtain ⟨x,r,hr,hm⟩ := large_open hn ha (show (0:ℝ)<1 by norm_num)
    have hp := (mul_pos ha hr.1).trans hm
    rw [measureReal_def, imageLine,
      Measure.map_apply (line_measurable t) isOpen_ball.measurableSet] at hp
    have hex : (line t ⁻¹' ball x r).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at hp
      simp at hp
    obtain ⟨w,hw⟩ := hex
    have hw' : |line t w - x| < r := by simpa [mem_ball, Real.dist_eq] using hw
    obtain ⟨hl,hu⟩ := line_box (show 0 ≤ t by linarith [ht.1]) w
    rw [pow_zero]
    refine ⟨x, ?_, r, hr, hm⟩
    rw [abs_lt] at hw' ⊢
    constructor <;> linarith [hz.1,hz.2,hr.2,ht.2]
  | succ k ih =>
    obtain ⟨i,y,hy,he⟩ := backward ht hz
    obtain ⟨x,hx,r,hr,hm⟩ := ih y hy (2*A) (by positivity)
    refine ⟨(step t i+x)/3, ?_, r/3, ?_, ?_⟩
    · rw [he, show (step t i+x)/3 - (step t i+y)/3 = (x-y)/3 by ring,
        abs_div, abs_of_pos (by norm_num : (0:ℝ)<3), pow_succ]
      linarith
    · rw [pow_succ]
      constructor <;> linarith [hr.1,hr.2]
    · exact lt_of_lt_of_le (by nlinarith [mul_pos ha hr.1]) (ball_transfer t x r i)

/-- Points with a mass-to-radius ratio exceeding A before the scale δ. -/
def peaks (ν : Measure ℝ) (A δ : ℝ) :=
  {x : ℝ | ∃ r ∈ Ioo (0:ℝ) δ, A*r < ν.real (ball x r)}

theorem peaks_open (ν : Measure ℝ) [IsFiniteMeasure ν] {A δ : ℝ}
    (ha : 0 < A) : IsOpen (peaks ν A δ) := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨r,hr,hm⟩
  have ht : r < min δ (ν.real (ball x r)/A) :=
    lt_min hr.2 ((lt_div_iff₀ ha).mpr (by linarith))
  obtain ⟨u,hu,hu'⟩ := exists_between ht
  refine ⟨u-r,sub_pos.mpr hu,?_⟩
  intro y hy
  have hsub : ball x r ⊆ ball y u := by
    intro z hz
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z x y, dist_comm y x]
  have hmu := (lt_div_iff₀ ha).mp (lt_min_iff.mp hu').2
  refine ⟨u,⟨hr.1.trans hu,(lt_min_iff.mp hu').1⟩,?_⟩
  rw [mul_comm]
  exact hmu.trans_le (measureReal_mono hsub)

theorem peaks_near {t : ℝ} (ht : t ∈ Icc (1:ℝ) (3/2)) (hn : ¬imageLine t ≪ volume)
    {A δ z ε : ℝ} (ha : 0 < A) (hd : 0 < δ) (hz : z ∈ Icc (-t) 1) (he : 0 < ε) :
    ∃ x ∈ peaks (imageLine t) A δ, |x-z| < ε := by
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds
    (lt_min hd (show (0:ℝ)<ε/4 by positivity)))).exists
  change (1/3:ℝ)^k < min δ (ε/4) at hk
  obtain ⟨x,hx,r,hr,hm⟩ := near_step ht hn k z hz A ha
  exact ⟨x,⟨r,⟨hr.1,hr.2.trans (lt_min_iff.mp hk).1⟩,hm⟩,
    by linarith [(lt_min_iff.mp hk).2]⟩

end

end ExactResults.LinearMass
