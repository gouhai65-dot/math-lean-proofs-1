module

public import ExactResults.LinearMass
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Residual observers of a Cantor product

Use the relative topology of the open square. The same observer works
at all rational slopes in the interval and at arbitrarily small scales.
-/

@[expose] public section

namespace ExactResults.Observers

open ExactResults.DigitPlane ExactResults.CantorFourier ExactResults.LinearMass
open MeasureTheory Real Filter Set Topology Metric
open scoped ENNReal

noncomputable section

def square : Set (ℝ × ℝ) := (Ioo (-11/10) (-9/10)) ×ˢ (Ioo (-11/10) (-9/10))
abbrev Observer := ↥square
abbrev Slope := {t : ℚ // (t:ℝ) ∈ Icc (1:ℝ) (3/2)}
abbrev slope (t : Slope) : ℝ := (t.val:ℝ)
abbrev height (t : Slope) (o : Observer) := o.val.2 - slope t * o.val.1

theorem square_open : IsOpen square := isOpen_Ioo.prod isOpen_Ioo
theorem square_nonempty : square.Nonempty :=
  ⟨(-1,-1),by norm_num [square]⟩

theorem height_range (t : Slope) (o : Observer) : height t o ∈ Icc (-(slope t)) 1 := by
  obtain ⟨⟨hx₁,hx₂⟩,hy₁,hy₂⟩ := o.property
  have ht : slope t ∈ Icc (1:ℝ) (3/2) := t.property
  unfold height
  have hpos : 0 < slope t := by linarith [ht.1]
  constructor <;> nlinarith [ht.1,ht.2,mul_lt_mul_of_pos_left hx₁ hpos,
    mul_lt_mul_of_pos_left hx₂ hpos]

theorem nonac (t : Slope) : ¬imageLine (slope t) ≪ volume := by
  apply rational_projection t.val.num t.val.den t.val.den_pos
  rw [slope, Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast t.val.den_ne_zero : (t.val.den:ℝ) ≠ 0)]

def tests (i : Slope × ℕ) : Set Observer :=
  height i.1 ⁻¹' peaks (imageLine (slope i.1)) (i.2+1 : ℝ) (1 / (i.2+1 : ℝ))

theorem tests_open (i : Slope × ℕ) : IsOpen (tests i) := by
  have hc : Continuous (height i.1) :=
    (continuous_snd.comp continuous_subtypeVal).sub
      (continuous_const.mul (continuous_fst.comp continuous_subtypeVal))
  exact (peaks_open _ (by positivity : (0:ℝ) < i.2+1)).preimage hc

theorem tests_dense (i : Slope × ℕ) : Dense (tests i) := by
  apply Metric.dense_iff.mpr
  intro o ε hε
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp square_open o.val o.property
  obtain ⟨x,hx,hclose⟩ := peaks_near i.1.property (nonac i.1)
    (by positivity : (0:ℝ) < i.2+1) (by positivity : (0:ℝ) < 1/(i.2+1:ℝ))
    (height_range i.1 o) (lt_min hr hε)
  let p : ℝ × ℝ := (o.val.1, x + slope i.1*o.val.1)
  have hp : dist p o.val < min r ε := by
    rw [Prod.dist_eq]
    change max (dist o.val.1 o.val.1) (dist (x+slope i.1*o.val.1) o.val.2) < min r ε
    rw [dist_self, Real.dist_eq, show x+slope i.1*o.val.1-o.val.2 = x-height i.1 o by
      unfold height; ring]
    exact max_lt (lt_min hr hε) hclose
  let o' : Observer := ⟨p,hs (mem_ball.mpr (lt_min_iff.mp hp).1)⟩
  refine ⟨o',mem_ball.mpr ?_,?_⟩
  · exact (lt_min_iff.mp hp).2
  · change height i.1 o' ∈ peaks _ _ _
    have hh : height i.1 o' = x := add_sub_cancel_right _ _
    rwa [hh]

def good : Set Observer := ⋂ i : Slope × ℕ, tests i

theorem residual : IsGδ good ∧ Dense good := by
  let _ : BaireSpace Observer := square_open.baireSpace
  exact ⟨IsGδ.iInter_of_isOpen tests_open, dense_iInter_of_isOpen tests_open tests_dense⟩

def viewing (o : Observer) (w : Words) : ℝ := arctan ((Y w-o.val.2)/(X w-o.val.1))
def angular (o : Observer) : Measure ℝ := law.map (viewing o)

theorem viewing_measurable (o : Observer) : Measurable (viewing o) :=
  continuous_arctan.measurable.comp (((coord_measurable dy).sub measurable_const).div
    ((coord_measurable dx).sub measurable_const))

instance angular_probability (o : Observer) : IsProbabilityMeasure (angular o) := by
  constructor
  rw [angular, Measure.map_apply (viewing_measurable o) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem arctan_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |arctan a - arctan b| ≤ |a-b| := by
  have h : a * -b < 1 := by nlinarith
  rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add h, ← sub_eq_add_neg]
  refine Real.abs_arctan_le_abs.trans ?_
  rw [abs_div, abs_of_pos (by nlinarith : (0:ℝ) < 1-a * -b)]
  exact div_le_self (by positivity) (by nlinarith)

theorem view_bound (o : Observer) (t : Slope) {w : Words} {r : ℝ}
    (h : line (slope t) w ∈ ball (height t o) r) :
    viewing o w ∈ ball (arctan (slope t)) (2*r) := by
  have hu : (9:ℝ)/10 < X w-o.val.1 := by linarith [o.property.1.2,(unit_box w).1.1]
  have hu' : 0 < X w-o.val.1 := by linarith
  have hv : 0 ≤ Y w-o.val.2 := by linarith [o.property.2.2,(unit_box w).2.1]
  rw [mem_ball, Real.dist_eq] at h ⊢
  refine lt_of_le_of_lt (arctan_bound (div_nonneg hv hu'.le) (by linarith [t.property.1])) ?_
  rw [div_sub' hu'.ne', abs_div, abs_of_pos hu', div_lt_iff₀ hu']
  have hnum : Y w - o.val.2 - (X w - o.val.1) * slope t = line (slope t) w - height t o := by
    unfold line height
    ring
  rw [hnum]
  have hr := (abs_nonneg _).trans_lt h
  nlinarith

theorem angle_mass (o : Observer) (t : Slope) (r : ℝ) :
    (imageLine (slope t)).real (ball (height t o) r) ≤
       (angular o).real (ball (arctan (slope t)) (2*r)) := by
  rw [measureReal_def,measureReal_def,imageLine,angular,
    Measure.map_apply (line_measurable _) isOpen_ball.measurableSet,
    Measure.map_apply (viewing_measurable _) isOpen_ball.measurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono fun _ h => view_bound o t h

def arc := Ioo (arctan 1) (arctan (3/2))

theorem arc_open : IsOpen arc := isOpen_Ioo

theorem arc_nonempty : arc.Nonempty :=
  Set.nonempty_Ioo.mpr (arctan_lt_arctan_iff.mpr (by norm_num))

theorem rational_direction {U : Set ℝ} (hu : IsOpen U) (hne : (U ∩ arc).Nonempty) :
    ∃ t : Slope, arctan (slope t) ∈ U ∩ arc := by
  obtain ⟨z,hz,ha⟩ := hne
  have ht := arctan_tan ((neg_pi_div_two_lt_arctan _).trans ha.1)
    (ha.2.trans (arctan_lt_pi_div_two _))
  have ho := (hu.inter arc_open).preimage continuous_arctan
  have hm : tan z ∈ arctan ⁻¹' (U ∩ arc) := by
    rw [mem_preimage, ht]
    exact ⟨hz,ha⟩
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp ho _ hm
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
    (show tan z-δ < tan z+δ by linarith)
  have h : arctan (q:ℝ) ∈ U ∩ arc := by
    apply hb
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hr : (q:ℝ) ∈ Icc (1:ℝ) (3/2) :=
    ⟨(arctan_lt_arctan_iff.mp h.2.1).le,(arctan_lt_arctan_iff.mp h.2.2).le⟩
  exact ⟨⟨q,hr⟩,h⟩

/-- Every open subarc admits open intervals with arbitrarily large average
angular mass per unit length. All statements use radians. -/
theorem unbounded {o : Observer} (ho : o ∈ good)
    {U : Set ℝ} (hu : IsOpen U) (hne : (U ∩ arc).Nonempty) (K : ℝ) :
    ∃ a r : ℝ, 0 < r ∧ ball a r ⊆ U ∩ arc ∧
      K * volume.real (ball a r) < (angular o).real (ball a r) := by
  obtain ⟨t,ht⟩ := rational_direction hu hne
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hu.inter arc_open) _ ht
  obtain ⟨n,hn⟩ := exists_nat_gt (max (4*K) (2/ε))
  have hh := mem_iInter.mp ho (t,n)
  change height t o ∈ peaks (imageLine (slope t)) (n+1:ℝ) (1/(n+1:ℝ)) at hh
  obtain ⟨r,⟨hr,hr'⟩,hm⟩ := hh
  have hε' : 2*r < ε := by
    have hn' : (2:ℝ)/ε < n+1 := by linarith [(max_lt_iff.mp hn).2]
    have hn'' := (div_lt_iff₀ hε).mp hn'
    have hrr := (lt_div_iff₀ (by positivity : (0:ℝ)<n+1)).mp hr'
    exact lt_of_mul_lt_mul_right (a := (n+1:ℝ)) (by nlinarith) (by positivity)
  refine ⟨_,2*r,by positivity, (ball_subset_ball hε'.le).trans hball, ?_⟩
  have hvol : volume.real (ball (arctan (slope t)) (2*r)) = 2*(2*r) := by
    rw [measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal (by positivity)]
  rw [hvol]
  have hk' := (max_lt_iff.mp hn).1
  exact lt_of_le_of_lt (by nlinarith) (hm.trans_le (angle_mass o t r))

/-- An extended-valued density on the arc, with its full measure identity.
Measurability is not needed separately for the nonexistence argument. -/
def Represents (o : Observer) (f : ℝ → ℝ≥0∞) : Prop :=
  ∀ s : Set ℝ, MeasurableSet s → s ⊆ arc → angular o s = ∫⁻ x in s, f x

theorem no_essential_bound {o : Observer} (ho : o ∈ good)
    {f : ℝ → ℝ≥0∞} (hf : Represents o f) {U : Set ℝ} (hu : IsOpen U)
    (hne : (U ∩ arc).Nonempty) (K : ℝ≥0∞) (hK : K ≠ ∞) :
    ¬(∀ᵐ x ∂(volume.restrict (U ∩ arc)), f x ≤ K) := by
  intro h
  obtain ⟨a,r,hr,hsub,hbig⟩ := unbounded ho hu hne K.toReal
  have hm : MeasurableSet (ball a r) := isOpen_ball.measurableSet
  have hk : angular o (ball a r) ≤ K * volume (ball a r) := by
    rw [hf _ hm (hsub.trans inter_subset_right), ← setLIntegral_const]
    exact lintegral_mono_ae (ae_mono (Measure.restrict_mono hsub le_rfl) h)
  have hc : K * volume (ball a r) ≠ ∞ := ENNReal.mul_ne_top hK
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
  have hu' := ENNReal.toReal_mono hc hk
  rw [ENNReal.toReal_mul] at hu'
  exact (not_lt_of_ge hu') hbig

/-- Even allowing infinity, no upper semicontinuous representative is possible. -/
theorem no_upper_semicontinuous {o : Observer} (ho : o ∈ good) :
    ¬∃ f : ℝ → ℝ≥0∞, Represents o f ∧ UpperSemicontinuousOn f arc := by
  rintro ⟨f,hf,husc⟩
  have htop : ∀ x ∈ arc, f x = ∞ := by
    intro x hx
    by_contra hfin
    obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt hfin
    have hl := (upperSemicontinuousWithinAt_iff.mp (husc x hx)) _ hm
    rw [arc_open.nhdsWithin_eq hx] at hl
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hl
    refine no_essential_bound ho hf (U := ball x r) isOpen_ball
      ⟨x, mem_ball_self hr,hx⟩ m (by simp) ?_
    filter_upwards [ae_restrict_mem (isOpen_ball.inter arc_open).measurableSet] with z hz
    exact (hb hz.1).le
  have ha : volume arc ≠ 0 := (arc_open.measure_pos volume arc_nonempty).ne'
  have hi : angular o arc = ∞ := by
    rw [hf _ arc_open.measurableSet (Subset.refl _)]
    have he : (∫⁻ x in arc, f x) = ∫⁻ _ in arc, (∞ : ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem arc_open.measurableSet] with x hx
      exact htop x hx
    rw [he, setLIntegral_const, ENNReal.top_mul ha]
  exact (measure_ne_top (angular o) arc) hi

/-- A single dense Gδ of observers has both obstruction properties. -/
theorem cantor_observers :
    ∃ G : Set Observer, IsGδ G ∧ Dense G ∧ G.Nonempty ∧
      ∀ o ∈ G, (¬∃ f, Represents o f ∧ UpperSemicontinuousOn f arc) ∧
        ∀ U : Set ℝ, IsOpen U → (U ∩ arc).Nonempty → ∀ K : ℝ,
          ∃ a r : ℝ, 0 < r ∧ ball a r ⊆ U ∩ arc ∧
            K * volume.real (ball a r) < (angular o).real (ball a r) := by
  let _ : Nonempty Observer := square_nonempty.to_subtype
  exact ⟨good,residual.1,residual.2,residual.2.nonempty,fun _ ho =>
    ⟨no_upper_semicontinuous ho,fun _ hU hne K => unbounded ho hU hne K⟩⟩

end

end ExactResults.Observers
