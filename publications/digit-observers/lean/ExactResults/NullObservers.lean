module

public import ExactResults.Observers
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Group.Prod

/-!
# The constructed residual set has area zero

A single line test suffices. The result only concerns this particular
set of observers. It gives no size bound for all bad observers.
-/

@[expose] public section

namespace ExactResults.NullObservers

open ExactResults.DigitPlane ExactResults.Observers ExactResults.LinearMass
open MeasureTheory Real Filter Set Topology Metric
open scoped ENNReal

noncomputable section

/-- The centres of intervals carrying arbitrarily large mass per radius. -/
def infinitePeaks (ν : Measure ℝ) :=
  ⋂ n : ℕ, peaks ν (n+1) (1 / (n+1))

theorem infinitePeaks_null (ν : Measure ℝ) [IsFiniteMeasure ν] :
    volume (infinitePeaks ν) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, ν.rnDeriv_ne_top volume] with x hx hf
  let D := (ν.rnDeriv volume x).toReal + 1
  have ht := (ENNReal.tendsto_toReal hf).comp hx
  have hD : (ν.rnDeriv volume x).toReal < D := lt_add_one _
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually (gt_mem_nhds hD))
  change 0 < δ at hδ
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2*D) (1/δ))
  have hn' : 1/((n:ℝ)+1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hh := (div_lt_iff₀ hδ).mp (max_lt_iff.mp hn).2
    nlinarith
  intro hp
  obtain ⟨r,hr,hbig⟩ := mem_iInter.mp hp n
  have hsmall := hsub (show r ∈ Ioo (0:ℝ) δ from ⟨hr.1,hr.2.trans hn'⟩)
  change (ν (closedBall x r) / volume (closedBall x r)).toReal < D at hsmall
  have hr' := hr.1
  rw [Real.volume_closedBall, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity),
      div_lt_iff₀ (by positivity)] at hsmall
  have hinc := measureReal_mono (μ := ν) (ball_subset_closedBall (x := x) (ε := r))
  rw [measureReal_def ν (closedBall x r)] at hinc
  nlinarith [(max_lt_iff.mp hn).1]

theorem difference_null {B : Set ℝ} (h : volume B = 0) :
    volume ((fun z : ℝ × ℝ => z.2 - z.1) ⁻¹' B) = 0 := by
  have hp := (Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_prod_sub (volume : Measure ℝ) volume).quasiMeasurePreserving)
  exact hp.preimage_null h

/-- Area is measured in the ambient plane. No measure on a subtype is selected. -/
theorem good_area_zero :
    volume ((fun o : Observer => o.val) '' good) = 0 := by
  apply measure_mono_null _ (difference_null (infinitePeaks_null (imageLine 1)))
  rintro _ ⟨o,ho,rfl⟩
  let t : Slope := ⟨1,by norm_num⟩
  change o.val.2 - o.val.1 ∈ infinitePeaks (imageLine 1)
  refine mem_iInter.mpr fun n => ?_
  have hh := mem_iInter.mp ho (t,n)
  change o.val.2 - slope t * o.val.1 ∈ peaks (imageLine (slope t)) (n+1) (1/(n+1)) at hh
  simpa only [Observers.slope,t,Rat.cast_one,one_mul] using hh

end

end ExactResults.NullObservers
