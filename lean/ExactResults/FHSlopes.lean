module

public import ExactResults.FHGlobal

/-! Slope bounds for simple zeros on a countable topological basis. -/

@[expose] public section

namespace ExactResults.FHSlopes

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped Topology
open FHPoles FHClipping FHTail FHConvex FHPeak FHDensity FHContact FHGlobal

noncomputable section

abbrev Plane := ℝ × ℝ
def graphPoint (x : ℝ) : Plane := (x,value x)

def Slopes (f : Plane → ℝ) (U : Set Plane) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ U, ∀ t ∈ U, f s = 0 → f t = 0 → |s.2 - t.2| ≤ L*|s.1 - t.1|

/-- Local slope control from continuous divided differences. -/
lemma slopes_local {f : Plane → ℝ} {a b : Plane × Plane → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hd : ∀ s t, f s - f t = (s.1 - t.1)*a (s,t) + (s.2 - t.2)*b (s,t))
    {z : Plane} (hz : b (z,z) ≠ 0) :
    ∃ U ∈ countableBasis Plane, z ∈ U ∧ Slopes f U := by
  let A := |a (z,z)| + 1
  let B := |b (z,z)| / 2
  have hA : 0 < A := by unfold A; positivity
  have hh := abs_pos.mpr hz
  have hB : 0 < B := by unfold B; positivity
  have he : ∀ᶠ w in 𝓝 (z,z), |a w| < A := ContinuousAt.eventually_lt
    (f := fun w => |a w|) (g := fun _ => A) ha.abs.continuousAt continuousAt_const (by
      unfold A; linarith)
  have he' : ∀ᶠ w in 𝓝 (z,z), B < |b w| := ContinuousAt.eventually_lt
    (f := fun _ => B) (g := fun w => |b w|) continuousAt_const hb.abs.continuousAt (by
      unfold B; linarith)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (he.and he')
  obtain ⟨U,hU,hzU,hsub⟩ := (isBasis_countableBasis Plane).mem_nhds_iff.mp (ball_mem_nhds z hr)
  refine ⟨U,hU,hzU,A/B,by positivity,?_⟩
  intro s hs t ht hfs hft
  obtain ⟨ha',hb'⟩ := hr' (y := (s,t)) (by
    rw [Prod.dist_eq]; exact max_lt (mem_ball.mp (hsub hs)) (mem_ball.mp (hsub ht)))
  have heq : (s.2 - t.2)*b (s,t) = -((s.1 - t.1)*a (s,t)) := by
    linarith [hd s t]
  rw [div_mul_eq_mul_div, le_div_iff₀ hB]
  calc
    _ ≤ |s.2 - t.2| * |b (s,t)| := mul_le_mul_of_nonneg_left hb'.le (abs_nonneg _)
    _ = |s.1 - t.1| * |a (s,t)| := by rw [← abs_mul, heq, abs_neg, abs_mul]
    _ ≤ _ := by rw [mul_comm A]; exact mul_le_mul_of_nonneg_left ha'.le (abs_nonneg _)

/-- A.e. the graph misses every simple zero. This avoids a choice of
implicit branches and only quantifies over a countable basis. -/
theorem ae_avoid_simple {f : Plane → ℝ} (hf : Continuous f) {a b : Plane × Plane → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hd : ∀ s t, f s - f t = (s.1 - t.1)*a (s,t) + (s.2 - t.2)*b (s,t)) :
    ∀ᵐ x : ℝ, f (graphPoint x) = 0 → b (graphPoint x,graphPoint x) = 0 := by
  have ht : ∀ᵐ x : ℝ, ∀ U ∈ countableBasis Plane,
      Slopes f U → graphPoint x ∈ U → f (graphPoint x) ≠ 0 := by
    apply (ae_ball_iff (countable_countableBasis Plane)).mpr
    intro U hU
    by_cases hs : Slopes f U
    · have hgp : Measurable graphPoint := measurable_id.prodMk measurable_value
      let E := {x : ℝ | graphPoint x ∈ U ∧ f (graphPoint x) = 0}
      have hE : MeasurableSet E := (((isBasis_countableBasis Plane).isOpen hU).measurableSet.inter
        (isClosed_eq hf continuous_const).measurableSet).preimage hgp
      obtain ⟨L,hL,h⟩ := hs
      have he : volume E = 0 := global_lipschitz_null hE hL (by
        intro x hx y hy
        exact h _ hy.1 _ hx.1 hy.2 hx.2)
      rw [ae_iff]
      refine measure_mono_null ?_ he
      intro x hx
      by_contra hn
      exact hx (fun _ hu hz => hn ⟨hu,hz⟩)
    · exact Eventually.of_forall fun _ h => (hs h).elim
  filter_upwards [ht] with x hx
  intro h0
  by_contra hb0
  obtain ⟨U,hU,hg,hs⟩ := slopes_local ha hb hd hb0
  exact hx U hU hs hg h0

end

end ExactResults.FHSlopes
