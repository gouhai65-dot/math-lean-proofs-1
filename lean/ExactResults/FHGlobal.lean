module

public import ExactResults.FHContact

/-! Periodicity, full-measure summability and global null contact. -/

@[expose] public section

namespace ExactResults.FHGlobal

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology
open FHPoles FHClipping FHTail FHConvex FHPeak FHDensity FHContact

noncomputable section

lemma term_periodic (n : ℕ) (x : ℝ) (z : ℤ) : term n (x+z) = term n x := by
  have he := sin_abs_shift ((n:ℝ)*(x+z)) ((n:ℤ)*z)
  rw [show (n:ℝ)*(x+z) - ((↑n*z : ℤ):ℝ) = n*x by push_cast; ring] at he
  unfold term sine
  rw [← sq_abs (Real.sin _), ← he, sq_abs]

lemma value_periodic (x : ℝ) (z : ℤ) : value (x+z) = value x := by
  unfold value
  simp_rw [term_periodic]

lemma unit_shift_null {E : Set ℝ}
    (h : ∀ z : ℤ, volume {x ∈ unit | x + z ∈ E} = 0) : volume E = 0 := by
  let A (z : ℤ) := (fun x : ℝ => x + -(z:ℝ)) ⁻¹' {x ∈ unit | x + z ∈ E}
  have h1 : volume (⋃ z, A z) = 0 := by
    apply measure_iUnion_null
    intro z
    unfold A
    rw [measure_preimage_add_right]
    exact h z
  refine measure_mono_null ?_ h1
  intro x hx
  refine mem_iUnion.mpr ⟨⌊x⌋,?_,?_⟩
  · change x + -(⌊x⌋:ℝ) ∈ unit
    rw [← sub_eq_add_neg]
    exact ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  · simpa using hx

theorem ae_finite :
    ∀ᵐ x : ℝ, Irrational x ∧ Summable (fun n => term n x) := by
  have hu := ae_finite_unit
  rw [ae_restrict_iff' (show MeasurableSet unit from measurableSet_Icc), ae_iff] at hu
  rw [ae_iff]
  apply unit_shift_null
  intro z
  refine measure_mono_null ?_ hu
  rintro x ⟨hx,hn⟩ hf
  obtain ⟨hi,hs⟩ := hf hx
  apply hn
  refine ⟨hi.add_intCast z,?_⟩
  simp_rw [term_periodic]
  exact hs

theorem global_lipschitz_null {E : Set ℝ} (hE : MeasurableSet E)
    {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ x ∈ E, ∀ y ∈ E, |value y - value x| ≤ L * |y-x|) :
    volume E = 0 := by
  obtain ⟨B,hB,hBm,hB0⟩ := exists_measurable_superset_of_null (ae_iff.mp ae_finite)
  rw [← measure_sdiff_null hB0]
  apply unit_shift_null
  intro z
  have hgood : ∀ x : ℝ, x+z ∈ E \ B → Irrational x ∧ Summable (fun n => term n x) := by
    intro x hx
    have hh : Irrational (x+z) ∧ Summable (fun n => term n (x+z)) :=
      by_contradiction (fun hn => hx.2 (hB hn))
    have hi := hh.1.sub_intCast z
    simp only [add_sub_cancel_right] at hi
    simp_rw [term_periodic] at hh
    exact ⟨hi,hh.2⟩
  refine lipschitz_null (measurableSet_Icc.inter
    ((hE.diff hBm).preimage (measurable_id.add_const (z:ℝ)))) (fun _ h => h.1)
    (fun x hx => (hgood x hx.2).1) (fun x hx => (hgood x hx.2).2) ?_
  intro x hx
  refine ⟨L,hL,1,one_pos,?_⟩
  intro y hy _
  simpa only [value_periodic, add_sub_add_right_eq_sub] using hc (x+z) hx.2.1 (y+z) hy.2.1

end

end ExactResults.FHGlobal
