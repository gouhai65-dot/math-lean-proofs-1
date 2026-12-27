module

public import ExactResults.FHTail

/-! One density point at unboundedly many cutoffs, and simultaneous shifts. -/

@[expose] public section

namespace ExactResults.FHDensity

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
open FHPoles FHClipping FHTail

noncomputable section

def DenseAt (E : Set ℝ) (x : ℝ) : Prop :=
  Tendsto (fun r => volume (E ∩ closedBall x r) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 1)

def Recurrent (a x : ℝ) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, m ≤ N ∧ 0 < N ∧ near N a x ∧ tailOK N a x

/-- Quantifiers: the point and both constants are fixed before the
unbounded sequence of cutoffs. No independence assumption is needed. -/
theorem often_good {E : Set ℝ} (hs : E ⊆ unit) (hp : volume E ≠ 0) :
    ∃ a > 0, ∃ x ∈ E, Recurrent a x := by
  have hf : volume E ≠ ∞ := measure_ne_top_of_subset hs (by
    unfold unit; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let t := (volume E).toReal
  have ht : 0 < t := ENNReal.toReal_pos hp hf
  let a := 21/t
  have ha : 0 < a := by unfold a; positivity
  have hc : ENNReal.ofReal (16/a) + ENNReal.ofReal (4/a) < volume E := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hf).mpr
    change 16 / a + 4 / a < t
    unfold a
    field_simp
    linarith
  let bad (N : ℕ) := {x ∈ unit | ¬ tailOK N a x} ∪ {x ∈ unit | ¬ near N a x}
  let lost (m : ℕ) := {x | ∀ N : ℕ, m ≤ N → 0 < N → x ∈ bad N}
  have hm : Monotone lost := by
    intro i j hij x hx N hN hp'
    exact hx N (hij.trans hN) hp'
  have hl : volume (⋃ m, lost m) < volume E := by
    rw [hm.measure_iUnion]
    apply lt_of_le_of_lt _ hc
    refine iSup_le fun m => ?_
    have hsub : lost m ⊆ bad (m+1) := fun _ hx => hx _ (by omega) (by omega)
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (tail_estimate (by omega : 0 < m+1) ha) (far_poles (by omega : 0 < m+1) ha)))
  refine ⟨a,ha,?_⟩
  by_contra! hn
  apply (not_le.mpr hl)
  apply measure_mono
  intro x hx
  have he := hn x hx
  unfold Recurrent at he
  push Not at he
  obtain ⟨m,hm'⟩ := he
  apply mem_iUnion.mpr
  refine ⟨m,?_⟩
  intro N hN hp'
  by_cases e : near N a x
  · exact Or.inl ⟨hs hx, hm' N hN hp' e⟩
  · exact Or.inr ⟨hs hx,e⟩

lemma ae_finite_unit :
    ∀ᵐ x ∂volume.restrict unit, Irrational x ∧ Summable (fun n => term n x) := by
  have hu : MeasurableSet unit := measurableSet_Icc
  rw [ae_restrict_iff' hu]
  have hi : ∀ᵐ x : ℝ, Irrational x := by
    rw [ae_iff]
    rw [show {x : ℝ | ¬ Irrational x} = Set.range (Rat.cast : ℚ → ℝ) by
      ext x; simp [Irrational]]
    exact (Set.countable_range (Rat.cast : ℚ → ℝ)).measure_zero volume
  have hv : volume {x ∈ unit | ¬ Summable (fun n => term n x)} = 0 := by
    by_contra hn
    obtain ⟨a,_,x,hx,hr⟩ := often_good (E := {x ∈ unit | ¬ Summable (fun n => term n x)}) (fun _ h => h.1) hn
    obtain ⟨N,_,_,_,h⟩ := hr 1
    exact hx.2 (value_bounds h).1
  have ha := ae_iff.mpr (show volume {x | ¬ (x ∈ unit → Summable (fun n => term n x))} = 0
    from by simpa only [not_imp] using hv)
  filter_upwards [hi, ha] with x hx hxu hu'
  exact ⟨hx,hxu hu'⟩

theorem common_center {E : Set ℝ} (hE : MeasurableSet E) (hs : E ⊆ unit)
    (hp : volume E ≠ 0) :
    ∃ a > 0, ∃ x ∈ E, DenseAt E x ∧ Recurrent a x := by
  have hd : ∀ᵐ x ∂volume, x ∈ E → DenseAt E x :=
    (ae_restrict_iff' hE).mp (Besicovitch.ae_tendsto_measure_inter_div volume E)
  let bad := {x | ¬(x ∈ E → DenseAt E x)}
  have he : volume (E \ bad) = volume E := measure_sdiff_null (ae_iff.mp hd)
  have hp' : volume (E \ bad) ≠ 0 := he ▸ hp
  obtain ⟨a,ha,x,hx,hr⟩ := often_good (E := E \ bad) (sdiff_subset.trans hs) hp'
  have hdx : x ∈ E → DenseAt E x := not_not.mp hx.2
  exact ⟨a,ha,x,hx.1,hdx hx.1,hr⟩

lemma tiny_complement {E : Set ℝ} {x e : ℝ} (hE : MeasurableSet E)
    (hd : DenseAt E x) (he : 0 < e) :
    ∃ u > 0, ∀ r : ℝ, 0 < r → r < u → volume.real (closedBall x r \ E) < e*r/4 := by
  have ht := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp hd
  have he' := ht.eventually_const_lt (show 1-e/8 < (1 : ℝ≥0∞).toReal by
    rw [ENNReal.toReal_one]; linarith)
  obtain ⟨u,hu,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he'
  refine ⟨u,hu,?_⟩
  intro r hr hru
  have ht' : 1-e/8 < (volume (E ∩ closedBall x r) / volume (closedBall x r)).toReal :=
    h (show r ∈ Ioo 0 u from ⟨hr,hru⟩)
  rw [ENNReal.toReal_div, ← measureReal_def, ← measureReal_def, Real.volume_real_closedBall hr.le,
    lt_div_iff₀ (by positivity), inter_comm] at ht'
  have hdiff := measureReal_inter_add_sdiff (μ := volume) (s := closedBall x r) hE
    measure_closedBall_lt_top.ne
  rw [Real.volume_real_closedBall hr.le] at hdiff
  linarith

theorem paired_window {E : Set ℝ} {x e : ℝ} (hE : MeasurableSet E)
    (hd : DenseAt E x) (he : 0 < e) (he1 : e ≤ 1/2) :
    ∃ u > 0, ∀ r : ℝ, 0 < r → r < u → ∃ h : ℝ,
      (1-e)*r < h ∧ h < (1-e/2)*r ∧ x+h ∈ E ∧ x-h ∈ E := by
  obtain ⟨u,hu,hu'⟩ := tiny_complement hE hd he
  refine ⟨u,hu,?_⟩
  intro r hr hru
  let D := closedBall x r \ E
  have hD : MeasurableSet D := measurableSet_closedBall.diff hE
  let A := (fun h : ℝ => x+h) ⁻¹' D
  let B := (fun h : ℝ => x-h) ⁻¹' D
  have ha : volume A = volume D :=
    (measurePreserving_add_left volume x).measure_preimage hD.nullMeasurableSet
  have hb : volume B = volume D := by
    have he : B = (fun h : ℝ => (-1) * h) ⁻¹' A := by
      ext t
      simp only [A, B, mem_preimage, neg_one_mul, sub_eq_add_neg]
    rw [he, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0), ha]
    simp
  have hfin : volume D ≠ ∞ := measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  have hf : volume (A ∪ B) ≠ ∞ := by
    apply ne_of_lt
    apply (measure_union_le _ _).trans_lt
    rw [ha,hb]
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin,lt_top_iff_ne_top.mpr hfin⟩
  by_contra! hh
  have hi : Ioo ((1-e)*r) ((1-e/2)*r) ⊆ A ∪ B := by
    rintro h ⟨hl,hh'⟩
    have h0 : 0 < h := lt_of_le_of_lt (mul_nonneg (by linarith) hr.le) hl
    have h1 : h < r := by nlinarith
    by_cases hm : x+h ∈ E
    · right
      refine ⟨mem_closedBall.mpr ?_,hh h hl hh' hm⟩
      rw [Real.dist_eq, abs_le]; constructor <;> linarith
    · left
      refine ⟨mem_closedBall.mpr ?_,hm⟩
      rw [Real.dist_eq, abs_le]; constructor <;> linarith
  have ht := (measureReal_mono hi hf).trans (measureReal_union_le A B)
  rw [Real.volume_real_Ioo, max_le_iff] at ht
  have ht' := ht.1
  simp only [measureReal_def,ha,hb] at ht'
  have hc : volume.real D < e*r/4 := hu' r hr hru
  rw [measureReal_def] at hc
  linarith

end

end ExactResults.FHDensity
