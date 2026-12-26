module

public import ExactResults.Angular

@[expose] public section

namespace ExactResults.Endpoint

open ExactResults.Angular MeasureTheory Real Filter Set Topology
open scoped ENNReal

noncomputable section

/-- Local Hölder bound. The coefficient is the Lᵖ norm on the same interval. -/
theorem local_bound {p q : ℝ} (hpq : p.HolderConjugate q)
    {f : ℝ → ℝ} (hpos : 0 ≤ᵐ[volume] f) (hmem : MemLp f (ENNReal.ofReal p) volume)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in Icc 0 r, f x) ≤ (∫ x in Icc 0 r, f x ^ p) ^ (1/p) * r ^ (1/q) := by
  let s := Icc (0 : ℝ) r
  have hs : MeasurableSet s := measurableSet_Icc
  have hfin : volume s ≠ ∞ := by simp [s, Real.volume_Icc]
  let g := s.indicator (fun _ : ℝ => (1 : ℝ))
  have hg : 0 ≤ᵐ[volume] g := Eventually.of_forall
    (Set.indicator_nonneg (fun _ _ => zero_le_one))
  have hgm : MemLp g (ENNReal.ofReal q) volume :=
    memLp_indicator_const _ hs.nullMeasurableSet _ (Or.inr hfin)
  have hf : 0 ≤ᵐ[volume] s.indicator f := by
    filter_upwards [hpos] with x hx
    by_cases h : x ∈ s <;> simp [h, show 0 ≤ f x from hx]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf hg
    (hmem.indicator hs.nullMeasurableSet) hgm
  have hmul : (fun x => s.indicator f x * g x) = s.indicator f := by
    ext x
    by_cases hx : x ∈ s <;> simp [g, hx]
  have hpow : (fun x => g x ^ q) = s.indicator (1 : ℝ → ℝ) := by
    ext x
    by_cases hx : x ∈ s <;> simp [g, hx, Real.zero_rpow hpq.right_pos.ne']
  have hfpow : (fun x => s.indicator f x ^ p) = s.indicator (fun x => f x ^ p) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx, Real.zero_rpow hpq.symm.right_pos.ne']
  rw [hmul, integral_indicator hs, hfpow, integral_indicator hs, hpow,
    integral_indicator_one hs, Real.volume_real_Icc, sub_zero, max_eq_left hr] at h
  exact h

theorem shrinking {b : ℝ} (hb : 1 < b) {F : ℝ → ℝ} (hf : Integrable F volume) :
    Tendsto (fun n : ℕ => ∫ x in Icc 0 (b⁻¹ ^ n), F x) atTop (𝓝 0) := by
  have hb₀ : 0 < b := by linarith
  have hb' := inv_lt_one_of_one_lt₀ hb
  have hn : 0 ≤ b⁻¹ := by positivity
  let s := fun n : ℕ => Icc (0 : ℝ) (b⁻¹ ^ n)
  have hanti : Antitone s := fun _ _ h =>
    Icc_subset_Icc_right (pow_le_pow_of_le_one hn hb'.le h)
  have hlim := tendsto_setIntegral_of_antitone (μ := volume) (f := F)
    (s := s) (fun _ => measurableSet_Icc) hanti ⟨0, hf.integrableOn⟩
  have hinter : (⋂ n, s n) = {0} := by
    ext x
    constructor
    · intro hx
      have hall := mem_iInter.mp hx
      exact le_antisymm
        (le_of_tendsto_of_tendsto' tendsto_const_nhds
          (tendsto_pow_atTop_nhds_zero_of_lt_one hn hb') (fun n => (hall n).2)) (hall 0).1
    · rintro rfl
      exact mem_iInter.mpr fun n => ⟨le_rfl, by positivity⟩
  rw [hinter] at hlim
  simpa [s] using hlim

/-- The endpoint is excluded as well, since the local coefficient tends to zero. -/
theorem no_density_including_endpoint (m : ℕ) [NeZero m] {b p q : ℝ} (hb : 2 ≤ b)
    (hpq : p.HolderConjugate q) (hgap : (2 : ℝ) ^ q ≤ b) :
    ¬HasDensity (angles m b) p := by
  rintro ⟨f,hpos,hmem,hf⟩
  have hp := hpq.symm.right_pos
  have hq := hpq.right_pos
  have hb₀ : 0 < b := by linarith
  have hpint := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hpint
  have hi : Integrable (fun x => f x ^ p) volume := by
    apply hpint.congr
    filter_upwards [hpos] with x hx
    simp [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from hx)]
  have hlim := shrinking (show 1 < b by linarith) hi
  have hsmall := hlim.rpow_const (p := 1/p) (Or.inr (by positivity))
  rw [Real.zero_rpow (one_div_pos.mpr hp).ne'] at hsmall
  obtain ⟨n,hn⟩ := (hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have hlt := mul_lt_of_lt_one_left
    (by positivity : 0 < (b⁻¹ ^ n) ^ (1/q)) hn
  have hl := arc_lower m hb n
  rw [hf _ measurableSet_Icc (by simp [Real.volume_Icc])] at hl
  have hl' := (hl.trans (local_bound hpq hpos hmem (by positivity))).trans_lt hlt
  have hroot := Real.rpow_le_rpow (by positivity) hgap (one_div_pos.mpr hq).le
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hq.ne',
    Real.rpow_one] at hroot
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ b⁻¹), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by positivity : 0 ≤ b⁻¹), Real.inv_rpow hb₀.le, ← one_div] at hl'
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 2) hroot) n)) hl'

end

end ExactResults.Endpoint
