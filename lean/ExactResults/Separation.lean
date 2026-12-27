module

public import ExactResults.Resonance
public import Mathlib.Tactic.FunProp

/-!
# A uniform gap over nonnegative weights and all admissible shifts

Normalizing by the sum, rather than by the first weight, includes limiting
configurations in which one or two of the three terms disappear.
-/

@[expose] public section

namespace ExactResults.Separation

open Complex Metric ExactResults.Resonance

variable {a b d R : ℝ} {z v c : ℂ}

lemma zero_first (hb : 0 ≤ b) (hd : 0 ≤ d) (he : b + d = 1)
    (hc : Shift c) (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (h : (b : ℂ) * z + (d : ℂ) * v = 0) :
    c * ((b : ℂ) * z^2) + (d : ℂ) * v^2 ≠ 0 := by
  intro k
  have h' := congrArg (fun t : ℂ => ‖t‖) (eq_neg_of_add_eq_zero_left h)
  simp only [norm_mul, hz, hv, mul_one, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hb, abs_of_nonneg hd] at h'
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [← h'] at h k
  have hm : z = -v := by
    apply mul_left_cancel₀ hb'
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left h
  rw [hm, neg_sq] at k
  apply shift_ne_neg_one hc
  apply mul_right_cancel₀ (show (b : ℂ) * v^2 ≠ 0 from
    mul_ne_zero hb' (pow_ne_zero _ (by intro hh; simp [hh] at hv)))
  linear_combination k

lemma gap_zero_impossible (hR : 2 < R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (he : a + b + d = 1) (hr : R*a ≤ b)
    (hc : Shift c) (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (h : (a : ℂ) + (b : ℂ) * z + (d : ℂ) * v = 0) :
    c * ((a : ℂ) + (b : ℂ) * z^2) + (d : ℂ) * v^2 ≠ 0 := by
  intro k
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp only [Complex.ofReal_zero, zero_add] at h k he
    exact zero_first hb hd he hc hz hv h k
  have hbig : 2*a < b := lt_of_lt_of_le (mul_lt_mul_of_pos_right hR ha) hr
  have hh : 0 < d := by
    rcases hd.eq_or_lt with hd | hd
    · subst d
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
      have hn := congrArg (fun t : ℂ => ‖t‖) (eq_neg_of_add_eq_zero_left h)
      simp only [norm_mul, hz, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hb, abs_of_pos ha] at hn
      linarith
    · exact hd
  apply exclusion ((lt_div_iff₀ ha).mpr hbig) (div_pos hh ha) hc hz hv
  · push_cast
    field_simp
    linear_combination h
  · push_cast
    field_simp
    linear_combination k

/-- For separated first two weights, at least one of the two vector sums
has length bounded away from zero, uniformly even on the boundary. -/
theorem uniform_gap (hR : 2 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b d : ℝ) (z v c : ℂ),
      0 ≤ a → 0 ≤ b → 0 ≤ d → a + b + d = 1 → R*a ≤ b →
      Shift c → ‖z‖ = 1 → ‖v‖ = 1 →
      δ ≤ ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖ ∨
      δ ≤ ‖c*((a : ℂ) + (b : ℂ)*z^2) + (d : ℂ)*v^2‖ := by
  let box : Set (ℝ × ℝ × ℝ × ℂ × ℂ × ℂ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ
    sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 ×ˢ {1, I, -I}
  have cb : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_sphere _ _).prod
    ((isCompact_sphere _ _).prod (Set.Finite.isCompact (by simp))))))
  let K : Set (ℝ × ℝ × ℝ × ℂ × ℂ × ℂ) := (box ∩ {t | t.1 + t.2.1 + t.2.2.1 = 1}) ∩ {t | R*t.1 ≤ t.2.1}
  have ck : IsCompact K := by
    apply IsCompact.inter_right
    · apply cb.inter_right
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have hk : K.Nonempty := by
    refine ⟨(0,0,1,1,1,1), ?_⟩
    simp [K, box, Set.mem_prod, Set.mem_Icc]
  let f : (ℝ × ℝ × ℝ × ℂ × ℂ × ℂ) → ℝ := fun t =>
    max ‖(t.1 : ℂ) + (t.2.1 : ℂ)*t.2.2.2.1 + (t.2.2.1 : ℂ)*t.2.2.2.2.1‖
      ‖t.2.2.2.2.2*((t.1 : ℂ) + (t.2.1 : ℂ)*t.2.2.2.1^2)
        + (t.2.2.1 : ℂ)*t.2.2.2.2.1^2‖
  have fc : Continuous f := by unfold f; fun_prop
  obtain ⟨⟨a,b,d,z,v,c⟩,hp,hm⟩ := ck.exists_isMinOn hk fc.continuousOn
  refine ⟨f (a,b,d,z,v,c), ?_, ?_⟩
  · rcases hp with ⟨⟨⟨ha,hb,hd,hz,hv,hc⟩,he⟩,hr⟩
    change Shift c at hc
    have he' : a + b + d = 1 := he
    have hr' : R*a ≤ b := hr
    change z ∈ sphere (0 : ℂ) 1 at hz
    change v ∈ sphere (0 : ℂ) 1 at hv
    rw [mem_sphere_zero_iff_norm] at hz hv
    dsimp only [f]
    rw [lt_max_iff, norm_pos_iff, norm_pos_iff]
    exact or_iff_not_imp_left.mpr fun h =>
      gap_zero_impossible hR ha.1 hb.1 hd.1 he' hr' hc hz hv (not_not.mp h)
  · intro a' b' d' z' v' c' ha hb hd he hr hc hz hv
    apply le_max_iff.mp
    apply hm (a := (a',b',d',z',v',c'))
    exact ⟨⟨⟨⟨ha,by dsimp; linarith⟩,⟨hb,by dsimp; linarith⟩,
      ⟨hd,by dsimp; linarith⟩,mem_sphere_zero_iff_norm.mpr hz,
      mem_sphere_zero_iff_norm.mpr hv,hc⟩, he⟩, hr⟩

end ExactResults.Separation
