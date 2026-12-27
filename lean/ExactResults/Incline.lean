module

public import ExactResults.CurveTest

/-!
# A global one-sided trigonometric estimate

The linear bound controls the inverse-sine branch even when the residual
angle runs all the way to π. The endpoint estimate uses only rational bounds.
-/

@[expose] public section

namespace ExactResults.Incline

open Real Set

noncomputable def slopeK (t η U : ℝ) := t * sin U / cos η

noncomputable def lineH (t η U u : ℝ) := η - slopeK t η U * (u - U)

variable {t η U u : ℝ}

lemma cos_short (h : 0 ≤ η) (h' : η ≤ π/6) : 6/7 < cos η := by
  have h₀ : η < 21/40 := by linarith [pi_lt_d2]
  nlinarith [one_sub_sq_div_two_le_cos (x := η)]

lemma cos_fifth (h : 0 ≤ U) (h' : U ≤ π/5) : 4/5 < cos U := by
  have h₀ : U < 63/100 := by linarith [pi_lt_d2]
  nlinarith [one_sub_sq_div_two_le_cos (x := U)]

lemma sin_fifth (h : 0 ≤ U) (h' : U ≤ π/5) : sin U < 3/5 := by
  have hc := cos_fifth h h'
  nlinarith [sin_sq_add_cos_sq U]

lemma slope_bounds (ht : 0 ≤ t) (hη : 0 ≤ η) (hη' : η ≤ π/6)
    (hU : 0 ≤ U) (hU' : U ≤ π/5) : 0 ≤ slopeK t η U ∧ slopeK t η U ≤ 7/10*t := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hU (by linarith)
  have hc := cos_short hη hη'
  unfold slopeK
  refine ⟨div_nonneg (mul_nonneg ht hs) (by linarith), (div_le_iff₀ (by linarith : 0 < cos η)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (sin_fifth hU hU').le ht,
    mul_le_mul_of_nonneg_left hc.le ht]

lemma slope_square (ht : 0 < t) {K : ℝ} (ht' : K ≤ 7/20)
    (hk : 0 ≤ K) (hk' : K ≤ 7/10*t) : K^2 < t/2 := by
  nlinarith [mul_le_mul_of_nonneg_right ht' hk]

lemma lineH_bounds (ht : 0 ≤ t) (ht' : slopeK t η U ≤ 7/20)
    (hη : 0 ≤ η) (hη' : η ≤ π/6) (hU : 0 ≤ U) (hU' : U ≤ π/5)
    (hu : 0 ≤ u) (hu' : u ≤ π) : -(π/2) < lineH t η U u ∧ lineH t η U u < π/2 := by
  obtain ⟨hk, _⟩ := slope_bounds ht hη hη' hU hU'
  have hn : -π/5 ≤ u - U := by linarith
  have hp : u - U ≤ π := by linarith
  have hb : slopeK t η U * π ≤ 7/20*π :=
    mul_le_mul_of_nonneg_right ht' pi_pos.le
  unfold lineH
  constructor
  · linarith [pi_pos, mul_le_mul_of_nonneg_left hp hk]
  · linarith [pi_pos, mul_le_mul_of_nonneg_left hn hk]

/-- Direct endpoint bound. The factor 153/100 bounds (π-U) sin U. -/
lemma far_end (ht : 0 < t) (hη : 0 ≤ η) (hη' : η ≤ π/6)
    (hU : 0 ≤ U) (hU' : U ≤ π/5) :
    sin η - sin (lineH t η U π) < t * (1 + cos U) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hU (by linarith)
  have hu : sin U ≤ U := by
    have h := abs_sin_le_abs (x := U)
    rwa [abs_of_nonneg hU, abs_of_nonneg hs] at h
  have hs' := sin_fifth hU hU'
  have hl : (π - U) * sin U ≤ 153/100 := by
    have he := mul_le_mul_of_nonneg_right
      (show π - U ≤ 63/20 - sin U by linarith [pi_lt_d2]) hs
    nlinarith
  have hc := cos_short hη hη'
  have hg := cos_fifth hU hU'
  have hlarge : 153/100 < (1 + cos U)*cos η := by
    nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hg)]
  have hfin : slopeK t η U * (π - U) < t * (1 + cos U) := by
    unfold slopeK
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < cos η)]
    linarith [mul_lt_mul_of_pos_left (hl.trans_lt hlarge) ht]
  refine lt_of_le_of_lt ((le_abs_self _).trans (abs_sin_sub_sin_le _ _)) ?_
  unfold lineH
  rw [sub_sub_cancel, abs_of_nonneg (mul_nonneg (slope_bounds ht.le hη hη' hU hU').1
    (by linarith : 0 ≤ π - U))]
  exact hfin

/-- On the middle third we have a uniform positive sine bound. -/
lemma middle_sin (hu : u ∈ Ioo (π/3) (2*π/3)) : 7/10 < sin u := by
  have hp := pi_pos
  have short : ∀ x, π/3 < x → x ≤ π/2 → 7/10 < sin x := by
    intro x hx hx'
    have h : 7/10 < sin (π/3) := by
      rw [show π/3 = π/2 - π/6 by ring, sin_pi_div_two_sub]
      linarith [cos_short (η := π/6) (by linarith) le_rfl]
    exact h.trans (strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith,hx'⟩ hx)
  obtain ⟨h,h'⟩ := hu
  rcases le_total u (π/2) with hl | hl
  · exact short u h hl
  · rw [← sin_pi_sub]
    exact short _ (by linarith) (by linarith)

lemma incline_strict (ht : 0 < t) (ht' : slopeK t η U ≤ 7/20)
    (hη : 0 ≤ η) (hη' : η ≤ π/6) (hU : 0 ≤ U) (hU' : U ≤ π/5)
    (hu : 0 ≤ u) (hu' : u ≤ π) (hne : u ≠ U) :
    sin η + t * (cos u - cos U) < sin (lineH t η U u) := by
  let K := slopeK t η U
  let H := lineH t η U
  let F := fun x => sin (H x) - t * cos x
  let G := fun x => t * sin x - K * cos (H x)
  let D := fun x => t * cos x - K^2 * sin (H x)
  have dh : ∀ x, HasDerivAt H (-K) x := by
    intro x
    have hx := (((hasDerivAt_id' x).sub_const U).const_mul K).const_sub η
    rw [mul_one] at hx
    exact hx
  have df : ∀ x, HasDerivAt F (G x) x := by
    intro x
    unfold F G
    convert (dh x).sin.sub ((hasDerivAt_cos x).const_mul t) using 1
    ring
  have dg : ∀ x, HasDerivAt G (D x) x := by
    intro x
    unfold G D
    convert ((hasDerivAt_sin x).const_mul t).sub ((dh x).cos.const_mul K) using 1
    ring
  have hhu : H U = η := by simp [H, lineH]
  have hg : G U = 0 := by
    dsimp [G]
    rw [hhu]
    unfold K slopeK
    rw [div_mul_cancel₀ _ (by linarith [cos_short hη hη'] : cos η ≠ 0), sub_self]
  obtain ⟨hk,hk'⟩ : 0 ≤ K ∧ K ≤ 7/10*t := slope_bounds ht.le hη hη' hU hU'
  have hs := slope_square ht ht' hk hk'
  have hp := pi_pos
  have h₁ : ∀ x ∈ Ioo 0 (π/3), 0 < D x := by
    rintro x ⟨hx, hx'⟩
    have hcos := strictAntiOn_cos ⟨hx.le, by linarith⟩ ⟨by linarith, by linarith⟩ hx'
    rw [cos_pi_div_three] at hcos
    dsimp [D]
    linarith [mul_lt_mul_of_pos_left hcos ht,
      mul_le_mul_of_nonneg_left (sin_le_one (H x)) (sq_nonneg K)]
  have h₂ : ∀ x ∈ Ioo (π/3) (2*π/3), 0 < G x := by
    intro x hx
    dsimp [G]
    linarith [mul_lt_mul_of_pos_left (middle_sin hx) ht,
      mul_le_mul_of_nonneg_left (cos_le_one (H x)) hk]
  have h₃ : ∀ x ∈ Ioo (2*π/3) π, D x < 0 := by
    rintro x ⟨hx,hx'⟩
    have hcos := strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hx'.le⟩ hx
    rw [show 2*π/3 = π - π/3 by ring, cos_pi_sub, cos_pi_div_three] at hcos
    dsimp [D]
    linarith [mul_lt_mul_of_pos_left hcos ht,
      mul_le_mul_of_nonneg_left (neg_one_le_sin (H x)) (sq_nonneg K)]
  have hend : F U < F π := by
    dsimp [F]
    rw [hhu, cos_pi]
    have h : sin η - sin (H π) < t * (1 + cos U) := far_end ht hη hη' hU hU'
    linarith
  have h := CurveTest.three_intervals df dg hU (by linarith) hu hu' hne hg h₁ h₂ h₃ hend
  dsimp [F] at h
  rw [hhu] at h
  change sin η + t * (cos u - cos U) < sin (H u)
  linarith

theorem incline (ht : 0 ≤ t) (ht' : slopeK t η U ≤ 7/20)
    (hη : 0 ≤ η) (hη' : η ≤ π/6) (hU : 0 ≤ U) (hU' : U ≤ π/5)
    (hu : 0 ≤ u) (hu' : u ≤ π) :
    sin η + t * (cos u - cos U) ≤ sin (lineH t η U u) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [lineH, slopeK]
  by_cases he : u = U
  · simp [he, lineH]
  exact (incline_strict ht ht' hη hη' hU hU' hu hu' he).le

end ExactResults.Incline
