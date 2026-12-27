module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# A support inequality on the full angular interval

A tangent comparison is needed away from its point of contact.
The proof uses a derivative sign test with three subintervals and
an explicit check at the remote endpoint.
-/

@[expose] public section

namespace ExactResults.CurveTest

open Real Set

variable {a b : ℝ} {F G D : ℝ → ℝ}

/-- A mean-value test, using everywhere derivatives to include endpoints. -/
lemma ascent (h : ∀ x, HasDerivAt F (G x) x) (hab : a < b)
    (hg : ∀ x ∈ Ioo a b, 0 < G x) : F a < F b := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun y => (h y).continuousAt
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope F G hab hc.continuousOn (fun y _ => h y)
  have ht := hg x hx
  rw [he, lt_div_iff₀ (sub_pos.mpr hab)] at ht
  linarith

lemma descent (h : ∀ x, HasDerivAt F (G x) x) (hab : a < b)
    (hg : ∀ x ∈ Ioo a b, G x < 0) : F b < F a := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun y => (h y).continuousAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F G hab hc.continuousOn (fun y _ => h y)
  have ht := hg x hx
  rw [he, div_lt_iff₀ (sub_pos.mpr hab)] at ht
  linarith

lemma curved_min (hf : ∀ x, HasDerivAt F (G x) x)
    (hg : ∀ x, HasDerivAt G (D x) x) {u c : ℝ}
    (ha : 0 ≤ a) (hac : a < c) (hu : 0 ≤ u) (huc : u ≤ c) (hne : u ≠ a)
    (hz : G a = 0) (hd : ∀ x ∈ Ioo 0 c, 0 < D x) :
    F a < F u := by
  rcases hne.lt_or_gt with h | h
  · apply descent hf h
    intro x hx
    rw [← hz]
    exact ascent hg hx.2 (fun y hy =>
      hd y ⟨hu.trans_lt (hx.1.trans hy.1), hy.2.trans hac⟩)
  · apply ascent hf h
    intro x hx
    rw [← hz]
    exact ascent hg hx.1 (fun y hy =>
      hd y ⟨ha.trans_lt hy.1, (hy.2.trans hx.2).trans_le huc⟩)

lemma curved_end (hf : ∀ x, HasDerivAt F (G x) x)
    (hg : ∀ x, HasDerivAt G (D x) x) {u : ℝ}
    (hu : u ∈ Ioo a b) (hd : ∀ x ∈ Ioo a b, D x < 0) :
    F a < F u ∨ F b < F u := by
  rcases le_total 0 (G u) with h | h
  · left
    apply ascent hf hu.1
    intro x hx
    exact h.trans_lt (descent hg hx.2 (fun y hy =>
      hd y ⟨hx.1.trans hy.1, hy.2.trans hu.2⟩))
  · right
    apply descent hf hu.2
    intro x hx
    exact lt_of_lt_of_le (descent hg hx.1 (fun y hy =>
      hd y ⟨hu.1.trans hy.1, hy.2.trans hx.2⟩)) h

/-- The left test may be stationary at the left endpoint. -/
theorem three_intervals (hf : ∀ x, HasDerivAt F (G x) x)
    (hg : ∀ x, HasDerivAt G (D x) x) {u : ℝ}
    (ha : 0 ≤ a) (ha' : a < π/3) (hu : 0 ≤ u) (hu' : u ≤ π) (hne : u ≠ a)
    (hz : G a = 0)
    (h₁ : ∀ x ∈ Ioo 0 (π/3), 0 < D x)
    (h₂ : ∀ x ∈ Ioo (π/3) (2*π/3), 0 < G x)
    (h₃ : ∀ x ∈ Ioo (2*π/3) π, D x < 0)
    (hend : F a < F π) : F a < F u := by
  have hp := pi_pos
  have low : ∀ x, 0 ≤ x → x ≤ π/3 → x ≠ a → F a < F x :=
    fun _ hx hx' hx'' => curved_min hf hg ha ha' hx hx' hx'' hz h₁
  have middle : ∀ x, π/3 < x → x ≤ 2*π/3 → F a < F x := by
    intro x hx hx'
    apply (low _ (by linarith) le_rfl ha'.ne').trans
    exact ascent hf hx fun y hy => h₂ y ⟨hy.1,hy.2.trans_le hx'⟩
  rcases le_or_gt u (π/3) with hu₁ | hu₁
  · exact low u hu hu₁ hne
  rcases le_or_gt u (2*π/3) with hu₂ | hu₂
  · exact middle u hu₁ hu₂
  rcases hu'.eq_or_lt with he | he
  · exact he.symm ▸ hend
  rcases curved_end hf hg (u := u) ⟨hu₂, he⟩ h₃ with h | h
  · exact (middle _ (by linarith) le_rfl).trans h
  · exact hend.trans h

end ExactResults.CurveTest
