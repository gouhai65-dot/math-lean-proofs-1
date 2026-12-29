module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-!
# Enumeration of the positive tangent fixed points

Use the continuous strictly increasing phase `x - arctan x` for nonnegative `x`.
This avoids applying the intermediate value theorem across a pole of tangent.
Index zero denotes the first positive fixed point.
-/

public section

noncomputable section

namespace ExactResults.LiouvillianTangentAnalytic

open Real Set

/-- The phase is strictly increasing even on the closed half-line. -/
theorem strictMonoOn_sub_arctan :
    StrictMonoOn (fun x : ℝ => x - arctan x) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_id.sub continuous_arctan).continuousOn
  intro x hx
  rw [interior_Ici, mem_Ioi] at hx
  have hd := (hasDerivAt_id x).sub (hasDerivAt_arctan x)
  rw [hd.deriv, sub_pos, div_lt_one (by positivity)]
  exact lt_add_of_pos_right _ (sq_pos_of_pos hx)

/-- Every strictly positive prescribed phase has a unique positive preimage. -/
theorem existsUnique_sub_arctan {a : ℝ} (ha : 0 < a) :
    ∃! x : ℝ, 0 < x ∧ x - arctan x = a := by
  have hc : Continuous (fun x : ℝ => x - arctan x) :=
    continuous_id.sub continuous_arctan
  have hm : a ∈ Ioo (a - arctan a) (a + π / 2 - arctan (a + π / 2)) :=
    ⟨sub_lt_self _ (arctan_pos.mpr ha), by linarith [arctan_lt_pi_div_two (a + π / 2)]⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo
    (le_add_of_nonneg_right pi_div_two_pos.le) hc.continuousOn hm
  have hp := ha.trans hx.1
  refine ⟨x, ⟨hp, he⟩, ?_⟩
  intro y hy
  exact strictMonoOn_sub_arctan.injOn hy.1.le hp.le (hy.2.trans he.symm)

/-- The zero-based enumeration. Its index `n` corresponds to phase `(n+1)π`. -/
def tangentRoot (n : ℕ) : ℝ :=
  (existsUnique_sub_arctan (a := (n + 1 : ℝ) * π)
    (mul_pos (by positivity) pi_pos)).exists.choose

theorem tangentRoot_pos (n : ℕ) : 0 < tangentRoot n :=
  (existsUnique_sub_arctan (a := (n + 1 : ℝ) * π)
    (mul_pos (by positivity) pi_pos)).exists.choose_spec.1

theorem tangentRoot_phase (n : ℕ) :
    tangentRoot n - arctan (tangentRoot n) = (n + 1 : ℝ) * π :=
  (existsUnique_sub_arctan (a := (n + 1 : ℝ) * π)
    (mul_pos (by positivity) pi_pos)).exists.choose_spec.2

/-- Each point of the enumeration is an actual positive fixed point. -/
theorem tan_tangentRoot (n : ℕ) : tan (tangentRoot n) = tangentRoot n := by
  have he : tangentRoot n - arctan (tangentRoot n) = ((n + 1 : ℕ) : ℝ) * π := by
    simpa using tangentRoot_phase n
  calc
    tan (tangentRoot n) = tan (arctan (tangentRoot n) + ((n + 1 : ℕ) : ℝ) * π) :=
      congrArg tan (sub_eq_iff_eq_add'.mp he)
    _ = tangentRoot n := by rw [tan_add_nat_mul_pi, tan_arctan]

/-- Precise branch location, excluding the pole at the right end. -/
theorem tangentRoot_mem (n : ℕ) :
    tangentRoot n ∈ Ioo ((n + 1 : ℝ) * π) ((n + 1 : ℝ) * π + π / 2) := by
  have he := tangentRoot_phase n
  exact ⟨by linarith [arctan_pos.mpr (tangentRoot_pos n)],
    by linarith [arctan_lt_pi_div_two (tangentRoot n)]⟩

theorem strictMono_tangentRoot : StrictMono tangentRoot := by
  intro m n h
  apply (strictMonoOn_sub_arctan.lt_iff_lt (tangentRoot_pos m).le (tangentRoot_pos n).le).mp
  rw [tangentRoot_phase, tangentRoot_phase]
  exact mul_lt_mul_of_pos_right (add_lt_add_left (Nat.cast_lt.mpr h) _) pi_pos

/-- Uniqueness on the entire stated branch. -/
theorem existsUnique_tan_eq_on_branch (n : ℕ) :
    ∃! x : ℝ, x ∈ Ioo ((n + 1 : ℝ) * π) ((n + 1 : ℝ) * π + π / 2) ∧ tan x = x := by
  refine ⟨tangentRoot n, ⟨tangentRoot_mem n, tan_tangentRoot n⟩, ?_⟩
  rintro x ⟨⟨hl, hu⟩, ht⟩
  have hp : 0 < x := lt_trans (mul_pos (by positivity) pi_pos) hl
  have a : arctan (tan (x - ((n + 1 : ℕ) : ℝ) * π)) = x - ((n + 1 : ℕ) : ℝ) * π := by
    apply arctan_tan
    · push_cast
      linarith [pi_pos]
    · push_cast
      linarith
  rw [tan_sub_nat_mul_pi, ht] at a
  push_cast at a
  apply strictMonoOn_sub_arctan.injOn hp.le (tangentRoot_pos n).le
  change x - arctan x = tangentRoot n - arctan (tangentRoot n)
  rw [tangentRoot_phase]
  linarith

/-- A positive fixed point has strictly positive integral phase in units of π.
At a pole the totalized tangent is zero, so no pole passes the hypotheses. -/
theorem exists_tangentRoot_of_pos {x : ℝ} (hp : 0 < x) (ht : tan x = x) :
    ∃ n : ℕ, tangentRoot n = x := by
  have hc : cos x ≠ 0 := by
    intro h
    rw [tan_eq_sin_div_cos, h, div_zero] at ht
    exact hp.ne ht
  have ha : sin (arctan x) = x * cos (arctan x) := by
    rw [← tan_mul_cos (cos_arctan_pos x).ne', tan_arctan]
  have hx : sin x = x * cos x := by rw [← tan_mul_cos hc, ht]
  have hz : sin (x - arctan x) = 0 := by
    rw [sin_sub, hx, ha]
    ring
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hz
  have hpos : 0 < x - arctan x := by
    simpa using strictMonoOn_sub_arctan (mem_Ici.mpr le_rfl) hp.le hp
  have hkpos : 0 < k :=
    Int.cast_pos.mp ((mul_pos_iff_of_pos_right pi_pos).mp (hk.symm ▸ hpos : 0 < (k : ℝ) * π))
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hkpos.le
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 from by omega)
  refine ⟨n, strictMonoOn_sub_arctan.injOn (tangentRoot_pos n).le hp.le ?_⟩
  push_cast at hk
  exact (tangentRoot_phase n).trans hk

/-- No positive fixed points have been omitted. -/
theorem range_tangentRoot :
    Set.range tangentRoot = {x : ℝ | 0 < x ∧ Real.tan x = x} := by
  rw [Set.range_eq_iff]
  exact ⟨fun n => ⟨tangentRoot_pos n, tan_tangentRoot n⟩,
    fun _ hx => exists_tangentRoot_of_pos hx.1 hx.2⟩

theorem infinite_positive_tangent_roots :
    {x : ℝ | 0 < x ∧ Real.tan x = x}.Infinite := by
  rw [← range_tangentRoot]
  exact Set.infinite_range_of_injective strictMono_tangentRoot.injective

theorem countable_positive_tangent_roots :
    {x : ℝ | 0 < x ∧ Real.tan x = x}.Countable := by
  rw [← range_tangentRoot]
  exact Set.countable_range _

end ExactResults.LiouvillianTangentAnalytic

end
