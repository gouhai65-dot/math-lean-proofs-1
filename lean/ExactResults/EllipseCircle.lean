module

public import ExactResults.EllipseBridge
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic

/-!
# The circular case

The classical transcendence of π here comes from Mathlib's
Lindemann–Weierstrass theorem. Both the field and its transcendence
degree are computed from the real integrals.
-/

@[expose] public section
noncomputable section
open Real Set
namespace ExactResults.EllipseCircle
open ExactResults.EllipseAlgebra
open ExactResults.EllipseAnalysis
open ExactResults.EllipseBridge
open ExactResults.EllipseGeometry
open ExactResults.EllipseInteger
open ExactResults.EllipseLegendre
open ExactResults.EllipseRelations

theorem trdeg_one_with_algebraic_multiple {x r y : ℝ}
    (hx : Transcendental ℚ x) (hr : IsAlgebraic ℚ r) (hy : y = x * r) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (range ![x,y])) = 1 := by
  let T := IntermediateField.adjoin ℚ (range ![x])
  let S := IntermediateField.adjoin ℚ (range ![x,y])
  have ht : T ≤ S := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    exact IntermediateField.subset_adjoin _ _ (mem_range_self (f := ![x,y]) 0)
  let _ := (IntermediateField.inclusion ht).toAlgebra
  have : IsScalarTower T S ℝ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have halg : Algebra.IsAlgebraic T S := by
    constructor
    intro z
    apply (isAlgebraic_algebraMap_iff (algebraMap S ℝ).injective).mp
    have hxt : IsAlgebraic T x :=
      isAlgebraic_algebraMap (A := ℝ) (⟨x, IntermediateField.subset_adjoin _ _
        (mem_range_self (f := ![x]) 0)⟩ : T)
    have hyt : IsAlgebraic T y := by
      rw [hy]
      exact hxt.mul (hr.extendScalars (algebraMap ℚ T).injective)
    refine IntermediateField.adjoin_induction ℚ
      (s := range ![x,y]) (motive := fun w _ => IsAlgebraic T w)
      ?_ ?_ (fun _ _ _ _ u v => u.add v) (fun _ _ u => u.inv)
      (fun _ _ _ _ u v => u.mul v) z.property
    · rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact hxt
      · exact hyt
    · intro q
      exact (isAlgebraic_algebraMap (A := ℝ) q).extendScalars (algebraMap ℚ T).injective
  have hi : AlgebraicIndependent ℚ ![x] := algebraicIndependent_unique_type_iff.mpr hx
  change Algebra.trdeg ℚ S = 1
  rw [← trdeg_add_eq ℚ T, trdeg_eq_zero (R := T), add_zero]
  simpa [T] using trdeg_fin hi

theorem circle_trdeg {a : ℝ} (ha : 0 < a) (halg : IsAlgebraic ℚ a) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (range ![perimeter a a, orientedArea a a])) = 1 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hp : Transcendental ℚ π := transcendental_pi.extendScalars ℚ
  have h2 : IsAlgebraic ℚ (2:ℝ) := by
    simpa using (isAlgebraic_algebraMap (A := ℝ) (2:ℚ))
  apply trdeg_one_with_algebraic_multiple _ (halg.mul h2.inv)
  · rw [circle _ ha, area_eq]
    ring
  · rw [circle _ ha]
    intro h
    apply hp
    apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero
      (show (2:ℝ) * a ≠ 0 by positivity)) (h2.mul halg)
    rwa [mul_right_comm]

/-- The specific base field of complex algebraic numbers. -/
abbrev Qbar := (algebraicClosure ℚ ℂ).toSubfield

/-- Explicit alternatives for the missing inputs in the noncircular case.
The second alternative only needs independence of x and π together with
the CM character formulas. -/
def PeriodInput (k c : ℝ) : Prop :=
  ∃ p : PeriodData Qbar k c,
    AlgebraicIndependent Qbar ![p.x,p.y,p.u,p.v] ∨
    (AlgebraicIndependent Qbar ![p.x,(π:ℂ)] ∧
      ∃ t s d : Qbar, t ≠ s ∧ p.y = (t:ℂ)*p.x ∧ p.v = (s:ℂ)*p.u + (d:ℂ)*p.x)

theorem trdeg_classification {a b : ℝ}
    (hb : 0 < b) (hle : b ≤ a) (haQ : IsAlgebraic ℚ a) (hbQ : IsAlgebraic ℚ b)
    (external : b < a → PeriodInput (√(1-b^2/a^2)) (b/a)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (range ![perimeter a b, orientedArea a b])) =
    if a = b then 1 else 2 := by
  have ha := hb.trans_le hle
  split
  · next he => subst b; exact circle_trdeg ha haQ
  · next he =>
    have hba : b < a := lt_of_le_of_ne hle (Ne.symm he)
    have hc : 0 < b/a := by positivity
    have hn : 0 < 1-b^2/a^2 := sub_pos.mpr
      ((div_lt_one (sq_pos_of_pos ha)).mpr (by nlinarith))
    have hk := sqrt_pos.mpr hn
    have hs : (√(1-b^2/a^2))^2 + (b/a)^2 = 1 := by
      rw [sq_sqrt hn.le, div_pow]
      ring
    have hm : b^2 = a^2 * (1 - (√(1-b^2/a^2))^2) := by
      rw [sq_sqrt hn.le]
      field_simp
      ring
    have haF : (a:ℂ) ∈ Qbar := mem_algebraicClosure_iff.mpr (haQ.algebraMap (A := ℂ))
    have hbF : (b:ℂ) ∈ Qbar := mem_algebraicClosure_iff.mpr (hbQ.algebraMap (A := ℂ))
    apply measured_trdeg_two (F := Qbar)
    obtain ⟨p, h | ⟨h,t,s,d,ht,hy,hv⟩⟩ := external hba
    · exact p.noncm hk hc hs ha hb haF hbF hm h
    · exact p.cm hk hc hs ha hb haF hbF hm h t s d ht hy hv

end ExactResults.EllipseCircle
end
