module

public import ExactResults.EllipseAlgebra
public import ExactResults.EllipseFamily
public import ExactResults.EllipseShape

/-!
# Seven measurements in two classes

The direct sum of four and three indices records the missing position.
The general argument is over arbitrary fields. The implementation for real
ellipses proves the required nonvanishing by strict integral inequalities.
-/

@[expose] public section
noncomputable section
namespace ExactResults.EllipseSeven
open ExactResults.EllipseAlgebra
open ExactResults.EllipseAnalysis
open ExactResults.EllipseFamily
open ExactResults.EllipseGeometry
open ExactResults.EllipseInteger
open ExactResults.EllipseLegendre
open ExactResults.EllipseRelations
open ExactResults.EllipseShape

open Set

section Fields

variable {F R ι : Type*} [Field F] [Field R] [Algebra F R]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The lower bound for the generated field is equivalent to independence. -/
theorem independent_iff_trdeg_lower [Fintype ι] {x : ι → R} :
    AlgebraicIndependent F x ↔
      (Fintype.card ι : Cardinal) ≤ Algebra.trdeg F (IntermediateField.adjoin F (range x)) := by
  refine ⟨fun h ↦ (trdeg_finite h).symm.le, fun h ↦ ?_⟩
  rw [← trdeg_add_eq F (Algebra.adjoin F (range x)),
    trdeg_eq_zero (R := Algebra.adjoin F (range x)), add_zero] at h
  let A := Algebra.adjoin F (range x)
  let y : ι → A := fun i ↦ ⟨x i, Algebra.subset_adjoin (mem_range_self i)⟩
  let S := Algebra.adjoin F (range y)
  have hmap : S.map A.val = A := by
    rw [show S = Algebra.adjoin F (range y) from rfl, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hmem : ∀ z : A, z ∈ S := by
    intro z
    have hz : (z : R) ∈ S.map A.val := hmap.symm ▸ z.property
    obtain ⟨w, hw, he⟩ := hz
    exact (Subtype.ext he : w = z) ▸ hw
  have halg : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) A :=
    ⟨fun z ↦ isAlgebraic_algebraMap (A := A) (⟨z, hmem z⟩ : S)⟩
  have hbase : IsTranscendenceBasis F y :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F y (by
      simpa using h)
  exact hbase.1.map (f := A.val) (Subtype.val_injective.injOn)

/-- Four observations from one class and the three surviving observations
from the second class, with arbitrary omitted position i. -/
def seven (x y : Fin 4 → R) (i : Fin 4) : Fin 4 ⊕ Fin 3 → R :=
  Sum.elim x (y ∘ i.succAbove)

/-- Coefficient order is AC, BC, AD, BD, with a common scaling absorbed. -/
def crossValue (c : Fin 4 → F) (z : Fin 4 → R) : R :=
  let f := algebraMap F R
  (f (c 0) * z 0 + f (c 1) * z 1) * z 2 + (f (c 2) * z 0 + f (c 3) * z 1) * z 3

/-- The coefficient of the missing coordinate in the bilinear expression. -/
def missingCoeff (c : Fin 4 → F) (z : Fin 4 → R) : Fin 4 → R :=
  let f := algebraMap F R
  ![f (c 0) * z 2 + f (c 2) * z 3, f (c 1) * z 2 + f (c 3) * z 3,
    f (c 0) * z 0 + f (c 1) * z 1, f (c 2) * z 0 + f (c 3) * z 1]

private theorem cross_mem (D : IntermediateField F R) (c : Fin 4 → F) {z : Fin 4 → R}
    (hz : ∀ j, z j ∈ D) : crossValue c z ∈ D := by
  unfold crossValue
  exact D.add_mem
    (D.mul_mem (D.add_mem (D.mul_mem (D.algebraMap_mem _) (hz _))
      (D.mul_mem (D.algebraMap_mem _) (hz _))) (hz _))
    (D.mul_mem (D.add_mem (D.mul_mem (D.algebraMap_mem _) (hz _))
      (D.mul_mem (D.algebraMap_mem _) (hz _))) (hz _))

/-- The missing observation is recovered by setting it to zero, subtracting
the resulting value, and dividing by its coefficient. -/
theorem recover_missing (c : Fin 4 → F) (z : Fin 4 → R) (i : Fin 4)
    (hn : missingCoeff c z i ≠ 0) :
    z i = (crossValue c z - crossValue c (Function.update z i 0)) / missingCoeff c z i := by
  apply (eq_div_iff hn).mpr
  fin_cases i <;> norm_num [crossValue, missingCoeff, Function.update] <;> ring

private theorem missing_mem (D : IntermediateField F R) {c : Fin 4 → F} {z : Fin 4 → R}
    {i : Fin 4} (hn : missingCoeff c z i ≠ 0) (hp : crossValue c z ∈ D)
    (hz : ∀ j, j ≠ i → z j ∈ D) : z i ∈ D := by
  have hw : ∀ j, Function.update z i 0 j ∈ D := by
    intro j
    by_cases h : j = i
    · simp [h]
    · simpa [h] using hz j h
  have hcoeff : missingCoeff c z i ∈ D := by
    have hpair (j k : Fin 4) (a b : F) (hj : j ≠ i) (hk : k ≠ i) :
        algebraMap F R a * z j + algebraMap F R b * z k ∈ D :=
      D.add_mem (D.mul_mem (D.algebraMap_mem a) (hz j hj))
        (D.mul_mem (D.algebraMap_mem b) (hz k hk))
    fin_cases i
    · exact hpair 2 3 (c 0) (c 2) (by decide) (by decide)
    · exact hpair 2 3 (c 1) (c 3) (by decide) (by decide)
    · exact hpair 0 1 (c 0) (c 1) (by decide) (by decide)
    · exact hpair 0 1 (c 2) (c 3) (by decide) (by decide)
  rw [recover_missing c z i hn]
  exact D.div_mem (D.sub_mem hp (cross_mem D c hw)) hcoeff

/-- Equality of the actual intermediate fields, not merely their dimensions. -/
theorem seven_field {x y : Fin 4 → R} {c d : Fin 4 → F}
    (he : crossValue c x = crossValue d y) (i : Fin 4)
    (hn : missingCoeff d y i ≠ 0) :
    IntermediateField.adjoin F (range (seven x y i)) =
      IntermediateField.adjoin F (range x ∪ range y) := by
  let D := IntermediateField.adjoin F (range (seven x y i))
  have hx : ∀ j, x j ∈ D := fun j ↦
    IntermediateField.subset_adjoin _ _ (mem_range_self (f := seven x y i) (.inl j))
  have hy : ∀ j, j ≠ i → y j ∈ D := by
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact IntermediateField.subset_adjoin _ _ (mem_range_self (f := seven x y i) (.inr k))
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨(j | k), rfl⟩
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (mem_range_self j))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (mem_range_self (i.succAbove k)))
  · rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact hx j
    · by_cases h : j = i
      · subst j
        exact missing_mem D hn (he ▸ cross_mem D c hx) hy
      · exact hy j h

/-- Seven independent observations are equivalent to the sharp joint bound. -/
theorem seven_iff {x y : Fin 4 → R} {c d : Fin 4 → F}
    (he : crossValue c x = crossValue d y) (i : Fin 4)
    (hn : missingCoeff d y i ≠ 0) :
    AlgebraicIndependent F (seven x y i) ↔
      7 ≤ Algebra.trdeg F (IntermediateField.adjoin F (range x ∪ range y)) := by
  rw [independent_iff_trdeg_lower, seven_field he i hn]
  norm_num

end Fields

open Real

private theorem E_strict_K {k : ℝ} (h : 0 < k) (h' : k < 1) : E k < K k := by
  have hzero : E 0 = π/2 := by simp [E, D]
  exact (strict_E le_rfl h h').trans (hzero.symm ▸ shape_K_gt_half_pi h h')

/-- An upper bound sharp at the circle. Descending once turns it into E < K. -/
theorem E_strict_mean {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (hs : k^2+l^2 = 1) :
    E k < (1-k^2/2)*K k := by
  have hl' : l < 1 := by nlinarith
  let z := (1-l)/(1+l)
  have hd : 0 < 1+l := by linarith
  have hz : 0 < z := div_pos (by linarith) hd
  have hz' : z < 1 := (div_lt_one hd).mpr (by linarith)
  have h0 : 0 < 1+z := by linarith
  have hzk : up z = k := by
    have hp := (up_mem hz.le hz').1
    have he : up z ^ 2 = k^2 := by
      rw [up_sq hz.le, show k^2 = 1-l^2 by linarith]
      have ez : 1+z = 2/(1+l) := by unfold z; field_simp; ring
      rw [ez]
      unfold z
      field_simp
      ring
    nlinarith
  rw [← hzk, landen_E hz.le hz', up_sq hz.le, landen_K hz.le hz']
  rw [show (1-4*z/(1+z)^2/2)*((1+z)*K z) = ((1+z^2)*K z)/(1+z) by field_simp; ring]
  exact (div_lt_div_iff_of_pos_right h0).mpr (by linarith [E_strict_K hz hz'])

/-- For m = p²+q², r = (p²−q²)/m, s = 2pq/m, these are A,B,C,D. -/
def measuredFour (m r s : ℝ) : Fin 4 → ℝ :=
  ![perimeter (m*(1+r)/2) (m*(1-r)/2), perimeter m (m*s),
     perimeter m (m*r), perimeter (m*(1+s)) (m*(1-s))]

theorem measuredFour_parameters {p q : ℝ} (hq : 0 < q) (_hp : q < p) :
    measuredFour (p^2+q^2) ((p^2-q^2)/(p^2+q^2)) (2*p*q/(p^2+q^2)) =
      ![perimeter (p^2) (q^2), perimeter (p^2+q^2) (2*p*q),
        perimeter (p^2+q^2) (p^2-q^2), perimeter ((p+q)^2) ((p-q)^2)] := by
  have hm : 0 < p^2+q^2 := by positivity
  funext i
  fin_cases i <;> norm_num [measuredFour] <;> congr 1 <;> field_simp <;> ring

private theorem outer_perimeter {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (hl : r < 1) :
    perimeter (m*(1+r)) (m*(1-r)) = 4*m*(2*E r-(1-r^2)*K r) := by
  have hp : 0 < 1+r := by linarith
  have h : (m*(1-r))^2 = (m*(1+r))^2 * (1 - (up r)^2) := by
    rw [up_sq hr.le]
    field_simp
    ring
  rw [perimeter_eq (by positivity) h, landen_E hr.le hl]
  field_simp

theorem measuredFour_integrals {m r s : ℝ} (hm : 0 < m) (hr : 0 < r) (hs : 0 < s)
    (h : r^2 + s^2 = 1) :
    measuredFour m r s =
      ![2*m*(2*E r-s^2*K r), 4*m*E r, 4*m*E s, 4*m*(2*E s-r^2*K s)] := by
  have hr' : r < 1 := by nlinarith
  have hs' : s < 1 := by nlinarith
  have hb : (m*s)^2 = m^2 * (1-r^2) := by rw [mul_pow]; congr 1; linarith
  have hc : (m*r)^2 = m^2 * (1-s^2) := by rw [mul_pow]; congr 1; linarith
  unfold measuredFour
  rw [show m*(1+r)/2 = m/2*(1+r) by ring, show m*(1-r)/2 = m/2*(1-r) by ring,
    outer_perimeter (by positivity) hr hr', perimeter_eq hm hb, perimeter_eq hm hc,
    outer_perimeter hm hs hs', show 1-r^2=s^2 by linarith, show 1-s^2=r^2 by linarith]
  rw [show 4*(m/2) = 2*m by ring]

section RealClasses

variable {F : Subfield ℝ} {m r s n v w : F}

/-- Normalize to the same value π in every class. -/
def normalizedCross (m r s : F) : Fin 4 → F :=
  let z := 4*m^2*r^2*s^2
  ![(1+s^2)/z, -1/z, -1/z, (1-s^2/2)/z]

private theorem map_two : ((2 : F) : ℝ) = 2 := map_ofNat (algebraMap F ℝ) 2
private theorem map_four : ((4 : F) : ℝ) = 4 := map_ofNat (algebraMap F ℝ) 4
private theorem map_real (t : F) : algebraMap F ℝ t = (t : ℝ) := rfl

set_option maxHeartbeats 800000 in
theorem measuredFour_cross (hm : 0 < (m:ℝ)) (hr : 0 < (r:ℝ)) (hs : 0 < (s:ℝ))
    (h : (r:ℝ)^2 + (s:ℝ)^2 = 1) :
    crossValue (normalizedCross m r s) (measuredFour m r s) = π := by
  rw [measuredFour_integrals hm hr hs h,
    show π = 2*(K r*E s + E r*K s - K r*K s) by linarith [legendre hr hs h]]
  norm_num [crossValue, normalizedCross, map_real, map_two, map_four]
  field_simp
  rw [show (r:ℝ)^2 = 1-(s:ℝ)^2 by linarith]
  ring

set_option maxHeartbeats 1200000 in
private theorem measuredFour_coeff (hm : 0 < (m:ℝ)) (hr : 0 < (r:ℝ)) (hs : 0 < (s:ℝ))
    (h : (r:ℝ)^2 + (s:ℝ)^2 = 1) :
    missingCoeff (normalizedCross m r s) (measuredFour m r s) =
      ![(K s-E s)/((m:ℝ)*s^2),
        (E s-(1-(s:ℝ)^2/2)*K s)/((m:ℝ)*s^2),
        (E r-(1-(r:ℝ)^2/2)*K r)/((m:ℝ)*r^2),
        (K r-E r)/(2*(m:ℝ)*r^2)] := by
  rw [measuredFour_integrals hm hr hs h]
  funext i
  fin_cases i <;> norm_num [missingCoeff, normalizedCross, map_real, map_two, map_four] <;> field_simp
  all_goals try rw [show (r:ℝ)^2 = 1-(s:ℝ)^2 by linarith]
  all_goals ring

/-- Every one of the four missing-coordinate formulas is defined for
the actual perimeters, including the two inner positions. -/
theorem measuredFour_nondegenerate (hm : 0 < (m:ℝ)) (hr : 0 < (r:ℝ)) (hs : 0 < (s:ℝ))
    (h : (r:ℝ)^2 + (s:ℝ)^2 = 1) (i : Fin 4) :
    missingCoeff (normalizedCross m r s) (measuredFour m r s) i ≠ 0 := by
  rw [measuredFour_coeff hm hr hs h]
  fin_cases i
  · exact div_ne_zero (sub_ne_zero.mpr (E_strict_K hs (by nlinarith)).ne') (by positivity)
  · exact div_ne_zero (sub_ne_zero.mpr (E_strict_mean hs hr (by linarith)).ne) (by positivity)
  · exact div_ne_zero (sub_ne_zero.mpr (E_strict_mean hr hs h).ne) (by positivity)
  · exact div_ne_zero (sub_ne_zero.mpr (E_strict_K hr (by nlinarith)).ne') (by positivity)


/-- The four lengths and the two complementary pairs of integrals
generate exactly the same intermediate field. -/
theorem measuredFour_field (hm : 0 < (m:ℝ)) (hr : 0 < (r:ℝ)) (hs : 0 < (s:ℝ))
    (h : (r:ℝ)^2 + (s:ℝ)^2 = 1) :
    IntermediateField.adjoin F (range (measuredFour m r s)) =
      IntermediateField.adjoin F (range ![K r, E r, K s, E s]) := by
  rw [measuredFour_integrals hm hr hs h]
  apply eq_of_forall_ge_iff
  intro D
  rw [IntermediateField.adjoin_le_iff, IntermediateField.adjoin_le_iff,
    range_subset_iff, range_subset_iff]
  have h2 : (2:ℝ) ∈ D := by simp
  have h4 : (4:ℝ) ∈ D := by simp
  have h2m := D.mul_mem h2 (show (m:ℝ) ∈ D from D.algebraMap_mem m)
  have h4m := D.mul_mem h4 (show (m:ℝ) ∈ D from D.algebraMap_mem m)
  have hrr : (r:ℝ)^2 ∈ D := D.pow_mem (D.algebraMap_mem r) 2
  have hss : (s:ℝ)^2 ∈ D := D.pow_mem (D.algebraMap_mem s) 2
  constructor
  · intro t
    have strip {a b : ℝ} (ha : a ∈ D) (hn : 0 < a) (hab : a*b ∈ D) : b ∈ D := by
      simpa only [mul_div_cancel_left₀ _ hn.ne'] using D.div_mem hab ha
    have er : E r ∈ D := strip h4m (by positivity) (t 1)
    have es : E s ∈ D := strip h4m (by positivity) (t 2)
    have ar : 2*E r-(s:ℝ)^2*K r ∈ D := strip h2m (by positivity) (t 0)
    have ds : 2*E s-(r:ℝ)^2*K s ∈ D := strip h4m (by positivity) (t 3)
    intro j
    fin_cases j
    · exact strip (b := K r) hss (by positivity)
        (by simpa only [sub_sub_cancel] using D.sub_mem (D.mul_mem h2 er) ar)
    · exact er
    · exact strip (b := K s) hrr (by positivity)
        (by simpa only [sub_sub_cancel] using D.sub_mem (D.mul_mem h2 es) ds)
    · exact es
  · intro t j
    fin_cases j
    · exact D.mul_mem h2m (D.sub_mem (D.mul_mem h2 (t 1)) (D.mul_mem hss (t 0)))
    · exact D.mul_mem h4m (t 1)
    · exact D.mul_mem h4m (t 3)
    · exact D.mul_mem h4m (D.sub_mem (D.mul_mem h2 (t 3)) (D.mul_mem hrr (t 2)))

/-- Omit any one perimeter in the second class. Interchanging the classes
also covers every omission in the first class. -/
theorem measured_seven_field (hm : 0 < (m:ℝ)) (hr : 0 < (r:ℝ)) (hs : 0 < (s:ℝ))
    (h : (r:ℝ)^2 + (s:ℝ)^2 = 1) (hn : 0 < (n:ℝ)) (hv : 0 < (v:ℝ)) (hw : 0 < (w:ℝ))
    (g : (v:ℝ)^2 + (w:ℝ)^2 = 1) (i : Fin 4) :
    IntermediateField.adjoin F (range (seven (measuredFour m r s) (measuredFour n v w) i)) =
      IntermediateField.adjoin F (range ![K r, E r, K s, E s] ∪ range ![K v, E v, K w, E w]) := by
  have he := (measuredFour_cross hm hr hs h).trans (measuredFour_cross hn hv hw g).symm
  rw [seven_field he i (measuredFour_nondegenerate hn hv hw g i),
    IntermediateField.adjoin_union, IntermediateField.adjoin_union,
    measuredFour_field hm hr hs h, measuredFour_field hn hv hw g]

/-- Exact equivalence with the two-class dimension statement. Neither
independence of one class nor any conjectural input is assumed. -/
theorem measured_seven_iff (hm : 0 < (m:ℝ)) (hr : 0 < (r:ℝ)) (hs : 0 < (s:ℝ))
    (h : (r:ℝ)^2 + (s:ℝ)^2 = 1) (hn : 0 < (n:ℝ)) (hv : 0 < (v:ℝ)) (hw : 0 < (w:ℝ))
    (g : (v:ℝ)^2 + (w:ℝ)^2 = 1) (i : Fin 4) :
    AlgebraicIndependent F (seven (measuredFour m r s) (measuredFour n v w) i) ↔
      Algebra.trdeg F (IntermediateField.adjoin F
        (range ![K r, E r, K s, E s] ∪ range ![K v, E v, K w, E w])) = 7 := by
  rw [← measured_seven_field hm hr hs h hn hv hw g i]
  constructor
  · intro hI
    rw [trdeg_finite hI]
    norm_num
  · intro he
    rw [independent_iff_trdeg_lower, he]
    norm_num

end RealClasses

end ExactResults.EllipseSeven
end
