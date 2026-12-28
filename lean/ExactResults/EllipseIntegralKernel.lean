module

public import ExactResults.EllipseBridge

/-! Complementary moduli and the integer-axis quadratic test. -/
@[expose] public section
noncomputable section
open Real
namespace ExactResults.EllipseIntegralKernel
open ExactResults.EllipseAlgebra
open ExactResults.EllipseAnalysis
open ExactResults.EllipseBridge
open ExactResults.EllipseGeometry
open ExactResults.EllipseInteger
open ExactResults.EllipseLegendre
open ExactResults.EllipseRelations

variable {F : Subfield ℂ} {k c : ℝ}

private theorem complementary_four {x y u v p : ℂ}
    (h : AlgebraicIndependent F ![x,y,u,v])
    (hp : p = 2*(x*v+u*y-x*y)) : AlgebraicIndependent F ![p,u,v,y] := by
  let t := ![p,u,v,y]
  let R := Algebra.adjoin F (Set.range t)
  have ap : IsAlgebraic R p := coordinate_alg F t 0
  have au : IsAlgebraic R u := coordinate_alg F t 1
  have av : IsAlgebraic R v := coordinate_alg F t 2
  have ay : IsAlgebraic R y := coordinate_alg F t 3
  have a2 : IsAlgebraic R (2:ℂ) := by
    simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := ℂ) (2:R))
  have hv : v - y ≠ 0 :=
    sub_ne_zero.mpr (fun he => (show (3:Fin 4) ≠ 1 by decide) (h.injective he))
  apply independent_of_recovery h
  intro i
  fin_cases i
  · change IsAlgebraic R x
    apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hv) (av.sub ay)
    rw [show (v-y)*x = p*2⁻¹-u*y by rw [hp]; ring]
    exact (ap.mul a2.inv).sub (au.mul ay)
  · exact ay
  · exact au
  · exact av

theorem PeriodData.complementary (p : PeriodData F k c)
    (hk : 0 < k) (hc : 0 < c) (hs : k^2 + c^2 = 1)
    (h : AlgebraicIndependent F ![p.x,p.y,p.u,p.v]) :
    AlgebraicIndependent F ![(π:ℂ),(E k:ℂ),(E c:ℂ)] := by
  let f : Fin 3 → Fin 4 := ![0,1,2]
  have he : ![(π:ℂ),(E k:ℂ),(E c:ℂ),(K c:ℂ)] ∘ f = ![(π:ℂ),(E k:ℂ),(E c:ℂ)] := by
    funext j
    fin_cases j <;> rfl
  rw [← he]
  exact (complementary_four (p.integrals h) (legendre_complex hk hc hs)).comp f (by decide)

def integerTuple : Fin 4 → ℂ :=
  ![(perimeter 4 1:ℂ),(perimeter 5 4:ℂ),(perimeter 5 3:ℂ),(perimeter 9 1:ℂ)]

theorem PeriodData.integer_four (p : PeriodData F (3/5) (4/5))
    (h : AlgebraicIndependent F ![p.x,p.y,p.u,p.v]) :
    AlgebraicIndependent F integerTuple := by
  let R := Algebra.adjoin F (Set.range integerTuple)
  have a : IsAlgebraic R (perimeter 4 1:ℂ) := coordinate_alg F integerTuple 0
  have b : IsAlgebraic R (perimeter 5 4:ℂ) := coordinate_alg F integerTuple 1
  have c : IsAlgebraic R (perimeter 5 3:ℂ) := coordinate_alg F integerTuple 2
  have d : IsAlgebraic R (perimeter 9 1:ℂ) := coordinate_alg F integerTuple 3
  have a5 : IsAlgebraic R (5:ℂ) := by
    simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := ℂ) (5:R))
  have a20 : IsAlgebraic R (20:ℂ) := by
    simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := ℂ) (20:R))
  have a32 : IsAlgebraic R (32:ℂ) := by
    simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := ℂ) (32:R))
  have a36 : IsAlgebraic R (36:ℂ) := by
    simpa only [map_ofNat] using (isAlgebraic_algebraMap (A := ℂ) (36:R))
  apply independent_of_recovery (p.integrals h)
  intro i
  fin_cases i
  · have he : K (3/5) = 5 * (perimeter 5 4 - perimeter 4 1) * 32⁻¹ := by
      rw [perimeter_4_1, perimeter_5_4, landen_E (by norm_num) (by norm_num)]
      ring
    change IsAlgebraic R (K (3/5):ℂ)
    rw [he]
    push_cast
    exact (a5.mul (b.sub a)).mul a32.inv
  · have he : K (4/5) = 5 * (perimeter 5 3 + perimeter 5 3 - perimeter 9 1) * 36⁻¹ := by
      rw [perimeter_9_1, perimeter_5_3, landen_E (by norm_num) (by norm_num)]
      ring
    change IsAlgebraic R (K (4/5):ℂ)
    rw [he]
    push_cast
    exact (a5.mul ((c.add c).sub d)).mul a36.inv
  · have he : E (3/5) = perimeter 5 4 * 20⁻¹ := by rw [perimeter_5_4]; ring
    change IsAlgebraic R (E (3/5):ℂ)
    rw [he]
    push_cast
    exact b.mul a20.inv
  · have he : E (4/5) = perimeter 5 3 * 20⁻¹ := by rw [perimeter_5_3]; ring
    change IsAlgebraic R (E (4/5):ℂ)
    rw [he]
    push_cast
    exact c.mul a20.inv

open MvPolynomial in
def integerPolynomial (F : Subfield ℂ) : MvPolynomial (Fin 4) F :=
  C ((576:F)⁻¹) * (41*X 0*X 2-25*X 1*X 2+17*X 1*X 3-25*X 0*X 3)

theorem PeriodData.integer_kernel (p : PeriodData F (3/5) (4/5))
    (h : AlgebraicIndependent F ![p.x,p.y,p.u,p.v]) :
    RingHom.ker (graphEval (F := F) integerTuple (π:ℂ)) =
      Ideal.span {Polynomial.X - Polynomial.C (integerPolynomial F)} := by
  apply graph_kernel (PeriodData.integer_four p h)
  simp only [integerPolynomial, map_mul, map_add, map_sub, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, map_inv₀, map_ofNat]
  have he := congrArg Complex.ofReal perimeter_integer_quadric
  push_cast at he
  unfold integerTuple
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [he]
  field_simp

end ExactResults.EllipseIntegralKernel
end
