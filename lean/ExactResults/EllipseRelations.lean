module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! Graph ideals, the common determinant and exact elimination identities.
In the graph lemmas X is the extra variable P, over a multivariate polynomial ring. -/
@[expose] public section
namespace ExactResults.EllipseRelations
noncomputable section
open Polynomial
variable {F R ι : Type*} [Field F] [Field R] [Algebra F R]

def graphEval (u : ι → R) (p : R) : Polynomial (MvPolynomial ι F) →+* R :=
  eval₂RingHom (MvPolynomial.aeval u).toRingHom p

theorem graph_kernel {u : ι → R} (h : AlgebraicIndependent F u)
    (f : MvPolynomial ι F) {p : R} (hp : p = MvPolynomial.aeval u f) :
    RingHom.ker (graphEval (F := F) u p) = Ideal.span {X - C f} := by
  subst p
  ext g
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def]
  change eval₂ (MvPolynomial.aeval u).toRingHom ((MvPolynomial.aeval u).toRingHom f) g = 0 ↔ _
  rw [eval₂_at_apply]
  exact map_eq_zero_iff (MvPolynomial.aeval u) h

theorem graph_prime (f : MvPolynomial ι F) :
    (Ideal.span {X - C f}).IsPrime := by
  have h : RingHom.ker (evalRingHom f) = Ideal.span {X - C f} := by
    ext g
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def]
    rfl
  rw [← h]
  exact RingHom.ker_isPrime _

/-- Variables in the coefficient ring are K, K', E, E' in that order. -/
def legendrePolynomial (F : Type*) [Field F] : MvPolynomial (Fin 4) F :=
  2 * (MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 1 -
    MvPolynomial.X 0 * MvPolynomial.X 1)

theorem five_kernel {u : Fin 4 → R} (h : AlgebraicIndependent F u) {p : R}
    (hp : p = 2 * (u 0 * u 3 + u 2 * u 1 - u 0 * u 1)) :
    RingHom.ker (graphEval (F := F) u p) = Ideal.span {X - C (legendrePolynomial F)} := by
  apply graph_kernel h
  simp [legendrePolynomial, hp]

theorem roots_normalization (m x : R) [CharZero R] :
    4 * (x - (2-m)/3) * (x - (2*m-1)/3) * (x + (1+m)/3) =
    4*x^3 - (4/3)*(1-m+m^2)*x - (4/27)*(2-m)*(1-2*m)*(1+m) := by ring

theorem delta_normalization (m : R) [CharZero R] :
    ((4/3)*(1-m+m^2))^3 - 27*((4/27)*(2-m)*(1-2*m)*(1+m))^2 =
    16*m^2*(1-m)^2 := by ring

/-- Two independent measured rows recover both CM coordinates up to det. -/
theorem cm_quadric (a b c d x y z w p : R)
    (hz : z = a*x+b*y) (hw : w = c*x+d*y) (hp : x*y = p) :
    (d*z-b*w)*(a*w-c*z) = (a*d-b*c)^2*p := by
  rw [hz, hw, ← hp]
  ring

theorem three_rows (a b c d e f x y : R) :
    (c*f-d*e)*(a*x+b*y) + (e*b-f*a)*(c*x+d*y) + (a*d-b*c)*(e*x+f*y) = 0 := by
  ring

/-- A determinant involving a missing coordinate gives a birational inverse. -/
theorem recover_opposite (x u y v a b p z : R)
    (hp : u*y-x*v = p) (hz : a*y+b*v = z) (hne : a*x+b*u ≠ 0) :
    y = (b*p+x*z)/(a*x+b*u) ∧ v = (u*z-a*p)/(a*x+b*u) := by
  rw [← hp, ← hz]
  constructor <;> apply (eq_div_iff hne).2 <;> ring

/-- Exact rational-axis test. A,B,C,D are the four perimeters in the paper. -/
theorem integer_quadric (A B C D X Y p : R) [CharZero R]
    (hx : 8*X=5*(B-A)) (hy : 9*Y=5*(2*C-D))
    (h : X*C+Y*B-5*X*Y=40*p) :
    41*A*C-25*B*C+17*B*D-25*A*D=576*p := by
  linear_combination (72/5)*h - (9/5)*(C-5*Y)*hx - (8/5)*(B-25/8*(B-A))*hy

end
end ExactResults.EllipseRelations
