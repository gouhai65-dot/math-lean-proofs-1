module

public import ExactResults.EllipseAlgebra
public import ExactResults.EllipseInteger

/-!
# From explicit period inputs to actual measurements

The four period entries live in ℂ. The base F can be the subfield of
algebraic numbers in ℂ. Each missing geometric or transcendence input
is an argument of the theorem using it.
-/

@[expose] public section
noncomputable section
open Real
namespace ExactResults.EllipseBridge
open ExactResults.EllipseAlgebra
open ExactResults.EllipseAnalysis
open ExactResults.EllipseGeometry
open ExactResults.EllipseInteger
open ExactResults.EllipseLegendre
open ExactResults.EllipseRelations

/-- The two full periods, their zeta increments and the normalizations
needed to identify the columns with the full elliptic integrals. -/
structure PeriodData (F : Subfield ℂ) (k c : ℝ) where
  x : ℂ
  y : ℂ
  u : ℂ
  v : ℂ
  i : F
  e : F
  imaginary : (i : ℂ) = Complex.I
  root : (e : ℂ) = (2 - (k:ℂ)^2)/3
  period₁ : x = 2 * (K k : ℂ)
  period₂ : y = 2 * Complex.I * (K c : ℂ)
  quasi₁ : u = 2 * (E k : ℂ) - (e : ℂ) * x
  quasi₂ : v = (1 - (e : ℂ)) * y - 2 * Complex.I * (E c : ℂ)

variable {F : Subfield ℂ} {k c a b : ℝ}

private theorem mapF (z : F) : algebraMap F ℂ z = (z:ℂ) := rfl

theorem legendre_complex (hk : 0 < k) (hc : 0 < c) (hs : k^2 + c^2 = 1) :
    (π:ℂ) = 2 * ((K k:ℂ) * E c + (E k:ℂ) * K c - (K k:ℂ) * K c) := by
  have h : π = 2 * (K k * E c + E k * K c - K k * K c) := by
    rw [legendre hk hc hs]
    ring
  exact_mod_cast h

theorem PeriodData.determinant (p : PeriodData F k c)
    (hk : 0 < k) (hc : 0 < c) (hs : k^2 + c^2 = 1) :
    p.y * p.u - p.x * p.v = 2 * Complex.I * π := by
  rw [p.quasi₁, p.quasi₂, p.period₁, p.period₂, legendre_complex hk hc hs]
  ring

theorem PeriodData.integrals (p : PeriodData F k c)
    (hi : AlgebraicIndependent F ![p.x,p.y,p.u,p.v]) :
    AlgebraicIndependent F ![(K k:ℂ),(K c:ℂ),(E k:ℂ),(E c:ℂ)] := by
  apply integral_four hi 2 (2*p.i) p.e (1-p.e)
  · simpa [mapF] using! p.period₁
  · simpa [mapF, p.imaginary] using! p.period₂
  · simpa [mapF] using! p.quasi₁
  · simpa [mapF, p.imaginary] using! p.quasi₂

theorem PeriodData.pi_integrals (p : PeriodData F k c)
    (hk : 0 < k) (hc : 0 < c) (hs : k^2 + c^2 = 1)
    (hi : AlgebraicIndependent F ![p.x,p.y,p.u,p.v]) :
    AlgebraicIndependent F ![(π:ℂ),(K k:ℂ),(K c:ℂ),(E k:ℂ)] :=
  pi_four (p.integrals hi) (legendre_complex hk hc hs)

theorem PeriodData.kernel (p : PeriodData F k c)
    (hk : 0 < k) (hc : 0 < c) (hs : k^2 + c^2 = 1)
    (hi : AlgebraicIndependent F ![p.x,p.y,p.u,p.v]) :
    RingHom.ker (graphEval (F := F) ![(K k:ℂ),(K c:ℂ),(E k:ℂ),(E c:ℂ)] (π:ℂ)) =
      Ideal.span {Polynomial.X - Polynomial.C (legendrePolynomial F)} :=
  five_kernel (p.integrals hi) (legendre_complex hk hc hs)

theorem measured_independence (ha : 0 < a) (hb : 0 < b)
    (haF : (a:ℂ) ∈ F) (hbF : (b:ℂ) ∈ F) (hm : b^2 = a^2*(1-k^2))
    (hi : AlgebraicIndependent F ![(π:ℂ),(E k:ℂ)]) :
    AlgebraicIndependent F ![(perimeter a b:ℂ),(orientedArea a b:ℂ)] := by
  let A : F := ⟨a, haF⟩
  let B : F := ⟨b, hbF⟩
  have hA : A ≠ 0 := by
    intro h
    have : (a:ℂ) = 0 := congrArg Subtype.val h
    exact ha.ne' (by exact_mod_cast this)
  have hB : B ≠ 0 := by
    intro h
    have : (b:ℂ) = 0 := congrArg Subtype.val h
    exact hb.ne' (by exact_mod_cast this)
  have hw := scale_pair (swap_pair hi)
    (mul_ne_zero (by norm_num : (4:F) ≠ 0) hA) (mul_ne_zero hA hB)
  rw [perimeter_eq ha hm, area_eq]
  push_cast
  rw [show (π:ℂ) * a * b = (a:ℂ) * b * π by ring]
  simpa [mapF,A,B] using! hw

/-- Non-CM interface. The hypothesis is the full period result. -/
theorem PeriodData.noncm (p : PeriodData F k c)
    (hk : 0 < k) (hc : 0 < c) (hs : k^2 + c^2 = 1)
    (ha : 0 < a) (hb : 0 < b) (haF : (a:ℂ) ∈ F) (hbF : (b:ℂ) ∈ F)
    (hm : b^2 = a^2*(1-k^2)) (hi : AlgebraicIndependent F ![p.x,p.y,p.u,p.v]) :
    AlgebraicIndependent F ![(perimeter a b:ℂ),(orientedArea a b:ℂ)] := by
  apply measured_independence ha hb haF hbF hm
  let f : Fin 2 → Fin 4 := ![0,3]
  have he : ![(π:ℂ),(K k:ℂ),(K c:ℂ),(E k:ℂ)] ∘ f = ![(π:ℂ),(E k:ℂ)] := by
    funext j
    fin_cases j <;> rfl
  rw [← he]
  exact (p.pi_integrals hk hc hs hi).comp f (by decide)

/-- CM interface. The two characters t and s can be τ and its conjugate.
No nonvanishing condition on the coefficient of x is used. -/
theorem PeriodData.cm (p : PeriodData F k c)
    (hk : 0 < k) (hc : 0 < c) (hs : k^2 + c^2 = 1)
    (ha : 0 < a) (hb : 0 < b) (haF : (a:ℂ) ∈ F) (hbF : (b:ℂ) ∈ F)
    (hm : b^2 = a^2*(1-k^2)) (hi : AlgebraicIndependent F ![p.x,(π:ℂ)])
    (t s d : F) (ht : t ≠ s) (hy : p.y = (t:ℂ)*p.x)
    (hv : p.v = (s:ℂ)*p.u + (d:ℂ)*p.x) :
    AlgebraicIndependent F ![(perimeter a b:ℂ),(orientedArea a b:ℂ)] := by
  apply measured_independence ha hb haF hbF hm
  let A := (d/(t-s) + p.e)/2
  let B := p.i/(t-s)
  have hB : B ≠ 0 := by
    have hn : p.i ≠ 0 := by
      intro h
      have h' := p.imaginary
      rw [h] at h'
      exact Complex.I_ne_zero h'.symm
    exact div_ne_zero hn (sub_ne_zero.mpr ht)
  have hx : p.x ≠ 0 := (hi.transcendental 0).ne_zero
  have hz : (t:ℂ) - (s:ℂ) ≠ 0 := sub_ne_zero.mpr (fun h => ht (Subtype.ext h))
  have he : (E k:ℂ) = algebraMap F ℂ A * p.x + algebraMap F ℂ B * π / p.x := by
    have h := p.determinant hk hc hs
    rw [hy, hv, p.quasi₁] at h
    simp only [A, B, map_div₀, map_add, map_sub, map_ofNat]
    change (E k:ℂ) = (((d:ℂ) / ((t:ℂ) - s) + p.e) / 2) * p.x +
      ((p.i:ℂ) / ((t:ℂ) - s)) * π / p.x
    rw [p.imaginary]
    field_simp
    linear_combination h
  rw [he]
  exact cm_pair hi A B hB

theorem measured_trdeg_two
    (hi : AlgebraicIndependent F ![(perimeter a b:ℂ),(orientedArea a b:ℂ)]) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range ![perimeter a b, orientedArea a b])) = 2 := by
  have hcomp : Complex.ofRealHom ∘ ![perimeter a b, orientedArea a b] =
      ![(perimeter a b:ℂ),(orientedArea a b:ℂ)] := by
    funext j
    fin_cases j <;> rfl
  have h : AlgebraicIndependent ℚ ![perimeter a b, orientedArea a b] := by
    apply AlgebraicIndependent.of_ringHom_of_comp_eq (algebraMap ℚ F) Complex.ofRealHom
      (hcomp.symm ▸ hi) (algebraMap ℚ F).injective
    exact Subsingleton.elim _ _
  simpa using trdeg_fin h

end ExactResults.EllipseBridge
end
