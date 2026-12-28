module

public import ExactResults.EllipseCMKernel
public import ExactResults.EllipseBridge

/-! Actual complete integral values in the common order π, K, K', E, E'. -/
public section
namespace ExactResults.EllipsePeriodKernel
open ExactResults.EllipseAlgebra
open ExactResults.EllipseAnalysis
open ExactResults.EllipseBridge
open ExactResults.EllipseCMKernel
open ExactResults.EllipseGeometry
open ExactResults.EllipseInteger
open ExactResults.EllipseLegendre
open ExactResults.EllipseRelations
open Real MvPolynomial

variable {F : Subfield ℂ} {k c : ℝ}

/-- The non-CM five-variable kernel, using numerical period independence. -/
theorem PeriodData.noncm_five (p : PeriodData F k c)
    (hk : 0 < k) (hc : 0 < c) (hs : k^2 + c^2 = 1)
    (hi : AlgebraicIndependent F ![p.x, p.y, p.u, p.v]) :
    RingHom.ker (aeval (R := F) ![(π : ℂ), (K k : ℂ), (K c : ℂ), (E k : ℂ), (E c : ℂ)]).toRingHom =
      Ideal.span {noncmGenerator F} :=
  noncm_five_kernel (p.integrals hi) (legendre_complex hk hc hs)

/-- For a rectangular CM lattice the period ratio t is purely imaginary.
The second character is therefore -t. The input d is the off-diagonal
coefficient in the quasiperiod relation. -/
theorem PeriodData.cm_five (p : PeriodData F k c)
    (hk : 0 < k) (hc : 0 < c) (hs : k^2 + c^2 = 1)
    (hi : AlgebraicIndependent F ![p.x, (π : ℂ)])
    (t d : F) (ht : t ≠ 0) (hy : p.y = (t : ℂ) * p.x)
    (hv : p.v = -(t : ℂ) * p.u + (d : ℂ) * p.x) :
    RingHom.ker (aeval (R := F) ![(π : ℂ), (K k : ℂ), (K c : ℂ), (E k : ℂ), (E c : ℂ)]).toRingHom =
      cmIdeal (-p.i * t) (d / (2 * t) + p.e) := by
  have hki : AlgebraicIndependent F ![(K k : ℂ), (π : ℂ)] := by
    have h := scale_pair hi (by norm_num : (2 : F)⁻¹ ≠ 0) (one_ne_zero (α := F))
    rw [p.period₁, map_inv₀, map_ofNat, map_one, one_mul, inv_mul_cancel_left₀ (by norm_num)] at h
    exact h
  have ht' : (t : ℂ) ≠ 0 := fun h ↦ ht (Subtype.ext h)
  have hr : (K c : ℂ) = -Complex.I * (t : ℂ) * K k := by
    rw [p.period₁, p.period₂] at hy
    linear_combination -Complex.I / 2 * hy + (K c : ℂ) * Complex.I_mul_I
  apply cm_kernel_of_legendre hki _ _ _ _ (legendre_complex hk hc hs)
  · have hD := p.determinant hk hc hs
    rw [hy, hv, p.quasi₁, p.period₁] at hD
    simp only [map_mul, map_neg, map_add, map_div₀, map_ofNat]
    change (π : ℂ) = 4 * (-(p.i : ℂ) * (t : ℂ)) * K k *
      ((E k : ℂ) - ((d : ℂ) / (2 * (t : ℂ)) + (p.e : ℂ)) * K k)
    rw [p.imaginary]
    field_simp
    linear_combination Complex.I * hD + 2 * (π : ℂ) * Complex.I_mul_I
  · rw [map_mul, map_neg]
    change (K c : ℂ) = -(p.i : ℂ) * (t : ℂ) * K k
    rwa [p.imaginary]

end ExactResults.EllipsePeriodKernel
