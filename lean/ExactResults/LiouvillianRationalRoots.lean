module

public import ExactResults.LiouvillianCurveDegree

/-!
# Proportional roots of rational exponential equations

The degree of a rational function is the maximum of the two reduced degrees.
The power identity alone can lose a root of unity. A common rational function
obtained from Bézout coefficients records the missing branch condition.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRationalRoots
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCurveDegree
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianPairedRoots
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTranslation
open Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F]

/-- The degree as a map of projective lines. -/
def rationalDegree (R : RatFunc F) := max R.num.natDegree R.denom.natDegree

/-- The graph equation after clearing the reduced denominator. -/
def rationalGraph (R : RatFunc F) : F[X][Y] := C R.denom * Y + C (-R.num)

theorem irreducible_rationalGraph (R : RatFunc F) : Irreducible (rationalGraph R) :=
  irreducible_C_mul_X_add_C R.denom_ne_zero
    ((IsCoprime.neg_right_iff _ _).mpr R.isCoprime_num_denom.symm).isRelPrime

theorem rationalGraph_degreeY (R : RatFunc F) : (rationalGraph R).natDegree = 1 := by
  rw [rationalGraph, natDegree_add_C, natDegree_C_mul_X _ R.denom_ne_zero]

theorem rationalGraph_degreeX (R : RatFunc F) :
    (Bivariate.swap (rationalGraph R)).natDegree = rationalDegree R := by
  let Q := Bivariate.swap (rationalGraph R)
  have hc (i : ℕ) : Q.coeff i = 0 ↔ R.num.coeff i = 0 ∧ R.denom.coeff i = 0 := by
    have h : Q.coeff i = C (R.denom.coeff i) * X + C (-R.num.coeff i) := by
      unfold Q rationalGraph
      rw [map_add, map_mul, Bivariate.swap_Y, Bivariate.swap_C, Bivariate.swap_C,
        coeff_add, coeff_mul_C, coeff_map, coeff_map, coeff_neg]
    rw [h]
    constructor
    · intro hv
      have ha := congrArg (fun p : F[X] ↦ p.coeff 0) hv
      have hb := congrArg (fun p : F[X] ↦ p.coeff 1) hv
      exact ⟨by simpa using ha, by simpa using hb⟩
    · rintro ⟨ha, hb⟩
      simp [ha, hb]
  change Q.natDegree = max R.num.natDegree R.denom.natDegree
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i hi ↦ (hc i).mpr
      ⟨coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hi),
       coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hi)⟩)
  · exact max_le
      (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi ↦
        ((hc i).mp (coeff_eq_zero_of_natDegree_lt hi)).1))
      (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi ↦
        ((hc i).mp (coeff_eq_zero_of_natDegree_lt hi)).2))

theorem rationalDegree_ne_zero (R : RatFunc F) (hn : ¬ ∃ c : F, R = RatFunc.C c) :
    rationalDegree R ≠ 0 :=
  fun h ↦ hn (R.eq_C_iff.mpr (Nat.max_eq_zero_iff.mp h))

variable {x w : ℂ} {R S : RatFunc Qbar} {c : ℚ}

theorem rationalGraph_point (he : Complex.exp x = RatFunc.eval (algebraMap Qbar ℂ) x R) :
    (rationalGraph R).aevalAeval x (Complex.exp x) = 0 := by
  have hd : aeval x R.denom ≠ 0 :=
    RatFunc.eval₂_denom_ne_zero (he ▸ Complex.exp_ne_zero x)
  change Complex.exp x = aeval x R.num / aeval x R.denom at he
  rw [rationalGraph, map_add, map_mul, aevalAeval_C, aevalAeval_Y, aevalAeval_C, map_neg,
    he, mul_div_cancel₀ _ hd, add_neg_cancel]

/-- Distinct rational functions have at most two candidate nonzero ratios.
The numerator and denominator of c are coprime by construction. -/
theorem rational_ratio (sc : SC) (hx : x ≠ 0) (hc : c ≠ 0) (hw : w = c • x)
    (hr : ¬ ∃ a : Qbar, R = RatFunc.C a) (hs : ¬ ∃ a : Qbar, S = RatFunc.C a)
    (he : Complex.exp x = RatFunc.eval (algebraMap Qbar ℂ) x R)
    (hf : Complex.exp w = RatFunc.eval (algebraMap Qbar ℂ) w S) :
    c.num.natAbs * rationalDegree R = c.den * rationalDegree S := by
  have h := curve_ratio sc hx hc hw (rationalGraph R) (rationalGraph S)
    (irreducible_rationalGraph R) (irreducible_rationalGraph S)
    (by rw [rationalGraph_degreeX]; exact rationalDegree_ne_zero R hr)
    (by rw [rationalGraph_degreeY]; exact one_ne_zero)
    (by rw [rationalGraph_degreeX]; exact rationalDegree_ne_zero S hs)
    (by rw [rationalGraph_degreeY]; exact one_ne_zero)
    (rationalGraph_point he) (rationalGraph_point hf)
  simpa only [rationalGraph_degreeY, rationalGraph_degreeX, mul_one] using h

theorem same_rational_ratio (sc : SC) (hx : x ≠ 0) (hc : c ≠ 0) (hw : w = c • x)
    (hr : ¬ ∃ a : Qbar, R = RatFunc.C a)
    (he : Complex.exp x = RatFunc.eval (algebraMap Qbar ℂ) x R)
    (hf : Complex.exp w = RatFunc.eval (algebraMap Qbar ℂ) w R) :
    c = 1 ∨ c = -1 :=
  rat_eq_one_or_neg_one
    (mul_right_cancel₀ (rationalDegree_ne_zero R hr) (rational_ratio sc hx hc hw hr hr he hf))

/-- Substitution in the rational function field, with scalar c in ℚ. -/
def scaleRatFunc (R : RatFunc Qbar) (c : ℚ) : RatFunc Qbar :=
  RatFunc.eval RatFunc.C ((c : RatFunc Qbar) * RatFunc.X) R

variable {E : Type} [Field E] [Algebra Qbar E]

/-- At a transcendental argument, evaluation of rational functions is
an embedding of fields. -/
def rationalEmbedding {t : E} (ht : Transcendental Qbar t) : RatFunc Qbar →ₐ[Qbar] E :=
  (IntermediateField.adjoin Qbar {t}).val.comp (RatFunc.algEquivOfTranscendental t ht).toAlgHom

theorem rationalEmbedding_apply {t : E} (ht : Transcendental Qbar t) (R : RatFunc Qbar) :
    rationalEmbedding ht R = RatFunc.eval (algebraMap Qbar E) t R :=
  RatFunc.algEquivOfTranscendental_apply t ht R

theorem rationalEmbedding_scale {t : E} (ht : Transcendental Qbar t)
    (R : RatFunc Qbar) (c : ℚ) :
    rationalEmbedding ht (scaleRatFunc R c) = RatFunc.eval (algebraMap Qbar E) (c * t) R := by
  have he : rationalEmbedding ht RatFunc.X = t :=
    RatFunc.algEquivOfTranscendental_X t ht
  have hf : rationalEmbedding ht ((c : RatFunc Qbar) * RatFunc.X) = c * t := by
    rw [map_mul, map_ratCast, he]
  change rationalEmbedding ht (aeval ((c : RatFunc Qbar) * RatFunc.X) R.num /
    aeval ((c : RatFunc Qbar) * RatFunc.X) R.denom) =
    aeval (c * t) R.num / aeval (c * t) R.denom
  rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hf]

private theorem transcendental_scaled_X (hc : c ≠ 0) :
    Transcendental Qbar ((c : RatFunc Qbar) * RatFunc.X) := by
  intro h
  have h' := (isAlgebraic_algebraMap (A := RatFunc Qbar) (c⁻¹ : Qbar)).mul h
  rw [map_inv₀, map_ratCast, inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hc)] at h'
  exact RatFunc.transcendental_X h'

theorem scaleRatFunc_comp (R : RatFunc Qbar) (c : ℚ) {d : ℚ} (hd : d ≠ 0) :
    scaleRatFunc (scaleRatFunc R c) d = scaleRatFunc R (c * d) := by
  have h := rationalEmbedding_scale (transcendental_scaled_X hd) R c
  rw [rationalEmbedding_apply, ← mul_assoc, ← Rat.cast_mul] at h
  exact h

/-- The analytic equality after raising to the denominator is equivalent
to a rational function identity, including negative numerators. -/
theorem rational_power_iff (ht : Transcendental Qbar x)
    (he : Complex.exp x = RatFunc.eval (algebraMap Qbar ℂ) x R) (S : RatFunc Qbar) (c : ℚ) :
    scaleRatFunc S c ^ c.den = R ^ c.num ↔
      RatFunc.eval (algebraMap Qbar ℂ) (c • x) S ^ c.den = Complex.exp (c • x) ^ c.den := by
  have hi : Function.Injective (rationalEmbedding ht) := (rationalEmbedding ht).injective
  rw [← hi.eq_iff, map_pow, map_zpow₀, rationalEmbedding_scale, rationalEmbedding_apply,
    exp_rational_power, he, Rat.smul_def]

/-- Every actual proportional pair gives the rational function identity. -/
theorem rational_power_identity (sc : SC) (hx : x ≠ 0) (hw : w = c • x)
    (hr : ¬ ∃ a : Qbar, R = RatFunc.C a)
    (he : Complex.exp x = RatFunc.eval (algebraMap Qbar ℂ) x R)
    (hf : Complex.exp w = RatFunc.eval (algebraMap Qbar ℂ) w S) :
    scaleRatFunc S c ^ c.den = R ^ c.num := by
  subst w
  apply (rational_power_iff (paired_transcendental sc (paired_of_ratFunc R hr he) hx) he S c).mpr
  rw [hf]

/-- The reflection symmetry as an equality inside Qbar(X). -/
theorem rational_neg_iff (sc : SC) (hx : x ≠ 0)
    (hr : ¬ ∃ a : Qbar, R = RatFunc.C a)
    (he : Complex.exp x = RatFunc.eval (algebraMap Qbar ℂ) x R) :
    Complex.exp (-x) = RatFunc.eval (algebraMap Qbar ℂ) (-x) R ↔
      R * scaleRatFunc R (-1) = 1 := by
  have ht := paired_transcendental sc (paired_of_ratFunc R hr he) hx
  have hi : Function.Injective (rationalEmbedding ht) := (rationalEmbedding ht).injective
  rw [← hi.eq_iff (a := R * scaleRatFunc R (-1)),
    map_mul, map_one, rationalEmbedding_apply, rationalEmbedding_scale, ← he,
    Rat.cast_neg, Rat.cast_one, neg_one_mul, Complex.exp_neg]
  constructor
  · intro h
    rw [← h, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  · intro h
    apply mul_left_cancel₀ (Complex.exp_ne_zero x)
    rw [mul_inv_cancel₀ (Complex.exp_ne_zero _), h]

/-- For one rational graph, distinct nonzero roots with no opposite pair
are algebraically independent over L. -/
theorem rational_mod_sign_transfer (sc : SC) {ι : Type} {z : ι → ℂ}
    (hr : ¬ ∃ a : Qbar, R = RatFunc.C a)
    (he : ∀ i, Complex.exp (z i) = RatFunc.eval (algebraMap Qbar ℂ) (z i) R)
    (h0 : ∀ i, z i ≠ 0) (hinj : Function.Injective z) (hneg : ∀ i j, z i ≠ -z j) :
    AlgebraicIndependent L z :=
  curve_mod_sign_transfer sc (rationalGraph R) (irreducible_rationalGraph R)
    (by rw [rationalGraph_degreeX]; exact rationalDegree_ne_zero R hr)
    (by rw [rationalGraph_degreeY]; exact one_ne_zero)
    (fun i ↦ rationalGraph_point (he i)) h0 hinj hneg

theorem nonsymmetric_rational_transfer (sc : SC) {ι : Type} {z : ι → ℂ}
    (hr : ¬ ∃ a : Qbar, R = RatFunc.C a) (hs : R * scaleRatFunc R (-1) ≠ 1)
    (he : ∀ i, Complex.exp (z i) = RatFunc.eval (algebraMap Qbar ℂ) (z i) R)
    (h0 : ∀ i, z i ≠ 0) (hinj : Function.Injective z) : AlgebraicIndependent L z := by
  refine rational_mod_sign_transfer sc hr he h0 hinj ?_
  intro i j hij
  apply hs
  apply (rational_neg_iff sc (h0 j) hr (he j)).mp
  rw [← hij]
  exact he i

/-- Bézout coefficients of the reduced denominator and signed numerator. -/
theorem ratio_bezout (c : ℚ) :
    (c.den : ℤ) * Int.gcdA c.den c.num + c.num * Int.gcdB c.den c.num = 1 := by
  rw [← Int.gcd_eq_gcd_ab, Int.gcd_comm, Int.gcd_eq_natAbs, Int.natAbs_natCast,
    c.reduced.gcd_eq_one, Int.natCast_one]

/-- The common base function for the equations at x and c x. -/
def commonRatFunc (R S : RatFunc Qbar) (c : ℚ) : RatFunc Qbar :=
  R ^ Int.gcdA c.den c.num * scaleRatFunc S c ^ Int.gcdB c.den c.num

/-- Bézout inversion of the coprime power maps. This applies to both
field elements and rational functions. -/
theorem common_powers_iff {M : Type} [CommGroupWithZero M] {R T : M} (hr : R ≠ 0)
    (c : ℚ) : T ^ c.den = R ^ c.num ↔
      (R ^ Int.gcdA c.den c.num * T ^ Int.gcdB c.den c.num) ^ c.den = R ∧
      (R ^ Int.gcdA c.den c.num * T ^ Int.gcdB c.den c.num) ^ c.num = T := by
  constructor
  · intro h
    let a := Int.gcdA c.den c.num
    let b := Int.gcdB c.den c.num
    have hT : T ≠ 0 := by
      intro hz
      exact zpow_ne_zero c.num hr (h.symm.trans
        ((congrArg (fun u ↦ u ^ c.den) hz).trans (zero_pow c.den_ne_zero)))
    have hs : T ^ (c.den : ℤ) = R ^ c.num := (zpow_natCast _ _).trans h
    have hab : (c.den : ℤ) * a + c.num * b = 1 := ratio_bezout c
    constructor
    · change (R ^ a * T ^ b) ^ c.den = R
      rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a, mul_comm b,
        zpow_mul T, hs, ← zpow_mul, ← zpow_add₀ hr, hab, zpow_one]
    · change (R ^ a * T ^ b) ^ c.num = T
      rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a, mul_comm b,
        zpow_mul R, ← hs, ← zpow_mul, ← zpow_add₀ hT, hab, zpow_one]
  · rintro ⟨h₁, h₂⟩
    let V := R ^ Int.gcdA c.den c.num * T ^ Int.gcdB c.den c.num
    calc
      _ = (V ^ c.num) ^ c.den := congrArg (fun u ↦ u ^ c.den) h₂.symm
      _ = (V ^ c.den) ^ c.num := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      _ = R ^ c.num := congrArg (fun u ↦ u ^ c.num) h₁

/-- An exact factorization test in the function field. -/
theorem rational_compatibility_iff (hr : R ≠ 0) :
    scaleRatFunc S c ^ c.den = R ^ c.num ↔
      commonRatFunc R S c ^ c.den = R ∧
      commonRatFunc R S c ^ c.num = scaleRatFunc S c :=
  common_powers_iff hr c

private theorem exp_ratio_base (x : ℂ) (c : ℚ) :
    Complex.exp ((c.den : ℚ)⁻¹ • x) ^ c.den = Complex.exp x ∧
      Complex.exp ((c.den : ℚ)⁻¹ • x) ^ c.num = Complex.exp (c • x) := by
  constructor
  · rw [← Complex.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr c.den_ne_zero), one_smul]
  · rw [← Complex.exp_intCast_mul, ← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℚ, ← mul_smul,
      ← div_eq_mul_inv, c.num_div_den]

/-- The power identity and one branch equation are necessary and sufficient.
In particular, for a nonintegral ratio no root of unity has been discarded. -/
theorem rational_pair_iff (ht : Transcendental Qbar x) (hr : R ≠ 0) (S : RatFunc Qbar) (c : ℚ) :
    (Complex.exp x = RatFunc.eval (algebraMap Qbar ℂ) x R ∧
      Complex.exp (c • x) = RatFunc.eval (algebraMap Qbar ℂ) (c • x) S) ↔
    (scaleRatFunc S c ^ c.den = R ^ c.num ∧
      Complex.exp ((c.den : ℚ)⁻¹ • x) =
        RatFunc.eval (algebraMap Qbar ℂ) x (commonRatFunc R S c)) := by
  obtain ⟨h₁, h₂⟩ := exp_ratio_base x c
  constructor
  · rintro ⟨he, hf⟩
    refine ⟨(rational_power_iff ht he S c).mpr (by rw [hf]), ?_⟩
    rw [← rationalEmbedding_apply ht, commonRatFunc, map_mul, map_zpow₀, map_zpow₀,
      rationalEmbedding_apply, rationalEmbedding_scale, ← he, ← Rat.smul_def, ← hf,
      ← h₁, ← h₂, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (Complex.exp_ne_zero _), ratio_bezout, zpow_one]
  · rintro ⟨hp, hb⟩
    obtain ⟨hr', hs'⟩ := (rational_compatibility_iff hr).mp hp
    rw [← rationalEmbedding_apply ht] at hb
    constructor
    · rw [← h₁, hb, ← map_pow, hr', rationalEmbedding_apply]
    · rw [← h₂, hb, ← map_zpow₀, hs', rationalEmbedding_scale, Rat.smul_def]

/-- A family drawn from different rational equations is classified by
its degree-normalized squares. -/
theorem rational_family_criterion (sc : SC) {ι : Type} {z : ι → ℂ}
    (R : ι → RatFunc Qbar) (hr : ∀ i, ¬ ∃ a : Qbar, R i = RatFunc.C a)
    (he : ∀ i, Complex.exp (z i) = RatFunc.eval (algebraMap Qbar ℂ) (z i) (R i)) :
    AlgebraicIndependent L z ↔ (∀ i, z i ≠ 0) ∧
      Function.Injective (fun i ↦ (z i / (rationalDegree (R i) : ℂ)) ^ 2) := by
  have h := curve_family_criterion sc (fun i ↦ rationalGraph (R i))
    (fun i ↦ irreducible_rationalGraph (R i))
    (fun i ↦ by rw [rationalGraph_degreeX]; exact rationalDegree_ne_zero _ (hr i))
    (fun i ↦ by rw [rationalGraph_degreeY]; exact one_ne_zero)
    (fun i ↦ rationalGraph_point (he i))
  have hi (i : ι) : curveInvariant (rationalGraph (R i)) (z i) =
      (z i / (rationalDegree (R i) : ℂ)) ^ 2 := by
    rw [curveInvariant, curveWeight, rationalGraph_degreeY, rationalGraph_degreeX,
      Rat.smul_def, Nat.cast_one, one_div, Rat.cast_inv, Rat.cast_natCast,
      div_eq_mul_inv, mul_comm]
  simp_rw [hi] at h
  exact h

end ExactResults.LiouvillianRationalRoots
end
