module

public import ExactResults.LiouvillianPairedRoots
public import ExactResults.LiouvillianRational
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Bidegrees control rational proportionality of exponential points

A transcendental point on an irreducible curve has projection degrees given
by the two polynomial degrees. Compare the two towers inside the compositum
when the first projections are rational multiples and the second projections
have equal nonzero integer powers.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianCurveDegree
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianPairedRoots
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTranslation
open Polynomial IntermediateField
open scoped Polynomial.Bivariate

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- Relative field degree for intermediate fields in a common overfield.
As for finrank, infinite degree is recorded as zero. We use only inclusions. -/
def relativeDegree (A B : IntermediateField F E) : ℕ := by
  classical
  exact if h : A ≤ B then
    let := (IntermediateField.inclusion h).toRingHom.toAlgebra
    Module.finrank A B
  else 0

private theorem degree_tower {A B D : IntermediateField F E} (hab : A ≤ B) (hbd : B ≤ D) :
    relativeDegree A B * relativeDegree B D = relativeDegree A D := by
  classical
  let : Algebra A B := (IntermediateField.inclusion hab).toRingHom.toAlgebra
  let : Algebra B D := (IntermediateField.inclusion hbd).toRingHom.toAlgebra
  let : Algebra A D := (IntermediateField.inclusion (hab.trans hbd)).toRingHom.toAlgebra
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  unfold relativeDegree
  have had := hab.trans hbd
  split_ifs
  exact Module.finrank_mul_finrank A B D

private theorem degree_single (A : IntermediateField F E) (y : E) :
    relativeDegree A (A ⊔ F⟮y⟯) = Module.finrank A (IntermediateField.adjoin A {y}) := by
  classical
  rw [← restrictScalars_adjoin_eq_sup]
  have h : A ≤ (IntermediateField.adjoin A {y}).restrictScalars F := by
    rw [restrictScalars_adjoin_eq_sup]
    exact le_sup_left
  unfold relativeDegree
  split_ifs
  rfl

/-- A transcendental first coordinate gives both the degree of projection
and the full ideal of polynomial relations at the point. -/
theorem curve_generic_point {x y : E} (hx : Transcendental F x) (P : F[X][Y])
    (hi : Irreducible P) (hy : P.natDegree ≠ 0) (he : P.aevalAeval x y = 0) :
    relativeDegree F⟮x⟯ (F⟮x⟯ ⊔ F⟮y⟯) = P.natDegree ∧
      ∀ Q : F[X][Y], Q.aevalAeval x y = 0 ↔ P ∣ Q := by
  let K := F⟮x⟯
  let t : K := ⟨x, mem_adjoin_simple_self _ _⟩
  let f : F[X] →+* K := (aeval t).toRingHom
  have hcomp (p : F[X]) : algebraMap K E (f p) = aeval x p :=
    (aeval_algHom_apply K.val t p).symm
  have hf : Function.Injective f := by
    intro p q h
    exact (transcendental_iff_injective.mp hx) ((hcomp p).symm.trans ((congrArg
      (algebraMap K E) h).trans (hcomp q)))
  let : Algebra F[X] K := f.toAlgebra
  have : Module.IsTorsionFree F[X] K := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  have : IsFractionRing F[X] K := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff F _).mp z.2
    refine ⟨p, q, (algebraMap K E).injective ?_⟩
    change algebraMap K E z = algebraMap K E (f p / f q)
    rw [map_div₀, hcomp, hcomp]
    exact hpq
  have hir : Irreducible (P.map f) :=
    ((hi.isPrimitive hy).irreducible_iff_irreducible_map_fraction_map (K := K)).mp hi
  have hy' : IsIntegral K y := (algebraic_of_primitive_curve P (hi.isPrimitive hy) he).isIntegral
  have hd (Q : F[X][Y]) (hq : Q.aevalAeval x y = 0) : minpoly K y ∣ Q.map f := by
    apply minpoly.dvd
    have hc : (algebraMap K E).comp f = (aeval (R := F) x).toRingHom :=
      RingHom.ext hcomp
    rw [aeval_def, eval₂_map, hc, ← aevalAeval_as_eval₂]
    exact hq
  have hd' := (minpoly.irreducible hy').dvd_symm hir (hd P he)
  constructor
  · rw [degree_single, IntermediateField.adjoin.finrank hy',
      ← natDegree_map_eq_of_injective hf P]
    exact (natDegree_le_of_dvd (hd P he) hir.ne_zero).antisymm
      (natDegree_le_of_dvd hd' (minpoly.ne_zero hy'))
  · intro Q
    constructor
    · intro hq
      exact ((hi.isPrimitive hy).dvd_iff_fraction_map_dvd_fraction_map K).mpr
        (hd'.trans (hd Q hq))
    · rintro ⟨R, rfl⟩
      rw [map_mul, he, zero_mul]

/-- The degree of projection to a transcendental first coordinate equals
the Y degree of the irreducible defining equation. -/
theorem degree_curve {x y : E} (hx : Transcendental F x) (P : F[X][Y])
    (hi : Irreducible P) (hy : P.natDegree ≠ 0) (he : P.aevalAeval x y = 0) :
    relativeDegree F⟮x⟯ (F⟮x⟯ ⊔ F⟮y⟯) = P.natDegree :=
  (curve_generic_point hx P hi hy he).1

/-- The power map on a transcendental coordinate has exactly its expected degree. -/
theorem degree_power {y : E} (hy : Transcendental F y) {n : ℕ} (hn : 0 < n) :
    relativeDegree F⟮y ^ n⟯ F⟮y⟯ = n := by
  let P : F[X][Y] := Bivariate.swap (Y - C (X ^ n))
  have hp : Irreducible P := (irreducible_X_sub_C (X ^ n : F[X])).map Bivariate.swap
  have he : P = C X - Y ^ n := by
    unfold P
    rw [map_sub, Bivariate.swap_Y, map_pow, map_pow, Bivariate.swap_X]
  have hd : P.natDegree = n := by
    rw [he, ← neg_sub, natDegree_neg, natDegree_X_pow_sub_C]
  have hP : P.aevalAeval (y ^ n) y = 0 := by
    rw [he, map_sub, map_pow, aevalAeval_X, aevalAeval_Y, sub_self]
  have hle : F⟮y ^ n⟯ ≤ F⟮y⟯ :=
    adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self F y) n)
  have h := degree_curve (hy.pow hn) P hp (hd ▸ hn.ne') hP
  rwa [sup_eq_right.mpr hle, hd] at h

private theorem degree_single_ne_zero {A B : IntermediateField F E} (h : A ≤ B) {y : E}
    (hy : IsAlgebraic A y) : relativeDegree B (B ⊔ F⟮y⟯) ≠ 0 := by
  let : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hi := (hy.tower_top B).isIntegral
  rw [degree_single, IntermediateField.adjoin.finrank hi]
  exact (minpoly.natDegree_pos hi).ne'

/-- Compare two chains of finite extensions with the same top and bottom. -/
private theorem degree_compositum {A B C T : IntermediateField F E}
    (htb : T ≤ B) (htc : T ≤ C) (hn : relativeDegree (A ⊔ B) ((A ⊔ B) ⊔ C) ≠ 0) :
    relativeDegree T B * relativeDegree B (A ⊔ B) * relativeDegree A (A ⊔ C) =
    relativeDegree T C * relativeDegree C (A ⊔ C) * relativeDegree A (A ⊔ B) := by
  let U := A ⊔ B
  let V := A ⊔ C
  let D := U ⊔ C
  have hau : A ≤ U := le_sup_left
  have hav : A ≤ V := le_sup_left
  have hbu : B ≤ U := le_sup_right
  have hcv : C ≤ V := le_sup_right
  have hud : U ≤ D := le_sup_left
  have hvd : V ≤ D := sup_le (hau.trans hud) le_sup_right
  rw [degree_tower htb hbu, degree_tower htc hcv]
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn)
  calc
    _ = (relativeDegree T U * relativeDegree U D) * relativeDegree A V := by
      change relativeDegree T U * relativeDegree A V * relativeDegree U D = _
      ring
    _ = (relativeDegree T V * relativeDegree V D) * relativeDegree A V := by
      rw [degree_tower (htb.trans hbu) hud, degree_tower (htc.trans hcv) hvd]
    _ = relativeDegree T V * (relativeDegree A V * relativeDegree V D) := by ring
    _ = relativeDegree T V * (relativeDegree A U * relativeDegree U D) := by
      rw [degree_tower hav hvd, degree_tower hau hud]
    _ = _ := (mul_assoc _ _ _).symm

/-- The two projection degrees determine the only possible absolute value
of the ratio of the powers. All fields are taken inside a common ambient E. -/
theorem bidegree_power_comparison {x w y v : E} (hx : Transcendental F x)
    (hw : Transcendental F w) (hy : Transcendental F y) (hv : Transcendental F v)
    (P Q : F[X][Y]) (hi : Irreducible P) (hj : Irreducible Q)
    (hpx : (Bivariate.swap P).natDegree ≠ 0) (hpy : P.natDegree ≠ 0)
    (hqx : (Bivariate.swap Q).natDegree ≠ 0) (hqy : Q.natDegree ≠ 0)
    (hp : P.aevalAeval x y = 0) (hq : Q.aevalAeval w v = 0)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (he : F⟮x⟯ = F⟮w⟯) (het : F⟮y ^ n⟯ = F⟮v ^ m⟯) :
    n * (Bivariate.swap P).natDegree * Q.natDegree =
      m * (Bivariate.swap Q).natDegree * P.natDegree := by
  have h₁ := degree_curve hx P hi hpy hp
  have h₂ := degree_curve hy (Bivariate.swap P) (hi.map _) hpx
    (y := x) (by rw [Bivariate.aevalAeval_swap]; exact hp)
  have h₃ := degree_curve hw Q hj hqy hq
  have h₄ := degree_curve hv (Bivariate.swap Q) (hj.map _) hqx
    (y := w) (by rw [Bivariate.aevalAeval_swap]; exact hq)
  have h₅ := degree_power hy hn
  have h₆ := degree_power hv hm
  rw [sup_comm] at h₂ h₄
  rw [← he] at h₃ h₄
  rw [← het] at h₆
  have hb : F⟮y ^ n⟯ ≤ F⟮y⟯ :=
    adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self F y) _)
  have hc : F⟮y ^ n⟯ ≤ F⟮v⟯ := by
    rw [het]
    exact adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self F v) _)
  have hl : F⟮w⟯ ≤ F⟮x⟯ ⊔ F⟮y⟯ := by rw [← he]; exact le_sup_left
  have hne := degree_single_ne_zero hl (algebraic_of_primitive_curve Q (hj.isPrimitive hqy) hq)
  have h := degree_compositum (A := F⟮x⟯) hb hc hne
  rwa [h₅, h₂, h₃, h₆, h₄, h₁] at h

private theorem adjoin_rational_smul (x : ℂ) {c : ℚ} (hc : c ≠ 0) :
    Qbar⟮x⟯ = Qbar⟮c • x⟯ := by
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    exact ((space ((Qbar⟮c • x⟯).restrictScalars ℚ)).smul_mem_iff hc).mp
      (mem_adjoin_simple_self Qbar (c • x))
  · apply adjoin_simple_le_iff.mpr
    exact (space (Qbar⟮x⟯.restrictScalars ℚ)).smul_mem _ (mem_adjoin_simple_self Qbar x)

private theorem adjoin_abs_power (x : ℂ) (n : ℤ) :
    Qbar⟮x ^ n.natAbs⟯ = Qbar⟮x ^ n⟯ := by
  cases n with
  | ofNat k => simp
  | negSucc k =>
    have eq : x ^ (Int.negSucc k) = (x ^ (k + 1))⁻¹ := by
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    rw [eq]
    change Qbar⟮x ^ (k + 1)⟯ = Qbar⟮(x ^ (k + 1))⁻¹⟯
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (inv_mem_iff.mp (mem_adjoin_simple_self _ _))
    · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self _ _))

theorem exp_rational_power (x : ℂ) (c : ℚ) :
    Complex.exp (c • x) ^ c.den = Complex.exp x ^ c.num := by
  rw [← Complex.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
    ← mul_smul, c.den_mul_eq_num, Int.cast_smul_eq_zsmul, zsmul_eq_mul,
    Complex.exp_intCast_mul]

/-- Under SC a nonzero exponential point on a genuinely bivariate irreducible
curve has both coordinates transcendental. -/
theorem paired_both_transcendental (sc : SC) {x : ℂ} (hp : Paired x) (h0 : x ≠ 0) :
    Transcendental Qbar x ∧ Transcendental Qbar (Complex.exp x) := by
  have hx := paired_transcendental sc hp h0
  exact ⟨hx, fun h ↦ hx (alg_of_mem ((hp _ closed_Qbar).mpr (closed_Qbar h)))⟩

/-- If w = c x, the absolute value of c is fixed by the two bidegrees. -/
theorem curve_ratio (sc : SC) {x w : ℂ} (hx : x ≠ 0) {c : ℚ} (hc : c ≠ 0)
    (he : w = c • x) (P Q : Qbar[X][Y]) (hi : Irreducible P) (hj : Irreducible Q)
    (hpx : (Bivariate.swap P).natDegree ≠ 0) (hpy : P.natDegree ≠ 0)
    (hqx : (Bivariate.swap Q).natDegree ≠ 0) (hqy : Q.natDegree ≠ 0)
    (hp : P.aevalAeval x (Complex.exp x) = 0) (hq : Q.aevalAeval w (Complex.exp w) = 0) :
    c.num.natAbs * (Bivariate.swap P).natDegree * Q.natDegree =
      c.den * (Bivariate.swap Q).natDegree * P.natDegree := by
  subst w
  have h := paired_both_transcendental sc (paired_of_curve P hi hpy hpx hp) hx
  have h' := paired_both_transcendental sc (paired_of_curve Q hj hqy hqx hq)
    (smul_ne_zero hc hx)
  exact bidegree_power_comparison h.1 h'.1 h.2 h'.2 P Q hi hj hpx hpy hqx hqy hp hq
    (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc)) c.den_pos (adjoin_rational_smul x hc)
    (by rw [exp_rational_power, adjoin_abs_power])

theorem rat_eq_one_or_neg_one {c : ℚ} (h : c.num.natAbs = c.den) :
    c = 1 ∨ c = -1 := by
  have hd : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_ne_zero
  rcases Int.natAbs_eq_iff.mp h with hh | hh
  · left
    exact c.num_div_den.symm.trans (by rw [hh, Int.cast_natCast, div_self hd])
  · right
    exact c.num_div_den.symm.trans (by rw [hh, Int.cast_neg, Int.cast_natCast,
      neg_div, div_self hd])

/-- On one irreducible curve any two nonzero proportional exponential
points coincide up to sign. -/
theorem same_curve_ratio (sc : SC) {x w : ℂ} (hx : x ≠ 0) {c : ℚ} (hc : c ≠ 0)
    (he : w = c • x) (P : Qbar[X][Y]) (hi : Irreducible P)
    (hpx : (Bivariate.swap P).natDegree ≠ 0) (hpy : P.natDegree ≠ 0)
    (hp : P.aevalAeval x (Complex.exp x) = 0) (hq : P.aevalAeval w (Complex.exp w) = 0) :
    c = 1 ∨ c = -1 := by
  have h := curve_ratio sc hx hc he P P hi hi hpx hpy hpx hpy hp hq
  exact rat_eq_one_or_neg_one (mul_right_cancel₀ hpx (mul_right_cancel₀ hpy h))

/-- On one curve, selecting at most one point from each opposite pair
suffices for algebraic independence over the Liouvillian field. -/
theorem curve_mod_sign_transfer (sc : SC) {ι : Type} {z : ι → ℂ}
    (P : Qbar[X][Y]) (hi : Irreducible P) (hpx : (Bivariate.swap P).natDegree ≠ 0)
    (hpy : P.natDegree ≠ 0) (hp : ∀ i, P.aevalAeval (z i) (Complex.exp (z i)) = 0)
    (h0 : ∀ i, z i ≠ 0) (hinj : Function.Injective z) (hneg : ∀ i j, z i ≠ -z j) :
    AlgebraicIndependent L z := by
  refine paired_separated_transfer sc (fun i ↦ paired_of_curve P hi hpy hpx (hp i)) h0 ?_
  intro i j c he
  have hc : c ≠ 0 := fun h ↦ h0 i (he.trans (by rw [h, zero_smul]))
  rcases same_curve_ratio sc (h0 j) hc he P hi hpx hpy (hp j) (hp i) with h | h
  · exact hinj (he.trans (by rw [h, one_smul]))
  · exact (hneg i j (he.trans (by rw [h, neg_smul, one_smul]))).elim

/-- Substitute −X and reverse the powers of Y. At Y ≠ 0 this tests the
involution (X,Y) ↦ (−X,1/Y). -/
def oppositeCurve (P : F[X][Y]) : F[X][Y] :=
  reverse (P.map (aeval (-X : F[X])).toRingHom)

theorem oppositeCurve_eval_iff (P : Qbar[X][Y]) (x : ℂ) :
    (oppositeCurve P).aevalAeval x (Complex.exp x) = 0 ↔
      P.aevalAeval (-x) (Complex.exp (-x)) = 0 := by
  let : Invertible (Complex.exp (-x)) := invertibleOfNonzero (Complex.exp_ne_zero _)
  have he : ⅟(Complex.exp (-x)) = Complex.exp x := by
    rw [invOf_eq_inv, Complex.exp_neg, inv_inv]
  have hc : (aeval (R := Qbar) x).toRingHom.comp (aeval (-X : Qbar[X])).toRingHom =
      (aeval (R := Qbar) (-x)).toRingHom := by
    ext <;> simp
  rw [oppositeCurve, aevalAeval_as_eval₂, aevalAeval_as_eval₂, ← he,
    eval₂_reverse_eq_zero_iff, eval₂_map, hc]

/-- A single nonzero opposite pair forces the same symmetry at every
exponential point. Divisibility gives a finite polynomial test. -/
theorem curve_neg_iff_dvd (sc : SC) {x : ℂ} (hx : x ≠ 0)
    (P : Qbar[X][Y]) (hi : Irreducible P) (hpx : (Bivariate.swap P).natDegree ≠ 0)
    (hpy : P.natDegree ≠ 0) (hp : P.aevalAeval x (Complex.exp x) = 0) :
    P.aevalAeval (-x) (Complex.exp (-x)) = 0 ↔ P ∣ oppositeCurve P := by
  have ht := paired_transcendental sc (paired_of_curve P hi hpy hpx hp) hx
  rw [← oppositeCurve_eval_iff]
  exact (curve_generic_point ht P hi hpy hp).2 _

/-- With no sign symmetry, all distinct nonzero solutions are independent. -/
theorem nonsymmetric_curve_transfer (sc : SC) {ι : Type} {z : ι → ℂ}
    (P : Qbar[X][Y]) (hi : Irreducible P) (hpx : (Bivariate.swap P).natDegree ≠ 0)
    (hpy : P.natDegree ≠ 0) (hs : ¬ P ∣ oppositeCurve P)
    (hp : ∀ i, P.aevalAeval (z i) (Complex.exp (z i)) = 0)
    (h0 : ∀ i, z i ≠ 0) (hinj : Function.Injective z) : AlgebraicIndependent L z := by
  refine curve_mod_sign_transfer sc P hi hpx hpy hp h0 hinj ?_
  intro i j he
  apply hs
  apply (curve_neg_iff_dvd sc (h0 j) P hi hpx hpy (hp j)).mp
  rw [← he]
  exact hp i

/-- The reciprocal of the ratio of the two projection degrees. -/
def curveWeight (P : Qbar[X][Y]) : ℚ := (P.natDegree : ℚ) / (Bivariate.swap P).natDegree

/-- Squaring removes the sign, and the weight removes the two projection degrees. -/
def curveInvariant (P : Qbar[X][Y]) (z : ℂ) := (curveWeight P • z) ^ 2

private theorem weighted_ratio {a b d e : ℕ} (ha : a ≠ 0) (hd : d ≠ 0)
    {c : ℚ} (h : c.num.natAbs * a * e = c.den * d * b) :
    (e : ℚ) / d * c = (b : ℚ) / a ∨ (e : ℚ) / d * c = -((b : ℚ) / a) := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hd' : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hq : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_ne_zero
  have hu : (c.num.natAbs : ℚ) * a * e = (c.den : ℚ) * d * b := by exact_mod_cast h
  have ht : (e : ℚ) / d * (c.num.natAbs / (c.den : ℚ)) = (b : ℚ) / a := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd' hq) ha']
    calc
      _ = (c.num.natAbs : ℚ) * a * e := by ring
      _ = _ := hu
      _ = _ := by ring
  rcases (Int.natAbs_eq_iff (a := c.num) (n := c.num.natAbs)).mp rfl with hp | hp
  · left
    have hc : c = c.num.natAbs / (c.den : ℚ) :=
      c.num_div_den.symm.trans (by rw [hp, Int.cast_natCast, Int.natAbs_natCast])
    exact (congrArg (fun u : ℚ ↦ (e : ℚ) / d * u) hc).trans ht
  · right
    have hc : c = -(c.num.natAbs / (c.den : ℚ)) :=
      c.num_div_den.symm.trans (by rw [hp, Int.cast_neg, Int.cast_natCast, neg_div, Int.natAbs_neg, Int.natAbs_natCast])
    exact (congrArg (fun u : ℚ ↦ (e : ℚ) / d * u) hc).trans (by rw [mul_neg, ht])

/-- Equality of the weighted squares detects exactly the rational lines,
even for points on different irreducible curves. -/
theorem curve_proportional_iff (sc : SC) {x w : ℂ} (hx : x ≠ 0) (hw : w ≠ 0)
    (P Q : Qbar[X][Y]) (hi : Irreducible P) (hj : Irreducible Q)
    (hpx : (Bivariate.swap P).natDegree ≠ 0) (hpy : P.natDegree ≠ 0)
    (hqx : (Bivariate.swap Q).natDegree ≠ 0) (hqy : Q.natDegree ≠ 0)
    (hp : P.aevalAeval x (Complex.exp x) = 0) (hq : Q.aevalAeval w (Complex.exp w) = 0) :
    (∃ c : ℚ, w = c • x) ↔ curveInvariant Q w = curveInvariant P x := by
  unfold curveInvariant
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨c, he⟩
    have hc : c ≠ 0 := fun h ↦ hw (he.trans (by rw [h, zero_smul]))
    have h : curveWeight Q * c = curveWeight P ∨ curveWeight Q * c = -curveWeight P :=
      weighted_ratio hpx hqx (curve_ratio sc hx hc he P Q hi hj hpx hpy hqx hqy hp hq)
    rw [he, ← mul_smul]
    exact h.imp (fun e ↦ by rw [e]) (fun e ↦ by rw [e, neg_smul])
  · have hQ : curveWeight Q ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hqy)
      (Nat.cast_ne_zero.mpr hqx)
    have undo {d : ℚ} (he : curveWeight Q • w = d • x) : ∃ c : ℚ, w = c • x := by
      refine ⟨(curveWeight Q)⁻¹ * d, ?_⟩
      rw [mul_smul, ← he, inv_smul_smul₀ hQ]
    rintro (he|he)
    · exact undo he
    · exact undo (d := -curveWeight P) (by rw [neg_smul, he])

/-- Exact classification for arbitrary families on possibly different
irreducible curves, with no linear-independence hypothesis. -/
theorem curve_family_criterion (sc : SC) {ι : Type} {z : ι → ℂ}
    (P : ι → Qbar[X][Y]) (hi : ∀ i, Irreducible (P i))
    (hpx : ∀ i, (Bivariate.swap (P i)).natDegree ≠ 0) (hpy : ∀ i, (P i).natDegree ≠ 0)
    (hp : ∀ i, (P i).aevalAeval (z i) (Complex.exp (z i)) = 0) :
    AlgebraicIndependent L z ↔
      (∀ i, z i ≠ 0) ∧ Function.Injective (fun i ↦ curveInvariant (P i) (z i)) := by
  rw [paired_iff_separated sc (fun i ↦ paired_of_curve (P i) (hi i) (hpy i) (hpx i) (hp i))]
  apply and_congr_right
  intro hz
  have h i j := curve_proportional_iff sc (hz j) (hz i) (P j) (P i) (hi j) (hi i)
    (hpx j) (hpy j) (hpx i) (hpy i) (hp j) (hp i)
  constructor
  · intro hs i j he
    obtain ⟨c, hc⟩ := (h i j).mpr he
    exact hs i j c hc
  · intro hs i j c hc
    exact hs ((h i j).mp ⟨c, hc⟩)

end ExactResults.LiouvillianCurveDegree
end
