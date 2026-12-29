module

public import ExactResults.LiouvillianMain
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Translation of a transcendental coordinate

Over a field of characteristic zero, two transcendental coordinates cannot be
algebraically dependent when one is translated and the other is multiplied by
a fixed nonzero constant under a common field embedding. This argument uses
ordinary field embeddings. They need not preserve exponentiation.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianTranslation
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Polynomial

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- A polynomial eigenvector for translation by one is constant. -/
theorem constant_of_translation [CharZero F] {p : F[X]} {a b : F} (ha : a ≠ 0)
    (he : C a * taylor 1 p = C b * p) : p = C (p.eval 0) := by
  by_cases hp : p = 0
  · simp [hp]
  have hab : a = b := by
    have h := congrArg leadingCoeff he
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
      leadingCoeff_taylor] at h
    exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp) h
  subst b
  have ht : taylor 1 p = p := mul_left_cancel₀ (C_ne_zero.mpr ha) he
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := F))).mono
  rintro _ ⟨n, rfl⟩
  change p.eval (n : F) = (C (p.eval 0)).eval (n : F)
  rw [eval_C]
  induction n with
  | zero => rw [Nat.cast_zero]
  | succ n ih => rw [Nat.cast_succ, ← taylor_eval, ht, ih]

private def shiftRelation (F : Type) [Field F] [Algebra F E]
    (x y : E) (n : ℕ) (p : ℕ → F[X]) : Prop :=
  (∑ i ∈ Finset.range (n + 1), aeval x (p i) * y ^ i) = 0 ∧ p n ≠ 0

private theorem exists_shiftRelation {x y : E}
    (hy : IsAlgebraic (IntermediateField.adjoin F {x}) y) :
    ∃ n p, shiftRelation F x y n p := by
  obtain ⟨P, hP, h⟩ := IntermediateField.isAlgebraic_adjoin_iff.mp hy
  have hc (i : ℕ) : ∃ q : F[X], aeval x q =
      algebraMap (Algebra.adjoin F {x}) E (P.coeff i) := by
    have hi (u : E) (hu : u ∈ Algebra.adjoin F {x}) : ∃ q : F[X], aeval x q = u := by
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hu
      exact hu
    exact hi _ (P.coeff i).property
  choose p hp using hc
  refine ⟨P.natDegree, p, ?_, ?_⟩
  · simp_rw [hp]
    rwa [aeval_def, eval₂_eq_sum_range] at h
  · intro he
    have hd := hp P.natDegree
    rw [he, map_zero, coeff_natDegree] at hd
    exact leadingCoeff_ne_zero.mpr hP (Subtype.ext hd.symm)

private theorem shorter_relation {x y : E} {n : ℕ}
    (h : ∀ m p, shiftRelation F x y m p → n ≤ m)
    (p : ℕ → F[X]) (l : ℕ) (hl : l ≤ n)
    (he : ∑ i ∈ Finset.range l, aeval x (p i) * y ^ i = 0) :
    ∀ i < l, p i = 0 := by
  induction l with
  | zero => simp
  | succ m ih =>
    have hm : p m = 0 := by
      by_contra hn
      exact (Nat.not_le.mpr hl) (h m p ⟨he, hn⟩)
    rw [Finset.sum_range_succ, hm, map_zero, zero_mul, add_zero] at he
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact ih (Nat.le_of_succ_le hl) he i hi
    · exact hm

private theorem shift_degree_drop {p : F[X]} {a : F} (hp : p ≠ 0) (ha : a ≠ 0)
    (hn : C a * taylor 1 p - C a * p ≠ 0) :
    (C a * taylor 1 p - C a * p).natDegree < p.natDegree := by
  rw [← mul_sub] at hn ⊢
  have hne := right_ne_zero_of_mul hn
  have hd := degree_sub_lt_right (degree_taylor p 1) hp (leadingCoeff_taylor 1 p)
  rw [degree_eq_natDegree hne, degree_eq_natDegree hp] at hd
  rw [natDegree_C_mul ha]
  exact WithBot.coe_lt_coe.mp hd

private theorem shift_apply {x y : E} (σ : E →ₐ[F] E) (hx : σ x = x + 1)
    {a : F} (hy : σ y = algebraMap F E a * y) {n : ℕ} {p : ℕ → F[X]}
    (hp : shiftRelation F x y n p) :
    ∑ i ∈ Finset.range (n + 1), aeval x
      (C (a ^ i) * taylor 1 (p i) - C (a ^ n) * p i) * y ^ i = 0 := by
  have hh := congrArg σ hp.1
  rw [map_sum, map_zero] at hh
  calc
    _ = (∑ i ∈ Finset.range (n + 1), σ (aeval x (p i) * y ^ i)) -
        algebraMap F E (a ^ n) * (∑ i ∈ Finset.range (n + 1), aeval x (p i) * y ^ i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_sub, map_mul, aeval_C, map_pow, taylor_apply, aeval_comp, map_add,
        aeval_X, map_one, ← aeval_algHom_apply, hx, hy, mul_pow]
      ring
    _ = 0 := by rw [hh, hp.1, mul_zero, sub_zero]

/-- A translation and a homothety on interalgebraic coordinates force
the multiplicative coordinate to be algebraic over the constant field. -/
theorem algebraic_of_translation [CharZero F] {x y : E} (σ : E →ₐ[F] E) (hx : σ x = x + 1)
    {a : F} (ha : a ≠ 0) (hy : σ y = algebraMap F E a * y)
    (h : IsAlgebraic (IntermediateField.adjoin F {x}) y) : IsAlgebraic F y := by
  classical
  let H := exists_shiftRelation h
  let n := Nat.find H
  have hn : ∀ m p, shiftRelation F x y m p → n ≤ m :=
    fun m p hp ↦ Nat.find_min' H ⟨p, hp⟩
  have H' : ∃ d : ℕ, ∃ p, shiftRelation F x y n p ∧ (p n).natDegree = d := by
    obtain ⟨p, hp⟩ := Nat.find_spec H
    exact ⟨_, p, hp, rfl⟩
  obtain ⟨p, hp, hd⟩ := Nat.find_spec H'
  let q := fun i : ℕ ↦ C (a ^ i) * taylor 1 (p i) - C (a ^ n) * p i
  have hq : ∑ i ∈ Finset.range (n + 1), aeval x (q i) * y ^ i = 0 :=
    shift_apply σ hx hy hp
  have hq0 : q n = 0 := by
    by_contra hne
    have hd' : Nat.find H' ≤ (q n).natDegree :=
      Nat.find_min' H' ⟨q, ⟨hq, hne⟩, rfl⟩
    rw [← hd] at hd'
    exact (Nat.not_le.mpr (shift_degree_drop hp.2 (pow_ne_zero n ha) hne)) hd'
  rw [Finset.sum_range_succ, hq0, map_zero, zero_mul, add_zero] at hq
  have hc (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : p i = C ((p i).eval 0) := by
    have hz : q i = 0 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hi) with hi|rfl
      · exact shorter_relation hn q n le_rfl hq i hi
      · exact hq0
    exact constant_of_translation (pow_ne_zero i ha) (sub_eq_zero.mp hz)
  let r : F[X] := ∑ i ∈ Finset.range (n + 1), C ((p i).eval 0) * X ^ i
  refine ⟨r, ?_, ?_⟩
  · have hnr : r.coeff n = (p n).eval 0 := by
      simp [r]
    intro he
    rw [he, coeff_zero] at hnr
    exact hp.2 ((hc n (by simp)).trans (by rw [← hnr, C_0]))
  · unfold r
    rw [map_sum, ← hp.1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_mul, map_pow, aeval_X, aeval_C, hc i hi, aeval_C, eval_C]

private theorem extend_over_algebraic {R A B : Type} [CommRing R] [IsDomain R]
    [Field A] [Algebra R A] [Module.IsTorsionFree R A] [Algebra.IsAlgebraic R A]
    [Field B] [IsAlgClosed B] (f : R →+* B) (hf : Function.Injective f) :
    ∃ σ : A →+* B, ∀ u, σ (algebraMap R A u) = f u := by
  let := f.toAlgebra
  let : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let σ : A →ₐ[R] B := IsAlgClosed.lift
  exact ⟨σ.toRingHom, σ.commutes⟩

/-- Translate a transcendence basis by one and extend to the ambient field. -/
theorem exists_translation [IsAlgClosed E] {x : E} (hx : Transcendental F x) :
    ∃ σ : E →ₐ[F] E, σ x = x + 1 := by
  have hs : AlgebraicIndepOn F id ({x} : Set E) :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set E))).mpr hx
  obtain ⟨s, hsx, hb⟩ := exists_isTranscendenceBasis_superset hs
  let v : s → E := Subtype.val
  let S := Algebra.adjoin F (Set.range v)
  let : Algebra.IsAlgebraic S E := hb.isAlgebraic
  let e : MvPolynomial s F ≃ₐ[F] S := hb.1.aevalEquiv
  let g : MvPolynomial s F →ₐ[F] MvPolynomial s F :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + 1)
  let g' : MvPolynomial s F →ₐ[F] MvPolynomial s F :=
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i - 1)
  have hg : Function.Injective g := by
    have h : g'.comp g = AlgHom.id F (MvPolynomial s F) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [g, g']
    exact Function.LeftInverse.injective (g := g') (fun p ↦ DFunLike.congr_fun h p)
  let f : S →ₐ[F] E := ((MvPolynomial.aeval v).comp g).comp e.symm.toAlgHom
  have hv : Function.Injective (MvPolynomial.aeval v : MvPolynomial s F →ₐ[F] E) := hb.1
  have hf : Function.Injective f := (hv.comp hg).comp e.symm.injective
  obtain ⟨σ, hσ⟩ := extend_over_algebraic (A := E) f.toRingHom hf
  have hc (c : F) : σ (algebraMap F E c) = algebraMap F E c := by
    exact (hσ (algebraMap F S c)).trans (f.commutes c)
  let τ : E →ₐ[F] E := AlgHom.mk' σ (by
    intro c y
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hc])
  let i : s := ⟨x, hsx (Set.mem_singleton x)⟩
  have hi : algebraMap S E (e (MvPolynomial.X i)) = x := by
    rw [show e = hb.1.aevalEquiv from rfl, hb.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  refine ⟨τ, ?_⟩
  change σ x = x + 1
  calc
    _ = σ (algebraMap S E (e (MvPolynomial.X i))) := congrArg σ hi.symm
    _ = f (e (MvPolynomial.X i)) := hσ _
    _ = x + 1 := by simp [f, g, v, i]

/-- A field embedding pulls a relatively algebraically closed subfield
back to another such subfield. -/
theorem closed_comap {K : CField} (hK : Closed K) (σ : ℂ →ₐ[ℚ] ℂ) :
    Closed (K.comap σ) := by
  rintro z ⟨P, hp, he⟩
  let f : K.comap σ →+* K :=
    (σ.toRingHom.comp (algebraMap (K.comap σ) ℂ)).codRestrict K.toSubring (fun u ↦ u.2)
  have hc : (algebraMap K ℂ).comp f = σ.toRingHom.comp (algebraMap (K.comap σ) ℂ) := rfl
  apply hK
  refine ⟨P.map f, map_ne_zero hp, ?_⟩
  exact (map_aeval_eq_aeval_map hc P z).symm.trans (by rw [he, map_zero])

/-- A singleton algebraic hull has exchange over the base field. -/
theorem exchange_hull {K : CField} (hK : Closed K) {x y : ℂ} (hy : y ∉ K)
    (hyx : y ∈ hull K {x}) : x ∈ hull K {y} := by
  by_contra hn
  have hn' : Transcendental (Algebra.adjoin K {y}) x :=
    fun h ↦ hn (mem_hull.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr h))
  have hi : AlgebraicIndepOn K id ({y} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (⟨y, rfl⟩ : ({y} : Set ℂ))).mpr
      (fun h ↦ hy (hK h))
  have hj : AlgebraicIndepOn K id {x, y} := hi.insert (by rwa [Set.image_id])
  rw [Set.pair_comm] at hj
  have hne : y ∉ ({x} : Set ℂ) := by
    rintro rfl
    exact hn (subset_hull _ _ (Set.mem_singleton _))
  have hh := ((AlgebraicIndepOn.insert_iff hne).mp hj).2
  rw [Set.image_id] at hh
  exact hh (IntermediateField.isAlgebraic_adjoin_iff.mp (mem_hull.mp hyx))

end ExactResults.LiouvillianTranslation
end
