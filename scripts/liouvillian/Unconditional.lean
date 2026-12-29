module

public import Schanuel
public import OAI.NumberTheory.Transcendence.Schanuel

/-! Closed applications of the independently imported numerical theorem.
The ordinary 4.37 library has no dependency on this 4.34 replay module. -/

public section
noncomputable section
namespace VerifiedComplex

open Liouvillian Set Algebra Cardinal
open scoped Polynomial.Bivariate

theorem numerical : Liouvillian.SC :=
  OAI.NumberTheory.Transcendence.schanuel

variable {ι κ : Type} {z : ι → ℂ} {v : κ → ℂ}

theorem rational_transfer (hz : LinearIndependent ℚ z)
    (R : ι → RatFunc Qbar) (hn : ∀ i, ¬ ∃ c : Qbar, R i = RatFunc.C c)
    (he : ∀ i, Complex.exp (z i) = RatFunc.eval (algebraMap Qbar ℂ) (z i) (R i)) :
    AlgebraicIndependent L z :=
  Liouvillian.rational_transfer numerical hz R hn he

theorem paired_transfer (hz : LinearIndependent ℚ z) (hp : ∀ i, Paired (z i)) :
    AlgebraicIndependent L z :=
  Liouvillian.paired_transfer numerical hz hp

theorem paired_relative (hp : ∀ i, Paired (z i)) (hv : ∀ j, Paired (v j))
    (hz : LinearIndependent ℚ z)
    (hd : Disjoint (Submodule.span ℚ (range z)) (Submodule.span ℚ (range v))) :
    AlgebraicIndependent (liouvillianClosure (range v)) z :=
  Liouvillian.paired_relative_of_disjoint numerical hp hv hz hd

theorem paired_rank (hp : ∀ i, Paired (z i)) :
    trdeg L (IntermediateField.adjoin L (range z)) = Module.rank ℚ (Submodule.span ℚ (range z)) :=
  Liouvillian.paired_rank numerical hp

theorem paired_relations (hp : ∀ i, Paired (z i)) :
    relationIdeal L z = Ideal.span
      ((relationIdeal L z : Set (MvPolynomial ι L)) ∩
        (rationalForms L ι : Set (MvPolynomial ι L))) :=
  Liouvillian.paired_relations numerical hp

theorem curves_iff_independent (P : ι → Qbar[X][Y])
    (hi : ∀ i, Irreducible (P i)) (hy : ∀ i, (P i).natDegree ≠ 0)
    (hx : ∀ i, (Polynomial.Bivariate.swap (P i)).natDegree ≠ 0)
    (he : ∀ i, Polynomial.aevalAeval (z i) (Complex.exp (z i)) (P i) = 0) :
    LinearIndependent ℚ z ↔ AlgebraicIndependent L z :=
  Liouvillian.curves_iff_independent numerical P hi hy hx he

theorem curve_family_criterion (P : ι → Qbar[X][Y])
    (hi : ∀ i, Irreducible (P i))
    (hpx : ∀ i, (Polynomial.Bivariate.swap (P i)).natDegree ≠ 0)
    (hpy : ∀ i, (P i).natDegree ≠ 0)
    (hp : ∀ i, Polynomial.aevalAeval (z i) (Complex.exp (z i)) (P i) = 0) :
    AlgebraicIndependent L z ↔
      (∀ i, z i ≠ 0) ∧ Function.Injective (fun i ↦ curveInvariant (P i) (z i)) :=
  Liouvillian.curve_family_criterion numerical P hi hpx hpy hp

theorem tangent_relative (x : ι → ℝ) (y : κ → ℝ)
    (hinj : Function.Injective (Sum.elim x y))
    (hp : ∀ i, 0 < x i) (ht : ∀ i, Real.tan (x i) = x i)
    (hq : ∀ i, 0 < y i) (hu : ∀ i, Real.tan (y i) = y i) :
    AlgebraicIndependent (liouvillianClosure (range (fun i ↦ (y i : ℂ)))) (fun i ↦ (x i : ℂ)) :=
  Liouvillian.tangent_relative numerical x y hinj hp ht hq hu

theorem tangent_all :
    AlgebraicIndependent L (fun n ↦ (tangentRoot n : ℂ)) :=
  Liouvillian.tangent_all numerical

theorem tangent_all_trdeg :
    trdeg L (IntermediateField.adjoin L (range (fun n ↦ (tangentRoot n : ℂ)))) = ℵ₀ :=
  Liouvillian.tangent_all_trdeg numerical

theorem tangent_excluded (k : ℕ) :
    (tangentRoot k : ℂ) ∉ liouvillianClosure
      (range (fun j : {n : ℕ // n ≠ k} ↦ (tangentRoot j : ℂ))) :=
  Liouvillian.tangent_excluded numerical k

theorem power_over_all_other_values {x : ι → ℂ} (hx : ∀ i, x i ∈ allPowerValues)
    (hn : ∀ i, ¬ ∃ q : ℚ, x i = q) (hinj : Function.Injective x) :
    AlgebraicIndependent (liouvillianClosure (allPairedPoints ∪ (allPowerValues \ range x))) x :=
  Liouvillian.power_over_all_other_values numerical hx hn hinj

theorem paired_over_all_power_values (hz : LinearIndependent ℚ z) (hp : ∀ j, Paired (z j)) :
    AlgebraicIndependent (liouvillianClosure allPowerValues) z :=
  Liouvillian.paired_over_all_power_values numerical hz hp

theorem field_threshold {b m : ℕ} {r : List ℕ} (hne : r ≠ []) (hp : ∀ i ∈ r, 0 < i)
    (hr : ∀ i ∈ r, i ≤ b) (hm : m < minSupport b r) :
    scheduleField r ⊓ scheduleField [m] ≤ familyField (avoiding b r) :=
  Liouvillian.field_threshold numerical hne hp hr hm

theorem one_round_lower {b m : ℕ} {r : List ℕ} {a : ℂ}
    (hne : r ≠ []) (hp : ∀ i ∈ r, 0 < i)
    (hr : ∀ i ∈ r, i ≤ b) (h : detects b r a) (ha : a ∈ scheduleField [m]) :
    minSupport b r ≤ m :=
  Liouvillian.one_round_lower numerical hne hp hr h ha

theorem lower_set_representation :
    Nonempty (Domain numerical ≃o LowerSet (Node numerical)) :=
  ⟨domainOrderIso numerical⟩

theorem round_all_costs {D E : Domain numerical} {i : ℕ} :
    E ≤ nextDomain D i ↔
      ∀ Z : Domain numerical, IsNode Z → Z ≤ E → ∀ U, LeastGraph Z U → graphCost D U ≤ i :=
  Liouvillian.round_all_costs

theorem strong_iff_covered {K : CField} (h : K ≤ balancedField) (hc : Closed K)
    (he : ExpLogClosed K) : Strong K ↔ Covered K :=
  Liouvillian.strong_iff_covered numerical h hc he

theorem simple_field_cost {U : Directions} (h : Liouvillian.SimpleGraph U) {z : ℂ}
    (hz : z ∈ graphOf U) (hk : z ∉ Qbar) (X : Domain numerical) (r : ℕ) :
    z ∈ (boundedDomain X r).val ↔ z ∈ X.val ∨ dimQ U ≤ r :=
  Liouvillian.simple_field_cost h hz hk X r

theorem simple_family_inter (S T : Set Directions) :
    simpleFamily numerical S ⊓ simpleFamily numerical T = simpleFamily numerical (S ∩ T) :=
  Liouvillian.simple_family_inter numerical S T

theorem simple_joint_bounded {S T : Set Directions} {r : ℕ} {X : Domain numerical}
    (hs : S.Finite) (h : ∀ U ∈ S, Liouvillian.SimpleGraph U)
    (hr : ∀ U ∈ S, r < dimQ U) (hd : Disjoint S T)
    (hn : ∀ U ∈ S, ∀ k : Liouvillian.SimpleGraph U, ¬ generated numerical k.1 ≤ X) :
    PreservesRank (graphOf (sSup S)) (boundedDomain (X ⊔ simpleFamily numerical T) r).val :=
  Liouvillian.simple_joint_bounded hs h hr hd hn

theorem observed_rank {U S : Directions} (h : AdditiveGraph U) (hs : S ≤ U)
    (X : Domain numerical) :
    relativeRank X.val (S : Set ℂ) + Module.rank ℚ (traceIn S X.val) = Module.rank ℚ S :=
  Liouvillian.observed_rank h hs X

theorem readings_add (X : Domain numerical) (s : Finset Reading)
    (hc : ∀ a ∈ s, contributes X a)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a.source = b.source → a = b) :
    relativeRank X.val (s.sup Reading.values) =
      ∑ a ∈ s, relativeRank (graphOf a.prior) a.values :=
  Liouvillian.readings_add X s hc hd

theorem serial_exact (X E : Domain numerical) (r : ℕ) :
    E ≤ boundedDomain X r ↔ passesBudget X E r :=
  Liouvillian.serial_exact X E r

theorem serial_finite {E : Domain numerical} (hy : PrincipalDomain E)
    (X : Domain numerical) (r : ℕ) :
    E ≤ boundedDomain X r ↔ E ≤ execute X (List.replicate (supportDim E) r) :=
  Liouvillian.serial_finite hy X r

variable {U V : Directions} (T : RowTable U ι) [Finite ι] {A B : Set ι}

theorem row_saturation (hv : V ≤ U) (hb : Balanced V) :
    saturate U V = rowWindow T (rowPast T V) :=
  Liouvillian.row_saturation T numerical hv hb

theorem row_domain_order :
    Nonempty ({A : Set ι // RowIdeal T A} ≃o
      Set.Iic (generated numerical (table_additive T numerical).1)) :=
  Liouvillian.row_domain_order T numerical

theorem row_source_least (hA : RowIdeal T A) :
    LeastGraph (rowDomain T numerical A) (rowSource T A) :=
  Liouvillian.row_source_least T numerical hA

theorem row_observed_rank (hB : RowIdeal T B) (hv : V ≤ U) :
    relativeRank (rowDomain T numerical B).val (V : Set ℂ) +
      Module.rank ℚ (V ⊓ rowWindow T B : Directions) = Module.rank ℚ V :=
  Liouvillian.row_observed_rank T numerical hB hv

theorem row_parallel (hA : RowIdeal T A) (hB : RowIdeal T B) (r : ℕ) :
    rowDomain T numerical A ≤ nextDomain (rowDomain T numerical B) r ↔
      ∀ i ∈ A, rowPrice T B (rowBelow T i) ≤ r :=
  Liouvillian.row_parallel T numerical hA hB r

theorem row_system_matrix (L : ι → ℂ →ₗ[ℚ] ℚ) (hc : ∀ i, T.cut i = (L i).ker)
    (hA : RowIdeal T A) (hB : RowIdeal T B) (r : ℕ) :
    oneSystem (rowDomain T numerical B) (rowDomain T numerical A) r ↔
      rowMatrixRank T L (rowIncoming T A) (rowOutgoing T B) ≤ r :=
  Liouvillian.row_system_matrix T L hc numerical hA hB r

theorem row_serial_matrix (L : ι → ℂ →ₗ[ℚ] ℚ) (hc : ∀ i, T.cut i = (L i).ker)
    (hA : RowIdeal T A) (hB : RowIdeal T B) (r : ℕ) :
    rowDomain T numerical A ≤ boundedDomain (rowDomain T numerical B) r ↔
      ∀ i ∈ A, i ∉ B → rowMatrixRank T L (rowComponent T i) (rowComponent T i) ≤ r :=
  Liouvillian.row_serial_matrix T L hc numerical hA hB r

end VerifiedComplex
