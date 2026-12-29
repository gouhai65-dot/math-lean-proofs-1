module

public import ExactResults.LiouvillianTangentRoots
public import ExactResults.LiouvillianRational
public import ExactResults.LiouvillianRelations

/-!
# Rank, relations and exclusion from the closure of the other roots
-/

public section
noncomputable section
namespace ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianTangent
open ExactResults.LiouvillianTangentAnalytic
open ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Set Algebra
open scoped Polynomial.Bivariate

variable {ι κ : Type} {z : ι → ℂ} {v : κ → ℂ} {x : ℂ}

/-- Lemma 2 for varying nonconstant rational functions. -/
theorem rational_transfer (sc : SC) (hz : LinearIndependent ℚ z)
    (R : ι → RatFunc Qbar) (hn : ∀ i, ¬ ∃ c : Qbar, R i = RatFunc.C c)
    (he : ∀ i, Complex.exp (z i) = RatFunc.eval (algebraMap Qbar ℂ) (z i) (R i)) :
    AlgebraicIndependent L z :=
  paired_transfer sc hz fun i ↦ paired_of_ratFunc _ (hn i) (he i)

/-- Independence equivalence for mixed irreducible curves. -/
theorem curves_iff_independent (sc : SC) (P : ι → Qbar[X][Y])
    (hi : ∀ i, Irreducible (P i)) (hy : ∀ i, (P i).natDegree ≠ 0)
    (hx : ∀ i, (Polynomial.Bivariate.swap (P i)).natDegree ≠ 0)
    (he : ∀ i, Polynomial.aevalAeval (z i) (Complex.exp (z i)) (P i) = 0) :
    LinearIndependent ℚ z ↔ AlgebraicIndependent L z :=
  paired_iff_independent sc fun i ↦ paired_of_curve _ (hi i) (hy i) (hx i) (he i)

theorem paired_rank (sc : SC) (hp : ∀ i, Paired (z i)) :
    trdeg L (IntermediateField.adjoin L (range z)) = Module.rank ℚ (Submodule.span ℚ (range z)) :=
  trdeg_eq_rank_of_independent L z fun _ f h ↦ paired_transfer sc h (fun i ↦ hp (f i))

theorem paired_relations (sc : SC) (hp : ∀ i, Paired (z i)) :
    relationIdeal L z = Ideal.span
      ((relationIdeal L z : Set (MvPolynomial ι L)) ∩
        (rationalForms L ι : Set (MvPolynomial ι L))) :=
  relations_eq_span_of_independent L z fun _ f h ↦ paired_transfer sc h (fun i ↦ hp (f i))

theorem paired_algebraic_iff (sc : SC) (hp : ∀ i, Paired (z i)) (s : Set ι) (i : ι) :
    IsAlgebraic (IntermediateField.adjoin L (z '' s)) (z i) ↔
    z i ∈ Submodule.span ℚ (z '' s) :=
  algebraic_iff_mem_span_of_independent L z
    (fun _ f h ↦ paired_transfer sc h (fun j ↦ hp (f j))) s i

theorem span_le_closure (s : Set ℂ) :
    Submodule.span ℚ s ≤ space (liouvillianClosure s) :=
  Submodule.span_le.mpr (seed_le s)

theorem closure_of_span_le {s t : Set ℂ}
    (h : Submodule.span ℚ s ≤ Submodule.span ℚ t) :
    liouvillianClosure s ≤ liouvillianClosure t :=
  closure_minimal (closed_closure t) (expLogClosed_closure t)
    fun _ hx ↦ span_le_closure t (h (Submodule.subset_span hx))

theorem closure_of_span_eq {s t : Set ℂ}
    (h : Submodule.span ℚ s = Submodule.span ℚ t) :
    liouvillianClosure s = liouvillianClosure t :=
  le_antisymm (closure_of_span_le h.le) (closure_of_span_le h.ge)

/-- The parameter family can have arbitrary rational dependences. -/
theorem paired_relative_of_disjoint (sc : SC) (hp : ∀ i, Paired (z i))
    (hv : ∀ j, Paired (v j)) (hz : LinearIndependent ℚ z)
    (hd : Disjoint (Submodule.span ℚ (range z)) (Submodule.span ℚ (range v))) :
    AlgebraicIndependent (liouvillianClosure (range v)) z := by
  obtain ⟨α, f, _, hs, hl⟩ := exists_linearIndependent' ℚ v
  rw [← closure_of_span_eq hs]
  rw [← hs] at hd
  exact relative_transfer sc hp (fun j ↦ hv (f j)) (hz.sum_type hl hd)

/-- On the entire class of paired points, relative Liouvillian closure
cuts out the rational linear span, including the zero point. -/
theorem paired_closure_iff (sc : SC) (hx : Paired x) (hv : ∀ j, Paired (v j)) :
    x ∈ liouvillianClosure (range v) ↔ x ∈ Submodule.span ℚ (range v) := by
  refine ⟨fun hm ↦ ?_, fun hs ↦ span_le_closure _ hs⟩
  by_contra hn
  have hi : LinearIndependent ℚ (fun _ : Unit ↦ x) := by
    rw [linearIndependent_unique_iff]
    change x ≠ 0
    exact fun he ↦ hn (he.symm ▸ Submodule.zero_mem _)
  have hd : Disjoint (Submodule.span ℚ (range (fun _ : Unit ↦ x)))
      (Submodule.span ℚ (range v)) := by
    rw [Set.range_const]
    exact (Submodule.disjoint_span_singleton_of_notMem hn).symm
  exact (paired_relative_of_disjoint sc (fun _ ↦ hx) hv hi hd).transcendental () (alg_of_mem hm)

/-- A single root remains unavailable with all other positive roots supplied. -/
theorem tangent_excluded (sc : SC) (k : ℕ) :
    (tangentRoot k : ℂ) ∉ liouvillianClosure
      (range (fun j : {n : ℕ // n ≠ k} ↦ (tangentRoot j : ℂ))) := by
  let x : Unit → ℝ := fun _ ↦ tangentRoot k
  let y : {n : ℕ // n ≠ k} → ℝ := fun j ↦ tangentRoot j
  have hinj : Function.Injective (Sum.elim x y) := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact (j.2 (strictMono_tangentRoot.injective he.symm)).elim
    · exact (i.2 (strictMono_tangentRoot.injective he)).elim
    · exact congrArg Sum.inr (Subtype.ext (strictMono_tangentRoot.injective he))
  have ht := tangent_relative sc x y hinj (fun _ ↦ tangentRoot_pos _)
    (fun _ ↦ tan_tangentRoot _) (fun _ ↦ tangentRoot_pos _) (fun _ ↦ tan_tangentRoot _)
  exact fun hm ↦ ht.transcendental () (alg_of_mem hm)

end ExactResults.LiouvillianApplications
