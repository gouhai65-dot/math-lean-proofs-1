module

public import ExactResults.EllipseAlgebra

/-!
# Dimension loss under diagonal column rescaling

All fields and index sets are arbitrary. An application over an ultraproduct
of values on a sequence uses the same theorem as one over a function field.
Analytic genericity is a separate input. The independence hypothesis is on
three entries per rescaled matrix and one per rescaled exponential.
-/

@[expose] public section
noncomputable section
namespace ExactResults.BesselRank
open Set AlgebraicIndependent
open ExactResults.EllipseAlgebra (coordinate_alg coefficient_alg independent_of_recovery)

variable {F E I J K L : Type*} [Field F] [Field E] [Algebra F E]

/-- The independent coordinates of a tuple cannot outnumber its parameters,
even if their recovery requires extracting algebraic elements. -/
theorem parameter_bound [Finite I] [Finite J] {x : I → E} {y : J → E}
    (hx : AlgebraicIndependent F x)
    (h : ∀ i, IsAlgebraic (Algebra.adjoin F (range y)) (x i)) :
    Nat.card I ≤ Nat.card J := by
  have hi : (matroid F E).Indep (range x) := matroid_indep_iff.mpr hx.to_subtype_range
  obtain ⟨B, hb⟩ := (matroid F E).exists_isBasis (range y) (by simp)
  have hc : range x ⊆ (matroid F E).closure (range y) := by
    rw [matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact h i
  have hf := (finite_range y).subset hb.subset
  have hle : Nat.card (range x) ≤ Nat.card B :=
    Cardinal.toNat_le_toNat (hi.cardinalMk_le_isBasis hb.isBasis_closure_right hc)
      (Cardinal.mk_lt_aleph0_iff.mpr hf)
  rw [Nat.card_range_of_injective hx.injective] at hle
  have ht : Nat.card B ≤ Nat.card (range y) := ncard_le_ncard hb.subset (finite_range y)
  exact hle.trans (ht.trans (Nat.card_le_card_of_surjective _ rangeFactorization_surjective))

/-- Extending the parameter set preserves algebraicity. -/
theorem enlarge {s t : Set E} {z : E} (h : s ⊆ t)
    (hz : IsAlgebraic (Algebra.adjoin F s) z) : IsAlgebraic (Algebra.adjoin F t) z :=
  hz.adjoin_of_forall_isAlgebraic fun _ hx ↦ (hx.2 (h hx.1)).elim

/-- Integer weights of the phase torus. -/
def character [Fintype J] (e : J → E) (a : J → ℤ) : E := ∏ j, e j ^ a j

theorem character_alg [Fintype J] (F : Type*) [Field F] [Algebra F E]
    (e : J → E) (a : J → ℤ) :
    IsAlgebraic (Algebra.adjoin F (range e)) (character e a) := by
  classical
  let R := Algebra.adjoin F (range e)
  have hp (j : J) : IsAlgebraic R (e j ^ a j) := by
    have h : IsAlgebraic R (e j) := coordinate_alg F e j
    cases a j with
    | ofNat n => simpa using h.pow n
    | negSucc n => simpa [zpow_negSucc] using (h.pow (n+1)).inv
  have aux (s : Finset J) : IsAlgebraic R (∏ j ∈ s, e j ^ a j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      simpa using isAlgebraic_algebraMap (A := E) (1 : R)
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk]
      exact (hp k).mul ih
  exact aux Finset.univ

abbrev Block (E : Type*) := Matrix (Fin 2) (Fin 2) E

/-- Entries algebraic over the field of parameters. -/
def DefinedOver (F : Type*) [Field F] [Algebra F E] (s : Set E) (M : Block E) : Prop :=
  ∀ i j, IsAlgebraic (Algebra.adjoin F s) (M i j)

theorem defined_mul {s : Set E} {A B : Block E}
    (ha : DefinedOver F s A) (hb : DefinedOver F s B) : DefinedOver F s (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((ha i 0).mul (hb 0 j)).add ((ha i 1).mul (hb 1 j))

theorem defined_enlarge {s t : Set E} {A : Block E}
    (h : s ⊆ t) (ha : DefinedOver F s A) : DefinedOver F t A :=
  fun i j ↦ enlarge h (ha i j)

/-- Three entries of a determinant-one block, after rescaling its columns
by t and its inverse. No division by an entry of the block occurs here. -/
def triple (M : Block E) (t : E) : Fin 3 → E :=
  ![M 0 0 * t, M 0 1 * t⁻¹, M 1 0 * t]

theorem triple_alg {s : Set E} {M : Block E} {t : E}
    (hm : DefinedOver F s M) (ht : IsAlgebraic (Algebra.adjoin F s) t) (k : Fin 3) :
    IsAlgebraic (Algebra.adjoin F s) (triple M t k) := by
  fin_cases k
  · exact (hm 0 0).mul ht
  · exact (hm 0 1).mul ht.inv
  · exact (hm 1 0).mul ht

/-- A single list of characters acts on matrix columns and torus factors. -/
def shifted [Fintype J] (M C : I → Block E) (u : L → E) (e : J → E)
    (a : I → J → ℤ) (b : L → J → ℤ) : (I × Fin 3) ⊕ L → E :=
  Sum.elim (fun p ↦ triple (M p.1 * C p.1) (character e (a p.1)) p.2)
    (fun l ↦ u l * character e (b l))

/-- If a diagonal action makes the tuple generic, each independent phase
can account for at most one missing dimension. No independence is required
of the parameters, the phase values or the original tuple. -/
theorem rank_obstruction [Finite I] [Finite K] [Finite L] [Fintype J]
    {M C : I → Block E} {u : L → E} {e : J → E} {a : I → J → ℤ} {b : L → J → ℤ}
    {y : K → E}
    (hgen : AlgebraicIndependent F (shifted M C u e a b))
    (hm : ∀ i, DefinedOver F (range y) (M i))
    (hc : ∀ i, DefinedOver F (range y) (C i))
    (hu : ∀ l, IsAlgebraic (Algebra.adjoin F (range y)) (u l)) :
    Nat.card I * 3 + Nat.card L ≤ Nat.card K + Nat.card J := by
  let z : K ⊕ J → E := Sum.elim y e
  have hy : range y ⊆ range z := by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩
  have he : range e ⊆ range z := by rintro _ ⟨j, rfl⟩; exact ⟨.inr j, rfl⟩
  have h : ∀ p, IsAlgebraic (Algebra.adjoin F (range z)) (shifted M C u e a b p) := by
    rintro (⟨i, k⟩ | l)
    · exact triple_alg (defined_enlarge hy (defined_mul (hm i) (hc i)))
        (enlarge he (character_alg F e (a i))) k
    · exact (enlarge hy (hu l)).mul (enlarge he (character_alg F e (b l)))
  simpa only [Nat.card_sum, Nat.card_prod, Nat.card_fin] using parameter_bound hgen h

/-- In source and target frames adapted to the prescribed projective lines,
the hit condition is the vanishing of the lower left entry. -/
def Stabilizes (H : Block E) : Prop :=
  H 1 0 = 0 ∧ H 0 0 * H 1 1 - H 0 1 * H 1 0 = 1

theorem two_parameters {s : Set E} {H : Block E} (hh : Stabilizes H)
    (h : ∀ k, IsAlgebraic (Algebra.adjoin F s) (H 0 k)) : DefinedOver F s H := by
  have hmul := hh.2
  rw [hh.1, mul_zero, sub_zero] at hmul
  have hInv : H 1 1 = (H 0 0)⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
  intro i j
  fin_cases i
  · exact h j
  · fin_cases j
    · change IsAlgebraic _ (H 1 0)
      rw [hh.1]
      simpa using isAlgebraic_algebraMap (A := E) (0 : Algebra.adjoin F s)
    · change IsAlgebraic _ (H 1 1)
      rw [hInv]
      exact (h 0).inv

/-- Each projective hit uses two parameters, even if a prescribed line
is the point at infinity. Algebraic choices of frames are allowed. -/
theorem simultaneous_rank [Finite I] [Fintype J]
    {W V H C : I → Block E} {e : J → E} {a : I → J → ℤ}
    (hgen : AlgebraicIndependent F (fun p : I × Fin 3 ↦
      triple (W p.1 * H p.1 * V p.1 * C p.1) (character e (a p.1)) p.2))
    (hw : ∀ i, DefinedOver F ∅ (W i)) (hv : ∀ i, DefinedOver F ∅ (V i))
    (hc : ∀ i, DefinedOver F ∅ (C i)) (hh : ∀ i, Stabilizes (H i)) :
    Nat.card I ≤ Nat.card J := by
  let y : (I × Fin 2) ⊕ J → E := Sum.elim (fun p ↦ H p.1 0 p.2) e
  have he : range e ⊆ range y := by rintro _ ⟨j, rfl⟩; exact ⟨.inr j, rfl⟩
  have ha : ∀ i, DefinedOver F (range y) (H i) := fun i ↦
    two_parameters (hh i) fun k ↦ coordinate_alg F y (.inl (i, k))
  have h : ∀ p : I × Fin 3, IsAlgebraic (Algebra.adjoin F (range y))
      (triple (W p.1 * H p.1 * V p.1 * C p.1) (character e (a p.1)) p.2) := by
    rintro ⟨i, k⟩
    exact triple_alg (defined_mul (defined_mul
      (defined_mul (defined_enlarge (empty_subset _) (hw i)) (ha i))
      (defined_enlarge (empty_subset _) (hv i))) (defined_enlarge (empty_subset _) (hc i)))
      (enlarge he (character_alg F e (a i))) k
  have hle := parameter_bound hgen (y := y) h
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin] at hle
  omega

/-- The numerical tuple contains initial data, abscissae and all entries
of the observed blocks. The frame matrices are *not* included in it. -/
def observations (u : J → E) (x : I → E) (M : I → Block E) : Set E :=
  range (Sum.elim u x) ∪ range (fun p : I × Fin 2 × Fin 2 ↦ M p.1 p.2.1 p.2.2)

/-- A numerical lower bound, expressed by an independent family in the
algebraic closure of the observations, implies independence of the auxiliary
parameters together with the abscissae. The two free entries in every
adapted triangular block are independent over these as well. -/
theorem numerical_transfer [Finite I] [Finite J]
    {u : J → E} {x : I → E} {W V H : I → Block E}
    {y : (J ⊕ I) ⊕ (I × Fin 2) → E}
    (hy : AlgebraicIndependent F y)
    (hlower : ∀ k, IsAlgebraic (Algebra.adjoin F
      (observations u x (fun i ↦ W i * H i * V i))) (y k))
    (hw : ∀ i, DefinedOver F (range (Sum.elim u x)) (W i))
    (hv : ∀ i, DefinedOver F (range (Sum.elim u x)) (V i))
    (hh : ∀ i, Stabilizes (H i)) :
    AlgebraicIndependent F (Sum.elim (Sum.elim u x) (fun p : I × Fin 2 ↦ H p.1 0 p.2)) := by
  let z := Sum.elim (Sum.elim u x) (fun p : I × Fin 2 ↦ H p.1 0 p.2)
  have he : range (Sum.elim u x) ⊆ range z := by
    rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩
  have ht (i : I) : DefinedOver F (range z) (H i) :=
    two_parameters (hh i) fun k ↦ coordinate_alg F z (.inr (i, k))
  apply independent_of_recovery hy
  intro k
  refine (hlower k).adjoin_of_forall_isAlgebraic ?_
  rintro t ⟨ht', hn⟩
  rcases ht' with h | ⟨⟨i, a, b⟩, rfl⟩
  · exact (hn (he h)).elim
  · exact defined_mul (defined_mul (defined_enlarge he (hw i)) (ht i))
      (defined_enlarge he (hv i)) a b

/-- Projection to the special abscissae. The numerical lower bound is
explicit and is not proved for Bessel values by this field argument. -/
theorem independent_abscissae [Finite I] [Finite J]
    {u : J → E} {x : I → E} {W V H : I → Block E}
    {y : (J ⊕ I) ⊕ (I × Fin 2) → E}
    (hy : AlgebraicIndependent F y)
    (hlower : ∀ k, IsAlgebraic (Algebra.adjoin F
      (observations u x (fun i ↦ W i * H i * V i))) (y k))
    (hw : ∀ i, DefinedOver F (range (Sum.elim u x)) (W i))
    (hv : ∀ i, DefinedOver F (range (Sum.elim u x)) (V i))
    (hh : ∀ i, Stabilizes (H i)) : AlgebraicIndependent F x := by
  exact (numerical_transfer hy hlower hw hv hh).comp
    (fun i : I ↦ Sum.inl (Sum.inr i)) (by intro i j h; simpa using h)

end ExactResults.BesselRank
