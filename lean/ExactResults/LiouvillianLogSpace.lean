module

public import ExactResults.LiouvillianClosure

/-!
# Rational spans and logarithms

The full inverse image of a relatively algebraically closed field under exp is
a rational vector space. This avoids any choice of principal logarithms.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure

open Set Submodule

abbrev space (K : CField) : Submodule ℚ ℂ := K.toSubalgebra.toSubmodule

variable {K : CField} {ι : Type*} {z : ι → ℂ} {x : ℂ}

theorem exp_rat_mem (h : Closed K) (hx : Complex.exp x ∈ K) (q : ℚ) :
    Complex.exp (q • x) ∈ K := by
  apply h
  apply IsAlgebraic.of_pow q.den_pos
  rw [← Complex.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
    ← mul_smul, q.den_mul_eq_num, Int.cast_smul_eq_zsmul, zsmul_eq_mul, Complex.exp_intCast_mul]
  exact alg_of_mem (zpow_mem hx _)

def logSpace (K : CField) (h : Closed K) : Submodule ℚ ℂ where
  carrier := {x | Complex.exp x ∈ K}
  zero_mem' := by change Complex.exp 0 ∈ K; rw [Complex.exp_zero]; exact K.one_mem
  add_mem' := by
    intro x y hx hy
    change Complex.exp (x + y) ∈ K
    rw [Complex.exp_add]
    exact K.mul_mem hx hy
  smul_mem' := fun q _ hx ↦ exp_rat_mem h hx q

/-- Detection of a nonzero coefficient by dropping one coordinate. -/
theorem span_zero_test [Finite ι] (hx : x ∈ span ℚ (range z))
    (test : ∀ i, ∃ W : Submodule ℚ ℂ,
      x ∈ W ∧ (∀ j, j ≠ i → z j ∈ W) ∧ z i ∉ W) : x = 0 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).mp hx
  have hz : ∀ i, c i = 0 := by
    intro i
    by_contra hne
    obtain ⟨W, hw, hrest, hnot⟩ := test i
    apply hnot
    apply (W.smul_mem_iff hne).mp
    have hs : ∑ j ∈ Finset.univ.erase i, c j • z j ∈ W :=
      W.sum_mem fun j hj ↦ W.smul_mem _ (hrest j (Finset.mem_erase.mp hj).1)
    have he := (Finset.sum_erase_add Finset.univ (fun j ↦ c j • z j)
      (Finset.mem_univ i)).trans hc
    exact (show c i • z i = x - ∑ j ∈ Finset.univ.erase i, c j • z j from
      eq_sub_of_add_eq' he) ▸ W.sub_mem hw hs
  rw [← hc]
  simp only [hz, zero_smul, Finset.sum_const_zero]

theorem outside_deleted_hull (h : AlgebraicIndependent K z) (i : ι) :
    z i ∉ hull K (z '' {i}ᶜ) :=
  fun hi ↦ (h.transcendental_adjoin (s := {i}ᶜ) (i := i) (by simp))
    (IntermediateField.isAlgebraic_adjoin_iff.mp (mem_hull.mp hi))

theorem span_mem_eq_zero [Finite ι] (h : AlgebraicIndependent K z)
    (hx : x ∈ span ℚ (range z)) (hm : x ∈ K) : x = 0 := by
  apply span_zero_test hx
  intro i
  exact ⟨space (hull K (z '' {i}ᶜ)), base_le_hull _ _ hm,
    fun j hj ↦ subset_hull _ _ ⟨j, hj, rfl⟩, outside_deleted_hull h i⟩

/-- Multiplicative independence modulo K, including all rational exponents
evaluated as exp of the corresponding linear combination. -/
theorem exp_span_eq_zero [Finite ι] (h : AlgebraicIndependent K (Complex.exp ∘ z))
    (hx : x ∈ span ℚ (range z)) (hm : Complex.exp x ∈ K) : x = 0 := by
  apply span_zero_test hx
  intro i
  exact ⟨logSpace (hull K ((Complex.exp ∘ z) '' {i}ᶜ)) (closed_hull ..),
    base_le_hull _ _ hm, fun j hj ↦ subset_hull _ _ ⟨j, hj, rfl⟩, outside_deleted_hull h i⟩

end ExactResults.LiouvillianLogSpace
