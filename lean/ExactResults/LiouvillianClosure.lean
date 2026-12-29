module

public import ExactResults.LiouvillianBasic

/-! # Relative algebraic closure in the ambient complex field -/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianClosure
open ExactResults.LiouvillianBasic
open Set Cardinal Algebra

/-- Closed under algebraic extensions inside the ambient complex numbers. -/
def Closed (K : CField) : Prop := ∀ ⦃x : ℂ⦄, IsAlgebraic K x → x ∈ K

def acl (K : CField) : CField := (algebraicClosure K ℂ).restrictScalars ℚ

/-- The algebraic closure of K(S) inside ℂ. -/
def hull (K : CField) (s : Set ℂ) : CField :=
  (algebraicClosure (IntermediateField.adjoin K s) ℂ).restrictScalars ℚ

abbrev Qbar := algebraicClosure ℚ ℂ

variable {K F : CField} {s t : Set ℂ} {a : ℂ}

theorem alg_of_mem {k : Type} [Field k] [Algebra k ℂ] {B : IntermediateField k ℂ}
    (ha : a ∈ B) : IsAlgebraic B a :=
  isAlgebraic_algebraMap (A := ℂ) (⟨_, ha⟩ : B)

theorem mem_acl : a ∈ acl K ↔ IsAlgebraic K a :=
  mem_algebraicClosure_iff

theorem mem_hull : a ∈ hull K s ↔ IsAlgebraic (IntermediateField.adjoin K s) a :=
  mem_algebraicClosure_iff

theorem base_le_hull (K : CField) (s : Set ℂ) : K ≤ hull K s :=
  fun _ hx ↦ mem_hull.mpr ((alg_of_mem hx).tower_top _)

theorem subset_hull (K : CField) (s : Set ℂ) : s ⊆ hull K s :=
  fun _ hx ↦ mem_hull.mpr (alg_of_mem (IntermediateField.subset_adjoin K s hx))

theorem closed_hull (K : CField) (s : Set ℂ) : Closed (hull K s) := by
  intro x hx
  change IsAlgebraic (algebraicClosure (IntermediateField.adjoin K s) ℂ) x at hx
  exact mem_hull.mpr (hx.restrictScalars _)

theorem closed_acl (K : CField) : Closed (acl K) := by
  intro x hx
  change IsAlgebraic (algebraicClosure K ℂ) x at hx
  exact mem_acl.mpr (hx.restrictScalars _)

theorem closed_Qbar : Closed Qbar :=
  fun _ hx ↦ mem_algebraicClosure_iff.mpr (hx.restrictScalars ℚ)

/-- Change a scalar field by inclusion, without assuming a global
type-class instance for the inclusion. -/
theorem alg_mono {k l : Type} [Field k] [Field l] [Algebra k ℂ] [Algebra l ℂ]
    {A : IntermediateField k ℂ} {B : IntermediateField l ℂ}
    (h : (A : Set ℂ) ⊆ B) (ha : IsAlgebraic A a) : IsAlgebraic B a := by
  let f : A →+* B := A.subtype.codRestrict B.toSubring fun x ↦ h x.2
  let : Algebra A B := f.toAlgebra
  have : IsScalarTower A B ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ha.tower_top _

theorem hull_le (hF : Closed F) (hle : K ≤ F) (hs : s ⊆ F) : hull K s ≤ F := by
  intro x hx
  apply hF
  exact alg_mono (A := IntermediateField.adjoin K s) (B := F)
    (IntermediateField.adjoin_le_subfield K s (K := F.toSubfield)
      (range_subset_iff.mpr fun a ↦ hle a.2) hs) (mem_hull.mp hx)

theorem hull_mono (h : K ≤ F) (hst : s ⊆ t) : hull K s ≤ hull F t :=
  hull_le (closed_hull ..) (h.trans (base_le_hull ..)) (hst.trans (subset_hull ..))

theorem qbar_le (h : Closed K) : Qbar ≤ K :=
  fun _ hx ↦ h ((mem_algebraicClosure_iff.mp hx).tower_top _)

theorem hull_trdeg (K : CField) (s : Set ℂ) :
    trdeg ℚ (hull K s) = trdeg ℚ K + trdeg K (IntermediateField.adjoin K s) := by
  rw [trdeg_add_eq]
  exact trdeg_acl (IntermediateField.adjoin K s)

/-- Each strict step has transcendence degree one over the preceding level. -/
theorem strict_trdeg (h : Closed K) (ha : a ∉ K) :
    trdeg K (algebraicClosure (IntermediateField.adjoin K {a}) ℂ) = 1 := by
  rw [← trdeg_add_eq K (IntermediateField.adjoin K {a}), trdeg_eq_zero
    (R := IntermediateField.adjoin K {a}), add_zero]
  have hi : AlgebraicIndependent K ![a] :=
    algebraicIndependent_iff_transcendental.mpr (fun hx ↦ ha (h hx))
  have hr : range ![a] = {a} := by ext x; simp
  exact (congrArg (fun s : Set ℂ ↦ trdeg K (IntermediateField.adjoin K s)) hr.symm).trans
    ((trdeg_generated hi).trans (by simp))

theorem strict_trdeg_abs (h : Closed K) (ha : a ∉ K) :
    trdeg ℚ (hull K {a}) = trdeg ℚ K + 1 := by
  rw [← strict_trdeg h ha, trdeg_add_eq]
  rfl

end ExactResults.LiouvillianClosure
