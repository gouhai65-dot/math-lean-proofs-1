module

public import ExactResults.LiouvillianGraphField

/-!
# Relative bases and submodularity of absolute transcendence degree

All fields are concrete subfields of the complex numbers. No algebra structure
for an arbitrary inclusion is installed globally.
-/

public section
noncomputable section
namespace ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Algebra Cardinal Set
open scoped IntermediateField.algebraAdjoinAdjoin

variable {ι κ : Type} {B F H K : CField} {x : ι → ℂ} {u : κ → ℂ}

theorem abs_trdeg_mono (h : B ≤ F) : trdeg ℚ B ≤ trdeg ℚ F :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective

theorem closed_inter (hf : Closed F) (hk : Closed K) : Closed (F ⊓ K) :=
  fun _ ha ↦ ⟨hf (alg_mono (A := F ⊓ K) (B := F) inf_le_left ha),
    hk (alg_mono (A := F ⊓ K) (B := K) inf_le_right ha)⟩

theorem adjoin_rank_bound (B : CField) (x : ι → ℂ) :
    trdeg B (IntermediateField.adjoin B (range x)) ≤ #ι := by
  rw [← trdeg_add_eq B (Algebra.adjoin B (range x)),
    trdeg_eq_zero (R := Algebra.adjoin B (range x)), add_zero]
  let A := Algebra.adjoin B (range x)
  let y : ι → A := fun i ↦ ⟨x i, Algebra.subset_adjoin (mem_range_self i)⟩
  have hrg : range y = ((↑) : A → ℂ) ⁻¹' range x := by
    ext a
    exact ⟨by rintro ⟨i, rfl⟩; exact mem_range_self i,
      by rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin B (range y)) A := by
    rw [hrg, Algebra.adjoin_adjoin_coe_preimage]
    exact ⟨fun a ↦ isAlgebraic_algebraMap (A := A) (⟨a, trivial⟩ : (⊤ : Subalgebra B A))⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk B (range y)).trans Cardinal.mk_range_le

/-- Extend an independent family over B to a basis of F over B and record
the precise field generated up to relative algebraic closure. -/
theorem relative_completion (hb : B ≤ F) (hf : Closed F) (hr : trdeg ℚ F < ℵ₀)
    (hu : ∀ i, u i ∈ F) (hi : AlgebraicIndependent B u) :
    ∃ (ι : Type) (w : ι → ℂ) (f : κ → ι), Function.Injective f ∧ w ∘ f = u ∧
      AlgebraicIndependent B w ∧ trdeg ℚ F = trdeg ℚ B + #ι ∧ hull B (range w) = F := by
  let : Algebra B F := (IntermediateField.inclusion hb).toAlgebra
  have : IsScalarTower B F ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℚ B F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let v : κ → F := fun i ↦ ⟨u i, hu i⟩
  have hv : AlgebraicIndependent B v :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom B F ℂ) hi
  obtain ⟨s, hs, ht⟩ := exists_isTranscendenceBasis_superset (s := range v)
    (R := B) hv.to_subtype_range
  let w : s → ℂ := fun i ↦ i.val
  let f : κ → s := fun i ↦ ⟨v i, hs (mem_range_self i)⟩
  have hw : AlgebraicIndependent B w := ht.1.map'
    (f := IsScalarTower.toAlgHom B F ℂ) Subtype.val_injective
  have heq : trdeg ℚ F = trdeg ℚ B + #s := by
    rw [ht.cardinalMk_eq_trdeg, trdeg_add_eq]
  refine ⟨s, w, f, fun _ _ h ↦ hv.injective (congrArg Subtype.val h), rfl, hw, heq, ?_⟩
  apply closed_eq_of_trdeg (closed_hull ..) hf _ _ hr
  · exact hull_le hf hb (range_subset_iff.mpr fun i ↦ i.val.property)
  · rw [hull_trdeg, trdeg_generated hw, heq]

theorem relative_basis (hb : B ≤ F) (hf : Closed F) (hr : trdeg ℚ F < ℵ₀) :
    ∃ (ι : Type) (w : ι → ℂ), trdeg ℚ F = trdeg ℚ B + #ι ∧ hull B (range w) = F := by
  obtain ⟨ι, w, _, _, _, _, hd, he⟩ :=
    relative_completion (u := ((↑) : (∅ : Set ℂ) → ℂ)) hb hf hr (fun i ↦ i.2.elim)
      (algebraicIndependent_empty_iff B ℂ |>.mpr (algebraMap B ℂ).injective)
  exact ⟨ι, w, hd, he⟩

/-- An arbitrary common subfield may be used. -/
theorem trdeg_compositum (hb : B ≤ F) (hk : B ≤ K) (hf : Closed F)
    (hr : trdeg ℚ F < ℵ₀) :
    trdeg ℚ (hull K (F : Set ℂ)) + trdeg ℚ B ≤ trdeg ℚ F + trdeg ℚ K := by
  obtain ⟨ι, w, he, hw⟩ := relative_basis hb hf hr
  have hle : hull K (F : Set ℂ) ≤ hull K (range w) :=
    hull_le (closed_hull ..) (base_le_hull ..) (show F ≤ hull K (range w) by
      rw [← hw]
      exact hull_mono hk (Subset.refl _))
  apply (add_le_add_left (abs_trdeg_mono hle) (trdeg ℚ B)).trans
  rw [hull_trdeg, he]
  have hh := adjoin_rank_bound K w
  calc
    _ ≤ trdeg ℚ K + #ι + trdeg ℚ B := by gcongr
    _ = _ := by ac_rfl

theorem trdeg_submodular (hf : Closed F) (hr : trdeg ℚ F < ℵ₀) (K : CField) :
    trdeg ℚ (hull K (F : Set ℂ)) + trdeg ℚ (F ⊓ K : CField) ≤ trdeg ℚ F + trdeg ℚ K :=
  trdeg_compositum inf_le_left inf_le_right hf hr

end ExactResults.LiouvillianFieldRank
