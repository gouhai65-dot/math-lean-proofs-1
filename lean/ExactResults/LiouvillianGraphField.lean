module

public import ExactResults.LiouvillianMain

/-!
# Finite graphs at equality in the absolute bound

The graph field contains the two endpoints of every rational combination.
A tuple from that field is arbitrary. It need not be a subtuple of one of
the projections of the exponential graph.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Set Cardinal Algebra Submodule

variable {ι κ : Type} {K F : CField} {x : ℂ} {z : ι → ℂ} {u : κ → ℂ}

def graphField (z : ι → ℂ) : CField :=
  hull Qbar (range z ∪ range (Complex.exp ∘ z))

def Tight (z : ι → ℂ) : Prop :=
  LinearIndependent ℚ z ∧ trdeg ℚ (graphField z) = #ι

/-- Neither a nonzero rational direction nor its exponential is algebraic. -/
def FreeGraph (z : ι → ℂ) : Prop :=
  ∀ a ∈ span ℚ (range z), a ∈ Qbar ∨ Complex.exp a ∈ Qbar → a = 0

/-- Every algebraically independent family inside F stays independent over K. -/
def PreservesRank (F K : CField) : Prop :=
  ∀ (α : Type) (v : α → ℂ), (∀ i, v i ∈ F) → AlgebraicIndependent ℚ v →
    AlgebraicIndependent K v

theorem graphField_closed (z : ι → ℂ) : Closed (graphField z) := closed_hull ..

theorem graphField_arg (z : ι → ℂ) (i : ι) : z i ∈ graphField z :=
  subset_hull _ _ (Or.inl (mem_range_self i))

theorem graphField_exp (z : ι → ℂ) (i : ι) : Complex.exp (z i) ∈ graphField z :=
  subset_hull _ _ (Or.inr (mem_range_self (f := Complex.exp ∘ z) i))

theorem graphField_span (hx : x ∈ span ℚ (range z)) :
    x ∈ graphField z ∧ Complex.exp x ∈ graphField z := by
  have h₁ : span ℚ (range z) ≤ space (graphField z) :=
    span_le.mpr (range_subset_iff.mpr (graphField_arg z))
  have h₂ : span ℚ (range z) ≤ logSpace (graphField z) (graphField_closed z) :=
    span_le.mpr (range_subset_iff.mpr (graphField_exp z))
  exact ⟨h₁ hx, h₂ hx⟩

theorem graphField_le (hc : Closed K) (hz : ∀ i, z i ∈ K) (he : ∀ i, Complex.exp (z i) ∈ K) :
    graphField z ≤ K :=
  hull_le hc (qbar_le hc) (union_subset (range_subset_iff.mpr hz) (range_subset_iff.mpr he))

theorem graphField_mono (h : span ℚ (range z) ≤ span ℚ (range u)) :
    graphField z ≤ graphField u :=
  graphField_le (graphField_closed u) (fun i ↦ (graphField_span
    (h (subset_span (mem_range_self i)))).1) fun i ↦
    (graphField_span (h (subset_span (mem_range_self i)))).2

theorem preservesRank_inter (h : PreservesRank F K) (hx : x ∈ F) (hy : x ∈ K) :
    x ∈ Qbar := by
  apply mem_algebraicClosure_iff.mpr
  by_contra hn
  have hi : AlgebraicIndependent ℚ ![x] := algebraicIndependent_iff_transcendental.mpr hn
  have ht := h _ _ (by intro i; rw [Subsingleton.elim i 0]; exact hx) hi
  exact (algebraicIndependent_iff_transcendental.mp ht) (alg_of_mem hy)

/-- A relatively closed subfield of equal finite absolute rank is the full field. -/
theorem closed_eq_of_trdeg (hc : Closed K) (hf : Closed F) (hle : K ≤ F)
    (he : trdeg ℚ K = trdeg ℚ F) (hn : trdeg ℚ F < ℵ₀) : K = F := by
  refine le_antisymm hle fun a ha ↦ ?_
  by_contra h
  have hext := hull_le hf hle (singleton_subset_iff.mpr ha)
  have he' := trdeg_le_of_injective (IntermediateField.inclusion hext)
    (IntermediateField.inclusion hext).injective
  rw [strict_trdeg_abs hc h, he, add_comm] at he'
  have hc' : (1 : Cardinal) ≤ 0 :=
    (add_le_add_iff_of_lt_aleph0 hn).mp (by rwa [zero_add])
  exact one_ne_zero (le_bot_iff.mp hc')

/-- Completing a family over the rationals to a generating tuple of the
prescribed length. In particular this works when the initial family is empty. -/
theorem complete_in_field [Finite ι] (hf : Closed F) (hr : trdeg ℚ F = #ι)
    (hu : ∀ i, u i ∈ F) (hi : AlgebraicIndependent ℚ u) :
    ∃ (w : ι → ℂ) (f : κ → ι), Function.Injective f ∧ w ∘ f = u ∧
      AlgebraicIndependent ℚ w ∧ hull Qbar (range w) = F := by
  let v : κ → F := fun i ↦ ⟨u i, hu i⟩
  have hv : AlgebraicIndependent ℚ v := AlgebraicIndependent.of_comp F.val hi
  obtain ⟨s, hs, ht⟩ := exists_isTranscendenceBasis_superset (s := range v)
    (R := ℚ) hv.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.mp (hr.symm.trans ht.cardinalMk_eq_trdeg.symm)
  let w : ι → ℂ := fun i ↦ (e i).val
  let f : κ → ι := fun i ↦ e.symm ⟨v i, hs (mem_range_self i)⟩
  have hw : AlgebraicIndependent ℚ w :=
    (ht.1.map' (f := F.val) Subtype.val_injective).comp e e.injective
  have he : w ∘ f = u := by
    ext i
    simp only [Function.comp_apply, w, f, Equiv.apply_symm_apply, v]
  refine ⟨w, f, fun i j h ↦ hi.injective (by rw [← congrFun he i, ← congrFun he j,
    Function.comp_apply, Function.comp_apply, h]), he, hw, ?_⟩
  have hw' : AlgebraicIndependent Qbar w := hw.extendScalars _
  apply closed_eq_of_trdeg (closed_hull ..) hf
  · exact hull_le hf (qbar_le hf) (range_subset_iff.mpr fun i ↦ (e i).val.property)
  · rw [hull_trdeg, trdeg_eq_zero (R := ℚ) (A := Qbar), zero_add, trdeg_generated hw', hr]
  · rw [hr]
    exact mk_lt_aleph0 ι

theorem tracked_preserves_graph [Finite ι] (sc : SC) (ht : Tracked K z)
    (hr : trdeg ℚ (graphField z) = #ι) : PreservesRank (graphField z) K := by
  intro κ u hu hi
  obtain ⟨w, f, hf, he, _, ha⟩ := complete_in_field (graphField_closed z) hr hu hi
  have hle : graphField z ≤ hull K (range w) := by
    rw [← ha]
    exact hull_le (closed_hull ..) (qbar_le (closed_hull ..)) (subset_hull ..)
  have hw : AlgebraicIndependent K w :=
    recover_independent sc ht (fun i ↦ hle (graphField_arg z i)) (fun i ↦ hle (graphField_exp z i))
  rw [← he]
  exact hw.comp f hf

end ExactResults.LiouvillianGraphField
