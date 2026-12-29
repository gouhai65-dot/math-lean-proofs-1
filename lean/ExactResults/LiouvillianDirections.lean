module

public import ExactResults.LiouvillianFieldRank
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Zero-predimension subspaces

The ranks in this file are actual absolute transcendence degrees and
rational vector-space dimensions. The field intersection is a consequence
of the numerical inequality and submodularity.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianDirections
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Algebra Cardinal Set Submodule

abbrev Directions := Submodule ℚ ℂ

def graphOf (U : Directions) : CField :=
  hull Qbar ((U : Set ℂ) ∪ Complex.exp '' (U : Set ℂ))

def Balanced (U : Directions) : Prop :=
  Module.rank ℚ U < ℵ₀ ∧ trdeg ℚ (graphOf U) = Module.rank ℚ U

variable {ι : Type} {z : ι → ℂ} {U V W : Directions} {K : CField} {a : ℂ}

theorem graphOf_closed (U : Directions) : Closed (graphOf U) := closed_hull ..

theorem graphOf_pair (ha : a ∈ U) : a ∈ graphOf U ∧ Complex.exp a ∈ graphOf U :=
  ⟨subset_hull _ _ (.inl ha), subset_hull _ _ (.inr ⟨a, ha, rfl⟩)⟩

theorem graphOf_le (hc : Closed K) (h : ∀ a ∈ U, a ∈ K ∧ Complex.exp a ∈ K) :
    graphOf U ≤ K := by
  apply hull_le hc (qbar_le hc)
  rintro _ (ha|⟨a, ha, rfl⟩)
  · exact (h _ ha).1
  · exact (h _ ha).2

theorem graphOf_mono (h : U ≤ V) : graphOf U ≤ graphOf V :=
  graphOf_le (graphOf_closed _) fun _ ha ↦ graphOf_pair (h ha)

theorem graphOf_bot : graphOf ⊥ = Qbar := by
  refine le_antisymm (graphOf_le closed_Qbar ?_) (qbar_le (graphOf_closed _))
  intro x hx
  have he : x = 0 := by simpa using hx
  rw [he, Complex.exp_zero]
  exact ⟨Qbar.zero_mem, Qbar.one_mem⟩

theorem graphOf_span (z : ι → ℂ) : graphOf (span ℚ (range z)) = graphField z :=
  le_antisymm (graphOf_le (graphField_closed _) (fun _ ↦ graphField_span))
    (graphField_le (graphOf_closed _)
      (fun i ↦ (graphOf_pair (subset_span (mem_range_self i))).1)
      (fun i ↦ (graphOf_pair (subset_span (mem_range_self i))).2))

theorem graphOf_sup (U V : Directions) :
    graphOf (U ⊔ V) = hull (graphOf V) (graphOf U : Set ℂ) := by
  apply le_antisymm
  · apply graphOf_le (closed_hull ..)
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hx
    have h₁ := graphOf_pair ha
    have h₂ := graphOf_pair hb
    rw [Complex.exp_add]
    exact ⟨(hull _ _).add_mem (subset_hull _ _ h₁.1) (base_le_hull _ _ h₂.1),
      (hull _ _).mul_mem (subset_hull _ _ h₁.2) (base_le_hull _ _ h₂.2)⟩
  · exact hull_le (graphOf_closed _) (graphOf_mono le_sup_right) (graphOf_mono le_sup_left)

theorem directions_basis (U : Directions) :
    ∃ (ι : Type) (z : ι → ℂ), LinearIndependent ℚ z ∧
      span ℚ (range z) = U ∧ #ι = Module.rank ℚ U := by
  obtain ⟨κ, f, _, hs, hi⟩ := exists_linearIndependent' ℚ ((↑) : U → ℂ)
  rw [Subtype.range_coe, span_eq] at hs
  refine ⟨κ, _, hi, hs, ?_⟩
  rw [← hs, rank_span hi]
  simpa using (Cardinal.mk_range_eq_of_injective hi.injective).symm

theorem sc_space (sc : SC) (h : Module.rank ℚ U < ℵ₀) :
    Module.rank ℚ U ≤ trdeg ℚ (graphOf U) := by
  obtain ⟨κ, z, hi, hs, he⟩ := directions_basis U
  have : Finite κ := mk_lt_aleph0_iff.mp (he.trans_lt h)
  rw [← he, ← hs, graphOf_span]
  exact sc_bound sc hi _ (graphField_arg z) (graphField_exp z)

theorem balanced_bot : Balanced ⊥ := by
  unfold Balanced
  rw [rank_bot]
  exact ⟨(bot_lt_iff_ne_bot.mpr aleph0_ne_zero), (congrArg (fun K : CField ↦ trdeg ℚ K) graphOf_bot).trans
    (trdeg_eq_zero (R := ℚ) (A := Qbar))⟩

theorem balanced_span [Finite ι] (h : Tight z) : Balanced (span ℚ (range z)) := by
  have he : Module.rank ℚ (span ℚ (range z)) = #ι := by
    rw [rank_span h.1]
    simpa using (Cardinal.mk_range_eq_of_injective h.1.injective)
  rw [Balanced, he]
  exact ⟨mk_lt_aleph0 ι, (congrArg (fun K : CField ↦ trdeg ℚ K) (graphOf_span z)).trans h.2⟩

/-- Equality propagates to sums and intersections and recovers the exact
intersection of the two algebraic graph fields. -/
theorem balanced_sum_inter (sc : SC) (hu : Balanced U) (hv : Balanced V) :
    Balanced (U ⊔ V) ∧ Balanced (U ⊓ V) ∧
      graphOf (U ⊓ V) = graphOf U ⊓ graphOf V := by
  have him : Module.rank ℚ (U ⊓ V : Directions) < ℵ₀ :=
    (Submodule.rank_mono inf_le_left).trans_lt hu.1
  have hsum := Submodule.rank_sup_add_rank_inf_eq U V
  have hsm : Module.rank ℚ (U ⊔ V : Directions) < ℵ₀ := by
    apply lt_of_le_of_lt (self_le_add_right _ (Module.rank ℚ (U ⊓ V : Directions)))
    rw [hsum]
    exact add_lt_aleph0 hu.1 hv.1
  have hsi := sc_space sc him
  have hss := sc_space sc hsm
  have hinc : graphOf (U ⊓ V) ≤ graphOf U ⊓ graphOf V :=
    le_inf (graphOf_mono inf_le_left) (graphOf_mono inf_le_right)
  have hle := abs_trdeg_mono hinc
  have hbound := trdeg_submodular (graphOf_closed U) (hu.2.trans_lt hu.1) (graphOf V)
  rw [← graphOf_sup, hu.2, hv.2, ← hsum] at hbound
  have hs' : trdeg ℚ (graphOf (U ⊔ V)) ≤ Module.rank ℚ (U ⊔ V : Directions) :=
    (add_le_add_iff_of_lt_aleph0 him).mp
      ((add_le_add le_rfl (hsi.trans hle)).trans hbound)
  have hi' : trdeg ℚ (graphOf U ⊓ graphOf V : CField) ≤ Module.rank ℚ (U ⊓ V : Directions) := by
    apply (add_le_add_iff_of_lt_aleph0 hsm).mp
    rw [add_comm, add_comm (Module.rank ℚ (U ⊓ V : Directions))]
    exact (add_le_add hss le_rfl).trans hbound
  exact ⟨⟨hsm, le_antisymm hs' hss⟩, ⟨him, le_antisymm (hle.trans hi') hsi⟩,
    closed_eq_of_trdeg (graphOf_closed _) (closed_inter (graphOf_closed _) (graphOf_closed _))
      hinc (le_antisymm hle (hi'.trans hsi)) (hi'.trans_lt him)⟩

end ExactResults.LiouvillianDirections
