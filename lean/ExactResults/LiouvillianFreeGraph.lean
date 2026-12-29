module

public import ExactResults.LiouvillianGraphField

/-!
# A freeness criterion at equality

No equality between the algebraic closures of the two projections is
required. The exact obstruction is a single rational direction with an
algebraic endpoint. The proof uses the absolute numerical bound only.
-/

public section
noncomputable section
namespace ExactResults.LiouvillianFreeGraph
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Set Cardinal Algebra Submodule

variable {ι α : Type} {K F : CField} {z : ι → ℂ} {u : α → ℂ} {a b : ℂ}

theorem free_step_not_span (hK : Closed K)
    (hi : PreservesRank (graphField z) K) (hf : FreeGraph z)
    (hu : ∀ i, u i ∈ K) (hv : ∀ i, Complex.exp (u i) ∈ K)
    (hs : Step K a b) (hn : b ∉ K) :
    a ∉ span ℚ (range (Sum.elim z u)) := by
  have h₁ : span ℚ (range u) ≤ space K := span_le.mpr (range_subset_iff.mpr hu)
  have h₂ : span ℚ (range u) ≤ logSpace K hK := span_le.mpr (range_subset_iff.mpr hv)
  rw [Sum.elim_range, span_union]
  intro h
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.mp h
  have hyK : y ∈ K := h₁ hy
  have heyK : Complex.exp y ∈ K := h₂ hy
  obtain ⟨gx, ge⟩ := graphField_span hx
  apply hn
  rcases hs with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · have hxK : x ∈ K := by simpa only [add_sub_cancel_right] using K.sub_mem ha hyK
    rw [hf _ hx (.inl (preservesRank_inter hi gx hxK)), zero_add]
    exact heyK
  · have hxK : Complex.exp x ∈ K := by
      have hh := K.div_mem ha heyK
      rwa [← Complex.exp_sub, add_sub_cancel_right] at hh
    rw [hf _ hx (.inr (preservesRank_inter hi ge hxK)), zero_add]
    exact hyK

theorem tracked_free_step (hK : Closed K) (ht : Tracked K z)
    (hi : PreservesRank (graphField z) K) (hf : FreeGraph z)
    (hs : Step K a b) (hn : b ∉ K) : Tracked (hull K {b}) z := by
  obtain ⟨α, hα, u, hr, hu, he, h⟩ := ht
  refine ⟨Option α, inferInstance, fun i ↦ i.elim a u, ?_, ?_, ?_,
    extend_joint h (free_step_not_span hK hi hf hu he hs hn)⟩
  · rw [strict_trdeg_abs hK hn, hr, mk_option]
  · rintro (_|i)
    · exact (step_mem hs).1
    · exact base_le_hull _ _ (hu i)
  · rintro (_|i)
    · exact (step_mem hs).2
    · exact base_le_hull _ _ (he i)

theorem tracked_free_tower [Finite ι] (sc : SC) (hK : Closed K) (ht : Tracked K z)
    (hr : trdeg ℚ (graphField z) = #ι) (hf : FreeGraph z)
    (tower : Tower K F) : Tracked F z := by
  induction tower with
  | start => exact ht
  | extend h hs hn ih =>
    exact tracked_free_step (tower_closed hK h) ih (tracked_preserves_graph sc ih hr) hf hs hn

/-- Full preservation of all ranks on the graph field. -/
theorem free_graph_transfer [Finite ι] (sc : SC) (h : Tight z) (hf : FreeGraph z) :
    PreservesRank (graphField z) L := by
  intro α u hu hi
  apply independent_of_towers
  rintro K ⟨s, hs, _, ht⟩
  have heq : hull Qbar s = Qbar := le_antisymm
    (hull_le closed_Qbar le_rfl (hs.trans (empty_subset _))) (base_le_hull ..)
  rw [heq] at ht
  have hh := tracked_free_tower sc closed_Qbar (tracked_Qbar h.1) h.2 hf ht
  exact tracked_preserves_graph sc hh h.2 α u hu hi

theorem both_algebraic_eq_zero (sc : SC) (ha : a ∈ Qbar) (he : Complex.exp a ∈ Qbar) :
    a = 0 := by
  by_contra hn
  have hi : LinearIndependent ℚ (fun _ : Unit ↦ a) := linearIndependent_unique_iff.mpr hn
  have hh := sc_bound sc hi Qbar (fun _ ↦ ha) (fun _ ↦ he)
  rw [trdeg_eq_zero] at hh
  exact (Cardinal.mk_ne_zero_iff.mpr inferInstance) (le_bot_iff.mp hh)

theorem free_of_inter (sc : SC) (h : graphField z ⊓ L ≤ Qbar) : FreeGraph z := by
  intro a ha he
  obtain ⟨hx, hy⟩ := graphField_span ha
  have hL : a ∈ L ↔ Complex.exp a ∈ L := expLogClosed_closure _ _
  have hm := he.elim (fun H ↦ qbar_le_L H) (fun H ↦ hL.mpr (qbar_le_L H))
  exact both_algebraic_eq_zero sc (h ⟨hx, hm⟩) (h ⟨hy, hL.mp hm⟩)

/-- Exact intersection, including necessity. -/
theorem free_iff_inter [Finite ι] (sc : SC) (h : Tight z) :
    FreeGraph z ↔ graphField z ⊓ L = Qbar := by
  refine ⟨fun hf ↦ le_antisymm ?_ (le_inf (qbar_le (graphField_closed z)) qbar_le_L),
    fun he ↦ free_of_inter sc he.le⟩
  exact fun _ hx ↦ preservesRank_inter (free_graph_transfer sc h hf) hx.1 hx.2

/-- Testing every independent family is equivalent to testing the two endpoints
of each nonzero rational direction separately. -/
theorem free_iff_preservesRank [Finite ι] (sc : SC) (h : Tight z) :
    FreeGraph z ↔ PreservesRank (graphField z) L :=
  ⟨free_graph_transfer sc h, fun hi ↦ free_of_inter sc
    (fun _ hx ↦ preservesRank_inter hi hx.1 hx.2)⟩

theorem free_iff_independent_of_projection [Finite ι] (sc : SC) (h : Tight z)
    (hi : AlgebraicIndependent ℚ z) : FreeGraph z ↔ AlgebraicIndependent L z := by
  refine ⟨fun hf ↦ free_graph_transfer sc h hf _ _ (graphField_arg z) hi, fun hz ↦ ?_⟩
  intro a ha hpair
  rcases hpair with hx|hx
  · exact span_mem_eq_zero hz ha (qbar_le_L hx)
  · exact span_mem_eq_zero hz ha ((expLogClosed_closure ∅ _).mpr (qbar_le_L hx))

end ExactResults.LiouvillianFreeGraph
