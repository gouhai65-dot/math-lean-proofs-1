module

public import ExactResults.LiouvillianScheduleField

/-!
# Fields covered by balanced graphs

Every finite subset is required to lie in a balanced graph subfield.
Intersections, traces and linear disjointness refer to the given embeddings
in the complex numbers.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianCovered
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianBlock
open ExactResults.LiouvillianBlockProjection
open ExactResults.LiouvillianCharacter
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianDiamond
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianDisjoint
open ExactResults.LiouvillianDisjointBase
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianGraphJoin
open ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianMixedPower
open ExactResults.LiouvillianNoDiagonal
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianProjection
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianRoundField
open ExactResults.LiouvillianSchedule
open ExactResults.LiouvillianScheduleField
open ExactResults.LiouvillianShift
open ExactResults.LiouvillianTangent
open ExactResults.LiouvillianTangentAnalytic
open ExactResults.LiouvillianTangentFields
open ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianTensorDomain
open ExactResults.LiouvillianThreshold
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTrace
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTriangle

open Cardinal Set Submodule

variable {U V : Directions} {K F B : CField}

theorem covered_meet (sc : SC) (hk : Covered K) (hf : Covered F) : Covered (K ⊓ F) := by
  intro t ht h
  obtain ⟨U, hu, hm, hU⟩ := hk t ht (fun _ ha ↦ (h ha).1)
  obtain ⟨V, hv, hn, hV⟩ := hf t ht (fun _ ha ↦ (h ha).2)
  obtain ⟨_, hb, he⟩ := balanced_sum_inter sc hu hv
  refine ⟨U ⊓ V, hb, ?_, ?_⟩
  · rw [he]
    exact fun _ ha ↦ ⟨hm ha, hn ha⟩
  · rw [he]
    exact inf_le_inf hU hV

theorem covered_graphClosure (sc : SC) (hu : Balanced U) : Covered (graphClosure U) := by
  have h : graphSeeds (fun W ↦ W = U) = (graphOf U : Set ℂ) := by
    ext a
    simp [graphSeeds]
  rw [graphClosure, ← h]
  exact graphJoin_covered sc (by rintro V rfl; exact hu)

theorem covered_graph_ranks (sc : SC) (hk : Covered K) (hf : Covered F)
    (h : K ⊓ F ≤ B) : RankIndependent B K F := by
  intro ι x hx hi
  apply algebraicIndependent_of_finite_type
  intro s hs
  have : Finite s := hs
  let z : s → ℂ := fun i ↦ x i
  obtain ⟨U, hu, he, hle⟩ := hk _ (finite_range z) (range_subset_iff.mpr fun i ↦ hx i)
  apply independent_of_cover (fun M ↦ ∃ W, Balanced W ∧ M = graphOf W ∧ M ≤ F)
  · intro t ht h'
    obtain ⟨W, hw, ht', hf'⟩ := hf _ ht h'
    exact ⟨_, ⟨W, hw, rfl, hf'⟩, hf', ht'⟩
  rintro _ ⟨V, hv, rfl, hV⟩
  have hm : graphOf (U ⊓ V) ≤ B :=
    (le_inf ((graphOf_mono inf_le_left).trans hle)
      ((graphOf_mono inf_le_right).trans hV)).trans h
  exact balanced_relative sc hu hv rfl (fun i ↦ he (mem_range_self (f := z) i))
    (restrict_independent hm (hi.comp _ Subtype.val_injective))

theorem covered_disjoint (sc : SC) (hk : Covered K) (hf : Covered F)
    (hK : Closed K) (hF : Closed F) :
    (IntermediateField.extendScalars (show K ⊓ F ≤ K from inf_le_left)).LinearDisjoint
      (IntermediateField.extendScalars (show K ⊓ F ≤ F from inf_le_right)) :=
  disjoint_of_ranks (closed_inter hK hF) _ _ (covered_graph_ranks sc hk hf le_rfl)

theorem finite_directions (hu : Module.rank ℚ U < ℵ₀) :
    ∃ t : Set ℂ, t.Finite ∧ span ℚ t = U := by
  obtain ⟨ι, z, _, hs, he⟩ := directions_basis U
  have : Finite ι := mk_lt_aleph0_iff.mp (he.trans_lt hu)
  exact ⟨_, finite_range z, hs⟩

theorem covered_trace (sc : SC) (hu : Balanced U) (hk : Covered K) (he : ExpLogClosed K) :
    Balanced (traceIn U K) := by
  have hle : traceIn U K ≤ U := inf_le_left
  obtain ⟨s, hs, h⟩ := finite_directions ((Submodule.rank_mono hle).trans_lt hu.1)
  have hm : s ⊆ traceIn U K := h ▸ subset_span
  obtain ⟨V, hv, ht, hV⟩ := hk _ (hs.union (hs.image Complex.exp))
    (union_subset (fun a ha ↦ (hm ha).2)
      (image_subset_iff.mpr fun a ha ↦ (he a).mp (hm ha).2))
  have hr : traceIn U K ≤ V := by
    rw [← h]
    exact span_le.mpr fun a ha ↦ balanced_full sc hv
      (ht (.inl ha)) (ht (.inr (mem_image_of_mem _ ha)))
  have heq : traceIn U K = U ⊓ V :=
    le_antisymm (le_inf hle hr) fun _ ha ↦ ⟨ha.1, hV (graphOf_pair ha.2).1⟩
  rw [heq]
  exact (balanced_sum_inter sc hu hv).2.1

theorem covered_inter_graph (sc : SC) (hu : Balanced U) (hk : Covered K)
    (hc : Closed K) (he : ExpLogClosed K) :
    graphOf U ⊓ K = graphOf (traceIn U K) := by
  refine le_antisymm ?_ (le_inf (graphOf_mono inf_le_left) (trace_field_le hc he))
  intro a ha
  obtain ⟨V, hv, ht, hV⟩ := hk {a} (finite_singleton _) (singleton_subset_iff.mpr ha.2)
  have h : U ⊓ V ≤ traceIn U K := fun _ h ↦ ⟨h.1, hV (graphOf_pair h.2).1⟩
  apply graphOf_mono h
  rw [(balanced_sum_inter sc hu hv).2.2]
  exact ⟨ha.1, singleton_subset_iff.mp ht⟩

theorem covered_inter_closure (sc : SC) (hu : Balanced U) (hk : Covered K)
    (hc : Closed K) (he : ExpLogClosed K) :
    graphClosure U ⊓ K = graphClosure (traceIn U K) := by
  refine le_antisymm ?_ (le_inf (graphClosure_mono inf_le_left)
    (graphClosure_le hc he inf_le_right))
  intro a ha
  obtain ⟨V, hv, ht, hV⟩ := hk {a} (finite_singleton _) (singleton_subset_iff.mpr ha.2)
  have h : U ⊓ V ≤ traceIn U K := fun _ h ↦ ⟨h.1, hV (graphOf_pair h.2).1⟩
  apply graphClosure_mono h
  rw [← graphClosure_inf sc hu hv]
  exact ⟨ha.1, seed_le _ (singleton_subset_iff.mp ht)⟩

end ExactResults.LiouvillianCovered
