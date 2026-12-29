module

public import ExactResults.LiouvillianProjectTower

/-!
# The ordinary closure inside a finite graph

Traces are given by membership in actual subfields of ℂ. Starting with a
balanced subspace, iterating ordinary steps inside the graph attains the
full trace, even when outside auxiliary elements are allowed.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianTrace
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Algebra Cardinal Set Submodule

def traceIn (U : Directions) (K : CField) : Directions := U ⊓ space K

def saturate (U V : Directions) : Directions := traceIn U (graphClosure V)

def dimQ (U : Directions) := Cardinal.toNat (Module.rank ℚ U)

variable {U V W B : Directions} {K F : CField} {a : ℂ}

theorem trace_field_le (hc : Closed K) (he : ExpLogClosed K) :
    graphOf (traceIn U K) ≤ K :=
  graphOf_le hc fun a h ↦ ⟨h.2, (he a).mp h.2⟩

theorem saturated_trace (hc : Closed K) (he : ExpLogClosed K) :
    SaturatedIn (traceIn U K) U := by
  intro a ha h
  have ht : graphOf (traceIn U K) ≤ K := trace_field_le hc he
  exact ⟨ha, h.elim (fun hx ↦ ht hx) (fun hx ↦ (he a).mpr (ht hx))⟩

theorem graphClosure_mono (h : U ≤ V) : graphClosure U ≤ graphClosure V :=
  closure_mono (graphOf_mono h)

theorem graphClosure_le (hc : Closed K) (he : ExpLogClosed K) (h : V ≤ space K) :
    graphClosure V ≤ K :=
  closure_minimal hc he (graphOf_le hc fun _ ha ↦ ⟨h ha, (he _).mp (h ha)⟩)

theorem space_graphClosure (V : Directions) : V ≤ space (graphClosure V) :=
  fun _ h ↦ seed_le _ (graphOf_pair h).1

theorem trace_project (sc : SC) (hu : Balanced U) (hv : Balanced V)
    (hc : Closed K) (he : ExpLogClosed K) (h : U ⊓ V ≤ space K) :
    graphOf U ⊓ graphClosure V ≤ K :=
  (project_closure_le sc hu hv (le_inf inf_le_left h) (saturated_trace hc he)).trans
    (trace_field_le hc he)

theorem saturate_projection (sc : SC) (hu : Balanced U) (hv : Balanced V) :
    U ⊓ space (graphClosure V) ≤ space (graphClosure (U ⊓ V)) := by
  intro a h
  exact trace_project sc hu hv (closed_closure _) (expLogClosed_closure _)
    (space_graphClosure _) ⟨(graphOf_pair h.1).1, h.2⟩

theorem graphClosure_inf (sc : SC) (hu : Balanced U) (hv : Balanced V) :
    graphClosure U ⊓ graphClosure V = graphClosure (U ⊓ V) := by
  refine le_antisymm ?_ (le_inf (graphClosure_mono inf_le_left) (graphClosure_mono inf_le_right))
  intro a ha
  obtain ⟨K, hk, he⟩ := mem_liouvillianClosure.mp ha.1
  have hp : V ⊓ U ≤ space (graphClosure (U ⊓ V)) := by
    rw [inf_comm]
    exact space_graphClosure _
  obtain ⟨W, hw, _, hle, hs⟩ := project_cover sc hv hu (le_inf inf_le_left hp)
    (saturated_trace (closed_closure _) (expLogClosed_closure _)) hk
  have hm : W ⊓ V ≤ space (graphClosure (U ⊓ V)) := by
    rw [inf_comm]
    exact hs.trans inf_le_right
  exact trace_project sc hw hv (closed_closure _) (expLogClosed_closure _) hm ⟨hle he, ha.2⟩

theorem dimQ_mono (h : U ≤ V) (hv : Balanced V) : dimQ U ≤ dimQ V :=
  toNat_le_toNat (Submodule.rank_mono h) hv.1

theorem dimQ_grow (hv : Balanced V) (ha : a ∉ V) : dimQ (grow V a) = dimQ V + 1 := by
  rw [dimQ, grow_rank ha, toNat_add hv.1 one_lt_aleph0, toNat_eq_one.mpr rfl]
  rfl

theorem dimQ_strict (hu : Balanced U) (hv : Balanced V) (h : V < U) : dimQ V < dimQ U := by
  obtain ⟨a, ha, hn⟩ := Set.not_subset.mp (show ¬ (U : Set ℂ) ⊆ V from h.not_ge)
  have hh := dimQ_mono (grow_le h.le ha) hu
  rwa [dimQ_grow hv hn, Nat.add_one_le_iff] at hh

theorem dimQ_modular (sc : SC) (hu : Balanced U) (hv : Balanced V) :
    dimQ (U ⊔ V) + dimQ (U ⊓ V) = dimQ U + dimQ V := by
  obtain ⟨hs, hi, _⟩ := balanced_sum_inter sc hu hv
  unfold dimQ
  rw [← toNat_add hs.1 hi.1, Submodule.rank_sup_add_rank_inf_eq, toNat_add hu.1 hv.1]

theorem reach_saturated (sc : SC) (hu : Balanced U) {V : Directions} (hv : Balanced V) (hle : V ≤ U) :
    ∃ W, Balanced W ∧ V ≤ W ∧ W ≤ U ∧ W ≤ space (graphClosure V) ∧ SaturatedIn W U := by
  by_cases hc : SaturatedIn V U
  · exact ⟨V, hv, le_rfl, hle, space_graphClosure _, hc⟩
  unfold SaturatedIn at hc
  push Not at hc
  obtain ⟨a, ha, he, hn⟩ := hc
  obtain ⟨b, hs, hb⟩ := endpoint_step sc hv he hn
  have hw := balanced_grow_step hv hs hb
  have hnew : grow V a ≤ U := grow_le hle ha
  have hsmall : dimQ U - dimQ (grow V a) < dimQ U - dimQ V := by
    have := dimQ_mono hnew hu
    rw [dimQ_grow hv hn] at *
    omega
  have hx : grow V a ≤ space (graphClosure V) :=
    grow_le (space_graphClosure V) (he.elim (fun h ↦ seed_le _ h)
      (fun h ↦ (expLogClosed_closure _ a).mpr (seed_le _ h)))
  obtain ⟨W, hW, hh, hWU, hW', hsat⟩ := reach_saturated sc hu hw hnew
  exact ⟨W, hW, le_sup_left.trans hh, hWU, fun _ h ↦
    graphClosure_le (closed_closure _) (expLogClosed_closure _) hx (hW' h), hsat⟩
termination_by dimQ U - dimQ V

theorem balanced_saturate (sc : SC) (hu : Balanced U) (hv : Balanced V) (hle : V ≤ U) :
    Balanced (saturate U V) := by
  obtain ⟨W, hw, h, hwu, hle', hs⟩ := reach_saturated sc hu hv hle
  have he : saturate U V = W := by
    refine le_antisymm ?_ (le_inf hwu hle')
    intro a ha
    have hh : a ∈ graphOf W :=
      (saturated_inter sc hu hw hwu hs).le ⟨(graphOf_pair ha.1).1, graphClosure_mono h ha.2⟩
    exact hs a ha.1 (.inl hh)
  rwa [he]

theorem trace_graphClosure (sc : SC) (hu : Balanced U) (hv : Balanced V)
    (hle : V ≤ U) : graphOf U ⊓ graphClosure V = graphOf (saturate U V) := by
  have h : V ≤ saturate U V := le_inf hle (space_graphClosure _)
  exact le_antisymm
    (project_closure_le sc hu hv (inf_le_right.trans h)
      (saturated_trace (closed_closure _) (expLogClosed_closure _)))
    (le_inf (graphOf_mono inf_le_left) (trace_field_le (closed_closure _) (expLogClosed_closure _)))

end ExactResults.LiouvillianTrace
