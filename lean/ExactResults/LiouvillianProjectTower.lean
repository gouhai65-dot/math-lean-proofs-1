module

public import ExactResults.LiouvillianEndpoint

/-!
# Project arbitrary ordinary towers into a finite graph

The tower can start from an external graph. Only a bound on its intersection
with U is used. As a consequence, a saturated relative base preserves all ranks.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Algebra Cardinal Set Submodule

abbrev graphClosure (V : Directions) := liouvillianClosure (graphOf V : Set ℂ)

variable {ι : Type} {U V W B : Directions} {K F : CField} {x : ι → ℂ} {a : ℂ}

theorem balanced_relative (sc : SC) (hu : Balanced U) (hv : Balanced V)
    (h : U ⊓ V = B) (hx : ∀ i, x i ∈ graphOf U)
    (hi : AlgebraicIndependent (graphOf B) x) : AlgebraicIndependent (graphOf V) x := by
  subst B
  obtain ⟨hs, hd, _⟩ := balanced_sum_inter sc hu hv
  obtain ⟨κ, w, f, hf, he, _, hr, hw⟩ := relative_completion (graphOf_mono inf_le_left)
    (graphOf_closed U) (hu.2.trans_lt hu.1) hx hi
  have : Finite κ := mk_lt_aleph0_iff.mp
    ((self_le_add_left _ _).trans_lt (hr.symm.trans_lt (hu.2.trans_lt hu.1)))
  have h₁ : graphOf U ≤ hull (graphOf V) (range w) := by
    rw [← hw]
    exact hull_mono (graphOf_mono inf_le_right) le_rfl
  have h₂ : graphOf (U ⊔ V) ≤ hull (graphOf V) (range w) := by
    rw [graphOf_sup]
    exact hull_le (closed_hull ..) (base_le_hull ..) h₁
  have heq : trdeg ℚ (graphOf (U ⊔ V)) = #κ + trdeg ℚ (graphOf V) := by
    apply le_antisymm <;> apply (add_le_add_iff_of_lt_aleph0 hd.1).mp <;> apply le_of_eq <;>
      rw [hs.2, Submodule.rank_sup_add_rank_inf_eq, ← hu.2, ← hv.2, ← hd.2, hr] <;> ac_rfl
  have hc := abs_trdeg_mono h₂
  rw [heq, hull_trdeg, add_comm (trdeg ℚ (graphOf V))] at hc
  have hi' := independent_of_trdeg
    ((add_le_add_iff_of_lt_aleph0 (hv.2.trans_lt hv.1)).mp hc)
  rw [← he]
  exact hi'.comp f hf

theorem project_tower (sc : SC) (hu : Balanced U) (hv : Balanced V)
    (h : U ⊓ V ≤ B) (hs : SaturatedIn B U) (ht : Tower (graphOf V) K) :
    ∃ W, Balanced W ∧ graphOf W = K ∧ U ⊓ W ≤ B := by
  induction ht with
  | start => exact ⟨V, hv, rfl, h⟩
  | @extend M a b _ he hn ih =>
    obtain ⟨W, hw, rfl, hle⟩ := ih
    refine ⟨grow W a, balanced_grow_step hw he hn, grow_field_step he, ?_⟩
    intro t ht
    have ha : Endpoint W a := he.imp And.left And.left
    exact hs _ ht.1 (endpoint_mono hle (endpoint_project sc hu hw ht.1 (endpoint_grow ha ht.2)))

theorem project_cover (sc : SC) (hu : Balanced U) (hv : Balanced V)
    (h : U ⊓ V ≤ B) (hs : SaturatedIn B U)
    (hk : Reach (graphOf V : Set ℂ) K) :
    ∃ W, Balanced W ∧ V ≤ W ∧ K ≤ graphOf W ∧ U ⊓ W ≤ B := by
  obtain ⟨_, hsub, _, ht⟩ := hk
  obtain ⟨F, hf, hvf, hkf⟩ := tower_replay ht (graphOf_closed V) Tower.start
    (hull_le (graphOf_closed V) (qbar_le (graphOf_closed V)) hsub)
  obtain ⟨W, hw, rfl, hw'⟩ := project_tower sc hu hv h hs hf
  exact ⟨W, hw, (graphOf_order sc hw).mp hvf, hkf, hw'⟩

theorem project_closure_le (sc : SC) (hu : Balanced U) (hv : Balanced V)
    (h : U ⊓ V ≤ B) (hs : SaturatedIn B U) :
    graphOf U ⊓ graphClosure V ≤ graphOf B := by
  intro t ht
  obtain ⟨K, hk, he⟩ := mem_liouvillianClosure.mp ht.2
  obtain ⟨W, hw, _, hk', hw'⟩ := project_cover sc hu hv h hs hk
  apply graphOf_mono hw'
  rw [(balanced_sum_inter sc hu hw).2.2]
  exact ⟨ht.1, hk' he⟩

theorem saturated_inter (sc : SC) (hu : Balanced U) (hb : Balanced B)
    (h : B ≤ U) (hs : SaturatedIn B U) : graphOf U ⊓ graphClosure B = graphOf B :=
  le_antisymm (project_closure_le sc hu hb inf_le_right hs)
    (le_inf (graphOf_mono h) (seed_le _))

theorem saturated_iff_inter (sc : SC) (hu : Balanced U) (hb : Balanced B)
    (h : B ≤ U) : SaturatedIn B U ↔ graphOf U ⊓ graphClosure B = graphOf B := by
  refine ⟨saturated_inter sc hu hb h, fun he a ha hm ↦ ?_⟩
  have hx : a ∈ graphClosure B ↔ Complex.exp a ∈ graphClosure B := expLogClosed_closure _ a
  have ht : a ∈ graphClosure B :=
    hm.elim (fun h ↦ seed_le _ h) (fun h ↦ hx.mpr (seed_le _ h))
  obtain ⟨hz, hw⟩ := graphOf_pair ha
  exact balanced_full sc hb (he.le ⟨hz, ht⟩) (he.le ⟨hw, hx.mp ht⟩)

theorem saturated_transfer (sc : SC) (hu : Balanced U) (hb : Balanced B)
    (h : B ≤ U) (hs : SaturatedIn B U)
    (hx : ∀ i, x i ∈ graphOf U) (hi : AlgebraicIndependent (graphOf B) x) :
    AlgebraicIndependent (graphClosure B) x := by
  apply independent_of_towers
  intro K hk
  obtain ⟨W, hw, hbw, hk', hw'⟩ := project_cover sc hu hb inf_le_right hs hk
  exact restrict_independent hk'
    (balanced_relative sc hu hw (le_antisymm hw' (le_inf h hbw)) hx hi)

end ExactResults.LiouvillianProjectTower
