module

public import ExactResults.LiouvillianTrace
public import ExactResults.LiouvillianApplications

/-!
# Composita and intersections of relative Liouvillian closures

Two arbitrary sets of paired seeds are allowed, with internal or cross
dependencies. In particular the base of intersection can contain common
rational directions which did not occur in either list of seeds.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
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
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianTangent
open ExactResults.LiouvillianTangentAnalytic
open ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTrace
open ExactResults.LiouvillianTransfer

open Algebra Set Submodule Cardinal

variable {ι : Type} {U V : Directions} {K F B : CField} {x : ι → ℂ}
  {S T : Set ℂ}

def RankIndependent (B F K : CField) : Prop :=
  ∀ (ι : Type) (x : ι → ℂ), (∀ i, x i ∈ F) → AlgebraicIndependent B x →
    AlgebraicIndependent K x

theorem parallel_cover (sc : SC) (hu : Balanced U) (hv : Balanced V)
    (hk : Reach (graphOf U : Set ℂ) K) (hf : Reach (graphOf V : Set ℂ) F)
    (hc : Closed B) (he : ExpLogClosed B) (hd : U ⊓ V ≤ space B) :
    ∃ W Y, Balanced W ∧ Balanced Y ∧ K ≤ graphOf W ∧ F ≤ graphOf Y ∧
      graphOf (W ⊓ Y) ≤ B := by
  obtain ⟨W, hw, _, hkw, hwv⟩ := project_cover sc hv hu
    (le_inf inf_le_left (show V ⊓ U ≤ space B by rw [inf_comm]; exact hd))
    (saturated_trace hc he) hk
  have h : W ⊓ V ≤ space B := by rw [inf_comm]; exact hwv.trans inf_le_right
  obtain ⟨Y, hy, _, hfy, hwy⟩ := project_cover sc hw hv (le_inf inf_le_left h)
    (saturated_trace hc he) hf
  exact ⟨W, Y, hw, hy, hkw, hfy, (graphOf_mono hwy).trans (trace_field_le hc he)⟩

theorem graphClosure_ranks (sc : SC) (hu : Balanced U) (hv : Balanced V)
    (hc : Closed B) (he : ExpLogClosed B) (hd : U ⊓ V ≤ space B) :
    RankIndependent B (graphClosure U) (graphClosure V) := by
  intro ι x hx hi
  apply algebraicIndependent_of_finite_type
  intro t ht
  have : Finite t := ht
  let y : t → ℂ := fun i ↦ x i
  obtain ⟨K, hk, hky⟩ := finite_tower_cover (S := (graphOf U : Set ℂ)) (finite_range y)
    (range_subset_iff.mpr fun i ↦ hx i)
  apply independent_of_towers
  intro F hf
  obtain ⟨W, Y, hw, hy, hkw, hfy, h⟩ := parallel_cover sc hu hv hk hf hc he hd
  exact restrict_independent hfy (balanced_relative sc hw hy rfl (fun i ↦ hkw (hky
    (mem_range_self (f := y) i))) (restrict_independent h (hi.comp _ Subtype.val_injective)))

theorem paired_tight [Finite ι] (sc : SC) (hi : LinearIndependent ℚ x)
    (hp : ∀ i, Paired (x i)) : Tight x := by
  have h : graphField x = hull Qbar (range x) := by
    have hx : ∀ i, x i ∈ hull Qbar (range x) := fun i ↦ subset_hull _ _ (mem_range_self i)
    exact le_antisymm (graphField_le (closed_hull ..) hx
      ((coupled_of_paired hp _ (closed_hull ..)).mp hx))
      (hull_mono le_rfl subset_union_left)
  refine ⟨hi, (congrArg (fun F : CField ↦ trdeg ℚ F) h).trans ?_⟩
  rw [hull_trdeg, trdeg_eq_zero (R := ℚ) (A := Qbar), zero_add]
  exact trdeg_generated (restrict_independent qbar_le_L (paired_transfer sc hi hp))

theorem finite_paired_balanced (sc : SC) (hs : S.Finite) (hp : ∀ a ∈ S, Paired a) :
    Balanced (span ℚ S) := by
  obtain ⟨κ, f, hf, he, hi⟩ := exists_linearIndependent' ℚ ((↑) : S → ℂ)
  have : Finite S := hs
  have : Finite κ := Finite.of_injective f hf
  rw [Subtype.range_coe] at he
  rw [← he]
  exact balanced_span (paired_tight sc hi (fun i ↦ hp _ (f i).property))

theorem paired_cover (sc : SC) (hp : ∀ a ∈ S, Paired a) (hk : Reach S K) :
    ∃ U, Balanced U ∧ U ≤ span ℚ S ∧ K ≤ graphClosure U := by
  obtain ⟨s, hs, hf, ht⟩ := hk
  refine ⟨span ℚ s, finite_paired_balanced sc hf (fun _ ha ↦ hp _ (hs ha)), span_mono hs, ?_⟩
  have hh : K ≤ liouvillianClosure s := reach_le ⟨s, Subset.rfl, hf, ht⟩
  exact hh.trans (closure_mono (fun _ ha ↦ (graphOf_pair (subset_span ha)).1))

theorem paired_closures_rank (sc : SC) (hp : ∀ a ∈ S, Paired a)
    (hq : ∀ a ∈ T, Paired a) (hc : Closed B) (he : ExpLogClosed B)
    (h : span ℚ S ⊓ span ℚ T ≤ space B) :
    RankIndependent B (liouvillianClosure S) (liouvillianClosure T) := by
  intro ι x hx hi
  apply algebraicIndependent_of_finite_type
  intro t ht
  have : Finite t := ht
  let y : t → ℂ := fun i ↦ x i
  obtain ⟨K, hk, hky⟩ := finite_tower_cover (S := S) (finite_range y)
    (range_subset_iff.mpr fun i ↦ hx i)
  obtain ⟨U, hu, hu', hku⟩ := paired_cover sc hp hk
  apply independent_of_towers
  intro F hf
  obtain ⟨V, hv, hv', hfv⟩ := paired_cover sc hq hf
  exact restrict_independent hfv
    (graphClosure_ranks sc hu hv hc he ((inf_le_inf hu' hv').trans h) t y
      (fun i ↦ hku (hky (mem_range_self i))) (hi.comp _ Subtype.val_injective))

theorem rankIndependent_inter (hc : Closed B) (h : RankIndependent B F K) : F ⊓ K ≤ B := by
  intro a ha
  by_contra hn
  have hi : AlgebraicIndependent B ![a] :=
    algebraicIndependent_iff_transcendental.mpr (fun he ↦ hn (hc he))
  have hn' := h _ _ (by intro i; rw [Subsingleton.elim i 0]; exact ha.1) hi
  exact (algebraicIndependent_iff_transcendental.mp hn') (alg_of_mem ha.2)

theorem paired_closures_inf (sc : SC) (hp : ∀ a ∈ S, Paired a) (hq : ∀ a ∈ T, Paired a) :
    liouvillianClosure S ⊓ liouvillianClosure T =
      liouvillianClosure ((span ℚ S ⊓ span ℚ T : Directions) : Set ℂ) := by
  have h : span ℚ S ⊓ span ℚ T ≤ space
      (liouvillianClosure ((span ℚ S ⊓ span ℚ T : Directions) : Set ℂ)) := seed_le _
  refine le_antisymm (rankIndependent_inter (closed_closure _)
    (paired_closures_rank sc hp hq (closed_closure _) (expLogClosed_closure _) h))
    (le_inf (closure_of_span_le ?_) (closure_of_span_le ?_))
  · rw [span_eq]; exact inf_le_left
  · rw [span_eq]; exact inf_le_right

theorem span_image_inf (hi : LinearIndependent ℚ x) (s t : Set ι) :
    span ℚ (x '' s) ⊓ span ℚ (x '' t) = span ℚ (x '' (s ∩ t)) := by
  have hd := hi.disjoint_span_image (disjoint_sdiff_left (s := t) (t := s))
  have hh : span ℚ (x '' (s ∩ t)) ≤ span ℚ (x '' t) := span_mono (image_mono inter_subset_right)
  conv_lhs => lhs; rw [← inter_union_sdiff s t, image_union, span_union]
  rw [sup_inf_assoc_of_le _ hh, hd.eq_bot, sup_bot_eq]

theorem paired_family_ranks (sc : SC) (hp : ∀ i, Paired (x i))
    (hi : LinearIndependent ℚ x) (s t : Set ι) :
    RankIndependent (liouvillianClosure (x '' (s ∩ t)))
      (liouvillianClosure (x '' s)) (liouvillianClosure (x '' t)) := by
  refine paired_closures_rank sc ?_ ?_ (closed_closure _) (expLogClosed_closure _) ?_
  · rintro _ ⟨i, _, rfl⟩; exact hp i
  · rintro _ ⟨i, _, rfl⟩; exact hp i
  · rw [span_image_inf hi]; exact span_le_closure _

theorem paired_family_inf (sc : SC) (hp : ∀ i, Paired (x i))
    (hi : LinearIndependent ℚ x) (s t : Set ι) :
    liouvillianClosure (x '' s) ⊓ liouvillianClosure (x '' t) =
      liouvillianClosure (x '' (s ∩ t)) :=
  le_antisymm (rankIndependent_inter (closed_closure _) (paired_family_ranks sc hp hi s t))
    (le_inf (closure_mono (image_mono inter_subset_left))
      (closure_mono (image_mono inter_subset_right)))

end ExactResults.LiouvillianAmalgam
