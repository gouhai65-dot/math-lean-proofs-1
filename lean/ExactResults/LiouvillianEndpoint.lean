module

public import ExactResults.LiouvillianDirections

/-!
# Adjoining one direction

An endpoint in a balanced graph field gives a new balanced direction.
If both endpoints already belong to the field, the direction is old.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Algebra Cardinal Set Submodule

def grow (V : Directions) (a : ℂ) := V ⊔ span ℚ ({a} : Set ℂ)

def Endpoint (V : Directions) (a : ℂ) :=
  a ∈ graphOf V ∨ Complex.exp a ∈ graphOf V

def SaturatedIn (B U : Directions) : Prop := ∀ a ∈ U, Endpoint B a → a ∈ B

variable {U V W B : Directions} {K : CField} {a b : ℂ}

theorem grow_rank (ha : a ∉ V) :
    Module.rank ℚ (grow V a) = Module.rank ℚ V + 1 := by
  have hn : a ≠ 0 := fun h ↦ ha (h.symm ▸ V.zero_mem)
  have hi : LinearIndependent ℚ (fun _ : Unit ↦ a) := linearIndependent_unique_iff.mpr hn
  have he : range (fun _ : Unit ↦ a) = {a} := by ext; simp
  have hr := rank_span hi
  rw [he, mk_singleton] at hr
  have hh := Submodule.rank_sup_add_rank_inf_eq V (span ℚ ({a} : Set ℂ))
  rw [((disjoint_span_singleton' hn).mpr ha).eq_bot, rank_bot, add_zero, hr] at hh
  exact hh

theorem self_mem_grow (V : Directions) (a : ℂ) : a ∈ grow V a :=
  (show span ℚ ({a} : Set ℂ) ≤ grow V a from le_sup_right) (subset_span (mem_singleton a))

theorem grow_le (h : V ≤ U) (ha : a ∈ U) : grow V a ≤ U :=
  sup_le h (span_le.mpr (singleton_subset_iff.mpr ha))

theorem grow_field_le (hc : Closed K) (h : graphOf V ≤ K)
    (ha : a ∈ K) (he : Complex.exp a ∈ K) : graphOf (grow V a) ≤ K := by
  have h₁ : grow V a ≤ space K :=
    grow_le (fun _ hx ↦ h (graphOf_pair hx).1) ha
  have h₂ : grow V a ≤ logSpace K hc :=
    grow_le (fun _ hx ↦ h (graphOf_pair hx).2) he
  exact graphOf_le hc fun _ hx ↦ ⟨h₁ hx, h₂ hx⟩

theorem balanced_full (sc : SC) (hv : Balanced V)
    (ha : a ∈ graphOf V) (he : Complex.exp a ∈ graphOf V) : a ∈ V := by
  by_contra hn
  have h := sc_space sc ((grow_rank hn).trans_lt (add_lt_aleph0 hv.1 one_lt_aleph0))
  have hh := h.trans (abs_trdeg_mono (grow_field_le (graphOf_closed _) le_rfl ha he))
  rw [grow_rank hn, hv.2, add_comm] at hh
  have hc : (1 : Cardinal) ≤ 0 :=
    (add_le_add_iff_of_lt_aleph0 hv.1).mp (by rwa [zero_add])
  exact one_ne_zero (le_bot_iff.mp hc)

theorem graphOf_order (sc : SC) (hv : Balanced V) : graphOf U ≤ graphOf V ↔ U ≤ V :=
  ⟨fun h _ hx ↦ balanced_full sc hv (h (graphOf_pair hx).1) (h (graphOf_pair hx).2),
    graphOf_mono⟩

theorem grow_field_step (hs : Step (graphOf V) a b) :
    graphOf (grow V a) = hull (graphOf V) {b} := by
  have h : graphOf V ≤ graphOf (grow V a) := graphOf_mono le_sup_left
  refine le_antisymm (grow_field_le (closed_hull ..) (base_le_hull ..)
    (step_mem hs).1 (step_mem hs).2) (hull_le (graphOf_closed _) h (singleton_subset_iff.mpr ?_))
  obtain ⟨ha, he⟩ := graphOf_pair (self_mem_grow V a)
  rcases hs with ⟨_, rfl⟩|⟨_, rfl⟩
  · exact he
  · exact ha

theorem step_outside (hs : Step (graphOf V) a b) (hn : b ∉ graphOf V) : a ∉ V := by
  intro h
  rcases hs with ⟨_, rfl⟩|⟨_, rfl⟩
  · exact hn (graphOf_pair h).2
  · exact hn (graphOf_pair h).1

theorem balanced_grow_step (hv : Balanced V) (hs : Step (graphOf V) a b)
    (hn : b ∉ graphOf V) : Balanced (grow V a) := by
  have hr := grow_rank (step_outside hs hn)
  refine ⟨hr.trans_lt (add_lt_aleph0 hv.1 one_lt_aleph0), ?_⟩
  exact (congrArg (fun F : CField ↦ trdeg ℚ F) (grow_field_step hs)).trans
    ((strict_trdeg_abs (graphOf_closed _) hn).trans
    ((congrArg (· + 1) hv.2).trans hr.symm))

theorem endpoint_step (sc : SC) (hv : Balanced V) (h : Endpoint V a) (ha : a ∉ V) :
    ∃ b, Step (graphOf V) a b ∧ b ∉ graphOf V := by
  rcases h with h|h
  · exact ⟨_, .inl ⟨h, rfl⟩, fun he ↦ ha (balanced_full sc hv h he)⟩
  · exact ⟨_, .inr ⟨h, rfl⟩, fun he ↦ ha (balanced_full sc hv he h)⟩

theorem endpoint_grow (h : Endpoint V a) (hx : b ∈ grow V a) : Endpoint V b := by
  rcases h with h|h
  · have hh : grow V a ≤ space (graphOf V) :=
      grow_le (fun _ hv ↦ (graphOf_pair hv).1) h
    exact .inl (hh hx)
  · have hh : grow V a ≤ logSpace (graphOf V) (graphOf_closed _) :=
      grow_le (fun _ hv ↦ (graphOf_pair hv).2) h
    exact .inr (hh hx)

theorem endpoint_project (sc : SC) (hu : Balanced U) (hv : Balanced V)
    (ha : a ∈ U) (h : Endpoint V a) : Endpoint (U ⊓ V) a := by
  unfold Endpoint
  rw [(balanced_sum_inter sc hu hv).2.2]
  exact h.imp (fun he ↦ ⟨(graphOf_pair ha).1, he⟩) (fun he ↦ ⟨(graphOf_pair ha).2, he⟩)

theorem endpoint_mono (hv : V ≤ W) (h : Endpoint V a) : Endpoint W a :=
  h.imp (fun he ↦ graphOf_mono hv he) (fun he ↦ graphOf_mono hv he)

end ExactResults.LiouvillianEndpoint
