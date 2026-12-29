module

public import ExactResults.LiouvillianCovered
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# The complete lattice of covered exponential subfields

Meets of two fields are intersections inside the complex numbers.
Joins are ordinary closures of unions. The distributive law below allows
a family of any size, including auxiliary fields external to a fixed graph.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianDomains
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianBlock
open ExactResults.LiouvillianBlockProjection
open ExactResults.LiouvillianCharacter
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCovered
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

open Set

structure Domain (_sc : SC) where
  val : CField
  closed : Closed val
  expLog : ExpLogClosed val
  covered : Covered val

variable {sc : SC} {U V : Directions} {X Y Z : Domain sc} {s : Set (Domain sc)}

theorem domain_injective : Function.Injective (Domain.val (_sc := sc)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  cases h
  rfl

instance domain_order : PartialOrder (Domain sc) := PartialOrder.lift Domain.val domain_injective

def amongDomains (s : Set (Domain sc)) (U : Directions) : Prop :=
  Balanced U ∧ ∃ X ∈ s, graphOf U ≤ X.val

instance domain_supSet : SupSet (Domain sc) where
  sSup s := ⟨graphJoin (amongDomains s), closed_closure _, expLogClosed_closure _,
    graphJoin_covered sc fun _ h ↦ h.1⟩

theorem domain_contains (h : X ∈ s) : X ≤ sSup s := by
  intro a ha
  obtain ⟨V, hv, hm, hle⟩ := X.covered {a} (finite_singleton _) (singleton_subset_iff.mpr ha)
  exact le_graphJoin (P := amongDomains s) ⟨hv, X, h, hle⟩ (singleton_subset_iff.mp hm)

theorem domain_isLUB (s : Set (Domain sc)) : IsLUB s (sSup s) := by
  refine ⟨fun _ h ↦ domain_contains h, ?_⟩
  intro X h
  apply graphJoin_le X.closed X.expLog
  rintro _ ⟨_, Y, hy, hle⟩
  exact hle.trans (h hy)

def domainMeet (X Y : Domain sc) : Domain sc :=
  ⟨X.val ⊓ Y.val, closed_inter X.closed Y.closed, fun a ↦
    ⟨fun h ↦ ⟨(X.expLog a).mp h.1, (Y.expLog a).mp h.2⟩,
      fun h ↦ ⟨(X.expLog a).mpr h.1, (Y.expLog a).mpr h.2⟩⟩,
    covered_meet sc X.covered Y.covered⟩

instance domain_lattice : CompleteLattice (Domain sc) where
  __ := completeLatticeOfSup _ domain_isLUB
  bot := ⟨L, closed_closure _, expLogClosed_closure _, L_covered sc⟩
  bot_le x := closure_minimal x.closed x.expLog (empty_subset _)
  inf := domainMeet
  inf_le_left x y := (inf_le_left : x.val ⊓ y.val ≤ x.val)
  inf_le_right x y := (inf_le_right : x.val ⊓ y.val ≤ y.val)
  le_inf x y z h k := (show x.val ≤ y.val ⊓ z.val from le_inf h k)

theorem domain_meet_val (X Y : Domain sc) : (X ⊓ Y).val = X.val ⊓ Y.val := rfl

theorem domain_disjoint (X Y : Domain sc) :
    (IntermediateField.extendScalars (show (X ⊓ Y).val ≤ X.val from inf_le_left)).LinearDisjoint
      (IntermediateField.extendScalars (show (X ⊓ Y).val ≤ Y.val from inf_le_right)) :=
  covered_disjoint sc X.covered Y.covered X.closed Y.closed

theorem domain_frame (h : ∀ Y ∈ s, X ⊓ Y ≤ Z) : X ⊓ sSup s ≤ Z := by
  intro a ha
  obtain ⟨U, hu, ht, hle⟩ := X.covered {a} (finite_singleton _) (singleton_subset_iff.mpr ha.1)
  have hm : ∀ V, amongDomains s V → U ⊓ V ≤ traceIn U Z.val := by
    rintro V ⟨_, Y, hy, hv⟩ b hb
    exact ⟨hb.1, h Y hy ⟨hle (graphOf_pair hb.1).1, hv (graphOf_pair hb.2).1⟩⟩
  exact trace_field_le Z.closed Z.expLog
    (graphJoin_project sc hu (saturated_trace Z.closed Z.expLog) (fun _ h ↦ h.1) hm
      ⟨singleton_subset_iff.mp ht, ha.2⟩)

theorem domain_distrib (X Y Z : Domain sc) : X ⊓ (Y ⊔ Z) = X ⊓ Y ⊔ X ⊓ Z := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
  rw [← sSup_pair]
  apply domain_frame
  rintro W hw
  rcases mem_insert_iff.mp hw with rfl | h
  · exact le_sup_left
  · rw [mem_singleton_iff.mp h]
    exact le_sup_right

def generated (sc : SC) (hu : Balanced U) : Domain sc :=
  ⟨graphClosure U, closed_closure _, expLogClosed_closure _, covered_graphClosure sc hu⟩

def PrincipalDomain (X : Domain sc) : Prop := ∃ U, Balanced U ∧ X.val = graphClosure U

theorem generated_le (hu : Balanced U) :
    generated sc hu ≤ X ↔ U ≤ space X.val :=
  ⟨fun h ↦ fun _ ha ↦ h (space_graphClosure U ha), graphClosure_le X.closed X.expLog⟩

theorem generated_principal (sc : SC) (hu : Balanced U) : PrincipalDomain (generated sc hu) :=
  ⟨U, hu, rfl⟩

theorem domain_local (hu : Balanced U) (h : X ≤ generated sc hu) :
    X.val = graphClosure (traceIn U X.val) := by
  have hl : X.val ≤ graphClosure U := h
  exact (inf_eq_right.mpr hl).symm.trans
    (covered_inter_closure sc hu X.covered X.closed X.expLog)

theorem principal_below (hy : PrincipalDomain Y) (h : X ≤ Y) : PrincipalDomain X := by
  obtain ⟨U, hu, hU⟩ := hy
  exact ⟨_, covered_trace sc hu X.covered X.expLog,
    domain_local hu (h.trans (domain_injective (show Y.val = (generated sc hu).val from hU)).le)⟩

theorem principal_mono (h : U ≤ V) (hu : Balanced U) (hv : Balanced V) :
    generated sc hu ≤ generated sc hv := graphClosure_mono h

theorem generated_join (sc : SC) (hu : Balanced U) (hv : Balanced V) :
    generated sc hu ⊔ generated sc hv = generated sc (balanced_sum_inter sc hu hv).1 := by
  refine le_antisymm (sup_le (principal_mono le_sup_left ..) (principal_mono le_sup_right ..))
    ((generated_le _).mpr (sup_le ((generated_le _).mp le_sup_left)
      ((generated_le _).mp le_sup_right)))

theorem principal_join (hx : PrincipalDomain X) (hy : PrincipalDomain Y) :
    PrincipalDomain (X ⊔ Y) := by
  obtain ⟨U, hu, he⟩ := hx
  obtain ⟨V, hv, hf⟩ := hy
  have h : X = generated sc hu := domain_injective he
  have k : Y = generated sc hv := domain_injective hf
  rw [h, k, generated_join]
  exact generated_principal ..

theorem principal_separate (h : ¬ X ≤ Y) : ∃ W, PrincipalDomain W ∧ W ≤ X ∧ ¬ W ≤ Y := by
  obtain ⟨a, ha, hn⟩ := Set.not_subset.mp (show ¬ (X.val : Set ℂ) ⊆ Y.val from h)
  obtain ⟨U, hu, ht, hle⟩ := X.covered {a} (finite_singleton _) (singleton_subset_iff.mpr ha)
  exact ⟨generated sc hu, generated_principal .., closure_minimal X.closed X.expLog hle,
    fun he ↦ hn (he (seed_le _ (singleton_subset_iff.mp ht)))⟩

end ExactResults.LiouvillianDomains
