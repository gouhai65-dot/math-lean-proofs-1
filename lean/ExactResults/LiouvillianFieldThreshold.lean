module

public import ExactResults.LiouvillianScheduleField

/-!
# The sharp obstruction for intersections of complex fields

A width is charged separately in each parallel branch. A witness can use
solutions of arbitrary auxiliary graphs in the prescribed rounds. These
statements assume only the absolute numerical inequality for the graph model.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianFieldThreshold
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

open Set

def avoiding (b : ℕ) (r : List ℕ) : Set (List ℕ) := {s | (∀ a ∈ s, a ≤ b) ∧ ¬ Fits r s}

def detects (b : ℕ) (r : List ℕ) (a : ℂ) : Prop :=
  ∀ s, (∀ i ∈ s, i ≤ b) → (a ∈ scheduleField s ↔ Fits r s)

variable {U : Directions} {a : ℂ} {b m : ℕ} {r s : List ℕ}

theorem avoid_mono (sc : SC) (b : ℕ) (r : List ℕ) :
    Monotone (fun n ↦ scheduleField (avoidWord b n r)) :=
  monotone_nat_of_le_succ fun n ↦ schedule_mono sc (avoidWord_mono b n r)

theorem avoid_finite_cover (sc : SC) (b : ℕ) (r : List ℕ)
    {t : Set ℂ} (ht : t.Finite) (hs : t ⊆ {a | ∃ s ∈ avoiding b r, a ∈ scheduleField s}) :
    ∃ n, t ⊆ scheduleField (avoidWord b n r) := by
  induction t, ht using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert x t _ _ ih =>
    obtain ⟨⟨s, ⟨hb, hn⟩, hx⟩, h⟩ := insert_subset_iff.mp hs
    obtain ⟨n, ht⟩ := ih h
    refine ⟨max n s.length, insert_subset_iff.mpr ⟨?_, ht.trans (avoid_mono sc b r (le_max_left ..))⟩⟩
    exact schedule_mono sc (avoidWord_cofinal hb (le_max_right ..) hn) hx

theorem avoid_membership (sc : SC) (hne : r ≠ []) (hp : ∀ a ∈ r, 0 < a)
    (hr : ∀ a ∈ r, a ≤ b) :
    a ∈ familyField (avoiding b r) ↔ ∃ n, a ∈ scheduleField (avoidWord b n r) := by
  constructor
  · intro h
    obtain ⟨K, ⟨t, ht, hf, hK⟩, ha⟩ := mem_liouvillianClosure.mp h
    obtain ⟨n, hn⟩ := avoid_finite_cover sc b r hf ht
    obtain ⟨hc, he, _⟩ := schedule_properties sc (avoidWord b n r)
    refine ⟨n, ?_⟩
    suffices K ≤ scheduleField (avoidWord b n r) from this ha
    clear ha
    induction hK with
    | start => exact hull_le hc (qbar_le hc) hn
    | extend _ hs _ ih =>
      apply hull_le hc ih
      apply singleton_subset_iff.mpr
      rcases hs with ⟨ha, rfl⟩|⟨ha, rfl⟩
      · exact (he _).mp (ih ha)
      · exact (he _).mpr (ih ha)
  · rintro ⟨n, hn⟩
    exact le_familyField (P := avoiding b r)
      ⟨avoidWord_small hr n, avoidWord_avoids hne hp hr n⟩ hn

theorem detects_iff (sc : SC) (hne : r ≠ []) (hp : ∀ a ∈ r, 0 < a)
    (hr : ∀ a ∈ r, a ≤ b) :
    detects b r a ↔ a ∈ scheduleField r ∧ a ∉ familyField (avoiding b r) := by
  constructor
  · intro h
    refine ⟨(h r hr).mpr (fits_refl _), fun he ↦ ?_⟩
    obtain ⟨n, hn⟩ := (avoid_membership sc hne hp hr).mp he
    exact avoidWord_avoids hne hp hr n ((h _ (avoidWord_small hr n)).mp hn)
  · rintro ⟨ha, hn⟩ s hs
    exact ⟨fun h ↦ by
      by_contra he
      exact hn (le_familyField (P := avoiding b r) ⟨hs, he⟩ h),
      fun h ↦ schedule_mono sc h ha⟩

theorem support_lower (sc : SC) (hu : Balanced U) (ha : a ∈ graphOf U)
    (hr : ∀ i ∈ r, i ≤ b) (h : detects b r a) :
    dimQ (saturate U ⊥) + minSupport b r ≤ dimQ U := by
  let goal := fun x : Block sc hu ↦ a ∈ graphOf x.val
  have hm : Monotone goal := fun _ _ hxy hx ↦ graphOf_mono hxy hx
  have ht : TestsSchedule (batch (ordinary sc hu) blockRank) goal b (startBlock sc hu) r :=
    fun s hs ↦ (schedule_mem_iff sc hu ha s).symm.trans (h s hs)
  exact (tests_minSupport _ _ blockRank_strict.monotone (fun x y ↦ (block_rank_modular x y).le)
    hm hr ht).trans (dimQ_mono (scheduleBlock sc hu r).below hu)

/-- Within any one balanced graph a single avoiding word suffices uniformly
for every subthreshold intersection and every element of that graph field. -/
theorem local_field_threshold (sc : SC) (hu : Balanced U)
    (hne : r ≠ []) (hp : ∀ a ∈ r, 0 < a) (hr : ∀ a ∈ r, a ≤ b) :
    ∃ s ∈ avoiding b r, ∀ m < minSupport b r,
      graphOf U ⊓ (scheduleField r ⊓ scheduleField [m]) ≤ scheduleField s := by
  obtain ⟨s, hs, hn, he⟩ := concrete_threshold sc hu (startBlock sc hu)
    ((ordinary sc hu).isClosed_closure ⊥) hne hp hr
  refine ⟨s, ⟨hs, hn⟩, ?_⟩
  intro m hm a ha
  let x := scheduleBlock sc hu r
  let y := scheduleBlock sc hu [m]
  have hh : x ⊓ y ≤ scheduleBlock sc hu s := he m hm
  have ht : a ∈ graphOf (x.val ⊓ y.val) := by
    rw [(balanced_sum_inter sc x.balanced y.balanced).2.2]
    exact ⟨(schedule_mem_iff sc hu ha.1 r).mp ha.2.1, (schedule_mem_iff sc hu ha.1 [m]).mp ha.2.2⟩
  exact schedule_block_le sc hu s (graphOf_mono hh ht)

/-- All intersections below the bound are absorbed by the avoiding field. -/
theorem field_threshold (sc : SC) (hne : r ≠ []) (hp : ∀ i ∈ r, 0 < i)
    (hr : ∀ i ∈ r, i ≤ b) (hm : m < minSupport b r) :
    scheduleField r ⊓ scheduleField [m] ≤ familyField (avoiding b r) := by
  intro a ha
  obtain ⟨U, hu, he, _⟩ := (schedule_properties sc r).2.2 {a} (finite_singleton _)
    (singleton_subset_iff.mpr ha.1)
  obtain ⟨s, hs, ht⟩ := local_field_threshold sc hu hne hp hr
  exact le_familyField hs (ht m hm ⟨singleton_subset_iff.mp he, ha⟩)

theorem one_round_lower (sc : SC) (hne : r ≠ []) (hp : ∀ i ∈ r, 0 < i)
    (hr : ∀ i ∈ r, i ≤ b) (h : detects b r a) (ha : a ∈ scheduleField [m]) :
    minSupport b r ≤ m := by
  obtain ⟨h₁, h₂⟩ := (detects_iff sc hne hp hr).mp h
  exact le_of_not_gt (fun hm ↦ h₂ (field_threshold sc hne hp hr hm ⟨h₁, ha⟩))

end ExactResults.LiouvillianFieldThreshold
