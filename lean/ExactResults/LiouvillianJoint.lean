module

public import ExactResults.LiouvillianSimple

/-!
# Joint independence of arbitrary collections of simple graphs

We allow a different old covered field and any collection of other simple
graphs. All the finite derivations using lower widths are taken together.
The hypothesis on the old field is tested separately on each target.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianJoint
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianAnyMeet
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianBlock
open ExactResults.LiouvillianBlockProjection
open ExactResults.LiouvillianCharacter
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCost
open ExactResults.LiouvillianCovered
open ExactResults.LiouvillianDiamond
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianDisjoint
open ExactResults.LiouvillianDisjointBase
open ExactResults.LiouvillianDomains
open ExactResults.LiouvillianDownsets
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianGraphJoin
open ExactResults.LiouvillianLeast
open ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianMixedPower
open ExactResults.LiouvillianNoDiagonal
open ExactResults.LiouvillianNodes
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianProjection
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianRoundField
open ExactResults.LiouvillianSchedule
open ExactResults.LiouvillianScheduleField
open ExactResults.LiouvillianShift
open ExactResults.LiouvillianSimple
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

open Set Submodule

def simpleFamily (sc : SC) (S : Set Directions) : Domain sc :=
  sSup {X | ∃ U ∈ S, ∃ h : SimpleGraph U, X = generated sc h.1}

variable {sc : SC} {U V : Directions} {S T : Set Directions}
  {X Y : Domain sc} {r : ℕ}

theorem simple_in_family (sc : SC) (h : SimpleGraph U) (S : Set Directions) :
    generated sc h.1 ≤ simpleFamily sc S ↔ U ∈ S := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ le_sSup (show generated sc h.1 ∈
    {X | ∃ V ∈ S, ∃ k : SimpleGraph V, X = generated sc k.1} from ⟨U, ha, h, rfl⟩)⟩
  obtain ⟨_, ⟨V, hv, k, rfl⟩, hle⟩ := node_prime (simple_node sc h) ha
  rwa [(simple_order sc h k).mp hle]

theorem simpleFamily_le (h : ∀ U ∈ S, ∀ k : SimpleGraph U, generated sc k.1 ≤ X) :
    simpleFamily sc S ≤ X := by
  apply sSup_le
  rintro _ ⟨U, hu, k, rfl⟩
  exact h U hu k

theorem simpleFamily_mono (sc : SC) (h : S ⊆ T) : simpleFamily sc S ≤ simpleFamily sc T :=
  simpleFamily_le fun _ hu k ↦ (simple_in_family sc k _).mpr (h hu)

theorem simple_insert (sc : SC) (h : SimpleGraph U) (S : Set Directions) :
    simpleFamily sc (insert U S) = generated sc h.1 ⊔ simpleFamily sc S := by
  refine le_antisymm (simpleFamily_le ?_) (sup_le
    ((simple_in_family sc h _).mpr (mem_insert ..)) (simpleFamily_mono _ (subset_insert ..)))
  intro W hw k
  rcases mem_insert_iff.mp hw with rfl | hw
  · exact le_sup_left
  · exact ((simple_in_family sc k _).mpr hw).trans le_sup_right

theorem simple_family_disjoint (sc : SC) (h : Disjoint S T) :
    simpleFamily sc S ⊓ simpleFamily sc T = ⊥ := by
  apply le_bot_iff.mp
  apply domain_frame
  rintro _ ⟨V, hv, k, rfl⟩
  have hn : ¬ generated sc k.1 ≤ simpleFamily sc S :=
    fun ha ↦ Set.disjoint_left.mp h ((simple_in_family sc k S).mp ha) hv
  obtain ⟨Z, hz, hm⟩ := (simple_node sc k).2
  have hZ := domain_local k.1 hz.le
  rw [simple_trace k hz.not_ge, graphClosure_bot] at hZ
  exact (hm _ (lt_of_le_not_ge inf_le_right (fun hk ↦ hn (hk.trans inf_le_left)))).trans hZ.le

theorem simple_family_inter (sc : SC) (S T : Set Directions) :
    simpleFamily sc S ⊓ simpleFamily sc T = simpleFamily sc (S ∩ T) := by
  refine le_antisymm ?_ (le_inf (simpleFamily_mono _ inter_subset_left)
    (simpleFamily_mono _ inter_subset_right))
  apply domain_frame
  rintro _ ⟨V, hv, k, rfl⟩
  by_cases hx : generated sc k.1 ≤ simpleFamily sc S
  · exact inf_le_right.trans ((simple_in_family sc k _).mpr
      ⟨(simple_in_family sc k _).mp hx, hv⟩)
  have he := domain_local k.1 (show simpleFamily sc S ⊓ generated sc k.1 ≤
    generated sc k.1 from inf_le_right)
  rw [simple_trace k (fun h ↦ hx (h.trans inf_le_left)), graphClosure_bot] at he
  exact (show simpleFamily sc S ⊓ generated sc k.1 ≤ ⊥ from he.le).trans bot_le

theorem simple_sum (sc : SC) (hs : S.Finite) (h : ∀ U ∈ S, SimpleGraph U) :
    LeastGraph (simpleFamily sc S) (sSup S) ∧
    ∀ X : Domain sc, (∀ U ∈ S, ∀ k : SimpleGraph U, ¬ generated sc k.1 ≤ X) →
      traceIn (sSup S) X.val = ⊥ := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    have he : simpleFamily sc ∅ = ⊥ :=
      le_bot_iff.mp (simpleFamily_le fun _ hu ↦ hu.elim)
    rw [he, sSup_empty]
    exact ⟨⟨⟨balanced_bot, graphClosure_bot.symm⟩, fun _ _ ↦ bot_le⟩,
      fun _ _ ↦ le_bot_iff.mp inf_le_left⟩
  | @insert V S hn _ ih =>
    have k := h V (mem_insert ..)
    obtain ⟨hl, ht⟩ := ih fun U hu ↦ h U (mem_insert_of_mem _ hu)
    rw [simple_insert sc k, sSup_insert]
    refine ⟨least_sum (simple_least sc k) hl, fun X hX ↦ ?_⟩
    have hm : ¬ generated sc k.1 ≤ X ⊔ simpleFamily sc S := by
      intro he
      rcases node_binary (simple_node sc k) he with hx | hy
      · exact hX _ (mem_insert ..) k hx
      · exact hn ((simple_in_family sc k S).mp hy)
    have h₁ := simple_trace k hm
    have h₂ := ht X fun U hu ↦ hX U (mem_insert_of_mem _ hu)
    have hY : (sSup S) ≤ space (simpleFamily sc S).val := by
      rw [hl.1.2]
      exact space_graphClosure _
    apply le_bot_iff.mp
    intro a ha
    obtain ⟨b, hb, c, hc, he⟩ := mem_sup.mp ha.1
    have hi : b ∈ (X ⊔ simpleFamily sc S).val := by
      rw [eq_sub_of_add_eq he]
      exact (X ⊔ simpleFamily sc S).val.sub_mem
        ((show X ≤ X ⊔ simpleFamily sc S from le_sup_left) ha.2)
        ((show simpleFamily sc S ≤ X ⊔ simpleFamily sc S from le_sup_right) (hY hc))
    have hzero : b = 0 := by simpa using h₁.le ⟨hb, hi⟩
    rw [hzero, zero_add] at he
    exact h₂.le ⟨he ▸ hc, ha.2⟩

theorem simple_joint (sc : SC) (hs : S.Finite) (h : ∀ U ∈ S, SimpleGraph U)
    (X : Domain sc) (hn : ∀ U ∈ S, ∀ k : SimpleGraph U, ¬ generated sc k.1 ≤ X) :
    graphOf (sSup S) ⊓ X.val = Qbar ∧ PreservesRank (graphOf (sSup S)) X.val := by
  obtain ⟨hl, ht⟩ := simple_sum sc hs h
  have he : graphOf (sSup S) ⊓ X.val = graphOf ⊥ := by
    rw [covered_inter_graph sc hl.1.1 X.covered X.closed X.expLog, ht X hn]
  refine ⟨he.trans graphOf_bot, fun ι z hz hi ↦ ?_⟩
  apply covered_ranks sc hl.1.1 X.covered he.le _ z hz
  rw [graphOf_bot]
  exact hi.extendScalars _

theorem simple_joint_bounded (hs : S.Finite) (h : ∀ U ∈ S, SimpleGraph U)
    (hr : ∀ U ∈ S, r < dimQ U) (hd : Disjoint S T)
    (hn : ∀ U ∈ S, ∀ k : SimpleGraph U, ¬ generated sc k.1 ≤ X) :
    PreservesRank (graphOf (sSup S)) (boundedDomain (X ⊔ simpleFamily sc T) r).val := by
  apply (simple_joint sc hs h _ ?_).2
  intro U hu k hk
  rcases (simple_bounded k _ _).mp hk with hx | hi
  · rcases node_binary (simple_node sc k) hx with hx | ht
    · exact hn U hu k hx
    · exact Set.disjoint_left.mp hd hu ((simple_in_family sc k T).mp ht)
  · exact (hr U hu).not_ge hi

end ExactResults.LiouvillianJoint
