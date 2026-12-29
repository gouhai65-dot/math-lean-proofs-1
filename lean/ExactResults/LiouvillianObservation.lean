module

public import ExactResults.LiouvillianStrength
public import ExactResults.LiouvillianLayer

/-!
# Exact rank for a subspace of the additive coordinates

If all graph coordinates are algebraic over the additive coordinates,
every collection of observed rational rows contributes exactly its rank
modulo the old field. The collection itself need not be balanced.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianObservation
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
open ExactResults.LiouvillianLayer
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
open ExactResults.LiouvillianRelativeRank
open ExactResults.LiouvillianRoundField
open ExactResults.LiouvillianSchedule
open ExactResults.LiouvillianScheduleField
open ExactResults.LiouvillianShift
open ExactResults.LiouvillianSimple
open ExactResults.LiouvillianStrength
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

open Cardinal Algebra Submodule Set

def AdditiveGraph (U : Directions) : Prop :=
  Balanced U ∧ graphOf U ≤ hull Qbar (U : Set ℂ)

variable {sc : SC} {K : CField} {D U V W S : Directions} {X : Domain sc}

theorem inside_complement (h : S ≤ U) :
    ∃ W : Directions, W ≤ U ∧ S ⊔ W = U ∧
      Module.rank ℚ S + Module.rank ℚ W = Module.rank ℚ U := by
  obtain ⟨P, hp⟩ := S.exists_isCompl
  have hu : S ⊔ (P ⊓ U) = U := by
    refine le_antisymm (sup_le h inf_le_right) fun a ha ↦ ?_
    obtain ⟨b, hb, c, hc, he⟩ := mem_sup.mp (hp.sup_eq_top.ge (show a ∈ (⊤ : Directions) from trivial))
    have hcu : c ∈ U := by
      rw [eq_sub_of_add_eq ((add_comm c b).trans he)]
      exact U.sub_mem ha (h hb)
    exact mem_sup.mpr ⟨b, hb, c, ⟨hc, hcu⟩, he⟩
  have hzero : S ⊓ (P ⊓ U) = ⊥ := by rw [← inf_assoc, hp.inf_eq_bot, bot_inf_eq]
  refine ⟨_, inf_le_right, hu, ?_⟩
  have hi := Submodule.rank_sup_add_rank_inf_eq S (P ⊓ U)
  rw [hu, hzero, rank_bot, add_zero] at hi
  exact hi.symm

theorem observed_upper (K : CField) (S : Directions) :
    relativeRank K (S : Set ℂ) + Module.rank ℚ (traceIn S K) ≤ Module.rank ℚ S := by
  obtain ⟨W, _, he, hd⟩ := inside_complement (show traceIn S K ≤ S from inf_le_left)
  obtain ⟨ι, z, _, hz, hr⟩ := directions_basis W
  have hW : W ≤ space (hull K (range z)) := by
    rw [← hz]
    exact span_le.mpr (subset_hull ..)
  have hS : S ≤ space (hull K (range z)) :=
    he.ge.trans (sup_le (fun _ ha ↦ base_le_hull _ _ ha.2) hW)
  rw [add_comm, ← hd]
  exact add_le_add le_rfl ((relativeRank_le (s := (S : Set ℂ)) hS).trans hr.le)

theorem observed_completion (h : AdditiveGraph U)
    (hU : U ≤ S ⊔ traceIn U K ⊔ W) :
    relativeRank K (graphOf U : Set ℂ) ≤ relativeRank K (S : Set ℂ) + Module.rank ℚ W := by
  obtain ⟨ι, z, he, hz⟩ := relativeRank_basis K (S : Set ℂ)
  obtain ⟨κ, w, _, hw, hr⟩ := directions_basis W
  let v : ι ⊕ κ → ℂ := Sum.elim z w
  let F := hull K (range v)
  have h₁ : S ≤ space F := by
    have hh : hull K (range z) ≤ F := hull_mono le_rfl (by
      rintro _ ⟨i, rfl⟩
      exact ⟨.inl i, rfl⟩)
    exact hz.trans hh
  have h₂ : W ≤ space F := by
    rw [← hw]
    refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact subset_hull _ _ (show w i ∈ range v from ⟨.inr i, rfl⟩)
  have h₃ : U ≤ space F :=
    hU.trans (sup_le (sup_le h₁ (fun _ ha ↦ base_le_hull _ _ ha.2)) h₂)
  have h₄ : graphOf U ≤ F := h.2.trans (hull_le (closed_hull ..) (qbar_le (closed_hull ..)) h₃)
  have hb := relativeRank_le (K := K) (z := v) (s := (graphOf U : Set ℂ)) h₄
  simpa only [mk_sum, lift_id, he, hr] using hb

theorem observed_rank (h : AdditiveGraph U) (hs : S ≤ U) (X : Domain sc) :
    relativeRank X.val (S : Set ℂ) + Module.rank ℚ (traceIn S X.val) = Module.rank ℚ S := by
  refine le_antisymm (observed_upper ..) ?_
  let T := traceIn U X.val
  have ht : T ≤ U := inf_le_left
  have hu : S ⊔ T ≤ U := sup_le hs ht
  obtain ⟨W, hw, he, hd⟩ := inside_complement hu
  have hm := (domain_strong X U h.1.1).trans (add_le_add
    (observed_completion h (S := S) (K := X.val) he.ge) le_rfl)
  have h₁ : Module.rank ℚ (S ⊔ T : Directions) ≤
      relativeRank X.val (S : Set ℂ) + Module.rank ℚ T := by
    apply (add_le_add_iff_of_lt_aleph0 ((rank_mono hw).trans_lt h.1.1)).mp
    rw [hd, add_right_comm]
    exact hm
  have hi : S ⊓ T = traceIn S X.val := by
    unfold T traceIn
    rw [← inf_assoc, inf_eq_left.mpr hs]
  apply (add_le_add_iff_of_lt_aleph0 ((rank_mono ht).trans_lt h.1.1)).mp
  rw [← Submodule.rank_sup_add_rank_inf_eq, hi, add_right_comm _ _ (Module.rank ℚ T)]
  exact add_le_add h₁ le_rfl

theorem additive_join (sc : SC) (hu : AdditiveGraph U) (hv : AdditiveGraph V) :
    AdditiveGraph (U ⊔ V) := by
  refine ⟨(balanced_sum_inter sc hu.1 hv.1).1, ?_⟩
  rw [graphOf_sup]
  exact hull_le (closed_hull ..)
    (hv.2.trans (hull_mono le_rfl (show (V : Set ℂ) ⊆ (↑(U ⊔ V : Directions)) from (show V ≤ U ⊔ V from le_sup_right))))
    (hu.2.trans (hull_mono le_rfl (show (U : Set ℂ) ⊆ (↑(U ⊔ V : Directions)) from (show U ≤ U ⊔ V from le_sup_left))))

theorem layer_observed_rank (h : EssentialLayer D U) (ha : AdditiveGraph U) (hs : S ≤ U)
    (hd : generated sc h.2.1 ≤ X) (hn : ¬ generated sc h.1 ≤ X) :
    relativeRank X.val (S : Set ℂ) + Module.rank ℚ (S ⊓ D : Directions) = Module.rank ℚ S := by
  have ht : S ⊓ D = traceIn S X.val := by
    rw [← layer_trace h hd hn]
    unfold traceIn
    rw [← inf_assoc, inf_eq_left.mpr hs]
  rw [ht]
  exact observed_rank ha hs X

end ExactResults.LiouvillianObservation
