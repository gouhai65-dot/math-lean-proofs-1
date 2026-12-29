module

public import ExactResults.LiouvillianObservation

/-!
# Additivity for arbitrary observations from different graph layers

The observation sets may include products and algebraic functions of both
kinds of coordinates. The small predecessor fields are already available.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianReadings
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
open ExactResults.LiouvillianObservation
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

open Algebra Cardinal Set

variable {B F K H : CField} {s t : Set ℂ} {ι : Type}

theorem rank_inside_hull (K : CField) (s : Set ℂ) :
    ∃ (κ : Type) (x : κ → ℂ), #κ = relativeRank K s ∧
      range x ⊆ hull K s ∧ AlgebraicIndependent K x := by
  let E := IntermediateField.adjoin K s
  obtain ⟨κ, v, hv⟩ := exists_isTranscendenceBasis' K E
  refine ⟨κ, E.val ∘ v, hv.cardinalMk_eq_trdeg, ?_, hv.1.map' E.val.injective⟩
  rintro _ ⟨i, rfl⟩
  exact mem_hull.mpr (alg_of_mem (B := E) (v i).property)

theorem rank_lower_hull {x : ι → ℂ} (hx : AlgebraicIndependent K x)
    (hm : range x ⊆ hull K s) : #ι ≤ relativeRank K s := by
  obtain ⟨κ, z, he, hz⟩ := relativeRank_basis K s
  have h : hull K s ≤ hull K (range z) := hull_le (closed_hull ..) (base_le_hull ..) hz
  rw [← trdeg_generated hx, ← he]
  exact relativeRank_le (hm.trans h)

theorem rank_union_exact (hb : B ≤ K) (hk : K ≤ H) (hf : B ≤ F)
    (cf : Closed F) (ch : Closed H) (hi : RankIndependent B F H)
    (hs : s ⊆ F) (ht : t ⊆ H) :
    relativeRank K (s ∪ t) = relativeRank B s + relativeRank K t := by
  apply le_antisymm
  · obtain ⟨α, x, hx, hs'⟩ := relativeRank_basis B s
    obtain ⟨β, y, hy, ht'⟩ := relativeRank_basis K t
    let z : α ⊕ β → ℂ := Sum.elim x y
    have hl : range x ⊆ range z := by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩
    have hr : range y ⊆ range z := by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩
    have h : s ∪ t ⊆ hull K (range z) :=
      union_subset (hs'.trans (hull_mono hb hl)) (ht'.trans (hull_mono le_rfl hr))
    simpa only [mk_sum, lift_id, hx, hy] using relativeRank_le h
  · obtain ⟨α, x, hx, sx, ix⟩ := rank_inside_hull B s
    obtain ⟨β, y, hy, ty, iy⟩ := rank_inside_hull K t
    let : Algebra K H := (IntermediateField.inclusion hk).toAlgebra
    have : IsScalarTower K H ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hr : range y ⊆ range (algebraMap H ℂ) := by
      intro a ha
      exact ⟨⟨a, hull_le ch hk ht (ty ha)⟩, rfl⟩
    have hi' := hi _ x (fun i ↦ hull_le cf hf hs (sx (mem_range_self i))) ix
    have hz := iy.sumElim_of_tower hr hi'
    have hm : range (Sum.elim x y) ⊆ hull K (s ∪ t) := by
      rintro _ ⟨(i|i), rfl⟩
      · exact hull_mono hb subset_union_left (sx (mem_range_self i))
      · exact hull_mono le_rfl subset_union_right (ty (mem_range_self i))
    simpa only [mk_sum, lift_id, hx, hy] using rank_lower_hull hz hm

/-- One entry per distinct rational span, with all of its observations. -/
structure Reading where
  prior : Directions
  source : Directions
  layer : EssentialLayer prior source
  values : Set ℂ
  inside : values ⊆ graphOf source

variable {sc : SC}

def contributes (X : Domain sc) (a : Reading) : Prop :=
  generated sc a.layer.2.1 ≤ X ∧ ¬ generated sc a.layer.1 ≤ X

theorem excludes_another {X : Domain sc} {a b : Reading} (ha : contributes X a)
    (hb : contributes X b) (hne : a.source ≠ b.source) :
    ¬ generated sc a.layer.1 ≤ generated sc b.layer.1 := by
  intro h
  have h₁ := (least_order (layer_least sc a.layer) (layer_least sc b.layer)).mp h
  have h₂ := b.layer.2.2.2.2 a.source (lt_of_le_of_ne h₁ hne) a.layer.1
  exact ha.2 ((principal_mono h₂ ..).trans hb.1)

theorem readings_add (X : Domain sc) (s : Finset Reading)
    (hc : ∀ a ∈ s, contributes X a)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a.source = b.source → a = b) :
    relativeRank X.val (s.sup Reading.values) =
      ∑ a ∈ s, relativeRank (graphOf a.prior) a.values := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sum_empty]
    apply le_bot_iff.mp
    have hu := relativeRank_le (K := X.val) (s := (⊥ : Set ℂ))
      (z := (Empty.elim : Empty → ℂ)) (empty_subset _)
    simpa using hu
  | insert a s ha ih =>
    have hc' : ∀ b ∈ s, contributes X b := fun b hb ↦ hc b (Finset.mem_insert_of_mem hb)
    have hd' : ∀ b ∈ s, ∀ c ∈ s, b.source = c.source → b = c :=
      fun b hb c h ↦ hd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem h)
    have hx := hc a (Finset.mem_insert_self ..)
    let T := {Y : Domain sc | ∃ b ∈ s, Y = generated sc b.layer.1}
    let H := X ⊔ sSup T
    have hh : ¬ generated sc a.layer.1 ≤ H := by
      intro hk
      obtain ⟨_, ⟨b, hb, rfl⟩, hle⟩ :=
        node_prime (layer_node sc a.layer) ((node_binary (layer_node sc a.layer) hk).resolve_left hx.2)
      apply excludes_another hx (hc' b hb) _ hle
      intro he
      exact ha ((hd a (Finset.mem_insert_self ..) b (Finset.mem_insert_of_mem hb) he).symm ▸ hb)
    have hs : s.sup Reading.values ⊆ H.val := by
      apply Finset.sup_le
      intro b hb
      have hle : generated sc b.layer.1 ≤ H :=
        (le_sSup (show generated sc b.layer.1 ∈ T from ⟨b, hb, rfl⟩)).trans le_sup_right
      exact b.inside.trans ((show graphOf b.source ≤ graphClosure b.source from seed_le _).trans hle)
    have hbase : graphOf a.prior ≤ X.val :=
      (show graphOf a.prior ≤ graphClosure a.prior from seed_le _).trans hx.1
    have hxH : X ≤ H := le_sup_left
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih hc' hd']
    exact rank_union_exact hbase hxH (graphOf_mono a.layer.2.2.1.le)
      (graphOf_closed _) H.closed (layer_ranks a.layer hh) a.inside hs

end ExactResults.LiouvillianReadings
