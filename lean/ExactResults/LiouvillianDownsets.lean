module

public import ExactResults.LiouvillianNodes

/-!
# The complete order of domains is the order of all lower sets

Every compact field has only finitely many join-irreducibles below it.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianDownsets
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
open ExactResults.LiouvillianDomains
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

variable {sc : SC} {X Y : Domain sc}

def pastOf (X : Domain sc) : LowerSet (Node sc) :=
  ⟨{j | j.val ≤ X}, fun a b h h' ↦ (show b.val ≤ a.val from h).trans h'⟩

def assemble (I : LowerSet (Node sc)) : Domain sc :=
  sSup (Subtype.val '' (I : Set (Node sc)))

theorem past_le : pastOf X ≤ pastOf Y ↔ X ≤ Y := by
  refine ⟨fun h ↦ ?_, fun h j hx ↦ (show j.val ≤ X from hx).trans h⟩
  by_contra hn
  obtain ⟨j, hle, h'⟩ := node_separates hn
  exact h' (h (show j ∈ pastOf X from hle))

theorem past_assemble (I : LowerSet (Node sc)) : pastOf (assemble I) = I := by
  apply SetLike.ext
  intro j
  refine ⟨fun h ↦ ?_, fun h ↦ le_sSup (mem_image_of_mem Subtype.val h)⟩
  obtain ⟨Y, ⟨k, hk, rfl⟩, hle⟩ := node_prime j.property (show j.val ≤ assemble I from h)
  exact I.lower (show j ≤ k from hle) hk

theorem assemble_past (X : Domain sc) : assemble (pastOf X) = X :=
  le_antisymm (past_le.mp (past_assemble _).le) (past_le.mp (past_assemble _).ge)

def domainOrderIso (sc : SC) : Domain sc ≃o LowerSet (Node sc) where
  toFun := pastOf
  invFun := assemble
  left_inv := assemble_past
  right_inv := past_assemble
  map_rel_iff' := past_le

theorem order_is_downsets (sc : SC) : Nonempty (Domain sc ≃o LowerSet (Node sc)) :=
  ⟨domainOrderIso sc⟩

theorem finite_past (hx : PrincipalDomain X) : (pastOf X : Set (Node sc)).Finite := by
  classical
  let p := fun n ↦ ∃ Y : Domain sc, PrincipalDomain Y ∧
    ¬ (pastOf Y : Set (Node sc)).Finite ∧ supportDim Y = n
  by_contra hn
  have hp : ∃ n, p n := ⟨_, X, hx, hn, rfl⟩
  obtain ⟨W, hw, hbad, he⟩ := Nat.find_spec hp
  have hsm : ∀ Z, Z < W → (pastOf Z : Set (Node sc)).Finite := by
    intro Z hz
    by_contra h'
    have hb := Nat.find_min' hp (show p (supportDim Z) from
      ⟨Z, principal_below hw hz.le, h', rfl⟩)
    exact (supportDim_strict hw hz).not_ge (he.le.trans hb)
  apply hbad
  by_cases hi : IsNode W
  · obtain ⟨Y, hy, hm⟩ := hi.2
    apply ((hsm Y hy).insert (⟨W, hi⟩ : Node sc)).subset
    intro j hj
    rcases (show j.val ≤ W from hj).eq_or_lt with h|h
    · exact mem_insert_iff.mpr (.inl (Subtype.ext h))
    · exact mem_insert_of_mem _ (show j ∈ pastOf Y from hm _ h)
  by_cases hb : W = ⊥
  · apply (finite_empty (α := Node sc)).subset
    intro j hj
    exact (((node_irreducible _).mp j.property).2.1
      (le_bot_iff.mp ((show j.val ≤ W from hj).trans hb.le))).elim
  obtain ⟨A, B, ha, hB, hk⟩ := domain_split hw hb hi
  apply ((hsm A ha).union (hsm B hB)).subset
  intro j hj
  exact node_binary j.property ((show j.val ≤ W from hj).trans hk.le)

theorem locally_finite_nodes (j : Node sc) : (Set.Iic j).Finite :=
  finite_past j.property.1

theorem finite_below (hx : PrincipalDomain X) : (Set.Iic X).Finite := by
  let f := fun Y : Domain sc ↦ (pastOf Y : Set (Node sc))
  have hi : Function.Injective f := fun _ _ h ↦
    (domainOrderIso sc).injective (SetLike.ext' h)
  exact Set.Finite.of_finite_image
    ((finite_past hx).powerset.subset (by
      rintro _ ⟨Y, hy, rfl⟩
      exact (show pastOf Y ≤ pastOf X from past_le.mpr hy))) hi.injOn

end ExactResults.LiouvillianDownsets
