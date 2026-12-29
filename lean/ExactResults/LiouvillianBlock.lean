module

public import ExactResults.LiouvillianNoDiagonal
public import ExactResults.LiouvillianDiamond

/-!
# The lattice of balanced directions in a finite graph

The carrier may be infinite. Completeness uses a bound on the rational
dimension. The operations on the underlying spaces are actual sums and
intersections of rational subspaces of the complex numbers.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianBlock
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianBatchRank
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
open ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianMixedPower
open ExactResults.LiouvillianNoDiagonal
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianProjection
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianSchedule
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

structure Block (_sc : SC) {U : Directions} (_hu : Balanced U) where
  val : Directions
  balanced : Balanced val
  below : val ≤ U

variable {U : Directions} {sc : SC} {hu : Balanced U}

theorem block_injective : Function.Injective (Block.val (U := U) (_sc := sc) (_hu := hu)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  cases h
  rfl

instance block_order : PartialOrder (Block sc hu) := PartialOrder.lift Block.val block_injective

def blockRank (x : Block sc hu) := dimQ x.val

theorem blockRank_strict : StrictMono (blockRank (U := U) (sc := sc) (hu := hu)) :=
  fun x y h ↦ dimQ_strict y.balanced x.balanced h

theorem balanced_sSup (sc : SC) (hu : Balanced U) (s : Set Directions)
    (hs : ∀ V ∈ s, Balanced V) (hle : ∀ V ∈ s, V ≤ U) : Balanced (sSup s) := by
  classical
  let P := fun k ↦ ∃ V, Balanced V ∧ V ≤ sSup s ∧ dimQ V = k
  have hp : P (dimQ ⊥) := ⟨⊥, balanced_bot, bot_le, rfl⟩
  obtain ⟨V, hv, hv', he⟩ := Nat.findGreatest_spec (P := P) (dimQ_mono bot_le hu) hp
  have htop : sSup s ≤ V := by
    apply sSup_le
    intro W hw
    by_contra hn
    have hlt : V < V ⊔ W := lt_of_le_not_ge le_sup_left fun h ↦ hn (le_sup_right.trans h)
    have hm := (balanced_sum_inter sc hv (hs W hw)).1
    have h' : V ⊔ W ≤ sSup s := sup_le hv' (le_sSup hw)
    have hp' : P (dimQ (V ⊔ W)) := ⟨V ⊔ W, hm, h', rfl⟩
    have hbound := Nat.le_findGreatest (dimQ_mono (h'.trans (sSup_le hle)) hu) hp'
    exact (dimQ_strict hm hv hlt).not_ge (by rwa [he])
  rwa [le_antisymm htop hv']

instance block_supSet : SupSet (Block sc hu) where
  sSup s := ⟨sSup (Block.val '' s),
    balanced_sSup sc hu _ (by rintro _ ⟨x, -, rfl⟩; exact x.balanced)
      (by rintro _ ⟨x, -, rfl⟩; exact x.below),
    sSup_le (by rintro _ ⟨x, -, rfl⟩; exact x.below)⟩

theorem block_isLUB (s : Set (Block sc hu)) : IsLUB s (sSup s) :=
  ⟨fun x hx ↦ le_sSup (s := Block.val '' s) (mem_image_of_mem _ hx),
    fun _ h ↦ sSup_le (s := Block.val '' s) (by rintro _ ⟨x, hx, rfl⟩; exact h hx)⟩

instance block_lattice : CompleteLattice (Block sc hu) where
  __ := completeLatticeOfSup _ block_isLUB
  top := ⟨U, hu, le_rfl⟩
  le_top x := x.below
  bot := ⟨⊥, balanced_bot, bot_le⟩
  bot_le x := (bot_le : ⊥ ≤ x.val)
  sup x y := ⟨x.val ⊔ y.val, (balanced_sum_inter sc x.balanced y.balanced).1,
    sup_le x.below y.below⟩
  le_sup_left x y := (le_sup_left : x.val ≤ x.val ⊔ y.val)
  le_sup_right x y := (le_sup_right : y.val ≤ x.val ⊔ y.val)
  sup_le x y z h k := (show x.val ⊔ y.val ≤ z.val from sup_le h k)
  inf x y := ⟨x.val ⊓ y.val, (balanced_sum_inter sc x.balanced y.balanced).2.1,
    inf_le_left.trans x.below⟩
  inf_le_left x y := (inf_le_left : x.val ⊓ y.val ≤ x.val)
  inf_le_right x y := (inf_le_right : x.val ⊓ y.val ≤ y.val)
  le_inf x y z h k := (show x.val ≤ y.val ⊓ z.val from le_inf h k)

instance block_modular : IsModularLattice (Block sc hu) where
  sup_inf_le_assoc_of_le {x} y {z} h := (sup_inf_assoc_of_le y.val (show x.val ≤ z.val from h)).le

theorem block_rank_modular (x y : Block sc hu) :
    blockRank (x ⊔ y) + blockRank (x ⊓ y) = blockRank x + blockRank y :=
  dimQ_modular sc x.balanced y.balanced

theorem block_sSup_val (s : Set (Block sc hu)) :
    (sSup s).val = sSup (Block.val '' s) := rfl

theorem saturate_isFixed (hu : Balanced U) (sc : SC) (x : Block sc hu) :
    SaturatedIn x.val U ↔ saturate U x.val = x.val := by
  refine ⟨fun h ↦ le_antisymm ?_ (le_inf x.below (space_graphClosure _)), fun he ↦ ?_⟩
  · intro a ha
    have ht : a ∈ graphOf x.val := (saturated_inter sc hu x.balanced x.below h).le
      ⟨(graphOf_pair ha.1).1, ha.2⟩
    exact h a ha.1 (.inl ht)
  · have hh : SaturatedIn (saturate U x.val) U :=
      saturated_trace (closed_closure _) (expLogClosed_closure _)
    rwa [he] at hh

def ordinary (sc : SC) (hu : Balanced U) : ClosureOperator (Block sc hu) where
  toFun x := ⟨saturate U x.val, balanced_saturate sc hu x.balanced x.below, inf_le_left⟩
  monotone' := fun _ _ h ↦ inf_le_inf_left _ (show space _ ≤ space _ from
    fun _ hx ↦ graphClosure_mono h hx)
  le_closure' x := le_inf x.below (space_graphClosure _)
  idempotent' x := by
    apply block_injective
    exact (saturate_isFixed hu sc
      ⟨_, balanced_saturate sc hu x.balanced x.below, inf_le_left⟩).mp
      (saturated_trace (closed_closure _) (expLogClosed_closure _))
  IsClosed x := SaturatedIn x.val U
  isClosed_iff := by
    intro x
    exact (saturate_isFixed hu sc x).trans ⟨fun h ↦ block_injective h, fun h ↦ congrArg Block.val h⟩

end ExactResults.LiouvillianBlock
