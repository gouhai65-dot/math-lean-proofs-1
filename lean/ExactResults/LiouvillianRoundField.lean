module

public import ExactResults.LiouvillianGraphJoin

/-!
# Actual complex fields of parallel balanced extensions

Each round takes *all* extensions of the given width over subgraphs in the
old field, then closes under ordinary operations. The equivalence with
isolated analytic systems is a separate mathematical result.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRoundField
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

def admissible (K : CField) (i : ℕ) (V : Directions) : Prop :=
  Balanced V ∧ ∃ W, Balanced W ∧ W ≤ V ∧ graphOf W ≤ K ∧ dimQ V ≤ dimQ W + i

def roundField (K : CField) (i : ℕ) : CField := graphJoin (admissible K i)

def scheduleField (s : List ℕ) : CField := runSchedule roundField L s

variable {U V W : Directions} {K F : CField} {sc : SC} {hu : Balanced U}
  {x : Block sc hu} {i j : ℕ}

theorem admissible_mono (hle : K ≤ F) (hij : i ≤ j) (h : admissible K i V) :
    admissible F j V := by
  obtain ⟨hv, W, hw, h, h', hm⟩ := h
  exact ⟨hv, W, hw, h, h'.trans hle, by omega⟩

theorem round_mono (hle : K ≤ F) (hij : i ≤ j) : roundField K i ≤ roundField F j :=
  graphJoin_le (closed_closure _) (expLogClosed_closure _)
    fun _ h ↦ le_graphJoin (admissible_mono hle hij h)

theorem round_covered (sc : SC) (K : CField) (i : ℕ) : Covered (roundField K i) :=
  graphJoin_covered sc fun _ h ↦ h.1

theorem le_round (h : Covered K) (i : ℕ) : K ≤ roundField K i := by
  intro a ha
  obtain ⟨V, hv, ht, hle⟩ := h {a} (finite_singleton _) (singleton_subset_iff.mpr ha)
  exact le_graphJoin (P := admissible K i)
    ⟨hv, V, hv, le_rfl, hle, Nat.le_add_right ..⟩ (singleton_subset_iff.mp ht)

theorem round_zero (hc : Closed K) (he : ExpLogClosed K) (h : Covered K) :
    roundField K 0 = K := by
  refine le_antisymm (graphJoin_le hc he ?_) (le_round h _)
  rintro V ⟨hv, W, hw, hle, ht, hd⟩
  have hm : V ≤ W := by
    by_contra hn
    exact (dimQ_strict hv hw (lt_of_le_not_ge hle hn)).not_ge hd
  exact (graphOf_mono hm).trans ht

theorem project_admissible (h : graphOf U ⊓ K = graphOf x.val)
    (hv : admissible K i V) : U ⊓ V ≤ (batch (ordinary sc hu) blockRank x i).val := by
  obtain ⟨hv, W, hw, hwv, hk, hd⟩ := hv
  let z : Block sc hu := ⟨U ⊓ V, (balanced_sum_inter sc hu hv).2.1, inf_le_left⟩
  have hwx : W ⊓ z.val ≤ x.val := by
    apply (graphOf_order sc x.balanced).mp
    exact (le_inf (graphOf_mono (inf_le_right.trans z.below))
      ((graphOf_mono inf_le_left).trans hk)).trans h.le
  have h₁ := dimQ_mono (show W ⊔ z.val ≤ V from sup_le hwv inf_le_right) hv
  have h₂ := dimQ_mono (show W ⊓ z.val ≤ (x ⊓ z).val from le_inf hwx inf_le_right)
    (x ⊓ z).balanced
  have h₃ := dimQ_modular sc hw z.balanced
  have h₄ := block_rank_modular x z
  have hcost : blockRank (x ⊔ z) ≤ blockRank x + i := by
    unfold blockRank at *
    omega
  exact (show z ≤ batch (ordinary sc hu) blockRank x i from le_sup_right.trans
    (le_batch_of_cost _ _ le_sup_left hcost))

theorem round_exact (h : graphOf U ⊓ K = graphOf x.val) (i : ℕ) :
    graphOf U ⊓ roundField K i = graphOf (batch (ordinary sc hu) blockRank x i).val := by
  refine le_antisymm
    (graphJoin_project sc hu (show SaturatedIn (batch (ordinary sc hu) blockRank x i).val U
      from batch_closed (ordinary sc hu) blockRank x i)
      (fun _ h ↦ h.1) (fun _ hv ↦ project_admissible h hv))
    (le_inf (graphOf_mono (batch (ordinary sc hu) blockRank x i).below) ?_)
  let s := {z : Block sc hu | x ≤ z ∧ blockRank z ≤ blockRank x + i}
  have hle : (sSup s).val ≤ space (roundField K i) := by
    rw [block_sSup_val]
    apply sSup_le
    rintro _ ⟨z, hz, rfl⟩
    have hm : admissible K i z.val :=
      ⟨z.balanced, x.val, x.balanced, hz.1, h.ge.trans inf_le_right, hz.2⟩
    exact fun _ ha ↦ le_graphJoin hm (graphOf_pair ha).1
  have ht : graphOf (saturate U (sSup s).val) ≤ graphClosure (sSup s).val :=
    trace_field_le (closed_closure _) (expLogClosed_closure _)
  exact ht.trans (graphClosure_le (closed_closure _) (expLogClosed_closure _) hle)

def startBlock (sc : SC) (hu : Balanced U) : Block sc hu := ordinary sc hu ⊥

def scheduleBlock (sc : SC) (hu : Balanced U) (s : List ℕ) : Block sc hu :=
  runSchedule (batch (ordinary sc hu) blockRank) (startBlock sc hu) s

theorem graphClosure_bot : graphClosure ⊥ = L := by
  rw [graphClosure, graphOf_bot]
  exact le_antisymm (closure_minimal (closed_closure _) (expLogClosed_closure _) qbar_le_L)
    (closure_mono (empty_subset _))

theorem start_exact (sc : SC) (hu : Balanced U) :
    graphOf U ⊓ L = graphOf (startBlock sc hu).val := by
  rw [← graphClosure_bot]
  exact trace_graphClosure sc hu balanced_bot bot_le

theorem run_exact (h : graphOf U ⊓ K = graphOf x.val) (s : List ℕ) :
    graphOf U ⊓ runSchedule roundField K s =
      graphOf (runSchedule (batch (ordinary sc hu) blockRank) x s).val := by
  induction s generalizing x K with
  | nil => exact h
  | cons i s ih => exact ih (round_exact h i)

theorem schedule_exact (sc : SC) (hu : Balanced U) (s : List ℕ) :
    graphOf U ⊓ scheduleField s = graphOf (scheduleBlock sc hu s).val :=
  run_exact (start_exact sc hu) s

end ExactResults.LiouvillianRoundField
