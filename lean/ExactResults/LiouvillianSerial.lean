module

public import ExactResults.LiouvillianLayer

/-!
# Serial width from any old field

Every missing node has to be reached at a single round. Its best possible
cost is evaluated at its own strict past. Conversely these same costs
suffice, with a uniform bound on the number of rounds for compact targets.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianSerial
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

variable {sc : SC} {X Y Z P : Domain sc} {U : Directions} {r m : ℕ}

def StrictPast (P Y : Domain sc) : Prop :=
  P < Y ∧ ∀ Z, Z < Y → Z ≤ P

def passesBudget (X Y : Domain sc) (r : ℕ) : Prop :=
  ∀ Z : Domain sc, IsNode Z → Z ≤ Y → ¬ Z ≤ X →
    ∀ P U, StrictPast P Z → LeastGraph Z U → graphCost P U ≤ r

theorem graphCost_restrict (h : LeastGraph Y U) (X : Domain sc) :
    graphCost (Y ⊓ X) U = graphCost X U := by
  have he : traceIn U (Y ⊓ X).val = traceIn U X.val := by
    have hm : U ≤ space Y.val := by rw [h.1.2]; exact space_graphClosure _
    exact le_antisymm (fun _ hn ↦ ⟨hn.1, hn.2.2⟩)
      (fun _ hn ↦ ⟨hn.1, hm hn.1, hn.2⟩)
  rw [graphCost, graphCost, he]

theorem graphCost_from_past (h : LeastGraph Y U) (hp : StrictPast P Y)
    (hn : ¬ Y ≤ X) : graphCost P U ≤ graphCost X U := by
  have hl := hp.2 _ (lt_of_le_not_ge (show Y ⊓ X ≤ Y from inf_le_left)
    fun he ↦ hn (he.trans inf_le_right))
  exact (graphCost_anti h.1.1 hl).trans (graphCost_restrict h X).le

theorem serial_necessary (hy : IsNode Y) (hp : StrictPast P Y) (hu : LeastGraph Y U)
    (hn : ¬ Y ≤ X) (s : List ℕ) (hs : ∀ i ∈ s, i ≤ r) (h : Y ≤ execute X s) :
    graphCost P U ≤ r := by
  induction s generalizing X with
  | nil => exact (hn h).elim
  | cons i s ih =>
    by_cases he : Y ≤ nextDomain X i
    · exact (graphCost_from_past hu hp hn).trans
        (((node_exact_cost hy hu).mp he).trans (hs i (List.mem_cons_self ..)))
    · exact ih he (fun j hj ↦ hs j (List.mem_cons_of_mem _ hj)) h

theorem passesBudget_of_bounded (h : Y ≤ boundedDomain X r) : passesBudget X Y r := by
  intro Z hz hz' hn P U hp hu
  obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := node_prime hz (hz'.trans h)
  exact serial_necessary hz hp hu hn s hs he

def uniformRounds (X : Domain sc) (r : ℕ) : ℕ → Domain sc
  | 0 => X
  | m + 1 => nextDomain (uniformRounds X r m) r

theorem uniform_execute (X : Domain sc) (r m : ℕ) :
    uniformRounds X r m = execute X (List.replicate m r) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [uniformRounds, ih, List.replicate_succ']
    simp only [execute, runSchedule, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem initial_uniform (X : Domain sc) (r m : ℕ) : X ≤ uniformRounds X r m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    exact ih.trans (show uniformRounds X r m ≤ nextDomain (uniformRounds X r m) r from
      le_round (uniformRounds X r m).covered r)

theorem uniform_bounded (X : Domain sc) (r m : ℕ) :
    uniformRounds X r m ≤ boundedDomain X r := by
  apply le_sSup
  exact ⟨List.replicate m r, fun i hi ↦ (List.mem_replicate.mp hi).2.le, uniform_execute ..⟩

theorem passesBudget_mono (h : passesBudget X Y r) (hle : Z ≤ Y) :
    passesBudget X Z r :=
  fun W hw hw' ↦ h W hw (hw'.trans hle)

theorem serial_sufficient (hy : PrincipalDomain Y) (h : passesBudget X Y r)
    (hm : supportDim Y ≤ m) : Y ≤ uniformRounds X r m := by
  induction m generalizing Y with
  | zero =>
    by_contra hn
    obtain ⟨j, hj, _⟩ := node_separates hn
    obtain ⟨P, hp, _⟩ := j.property.2
    have hl := (supportDim_strict j.property.1 hp).trans_le ((supportDim_le hy hj).trans hm)
    exact Nat.not_lt_zero _ hl
  | succ m ih =>
    by_contra hn
    obtain ⟨j, hj, hn'⟩ := node_separates hn
    obtain ⟨P, hp⟩ := j.property.2
    have hl := (supportDim_strict j.property.1 hp.1).trans_le ((supportDim_le hy hj).trans hm)
    have he := hp.1.le.trans hj
    have hP := ih (principal_below hy he) (passesBudget_mono h he) (Nat.le_of_lt_succ hl)
    obtain ⟨U, hu⟩ := least_graph_exists j.property.1
    have hc := h _ j.property hj (fun hs ↦ hn' (hs.trans (initial_uniform ..))) P U hp hu
    exact hn' ((node_exact_cost j.property hu).mpr ((graphCost_anti hu.1.1 hP).trans hc))

theorem serial_exact (X Y : Domain sc) (r : ℕ) :
    Y ≤ boundedDomain X r ↔ passesBudget X Y r := by
  refine ⟨passesBudget_of_bounded, fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨j, hj, hn'⟩ := node_separates hn
  exact hn' ((serial_sufficient j.property.1 (passesBudget_mono h hj) le_rfl).trans
    (uniform_bounded ..))

theorem serial_finite (hy : PrincipalDomain Y) (X : Domain sc) (r : ℕ) :
    Y ≤ boundedDomain X r ↔ Y ≤ execute X (List.replicate (supportDim Y) r) := by
  rw [← uniform_execute]
  exact ⟨fun h ↦ serial_sufficient hy (passesBudget_of_bounded h) le_rfl,
    fun h ↦ h.trans (uniform_bounded ..)⟩

end ExactResults.LiouvillianSerial
