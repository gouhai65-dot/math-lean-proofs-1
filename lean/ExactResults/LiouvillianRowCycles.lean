module

public import ExactResults.LiouvillianRowPaths

/-!
# Missing directions propagate to a missing cycle

For a balanced space saturated in a finite table, every missing row
leads to a cycle that has not been reached. This identifies the ordinary
trace by a finite intersection of kernels, even for closures in ℂ.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianRowCycles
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
open ExactResults.LiouvillianRowField
open ExactResults.LiouvillianRowPaths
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

open Relation Set Submodule

variable {U V W : Directions} {ι : Type} {i j k : ι} {a : ℂ} {A B : Set ι}

theorem finite_successor_loop [Finite ι] (R : ι → ι → Prop) (P : ι → Prop)
    (hs : ∀ i, P i → ∃ j, R i j ∧ P j) (hi : P i) :
    ∃ j, TransGen R i j ∧ TransGen R j j ∧ P j := by
  have ht : ∀ i : {i // P i}, ∃ j : {i // P i}, R i.val j.val := by
    intro u
    obtain ⟨j, e, hj⟩ := hs u.val u.property
    exact ⟨⟨j, hj⟩, e⟩
  choose f hf using ht
  let v : ℕ → {i // P i} := fun n ↦ f^[n] ⟨i, hi⟩
  have h : ∀ n, R (v n).val (v (n + 1)).val := by
    intro n
    unfold v
    rw [Function.iterate_succ_apply']
    exact hf _
  have hp : ∀ l m, l < m → TransGen R (v l).val (v m).val := by
    intro l m hl
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases he : l = m
      · subst l
        exact .single (h m)
      · exact .tail (ih (by omega)) (h m)
  obtain ⟨l, m, hlt, he⟩ : ∃ l m, l < m ∧ v l = v m := by
    obtain ⟨l, m, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨l, m, hlt, he⟩
    · exact ⟨m, l, hgt, he.symm⟩
  refine ⟨(v m).val, hp 0 m (by omega), ?_, (v m).property⟩
  exact he ▸ hp l m hlt

variable (T : RowTable U ι)

theorem row_missing_step (sc : SC) (hv : V ≤ U) (hb : Balanced V) (hs : SaturatedIn V U)
    (hi : T.row i ∉ V) : ∃ j, rowEdge T i j ∧ T.row j ∉ V := by
  by_contra hn
  apply hi
  apply (table_saturated T sc hv hb).mp hs _ (T.inside i)
  intro j hj
  by_contra h
  exact hn ⟨j, hj, h⟩

variable [Finite ι]

theorem row_missing_cycle (sc : SC) (hv : V ≤ U) (hb : Balanced V) (hs : SaturatedIn V U)
    (hi : T.row i ∉ V) : ∃ j, rowPath T i j ∧ rowPath T j j ∧ j ∉ rowPast T V := by
  obtain ⟨j, p, q, hj⟩ := finite_successor_loop (rowEdge T) (fun k ↦ T.row k ∉ V)
    (fun _ ↦ row_missing_step T sc hv hb hs) hi
  exact ⟨j, p, q, fun h ↦ hj ((table_balance T sc hv).mp hb _ h.1)⟩

theorem row_window_exact (sc : SC) (hv : V ≤ U) (hb : Balanced V) (hs : SaturatedIn V U) :
    rowWindow T (rowPast T V) = V := by
  refine le_antisymm ?_ (row_le_window T sc hv hb)
  intro a ha
  obtain ⟨hu, hh⟩ := (row_window_mem T).mp ha
  apply (table_saturated T sc hv hb).mp hs a hu
  intro i hi
  by_contra hn
  obtain ⟨j, p, q, hj⟩ := row_missing_cycle T sc hv hb hs hn
  exact hj (hh i hi j p q)

omit [Finite ι] in
theorem row_past_trace (sc : SC) (hv : V ≤ U) (hb : Balanced V) :
    rowPast T (saturate U V) = rowPast T V := by
  have ht := row_window_saturated T sc (rowPast T V)
  have he := project_closure_le sc (table_additive T sc).1 hb
    (inf_le_right.trans (row_le_window T sc hv hb)) ht
  have hl : saturate U V ≤ rowWindow T (rowPast T V) :=
    fun a ha ↦ ht a ha.1 (.inl (he ⟨(graphOf_pair ha.1).1, ha.2⟩))
  exact Set.Subset.antisymm ((row_past_mono T hl).trans (row_window_past_le T _))
    (row_past_mono T (le_inf hv (space_graphClosure _)))

theorem row_saturation (sc : SC) (hv : V ≤ U) (hb : Balanced V) :
    saturate U V = rowWindow T (rowPast T V) := by
  have h := row_window_exact T sc (show saturate U V ≤ U from inf_le_left)
    (balanced_saturate sc (table_additive T sc).1 hb hv)
    (saturated_trace (closed_closure _) (expLogClosed_closure _))
  rw [row_past_trace T sc hv hb] at h
  exact h.symm

theorem row_source_trace (sc : SC) (hA : RowIdeal T A) :
    saturate U (rowSource T A) = rowWindow T A := by
  rw [row_saturation T sc (row_source_le T A) (row_source_balanced T sc A),
    row_source_past T hA]

theorem row_window_past (sc : SC) (hA : RowIdeal T A) :
    rowPast T (rowWindow T A) = A := by
  rw [← row_source_trace T sc hA, row_past_trace T sc (row_source_le T A)
    (row_source_balanced T sc A), row_source_past T hA]

end ExactResults.LiouvillianRowCycles
