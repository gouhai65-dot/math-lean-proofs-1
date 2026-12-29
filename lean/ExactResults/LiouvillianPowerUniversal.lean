module

public import ExactResults.LiouvillianPowerMixed
public import ExactResults.LiouvillianPowerBranches

/-!
# Universal parameter sets for the power equation

All points paired over the algebraic numbers may be used simultaneously,
together with all other power roots at algebraic targets. Conversely, all
power roots may be used as parameters for a rationally independent family
of paired points.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianPowerUniversal
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCurveDegree
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianPairedRoots
open ExactResults.LiouvillianPowerBranches
open ExactResults.LiouvillianPowerMixed
open ExactResults.LiouvillianPowerRelative
open ExactResults.LiouvillianPowerRoots
open ExactResults.LiouvillianPowerTower
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRationalRoots
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTranslation
open Set Submodule

/-- Every point interalgebraic with its exponential over the algebraic numbers. -/
def allPairedPoints : Set ℂ := {z | Paired z}

/-- All logarithms witnessing a power equation with algebraic output. -/
def allPowerLogs : Set ℂ := {u | u * Complex.exp u ∈ logAlgebraic}

/-- All nonzero complex x for which some branch of x^x is algebraic. -/
def allPowerValues : Set ℂ := Complex.exp '' allPowerLogs

theorem allPowerValues_iff {x : ℂ} : x ∈ allPowerValues ↔
    ∃ a u : ℂ, a ∈ Qbar ∧ PowerBranch x a u := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, u, hu, rfl, rfl⟩
  · rintro ⟨a, u, ha, hb⟩
    exact ⟨u, power_branch_target hb ha, hb.1⟩

theorem power_closures_eq :
    liouvillianClosure allPowerValues = liouvillianClosure allPowerLogs := by
  have h := closure_exp_range ((↑) : allPowerLogs → ℂ)
  rwa [Set.range_comp, Subtype.range_coe] at h

private def irrationalLogs (S : Set ℂ) := {u ∈ S | ¬ ∃ q : ℚ, Complex.exp u = q}

private theorem logs_in_seed_field (sc : SC) {S T : Set ℂ} (hs : S ⊆ allPowerLogs)
    (hst : irrationalLogs S ⊆ T) : S ⊆ liouvillianClosure T := by
  intro u hu
  by_cases hr : ∃ q : ℚ, Complex.exp u = q
  · have hm : u ∈ L := logAlgebraic_le_L ((power_mem_log_iff sc (hs hu)).mpr hr)
    exact closure_mono (empty_subset T) hm
  exact seed_le T (hst ⟨hu, hr⟩)

variable {ι κ : Type} {u w : ι → ℂ} {z : κ → ℂ}

/-- Supply every paired point, together with every other logarithm witness
of an algebraic power equation, as seeds. Each retained coordinate can be
chosen as its logarithm or its value. -/
theorem power_over_all_other_logs (sc : SC) (hb : ∀ i, u i ∈ allPowerLogs)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (u i) = q) (hinj : Function.Injective u)
    (hw : ∀ i, w i = u i ∨ w i = Complex.exp (u i)) :
    AlgebraicIndependent
      (liouvillianClosure (allPairedPoints ∪ (allPowerLogs \ range u))) w := by
  let T := irrationalLogs (allPowerLogs \ range u)
  let v : T → ℂ := (↑)
  have hv : ∀ j, v j * Complex.exp (v j) ∈ logAlgebraic := fun j ↦ j.2.1.1
  have hu : Function.Injective (Sum.elim u v) :=
    Sum.elim_injective.mpr ⟨hinj, Subtype.val_injective, fun i j h ↦ j.2.1.2 ⟨i, h⟩⟩
  obtain ⟨D, hd, he, hi⟩ := exists_linearIndependent ℚ allPairedPoints
  let p : D → ℂ := (↑)
  have hp : ∀ j, Paired (p j) := fun j ↦ hd j.2
  have hj : LinearIndependent ℚ (logAlgebraic.mkQ ∘ Sum.elim (Sum.elim u v) p) := by
    apply mixed_power_quotient sc hi hp _ _ hu
    · rintro (i|j)
      · exact hb i
      · exact hv j
    · rintro (i|j)
      · exact hn i
      · exact j.2.2
  let s := Sum.elim v p
  have hs : LinearIndependent ℚ (logAlgebraic.mkQ ∘ Sum.elim u s) := by
    have h : Sum.elim u s = Sum.elim (Sum.elim u v) p ∘ (Equiv.sumAssoc ι T D).symm := by
      funext i
      rcases i with i|i|i <;> rfl
    rw [h]
    exact hj.comp _ (Equiv.sumAssoc ι T D).symm.injective
  have hs' : ∀ j, PairedOverLogs (s j) := by
    rintro (i|j)
    · exact paired_over_logs_of_power (hv i)
    · exact paired_over_logs_of_paired (hp j)
  have ha := relative_logs_transfer sc (fun i ↦ paired_over_logs_of_power (hb i)) hs' hs hw
  refine restrict_independent ?_ ha
  apply closure_minimal (closed_closure _) (expLogClosed_closure _)
  apply union_subset
  · have hD : span ℚ D ≤ space (liouvillianClosure (range s)) := by
      apply span_le.mpr
      exact fun x hx ↦ seed_le _ ⟨.inr ⟨x, hx⟩, rfl⟩
    rw [he] at hD
    exact fun _ hx ↦ hD (subset_span hx)
  · apply logs_in_seed_field sc sdiff_subset
    exact fun x hx ↦ ⟨.inl ⟨x, hx⟩, rfl⟩

/-- The same universal independence with all seeds and observations stated
in terms of the values x, with no choice of logarithms in the statement. -/
theorem power_over_all_other_values (sc : SC) {x : ι → ℂ} (hx : ∀ i, x i ∈ allPowerValues)
    (hn : ∀ i, ¬ ∃ q : ℚ, x i = q) (hinj : Function.Injective x) :
    AlgebraicIndependent
      (liouvillianClosure (allPairedPoints ∪ (allPowerValues \ range x))) x := by
  choose u hu he using hx
  have hi : Function.Injective u := fun i j h ↦
    hinj ((he i).symm.trans ((congrArg Complex.exp h).trans (he j)))
  have hm : ∀ i, ¬ ∃ q : ℚ, Complex.exp (u i) = q := by
    intro i
    rw [he i]
    exact hn i
  have h := power_over_all_other_logs sc hu hm hi (w := x) (fun i ↦ Or.inr (he i).symm)
  refine restrict_independent ?_ h
  apply closure_minimal (closed_closure _) (expLogClosed_closure _)
  apply union_subset
  · exact fun _ hp ↦ seed_le _ (Or.inl hp)
  · rintro _ ⟨⟨v, hv, rfl⟩, hne⟩
    apply (expLogClosed_closure _ _).mp
    apply seed_le
    refine Or.inr ⟨hv, ?_⟩
    rintro ⟨i, rfl⟩
    exact hne ⟨i, (he i).symm⟩

/-- An irrational power value cannot be built even with all other such
values and every paired point made available. -/
theorem power_value_excluded (sc : SC) {x : ℂ} (hx : x ∈ allPowerValues)
    (hn : ¬ ∃ q : ℚ, x = q) :
    x ∉ liouvillianClosure (allPairedPoints ∪ (allPowerValues \ {x})) := by
  have h := power_over_all_other_values (x := fun _ : Unit ↦ x) sc (fun _ ↦ hx)
    (fun _ ↦ hn) (Function.injective_of_subsingleton _)
  rw [range_const] at h
  exact fun hm ↦ h.transcendental () (alg_of_mem hm)

/-- Conversely all power values at algebraic targets may be adjoined
before taking an independent paired family. -/
theorem paired_over_all_power_values (sc : SC) (hz : LinearIndependent ℚ z)
    (hp : ∀ j, Paired (z j)) :
    AlgebraicIndependent (liouvillianClosure allPowerValues) z := by
  rw [power_closures_eq]
  let T := irrationalLogs allPowerLogs
  let v : T → ℂ := (↑)
  have hv : ∀ j, v j * Complex.exp (v j) ∈ logAlgebraic := fun j ↦ j.2.1
  have hn : ∀ j, ¬ ∃ q : ℚ, Complex.exp (v j) = q := fun j ↦ j.2.2
  have hi := mixed_power_quotient sc hz hp hv hn Subtype.val_injective
  have he : Sum.elim z v = Sum.elim v z ∘ Equiv.sumComm κ T := by
    funext i
    rcases i with i|i <;> rfl
  have hj : LinearIndependent ℚ (logAlgebraic.mkQ ∘ Sum.elim z v) := by
    rw [he]
    exact hi.comp _ (Equiv.sumComm κ T).injective
  have ha := relative_logs_transfer (w := z) sc (fun j ↦ paired_over_logs_of_paired (hp j))
    (fun j ↦ paired_over_logs_of_power (hv j)) hj (fun _ ↦ Or.inl rfl)
  refine restrict_independent ?_ ha
  apply closure_minimal (closed_closure _) (expLogClosed_closure _)
  exact logs_in_seed_field sc (subset_refl _) fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩

end ExactResults.LiouvillianPowerUniversal
end
