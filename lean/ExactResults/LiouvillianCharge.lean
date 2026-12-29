module

public import ExactResults.LiouvillianBatchRank

/-!
# Sharp costs for a chain with intermediate free directions

A block (i,t) has i essential variables and t further directions which become
free after that block. Within a single simultaneous system, those directions
must still be counted when going on to a later block.
-/

@[expose] public section
namespace ExactResults.LiouvillianCharge
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianSchedule

/-- Insert exactly enough intermediate variables to prevent a two-block shortcut. -/
def chargePlan (b : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [i] => [(i, 0)]
  | i :: j :: r => (i, b + 1 - (i + j)) :: chargePlan b (j :: r)

def totalCharge (xs : List (ℕ × ℕ)) : ℕ := (xs.map (fun p ↦ p.1 + p.2)).sum

/-- Pay for an essential block first. An attempt to go farther in the same
batch must also pay the whole intervening cost. -/
def payRound : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | (i, t) :: xs, w =>
    if i ≤ w then
      if i + t ≤ w then payRound xs (w - (i + t)) else xs
    else (i, t) :: xs

theorem chargePlan_empty_iff (b : ℕ) (r : List ℕ) : chargePlan b r = [] ↔ r = [] := by
  cases r with
  | nil => exact iff_of_true rfl rfl
  | cons i r => cases r <;> simp [chargePlan]

theorem totalCharge_plan (b : ℕ) (r : List ℕ) : totalCharge (chargePlan b r) = minSupport b r := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    cases r with
    | nil => simp [totalCharge, chargePlan, minSupport]
    | cons j r =>
      rw [chargePlan, minSupport, ← ih]
      simp only [totalCharge, List.map_cons, List.sum_cons]
      omega

theorem payRound_too_small (b i w : ℕ) (r : List ℕ) (h : w < i) :
    payRound (chargePlan b (i :: r)) w = chargePlan b (i :: r) := by
  cases r <;> rw [chargePlan, payRound] <;> simp only [Nat.not_le.mpr h, ↓reduceIte]

theorem payRound_plan {b w : ℕ} (i : ℕ) (r : List ℕ) (h : w ≤ b) :
    payRound (chargePlan b (i :: r)) w =
      if i ≤ w then chargePlan b r else chargePlan b (i :: r) := by
  by_cases hi : i ≤ w
  · simp only [hi, ↓reduceIte]
    cases r with
    | nil =>
      simp [hi, payRound, chargePlan]
    | cons j r =>
      rw [chargePlan, payRound]
      simp only [hi, ↓reduceIte]
      split
      · apply payRound_too_small
        omega
      · rfl
  · simp only [hi, ↓reduceIte]
    exact payRound_too_small _ _ _ _ (Nat.lt_of_not_le hi)

/-- A witness that works against every schedule over the bounded alphabet. -/
theorem chargePlan_tests (b : ℕ) (r : List ℕ) :
    TestsSchedule payRound (· = []) b (chargePlan b r) r := by
  intro s hs
  induction s generalizing r with
  | nil =>
    change chargePlan b r = [] ↔ Fits r []
    rw [chargePlan_empty_iff]
    constructor
    · rintro rfl; exact .empty _
    · intro h; cases h; rfl
  | cons w s ih =>
    obtain ⟨hw, ht⟩ := List.forall_mem_cons.mp hs
    rw [runSchedule_cons]
    cases r with
    | nil => exact (ih [] ht).trans (iff_of_true (.empty _) (.empty _))
    | cons i r =>
      rw [payRound_plan _ _ hw, fits_cons_iff]
      split <;> exact ih _ ht

/-- Compare any successful recognizer on a submodular lattice with the chain. -/
theorem chargePlan_optimal {A : Type*} [CompleteLattice A]
    (c : ClosureOperator A) (d : A → ℕ) (hmon : Monotone d)
    (hsub : ∀ a b : A, d (a ⊔ b) + d (a ⊓ b) ≤ d a + d b)
    {goal : A → Prop} (hg : Monotone goal) {x : A} {b : ℕ} {r : List ℕ}
    (hr : ∀ a ∈ r, a ≤ b) (h : TestsSchedule (batch c d) goal b x r) :
    d x + totalCharge (chargePlan b r) ≤ d (runSchedule (batch c d) x r) := by
  rw [totalCharge_plan]
  exact tests_minSupport c d hmon hsub hg hr h

end ExactResults.LiouvillianCharge
