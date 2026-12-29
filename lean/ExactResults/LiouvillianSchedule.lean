module

public import Mathlib.Order.Closure
public import Mathlib.Data.List.Basic

/-!
# Width schedules

A schedule is a list of natural numbers. A zero in the testing word denotes
an idle round. The embedding uses different positions, even at equal widths.
-/

@[expose] public section
namespace ExactResults.LiouvillianSchedule

/-- Ordered subsequence domination with a numerical inequality at every match. -/
inductive Fits : List ℕ → List ℕ → Prop
  | empty (s) : Fits [] s
  | skip {r s j} : Fits r s → Fits r (j :: s)
  | matchHead {r s i j} : i ≤ j → Fits r s → Fits (i :: r) (j :: s)

variable {r s t : List ℕ} {i j b : ℕ}

theorem fits_refl (s : List ℕ) : Fits s s := by
  induction s with
  | nil => exact .empty _
  | cons _ _ ih => exact .matchHead le_rfl ih

theorem fits_length (h : Fits r s) : r.length ≤ s.length := by
  induction h <;> simp_all
  omega

theorem fits_tail (h : Fits (i :: r) s) : Fits r s := by
  induction s with
  | nil => cases h
  | cons j s ih =>
    cases h with
    | skip h => exact .skip (ih h)
    | matchHead _ h => exact .skip h

theorem fits_cons_iff (i j : ℕ) (r s : List ℕ) :
    Fits (i :: r) (j :: s) ↔ if i ≤ j then Fits r s else Fits (i :: r) s := by
  split
  next h =>
    constructor
    · intro he
      cases he with
      | skip h' => exact fits_tail h'
      | matchHead _ h' => exact h'
    · exact .matchHead h
  next h =>
    constructor
    · intro he
      cases he with
      | skip h' => exact h'
      | matchHead e _ => exact (h e).elim
    · exact .skip

theorem fits_cancel (i : ℕ) (r s : List ℕ) :
    Fits (i :: r) (i :: s) ↔ Fits r s := by
  simp only [fits_cons_iff, le_refl, ↓reduceIte]

theorem fits_trans (hr : Fits r s) (hs : Fits s t) : Fits r t := by
  induction hs generalizing r with
  | empty => cases hr; exact .empty _
  | skip _ ih => exact .skip (ih hr)
  | matchHead h _ ih =>
    cases hr with
    | empty => exact .empty _
    | skip h' => exact .skip (ih h')
    | matchHead e h' => exact .matchHead (e.trans h) (ih h')

/-- Read the available slots once from left to right. -/
def fitsTest : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | i :: r, j :: s => if i ≤ j then fitsTest r s else fitsTest (i :: r) s

theorem fitsTest_iff (r s : List ℕ) : fitsTest r s = true ↔ Fits r s := by
  induction s generalizing r with
  | nil =>
    cases r with
    | nil => exact iff_of_true rfl (.empty _)
    | cons i r => exact iff_of_false (by simp [fitsTest]) (by intro h; cases h)
  | cons j s ih =>
    cases r with
    | nil => exact iff_of_true rfl (.empty _)
    | cons i r =>
      rw [fitsTest, fits_cons_iff]
      split <;> apply ih

theorem fits_head_bound (h : Fits (i :: r) (j :: r)) : i ≤ j := by
  rw [fits_cons_iff] at h
  split at h
  · assumption
  · have hh := fits_length h
    simp only [List.length_cons] at hh
    omega

variable {A : Type*} {step : A → ℕ → A} {x y : A}

/-- A single update must use only the old state and the available width. -/
def runSchedule (step : A → ℕ → A) (x : A) (r : List ℕ) : A := r.foldl step x

theorem runSchedule_nil (step : A → ℕ → A) (x : A) : runSchedule step x [] = x := rfl

theorem runSchedule_cons (step : A → ℕ → A) (x : A) (i : ℕ) (s : List ℕ) :
    runSchedule step x (i :: s) = runSchedule step (step x i) s := rfl

theorem runSchedule_mono [Preorder A] (inc : ∀ x i, x ≤ step x i)
    (mono : ∀ ⦃x y i j⦄, x ≤ y → i ≤ j → step x i ≤ step y j)
    (hxy : x ≤ y) (h : Fits r s) : runSchedule step x r ≤ runSchedule step y s := by
  induction h generalizing x y with
  | empty s =>
    induction s generalizing y with
    | nil => exact hxy
    | cons j s ih => exact ih (hxy.trans (inc y j))
  | @skip r s j _ ih => exact ih (hxy.trans (inc y j))
  | matchHead h _ ih => exact ih (mono hxy h)

theorem le_runSchedule [Preorder A] (inc : ∀ x i, x ≤ step x i) (x : A) (s : List ℕ) :
    x ≤ runSchedule step x s := by
  induction s generalizing x with
  | nil => exact le_rfl
  | cons j s ih => exact (inc x j).trans (ih _)

/-- A bounded tester has to recognize every word over the bounded alphabet. -/
def TestsSchedule (step : A → ℕ → A) (goal : A → Prop) (b : ℕ) (x : A) (r : List ℕ) : Prop :=
  ∀ s : List ℕ, (∀ a ∈ s, a ≤ b) → (goal (runSchedule step x s) ↔ Fits r s)

theorem tests_tail {goal : A → Prop} (ht : TestsSchedule step goal b x (i :: r)) (hi : i ≤ b) :
    TestsSchedule step goal b (step x i) r := by
  intro s hs
  exact (ht (i :: s) (List.forall_mem_cons.mpr ⟨hi, hs⟩)).trans (fits_cancel _ _ _)

/-- The contribution of a layer must also prevent a shortcut to its successor. -/
def minSupport (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | [i] => i
  | i :: j :: r => max i (b + 1 - j) + minSupport b (j :: r)

end ExactResults.LiouvillianSchedule
