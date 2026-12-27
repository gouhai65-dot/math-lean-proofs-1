module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Sharp size control from bounded record increments

The running maximum includes an initial level E but excludes U at the
current index. The square grows only when a new record is set.
-/

@[expose] public section

namespace ExactResults.Records

open Real

noncomputable section

variable {X U : ℕ → ℝ} {E C : ℝ}

def before (U : ℕ → ℝ) (E : ℝ) : ℕ → ℝ
  | 0 => E
  | n+1 => max (before U E n) (U n)

theorem before_base (U : ℕ → ℝ) (E : ℝ) (n : ℕ) : E ≤ before U E n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem before_le {A : ℝ} {j : ℕ} (hE : E ≤ A) (h : ∀ i, i < j → U i ≤ A) :
    before U E j ≤ A := by
  induction j with
  | zero => exact hE
  | succ j ih =>
    rw [before]
    exact max_le (ih (fun i hi => h i (by omega))) (h j (by omega))

theorem large_record (hU : ∀ A : ℝ, ∃ i, A < U i) (E A : ℝ) :
    ∃ j, A < U j ∧ before U E j ≤ U j := by
  classical
  have hv := hU (max E A)
  let j := Nat.find hv
  have hj : max E A < U j := Nat.find_spec hv
  refine ⟨j,(le_max_right _ _).trans_lt hj,before_le
    ((le_max_left _ _).trans hj.le) (fun i hi => ?_)⟩
  exact (le_of_not_gt (Nat.find_min hv hi)).trans hj.le

/-- No count of the number of records, or of the intervening steps, is needed. -/
theorem square_bound (hc : 0 ≤ C) (hx : Monotone X)
    (he : ∀ i, X i + U i - E ≤ X (i+1)) (hj : ∀ i, U i ≤ before U E i + C)
    (n : ℕ) : (before U E n - E)^2 ≤ 2*C*(X n-X 0) := by
  induction n with
  | zero => simp [before]
  | succ n ih =>
    rw [before]
    rcases le_total (U n) (before U E n) with hl | hl
    · rw [max_eq_left hl]
      exact ih.trans (mul_le_mul_of_nonneg_left
        (show X n - X 0 ≤ X (n+1) - X 0 by linarith [hx (Nat.le_succ n)]) (by positivity))
    rw [max_eq_right hl]
    have hb := before_base U E n
    have h1 : U n - before U E n ≤ C := by linarith [hj n]
    have h2 : 0 ≤ U n + before U E n - 2*E := by linarith
    have h3 : U n + before U E n - 2*E ≤ 2*(X (n+1)-X n) := by linarith [he n]
    have h4 := (mul_le_mul_of_nonneg_right h1 h2).trans (mul_le_mul_of_nonneg_left h3 hc)
    nlinarith only [ih,h4]

theorem sqrt_bound (hc : 0 ≤ C) (hx : Monotone X)
    (he : ∀ i, X i + U i - E ≤ X (i+1)) (hj : ∀ i, U i ≤ before U E i + C)
    (n : ℕ) : U n ≤ E+C+√(2*C*(X n-X 0)) := by
  have hm := Real.le_sqrt_of_sq_le (square_bound hc hx he hj n)
  linarith only [hm,hj n]

end

end ExactResults.Records
