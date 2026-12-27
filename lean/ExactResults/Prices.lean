module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Marginal values in a binary tree with two free copies per level

Terminal rewards count the cells whose cost is at most r. A price is
charged for using a second branch at the lower cost.
-/

@[expose] public section

namespace ExactResults.Prices

/-- Rewards for a cell with a prescribed number of failed tests. -/
abbrev Reward := ℕ → ℤ

def payoff (r : ℕ) : Reward := fun k => if k ≤ r then 1 else 0

def gap (f : Reward) (k : ℕ) : ℤ := f k - f (k+1)

def step (f : Reward) (c : ℤ) : Reward :=
  fun k => f k + f (k+1) + max (gap f k - c) 0

/-- Rightmost mode of the unpriced marginal value, with natural subtraction. -/
def mode (r p : ℕ) := r - p/2

/-- One side of the reflection comparison survives every choice of prices. -/
def Left (r p : ℕ) (f : Reward) : Prop :=
  ∀ x y : ℕ, x < y → x+y+p ≤ 2*r → gap f x ≤ gap f y

def Right (r p : ℕ) (f : Reward) : Prop :=
  ∀ x y : ℕ, x < y → 2*r ≤ x+y+p → gap f y ≤ gap f x

variable {f : Reward} {r p m k : ℕ} {c : ℤ}

theorem initial (r : ℕ) :
    Antitone (payoff r) ∧ Left r 0 (payoff r) ∧ Right r 0 (payoff r) := by
  have h : ∀ i, gap (payoff r) i = if i = r then 1 else 0 := by
    intro i
    unfold gap payoff
    split_ifs <;> omega
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    unfold payoff
    split_ifs <;> omega
  · intro x y hx hy
    rw [h,h]
    split_ifs <;> omega
  · intro x y hx hy
    rw [h,h]
    split_ifs <;> omega

theorem gap_step (f : Reward) (c : ℤ) (i : ℕ) :
    gap (step f c) i =
      2 * gap f i - min (gap f i) c + min (gap f (i+1)) c := by
  unfold gap step
  unfold gap
  omega

theorem step_mono (hf : Antitone f) (hc : 0 ≤ c) : Antitone (step f c) := by
  apply antitone_nat_of_succ_le
  intro i
  have h₀ : 0 ≤ gap f i := sub_nonneg.mpr (hf (by omega))
  have h₁ : 0 ≤ gap f (i+1) := sub_nonneg.mpr (hf (by omega))
  have hz : 0 ≤ gap (step f c) i := by rw [gap_step]; omega
  exact sub_nonneg.mp hz

theorem step_left (hf : Left r p f) (c : ℤ) : Left r (p+1) (step f c) := by
  intro x y hxy hz
  have h := hf x y hxy (by omega)
  have h₁ := hf x (y+1) (by omega) (by omega)
  have h₂ : gap f (x+1) ≤ gap f y := by
    rcases eq_or_lt_of_le (show x+1 ≤ y by omega) with he|he
    · rw [he]
    · exact hf _ _ he (by omega)
  rw [gap_step,gap_step]
  omega

theorem step_right (hf : Right r p f) (h : ∀ i, gap f i ≤ c) :
    Right r (p+1) (step f c) := by
  intro x y hxy hz
  have h₁ := hf x (y+1) (by omega) (by omega)
  have h₂ : gap f y ≤ gap f (x+1) := by
    rcases eq_or_lt_of_le (show x+1 ≤ y by omega) with he|he
    · rw [he]
    · exact hf _ _ he (by omega)
  rw [gap_step,gap_step]
  have := h x
  have := h (x+1)
  have := h y
  have := h (y+1)
  omega

theorem best_present (hl : Left r p f)
    (hr : mode r p < m → Right r p f) (hk : k ≤ m) :
    gap f k ≤ gap f (min m (mode r p)) := by
  unfold mode at *
  rcases lt_trichotomy k (min m (r-p/2)) with h|h|h
  · exact hl _ _ h (by omega)
  · rw [h]
  · exact hr (by omega) _ _ h (by omega)

theorem best_global (hl : Left r p f) (hr : Right r p f) (k : ℕ) :
    gap f k ≤ gap f (mode r p) := by
  unfold mode
  rcases lt_trichotomy k (r-p/2) with h|h|h
  · exact hl _ _ h (by omega)
  · rw [h]
  · exact hr _ _ h (by omega)

end ExactResults.Prices
