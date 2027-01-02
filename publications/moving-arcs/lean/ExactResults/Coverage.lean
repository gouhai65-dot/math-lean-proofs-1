module

public import ExactResults.Pairs
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Coverage threshold and the maximum-cost strategy

Given one pair at cost zero, the same trajectory of maximum costs
serves for all horizons and all budgets. The number of leading pairs
matters only through its being one or at least two.
-/

@[expose] public section

namespace ExactResults.Coverage

open ExactResults.Prices ExactResults.Pairs

def pace (u : List ℕ) :=
  2 * top u + if 2 ≤ u.count (top u) then 1 else 0

def lead (u : List ℕ) := grow u (top u)

def follow : ℕ → List ℕ → List ℕ
  | 0,u => u
  | p+1,u => follow p (lead u)

def threshold (p : ℕ) := top (follow p [0])

variable {a p r : ℕ} {u v : List ℕ}

theorem pace_bounds (u : List ℕ) : 2 * top u ≤ pace u ∧ pace u ≤ 2 * top u + 1 := by
  unfold pace
  split <;> omega

theorem lead_full (hu : Full u) : Full (lead u) := full_grow hu (hu _ le_rfl)

theorem pace_grow (hu : Full u) (ha : a ∈ u) : pace u + 1 ≤ pace (grow u a) := by
  have ht : top u ≤ top (grow u a) := member (List.mem_append.mpr (Or.inl (hu _ le_rfl)))
  by_cases h : top u = top (grow u a)
  · have haa : a = top u := by
      by_contra hn
      have := strict_grow hu (lt_of_le_of_ne (member ha) hn)
      omega
    subst a
    have hsingle : ¬ 2 ≤ u.count (top u) := by
      intro hc
      have hh : top u ∈ u.erase (top u) := by
        by_contra hn
        have := List.count_eq_zero.mpr hn
        rw [List.count_erase_self] at this
        omega
      have hgt : top u + 1 ≤ top (grow u (top u)) :=
        member (List.mem_append.mpr (Or.inr (List.mem_cons.mpr
          (Or.inr (List.mem_map.mpr ⟨top u,hh,rfl⟩)))))
      omega
    have hd : 2 ≤ (grow u (top u)).count (top u) := by
      have hn : u.count (top u) ≠ 0 := fun hc => (List.count_eq_zero.mp hc) ha
      rw [grow,List.count_append,List.count_cons_self]
      omega
    unfold pace
    rw [← h,ite_eq_right hsingle,ite_eq_left hd]
  · have := pace_bounds u
    have := pace_bounds (grow u a)
    omega

/-- Either both policies are still identical or both have passed
the point at which the whole circle could be covered. -/
def Aligned (r p : ℕ) (u v : List ℕ) : Prop :=
  u = v ∨ (2*r+3 ≤ pace u+p ∧ 2*r+3 ≤ pace v+p)

theorem same_choice (h : Aligned r (p+1) u v) :
    pick u r p = pick v r p := by
  rcases h with rfl | ⟨h₁,h₂⟩
  · rfl
  have := pace_bounds u
  have := pace_bounds v
  unfold pick mode
  omega

theorem next (hu : Full u) (hv : Full v) (h : Aligned r (p+1) u v) :
    Aligned r p (grow u (pick u r p)) (lead v) := by
  have h₁ := pace_grow hu (pick_mem hu r p)
  have h₂ : pace v + 1 ≤ pace (lead v) := pace_grow hv (hv _ le_rfl)
  rcases h with rfl | h
  · by_cases hx : top u ≤ mode r p
    · left
      rw [pick,min_eq_left hx,lead]
    · right
      have := pace_bounds u
      unfold mode at hx
      omega
  · right
    omega

theorem finish (hu : Full u) (hv : Full v) (h : Aligned r p u v) :
    Aligned r 0 (greedy r p u) (follow p v) := by
  induction p generalizing u v with
  | zero => exact h
  | succ p ih => exact ih (full_grow hu (pick_mem hu r p)) (lead_full hv) (next hu hv h)

theorem same_budget (p r : ℕ) : top (greedy r p [0]) ≤ r ↔ threshold p ≤ r := by
  unfold threshold
  have h := finish full_single full_single (show Aligned r p [0] [0] from Or.inl rfl)
  rcases h with h|h
  · rw [h]
  · have := pace_bounds (greedy r p [0])
    have := pace_bounds (follow p [0])
    omega

theorem size (hu : Full u) (r p : ℕ) : (greedy r p u).length = u.length * 2^p := by
  induction p generalizing u with
  | zero => simp [greedy]
  | succ p ih =>
    have ha := pick_mem hu r p
    have hl : u.length ≠ 0 := by
      intro h
      simp [List.length_eq_zero_iff.mp h] at ha
    have hx : (grow u (pick u r p)).length = u.length * 2 := by
      rw [grow,List.length_append,List.length_cons,List.length_map,List.length_erase_of_mem ha]
      omega
    rw [greedy,ih (full_grow hu ha),hx,pow_succ]
    ring

theorem paid (u : List ℕ) (r : ℕ) :
    (u.map (payoff r)).sum ≤ (u.length : ℤ) ∧
    ((u.map (payoff r)).sum = (u.length : ℤ) ↔ top u ≤ r) := by
  induction u with
  | nil => simp [top]
  | cons a u ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,top]
    simp only [Nat.cast_add,Nat.cast_one,payoff] at *
    split <;> omega

/-- With p+1 tests, coverage of every cell is possible exactly
at and above the top cost of the maximum-cost strategy. -/
theorem full_iff (r p : ℕ) : result r p = (2:ℤ)^(p+1) ↔ threshold p ≤ r := by
  have he := (paid (greedy r p [0]) r).2
  rw [size full_single] at he
  simp only [List.length_cons,List.length_nil,zero_add,one_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  rw [← same_budget,← he,result,score,pow_succ]
  omega

end ExactResults.Coverage
