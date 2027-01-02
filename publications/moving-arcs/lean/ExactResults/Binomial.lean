module

public import ExactResults.Coverage

/-!
# Exact binomial formula for missed tests

The ordinary part of each split is Pascal addition. Each additional
copy adds one marginal term per selected cell. In each row the column
is the closest allowed index to the middle, with the smaller index
selected in the event of a tie.
-/

@[expose] public section

namespace ExactResults.Binomial

open ExactResults.Prices ExactResults.Pairs ExactResults.Coverage Finset

def plain (r : ℕ) : ℕ → Reward
  | 0 => payoff r
  | p+1 => fun k => plain r p k + plain r p (k+1)

def col (r p m : ℕ) := max (r-m) (min r (p/2))

def bonus (r : ℕ) : ℕ → List ℕ → ℤ
  | 0,_ => 0
  | p+1,v => (p.choose (col r p (top v)) : ℤ) + bonus r p (lead v)

def first (r p : ℕ) : ℤ := ∑ i ∈ range (r+1), (p.choose i : ℤ)

variable {p r k : ℕ} {u v : List ℕ}

theorem beyond (h : r < k) (p : ℕ) : plain r p k = 0 := by
  induction p generalizing k with
  | zero => simp [plain,payoff,not_le.mpr h]
  | succ p ih =>
    simp only [plain]
    rw [ih h,ih (by omega),add_zero]

theorem jump (h : k ≤ r) (p : ℕ) :
    gap (plain r p) k = (p.choose (r-k) : ℤ) := by
  induction p generalizing k with
  | zero =>
    by_cases h' : k = r
    · subst k
      simp [gap,plain,payoff]
    · have hz : 0 < r-k := by omega
      simp [gap,plain,payoff,h,show k+1 ≤ r by omega,Nat.choose_eq_zero_of_lt hz]
  | succ p ih =>
    have he : gap (plain r (p+1)) k = gap (plain r p) k + gap (plain r p) (k+1) := by
      simp only [gap,plain]
      ring
    rw [he,ih h]
    by_cases h' : k = r
    · subst k
      simp [gap,beyond (show r < r+1 by omega),beyond (show r < r+1+1 by omega)]
    · rw [ih (by omega)]
      have hl : r-k = r-(k+1)+1 := by omega
      rw [hl,Nat.choose_succ_succ,Nat.cast_add,add_comm]

theorem plain_zero (r p : ℕ) : plain r p 0 = first r p := by
  have hs := sum_range_sub' (plain r p) (r+1)
  rw [beyond (by omega : r < r+1),sub_zero] at hs
  rw [← hs,first,← sum_range_reflect (fun i => (p.choose i : ℤ))]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel]
  exact jump (Nat.le_of_lt_succ (mem_range.mp hi)) p

theorem split_gain (hu : Full u) (h : Aligned r (p+1) u v) :
    score (grow u (pick u r p)) (plain r p) =
      score u (plain r (p+1)) + 2 * (p.choose (col r p (top v)) : ℤ) := by
  have hc : pick u r p ≤ r := by unfold pick mode; omega
  have hk : r - pick u r p = col r p (top v) := by
    rw [same_choice h]
    unfold pick mode col
    omega
  rw [grow_value (pick_mem hu r p),jump hc,hk]
  rfl

theorem value (hu : Full u) (hv : Full v) (h : Aligned r p u v) :
    score (greedy r p u) (payoff r) = score u (plain r p) + 2 * bonus r p v := by
  induction p generalizing u v with
  | zero => simp [greedy,plain,bonus]
  | succ p ih =>
    rw [greedy,ih (full_grow hu (pick_mem hu r p)) (lead_full hv)
      (Coverage.next hu hv h),split_gain hu h,bonus]
    ring

theorem formula (r p : ℕ) :
    result r p = 2 * (first r p + bonus r p [0]) := by
  rw [result,value full_single full_single (show Aligned r p [0] [0] from Or.inl rfl)]
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,plain_zero]
  ring

theorem unrestricted (h : 2*r+1 ≤ pace v+(p+1)) :
    p.choose (col r p (top v)) = p.choose (min r (p/2)) := by
  have := pace_bounds v
  unfold col
  by_cases he : r - top v ≤ min r (p/2)
  · rw [max_eq_right he]
  rw [max_eq_left (by omega),show r-top v = p - min r (p/2) by omega]
  exact Nat.choose_symm (by omega)

theorem middle (hv : Full v) (h : 2*r+1 ≤ pace v+p) :
    bonus r p v = ∑ q ∈ range p, (q.choose (min r (q/2)) : ℤ) := by
  induction p generalizing v with
  | zero => simp [bonus]
  | succ p ih =>
    have hg : pace v + 1 ≤ pace (lead v) := pace_grow hv (hv _ le_rfl)
    rw [bonus,unrestricted h,ih (lead_full hv) (by omega),sum_range_succ,add_comm]

/-- For L = p+1 ≥ 2r+2, every marginal term attains its unrestricted maximum. -/
theorem low (h : 2*r+1 ≤ p) :
    result r p = 2 * (first r p + ∑ q ∈ range p, (q.choose (min r (q/2)) : ℤ)) := by
  rw [formula,middle full_single (by omega)]

theorem column_cap (r p m : ℕ) :
    p.choose (col r p m) ≤ p.choose (min r (p/2)) := by
  by_cases hr : r ≤ p/2
  · rw [col,min_eq_left hr,max_eq_right (Nat.sub_le _ _)]
  · rw [min_eq_right (by omega)]
    exact Nat.choose_le_middle _ _

theorem total_cap (r p : ℕ) (v : List ℕ) :
    bonus r p v ≤ ∑ q ∈ range p, (q.choose (min r (q/2)) : ℤ) := by
  induction p generalizing v with
  | zero => simp [bonus]
  | succ p ih =>
    rw [bonus,sum_range_succ,add_comm]
    exact add_le_add (ih _) (Int.ofNat_le.mpr (column_cap _ _ _))

theorem below_middle (h : k < p/2) : p.choose k < p.choose (p/2) := by
  have hx : p.choose k * (k+1) < p.choose (k+1) * (k+1) := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
  exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right hx) (Nat.choose_le_middle _ _)

theorem short_row (hp : p % 2 = 0) (hr : p/2 < r) :
    p.choose (col r p 0) < p.choose (min r (p/2)) := by
  rw [col,min_eq_right hr.le,Nat.sub_zero,max_eq_left hr.le]
  by_cases hl : r ≤ p
  · rw [← Nat.choose_symm hl]
    exact below_middle (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.choose_pos (by omega)

theorem short (ht : top v = 0) (hp : p % 2 = 0) (hr : p/2 < r) :
    bonus r (p+1) v < ∑ q ∈ range (p+1), (q.choose (min r (q/2)) : ℤ) := by
  rw [bonus,sum_range_succ,ht,add_comm]
  exact add_lt_add_of_le_of_lt (total_cap _ _ _) (Int.ofNat_lt.mpr (short_row hp hr))

theorem low_iff (hp : 1 ≤ p) :
    result r p = 2 * (first r p + ∑ q ∈ range p, (q.choose (min r (q/2)) : ℤ))
      ↔ 2*r+1 ≤ p := by
  refine ⟨fun he => ?_,low⟩
  by_contra h
  rw [formula] at he
  have hs : bonus r p [0] < ∑ q ∈ range p, (q.choose (min r (q/2)) : ℤ) := by
    cases p with
    | zero => omega
    | succ p =>
      by_cases hq : p % 2 = 0
      · exact short (by rfl) hq (by omega)
      cases p with
      | zero => omega
      | succ p =>
        rw [bonus,sum_range_succ,add_comm]
        apply add_lt_add_of_lt_of_le
        · exact short (v := lead [0]) (by decide) (by omega) (by omega)
        · exact Int.ofNat_le.mpr (column_cap _ _ _)
  omega

theorem first_one (p : ℕ) : first 1 p = 1+(p:ℤ) := by
  simp [first,sum_range_succ]

/-- For L = p+1 at least four, one freely placed miss gives L(L−1)+4 cells. -/
theorem one_free (hp : 3 ≤ p) :
    result 1 p = ((p:ℤ)+1)*p+4 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [low (show 2*1+1 ≤ p by omega),first_one] at ih
    rw [low (show 2*1+1 ≤ p+1 by omega),first_one,sum_range_succ,
      min_eq_left (show 1 ≤ p/2 by omega),Nat.choose_one_right]
    push_cast
    linarith

end ExactResults.Binomial
