module

public import ExactResults.ArcCost

/-!
# Attaining the optimum with half-circles

Every two adjacent closed cells around an even integer attain their
minima together at that integer. The next cut starts at the chosen
center, preserving the pair at both endpoints.
-/

@[expose] public section

namespace ExactResults.ArcAttainment

open Finset ExactResults.Prices ExactResults.Pairs ExactResults.ArcCost

noncomputable section
open scoped Classical

def arc (c : ℤ) (ts : List Arc) : Arc := ⟨c,period ts⟩

def Halves : List Arc → Prop
  | [] => True
  | t :: ts => t.width = (period ts:ℝ) ∧ Halves ts

def Centers (ts : List Arc) : Prop :=
  ∀ i : ℤ, i % 2 = 0 → ∀ x : ℝ, (i:ℝ)-1 ≤ x → x ≤ (i:ℝ)+1 →
    miss ts (i:ℝ) ≤ miss ts x

variable {ts : List Arc} {x : ℝ} {i c : ℤ} {a : ℕ} {u : List ℕ}

theorem halves_valid (h : Halves ts) : valid ts := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    have ht : (0:ℝ) < period ts := by exact_mod_cast period_pos ts
    exact ⟨by rw [h.1]; exact ht.le,by rw [h.1]; linarith,ih h.2⟩

theorem even_period (ht : 0 < ts.length) :
    2 ≤ period ts ∧ period ts % 2 = 0 := by
  cases ts with
  | nil => simp at ht
  | cons t ts =>
    rw [period_cons]
    have := period_pos ts
    omega

theorem neighbor_test (ht : 0 < ts.length) (hc : c%2 = 0) (hi : i%2 = 0)
    (h₁ : (i:ℝ)-1 ≤ x) (h₂ : x ≤ (i:ℝ)+1)
    (hw : Test (2*period ts) (arc c ts) x) :
    Test (2*period ts) (arc c ts) i := by
  obtain ⟨j,hx,hy⟩ := hw
  simp only [arc] at hx hy
  have h₃ : c ≤ i+j*(2*period ts)+1 := by
    apply (Int.cast_le (R:=ℝ)).mp
    push_cast at *
    linarith only [h₂,hx]
  have h₄ : i+j*(2*period ts) ≤ c+period ts+1 := by
    apply (Int.cast_le (R:=ℝ)).mp
    push_cast at *
    linarith only [h₁,hy]
  have hm := (even_period ht).2
  have he : j*(2*period ts) = 2*(j*period ts) := by ring
  refine ⟨j,?_,?_⟩
  · change (c:ℝ) ≤ i + (j:ℝ) * ↑(2 * period ts)
    exact_mod_cast (show c ≤ i+j*(2*period ts) by omega)
  · change (i:ℝ) + j * ↑(2 * period ts) ≤ c + (period ts:ℝ)
    exact_mod_cast (show i+j*(2*period ts) ≤ c+period ts by omega)

theorem prepend (ht : 0 < ts.length) (hp : Centers ts) (hc : c%2 = 0) :
    Centers (arc c ts :: ts) := by
  intro i hi x h₁ h₂
  have hl := hp i hi x h₁ h₂
  have hs := neighbor_test (ts:=ts) ht hc hi h₁ h₂
  rw [miss,miss]
  split_ifs <;> first | omega | tauto

theorem both (hp : Centers ts) (hi : i%2 = 0) :
    cost ts i = miss ts i ∧ cost ts (i-1) = miss ts i := by
  constructor
  · refine le_antisymm (cost_le ts (i:=i) (x:=i) ⟨le_rfl,by linarith⟩) ?_
    obtain ⟨x,⟨hx,hy⟩,he⟩ := attainment ts i
    rw [← he]
    exact hp i hi x (by linarith) hy
  · refine le_antisymm (cost_le ts (i:=i-1) (x:=i) ?_) ?_
    · unfold InCell
      push_cast
      constructor <;> linarith
    · obtain ⟨x,⟨hx,hy⟩,he⟩ := attainment ts (i-1)
      push_cast at hx hy
      rw [← he]
      exact hp i hi x hx (by linarith)

theorem even_point (hp : Centers ts) (i : ℤ) :
    ∃ c : ℤ, c%2 = 0 ∧ miss ts c = cost ts i := by
  by_cases h : i%2=0
  · exact ⟨i,h,(both hp h).1.symm⟩
  have he : (i+1)%2=0 := by omega
  refine ⟨i+1,he,?_⟩
  have hx := (both hp he).2.symm
  rwa [add_sub_cancel_right] at hx

def base : List Arc := [⟨0,1⟩]

theorem base_ok (hi : i%2=0) : miss base i = 0 := by
  have h : Test (2 * period []) ⟨0,1⟩ i := by
    refine ⟨-(i/2),?_⟩
    change 0 ≤ (i:ℝ) + ↑(-(i/2)) * ↑(2*(1:ℤ)) ∧
      (i:ℝ) + ↑(-(i/2)) * ↑(2*(1:ℤ)) ≤ 0+1
    have he : (i:ℝ) + ↑(-(i/2)) * ↑(2*(1:ℤ)) = 0 := by
      exact_mod_cast (show i + -(i/2)*(2*1) = 0 by omega)
    rw [he]
    exact ⟨le_rfl,by norm_num⟩
  rw [base,miss,ite_eq_left h]
  rfl

theorem base_centers : Centers base := by
  intro i hi x _ _
  rw [base_ok hi]
  exact Nat.zero_le _

theorem base_score : reward base = score [0] := by
  funext f
  have he (i : ℤ) : cost base i = 0 := by
    obtain ⟨c,hc,hh⟩ := even_point base_centers i
    exact hh.symm.trans (base_ok hc)
  simp only [reward,he,sum_const,Int.card_Ico,score,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  simp [base,period,two_mul]

theorem find_center (hp : Centers ts) (he : reward ts = score u) (ha : a ∈ u) :
    ∃ c : ℤ, c%2 = 0 ∧ miss ts c = a := by
  let w : Reward := fun k => if k=a then 1 else 0
  have hs : 0 < score u w := by
    have ht : 0 ≤ ((u.erase a).map w).sum := by
      apply List.sum_nonneg
      intro i hi
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
      unfold w
      split <;> omega
    rw [score,((List.perm_cons_erase ha).map w).sum_eq,List.map_cons,List.sum_cons]
    have : w a = 1 := by simp [w]
    omega
  by_contra hh
  have hz (i : ℤ) : w (cost ts i) = 0 := by
    obtain ⟨c,hc,he'⟩ := even_point hp i
    exact ite_eq_right (fun h => hh ⟨c,hc,he'.trans h⟩)
  rw [← he] at hs
  simp only [reward,hz,sum_const_zero,lt_self_iff_false] at hs

theorem edges (ht : 0 < ts.length) (hp : Centers ts) (hc : c%2=0)
    (ha : miss ts c = a) :
    cost ts c = a ∧ cost ts (c+period ts-1) = a ∧
    cost (arc c ts :: ts) (c+period ts) = a ∧
    cost (arc c ts :: ts) (c+period ts-1+period ts) = a := by
  obtain ⟨hm,he⟩ := even_period ht
  have ht' := prepend ht hp hc
  have h₁ : Test (2*period ts) (arc c ts) c := by
    refine ⟨0,?_⟩
    have h : (0:ℝ) < period ts := by exact_mod_cast period_pos ts
    simp only [arc,Int.cast_zero,zero_mul,add_zero]
    exact ⟨le_rfl,by linarith⟩
  have h₂ : Test (2*period ts) (arc c ts) (↑(c+period ts):ℝ) := by
    refine ⟨0,?_⟩
    have h : (0:ℝ) < period ts := by exact_mod_cast period_pos ts
    simp only [arc,Int.cast_zero,zero_mul,add_zero,Int.cast_add]
    exact ⟨by linarith,le_rfl⟩
  refine ⟨(both hp hc).1.trans ha,?_,?_,?_⟩
  · rw [show c+period ts-1=c-1+period ts by ring,next_cost,(both hp hc).2,ha]
  · rw [(both ht' (show (c+period ts)%2=0 by omega)).1,miss,ite_eq_left h₂,
      Nat.add_zero,Int.cast_add]
    simpa using (periodic_miss ts c 1).trans ha
  · rw [show c+period ts-1+period ts=c-1+period (arc c ts :: ts) by rw [period_cons]; ring,
      next_cost,(both ht' hc).2,miss,ite_eq_left h₁,Nat.add_zero,ha]

theorem new_score (ht : 0 < ts.length) (hp : Centers ts) (hc : c%2=0)
    (ha : miss ts c = a) (f : Reward) :
    reward (arc c ts :: ts) f = reward ts (fun k => f k + f (k+1)) + 2 * gap f a := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := edges ht hp hc ha
  have hm := (even_period ht).1
  have hleft : c ∈ Ico c (c+period ts) := mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hright : c+period ts-1 ∈ Ico c (c+period ts) := mem_Ico.mpr ⟨by omega,by omega⟩
  have fees : 2 * gap f a =
      ∑ i ∈ Ico c (c+period ts), ((if i = c then gap f a else 0) +
        (if i = c+period ts-1 then gap f a else 0)) := by
    rw [sum_add_distrib]
    simp only [sum_ite_eq',ite_eq_left hleft,ite_eq_left hright,two_mul]
  rw [reward_split _ _ _ c,reward_shift ts _ c,fees,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  have hcost : cost (arc c ts :: ts) i = cost ts i := by
    apply inside_cost
    · change (c:ℝ) ≤ i
      exact_mod_cast hi₁
    · change (i:ℝ)+1 ≤ (c:ℝ)+period ts
      exact_mod_cast (show i+1 ≤ c+period ts by omega)
  rw [hcost]
  by_cases hl : i = c
  · subst i
    rw [h₁,h₃,ite_eq_left rfl,ite_eq_right (by omega)]
    unfold gap
    omega
  rw [ite_eq_right hl]
  by_cases hr : i = c+period ts-1
  · subst i
    rw [h₂,h₄,ite_eq_left rfl]
    unfold gap
    omega
  rw [ite_eq_right hr]
  have hcost' : cost (arc c ts :: ts) (i+period ts) = cost ts i + 1 := by
    rw [gap_cost,next_cost]
    · simp only [arc,Int.cast_add]
      exact_mod_cast (show c+period ts < i+period ts by omega)
    · simp only [arc,Int.cast_add]
      exact_mod_cast (show i+period ts+1 < c+2*period ts by omega)
  rw [hcost',zero_add,add_zero]

theorem construct (r p : ℕ) (hu : Full u) (ht : 0 < ts.length)
    (hs : Halves ts) (hp : Centers ts) (he : reward ts = score u) :
    ∃ ys : List Arc, ys.length = ts.length+p ∧ Halves ys ∧ reward ys = score (greedy r p u) := by
  induction p generalizing ts u with
  | zero => exact ⟨ts,rfl,hs,he⟩
  | succ p ih =>
    have h := pick_mem hu r p
    obtain ⟨c,hc,ha⟩ := find_center hp he h
    have hf : reward (arc c ts :: ts) = score (grow u (pick u r p)) := by
      funext f
      rw [new_score ht hp hc ha,he,grow_value h]
    obtain ⟨ys,hy,hs',he'⟩ :=
      ih (full_grow hu h) (show 0 < (arc c ts :: ts).length by simp)
        (show Halves (arc c ts :: ts) from ⟨rfl,hs⟩) (prepend ht hp hc) hf
    refine ⟨ys,?_,hs',he'⟩
    rw [List.length_cons] at hy
    omega

theorem achieved (r p : ℕ) :
    ∃ ts : List Arc, ts.length = p+1 ∧ Halves ts ∧
      (#(hits ts r) : ℤ) = result r p := by
  have hs : Halves base := ⟨by simp [period],trivial⟩
  obtain ⟨ts,ht,ha,he⟩ := construct r p full_single (by decide : 0 < base.length)
    hs base_centers base_score
  refine ⟨ts,?_,ha,?_⟩
  · rw [ht,show base.length=1 from rfl,add_comm]
  · rw [← reward_hits,he,result]

theorem sharp (r p : ℕ) :
    (∀ ts : List Arc, ts.length = p+1 → valid ts →
      (#(hits ts r) : ℤ) ≤ result r p) ∧
    (∃ ts : List Arc, ts.length = p+1 ∧ valid ts ∧ Halves ts ∧
      (#(hits ts r) : ℤ) = result r p) := by
  constructor
  · intro ts ht hv
    simpa only [ht,Nat.add_sub_cancel] using upper r hv (by omega)
  · obtain ⟨ts,ht,hh,he⟩ := achieved r p
    exact ⟨ts,ht,halves_valid hh,hh,he⟩


end

end ExactResults.ArcAttainment
