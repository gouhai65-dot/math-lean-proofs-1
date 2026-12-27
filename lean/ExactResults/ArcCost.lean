module

public import ExactResults.Pairs

/-!
# Costs of closed real cells under time-dependent semicircles

The full circle has one unit of length per grid cell. The cost of a
cell is the least number of failed tests at any single point of it.
-/

@[expose] public section

namespace ExactResults.ArcCost

open Finset ExactResults.Prices ExactResults.Pairs

noncomputable section

open scoped Classical

structure Arc where
  start : ℝ
  width : ℝ

def period (ts : List Arc) : ℤ := 2^ts.length

def valid : List Arc → Prop
  | [] => True
  | t :: ts => 0 ≤ t.width ∧ t.width < (period ts : ℝ)+1 ∧ valid ts

def Test (M : ℤ) (t : Arc) (x : ℝ) : Prop :=
  ∃ j : ℤ, t.start ≤ x + j*(M:ℝ) ∧ x + j*(M:ℝ) ≤ t.start+t.width

def miss : List Arc → ℝ → ℕ
  | [], _ => 0
  | t :: ts, x => miss ts x + if Test (2 * period ts) t x then 0 else 1

def InCell (i : ℤ) (x : ℝ) : Prop := (i:ℝ) ≤ x ∧ x ≤ i + 1

theorem realized (ts : List Arc) (i : ℤ) :
    ∃ k, ∃ x, InCell i x ∧ miss ts x = k :=
  ⟨_,(i:ℝ),⟨le_rfl,by linarith⟩,rfl⟩

def cost (ts : List Arc) (i : ℤ) : ℕ := Nat.find (realized ts i)

def reward (ts : List Arc) : Profile :=
  fun f => ∑ i ∈ Ico (0:ℤ) (period ts), f (cost ts i)

def hits (ts : List Arc) (r : ℕ) : Finset ℤ :=
  (Ico (0:ℤ) (period ts)).filter (fun i => ∃ x, InCell i x ∧ miss ts x ≤ r)

variable {ts : List Arc} {t : Arc} {x : ℝ} {i M : ℤ} {k : ℕ}

theorem attainment (ts : List Arc) (i : ℤ) :
    ∃ x, InCell i x ∧ miss ts x = cost ts i := Nat.find_spec (realized ts i)

theorem cost_le (ts : List Arc) (hx : InCell i x) : cost ts i ≤ miss ts x :=
  Nat.find_min' (realized ts i) ⟨x,hx,rfl⟩

theorem cost_iff : cost ts i ≤ k ↔ ∃ x, InCell i x ∧ miss ts x ≤ k := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := attainment ts i
    exact ⟨x,hx,he.le.trans h⟩
  · rintro ⟨x,hx,h⟩
    exact (cost_le ts hx).trans h

theorem reward_hits (ts : List Arc) (r : ℕ) :
    reward ts (payoff r) = (#(hits ts r) : ℤ) := by
  unfold reward payoff hits
  simp_rw [← cost_iff]
  exact sum_boole _ _

theorem period_pos (ts : List Arc) : 0 < period ts := by unfold period; positivity

theorem period_cons (t : Arc) (ts : List Arc) : period (t :: ts) = 2 * period ts := by
  simp only [period,List.length_cons,pow_succ']

theorem periodic_test (M : ℤ) (t : Arc) (x : ℝ) (k : ℤ) :
    Test M t (x+k*(M:ℝ)) ↔ Test M t x := by
  constructor
  · rintro ⟨j,h⟩
    use k+j
    rw [Int.cast_add,add_mul,← add_assoc]
    exact h
  · rintro ⟨j,h⟩
    use j-k
    rw [show x+(k:ℝ)*M+((↑(j-k):ℝ))*M=x+j*(M:ℝ) by push_cast; ring]
    exact h

theorem periodic_miss (ts : List Arc) (x : ℝ) (k : ℤ) :
    miss ts (x+k*(period ts:ℝ)) = miss ts x := by
  induction ts generalizing k with
  | nil => rfl
  | cons t ts ih =>
    rw [period_cons,miss,miss,periodic_test]
    have he : (k:ℝ)*↑(2*period ts) = (↑(k*2):ℝ)*period ts := by push_cast; ring
    rw [he,ih]

theorem shift_cost_le (ts : List Arc) (i k : ℤ) :
    cost ts (i+k*period ts) ≤ cost ts i := by
  obtain ⟨x,⟨h₁,h₂⟩,he⟩ := attainment ts i
  rw [← he,← periodic_miss ts x k]
  apply cost_le
  unfold InCell
  push_cast
  constructor <;> linarith

theorem shift_cost (ts : List Arc) (i k : ℤ) :
    cost ts (i+k*period ts) = cost ts i := by
  refine le_antisymm (shift_cost_le ts i k) ?_
  have h := shift_cost_le ts (i+k*period ts) (-k)
  rwa [show i+k*period ts + -k*period ts = i by ring] at h

theorem next_cost (ts : List Arc) (i : ℤ) :
    cost ts (i+period ts) = cost ts i := by simpa using shift_cost ts i 1

theorem reward_shift (ts : List Arc) (f : Reward) (l : ℤ) :
    reward ts f = ∑ i ∈ Ico l (l+period ts), f (cost ts i) := by
  let M := period ts
  have hm : 0 < M := period_pos ts
  let g (a b : ℤ) := (a-b)%M+b
  have bound (a b : ℤ) : g a b ∈ Ico b (b+M) := by
    rw [mem_Ico]
    unfold g
    have := Int.emod_nonneg (a-b) hm.ne'
    have := Int.emod_lt_of_pos (a-b) hm
    omega
  have lift (a b : ℤ) : g a b = a + (-((a-b)/M))*M := by
    unfold g
    linarith only [Int.emod_add_mul_ediv (a-b) M]
  have rev (a b d : ℤ) (ha : a ∈ Ico b (b+M)) : g (g a d) b = a := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha
    rw [lift a d]
    unfold g
    rw [show a + -((a-d)/M)*M-b = (a-b) + -((a-d)/M)*M by ring,
      Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  unfold reward
  apply sum_bij' (fun i _ => g i l) (fun i _ => g i 0)
  · exact fun i _ => bound i l
  · intro i _
    simpa only [zero_add] using bound i 0
  · intro i hi
    exact rev i 0 l (by simpa only [zero_add] using hi)
  · exact fun i hi => rev i l 0 hi
  · intro i _
    rw [lift]
    exact congrArg f (shift_cost ts i _).symm

theorem reward_split (ts : List Arc) (t : Arc) (f : Reward) (l : ℤ) :
    reward (t :: ts) f =
      ∑ i ∈ Ico l (l+period ts), (f (cost (t :: ts) i) +
        f (cost (t :: ts) (i+period ts))) := by
  rw [reward_shift _ _ l,period_cons,sum_add_distrib,
    sum_Ico_add' (fun i => f (cost (t :: ts) i)) l (l+period ts) (period ts)]
  have hp := period_pos ts
  have hd : Disjoint (Ico l (l+period ts)) (Ico (l+period ts) (l+period ts+period ts)) := by
    refine disjoint_left.mpr ?_
    intro i h h'
    exact (not_le_of_gt (mem_Ico.mp h).2) (mem_Ico.mp h').1
  rw [← sum_union hd,Ico_union_Ico_eq_Ico (by omega) (by omega),
    show l+period ts+period ts=l+2*period ts by ring]

theorem cost_cons (t : Arc) (ts : List Arc) (i : ℤ) :
    cost ts i ≤ cost (t :: ts) i := by
  obtain ⟨x,hx,he⟩ := attainment (t :: ts) i
  rw [← he,miss]
  exact (cost_le ts hx).trans (Nat.le_add_right ..)

theorem cost_cons_upper (t : Arc) (ts : List Arc) (i : ℤ) :
    cost (t :: ts) i ≤ cost ts i + 1 := by
  obtain ⟨x,hx,he⟩ := attainment ts i
  apply (cost_le (t :: ts) hx).trans
  rw [miss,he]
  split <;> omega

theorem clear_gap {M : ℤ} (hm : 0 < M)
    (h₁ : t.start+t.width < x) (h₂ : x < t.start+(M:ℝ)) :
    ¬ Test M t x := by
  rintro ⟨j,hx,hy⟩
  rcases le_or_gt 0 j with hj|hj
  · have hj' : (0:ℝ) ≤ j := by exact_mod_cast hj
    have hm' : (0:ℝ) < M := by exact_mod_cast hm
    linarith [mul_nonneg hj' hm'.le]
  · have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have hm' : (0:ℝ) < M := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_right hj' hm'.le]

theorem gap_cost (h₁ : t.start+t.width < (i:ℝ)) (h₂ : (i:ℝ)+1 < t.start+2*period ts) :
    cost (t :: ts) i = cost ts i + 1 := by
  refine le_antisymm (cost_cons_upper _ _ _) ?_
  obtain ⟨x,hx,he⟩ := attainment (t :: ts) i
  have hn : ¬ Test (2*period ts) t x := by
    apply clear_gap (by have := period_pos ts; omega) (h₁.trans_le hx.1)
    push_cast
    exact hx.2.trans_lt h₂
  rw [← he,miss,ite_eq_right hn]
  exact Nat.add_le_add_right (cost_le ts hx) 1

theorem inside_cost (h₁ : t.start ≤ (i:ℝ)) (h₂ : (i:ℝ)+1 ≤ t.start+t.width) :
    cost (t :: ts) i = cost ts i := by
  refine le_antisymm ?_ (cost_cons _ _ _)
  obtain ⟨x,hx,he⟩ := attainment ts i
  have hy : Test (2*period ts) t x :=
    ⟨0,by simpa only [Int.cast_zero,zero_mul,add_zero] using And.intro (h₁.trans hx.1) (hx.2.trans h₂)⟩
  apply (cost_le (t :: ts) hx).trans
  rw [miss,ite_eq_left hy,he,Nat.add_zero]

/-- Relative to the chosen lift, all but the first two cells in the
second block lie strictly in the gap. -/
theorem second_gap (hw : t.width < (period ts:ℝ)+1)
    (hi : i ∈ Ico (⌈t.start⌉-1) (⌈t.start⌉-1+period ts))
    (hn : i ≠ ⌈t.start⌉-1) (hn' : i ≠ ⌈t.start⌉) :
    cost (t :: ts) (i+period ts) = cost ts i + 1 := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  rw [gap_cost,next_cost]
  · have hh : (⌈t.start⌉:ℝ)+1 ≤ i := by exact_mod_cast (show ⌈t.start⌉+1 ≤ i by omega)
    push_cast
    linarith [Int.le_ceil t.start]
  · have hh : (i:ℝ)+2 ≤ ⌈t.start⌉+period ts := by
      exact_mod_cast (show i+2 ≤ ⌈t.start⌉+period ts by omega)
    push_cast
    linarith [Int.ceil_lt_add_one t.start]

theorem two_fees (s : Finset ℤ) (a b c : ℤ) (hc : 0 ≤ c) :
    (∑ i ∈ s, ((if i = a then c else 0) + (if i = b then c else 0))) ≤ 2*c := by
  rw [sum_add_distrib]
  simp only [sum_ite_eq']
  split_ifs <;> omega

theorem charged (hw : t.width < (period ts:ℝ)+1) :
    Charged (reward ts) (reward (t :: ts)) := by
  intro f hf c hc
  let l := ⌈t.start⌉-1
  let s := Ico l (l+period ts)
  rw [reward_split _ _ _ l,reward_shift ts _ l]
  apply le_trans _ (add_le_add_right (two_fees s l ⌈t.start⌉ c hc) _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h₁ := hf (cost_cons t ts i)
  have h₂ := hf (cost_cons t ts (i+period ts))
  rw [next_cost] at h₂
  unfold step gap
  by_cases hx : i = l
  · rw [ite_eq_left hx]
    split_ifs <;> omega
  rw [ite_eq_right hx]
  by_cases hy : i = ⌈t.start⌉
  · rw [ite_eq_left hy]; omega
  rw [ite_eq_right hy,second_gap hw hi hx hy]
  omega

theorem base_bound (t : Arc) (f : Reward) (hf : Antitone f) :
    reward [t] f ≤ 2 * f 0 := by
  unfold reward
  apply (sum_le_sum (s:=Ico (0:ℤ) (period [t])) (g:=fun _ => f 0)
    (fun i _ => hf (Nat.zero_le (cost [t] i)))).trans
  simp only [sum_const,Int.card_Ico,period,List.length_singleton,pow_one,sub_zero]
  simp [two_mul]

theorem run_snoc {A B C : Profile} {n : ℕ} (hr : Run n A B) (hc : Charged B C) :
    Run (n+1) A C := by
  induction hr with
  | nil => exact Run.cons hc (Run.nil _)
  | cons h _ ih => exact Run.cons h (ih hc)

theorem run_of_valid (hv : valid ts) (hn : 0 < ts.length) :
    ∃ t, Run (ts.length-1) (reward [t]) (reward ts) := by
  induction ts with
  | nil => simp at hn
  | cons t ts ih =>
    by_cases ht : ts.length = 0
    · have := List.length_eq_zero_iff.mp ht
      subst ts
      exact ⟨t, Run.nil _⟩
    obtain ⟨z,hz⟩ := ih hv.2.2 (by omega)
    refine ⟨z,?_⟩
    rw [List.length_cons,show ts.length+1-1 = ts.length-1+1 by omega]
    exact run_snoc hz (charged hv.2.1)

theorem upper (r : ℕ) (hv : valid ts) (hn : 0 < ts.length) :
    (#(hits ts r) : ℤ) ≤ result r (ts.length-1) := by
  obtain ⟨t,h⟩ := run_of_valid hv hn
  rw [← reward_hits]
  exact Pairs.optimal h (base_bound t) r


end

end ExactResults.ArcCost
