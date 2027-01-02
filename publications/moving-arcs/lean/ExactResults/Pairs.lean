module

public import ExactResults.Prices

/-!
# Greedy choice of one pair and a dual optimum

The rewards are integers. Each stage is allowed a total of two
upgrades, even if they have different costs.
-/

@[expose] public section

namespace ExactResults.Pairs

open ExactResults.Prices

/-- A list contains one entry for each pair of cells. -/
def top : List ℕ → ℕ
  | [] => 0
  | a :: u => max a (top u)

def Full (u : List ℕ) : Prop := ∀ k, k ≤ top u → k ∈ u

/-- Keep the old list. The second copy of each pair costs one more,
except for one selected occurrence, which retains its previous cost. -/
def grow (u : List ℕ) (a : ℕ) := u ++ a :: (u.erase a).map Nat.succ

def pick (u : List ℕ) (r p : ℕ) := min (top u) (mode r p)

def greedy (r : ℕ) : ℕ → List ℕ → List ℕ
  | 0, u => u
  | p+1, u => greedy r p (grow u (pick u r p))

/-- Total reward, over cells rather than pairs. -/
abbrev Profile := Reward → ℤ

def score (u : List ℕ) : Profile := fun f => 2 * (u.map f).sum

def result (r p : ℕ) : ℤ := score (greedy r p [0]) (payoff r)

variable {u : List ℕ} {a k m p r : ℕ}

theorem member (hk : k ∈ u) : k ≤ top u := by
  induction u with
  | nil => cases hk
  | cons i l ih =>
    rcases List.mem_cons.mp hk with h|h
    · rw [h,top]; exact le_max_left _ _
    · exact (ih h).trans (le_max_right i _)

theorem max_le (h : ∀ k ∈ u, k ≤ m) : top u ≤ m := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    apply max_le_iff.mpr
    exact ⟨h i List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem full_single : Full [0] := by
  intro i hi
  simp [top] at hi
  simp [hi]

theorem pick_mem (hu : Full u) (r p : ℕ) : pick u r p ∈ u :=
  hu _ (min_le_left _ _)

theorem grow_cap (ha : a ∈ u) : top (grow u a) ≤ top u + 1 := by
  apply max_le
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact Nat.le_succ_of_le (member h)
  rcases List.mem_cons.mp h with h|h
  · exact h.symm ▸ Nat.le_succ_of_le (member ha)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact Nat.succ_le_succ (member (List.erase_subset hi))

theorem full_grow (hu : Full u) (ha : a ∈ u) : Full (grow u a) := by
  intro x hx
  by_cases h : x ≤ top u
  · exact List.mem_append.mpr (Or.inl (hu _ h))
  have hx' := hx.trans (grow_cap ha)
  by_contra h'
  have htop : top (grow u a) ≤ top u := by
    apply max_le
    intro i hi
    have ha' := (member hi).trans (grow_cap ha)
    have hne : i ≠ x := by intro he; exact h' (he ▸ hi)
    omega
  omega

theorem strict_grow (hu : Full u) (ha : a < top u) :
    top u + 1 ≤ top (grow u a) := by
  apply member
  apply List.mem_append.mpr
  right
  exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr
    ⟨top u,(List.mem_erase_of_ne ha.ne').mpr (hu _ le_rfl),rfl⟩))

theorem mode_step (r p : ℕ) : mode r p ≤ mode r (p+1) + 1 := by
  unfold mode
  omega

theorem grow_value (ha : a ∈ u) (f : Reward) :
    score (grow u a) f = score u (fun k => f k + f (k+1)) + 2 * gap f a := by
  have h := ((List.perm_cons_erase ha).map (fun k => f (k+1))).sum_eq
  simp only [List.map_cons,List.sum_cons] at h
  simp only [score,grow,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
    List.map_map,Function.comp_def,List.sum_map_add,gap,Nat.succ_eq_add_one]
  omega

/-- An upper bound for one stage, for every price and every decreasing
reward. Geometry below supplies this bound for actual grid cells. -/
def Charged (A B : Profile) : Prop :=
  ∀ f : Reward, Antitone f → ∀ c : ℤ, 0 ≤ c → B f ≤ A (step f c) + 2*c

inductive Run : ℕ → Profile → Profile → Prop
  | nil (A) : Run 0 A A
  | cons {n A B C} : Charged A B → Run n B C → Run (n+1) A C

theorem grow_price (ha : a ∈ u) {f : Reward}
    (hc : ∀ k ∈ u, gap f k ≤ gap f a) :
    score (grow u a) f = score u (step f (gap f a)) + 2 * gap f a := by
  rw [grow_value ha]
  have he : u.map (step f (gap f a)) = u.map (fun k => f k + f (k+1)) := by
    apply List.map_congr_left
    intro i hi
    have := hc i hi
    unfold step
    omega
  simp only [score,he]

/-- A price for each remaining level gives a bound on every competing
tree. For the constructed pairs the bound is attained. -/
theorem certificate (r p : ℕ) (hu : Full u) :
    ∃ (f : Reward) (b : ℤ), Antitone f ∧ Left r p f ∧
      (mode r p + 1 < top u → Right r p f) ∧
      score (greedy r p u) (payoff r) = score u f + b ∧
      ∀ {A B : Profile}, Run p A B → B (payoff r) ≤ A f + b := by
  induction p generalizing u with
  | zero =>
    obtain ⟨h,h₁,h₂⟩ := initial r
    refine ⟨payoff r,0,h,h₁,fun _ => h₂,by simp [greedy],?_⟩
    intro A B he
    cases he
    simp
  | succ p ih =>
    let a := pick u r p
    have ha : a ∈ u := pick_mem hu r p
    obtain ⟨f,b,hm,hl,hr,he,hb⟩ := ih (full_grow hu ha)
    have hs : mode r p < top u → Right r p f := by
      intro h
      have ht : a < top u := lt_of_le_of_lt (min_le_right _ _) h
      apply hr
      have := strict_grow hu ht
      omega
    let c := gap f a
    have hc : 0 ≤ c := sub_nonneg.mpr (hm (by omega))
    have hcap : ∀ k ∈ u, gap f k ≤ gap f a :=
      fun _ hk => best_present hl hs (member hk)
    refine ⟨step f c,b+2*c,step_mono hm hc,step_left hl c,?_,?_,?_⟩
    · intro h
      have hmo := mode_step r p
      have ht : a < top u := lt_of_le_of_lt (min_le_right _ _) (by omega)
      have hright := hr (show mode r p + 1 < top (grow u a) by
        have := strict_grow hu ht
        omega)
      apply step_right hright
      have heqa : a = mode r p := min_eq_right (by omega)
      unfold c
      rw [heqa]
      exact best_global hl hright
    · change score (greedy r p (grow u a)) (payoff r) = _
      rw [he,grow_price ha hcap]
      unfold c
      omega
    · intro A B h
      cases h with
      | cons h₁ h₂ =>
        have h₃ := hb h₂
        have h₄ := h₁ f hm c hc
        omega

theorem optimal {A B : Profile} (h : Run p A B)
    (h₀ : ∀ f, Antitone f → A f ≤ 2 * f 0) (r : ℕ) :
    B (payoff r) ≤ result r p := by
  obtain ⟨f,b,hm,_,_,he,hb⟩ := certificate r p full_single
  have hv := h₀ f hm
  rw [result,he]
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact (hb h).trans (by omega)

end ExactResults.Pairs
