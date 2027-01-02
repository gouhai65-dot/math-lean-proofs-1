module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Sharpness of the integer density bound for [k]-Roman cylinders

The layer coordinate is one-based, with two zero boundary layers. All
conditions and the cost use only the physical layers and their neighbours.
The cyclic coordinate runs over Fin m. The theorems on cylinders require m ≥ 3.
-/

@[expose] public section
namespace ExactResults.Cylinders

open Finset

def active (x : ℕ) : ℕ := if x = 0 then 0 else 1

def legalAt (k a l r p q : ℕ) : Prop :=
  a ≤ k+1 ∧ (a < k →
    k + (active l + active r + active p + active q) ≤ a + l + r + p + q)

def deficit (k a l r p q : ℕ) : ℕ := if a+l+r+p+q < k+1 then 1 else 0

theorem active_le (a : ℕ) : active a ≤ a := by unfold active; split <;> omega

theorem isolated {k a l r p q : ℕ} (h : legalAt k a l r p q)
    (hd : deficit k a l r p q ≠ 0) :
    a = k ∧ l = 0 ∧ r = 0 ∧ p = 0 ∧ q = 0 := by
  unfold deficit at hd
  have hh := h.2
  unfold active at hh
  split at hd <;> split_ifs at hh <;> omega

theorem surplus {k a l r p q : ℕ} (h : legalAt k a l r p q)
    (hk : 1 ≤ k) (ha : a = 0) (hadj : l = k ∨ r = k) :
    k + 2 ≤ a + l + r + p + q := by
  have hh := h.2 (by omega)
  unfold active at hh
  split_ifs at hh <;> omega

variable {m : ℕ} [NeZero m]

abbrev Grid (m : ℕ) := ℕ → Fin m → ℕ

def Legal (k n : ℕ) (f : Grid m) : Prop :=
  (∀ i, f 0 i = 0) ∧ (∀ i, f (n+1) i = 0) ∧
  ∀ j, 1 ≤ j → j ≤ n → ∀ i, legalAt k (f j i)
    (f j (i-1)) (f j (i+1)) (f (j-1) i) (f (j+1) i)

def debt (k : ℕ) (f : Grid m) (j : ℕ) (i : Fin m) : ℕ :=
  deficit k (f j i) (f j (i-1)) (f j (i+1)) (f (j-1) i) (f (j+1) i)

def layer (f : Grid m) (j : ℕ) : ℕ := ∑ i, f j i

def total (w : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ range n, w (j+1)

def weight (n : ℕ) (f : Grid m) := total (layer f) n

variable {k n j : ℕ} {f : Grid m}

theorem debt_le (k : ℕ) (f : Grid m) (j : ℕ) (i : Fin m) : debt k f j i ≤ 1 := by
  unfold debt deficit
  split <;> omega

theorem local_charge (hk : 1 ≤ k) (h : Legal k n f) (hj : 1 ≤ j) (hn : j ≤ n)
    (i : Fin m) :
    2*(k+1) + debt k f j (i-1) + debt k f j (i+1) ≤
      2*(f j i + f j (i-1) + f j (i+1) + f (j-1) i + f (j+1) i) + 2*debt k f j i := by
  have hl := h.2.2 j hj hn
  have dl := debt_le k f j (i-1)
  have dr := debt_le k f j (i+1)
  by_cases left : debt k f j (i-1) = 0
  · by_cases right : debt k f j (i+1) = 0
    · by_cases here : debt k f j i = 0
      · unfold debt deficit at here
        split at here <;> omega
      · have hi := isolated (hl i) here
        omega
    · obtain ⟨hr, ha, _⟩ := isolated (hl (i+1)) right
      rw [add_sub_cancel_right] at ha
      have hs := surplus (hl i) hk ha (.inr hr)
      omega
  · obtain ⟨hlft, _, ha, _⟩ := isolated (hl (i-1)) left
    rw [sub_add_cancel] at ha
    have hs := surplus (hl i) hk ha (.inl hlft)
    omega

theorem layer_cover (hk : 1 ≤ k) (h : Legal k n f) (hj : 1 ≤ j) (hn : j ≤ n) :
    m*(k+1) ≤ 3*layer f j + layer f (j-1) + layer f (j+1) := by
  have hs := sum_le_sum (s := univ) (fun i _ => local_charge hk h hj hn i)
  have left (a : Fin m → ℕ) : (∑ i, a (i-1)) = ∑ i, a i :=
    (Equiv.subRight (1 : Fin m)).sum_comp a
  have right (a : Fin m → ℕ) : (∑ i, a (i+1)) = ∑ i, a i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin m)) a
  simp only [sum_add_distrib, ← mul_sum, left, right, sum_const, card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul] at hs
  unfold layer
  rw [Nat.mul_add m k 1, Nat.mul_one]
  omega

/-! The remainder of the argument works with an arbitrary integral sequence. -/

def slack (M : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  3*w i + w (i-1) + w (i+1) - M

def Covers (M n : ℕ) (w : ℕ → ℕ) : Prop :=
  w 0 = 0 ∧ w (n+1) = 0 ∧
    ∀ i, 1 ≤ i → i ≤ n → M ≤ 3*w i + w (i-1) + w (i+1)

variable {M : ℕ} {w : ℕ → ℕ}

theorem covers_of_legal (hk : 1 ≤ k) (h : Legal k n f) :
    Covers (m*(k+1)) n (layer f) := by
  refine ⟨?_, ?_, fun _ => layer_cover hk h⟩
  · simp [layer, h.1]
  · simp [layer, h.2.1]

theorem balance (h : Covers M n w) (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    3*w i + w (i-1) + w (i+1) = M + slack M w i := by
  have hc := h.2.2 i hi hin
  unfold slack
  omega

theorem total_succ (w : ℕ → ℕ) (t : ℕ) :
    total w (t+1) = total w t + w (t+1) := by
  simp [total, sum_range_succ]

theorem total_identity (h : Covers M n w) :
    5 * total w n = n*M + w 1 + w n + total (slack M w) n := by
  have aux (t : ℕ) (ht : t ≤ n) :
      5 * total w t + w (t+1) = t*M + w 1 + w t + total (slack M w) t := by
    induction t with
    | zero => simp [total, h.1]
    | succ t ih =>
      have hb := balance h (t+1) (by omega) ht
      rw [Nat.add_sub_cancel] at hb
      rw [total_succ, total_succ (slack M w), Nat.succ_mul t M]
      have := ih (by omega)
      omega
  simpa only [h.2.1, Nat.add_zero] using aux n (le_refl _)

theorem single_le_total (a : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    a i ≤ total a n := by
  have hh := single_le_sum (f := fun j => a (j+1)) (s := range n)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : i-1 < n))
  simpa [total, Nat.sub_add_cancel hi] using hh

theorem ends_le_total (a : ℕ → ℕ) (hn : 2 ≤ n) :
    a 1 + a n ≤ total a n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [total_succ]
  exact Nat.add_le_add_right (single_le_total a (by decide) (by omega)) _

theorem left_pair (h : Covers M n w) (hn : 2 ≤ n) :
    2*M + w 3 ≤ 8*w 1 + total (slack M w) n := by
  have a := balance h 1 (by decide) (by omega)
  have b := balance h 2 (by decide) hn
  have c := single_le_total (slack M w) (i := 2) (by decide) hn
  norm_num [h.1] at a b
  omega

theorem right_pair (h : Covers M n w) (hn : 2 ≤ n) :
    2*M + w (n-2) ≤ 8*w n + total (slack M w) n := by
  have a := balance h n (by omega) (by omega)
  have b := balance h (n-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at b
  rw [show n-1-1 = n-2 by omega] at b
  have c := single_le_total (n := n) (slack M w) (i := n-1) (by omega) (by omega)
  have := h.2.1
  omega

theorem uniform_boundary (h : Covers M n w) (hn : 1 ≤ n) :
    2*(n*M) + M ≤ 10 * total w n := by
  have ht := total_identity h
  by_cases hs : n = 1
  · subst n
    have hb := balance h 1 (by decide) (by decide)
    have hzero : w 2 = 0 := h.2.1
    norm_num [total, h.1, hzero] at hb ⊢
    omega
  have hl := left_pair h (by omega)
  have hr := right_pair h (by omega)
  omega

theorem cylinder_boundary (hk : 1 ≤ k) (hn : 1 ≤ n) (h : Legal k n f) :
    2*(n*(m*(k+1))) + m*(k+1) ≤ 10 * weight n f :=
  uniform_boundary (covers_of_legal hk h) hn


theorem rigid_end {a b c d : ℕ} (hm : M = 6 ∨ M = 8)
    (clean : 3*a + b = M)
    (hb : M ≤ 3*b + a + c) (hb' : 3*b + a + c ≤ M+1)
    (hc : M ≤ 3*c + b + d) (hc' : 3*c + b + d ≤ M+1)
    (hd : 3*d + c ≤ M+1) : False := by
  omega

theorem no_long_equality (h : Covers M n w) (hn : 3 ≤ n) (hM : M = 6 ∨ M = 8)
    (hs : total (slack M w) n ≤ 1) : False := by
  have hb (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      M ≤ 3*w i + w (i-1) + w (i+1) ∧ 3*w i + w (i-1) + w (i+1) ≤ M+1 := by
    have eq := balance h i hi hin
    have he := single_le_total (slack M w) hi hin
    omega
  have ends := ends_le_total (slack M w) (show 2 ≤ n by omega)
  by_cases left : slack M w 1 = 0
  · have eq := balance h 1 (by decide) (by omega)
    have b := hb 2 (by decide) (by omega)
    have c := hb 3 (by decide) hn
    norm_num [h.1, left] at eq b c
    have d : 3*w 4 + w 3 ≤ M+1 := by
      by_cases hi : 4 ≤ n
      · have hd := hb 4 (by decide) hi
        norm_num at hd
        omega
      · have hz4 : w 4 = 0 := by simpa [show n = 3 by omega] using h.2.1
        omega
    exact rigid_end hM eq b.1 b.2 c.1 c.2 d
  · have eq := balance h n (by omega) (by omega)
    have b := hb (n-1) (by omega) (by omega)
    have c := hb (n-2) (by omega) (by omega)
    rw [show n-1-1 = n-2 by omega, show n-1+1 = n by omega] at b
    rw [show n-2-1 = n-3 by omega, show n-2+1 = n-1 by omega] at c
    have d : 3*w (n-3) + w (n-2) ≤ M+1 := by
      by_cases hi : 4 ≤ n
      · have hd := hb (n-3) (by omega) (by omega)
        rw [show n-3+1 = n-2 by omega] at hd
        omega
      · rw [show n-3 = 0 by omega, h.1]
        omega
    have := h.2.1
    exact rigid_end (a := w n) (b := w (n-1)) (c := w (n-2)) (d := w (n-3))
      hM (by omega) (by omega) (by omega) (by omega) (by omega) d


theorem small_cover (h : Covers M n w) (hn : 1 ≤ n) (hm : 6 ≤ M) (hne : M ≠ 7)
    (small : 5 * total w n ≤ n*M + 5) :
    (M = 6 ∧ n = 1) ∨ (M = 8 ∧ n = 2) := by
  by_cases one : n = 1
  · subst n
    have a := balance h 1 (by decide) (by decide)
    have hz : w 2 = 0 := h.2.1
    norm_num [h.1, hz, total] at a small
    omega
  have hl := left_pair h (by omega)
  have hr := right_pair h (by omega)
  have ht := total_identity h
  have limits : (M = 6 ∨ M = 8) ∧ total (slack M w) n ≤ 1 := by omega
  by_cases two : n = 2
  · subst n
    have s := ends_le_total w (show 2 ≤ 2 by decide)
    omega
  exact False.elim (no_long_equality h (by omega) limits.1 limits.2)

omit [NeZero m] in
theorem small_product (hm : 3 ≤ m) (hk : 1 ≤ k) :
    6 ≤ m*(k+1) ∧ m*(k+1) ≠ 7 ∧ (m*(k+1) ≤ 8 → k = 1) := by
  have a := Nat.mul_le_mul_left m (show 2 ≤ k+1 by omega)
  have b := Nat.mul_le_mul_right (k+1) hm
  by_cases he : k = 1
  · subst k
    omega
  omega

def bound (k m n : ℕ) := n*(m*(k+1))/5 + 1

theorem lower (hm : 3 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n) (h : Legal k n f) :
    bound k m n ≤ weight n f := by
  have a := cylinder_boundary hk hn h
  have b := (small_product hm hk).1
  unfold bound
  omega

theorem only_cases (hm : 3 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n) (h : Legal k n f)
    (small : weight n f ≤ bound k m n) :
    k = 1 ∧ ((m = 3 ∧ n = 1) ∨ (m = 4 ∧ n = 2)) := by
  have hp := small_product hm hk
  unfold weight bound at small
  have hs := small_cover (covers_of_legal hk h) hn hp.1 hp.2.1 (by omega)
  have eq := hp.2.2 (by omega)
  subst k
  omega

def triangle : Grid 3 := fun j i =>
  if j = 1 ∧ i.val = 0 then 2 else 0

def prism : Grid 4 := fun j i =>
  if (j = 1 ∧ i.val = 0) ∨ (j = 2 ∧ i.val = 2) then 2 else 0

theorem triangle_ok : Legal 1 1 triangle := by
  refine ⟨by intro i; simp [triangle], by intro i; simp [triangle], ?_⟩
  intro j hj hj'
  have h : j = 1 := by omega
  subst j
  unfold legalAt active
  decide

theorem prism_ok : Legal 1 2 prism := by
  refine ⟨by intro i; simp [prism], by intro i; simp [prism], ?_⟩
  intro j hj hj'
  have h : j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl <;> unfold legalAt active <;> decide

theorem triangle_cost : weight 1 triangle = bound 1 3 1 := by decide +kernel
theorem prism_cost : weight 2 prism = bound 1 4 2 := by decide +kernel

/-- Realizing the displayed integer and ruling out every smaller weight. -/
def IsMinimum (k m n d : ℕ) [NeZero m] : Prop :=
  (∃ f : Grid m, Legal k n f ∧ weight n f = d) ∧
    ∀ f : Grid m, Legal k n f → d ≤ weight n f

/-- All positive strengths, all simple cycle sizes, all positive path lengths. -/
theorem sharp_iff (hm : 3 ≤ m) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    IsMinimum k m n (bound k m n) ↔
      k = 1 ∧ ((m = 3 ∧ n = 1) ∨ (m = 4 ∧ n = 2)) := by
  constructor
  · rintro ⟨⟨f, h, hw⟩, _⟩
    exact only_cases hm hk hn h hw.le
  · intro cases
    refine ⟨?_, fun _ => lower hm hk hn⟩
    rcases cases with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨triangle, triangle_ok, triangle_cost⟩
    · exact ⟨prism, prism_ok, prism_cost⟩

theorem higher_strength (hm : 3 ≤ m) (hk : 2 ≤ k) (hn : 1 ≤ n) (h : Legal k n f) :
    bound k m n + 1 ≤ weight n f := by
  by_contra fail
  have := only_cases hm (by omega) hn h (by omega)
  omega


/-- Two alternating eliminations at each end improve the constant for n ≥ 3. -/
theorem longer_cover (h : Covers M n w) (hn : 3 ≤ n) :
    11*(n*M) + 6*M ≤ 55*total w n := by
  have ht := total_identity h
  have single {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
      3*w i + w (i-1) + w (i+1) ≤ M + total (slack M w) n := by
    rw [balance h i hi hin]
    exact Nat.add_le_add_left (single_le_total _ hi hin) _
  have a := h.2.2 1 (by decide) (by omega)
  have b := single (i := 2) (by decide) (by omega)
  have c := h.2.2 3 (by decide) hn
  norm_num [h.1] at a b c
  by_cases h3 : n = 3
  · subst n
    have wz : w 4 = 0 := h.2.1
    omega
  have d := single (i := 4) (by decide) (by omega)
  norm_num at d
  have left : 15*M ≤ 55*w 1 + 9*total (slack M w) n := by omega
  have e := h.2.2 n (by omega) (le_refl _)
  have g := single (i := n-1) (by omega) (by omega)
  have i := h.2.2 (n-2) (by omega) (by omega)
  have j := single (i := n-3) (by omega) (by omega)
  rw [h.2.1] at e
  rw [show n-1-1 = n-2 by omega, show n-1+1 = n by omega] at g
  rw [show n-2-1 = n-3 by omega, show n-2+1 = n-1 by omega] at i
  rw [show n-3-1 = n-4 by omega, show n-3+1 = n-2 by omega] at j
  have right : 15*M ≤ 55*w n + 9*total (slack M w) n := by omega
  omega

theorem longer_boundary (hk : 1 ≤ k) (hn : 3 ≤ n) (h : Legal k n f) :
    11*(n*(m*(k+1))) + 6*(m*(k+1)) ≤ 55*weight n f :=
  longer_cover (covers_of_legal hk h) hn

/-- A family witnessing optimality of the long-cylinder coefficient. -/
def fourLayers (m t : ℕ) : Grid m := fun j _ =>
  if j = 1 ∨ j = 4 then 3*t+1 else if j = 2 ∨ j = 3 then 2*t+1 else 0

theorem four_legal (t : ℕ) : Legal (11*t+1) 4 (fourLayers m t) := by
  refine ⟨by intro i; simp [fourLayers], by intro i; simp [fourLayers], ?_⟩
  intro j hj hj' i
  have cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    norm_num [legalAt, fourLayers, active] <;> omega

omit [NeZero m] in
theorem four_cost (t : ℕ) : weight 4 (fourLayers m t) = m*(10*t+4) := by
  norm_num [weight, total, layer, fourLayers, sum_range_succ, Nat.nsmul_eq_mul]
  ring


/-- A proposed correction p/q valid even just for the square prism
cannot be larger than 1/10. -/
theorem uniform_optimal (p q : ℕ)
    (test : ∀ g : Grid 4, Legal 1 2 g → q*(2*8) + 5*p*8 ≤ 5*q*weight 2 g) :
    10*p ≤ q := by
  have h := test prism prism_ok
  rw [prism_cost, show bound 1 4 2 = 4 by decide] at h
  omega

/-- Any rational correction valid already at m = 3, n = 4 for all strengths
is at most 6/55. The proof uses one explicit test strength depending on q. -/
theorem longer_optimal (p q : ℕ)
    (test : ∀ s : ℕ, 1 ≤ s → ∀ g : Grid 3, Legal s 4 g →
      q*(4*(3*(s+1))) + 5*p*(3*(s+1)) ≤ 5*q*weight 4 g) : 55*p ≤ 6*q := by
  let t := 12*q+1
  have h := test (11*t+1) (by omega) (fourLayers 3 t) (four_legal t)
  rw [four_cost] at h
  by_contra bad
  have r := Nat.mul_le_mul_right t (show 6*q+1 ≤ 55*p by omega)
  have lhs : q*(4*(3*(11*t+1+1))) + 5*p*(3*(11*t+1+1)) =
      132*(q*t) + 24*q + 3*(55*p*t) + 30*p := by ring
  have rhs : 5*q*(3*(10*t+4)) = 150*(q*t)+60*q := by ring
  rw [lhs, rhs] at h
  rw [show (6*q+1)*t = 6*(q*t)+t by ring] at r
  omega

/-- Coefficients valid simultaneously for all circumferences and strengths,
with at least L layers. The two theorems below use L = 1 and L = 3. -/
def coefficients (L : ℕ) : Set ℝ :=
  {c | ∀ (m k n : ℕ) [NeZero m], 3 ≤ m → 1 ≤ k → L ≤ n →
    ∀ f : Grid m, Legal k n f →
      (m : ℝ) * (k + 1) * ((n : ℝ) / 5 + c) ≤ (weight n f : ℝ)}

theorem best_uniform : IsGreatest (coefficients 1) (1 / 10) := by
  constructor
  · intro b s d _ _ hs hd g hg
    have h : (2 : ℝ) * (d * (b * (s+1))) + b * (s+1) ≤ 10 * (weight d g : ℝ) := by
      exact_mod_cast cylinder_boundary hs hd hg
    linarith only [h]
  · intro c hc
    have h := hc 4 1 2 (by decide) (by decide) (by decide) prism prism_ok
    rw [prism_cost, show bound 1 4 2 = 4 by decide] at h
    norm_num at h
    linarith only [h]

theorem best_longer : IsGreatest (coefficients 3) (6 / 55) := by
  constructor
  · intro b s d _ _ hs hd g hg
    have h : (11 : ℝ) * (d * (b * (s+1))) + 6 * (b * (s+1)) ≤
        55 * (weight d g : ℝ) := by
      exact_mod_cast longer_boundary hs hd hg
    linarith only [h]
  · intro c hc
    by_contra! h
    have hp : 0 < 55 * c - 6 := by linarith
    obtain ⟨t, ht⟩ := exists_nat_gt (12 / (55 * c - 6))
    have large := (div_lt_iff₀ hp).mp ht
    have test := hc 3 (11*t+1) 4 (by decide) (by omega) (by decide)
      (fourLayers 3 t) (four_legal t)
    rw [four_cost] at test
    push_cast at test
    linarith only [h, large, test]

end ExactResults.Cylinders
