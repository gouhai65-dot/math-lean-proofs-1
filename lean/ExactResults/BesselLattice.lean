module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Consecutive ratios on the two phase lattices

The two predicates record the phase lattice, sign, first-root bound and
integral error estimate for each order. For two roots of one order the
additional hypothesis is the integral estimate on the intervening interval.
No special function is defined in this file.
-/

@[expose] public section
noncomputable section
namespace ExactResults.BesselLattice
open Real

variable {b c x y e f t : ℝ} {q : ℤ}

def lowerQ (b : ℝ) := 2*b - 4*b^2
def upperQ (b : ℝ) := 2*b + 4*b^2

/-- The error e is the magnitude of the negative correction. -/
def Lower (b x e : ℝ) : Prop :=
  3/2 < x ∧ 0 < e ∧ e*x < 3/4 * lowerQ b ∧
  ∃ m : ℤ, x - e = π * (m - (1/2 - b))

/-- The error e is the positive correction. -/
def Upper (b x e : ℝ) : Prop :=
  2 < x ∧ 0 < e ∧ e*x < 2/3 * upperQ b ∧
  ∃ m : ℤ, x + e = π * (m + b)

/-- Monotonicity and the integral bound after clearing denominators. -/
def Between (u x y e f : ℝ) : Prop :=
  f ≤ e ∧ (e - f) * x * y ≤ u * (y - x)

/-- The first positive point on a shifted half-integer lattice. -/
theorem half_lattice {d : ℝ} (hc : 0 < c) (hc' : c < 1/2) (hd : 0 < d)
    (hk : ∃ k : ℤ, d = π * (c + (k : ℝ) / 2)) : 3*c < d := by
  obtain ⟨k, rfl⟩ := hk
  have h0 : 0 ≤ k := by
    by_contra! h
    have hz : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact hd.not_ge (mul_nonpos_of_nonneg_of_nonpos pi_pos.le (by linarith))
  have h1 : (0 : ℝ) ≤ k := by exact_mod_cast h0
  exact (mul_lt_mul_of_pos_right pi_gt_three hc).trans_le
    (mul_le_mul_of_nonneg_left (by linarith) pi_pos.le)

/-- Same order. Separate the arithmetic estimate from the two choices of sign. -/
theorem same_order {u : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (hx : 0 < x) (hy : x < y) (he : 0 < e) (hsize : e*x < u)
    (hsmall : 2*u < 3*c*x) (hq : 1 ≤ q) (hxy : (q : ℝ) * y = (q+1 : ℝ) * x)
    (hg : Between u x y e f)
    (hl : ∃ k : ℤ, (q+1 : ℝ)*e - q*f = π * (c + (k : ℝ)/2)) : False := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hd : 0 < (q+1 : ℝ)*e - q*f := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hg.1)]
  have hbound := mul_lt_mul_of_pos_right (half_lattice hc hc' hd hl) hx
  have hpos : 0 < u := (mul_pos he hx).trans hsize
  have hstep : (q : ℝ) * (y-x) = x := by linarith
  have h1 := mul_le_mul_of_nonneg_left hg.2 hp.le
  have h2 : (q : ℝ) * (e-f) * x ≤ u := by
    apply le_of_mul_le_mul_right _ (hx.trans hy)
    calc
      _ = (q : ℝ) * ((e-f) * x * y) := by ring
      _ ≤ (q : ℝ) * (u * (y-x)) := h1
      _ = u * ((q : ℝ) * (y-x)) := by ring
      _ ≤ u * y := by rw [hstep]; exact mul_le_mul_of_nonneg_left hy.le hpos.le
  linarith

/-- Auxiliary phase estimates used in the two mixed cases. -/
theorem mixed_small (hb : 0 < b) (hb' : b ≤ 1/4)
    (hl : Lower b x e) (hu : Upper b y f) : e + f < 1/2 := by
  have he : e < 1/8 := by
    have hh := hl.2.2.1
    unfold lowerQ at hh
    nlinarith [hl.1, hl.2.1, sq_nonneg (b-1/4)]
  have hf : f < 1/4 := by
    have hh := hu.2.2.1
    unfold upperQ at hh
    nlinarith [hu.1, hu.2.1, mul_nonneg hb.le (sub_nonneg.mpr hb')]
  linarith

/-- A half-odd-integer multiple of π above −1/2 is at least π/2. -/
theorem odd_gap {s : ℝ} (hs : -(1/2) < s)
    (h : ∃ k : ℤ, s = π * (k + 1/2 : ℝ)) : 3/2 < s := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 ≤ k := by
    by_contra! hneg
    have hz : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [pi_gt_three, mul_nonneg pi_pos.le (show 0 ≤ -(k : ℝ) - 1 by linarith)]
  have hz : (0 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [pi_gt_three, mul_nonneg pi_pos.le hz]

/-- The two phase tests are disjoint even with independent errors. -/
theorem disjoint (hb : 0 < b) (hb' : b ≤ 1/4) (hl : Lower b x e) (hu : Upper b x f) :
    False := by
  have hs := mixed_small hb hb' hl hu
  obtain ⟨_, he, _, m, hm⟩ := hl
  obtain ⟨_, hf, _, n, hn⟩ := hu
  have hg : 3/2 < e+f := by
    apply odd_gap (by linarith)
    refine ⟨n-m, ?_⟩
    push_cast
    linarith
  linarith

/-- Weighted error identity. Here t is the distance between the two roots
and r their ratio. -/
theorem weighted_error {r : ℝ} (hx : x = q*t) (hy : y = (q+1 : ℝ)*t)
    (hr : r*q = (q+1 : ℝ)) :
    ((q+1 : ℝ)*e + q*f)*t*r = r^2*(e*x) + f*y := by
  rw [hx, hy]
  linear_combination (f - r*e)*t * hr

theorem lower_upper (hb : 0 < b) (hb' : b ≤ 1/4)
    (hl : Lower b x e) (hu : Upper b y f) (hq : 1 ≤ q)
    (hxy : (q : ℝ)*y = (q+1 : ℝ)*x) : False := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q := by linarith
  have hs := mixed_small hb hb' hl hu
  obtain ⟨hx, he, hex, m, hm⟩ := hl
  obtain ⟨hy, hf, hfy, n, hn⟩ := hu
  let t := y-x
  let r := ((q : ℝ)+1)/q
  let c := 1/2-b
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : c < 1/2 := by dsimp [c]; linarith
  have tx : x = q*t := by dsimp [t]; linarith
  have ty : y = (q+1 : ℝ)*t := by dsimp [t]; linarith
  have ht : 0 < t := pos_of_mul_pos_right (tx ▸ (show 0 < x by linarith)) hp.le
  have hgap : 3/2 < t+e+f := by
    apply odd_gap (by linarith)
    refine ⟨n-m, ?_⟩
    push_cast
    dsimp [t]
    linarith
  have ht' : 1 < t := by linarith
  have hr : r*q = (q+1 : ℝ) := div_mul_cancel₀ _ hp.ne'
  have hr1 : 1 ≤ r := (le_div_iff₀ hp).mpr (by linarith)
  have hr2 : r ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have hr0 : 0 < r := by linarith
  let d := (q+1 : ℝ)*e + q*f
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hd : 3*c < d := by
    apply half_lattice hc hc' hd0
    refine ⟨q + 2*(q*n-(q+1)*m), ?_⟩
    push_cast
    dsimp [c, d]
    linear_combination q*hn - (q+1 : ℝ)*hm - hxy
  have hd' : 3*c*r < d*t*r := by
    apply mul_lt_mul_of_pos_right _ hr0
    nlinarith
  have hid : d*t*r = r^2 * (e*x) + f*y := weighted_error tx ty hr
  have h1 : e*x < 3/4*c := by
    dsimp [c]; unfold lowerQ at hex
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-4*b) (by linarith : 0 ≤ 1/2-b)]
  have h2 : f*y < 9/4*c := by
    dsimp [c]; unfold upperQ at hfy
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb')]
  have h3 : r^2 + 3 ≤ 4*r := by nlinarith
  linarith [mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hr0),
    mul_le_mul_of_nonneg_right h3 hc.le]

theorem upper_lower (hb : 0 < b) (hb' : b ≤ 1/4)
    (hu : Upper b x e) (hl : Lower b y f) (hq : 1 ≤ q)
    (hxy : (q : ℝ)*y = (q+1 : ℝ)*x) : False := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q := by linarith
  have hs := mixed_small hb hb' hl hu
  obtain ⟨hx, he, hex, m, hm⟩ := hu
  obtain ⟨hy, hf, hfy, n, hn⟩ := hl
  let t := y-x
  let r := ((q : ℝ)+1)/q
  have tx : x = q*t := by dsimp [t]; linarith
  have ty : y = (q+1 : ℝ)*t := by dsimp [t]; linarith
  have ht : 0 < t := pos_of_mul_pos_right (tx ▸ (show 0 < x by linarith)) hp.le
  have hgap : 3/2 < t-e-f := by
    apply odd_gap (by linarith)
    refine ⟨n-m-1, ?_⟩
    push_cast
    dsimp [t]
    linarith
  have ht' : 3/2 < t := by linarith
  have hr : r*q = (q+1 : ℝ) := div_mul_cancel₀ _ hp.ne'
  have hr1 : 1 ≤ r := (le_div_iff₀ hp).mpr (by linarith)
  have hr2 : r ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have hr0 : 0 < r := by linarith
  let d := (q+1 : ℝ)*e + q*f
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hd : 3*b < d := by
    apply half_lattice hb (by linarith) hd0
    refine ⟨q + 2*((q+1)*m-q*n), ?_⟩
    push_cast
    dsimp [d]
    linear_combination (q+1 : ℝ)*hm - q*hn + hxy
  have hd' : (9/2)*b*r < d*t*r := by
    apply mul_lt_mul_of_pos_right _ hr0
    nlinarith
  have hid : d*t*r = r^2 * (e*x) + f*y := weighted_error tx ty hr
  have h1 : e*x < 2*b := by
    unfold upperQ at hex
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb')]
  have h2 : e*x + f*y < 3*b := by
    unfold lowerQ at hfy
    unfold upperQ at hex
    nlinarith [sq_nonneg b]
  have h3 : 2*r^2 + 1 ≤ 9/2*r := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ r^2-1 by nlinarith)
  linarith [mul_le_mul_of_nonneg_right h3 hb.le]

/-- The same lower order on both sides. -/
theorem lower_lower (hb : 0 < b) (hb' : b ≤ 1/4)
    (hx : Lower b x e) (hy : Lower b y f) (hq : 1 ≤ q)
    (hxy : (q : ℝ)*y = (q+1 : ℝ)*x) (hg : Between (lowerQ b) x y e f) : False := by
  obtain ⟨hx, he, hex, m, hm⟩ := hx
  obtain ⟨_, _, _, n, hn⟩ := hy
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlt : x < y := lt_of_mul_lt_mul_left (a := (q : ℝ)) (by linarith) hp.le
  have h1 : lowerQ b ≤ 1/2-b := by
    unfold lowerQ
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-4*b) (by linarith : 0 ≤ 1/2-b)]
  have h2 : 0 < lowerQ b := by nlinarith [mul_pos he (show 0 < x by linarith)]
  apply same_order (c := 1/2-b) (by linarith) (by linarith) (by linarith) hlt he
    (by linarith) (by nlinarith) hq hxy hg
  refine ⟨2*(q*n-(q+1)*m), ?_⟩
  push_cast
  linear_combination q*hn - (q+1 : ℝ)*hm - hxy

/-- The same upper order on both sides. -/
theorem upper_upper (hb : 0 < b) (hb' : b ≤ 1/4)
    (hx : Upper b x e) (hy : Upper b y f) (hq : 1 ≤ q)
    (hxy : (q : ℝ)*y = (q+1 : ℝ)*x) (hg : Between (upperQ b) x y e f) : False := by
  obtain ⟨hx, he, hex, m, hm⟩ := hx
  obtain ⟨_, _, _, n, hn⟩ := hy
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlt : x < y := lt_of_mul_lt_mul_left (a := (q : ℝ)) (by linarith) hp.le
  have h1 : upperQ b ≤ 3*b := by
    unfold upperQ
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb')]
  have h2 : 0 < upperQ b := by nlinarith [mul_pos he (show 0 < x by linarith)]
  apply same_order hb (by linarith) (by linarith) hlt he
    (by linarith) (by nlinarith) hq hxy hg
  refine ⟨2*((q+1)*m-q*n), ?_⟩
  push_cast
  linear_combination (q+1 : ℝ)*hm - q*hn + hxy

/-- All four possibilities, with a two-point estimate only in cases
where the two phases have the same order. -/
theorem consecutive_excluded (hb : 0 < b) (hb' : b ≤ 1/4)
    (hx : Lower b x e ∨ Upper b x e) (hy : Lower b y f ∨ Upper b y f)
    (hl : Lower b x e → Lower b y f → x < y → Between (lowerQ b) x y e f)
    (hu : Upper b x e → Upper b y f → x < y → Between (upperQ b) x y e f)
    (hq : 1 ≤ q) : (q : ℝ)*y ≠ (q+1 : ℝ)*x := by
  intro hxy
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hx0 : 0 < x := hx.elim (fun h ↦ by linarith [h.1]) (fun h ↦ by linarith [h.1])
  have hlt : x < y := lt_of_mul_lt_mul_left (a := (q : ℝ)) (by linarith) hp.le
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact lower_lower hb hb' hx hy hq hxy (hl hx hy hlt)
  · exact lower_upper hb hb' hx hy hq hxy
  · exact upper_lower hb hb' hx hy hq hxy
  · exact upper_upper hb hb' hx hy hq hxy (hu hx hy hlt)

end ExactResults.BesselLattice
