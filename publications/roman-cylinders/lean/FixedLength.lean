import ExactResults.Cylinders

/-! Dual lower bound for a fixed number of layers. Indices 0 and n+1 are boundary
values. The last theorem starts from the original legality predicate. -/
open Finset
namespace ExactResults.Cylinders.FixedLength

def A (u : ℕ → ℝ) (i : ℕ) : ℝ := 3 * u (i+1) + u i + u (i+2)

theorem transfer (u v : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (A u i * v (i+1) - u (i+1) * A v i)) =
      u 0 * v 1 - u 1 * v 0 + u (n+1) * v n - u n * v (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    unfold A
    ring

theorem mass (n : ℕ) (x : ℕ → ℝ) (h : ∀ i < n, A x i = 1)
    (h0 : x 0 = 0) (he : x (n+1) = 0) :
    5 * (∑ i ∈ range n, x (i+1)) = n + x 1 + x n := by
  have e := transfer x (fun _ => 1) n
  have d : (∑ i ∈ range n, (A x i * 1 - x (i+1) * A (fun _ => 1) i)) =
      ∑ i ∈ range n, (1 - 5 * x (i+1)) := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [h i (mem_range.mp hi)]
    unfold A
    ring
  rw [d, sum_sub_distrib, ← mul_sum, h0, he] at e
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at e
  linarith

theorem dual {M n : ℕ} {w : ℕ → ℕ} (hw : Covers M n w) (x : ℕ → ℝ)
    (h : ∀ i < n, A x i = 1) (hx : ∀ i < n, 0 ≤ x (i+1))
    (h0 : x 0 = 0) (he : x (n+1) = 0) :
    (M : ℝ) * (∑ i ∈ range n, x (i+1)) ≤ (total w n : ℝ) := by
  let u : ℕ → ℝ := fun i => w i
  have e := transfer u x n
  have u0 : u 0 = 0 := by simp [u, hw.1]
  have ue : u (n+1) = 0 := by simp [u, hw.2.1]
  rw [u0, ue, h0, he] at e
  have d : (∑ i ∈ range n, (A u i * x (i+1) - u (i+1) * A x i)) =
      ∑ i ∈ range n, (A u i * x (i+1) - u (i+1)) := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [h i (mem_range.mp hi), mul_one]
  rw [d, sum_sub_distrib] at e
  have et : (total w n : ℝ) = ∑ i ∈ range n, u (i+1) := by
    simp [total, u]
  rw [et, mul_sum]
  refine le_trans (b := ∑ i ∈ range n, A u i * x (i+1)) ?_ (by linarith)
  refine sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right ?_ (hx i (mem_range.mp hi)))
  have hi' := mem_range.mp hi
  have hw' := hw.2.2 (i+1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hw'
  unfold A u
  exact_mod_cast hw'

noncomputable def profile (z : ℝ) (n i : ℕ) :=
  (1 - z^i) * (1 - z^(n+1-i)) / (5 * (1 + z^(n+1)))

theorem power_bounds {z : ℝ} (hz : -1 < z) (hz' : z < 0) (k : ℕ) (hk : 0 < k) :
    -1 < z^k ∧ z^k < 1 := by
  have e : |z| < 1 := abs_lt.mpr ⟨hz, by linarith⟩
  exact abs_lt.mp (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) e (by omega))

theorem recurrence {z : ℝ} (hz : -1 < z) (hz' : z < 0) (hr : z^2+3*z+1 = 0)
    (n i : ℕ) (hi : i < n) : A (profile z n) i = 1 := by
  have hden : 0 < 5 * (1 + z^(n+1)) := by
    have hpow := (power_bounds hz hz' (n+1) (by omega)).1
    linarith
  unfold A profile
  rw [← mul_div_assoc, ← add_div, ← add_div, div_eq_iff hden.ne']
  let j := n+1-(i+2)
  have hj : n+1-i = j+2 := by unfold j; omega
  have hj' : n+1-(i+1) = j+1 := by unfold j; omega
  rw [hj, hj', show n+1 = i+2+j by unfold j; omega]
  rw [show i+2+j-(i+2) = j by omega, pow_add z (i+2) j, pow_add z i 2,
      pow_add z j 2, pow_succ z i, pow_succ z j]
  have e := congrArg (fun t : ℝ => -(z^i+z^j)*t) hr
  linarith only [e]

theorem fixed_lower {m k n : ℕ} [NeZero m] {f : Grid m} (hk : 1 ≤ k)
    (legal : Legal k n f) {z : ℝ} (hz : -1 < z) (hz' : z < 0)
    (hr : z^2+3*z+1 = 0) :
    (m : ℝ) * (k+1) * ((n : ℝ)/5 + 2 * ((1-z)*(1-z^n)) / (25*(1+z^(n+1)))) ≤
    (weight n f : ℝ) := by
  let x := profile z n
  have h0 : x 0 = 0 := by simp [x, profile]
  have he : x (n+1) = 0 := by simp [x, profile]
  have h := recurrence hz hz' hr n
  have hx (i : ℕ) (hi : i < n) : 0 ≤ x (i+1) := by
    have h1 := (power_bounds hz hz' (i+1) (by omega)).2
    have h2 := (power_bounds hz hz' (n+1-(i+1)) (by omega)).2
    have h3 := (power_bounds hz hz' (n+1) (by omega)).1
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hm := mass n x h h0 he
  have e : x n = x 1 := by simp [x, profile, mul_comm]
  rw [e] at hm
  have d := dual (covers_of_legal hk legal) x h hx h0 he
  have hsum : (n : ℝ)/5 + 2 * ((1-z)*(1-z^n)) / (25*(1+z^(n+1))) =
      ∑ i ∈ range n, x (i+1) := by
    have h1 : x 1 = (1-z)*(1-z^n)/(5*(1+z^(n+1))) := by simp [x, profile]
    rw [h1] at hm
    rw [show (25 : ℝ)*(1+z^(n+1)) = 5 * (5*(1+z^(n+1))) by ring,
        div_mul_eq_div_div_swap, mul_div_assoc]
    linarith
  rw [hsum]
  push_cast at d
  exact d

end ExactResults.Cylinders.FixedLength
