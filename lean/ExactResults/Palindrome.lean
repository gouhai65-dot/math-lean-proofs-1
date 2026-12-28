module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Two finite inverse steps for digit tables, and non-cancellation at every lattice point

The finite table results do not use analytic assumptions. The conclusion about a
meromorphic germ states its hypotheses explicitly. No continuation is assumed to
exist in the definitions of the Dirichlet series or the research target.
-/

@[expose] public section

namespace ExactResults.Palindrome

open Filter Topology Finset

/-- Polynomial tests of degree below the size of a digit set separate signed rows. -/
theorem separate {b : ℕ} (S : Finset (Fin b)) (d : Fin b → ℝ)
    (h : ∀ j : ℕ, j < S.card → ∑ y ∈ S, d y * (y.val : ℝ)^j = 0) :
    ∀ y ∈ S, d y = 0 := by
  induction S using Finset.induction_on generalizing d with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    have rest : ∀ y ∈ S, d y = 0 := by
      have step : ∀ j : ℕ, j < S.card →
          ∑ y ∈ S, (d y * ((y.val : ℝ) - a.val)) * (y.val : ℝ)^j = 0 := by
        intro j hj
        calc
          _ = ∑ y ∈ insert a S, (d y * ((y.val : ℝ) - a.val)) * (y.val : ℝ)^j := by
            rw [sum_insert ha]
            simp
          _ = (∑ y ∈ insert a S, d y * (y.val : ℝ)^(j+1)) -
              (a.val : ℝ) * ∑ y ∈ insert a S, d y * (y.val : ℝ)^j := by
            rw [mul_sum, ← sum_sub_distrib]
            apply sum_congr rfl
            intro y _
            ring
          _ = 0 := by rw [h (j+1) (by omega), h j (by omega)]; ring
      intro y hy
      have prod := ih (fun t => d t * ((t.val : ℝ) - a.val)) step y hy
      have ne : (y.val : ℝ) - a.val ≠ 0 := by
        intro he
        have e : y = a := Fin.ext (Nat.cast_injective (sub_eq_zero.mp he))
        exact ha (e ▸ hy)
      exact (mul_eq_zero.mp prod).resolve_right ne
    intro y hy
    rcases mem_insert.mp hy with rfl | hy'
    · have h0 := h 0 (Nat.succ_pos _)
      rw [sum_insert ha, sum_eq_zero (fun t ht => by rw [rest t ht, zero_mul])] at h0
      simpa using h0
    · exact rest y hy'

/-- A real table is determined by the first b power moments of each row, including mass. -/
theorem table_recovery {b : ℕ} (P Q : Fin b → Fin b → ℝ)
    (h : ∀ (a : Fin b) (j : ℕ), j < b →
      ∑ y, P a y * (y.val : ℝ)^j = ∑ y, Q a y * (y.val : ℝ)^j) :
    P = Q := by
  funext a y
  apply sub_eq_zero.mp
  apply separate univ (fun t => P a t - Q a t) _ y (mem_univ y)
  intro j hj
  simp only [card_univ, Fintype.card_fin] at hj
  simp only [sub_mul, sum_sub_distrib, h a j hj, sub_self]

/-- An affine difference rule closed through its two endpoints has trivial kernel
on rows of total zero. Here there are n+1 digits and B may be any real number > 1. -/
theorem difference_kernel {n : ℕ} (d : Fin (n+1) → ℝ) {B : ℝ} (hB : 1 < B)
    (hs : ∑ a, d a = 0)
    (hd : ∀ i : Fin n, d i.succ - d i.castSucc =
      B * (d 0 - d (Fin.last n)) / (B - 1)) :
    ∀ a, d a = 0 := by
  let t := B * (d 0 - d (Fin.last n)) / (B - 1)
  have affine : ∀ a, d a = d 0 + (a.val : ℝ) * t := by
    intro a
    induction a using Fin.induction with
    | zero => simp
    | succ i ih =>
      have step : d i.succ - d i.castSucc = t := hd i
      rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [Fin.val_castSucc] at ih
      linarith
  have close : d (Fin.last n) = d 0 + (n : ℝ) * t := by simpa using affine (Fin.last n)
  have hz : t = 0 := by
    have ht : t * (B - 1) = B * (d 0 - d (Fin.last n)) :=
      div_mul_cancel₀ _ (sub_pos.mpr hB).ne'
    rw [close] at ht
    have hpos : 0 < B - 1 + B * n :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr hB) (mul_nonneg (by linarith) (by positivity))
    have hel : t * (B - 1 + B * n) = 0 := by linarith
    exact (mul_eq_zero.mp hel).resolve_right hpos.ne'
  have hc : ∀ a, d a = d 0 := fun a => by simpa [hz] using affine a
  have sumc : ∑ _a : Fin (n+1), d 0 = 0 :=
    (sum_congr rfl (fun a _ => (hc a).symm)).trans hs
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sumc
  intro a
  exact (hc a).trans ((mul_eq_zero.mp sumc).resolve_left (by positivity))

/-- Difference between two unnormalised digit moments in the same row. -/
def delta {b : ℕ} (P Q : Fin b → Fin b → ℝ) (j : ℕ) (a : Fin b) :=
  (∑ y, P a y * (y.val : ℝ)^j) - (∑ y, Q a y * (y.val : ℝ)^j)

/-- Couplings with equal marginals agree if each positive-order moment difference
satisfies the endpoint equations. The analytic extraction of those equations is separate. -/
theorem coupling_recovery {n : ℕ} (P Q : Fin (n+1) → Fin (n+1) → ℝ)
    (hr : ∀ a, ∑ y, P a y = ∑ y, Q a y)
    (hc : ∀ y, ∑ a, P a y = ∑ a, Q a y)
    (hd : ∀ j : ℕ, 0 < j → j ≤ n → ∃ B : ℝ, 1 < B ∧
      ∀ i : Fin n, delta P Q j i.succ - delta P Q j i.castSucc =
        B * (delta P Q j 0 - delta P Q j (Fin.last n)) / (B - 1)) :
    P = Q := by
  apply table_recovery
  intro a j hj
  by_cases h : j = 0
  · simpa [h] using hr a
  obtain ⟨B, hB, he⟩ := hd j (Nat.pos_of_ne_zero h) (by omega)
  have hs : ∑ t, delta P Q j t = 0 := by
    unfold delta
    rw [sum_sub_distrib, sub_eq_zero, sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_mul, ← sum_mul, hc y]
  exact sub_eq_zero.mp (difference_kernel _ hB hs he a)

/-- The undivided endpoint system in a single column, with d the raw moment
difference and c its common nonzero normalization (in the proof, 1 / j!). -/
theorem endpoint_step {n : ℕ} (d : Fin (n+1) → ℝ) {B c u v : ℝ}
    (hB : 1 < B) (hc : c ≠ 0)
    (hl : (1 - B) * u = -(c * d 0)) (hr : (1 - B) * v = c * d (Fin.last n))
    (hi : ∀ i : Fin n, B * (u + v) + c * d i.castSucc - c * d i.succ = 0)
    (i : Fin n) : d i.succ - d i.castSucc = B * (d 0 - d (Fin.last n)) / (B - 1) := by
  apply (eq_div_iff (sub_pos.mpr hB).ne').mpr
  apply mul_left_cancel₀ hc
  have h1 := congrArg (fun x : ℝ => B * x) hl
  have h2 := congrArg (fun x : ℝ => B * x) hr
  have h3 := congrArg (fun x : ℝ => (B - 1) * x) (hi i)
  linarith

/-- For each moment, the endpoint equations plus matching marginals are
sufficient to determine the entire coupling. No positivity of entries is needed. -/
theorem endpoint_recovery {n : ℕ} (P Q : Fin (n+1) → Fin (n+1) → ℝ)
    (hr : ∀ a, ∑ y, P a y = ∑ y, Q a y)
    (hc : ∀ y, ∑ a, P a y = ∑ a, Q a y)
    (hd : ∀ j : ℕ, 0 < j → j ≤ n → ∃ B c u v : ℝ, 1 < B ∧ c ≠ 0 ∧
      (1 - B) * u = -(c * delta P Q j 0) ∧
      (1 - B) * v = c * delta P Q j (Fin.last n) ∧
      ∀ i : Fin n, B * (u + v) + c * delta P Q j i.castSucc - c * delta P Q j i.succ = 0) :
    P = Q := by
  apply coupling_recovery P Q hr hc
  intro j hj hn
  obtain ⟨B, c, u, v, hB, hc', h0, h1, he⟩ := hd j hj hn
  exact ⟨B, hB, endpoint_step (delta P Q j) hB hc' h0 h1 he⟩

/-- All frequency/column pairs, with an explicit real and imaginary part. -/
noncomputable def point (b r : ℕ) (k : ℤ) : ℂ :=
  ⟨1 / 2 - (r : ℝ), (k : ℝ) * Real.pi / Real.log b⟩

/-- No integral translate of a lattice point is zero. -/
theorem shift_ne_zero (b r : ℕ) (k : ℤ) (j : ℤ) : point b r k + (j : ℂ) ≠ 0 := by
  intro he
  have hre := congrArg Complex.re he
  simp [point] at hre
  have ho : 2 * (r : ℤ) = 1 + 2 * j := by
    have ht : 2 * (r : ℝ) = 1 + 2 * (j : ℝ) := by linarith
    exact_mod_cast ht
  omega

/-- The symbol for the proposed highest Laurent coefficient. It uses the unshortened
product, so the same definition includes r = 0. -/
noncomputable def leading (b r : ℕ) (k : ℤ) : ℂ :=
  let L : ℝ := Real.log b
  let C : ℝ := ((b : ℝ)^2 - 1) / (12 * b)
  let s := point b r k
  let u := s + ((2 * (r : ℤ) - 1 : ℤ) : ℂ)
  ((1 + (-1 : ℝ)^k.natAbs * Real.sqrt b : ℝ) : ℂ) * (C : ℂ)^r /
      (2 * (L : ℂ))^(r+1) *
    (∏ j ∈ range (2*r), (s + (j : ℂ))) * (Complex.exp (u * L) - 1) / u

/-- Real part at the outer endpoints rules out cancellation of the exponential. -/
theorem endpoint_ne_zero {b : ℕ} (hb : 2 ≤ b) (r : ℕ) (k : ℤ) :
    Complex.exp ((point b r k + ((2 * (r : ℤ) - 1 : ℤ) : ℂ)) *
      (Real.log b : ℂ)) - 1 ≠ 0 := by
  intro he
  have he' := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp he)
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at he'
  rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re] at he'
  have hL : 0 < Real.log b := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hre := (mul_eq_zero.mp he').resolve_right hL.ne'
  simp [point] at hre
  have ho : 2 * (r : ℤ) = 1 := by
    have ht : 2 * (r : ℝ) = 1 := by linarith
    exact_mod_cast ht
  omega

/-- No parity, imaginary frequency or column makes the explicit symbol vanish. -/
theorem leading_ne_zero {b : ℕ} (hb : 2 ≤ b) (r : ℕ) (k : ℤ) :
    leading b r k ≠ 0 := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hsq : 1 < Real.sqrt b := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) b), Real.sqrt_nonneg (b : ℝ)]
  have hpar : 1 + (-1 : ℝ)^k.natAbs * Real.sqrt b ≠ 0 := by
    rcases neg_one_pow_eq_or ℝ k.natAbs with h | h <;> rw [h] <;> linarith
  have hbpos : 0 < (b : ℝ) := by linarith
  have hc : ((b : ℝ)^2 - 1) / (12 * b) ≠ 0 := by
    exact div_ne_zero (by nlinarith) (by positivity)
  have hprod : (∏ j ∈ range (2*r), (point b r k + (j : ℂ))) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    simpa using shift_ne_zero b r k j
  have hL : 0 < Real.log b := Real.log_pos hb'
  unfold leading
  exact div_ne_zero (mul_ne_zero (mul_ne_zero
    (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hpar)
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc)))
      (pow_ne_zero _ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr hL.ne'))))
    hprod) (endpoint_ne_zero hb r k)) (shift_ne_zero b r k _)

/-- Local analytic bridge, for an arbitrary meromorphic germ with the stated limit.
Its hypotheses are deliberately separate from the open formalisation target below. -/
theorem pole_order_of_limit {b r : ℕ} {k : ℤ} (hb : 2 ≤ b) (f : ℂ → ℂ)
    (hm : MeromorphicAt f (point b r k))
    (hl : Tendsto (fun s => (s - point b r k)^(r+1) * f s)
      (𝓝[≠] (point b r k)) (𝓝 (leading b r k))) :
    meromorphicOrderAt f (point b r k) = ((-((r : ℤ) + 1) : ℤ) : WithTop ℤ) := by
  let p := point b r k
  have ha : AnalyticAt ℂ (fun z : ℂ => z - p) p :=
    (analyticAt_id.sub analyticAt_const)
  have hg := ha.meromorphicAt.pow (r+1)
  have hz := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hg.mul hm)).mp
    ⟨_, leading_ne_zero hb r k, hl⟩
  rw [meromorphicOrderAt_mul hg hm, meromorphicOrderAt_pow_id_sub_const] at hz
  have hfin : meromorphicOrderAt f p ≠ ⊤ := by
    intro ht
    rw [ht, add_top] at hz
    exact WithTop.top_ne_zero hz
  obtain ⟨m, he⟩ := WithTop.ne_top_iff_exists.mp hfin
  change meromorphicOrderAt f p = _
  rw [← he]
  rw [← he, ← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_eq_zero] at hz
  apply WithTop.coe_eq_coe.mpr
  omega

/-- Uniform average of a quadratic on the first b digits, with an arbitrary shift. -/
theorem digit_quadratic (b : ℕ) (t u : ℝ) :
    (∑ a ∈ range b, (t * (a : ℝ) + u)^2) =
      (b : ℝ) * (((b : ℝ)^2 - 1) / 12 * t^2 + (t * ((b : ℝ) - 1) / 2 + u)^2) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Expectation for centered integer values N_n - (b^n - 1)/2, generated by
wrapping the shorter word in two equal digits. Leading zeros are allowed. -/
noncomputable def padded (b : ℕ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | 1, f => (∑ a ∈ range b, f ((a : ℝ) - ((b : ℝ) - 1) / 2)) / b
  | n+2, f => (∑ a ∈ range b, padded b n (fun x =>
      f (b * x + ((b : ℝ)^(n+1) + 1) * ((a : ℝ) - ((b : ℝ) - 1) / 2)))) / b

/-- The correction counts the mirrored pairs, excluding the unpaired middle digit. -/
noncomputable def variance (b n : ℕ) : ℝ :=
  (((b : ℝ)^n)^2 - 1) / 12 +
    2 * ((n / 2 : ℕ) : ℝ) * (((b : ℝ)^2 - 1) / (12 * b)) * (b : ℝ)^n

theorem variance_step {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    variance b (n+2) = (b : ℝ)^2 * variance b n +
      (((b : ℝ)^2 - 1) / 12) * ((b : ℝ)^(n+1) + 1)^2 := by
  have hz : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  unfold variance
  rw [Nat.add_div_right n (by decide : 0 < 2), Nat.cast_succ, pow_add, pow_succ]
  field_simp
  ring

/-- An exact second-moment formula for all lengths and every affine test,
including the empty word. -/
theorem padded_quadratic {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (t u : ℝ) :
    padded b n (fun x => (t*x + u)^2) = t^2 * variance b n + u^2 := by
  have hz : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  induction n using Nat.twoStepInduction generalizing t u with
  | zero => simp [padded, variance]
  | one =>
    rw [padded]
    have hsum : (∑ a ∈ range b, (t * ((a : ℝ) - ((b : ℝ) - 1) / 2) + u)^2) =
        ∑ a ∈ range b, (t * a + (u - t * ((b : ℝ) - 1) / 2))^2 := by
      apply sum_congr rfl
      intro a _
      ring
    rw [hsum, digit_quadratic]
    norm_num [variance]
    field_simp
  | more n ih _ =>
    rw [padded]
    let v := t * ((b : ℝ)^(n+1) + 1)
    let w := u - v * ((b : ℝ) - 1) / 2
    have perDigit : ∀ a : ℕ, padded b n (fun x =>
        (t * (b * x + ((b : ℝ)^(n+1) + 1) * ((a : ℝ) - ((b : ℝ) - 1) / 2)) + u)^2) =
        (t * b)^2 * variance b n + (v * a + w)^2 := by
      intro a
      rw [← ih (t * b) (v * a + w)]
      apply congrArg (padded b n)
      funext x
      dsimp [v, w]
      ring
    simp_rw [perDigit]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, digit_quadratic,
        variance_step hb]
    dsimp [v, w]
    field_simp
    ring

/-- For the normalized quantity X_n - 1/2, this is the exact variance.
The second term is the polynomial-in-length resonance. -/
theorem normalized_second_moment {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    padded b n (fun x => (x / (b : ℝ)^n)^2) =
      (1 - 1 / ((b : ℝ)^n)^2) / 12 +
        2 * ((n / 2 : ℕ) : ℝ) * (((b : ℝ)^2 - 1) / (12 * b)) / (b : ℝ)^n := by
  have hz : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have ht := padded_quadratic hb n (1 / (b : ℝ)^n) 0
  simp only [one_div, inv_mul_eq_div, add_zero] at ht
  rw [ht]
  unfold variance
  field_simp
  ring

/-- Standard positive base-b palindromes. Digit order does not affect reversal symmetry. -/
def pal (b n : ℕ) : Prop := 0 < n ∧ (Nat.digits b n).reverse = Nat.digits b n

/-- A precisely typed target for the missing analytic argument. This definition
does not assert that the proposition holds. -/
def ContinuationTarget (b : ℕ) : Prop :=
  ∃ D : ℂ → ℂ, Meromorphic D ∧
    (∀ s : ℂ, 1 / 2 < s.re →
      HasSum (fun n : {n : ℕ // pal b n} => (n.val : ℂ)^(-s)) (D s)) ∧
    (∀ s : ℂ, (∀ r : ℕ, ∀ k : ℤ, s ≠ point b r k) → AnalyticAt ℂ D s) ∧
    ∀ r : ℕ, ∀ k : ℤ, Tendsto (fun s => (s - point b r k)^(r+1) * D s)
      (𝓝[≠] (point b r k)) (𝓝 (leading b r k))

end ExactResults.Palindrome
