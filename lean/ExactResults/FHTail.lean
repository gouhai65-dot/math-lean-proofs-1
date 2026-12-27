module

public import ExactResults.FHClipping

/-! Weak tail estimates via all finite chunks, including divergent sums. -/

@[expose] public section

namespace ExactResults.FHTail

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
open FHPoles FHClipping

noncomputable section

/-- The value of the series is used only together with summability
and irrationality. The extra term at index zero is zero. -/
def value (x : ℝ) := ∑' n, term n x
def headSum (N : ℕ) (x : ℝ) := ∑ n ∈ Finset.range (N+1), term n x
def chunk (N m : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range m, term (i+(N+1)) x
def tailOK (N : ℕ) (a x : ℝ) := ∀ m, chunk N m x ≤ a^2/N

lemma value_bounds {a x : ℝ} {N : ℕ} (h : tailOK N a x) :
    Summable (fun n => term n x) ∧ headSum N x ≤ value x ∧
      value x ≤ headSum N x + a^2/N := by
  have ht : Summable (fun i => term (i+(N+1)) x) :=
    summable_of_sum_range_le (fun i => term_nonneg _ _) h
  have hs : Summable (fun n => term n x) := (summable_nat_add_iff (N+1)).mp ht
  refine ⟨hs, hs.sum_le_tsum _ (fun i _ => term_nonneg _ _), ?_⟩
  unfold value headSum
  rw [← hs.sum_add_tsum_nat_add (N+1)]
  exact add_le_add le_rfl (ht.tsum_le_of_sum_range_le h)

lemma headSum_le_value (x : ℝ) (hs : Summable (fun n => term n x)) (N : ℕ) :
    headSum N x ≤ value x := hs.sum_le_tsum _ (fun _ _ => term_nonneg _ _)

def beta (N : ℕ) (a : ℝ) (n : ℕ) :=
  Real.sqrt N / (a * (n : ℝ) * Real.sqrt n)
def clipped (N : ℕ) (a : ℝ) (n : ℕ) (x : ℝ) :=
  min 1 ((N : ℝ) / a^2 * term n x)

lemma clipped_meas (N : ℕ) (a : ℝ) (n : ℕ) :
    Measurable (fun x => ENNReal.ofReal (clipped N a n x)) := by
  unfold clipped term sine
  fun_prop

lemma beta_bound {N : ℕ} (hn : 0 < N) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn' : 0 < n) :
    (∫⁻ x in unit, ENNReal.ofReal (clipped N a n x)) ≤
      ENNReal.ofReal (8 * beta N a n) := by
  have hb : 0 < beta N a n := by unfold beta; positivity
  have he : clipped N a n = fun x => min 1 ((beta N a n)^2 / (sine n x)^2) := by
    funext x
    unfold clipped term beta
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    congr 1
    simp only [div_eq_mul_inv, mul_inv, one_mul, ← inv_pow]
    ring
  rw [he]
  exact clipped_estimate hn' hb

lemma step_aux {k n : ℝ} (hk : 0 < k) (he : n = k + 1) :
    1 / (n * Real.sqrt n) ≤ 2 * (1 / Real.sqrt k - 1 / Real.sqrt n) := by
  have hn : 0 < n := by linarith
  have hp := Real.sqrt_pos_of_pos hk
  have hq := Real.sqrt_pos_of_pos hn
  have hk' := Real.sq_sqrt hk.le
  have hn' := Real.sq_sqrt hn.le
  have he' : Real.sqrt k ≤ 2 * n * (Real.sqrt n - Real.sqrt k) := by
    apply le_of_mul_le_mul_right _ (add_pos hq hp)
    calc
      _ ≤ 2 * n := by nlinarith [sq_nonneg (Real.sqrt n - Real.sqrt k)]
      _ = 2 * n * (Real.sqrt n - Real.sqrt k) * (Real.sqrt n + Real.sqrt k) := by
        rw [mul_assoc (2*n), mul_comm (Real.sqrt n - Real.sqrt k), ← sq_sub_sq, hk', hn']
        rw [he]
        ring
  field_simp
  linarith

lemma sum_beta {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∑ i ∈ Finset.range m, 8 * beta N a (i+(N+1)) ≤ 16 / a := by
  let g : ℕ → ℝ := fun i => (16 * Real.sqrt N / a) * (1 / Real.sqrt ((i : ℝ)+N))
  have hb : ∀ i ∈ Finset.range m, 8 * beta N a (i+(N+1)) ≤ g i - g (i+1) := by
    intro i _
    have hs := step_aux (k := (i : ℝ) + N) (n := (i : ℝ) + (N + 1 : ℝ))
      (by positivity) (by ring)
    have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8 * Real.sqrt N / a)
    unfold beta g
    push_cast
    rw [show (i : ℝ)+1+N = (i : ℝ)+(N+1) by ring]
    convert h using 1 <;> simp only [div_eq_mul_inv, mul_inv] <;> ring
  apply (Finset.sum_le_sum hb).trans
  rw [Finset.sum_range_sub']
  apply (sub_le_self _ (show 0 ≤ g m by unfold g; positivity)).trans
  unfold g
  rw [Nat.cast_zero, zero_add]
  have hsp : 0 < Real.sqrt N := by positivity
  field_simp
  exact le_rfl

lemma clipped_sum {N m : ℕ} {a x : ℝ} (hN : 0 < N) (ha : 0 < a)
    (h : a^2/N < chunk N m x) :
    1 ≤ ∑ i ∈ Finset.range m, ENNReal.ofReal (clipped N a (i+(N+1)) x) := by
  have hn : (0 : ℝ) < N := by positivity
  have hc (i : ℕ) : 0 ≤ clipped N a (i+(N+1)) x :=
    le_min zero_le_one (mul_nonneg (by positivity) (term_nonneg _ _))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hc i), ENNReal.one_le_ofReal]
  by_cases ex : ∃ i ∈ Finset.range m, 1 ≤ (N : ℝ) / a^2 * term (i+(N+1)) x
  · obtain ⟨i,hi,hg⟩ := ex
    exact le_trans (le_min le_rfl hg) (Finset.single_le_sum (fun j _ => hc j) hi)
  · push Not at ex
    unfold clipped
    rw [Finset.sum_congr rfl (fun i hi => min_eq_right (ex i hi).le), ← Finset.mul_sum]
    change 1 ≤ (N : ℝ) / a^2 * chunk N m x
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha), one_mul, mul_comm]
    exact ((div_lt_iff₀ hn).mp h).le

lemma chunk_le {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) (m : ℕ) :
    volume {x ∈ unit | a^2/N < chunk N m x} ≤ ENNReal.ofReal (16/a) := by
  let f := fun i x => ENNReal.ofReal (clipped N a (i+(N+1)) x)
  have hm : ∀ i, Measurable (f i) := fun _ => clipped_meas _ _ _
  have hmeas : Measurable (fun x => ∑ i ∈ Finset.range m, f i x) :=
    Finset.measurable_fun_sum _ (fun i _ => hm i)
  rw [show {x ∈ unit | a^2/N < chunk N m x} =
      {x | a^2/N < chunk N m x} ∩ unit by ext x; simp [and_comm],
      ← Measure.restrict_apply' (show MeasurableSet unit from measurableSet_Icc)]
  apply (meas_le_lintegral₀ hmeas.aemeasurable (fun x hx => clipped_sum hN ha hx)).trans
  rw [lintegral_finsetSum _ (fun i _ => hm i)]
  apply (Finset.sum_le_sum (fun i _ => beta_bound hN ha (n := i+(N+1)) (by omega))).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by unfold beta; positivity)]
  exact ENNReal.ofReal_le_ofReal (sum_beta hN ha m)

/-- Uniform tail bound; failure includes divergence and arbitrarily
large finite tails. The parameter a is the square root of K. -/
theorem tail_estimate {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : 0 < a) :
    volume {x ∈ unit | ¬ tailOK N a x} ≤ ENNReal.ofReal (16/a) := by
  let E (m : ℕ) := {x ∈ unit | a^2/N < chunk N m x}
  have hm : Monotone E := by
    intro i j hij x hx
    refine ⟨hx.1,hx.2.trans_le ?_⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
      (fun _ _ _ => term_nonneg _ _)
  have hsub : {x ∈ unit | ¬ tailOK N a x} ⊆ ⋃ m, E m := by
    intro x hx
    obtain ⟨hx0,hx1⟩ := hx
    unfold tailOK at hx1
    push Not at hx1
    obtain ⟨m,hm'⟩ := hx1
    exact mem_iUnion.mpr ⟨m,hx0,hm'⟩
  apply (measure_mono hsub).trans
  rw [hm.measure_iUnion]
  exact iSup_le (chunk_le hN ha)

end

end ExactResults.FHTail
