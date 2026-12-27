module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Nearest poles, the small-residue cover and a Dirichlet estimate. -/

@[expose] public section

namespace ExactResults.FHPoles

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

noncomputable section

def unit : Set ℝ := Icc 0 1

def res (n : ℕ) (x : ℝ) : ℝ := |(n : ℝ) * x - round ((n : ℝ) * x)|

def distQ (n : ℕ) (x : ℝ) : ℝ := res n x / n

def near (N : ℕ) (C x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ distQ q x ≤ C / (N : ℝ)^2

lemma res_le (n : ℕ) (x : ℝ) : res n x ≤ 1/2 := abs_sub_round _

lemma res_nonneg (n : ℕ) (x : ℝ) : 0 ≤ res n x := abs_nonneg _

lemma res_round (n : ℕ) (x : ℝ) (k : ℤ) :
    res n x ≤ |(n : ℝ)*x - (k : ℝ)| := round_le _ _

lemma res_pos {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : Irrational x) : 0 < res n x := by
  apply abs_pos.mpr
  intro h
  apply hx
  let a := round ((n : ℝ)*x)
  refine ⟨(a : ℚ) / n, ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_iff (by positivity)]
  exact (sub_eq_zero.mp h).symm.trans (mul_comm _ _)

lemma round_bounds {x : ℝ} (hx : x ∈ unit) (n : ℕ) :
    0 ≤ round ((n : ℝ)*x) ∧ round ((n : ℝ)*x) ≤ n := by
  have hp : 0 ≤ (n : ℝ) * x := mul_nonneg (by positivity) hx.1
  have hq : (n : ℝ) * x ≤ n := mul_le_of_le_one_right (by positivity) hx.2
  have h := abs_le.mp (res_le n x)
  constructor
  · by_contra! hh
    have : (round ((n : ℝ)*x) : ℝ) ≤ -1 := by
      exact_mod_cast (show round ((n : ℝ)*x) ≤ -1 by omega)
    linarith
  · by_contra! hh
    have : (n : ℝ) + 1 ≤ (round ((n : ℝ)*x) : ℝ) := by
      exact_mod_cast (show (n : ℤ) + 1 ≤ round ((n : ℝ)*x) by omega)
    linarith

/-- Elementary covering, counting both endpoints in full. -/
theorem small_residue {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u) :
    volume {x ∈ unit | res n x ≤ u} ≤ ENNReal.ofReal (4*u) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  let U : ℕ → Set ℝ := fun k => closedBall ((k : ℝ) / n) (u/n)
  have incl : {x ∈ unit | res n x ≤ u} ⊆ ⋃ k ∈ Finset.range (n+1), U k := by
    intro x hx
    let j := round ((n : ℝ)*x)
    obtain ⟨hj,hjn⟩ := round_bounds hx.1 n
    refine mem_iUnion₂.mpr ⟨j.toNat, Finset.mem_range.mpr (by dsimp [j]; omega), ?_⟩
    have hj' : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
    change dist x ((j.toNat : ℝ) / n) ≤ u/n
    rw [Real.dist_eq, hj', ← mul_div_cancel_left₀ x hn0.ne', ← sub_div,
        abs_div, abs_of_pos hn0]
    exact div_le_div_of_nonneg_right hx.2 hn0.le
  apply (measure_mono incl).trans
  apply (measure_biUnion_finset_le _ U).trans
  simp only [U, Real.volume_closedBall, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  field_simp
  nlinarith

/-- The bad set at height N has measure at most 4/C. -/
theorem far_poles {N : ℕ} (hN : 0 < N) {C : ℝ} (hC : 0 < C) :
    volume {x ∈ unit | ¬ near N C x} ≤ ENNReal.ofReal (4 / C) := by
  have hn : (0 : ℝ) < N := by positivity
  let U : ℕ → Set ℝ := fun q => {x ∈ unit | res q x ≤ 1 / (N : ℝ)}
  let M := ⌊(N : ℝ) / C⌋₊
  have incl : {x ∈ unit | ¬ near N C x} ⊆ ⋃ q ∈ Finset.Icc 1 M, U q := by
    intro x hx
    obtain ⟨q,hq,hqN,hres⟩ := Real.exists_nat_abs_mul_sub_round_le x hN
    have hq' : (0 : ℝ) < q := by positivity
    have hr : res q x ≤ 1 / (N : ℝ) :=
      hres.trans (one_div_le_one_div_of_le hn (by linarith))
    have hm : (q : ℝ) ≤ N / C := by
      by_contra! h
      apply hx.2
      refine ⟨q,hq,hqN,(div_le_div_of_nonneg_right hr hq'.le).trans ?_⟩
      have h' := (div_lt_iff₀ hC).mp h
      field_simp
      nlinarith
    exact mem_iUnion₂.mpr ⟨q,Finset.mem_Icc.mpr ⟨hq,Nat.le_floor hm⟩,hx.1,hr⟩
  apply (measure_mono incl).trans
  apply (measure_biUnion_finset_le _ U).trans
  have hh : ∀ q ∈ Finset.Icc 1 M, volume (U q) ≤
          ENNReal.ofReal (4 * (1 / (N : ℝ))) := by
    intro q hq
    exact small_residue (Finset.mem_Icc.mp hq).1 (by positivity)
  apply (Finset.sum_le_sum hh).trans
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hm : (M : ℝ) ≤ (N : ℝ) / C := Nat.floor_le (by positivity)
  apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 4 * (1 / (N : ℝ)))).trans
  field_simp
  linarith

lemma closest {N : ℕ} {C x : ℝ} (h : near N C x) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ distQ q x ≤ C / (N : ℝ)^2 ∧
       ∀ n : ℕ, 0 < n → n ≤ N → distQ q x ≤ distQ n x := by
  obtain ⟨p,hp,hpN,hp'⟩ := h
  have hpI : p ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hp,hpN⟩
  obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image (Finset.Icc 1 N)
    (fun n => distQ n x) ⟨p,hpI⟩
  exact ⟨q,(Finset.mem_Icc.mp hq).1,(Finset.mem_Icc.mp hq).2,
    (hmin p hpI).trans hp',fun n hn hnN => hmin n (Finset.mem_Icc.mpr ⟨hn,hnN⟩)⟩

end

end ExactResults.FHPoles
