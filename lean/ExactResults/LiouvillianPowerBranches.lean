module

public import ExactResults.LiouvillianPowerRoots
public import ExactResults.LiouvillianRationalRoots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Branches of x^x = a

The witness u specifies the logarithm of x used to define the power. Both
logarithm choices are recorded in the exponential equations. Rational x has
an explicit solvability test and a congruence class of branches. Under SC,
irrational x with algebraic output admits at most one such branch even when
the output is allowed to vary over the algebraic numbers.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianPowerBranches
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCurveDegree
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianPairedRoots
open ExactResults.LiouvillianPowerRoots
open ExactResults.LiouvillianPowerTower
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRationalRoots
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTranslation

/-- An actual branch of the equation. In particular x and a are nonzero. -/
def PowerBranch (x a u : ℂ) : Prop := Complex.exp u = x ∧ Complex.exp (u * x) = a

variable {x a u v : ℂ} {q : ℚ}

theorem power_branch_nonzero (h : PowerBranch x a u) : x ≠ 0 ∧ a ≠ 0 :=
  ⟨h.1 ▸ Complex.exp_ne_zero u, h.2 ▸ Complex.exp_ne_zero _⟩

theorem power_branch_log_iff (hx : x ≠ 0) (ha : a ≠ 0) :
    PowerBranch x a u ↔
      (∃ k : ℤ, u = Complex.log x + k * (2 * Real.pi * Complex.I)) ∧
      (∃ m : ℤ, u * x = Complex.log a + m * (2 * Real.pi * Complex.I)) := by
  rw [PowerBranch, ← Complex.exp_eq_exp_iff_exists_int, ← Complex.exp_eq_exp_iff_exists_int,
    Complex.exp_log hx, Complex.exp_log ha]

/-- A logarithm shift by m periods preserves the target exactly when m x
is an integer. -/
theorem power_branch_shift_iff (h : PowerBranch x a u) (m : ℤ) :
    PowerBranch x a (u + m * (2 * Real.pi * Complex.I)) ↔
      ∃ n : ℤ, m * x = (n : ℂ) := by
  let τ : ℂ := 2 * Real.pi * Complex.I
  have ht : τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · intro h'
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h'.2.trans h.2.symm)
    change (u + m * τ) * x = u * x + n * τ at hn
    rw [add_mul, mul_right_comm (m : ℂ) τ x, add_right_inj] at hn
    exact ⟨n, mul_right_cancel₀ ht hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨(Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, rfl⟩).trans h.1,
      (Complex.exp_eq_exp_iff_exists_int.mpr ⟨n, ?_⟩).trans h.2⟩
    change (u + m * τ) * x = u * x + n * τ
    rw [add_mul, mul_right_comm (m : ℂ) τ x, hn]

/-- For rational x the allowed shifts are exactly multiples of its
positive reduced denominator. -/
theorem rational_branch_period (h : PowerBranch q a u) (m : ℤ) :
    PowerBranch q a (u + m * (2 * Real.pi * Complex.I)) ↔ (q.den : ℤ) ∣ m := by
  rw [power_branch_shift_iff h]
  have hd : (q.den : ℂ) * q = q.num := by exact_mod_cast q.den_mul_eq_num
  constructor
  · rintro ⟨n, hn⟩
    have he : (m : ℂ) * q.num = q.den * (n : ℂ) := by
      rw [← hd, ← hn, mul_left_comm]
    have he' : m * q.num = (q.den : ℤ) * n := by exact_mod_cast he
    have hc : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact q.reduced.symm
    exact hc.dvd_of_dvd_mul_right ⟨n, he'⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k * q.num, ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, mul_comm (q.den : ℂ), mul_assoc, hd]

/-- All branches at a rational solution form one congruence class. -/
theorem rational_branch_iff_shift (h : PowerBranch q a u) :
    PowerBranch q a v ↔ ∃ k : ℤ,
      v = u + ((q.den : ℤ) * k : ℤ) * (2 * Real.pi * Complex.I) := by
  constructor
  · intro h'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h'.1.trans h.1.symm)
    obtain ⟨k, hk⟩ := (rational_branch_period h m).mp (hm ▸ h')
    exact ⟨k, by rw [← hk]; exact hm⟩
  · rintro ⟨k, rfl⟩
    exact (rational_branch_period h _).mpr (dvd_mul_right _ _)

/-- Complete existence test for a rational value and an arbitrary complex
target. The converse uses Bézout inversion before taking a logarithm. -/
theorem rational_branch_exists_iff (q : ℚ) (a : ℂ) :
    (∃ u, PowerBranch q a u) ↔ q ≠ 0 ∧ a ^ q.den = (q : ℂ) ^ q.num := by
  constructor
  · rintro ⟨u, h⟩
    refine ⟨Rat.cast_ne_zero.mp (power_branch_nonzero h).1, ?_⟩
    have e := exp_rational_power u q
    rw [Rat.smul_def, mul_comm, h.2, h.1] at e
    exact e
  · rintro ⟨h0, he⟩
    let r : ℂ := (q : ℂ) ^ Int.gcdA q.den q.num * a ^ Int.gcdB q.den q.num
    have hq : (q : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr h0
    obtain ⟨h₁, h₂⟩ : r ^ q.den = (q : ℂ) ∧ r ^ q.num = a := (common_powers_iff hq q).mp he
    have hr : r ≠ 0 := fun hz ↦ hq (h₁.symm.trans (by rw [hz, zero_pow q.den_ne_zero]))
    refine ⟨q.den • Complex.log r, ?_, ?_⟩
    · rw [Complex.exp_nsmul, Complex.exp_log hr, h₁]
    · rw [mul_comm, ← Rat.smul_def, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, q.mul_den_eq_num,
        Int.cast_smul_eq_zsmul, zsmul_eq_mul, Complex.exp_intCast_mul, Complex.exp_log hr, h₂]

open Polynomial in
/-- There are exactly q.den different outputs when all logarithms of a
nonzero rational q are used. -/
theorem rational_branch_target_count (hq : q ≠ 0) :
    {a : ℂ | ∃ u, PowerBranch q a u}.ncard = q.den := by
  classical
  have he : {a : ℂ | ∃ u, PowerBranch q a u} =
      (nthRootsFinset q.den ((q : ℂ) ^ q.num) : Set ℂ) := by
    ext a
    change (∃ u, PowerBranch q a u) ↔ a ∈ nthRootsFinset q.den ((q : ℂ) ^ q.num)
    rw [rational_branch_exists_iff, mem_nthRootsFinset q.den_pos]
    exact ⟨And.right, fun h ↦ ⟨hq, h⟩⟩
  have hs := separable_X_pow_sub_C ((q : ℂ) ^ q.num)
    (Nat.cast_ne_zero.mpr q.den_ne_zero) (zpow_ne_zero _ (Rat.cast_ne_zero.mpr hq))
  rw [he, Set.ncard_coe_finset, nthRootsFinset, nthRoots, Multiset.toFinset_card_of_nodup
    (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]

theorem rational_branch_target (h : PowerBranch q a u) : a ∈ Qbar := by
  have hm : u ∈ logAlgebraic := by
    change Complex.exp u ∈ Qbar
    rw [h.1]
    exact Qbar.algebraMap_mem q
  have ht : Complex.exp (q • u) ∈ Qbar := logAlgebraic.smul_mem q hm
  rwa [Rat.smul_def, mul_comm, h.2] at ht

theorem power_branch_target (h : PowerBranch x a u) (ha : a ∈ Qbar) :
    u * Complex.exp u ∈ logAlgebraic := by
  change Complex.exp (u * Complex.exp u) ∈ Qbar
  rwa [h.1, h.2]

/-- At an algebraic target there are exactly two possibilities. In the
second case the logarithm is unique even among all algebraic targets. -/
theorem power_branch_dichotomy (sc : SC) (h : PowerBranch x a u) (ha : a ∈ Qbar) :
    ((∃ q : ℚ, x = q) ∧ x ∈ L ∧ u ∈ L) ∨
    (Transcendental L x ∧ Transcendental L u ∧
      ∀ b v, b ∈ Qbar → PowerBranch x b v → v = u) := by
  have hb := power_branch_target h ha
  by_cases hn : ∃ q : ℚ, x = q
  · left
    have hu : u ∈ L := logAlgebraic_le_L ((power_mem_log_iff sc hb).mpr (h.1.symm ▸ hn))
    exact ⟨hn, h.1 ▸ (expLogClosed_closure _ u).mp hu, hu⟩
  · right
    have hn' : ¬ ∃ q : ℚ, Complex.exp u = q := by rwa [h.1]
    have ht := power_transcendental sc hb hn'
    refine ⟨h.1 ▸ ht.2, ht.1, ?_⟩
    intro b v hb' hv
    exact (power_unique_branch sc hb (power_branch_target hv hb') hn'
      (h.1.trans hv.1.symm)).symm

theorem power_branch_mem_L_iff (sc : SC) (h : PowerBranch x a u) (ha : a ∈ Qbar) :
    x ∈ L ↔ ∃ q : ℚ, x = q := by
  rcases power_branch_dichotomy sc h ha with h'|h'
  · exact iff_of_true h'.2.1 h'.1
  · constructor
    · intro hx
      exact (h'.1 (alg_of_mem hx)).elim
    · rintro ⟨q, rfl⟩
      exact L.algebraMap_mem q

/-- Eliminating the logarithm witness is legitimate for the value family.
The target and branch are allowed to depend on the index. -/
theorem power_branch_family_criterion (sc : SC) {ι : Type} {x a : ι → ℂ}
    (ha : ∀ i, a i ∈ Qbar) (hb : ∀ i, ∃ u, PowerBranch (x i) (a i) u) :
    AlgebraicIndependent L x ↔ Function.Injective x ∧ ∀ i, ¬ ∃ q : ℚ, x i = q := by
  choose u hu using hb
  have ht := power_value_criterion (z := u) sc
    (fun i ↦ power_branch_target (hu i) (ha i))
  have he : Complex.exp ∘ u = x := funext fun i ↦ (hu i).1
  change AlgebraicIndependent L (Complex.exp ∘ u) ↔
    Function.Injective (Complex.exp ∘ u) ∧ ∀ i, ¬ ∃ q : ℚ, (Complex.exp ∘ u) i = q at ht
  rwa [he] at ht

/-- The principal complex power, including Lean's value at 0. The zero
coordinate is automatically excluded by the rationality condition. -/
theorem principal_power_criterion (sc : SC) {ι : Type} {x : ι → ℂ}
    (ha : ∀ i, x i ^ x i ∈ Qbar) :
    AlgebraicIndependent L x ↔ Function.Injective x ∧ ∀ i, ¬ ∃ q : ℚ, x i = q := by
  constructor
  · intro h
    refine ⟨h.injective, ?_⟩
    rintro i ⟨q, hq⟩
    exact h.transcendental i (alg_of_mem (B := L) (by rw [hq]; exact L.algebraMap_mem q))
  · intro h
    apply (power_branch_family_criterion sc ha _).mpr h
    intro i
    have hn : x i ≠ 0 := fun h0 ↦ h.2 i ⟨0, h0.trans Rat.cast_zero.symm⟩
    exact ⟨Complex.log (x i), Complex.exp_log hn, (Complex.cpow_def_of_ne_zero hn _).symm⟩

/-- For nonnegative real inputs, all distinct irrational solutions at
arbitrary algebraic targets are jointly algebraically independent over L. -/
theorem real_power_criterion (sc : SC) {ι : Type} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (ha : ∀ i, ((x i ^ x i : ℝ) : ℂ) ∈ Qbar) :
    AlgebraicIndependent L (fun i ↦ (x i : ℂ)) ↔ Function.Injective x ∧ ∀ i, Irrational (x i) := by
  have h (i : ι) : (x i : ℂ) ^ (x i : ℂ) ∈ Qbar := by
    rw [← Complex.ofReal_cpow (hx i)]
    exact ha i
  rw [principal_power_criterion (x := fun i ↦ (x i : ℂ)) sc h]
  constructor
  · rintro ⟨hi, hn⟩
    refine ⟨fun _ _ he ↦ hi (congrArg Complex.ofReal he), ?_⟩
    rintro i ⟨q, hq⟩
    exact hn i ⟨q, (congrArg Complex.ofReal hq.symm).trans (Complex.ofReal_ratCast _)⟩
  · rintro ⟨hi, hn⟩
    refine ⟨Complex.ofReal_injective.comp hi, ?_⟩
    rintro i ⟨q, hq⟩
    exact hn i ⟨q, Complex.ofReal_injective ((Complex.ofReal_ratCast _).trans hq.symm)⟩

end ExactResults.LiouvillianPowerBranches
end
