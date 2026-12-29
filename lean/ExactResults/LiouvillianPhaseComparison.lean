module

public import ExactResults.LiouvillianRationalPhase
public import ExactResults.LiouvillianMovingCharacters

/-!
# Polynomial characters with rational phases and fixed independent logarithms

At integer m the right hand sides are exponentials of rational linear
combinations of fixed logarithms and 2πi. All coefficients are allowed
to be rational functions of m, with finitely many exceptions.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianPhaseComparison
open ExactResults.LiouvillianMovingCharacters
open ExactResults.LiouvillianPolynomialPeriods
open ExactResults.LiouvillianRationalPhase

open Filter Polynomial

def isRationalSequence (f : ℤ → ℚ) : Prop :=
  ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ m : ℤ in atTop, f m = p.eval (m : ℚ) / q.eval (m : ℚ)

theorem isRationalSequence_mul {f g : ℤ → ℚ} (hf : isRationalSequence f)
    (hg : isRationalSequence g) : isRationalSequence fun m => f m * g m := by
  obtain ⟨p, q, hq, hp⟩ := hf
  obtain ⟨r, s, hs, hr⟩ := hg
  refine ⟨p * r, q * s, mul_ne_zero hq hs, ?_⟩
  filter_upwards [hp, hr] with m hm hn
  rw [hm, hn, eval_mul, eval_mul, div_mul_div_comm]

theorem isRationalSequence_sub {f g : ℤ → ℚ} (hf : isRationalSequence f)
    (hg : isRationalSequence g) : isRationalSequence fun m => f m - g m := by
  obtain ⟨p, q, hq, hp⟩ := hf
  obtain ⟨r, s, hs, hr⟩ := hg
  refine ⟨p * s - q * r, q * s, mul_ne_zero hq hs, ?_⟩
  filter_upwards [hp, hr, integer_eval_eventually_ne hq, integer_eval_eventually_ne hs]
    with m hm hn hqm hsm
  rw [hm, hn, eval_sub, eval_mul, eval_mul, eval_mul, div_sub_div _ _ hqm hsm]

theorem isRationalSequence_polyDiv (p : ℤ[X]) {k : ℤ} (hk : k ≠ 0) :
    isRationalSequence fun m => ((p.eval m : ℤ) : ℚ) / (k : ℚ) := by
  refine ⟨p.map (algebraMap ℤ ℚ), C (k : ℚ), C_ne_zero.mpr (Int.cast_ne_zero.mpr hk), ?_⟩
  apply Eventually.of_forall
  intro m
  rw [eval_C]
  exact congrArg (fun v : ℚ => v / (k : ℚ)) (eval_map_apply (p := p) (algebraMap ℤ ℚ) m).symm

theorem isRationalSequence_integral {f : ℤ → ℚ} (hf : isRationalSequence f) :
    stableResidues fun m => rationalIntegral (f m) := by
  obtain ⟨p, q, hq, hp⟩ := hf
  refine stableResidues_congr (rationalIntegral_period p q hq) ?_
  filter_upwards [hp] with m hm
  rw [hm]

theorem isRationalSequence_zero {f : ℤ → ℚ} (hf : isRationalSequence f) :
    stableResidues fun m => f m = 0 := by
  obtain ⟨p, q, hq, hp⟩ := hf
  by_cases h : p = 0
  · refine stableResidues_of_const (q := True) ?_
    filter_upwards [hp] with m hm
    simp [hm, h]
  · refine stableResidues_of_const (q := False) ?_
    filter_upwards [hp, integer_eval_eventually_ne h, integer_eval_eventually_ne hq]
      with m hm ha hb
    exact iff_false_intro (hm.symm ▸ div_ne_zero ha hb)

def phasePeriod : ℂ := 2 * Real.pi * Complex.I

variable {κ ι : Type}

/-- Independence of the fixed logarithms together with the full period. -/
def independentLogMap (A : (κ → ℚ) →ₗ[ℚ] ℂ) : Prop :=
  ∀ (v : κ → ℚ) (q : ℚ), A v + q • phasePeriod = 0 → v = 0 ∧ q = 0

def exponentialUnit (z : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

def phaseValue (A : (κ → ℚ) →ₗ[ℚ] ℂ) (v : κ → ℚ) (q : ℚ) : ℂˣ :=
  exponentialUnit (A v + q • phasePeriod)

theorem phaseValue_eq_iff {A : (κ → ℚ) →ₗ[ℚ] ℂ} (hA : independentLogMap A)
    (v w : κ → ℚ) (x y : ℚ) :
    phaseValue A v x = phaseValue A w y ↔
    (∀ k, v k - w k = 0) ∧ rationalIntegral (x - y) := by
  rw [Units.ext_iff]
  change Complex.exp (A v + x • phasePeriod) = Complex.exp (A w + y • phasePeriod) ↔ _
  rw [Complex.exp_eq_exp_iff_exists_int]
  change (∃ n : ℤ, A v + x • phasePeriod = A w + y • phasePeriod + n * phasePeriod) ↔ _
  constructor
  · rintro ⟨n, h⟩
    have hzero : A (v - w) + (x - y - (n : ℚ)) • phasePeriod = 0 := by
      rw [map_sub, sub_smul, sub_smul, Rat.smul_def (n : ℚ), Rat.cast_intCast]
      linear_combination h
    obtain ⟨hv, hx⟩ := hA _ _ hzero
    exact ⟨fun k => congrFun hv k, n, sub_eq_zero.mp hx⟩
  · rintro ⟨hv, n, hx⟩
    have he : v = w := funext fun k => sub_eq_zero.mp (hv k)
    refine ⟨n, ?_⟩
    rw [he, sub_eq_iff_eq_add.mp hx, add_smul, Rat.smul_def (n : ℚ), Rat.cast_intCast]
    abel

theorem phaseValue_zpow (A : (κ → ℚ) →ₗ[ℚ] ℂ) (v : κ → ℚ) (q : ℚ) (a : ℤ) :
    phaseValue A v q ^ a = phaseValue A ((a : ℚ) • v) ((a : ℚ) * q) := by
  rw [Units.ext_iff, Units.val_zpow_eq_zpow_val]
  change Complex.exp (A v + q • phasePeriod) ^ a =
    Complex.exp (A ((a : ℚ) • v) + ((a : ℚ) * q) • phasePeriod)
  rw [← Complex.exp_intCast_mul, map_smul, mul_smul, ← smul_add, Rat.smul_def (a : ℚ),
    Rat.cast_intCast]

theorem phaseComparison_stable [Fintype κ] [Fintype ι]
    {A : (κ → ℚ) →ₗ[ℚ] ℂ} (hA : independentLogMap A)
    {v : ι → ℤ → κ → ℚ} {q : ι → ℤ → ℚ}
    (hv : ∀ i k, isRationalSequence (fun m => v i m k))
    (hq : ∀ i, isRationalSequence (q i))
    {w : ι → ℤ → ℚ} (hw : ∀ i, isRationalSequence (w i)) :
    stableResidues fun m => ∀ i j,
      phaseValue A (w j m • v i m) (w j m * q i m) =
      phaseValue A (w i m • v j m) (w i m * q j m) := by
  simp only [phaseValue_eq_iff hA, Pi.smul_apply, smul_eq_mul]
  apply stableResidues_all
  intro i
  apply stableResidues_all
  intro j
  refine stableResidues_and (stableResidues_all fun k => ?_) ?_
  · exact isRationalSequence_zero (isRationalSequence_sub
      (isRationalSequence_mul (hw j) (hv i k)) (isRationalSequence_mul (hw i) (hv j k)))
  · exact isRationalSequence_integral (isRationalSequence_sub
      (isRationalSequence_mul (hw j) (hq i)) (isRationalSequence_mul (hw i) (hq j)))

end ExactResults.LiouvillianPhaseComparison
