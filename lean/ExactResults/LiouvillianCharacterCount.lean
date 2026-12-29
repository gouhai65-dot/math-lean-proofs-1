module

public import ExactResults.LiouvillianPhaseComparison

/-!
# Eventual counts in a single character system

All hypotheses refer to the input functions. No uniformity of the
compatibility decision is assumed. One denominator period for the
coprime polynomial column bounds the number of normalizations. On each
class the solution count is either zero or a fixed multiple of D(m).
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianCharacterCount
open ExactResults.LiouvillianMovingCharacters
open ExactResults.LiouvillianPhaseComparison
open ExactResults.LiouvillianPolynomialPeriods
open ExactResults.LiouvillianRationalPhase

open Finset Polynomial Filter

theorem stableResidues_imp {p q : ℤ → Prop} (hp : stableResidues p)
    (hq : stableResidues q) : stableResidues fun m => p m → q m := by
  obtain ⟨L, hL, M, hM⟩ := hp
  obtain ⟨K, hK, B, hB⟩ := hq
  refine ⟨L * K, mul_ne_zero hL hK, max M B, fun m n hm hn hd => ?_⟩
  obtain ⟨hmM, hmB⟩ := max_le_iff.mp hm
  obtain ⟨hnM, hnB⟩ := max_le_iff.mp hn
  exact imp_congr (hM m n hmM hnM ((dvd_mul_right _ _).trans hd))
    (hB m n hmB hnB ((dvd_mul_left _ _).trans hd))

theorem polynomialInt_pos_atTop {D : ℤ[X]} (hD : 0 < D.leadingCoeff) :
    ∀ᶠ m : ℤ in atTop, 0 < D.eval m := by
  by_cases hd : D.degree ≤ 0
  · have he := eq_C_of_degree_le_zero hd
    rw [he, leadingCoeff_C] at hD
    exact Eventually.of_forall fun m => by rw [he, eval_C]; exact hD
  let F := algebraMap ℤ ℚ
  have hi : Function.Injective F := Int.cast_injective
  have hdeg : 0 < (D.map F).degree := by
    rw [degree_map_eq_of_injective hi]
    exact lt_of_not_ge hd
  have hlc : 0 ≤ (D.map F).leadingCoeff := by
    rw [leadingCoeff_map_of_injective hi]
    exact Int.cast_nonneg hD.le
  have ht := (tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc).comp
    (tendsto_intCast_atTop_atTop (R := ℚ))
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hm
  change 0 < (D.map F).eval (F m) at hm
  rw [eval_map_apply] at hm
  exact (Int.cast_pos (R := ℚ)).mp hm

variable {κ ι : Type} [Fintype ι]

def reducedCharacterColumn (f : ι → ℤ[X]) (m : ℤ) (i : ι) : ℤ :=
  (f i).eval m / valueGCD f m

theorem normalized_system_card (D : ℤ[X]) (f : ι → ℤ[X]) (m : ℤ)
    (hd : 0 < D.eval m) (hf : 0 < valueGCD f m) (b : ι → ℂˣ)
    [Decidable (characterCompatible (reducedCharacterColumn f m) b)] :
    (Nat.card {x : ℂˣ // ∀ i, x ^ ((D * f i).eval m) = b i} : ℤ) =
      if characterCompatible (reducedCharacterColumn f m) b
      then D.eval m * valueGCD f m else 0 := by
  let d := reducedCharacterColumn f m
  have ht : ∃ t : ι → ℤ, ∑ i, d i * t i = 1 :=
    primitiveColumn_of_gcd (fun i => (f i).eval m) hf.ne'
  obtain ⟨t, ht⟩ := ht
  let k := (D.eval m * valueGCD f m).natAbs
  have hpos := mul_pos hd hf
  have hk : 0 < k := Int.natAbs_pos.mpr hpos.ne'
  have he : (k : ℤ) = D.eval m * valueGCD f m := Int.natAbs_of_nonneg hpos.le
  have hc (i : ι) : (D * f i).eval m = (k : ℤ) * d i := by
    rw [he, mul_assoc, eval_mul]
    exact congrArg (D.eval m * ·) (Int.mul_ediv_cancel' (valueGCD_dvd f m i)).symm
  have hh := characterSystem_card ht k hk b
  simp only [← hc] at hh
  rw [hh]
  split
  · exact he
  · exact Nat.cast_zero

variable [Fintype κ]
variable {A : (κ → ℚ) →ₗ[ℚ] ℂ} {f t : ι → ℤ[X]} {L : ℤ}
  {v : ι → ℤ → κ → ℚ} {q : ι → ℤ → ℚ}

theorem characterCompatible_stable (hA : independentLogMap A)
    (hv : ∀ i k, isRationalSequence (fun m => v i m k))
    (hq : ∀ i, isRationalSequence (q i))
    (hf : ∑ i, f i * t i = C L) (hL : L ≠ 0) :
    stableResidues fun m => characterCompatible (reducedCharacterColumn f m)
      (fun i => phaseValue A (v i m) (q i m)) := by
  let K := ↥(Set.Ioc (0 : ℤ) |L|)
  let _ : Fintype K := (Set.finite_Ioc (0 : ℤ) |L|).fintype
  let w : K → ι → ℤ → ℚ := fun k i m => ((f i).eval m : ℤ) / (k.val : ℚ)
  let P : K → ℤ → Prop := fun k m => ∀ i j,
    phaseValue A (w k j m • v i m) (w k j m * q i m) =
    phaseValue A (w k i m • v j m) (w k i m * q j m)
  have hP (k : K) : stableResidues (P k) :=
    phaseComparison_stable hA hv hq (fun i => isRationalSequence_polyDiv _ (ne_of_gt k.property.1))
  have hs (k : K) : stableResidues fun m => valueGCD f m = k.val := by
    refine ⟨L, hL, 0, fun m n _ _ hd => ?_⟩
    dsimp only
    rw [valueGCD_congr hf hd]
  refine stableResidues_congr (stableResidues_all fun k => stableResidues_imp (hs k) (hP k)) ?_
  apply Eventually.of_forall
  intro m
  have hpos := valueGCD_pos hf hL m
  have hle : valueGCD f m ≤ |L| := by
    apply Int.le_of_dvd (abs_pos.mpr hL)
    rw [← Int.natCast_natAbs, Int.dvd_natAbs]
    exact valueGCD_dvd_const hf m
  have hc (k : K) (he : valueGCD f m = k.val) (i : ι) :
      ((reducedCharacterColumn f m i : ℤ) : ℚ) = w k i m := by
    unfold reducedCharacterColumn w
    rw [← he, Int.cast_div (valueGCD_dvd f m i) (Int.cast_ne_zero.mpr hpos.ne')]
  constructor
  · intro h i j
    let k : K := ⟨valueGCD f m, hpos, hle⟩
    rw [phaseValue_zpow, phaseValue_zpow, hc k rfl, hc k rfl]
    exact h k rfl i j
  · intro h k hk i j
    have he := h i j
    rw [phaseValue_zpow, phaseValue_zpow, hc k hk, hc k hk] at he
    exact he

/-- On each class, the count of distinct nonzero complex solutions eventually
equals a nonnegative constant times the common polynomial factor. -/
theorem characterCount_quasipolynomial
    (hA : independentLogMap A)
    (hv : ∀ i k, isRationalSequence (fun m => v i m k))
    (hq : ∀ i, isRationalSequence (q i))
    {D : ℤ[X]} (hD : 0 < D.leadingCoeff)
    (hf : univ.gcd (fun i => (f i).map (algebraMap ℤ ℚ)) = 1) :
    ∃ M B : ℤ, 0 < M ∧ ∀ r : ℤ, ∃ a : ℤ, 0 ≤ a ∧
      ∀ m : ℤ, B ≤ m → M ∣ m - r →
        (Nat.card {x : ℂˣ // ∀ i, x ^ ((D * f i).eval m) =
          phaseValue A (v i m) (q i m)} : ℤ) = D.eval m * a := by
  classical
  obtain ⟨L, hL, t, ht⟩ := valueGCD_certificate hf
  obtain ⟨K, hK, B, hB⟩ := characterCompatible_stable hA hv hq ht hL
  obtain ⟨B', hB'⟩ := eventually_atTop.mp (polynomialInt_pos_atTop hD)
  let M := |K * L|
  refine ⟨M, max B B', abs_pos.mpr (mul_ne_zero hK hL), fun r => ?_⟩
  let b : ℤ → ι → ℂˣ := fun m i => phaseValue A (v i m) (q i m)
  by_cases has : ∃ m : ℤ, max B B' ≤ m ∧ M ∣ m - r
  · obtain ⟨n, hn, hnr⟩ := has
    let P := characterCompatible (reducedCharacterColumn f n) (b n)
    refine ⟨if P then valueGCD f n else 0, ?_, fun m hm hmr => ?_⟩
    · split
      · exact valueGCD_nonneg _ _
      · exact le_refl _
    have hd : M ∣ m - n := by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub hmr hnr
    have hu : K * L ∣ m - n := by
      unfold M at hd
      rwa [← Int.natCast_natAbs, Int.natAbs_dvd] at hd
    have hc : characterCompatible (reducedCharacterColumn f m) (b m) ↔ P :=
      hB m n (le_trans (le_max_left _ _) hm) (le_trans (le_max_left _ _) hn)
        ((dvd_mul_right _ _).trans hu)
    have hg := valueGCD_congr ht ((dvd_mul_left L K).trans hu)
    have hp := hB' m (le_trans (le_max_right _ _) hm)
    change (Nat.card {x : ℂˣ // ∀ i, x ^ ((D * f i).eval m) = b m i} : ℤ) = _
    rw [normalized_system_card D f m hp (valueGCD_pos ht hL m) (b m), hg]
    by_cases h : P
    · simp [h, hc.mpr h]
    · simp [h, mt hc.mp h]
  · exact ⟨0, le_refl _, fun m hm hd => False.elim (has ⟨m, hm, hd⟩)⟩

end ExactResults.LiouvillianCharacterCount
