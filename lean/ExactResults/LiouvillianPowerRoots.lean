module

public import ExactResults.LiouvillianPowerTower
public import ExactResults.LiouvillianCurveDegree

/-!
# Linear independence of logarithm branches in the power equation

An affine relation between logarithm coordinates over the other coordinates
would identify a positive power of an affine polynomial with a signed power
of the variable. Comparison of degrees and evaluation at zero leave only the
identity. All logarithms of algebraic numbers are kept in the scalar field.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianPowerRoots
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCurveDegree
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianPairedRoots
open ExactResults.LiouvillianPowerTower
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTranslation
open Set Submodule

variable {K : CField} {u w : ℂ} {c : ℚ}

open Polynomial in
private theorem affine_power_eq (hu : Transcendental K u) (hu0 : u ≠ 0) (hc : c ≠ 0)
    (ht : w - c • u ∈ K) {k : ℂ} (hk : k ∈ K) (hk0 : k ≠ 0)
    (he : w ^ c.den = k * u ^ c.num) : w = u := by
  let t : K := ⟨w - c • u, ht⟩
  let a : K := ⟨k, hk⟩
  have ha : a ≠ 0 := fun h ↦ hk0 (congrArg Subtype.val h)
  let P : K[X] := C (c : K) * X + C t
  have hp : aeval u P = w := by
    unfold P
    rw [map_add, map_mul, aeval_C, aeval_X, aeval_C, map_ratCast]
    change (c : ℂ) * u + (w - c • u) = w
    rw [Rat.smul_def, add_sub_cancel]
  have hp' : P.natDegree = 1 := by
    rw [show P = C (c : K) * X + C t from rfl, natDegree_add_C,
      natDegree_C_mul_X _ (Rat.cast_ne_zero.mpr hc)]
  obtain ⟨n, hn, hs | hs⟩ : ∃ n : ℕ, n ≠ 0 ∧ (c.num = n ∨ c.num = -(n : ℤ)) :=
    ⟨c.num.natAbs, (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc)).ne', Int.natAbs_eq_iff.mp rfl⟩
  · have hh : P ^ c.den = C a * X ^ n := by
      apply (transcendental_iff_injective.mp hu)
      rw [map_pow, map_mul, hp, aeval_C, map_pow, aeval_X, he, hs, zpow_natCast]
      rfl
    have hd := congrArg natDegree hh
    rw [natDegree_pow, hp', mul_one, natDegree_C_mul_X_pow _ _ ha] at hd
    have hc' : c = 1 := c.num_div_den.symm.trans (by
      rw [hs, Int.cast_natCast, ← hd, div_self (Nat.cast_ne_zero.mpr c.den_ne_zero)])
    have hh' := congrArg (eval 0) hh
    rw [eval_pow, eval_mul, eval_C, eval_X_pow, zero_pow hn, mul_zero] at hh'
    have ht0 : t = 0 := by
      have hz : P.eval 0 = 0 := eq_zero_of_pow_eq_zero hh'
      simpa [P] using hz
    have h0 : w - c • u = 0 := congrArg Subtype.val ht0
    exact (sub_eq_zero.mp h0).trans (by rw [hc', one_smul])
  · have hh : P ^ c.den * X ^ n = C a := by
      apply (transcendental_iff_injective.mp hu)
      rw [map_mul, map_pow, hp, map_pow, aeval_X, aeval_C, he, hs, zpow_neg, zpow_natCast,
        mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hu0), mul_one]
      rfl
    have hh' := congrArg (eval 0) hh
    rw [eval_mul, eval_X_pow, zero_pow hn, mul_zero, eval_C] at hh'
    exact (ha hh'.symm).elim

/-- A translated rational multiple cannot give a second branch when both
Lambert targets and both differences are in the field of parameters. -/
theorem power_affine_rigidity (hu : Transcendental K u) (hu0 : u ≠ 0) (hw0 : w ≠ 0)
    (hb : u * Complex.exp u ∈ K) (hd : w * Complex.exp w ∈ K)
    (hc : c ≠ 0) (ht : w - c • u ∈ K) (he : Complex.exp (w - c • u) ∈ K) : w = u := by
  let A := Complex.exp (w - c • u)
  let b := u * Complex.exp u
  let d := w * Complex.exp w
  have hA : A ^ c.den * Complex.exp u ^ c.num = Complex.exp w ^ c.den := by
    rw [← exp_rational_power, ← mul_pow, ← Complex.exp_add, sub_add_cancel]
  have hn : A ^ c.den * b ^ c.num ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
      (zpow_ne_zero _ (mul_ne_zero hu0 (Complex.exp_ne_zero _)))
  have hk : d ^ c.den / (A ^ c.den * b ^ c.num) ∈ K :=
    K.div_mem (pow_mem hd _) (K.mul_mem (pow_mem he _) (zpow_mem hb _))
  refine affine_power_eq hu hu0 hc ht hk
    (div_ne_zero (pow_ne_zero _ (mul_ne_zero hw0 (Complex.exp_ne_zero _))) hn) ?_
  rw [div_mul_eq_mul_div, eq_div_iff hn]
  unfold b d
  rw [mul_pow, mul_zpow, ← hA]
  ring

variable {ι : Type} {z : ι → ℂ}

/-- A dependence in the quotient by logarithms of algebraic numbers forces
an exact repetition of a logarithm coordinate. -/
theorem power_quotient_span [Finite ι] (sc : SC)
    (hi : LinearIndependent ℚ (logAlgebraic.mkQ ∘ z))
    (hb : ∀ i, z i * Complex.exp (z i) ∈ logAlgebraic)
    (hw : logAlgebraic.mkQ w ≠ 0) (hd : w * Complex.exp w ∈ logAlgebraic)
    (hs : logAlgebraic.mkQ w ∈ span ℚ (range (logAlgebraic.mkQ ∘ z))) :
    ∃ i, w = z i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).mp hs
  obtain ⟨i, hci⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hn
    exact hw (hc.symm.trans (by simp [hn]))
  have hr : w - ∑ j, c j • z j ∈ logAlgebraic := by
    rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply, map_sub, map_sum, sub_eq_zero]
    simp_rw [map_smul]
    exact hc.symm
  have hn : ∀ j, z j ≠ 0 := (LinearIndependent.of_comp logAlgebraic.mkQ hi).ne_zero
  have hw0 : w ≠ 0 := fun h ↦ hw (by rw [h, map_zero])
  have hai := (power_quotient_transfer sc hi hb).1
  let K := hull L (z '' {i}ᶜ)
  have hK : Closed K := closed_hull ..
  have htr : Transcendental K (z i) := fun h ↦ outside_deleted_hull hai i (hK h)
  have ht (W : Submodule ℚ ℂ) (hle : logAlgebraic ≤ W) (hW : ∀ j, j ≠ i → z j ∈ W) :
      w - c i • z i ∈ W := by
    have hsum : ∑ j ∈ Finset.univ.erase i, c j • z j ∈ W :=
      W.sum_mem fun j hj ↦ W.smul_mem _ (hW j (Finset.mem_erase.mp hj).1)
    rw [← Finset.sum_erase_add Finset.univ (fun j ↦ c j • z j) (Finset.mem_univ i)] at hr
    have ht' := W.add_mem (hle hr) hsum
    rwa [add_comm (∑ j ∈ Finset.univ.erase i, c j • z j), ← sub_sub, sub_add_cancel] at ht'
  have hle : logAlgebraic ≤ space K := logAlgebraic_le_L.trans (base_le_hull ..)
  have hz (j : ι) (hj : j ≠ i) : z j ∈ K := subset_hull _ _ ⟨j, hj, rfl⟩
  have he (j : ι) (hj : j ≠ i) : Complex.exp (z j) ∈ K := by
    have hm : z j * Complex.exp (z j) ∈ K := hle (hb j)
    simpa only [mul_div_cancel_left₀ _ (hn j)] using K.div_mem hm (hz j hj)
  exact ⟨i, power_affine_rigidity htr (hn i) hw0 (hle (hb i)) (hle hd) hci
    (ht (space K) hle hz)
    (ht (logSpace K hK) (fun _ h ↦ qbar_le hK h) he)⟩

private theorem power_quotient_finite [Finite ι] (sc : SC)
    (hb : ∀ i, z i * Complex.exp (z i) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (z i) = q) (hinj : Function.Injective z) :
    LinearIndependent ℚ (logAlgebraic.mkQ ∘ z) := by
  let y := logAlgebraic.mkQ ∘ z
  obtain ⟨κ, f, hf, hs, hi⟩ := exists_linearIndependent' ℚ y
  have : Finite κ := Finite.of_injective f hf
  have hsur : Function.Surjective f := by
    intro i
    have hsi : y i ∈ span ℚ (range (y ∘ f)) := hs.symm ▸ subset_span (mem_range_self i)
    obtain ⟨j, he⟩ := power_quotient_span (z := z ∘ f) sc hi (fun j ↦ hb (f j))
      (power_quotient_ne_zero sc (hb i) (hn i)) (hb i) hsi
    exact ⟨j, (hinj he).symm⟩
  let e := Equiv.ofBijective f ⟨hf, hsur⟩
  have he : y ∘ f ∘ e.symm = y := by
    funext i
    exact congrArg y (e.apply_symm_apply i)
  change LinearIndependent ℚ y
  exact he ▸ hi.comp e.symm e.symm.injective

/-- The logarithm coordinates remain linearly independent modulo every
logarithm of an algebraic number. -/
theorem power_quotient_independent (sc : SC)
    (hb : ∀ i, z i * Complex.exp (z i) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (z i) = q) (hinj : Function.Injective z) :
    LinearIndependent ℚ (logAlgebraic.mkQ ∘ z) := by
  apply linearIndependent_iff'ₛ.mpr
  intro s
  apply linearIndepOn_finset_iffₛ.mp
  exact power_quotient_finite (z := fun i : s ↦ z i) sc (fun i ↦ hb i) (fun i ↦ hn i)
    (hinj.comp Subtype.val_injective)

/-- Algebraic independence of both coordinate families separately, allowing
the algebraic targets and all logarithm branches to vary. -/
theorem power_independent (sc : SC)
    (hb : ∀ i, z i * Complex.exp (z i) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (z i) = q) (hinj : Function.Injective z) :
    AlgebraicIndependent L z ∧ AlgebraicIndependent L (Complex.exp ∘ z) :=
  power_quotient_transfer sc (power_quotient_independent sc hb hn hinj) hb

theorem power_log_criterion (sc : SC)
    (hb : ∀ i, z i * Complex.exp (z i) ∈ logAlgebraic) :
    AlgebraicIndependent L z ↔
      Function.Injective z ∧ ∀ i, ¬ ∃ q : ℚ, Complex.exp (z i) = q := by
  refine ⟨fun h ↦ ⟨h.injective, fun i hn ↦ ?_⟩,
    fun h ↦ (power_independent sc hb h.2 h.1).1⟩
  exact h.transcendental i (alg_of_mem (B := L)
    (logAlgebraic_le_L ((power_mem_log_iff sc (hb i)).mpr hn)))

theorem power_value_criterion (sc : SC)
    (hb : ∀ i, z i * Complex.exp (z i) ∈ logAlgebraic) :
    AlgebraicIndependent L (Complex.exp ∘ z) ↔
      Function.Injective (Complex.exp ∘ z) ∧ ∀ i, ¬ ∃ q : ℚ, Complex.exp (z i) = q := by
  constructor
  · intro h
    refine ⟨h.injective, ?_⟩
    rintro i ⟨q, hq⟩
    apply h.transcendental i
    apply alg_of_mem
    change Complex.exp (z i) ∈ L
    rw [hq]
    exact L.algebraMap_mem q
  · rintro ⟨hi, hn⟩
    exact (power_independent sc hb hn
      (fun _ _ h ↦ hi (congrArg Complex.exp h))).2

end ExactResults.LiouvillianPowerRoots
end
