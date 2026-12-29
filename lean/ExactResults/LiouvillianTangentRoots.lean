module

public import ExactResults.LiouvillianMain
public import ExactResults.LiouvillianTangent
public import ExactResults.LiouvillianTangentAnalytic
public import Mathlib.Tactic.LinearCombination

/-!
# Positive fixed points of real tangent

Even after adjoining an arbitrary disjoint family of positive roots and closing
under algebraic extensions, exponentials and all logarithms, the remaining roots
are algebraically independent. The only transcendence input is the explicit SC.
-/

public section
noncomputable section
namespace ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianTangent
open ExactResults.LiouvillianTangentAnalytic
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Set Cardinal Algebra

theorem cayley_paired {z : ℂ} (he : Complex.exp z = (2 + z) / (2 - z)) : Paired z := by
  intro K _
  have h2 : (2 : ℂ) ∈ K := by simp
  constructor
  · intro hz
    rw [he]
    exact K.div_mem (K.add_mem h2 hz) (K.sub_mem h2 hz)
  · intro hm
    have hn : 2 - z ≠ 0 := by
      intro h
      exact Complex.exp_ne_zero z (he.trans (by rw [h, div_zero]))
    have hd := (eq_div_iff hn).mp he
    have hp : Complex.exp z + 1 ≠ 0 := by
      intro h
      have hc : (4 : ℂ) = 0 := by linear_combination (2 - z) * h - hd
      norm_num at hc
    have hx : z = 2 * (Complex.exp z - 1) / (Complex.exp z + 1) := by
      apply (eq_div_iff hp).mpr
      linear_combination -hd
    rw [hx]
    exact K.div_mem (K.mul_mem h2 (K.sub_mem hm K.one_mem)) (K.add_mem hm K.one_mem)

theorem cayley_free (sc : SC) (s : Set ℂ) (hs : s.Finite)
    (he : ∀ z ∈ s, Complex.exp z = (2 + z) / (2 - z))
    (h : LinearIndepOn ℚ id s) : AlgebraicIndependent ℚ (fun z : s ↦ (z : ℂ)) := by
  have : Finite s := hs
  have hl : LinearIndependent ℚ ((↑) : s → ℂ) := h
  exact ((tracked_independent sc (tracked_Qbar hl)
    (coupled_of_paired fun i ↦ cayley_paired (he i i.2))).1).restrictScalars
    (algebraMap ℚ Qbar).injective

theorem two_I_mem {K : CField} (hc : Closed K) : 2 * Complex.I ∈ K := by
  have hi : Complex.I ∈ K := by
    apply hc
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact alg_of_mem (K.neg_mem K.one_mem)
  simpa only [two_mul] using K.add_mem hi hi

theorem tangent_arguments_independent {ι : Type*} (sc : SC) (x : ι → ℝ)
    (hx : Function.Injective x) (hp : ∀ i, 0 < x i) (ht : ∀ i, Real.tan (x i) = x i) :
    LinearIndependent ℚ (fun i ↦ 2 * Complex.I * (x i : ℂ)) :=
  tangent_linearIndependent (cayley_free sc) x hx hp ht

variable {ι κ : Type}

/-- Relative T, with two injective families having disjoint ranges. -/
theorem tangent_relative (sc : SC) (x : ι → ℝ) (y : κ → ℝ)
    (hinj : Function.Injective (Sum.elim x y))
    (hp : ∀ i, 0 < x i) (ht : ∀ i, Real.tan (x i) = x i)
    (hq : ∀ i, 0 < y i) (hu : ∀ i, Real.tan (y i) = y i) :
    AlgebraicIndependent (liouvillianClosure (range (fun i ↦ (y i : ℂ)))) (fun i ↦ (x i : ℂ)) := by
  let z : ι → ℂ := fun i ↦ 2 * Complex.I * (x i : ℂ)
  let v : κ → ℂ := fun i ↦ 2 * Complex.I * (y i : ℂ)
  have hj : LinearIndependent ℚ (Sum.elim z v) := by
    have he : Sum.elim z v = fun i ↦ 2 * Complex.I * ((Sum.elim x y i : ℝ) : ℂ) := by
      funext i
      cases i <;> rfl
    rw [he]
    exact tangent_arguments_independent sc _ hinj
      (by rintro (i|i); exact hp i; exact hq i) (by rintro (i|i); exact ht i; exact hu i)
  have hc := closed_closure (range v)
  apply restrict_independent (F := liouvillianClosure (range v))
  · apply closure_minimal hc (expLogClosed_closure _)
    rintro _ ⟨i, rfl⟩
    have hh : v i ∈ liouvillianClosure (range v) := seed_le _ (mem_range_self i)
    have hn : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    change (y i : ℂ) ∈ liouvillianClosure (range v)
    simpa only [v, mul_div_cancel_left₀ _ hn] using
      (liouvillianClosure (range v)).div_mem hh (two_I_mem hc)
  · exact relative_coordinates sc (fun i ↦ cayley_paired (exp_of_tan_eq (hp i) (ht i)))
      (fun i ↦ cayley_paired (exp_of_tan_eq (hq i) (hu i))) hj
      (fun _ K hK hx ↦ K.mul_mem (two_I_mem hK) hx)

/-- T for every injectively indexed family of distinct positive roots. -/
theorem tangent_independent (sc : SC) (x : ι → ℝ)
    (hx : Function.Injective x) (hp : ∀ i, 0 < x i) (ht : ∀ i, Real.tan (x i) = x i) :
    AlgebraicIndependent L (fun i ↦ (x i : ℂ)) := by
  have h := tangent_relative sc x (Empty.elim : Empty → ℝ)
    (by rintro (i|i) (j|j) <;> first | exact isEmptyElim i | exact isEmptyElim j |
          exact fun e ↦ congrArg Sum.inl (hx e)) hp ht (fun i ↦ i.elim) (fun i ↦ i.elim)
  exact restrict_independent (closure_mono (empty_subset _)) h

theorem tangent_finite (sc : SC) (n : ℕ) (x : Fin n → ℝ)
    (hx : Function.Injective x) (hp : ∀ i, 0 < x i) (ht : ∀ i, Real.tan (x i) = x i) :
    trdeg L (IntermediateField.adjoin L (range (fun i ↦ (x i : ℂ)))) = n := by
  rw [trdeg_generated (tangent_independent sc x hx hp ht), mk_fin]

theorem tangent_all (sc : SC) :
    AlgebraicIndependent L (fun n ↦ (tangentRoot n : ℂ)) :=
  tangent_independent sc tangentRoot strictMono_tangentRoot.injective tangentRoot_pos tan_tangentRoot

theorem tangent_all_trdeg (sc : SC) :
    trdeg L (IntermediateField.adjoin L (range (fun n ↦ (tangentRoot n : ℂ)))) = ℵ₀ := by
  rw [trdeg_generated (tangent_all sc), mk_nat]

theorem tangent_no_polynomial (sc : SC) (x : ι → ℝ)
    (hx : Function.Injective x) (hp : ∀ i, 0 < x i) (ht : ∀ i, Real.tan (x i) = x i)
    {P : MvPolynomial ι L} (hP : P ≠ 0) :
    MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P ≠ 0 :=
  fun he ↦ hP ((tangent_independent sc x hx hp ht).eq_zero_of_aeval_eq_zero P he)

end ExactResults.LiouvillianTangentRoots
