module

public import ExactResults.FHSlopes
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial divided differences and induction at multiple zeros. -/

@[expose] public section

namespace ExactResults.FHSecants

open MeasureTheory Set Filter Polynomial
open FHPoles FHClipping FHTail FHConvex FHPeak FHDensity FHContact FHGlobal FHSlopes

noncomputable section

variable {K : Type*} [Field K] [Algebra K ℝ]

def ev1 (p : K[X]) (x : ℝ) : ℝ := aeval x p
def ev2 (p : K[X][X]) (z : Plane) : ℝ :=
  eval₂ (aeval z.1 : K[X] →ₐ[K] ℝ).toRingHom z.2 p

lemma univariate_secant (p : K[X]) :
    Continuous (ev1 p) ∧ ∃ d : Plane → ℝ, Continuous d ∧
      ∀ x y : ℝ, ev1 p x - ev1 p y = (x-y)*d (x,y) := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨by rw [show ev1 (C a) = fun _ => algebraMap K ℝ a by ext; simp [ev1]]; exact continuous_const,
      fun _ => 0, continuous_const, ?_⟩
    intro x y
    simp [ev1]
  | add p q ih ik =>
    obtain ⟨hp,d,hd,he⟩ := ih
    obtain ⟨hq,b,hb,hf⟩ := ik
    have hadd : ev1 (p+q) = fun x => ev1 p x + ev1 q x := by ext; simp [ev1]
    rw [hadd]
    exact ⟨hp.add hq,fun z => d z + b z,hd.add hb, fun x y => by
      linarith [he x y,hf x y]⟩
  | monomial n a ih =>
    let p := C a * X^n
    obtain ⟨hp,d,hd,he⟩ := ih
    rw [pow_succ, ← mul_assoc]
    have hmul : ev1 (p * X) = fun x => x * ev1 p x := by ext; simp [ev1,mul_comm]
    rw [hmul]
    refine ⟨continuous_id.mul hp,fun z => z.1*d z + ev1 p z.2,
      (continuous_fst.mul hd).add (hp.comp continuous_snd),?_⟩
    intro x y
    have h : ev1 p x - ev1 p y = (x-y)*d (x,y) := he x y
    linear_combination x*h

lemma bivariate_secant (p : K[X][X]) :
    Continuous (ev2 p) ∧ ∃ a b : Plane × Plane → ℝ, Continuous a ∧ Continuous b ∧
      (∀ s t, ev2 p s - ev2 p t = (s.1-t.1)*a (s,t) + (s.2-t.2)*b (s,t)) ∧
      ∀ z, b (z,z) = ev2 (derivative p) z := by
  induction p using Polynomial.induction_on with
  | C c =>
    obtain ⟨hc,d,hd,he⟩ := univariate_secant c
    have hC : ev2 (C c) = fun z => ev1 c z.1 := by ext; simp [ev2,ev1]
    rw [hC]
    refine ⟨hc.comp continuous_fst,fun w => d (w.1.1,w.2.1),fun _ => 0,
      hd.comp (by fun_prop),continuous_const,?_,?_⟩
    · intro s t
      simpa using he s.1 t.1
    · intro z
      simp [ev2]
  | add p q ih ik =>
    obtain ⟨hp,a,b,ha,hb,he,hb'⟩ := ih
    obtain ⟨hq,c,d,hc,hd,hf,hd'⟩ := ik
    have hadd : ev2 (p+q) = fun z => ev2 p z + ev2 q z := by ext; simp [ev2]
    rw [hadd]
    refine ⟨hp.add hq,fun w => a w + c w,fun w => b w + d w,ha.add hc,hb.add hd,?_,?_⟩
    · intro s t
      linarith [he s t,hf s t]
    · intro z
      dsimp only
      rw [hb',hd']
      simp [ev2]
  | monomial n c ih =>
    let p := C c * X^n
    obtain ⟨hp,a,b,ha,hb,he,hb'⟩ := ih
    rw [pow_succ, ← mul_assoc]
    have hmul : ev2 (p * X) = fun z => z.2 * ev2 p z := by
      ext
      simp [ev2,eval₂_mul,mul_comm]
    rw [hmul]
    refine ⟨continuous_snd.mul hp,fun w => w.1.2*a w,fun w => w.1.2*b w + ev2 p w.2,
      (continuous_snd.comp continuous_fst).mul ha,
      ((continuous_snd.comp continuous_fst).mul hb).add (hp.comp continuous_snd),?_,?_⟩
    · intro s t
      have h : ev2 p s - ev2 p t = (s.1-t.1)*a (s,t) + (s.2-t.2)*b (s,t) := he s t
      linear_combination s.2*h
    · intro z
      dsimp only
      rw [hb']
      change z.2 * ev2 (derivative p) z + ev2 p z = ev2 (derivative (p * X)) z
      conv_rhs => rw [derivative_mul,derivative_X,mul_one]
      unfold ev2
      conv_rhs => rw [eval₂_add,eval₂_mul,eval₂_X,mul_comm]

lemma ae_polynomial (p : K[X][X]) :
    ∀ᵐ x : ℝ, ev2 p (graphPoint x) = 0 → p = 0 := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hz : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hz]
      by_cases hc : p.coeff 0 = 0
      · simp [hc]
      have hm : (p.coeff 0).map (algebraMap K ℝ) ≠ 0 := Polynomial.map_ne_zero hc
      have hfin := (Polynomial.finite_setOfPred_isRoot hm).countable.measure_zero volume
      rw [ae_iff]
      refine measure_mono_null ?_ hfin
      intro x hx
      have h0 : ev2 (C (p.coeff 0)) (graphPoint x) = 0 := by
        by_contra hn
        exact hx (fun h' => (hn h').elim)
      change eval x _ = 0
      rw [eval_map]
      simpa [ev2,graphPoint,aeval_def] using h0
    · have hsmall := ih (derivative p).natDegree (h ▸ natDegree_derivative_lt hz) (derivative p) rfl
      obtain ⟨hf,a,b,ha,hb,hd,hb'⟩ := bivariate_secant p
      filter_upwards [hsmall,ae_avoid_simple hf ha hb hd] with x hx hsimple
      intro h0
      have hd0 := hsimple h0
      rw [hb'] at hd0
      have : CharZero K := ⟨by
        intro m n he
        have hmn := congr_arg (algebraMap K ℝ) he
        simpa using hmn⟩
      exact (hz (Polynomial.derivative_eq_zero.mp (hx hd0))).elim

end

end ExactResults.FHSecants
