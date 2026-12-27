module

public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Linear independence of the original terms and the constant one. -/

@[expose] public section

namespace ExactResults.FHFinite

open Complex Polynomial Finset

noncomputable section

/-- All complex numbers algebraic over the rationals. -/
abbrev Alg := integralClosure ℚ ℂ

def phase : ℂ := exp (2 * I)

theorem phase_transcendental : Transcendental Alg phase := by
  have ha : IsAlgebraic ℤ (2 * I) := by
    have h : IsAlgebraic ℤ (2 : ℂ) := by
      rw [show (2 : ℂ) = 1+1 by norm_num]
      exact (isAlgebraic_one (R := ℤ) (A := ℂ)).add isAlgebraic_one
    exact h.mul (Complex.isIntegral_I ℤ).isAlgebraic
  have hz : Transcendental ℤ phase := Complex.transcendental_exp (by simp) ha
  have hq : Transcendental ℚ phase := by
    intro h
    exact hz ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h)
  exact hq.extendScalars_of_isIntegral Alg

/-- The original terms, with index zero reserved for the constant one. -/
def atom (n : ℕ) : ℂ :=
  if n = 0 then 1 else ((1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2) : ℝ) : ℂ)

def den (n : ℕ) : Alg[X] :=
  if n = 0 then 1 else (n : Alg[X]) ^ 3 * (1 - X ^ n) ^ 2

def lead (n : ℕ) : Alg :=
  if n = 0 then 1 else -4

lemma trig (n : ℕ) :
    (1 - phase ^ n) ^ 2 = -4 * phase ^ n * (Real.sin n : ℂ) ^ 2 := by
  have hp : phase ^ n = exp ((n : ℂ) * I) ^ 2 := by
    unfold phase
    rw [← Complex.exp_natCast_mul, sq, ← Complex.exp_add]
    congr 1
    ring
  rw [hp, ofReal_sin, ofReal_natCast, Complex.sin, neg_mul (n : ℂ) I, Complex.exp_neg]
  have he := Complex.exp_ne_zero ((n : ℂ) * I)
  rw [div_pow, mul_pow, Complex.I_sq]
  field_simp
  ring

lemma den_zero (n : ℕ) : aeval (0 : ℂ) (den n) ≠ 0 := by
  by_cases hn : n = 0
  · simp [hn, den]
  · simp [den, hn, zero_pow, Nat.cast_ne_zero.mpr hn]

lemma atom_mul_den (n : ℕ) :
    atom n * aeval phase (den n) = (lead n : ℂ) * phase ^ n := by
  by_cases hn : n = 0
  · simp [den, atom, lead, hn]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hz : phase ^ n ≠ 1 := fun h =>
    phase_transcendental.pow (Nat.pos_of_ne_zero hn) (h ▸ isAlgebraic_one)
  have hs : (Real.sin n : ℂ) ≠ 0 := by
    intro e
    have h := trig n
    rw [e, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
    exact pow_ne_zero 2 (sub_ne_zero.mpr hz.symm) h
  simp only [atom, den, lead, ite_eq_right hn, map_mul, map_pow, map_natCast, map_sub, map_one, aeval_X,
    ofReal_div, ofReal_one, ofReal_mul, ofReal_pow, ofReal_natCast, trig]
  have hL : ((-4 : Alg) : ℂ) = -4 := by
    change algebraMap Alg ℂ (-4) = _
    rw [map_neg, map_ofNat]
  rw [hL]
  field_simp

/-- A finite complex relation with algebraic coefficients forces all of them
to vanish. After clearing denominators we isolate the least power at zero. -/
theorem atom_linearIndependent : LinearIndependent Alg atom := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s g hg i hi
  by_contra gi
  let t := s.filter fun n => g n ≠ 0
  have ht : t.Nonempty := ⟨i, mem_filter.mpr ⟨hi, gi⟩⟩
  let m := t.min' ht
  have hm : m ∈ t := t.min'_mem ht
  have hmin : ∀ j ∈ t, m ≤ j := fun j hj => t.min'_le j hj
  have hsum : ∑ j ∈ t, g j • atom j = 0 := by
    refine Eq.trans (Finset.sum_filter_of_ne ?_) hg
    intro j _ hj e
    apply hj
    rw [e, zero_smul]
  let p : Alg[X] := ∑ j ∈ t, C (g j) * C (lead j) * X ^ (j - m) *
                                  ∏ k ∈ t.erase j, den k
  have ev (z : ℂ) : aeval z p =
      ∑ j ∈ t, (g j : ℂ) * (lead j : ℂ) * z ^ (j - m) *
                   ∏ k ∈ t.erase j, aeval z (den k) := by
    simp only [p, map_sum, map_mul, aeval_C, map_pow, aeval_X, map_prod]
    rfl
  have hvan : aeval phase p = 0 := by
    apply (mul_eq_zero.mp (show phase ^ m * aeval phase p = 0 from ?_)).resolve_left
      (pow_ne_zero _ phase_transcendental.ne_zero)
    rw [ev, Finset.mul_sum]
    calc
      _ = ∑ j ∈ t, (g j • atom j) * ∏ k ∈ t, aeval phase (den k) := by
        refine sum_congr rfl ?_
        intro j hj
        rw [← t.mul_prod_erase (fun k => aeval phase (den k)) hj,
            Algebra.smul_def]
        change _ = (g j : ℂ) * atom j * _
        rw [mul_assoc (g j : ℂ) (atom j), ← mul_assoc (atom j), atom_mul_den]
        have he : phase ^ m * phase ^ (j-m) = phase ^ j := by
          rw [← pow_add, Nat.add_sub_of_le (hmin j hj)]
        rw [← he]
        ring
      _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]
  have hp : p = 0 := transcendental_iff.mp phase_transcendental p hvan
  have h0 : aeval (0 : ℂ) p = 0 := by rw [hp, map_zero]
  rw [ev, Finset.sum_eq_single_of_mem m hm] at h0
  · have hgm : (g m : ℂ) ≠ 0 := fun h =>
      (mem_filter.mp hm).2 (Subtype.ext h)
    have hl : (lead m : ℂ) ≠ 0 := by
      by_cases e : m = 0 <;> norm_num [lead, e]
    rw [Nat.sub_self, pow_zero, mul_one] at h0
    exact mul_ne_zero (mul_ne_zero hgm hl)
      (prod_ne_zero_iff.mpr (fun j _ => den_zero j)) h0
  · intro j hj hn
    have hpos : j - m ≠ 0 := (Nat.sub_pos_of_lt (lt_of_le_of_ne (hmin j hj) hn.symm)).ne'
    simp only [zero_pow hpos, mul_zero, zero_mul]

/-- Every nonempty finite subsum of the original series is transcendental. -/
theorem subsum_transcendental (s : Finset ℕ) (hs : s.Nonempty) (hs0 : 0 ∉ s) :
    Transcendental ℚ (∑ n ∈ s, atom n) := by
  classical
  intro h
  let a : Alg := ⟨_, h.isIntegral⟩
  let g : ℕ → Alg := fun n => if n = 0 then -a else 1
  have hzero : ∑ n ∈ insert 0 s, g n • atom n = 0 := by
    rw [Finset.sum_insert hs0]
    have hsum : ∑ n ∈ s, g n • atom n = ∑ n ∈ s, atom n := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hne : n ≠ 0 := fun e => hs0 (e ▸ hn)
      simp [g, hne]
    rw [hsum, show g 0 = -a by simp [g], show atom 0 = 1 by simp [atom],
      neg_smul, Algebra.smul_def, mul_one]
    exact neg_add_cancel _
  obtain ⟨i, hi⟩ := hs
  have hi0 : i ≠ 0 := fun e => hs0 (e ▸ hi)
  have he := linearIndependent_iff'.mp atom_linearIndependent _ _ hzero i
    (Finset.mem_insert_of_mem hi)
  simp [g, hi0] at he

end

end ExactResults.FHFinite
