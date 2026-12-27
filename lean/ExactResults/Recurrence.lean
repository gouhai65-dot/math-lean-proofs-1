module

public import ExactResults.Resonance

/-!
# Two zeros at an arbitrary integer power

A weighted triangle with a given first side has only two orientations.
For a unit shift s the phases therefore lie in one of two root fibres.
The exponent is allowed to be any positive integer.
-/

@[expose] public section

namespace ExactResults.Recurrence

open Complex ComplexConjugate ExactResults.Resonance

variable {z v s w : ℂ} {r u : ℝ} {N : ℕ}

lemma rotations (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (he : z.re = w.re) :
    w = z ∨ w = conj z := by
  have ht := Complex.sq_norm z
  have hf := Complex.sq_norm w
  rw [hz, Complex.normSq_apply, he] at ht
  rw [hw, Complex.normSq_apply] at hf
  have e : (w.im - z.im)*(w.im + z.im) = 0 := by linarith
  rcases mul_eq_zero.mp e with he' | he'
  · exact Or.inl (Complex.ext he.symm (sub_eq_zero.mp he'))
  · exact Or.inr (Complex.ext he.symm (by rw [Complex.conj_im]; linarith))

lemma lower_fibre (hN : 0 < N) (hv : ‖v‖ = 1) :
    v^N = s*v ↔ v^(N-1) = s := by
  have hn : v ≠ 0 := by intro hf; simp [hf] at hv
  have hn' : v^(N-1)*v = v^N := by rw [← pow_succ, Nat.sub_add_cancel hN]
  constructor
  · exact fun e => mul_right_cancel₀ hn (hn'.trans e)
  · intro h
    rw [← hn', h]

lemma upper_fibre (hv : ‖v‖ = 1) :
    v^N = s*conj v ↔ v^(N+1) = s := by
  have hn : v ≠ 0 := by intro hf; simp [hf] at hv
  have h : s*conj v*v = s := by rw [mul_assoc, mul_comm (conj v), unit_conj hv, mul_one]
  rw [pow_succ]
  constructor
  · intro he
    rw [he, h]
  · intro he
    exact mul_right_cancel₀ hn (he.trans h.symm)

/-- Assuming an initial cancellation, the second one is equivalent to
membership in one of two simultaneous fibres, for any unit multiplier. -/
theorem two_fibres (hN : 0 < N) (hr : 0 < r) (hu : 0 < u) (hs : ‖s‖ = 1)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (h : 1 + (r : ℂ) * z + (u : ℂ) * v = 0) :
    s * (1 + (r : ℂ) * z^N) + (u : ℂ) * v^N = 0 ↔
      (z^(N-1) = 1 ∧ v^(N-1) = s) ∨ (z^(N+1) = 1 ∧ v^(N+1) = s) := by
  rw [← lower_fibre hN hz, ← lower_fibre hN hv, ← upper_fibre hz, ← upper_fibre hv,
    one_mul, one_mul]
  have f := congrArg (starRingEnd ℂ) h
  simp only [map_add, map_mul, map_one, Complex.conj_ofReal, map_zero] at f
  constructor
  · intro k
    have e := congrArg (fun t : ℂ => ‖t‖) (eq_neg_of_add_eq_zero_left h)
    have g := congrArg (fun t : ℂ => ‖t‖) (eq_neg_of_add_eq_zero_left k)
    simp only [norm_neg, norm_mul, hv, norm_pow, one_pow, mul_one, hs, one_mul] at e g
    have hz' : ‖z^N‖ = 1 := by rw [norm_pow, hz, one_pow]
    have he := weighted_norm hz r
    have hf := weighted_norm hz' r
    rw [e] at he
    rw [g] at hf
    have r0 : z.re = (z^N).re := by
      apply mul_left_cancel₀ hr.ne'
      linarith
    rcases rotations hz hz' r0 with he' | he'
    · refine Or.inl ⟨he', ?_⟩
      rw [he'] at k
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hu.ne')
      linear_combination k - s*h
    · refine Or.inr ⟨he', ?_⟩
      rw [he'] at k
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hu.ne')
      linear_combination k - s*f
  · rintro (⟨hz',hv'⟩|⟨hz',hv'⟩) <;> rw [hz',hv']
    · linear_combination s*h
    · linear_combination s*f

end ExactResults.Recurrence
