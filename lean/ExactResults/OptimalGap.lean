module

public import ExactResults.Sector
public import Mathlib.Tactic.FunProp

/-!
# Optimal normalized threshold

The positive lower bound is uniform in the three directions, in the
closed right half-circle of multipliers and on a closed simplex of
weights, including its faces. The power is fixed.
-/

@[expose] public section

namespace ExactResults.OptimalGap

open Complex ComplexConjugate Metric ExactResults.Resonance ExactResults.Sector
open scoped Real

variable {a b d R : ℝ} {z v s : ℂ} {N : ℕ}

lemma one_le_peak (hN : Even N) (hn : 0 < N) : 1 ≤ peak N := by
  obtain ⟨L,_,hL,ho,hp⟩ := winning_order hN hn
  have hl : 0 < L := by omega
  have ht := (angle_bounds hl).1
  have he := angle_mul hl
  have hl' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  rw [← hp, threshold, le_div_iff₀ (sin_pos hl), one_mul, factor]
  split
  · rw [← Real.cos_pi_div_two_sub]
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨by linarith, by nlinarith [Real.pi_pos]⟩
    · exact ⟨by nlinarith, by linarith [Real.pi_pos]⟩
    · nlinarith
  · exact Real.sin_le_one _

lemma no_zero (hN : Even N) (hn : 0 < N) (hR : peak N < R) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (he : a+b+d = 1) (hr : R*a ≤ b)
    (hs : ‖s‖ = 1) (hp : 0 ≤ s.re) (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (h : (a : ℂ) + (b : ℂ)*z + (d : ℂ)*v = 0) :
    s*((a : ℂ) + (b : ℂ)*z^N) + (d : ℂ)*v^N ≠ 0 := by
  intro k
  have hb' : 0 < b := by
    rcases hb.eq_or_lt with hf | hf
    · rw [← hf] at hr
      have hR' : 0 < R := lt_trans (zero_lt_one.trans_le (one_le_peak hN hn)) hR
      have ha' : a ≤ 0 := nonpos_of_mul_nonpos_right hr hR'
      have hf' := Turning.mass_bound ha hb hd hz hv
      rw [h, norm_zero] at hf'
      linarith
    · exact hf
  have ha' : 0 < a := by
    have f := Turning.phase_bound hN hn ha hb hd hz hv hs hp
    rw [h,k,norm_zero,max_self,zero_add] at f
    apply lt_of_lt_of_le _ f
    have hi := sin_pos (L := N+1) (by omega)
    simpa only [angle, Nat.cast_add, Nat.cast_one] using mul_pos hb' hi
  have hd' : 0 < d := by
    rcases hd.eq_or_lt with hf | hf
    · rw [← hf, Complex.ofReal_zero, zero_mul, add_zero] at h
      have hz' := congrArg (fun x : ℂ => ‖x‖) (eq_neg_of_add_eq_zero_left h)
      simp only [norm_neg, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hb, abs_of_pos ha'] at hz'
      nlinarith [one_le_peak hN hn]
    · exact hf
  have e := (sharp_peak hN hn).1 (b/a) (d/a) z v s (div_pos hb' ha') (div_pos hd' ha')
    hz hv hs hp (by push_cast; field_simp; linear_combination h)
    (by push_cast; field_simp; linear_combination k)
  exact hR.not_ge (le_trans ((le_div_iff₀ ha').mpr hr) e)

theorem positive_gap (hN : Even N) (hn : 0 < N) (hR : peak N < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b d : ℝ) (z v c : ℂ),
      0 ≤ a → 0 ≤ b → 0 ≤ d → a + b + d = 1 → R*a ≤ b →
      ‖c‖ = 1 → 0 ≤ c.re → ‖z‖ = 1 → ‖v‖ = 1 →
      δ ≤ ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖ ∨
      δ ≤ ‖c*((a : ℂ) + (b : ℂ)*z^N) + (d : ℂ)*v^N‖ := by
  let box : Set (ℝ × ℝ × ℝ × ℂ × ℂ × ℂ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ
    sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 ×ˢ (sphere (0 : ℂ) 1 ∩ {x : ℂ | 0 ≤ x.re})
  have cb : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_sphere _ _).prod
    ((isCompact_sphere _ _).prod ((isCompact_sphere _ _).inter_right
      (isClosed_le continuous_const Complex.continuous_re))))))
  let K : Set (ℝ × ℝ × ℝ × ℂ × ℂ × ℂ) := (box ∩ {t | t.1 + t.2.1 + t.2.2.1 = 1}) ∩ {t | R*t.1 ≤ t.2.1}
  have ck : IsCompact K := by
    apply IsCompact.inter_right
    · apply cb.inter_right
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have hk : K.Nonempty := by
    refine ⟨(0,0,1,1,1,1), ?_⟩
    simp [K, box, Set.mem_prod, Set.mem_Icc]
  let f : (ℝ × ℝ × ℝ × ℂ × ℂ × ℂ) → ℝ := fun t =>
    max ‖(t.1 : ℂ) + (t.2.1 : ℂ)*t.2.2.2.1 + (t.2.2.1 : ℂ)*t.2.2.2.2.1‖
      ‖t.2.2.2.2.2*((t.1 : ℂ) + (t.2.1 : ℂ)*t.2.2.2.1^N)
        + (t.2.2.1 : ℂ)*t.2.2.2.2.1^N‖
  have fc : Continuous f := by unfold f; fun_prop
  obtain ⟨⟨a,b,d,z,v,c⟩,hp,hm⟩ := ck.exists_isMinOn hk fc.continuousOn
  refine ⟨f (a,b,d,z,v,c), ?_, ?_⟩
  · rcases hp with ⟨⟨⟨ha,hb,hd,hz,hv,hc⟩,he⟩,hr⟩
    change c ∈ sphere (0 : ℂ) 1 ∩ {x : ℂ | 0 ≤ x.re} at hc
    have he' : a + b + d = 1 := he
    have hr' : R*a ≤ b := hr
    change z ∈ sphere (0 : ℂ) 1 at hz
    change v ∈ sphere (0 : ℂ) 1 at hv
    rw [mem_sphere_zero_iff_norm] at hz hv
    dsimp only [f]
    rw [lt_max_iff, norm_pos_iff, norm_pos_iff]
    exact or_iff_not_imp_left.mpr fun h =>
      no_zero hN hn hR ha.1 hb.1 hd.1 he' hr' (mem_sphere_zero_iff_norm.mp hc.1) hc.2 hz hv (not_not.mp h)
  · intro a' b' d' z' v' c' ha hb hd he hr hc hc' hz hv
    apply le_max_iff.mp
    apply hm (a := (a',b',d',z',v',c'))
    exact ⟨⟨⟨⟨ha,by dsimp; linarith⟩,⟨hb,by dsimp; linarith⟩,
      ⟨hd,by dsimp; linarith⟩,mem_sphere_zero_iff_norm.mpr hz,
      mem_sphere_zero_iff_norm.mpr hv,⟨mem_sphere_zero_iff_norm.mpr hc, hc'⟩⟩, he⟩, hr⟩

/-- The strict threshold is necessary and sufficient, even at equality
and with vanishing weights allowed. -/
theorem gap_iff (hN : Even N) (hn : 0 < N) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ (a b d : ℝ) (z v c : ℂ),
      0 ≤ a → 0 ≤ b → 0 ≤ d → a+b+d = 1 → R*a ≤ b →
      ‖c‖ = 1 → 0 ≤ c.re → ‖z‖ = 1 → ‖v‖ = 1 →
      δ ≤ ‖(a : ℂ) + (b : ℂ)*z + (d : ℂ)*v‖ ∨
      δ ≤ ‖c*((a : ℂ) + (b : ℂ)*z^N) + (d : ℂ)*v^N‖) ↔ peak N < R := by
  refine ⟨?_, positive_gap hN hn⟩
  rintro ⟨δ,hδ,f⟩
  by_contra! hR
  obtain ⟨_,hr,u,z,v,hu,hz,hv,h,k⟩ := sharp_peak hN hn
  let t := 1 / (1 + peak N + u)
  have ht : 0 < t := by unfold t; positivity
  have e : t + peak N*t + u*t = 1 := by
    have he : 0 < 1 + peak N + u := by positivity
    unfold t
    field_simp
  have hf := f t (peak N*t) (u*t) z v I ht.le (by positivity) (by positivity)
    e (mul_le_mul_of_nonneg_right hR ht.le) norm_I (by simp) hz hv
  push_cast at hf
  have h₁ : (t : ℂ) + (peak N : ℂ)*t*z + (u : ℂ)*t*v = 0 := by
    linear_combination (t : ℂ)*h
  have h₂ : I*((t : ℂ) + (peak N : ℂ)*t*z^N) + (u : ℂ)*t*v^N = 0 := by
    linear_combination (t : ℂ)*k
  rw [h₁,h₂,norm_zero,or_self] at hf
  exact hδ.not_ge hf

lemma shifted_powers {c : ℂ} {m : ℕ} (hc : Shift c) (hm : Odd m) :
    ‖c^m‖ = 1 ∧ 0 ≤ (c^m).re := by
  refine ⟨by rw [norm_pow, shift_norm hc, one_pow], ?_⟩
  have h₁ : I^m = I ∨ I^m = -I := by
    by_cases h : m%4 = 1
    · exact Or.inl (I_residue h)
    · exact Or.inr (residue_three hm h)
  rcases hc with rfl | rfl | rfl
  · simp
  · rcases h₁ with h | h <;> simp [h]
  · rcases h₁ with h | h <;> simp [hm.neg_pow, h]

lemma quarter_preimage {m : ℕ} (hm : Odd m) :
    ∃ c : ℂ, Shift c ∧ c^m = I := by
  by_cases h : m%4 = 1
  · exact ⟨I, Or.inr (Or.inl rfl), I_residue h⟩
  · exact ⟨-I, Or.inr (Or.inr rfl), by rw [hm.neg_pow, residue_three hm h, neg_neg]⟩

/-- Specialization to a gap of m doublings and the original three
choices of relative phase. The multiplier clears the denominator. -/
theorem dyadic_peak {m : ℕ} (hm : 0 < m) :
    (∀ (r u : ℝ) (z v c : ℂ), 0 < r → 0 < u → ‖z‖ = 1 → ‖v‖ = 1 →
        Shift c → 1 + (r : ℂ)*z + (u : ℂ)*v = 0 →
        c^(2^m-1 : ℕ)*(1 + (r : ℂ)*z^(2^m : ℕ)) + (u : ℂ)*v^(2^m : ℕ) = 0 →
        r ≤ peak (2^m)) ∧
    0 < peak (2^m) ∧ ∃ (u : ℝ) (z v c : ℂ), 0 < u ∧ ‖z‖ = 1 ∧ ‖v‖ = 1 ∧
      Shift c ∧ 1 + (peak (2^m) : ℂ)*z + (u : ℂ)*v = 0 ∧
      c^(2^m-1 : ℕ)*(1 + (peak (2^m) : ℂ)*z^(2^m : ℕ)) + (u : ℂ)*v^(2^m : ℕ) = 0 := by
  have hN : Even (2^m : ℕ) := even_two.pow_of_ne_zero hm.ne'
  have hn : (0 : ℕ) < 2^m := by positivity
  have ho := (odd_neighbours hN hn).1
  obtain ⟨f,hr,u,z,v,hu,hz,hv,h,k⟩ := sharp_peak hN hn
  obtain ⟨c,hc,he⟩ := quarter_preimage ho
  refine ⟨?_,hr,u,z,v,c,hu,hz,hv,hc,h,by rwa [he]⟩
  intro r u z v c hr hu hz hv hc
  exact f r u z v _ hr hu hz hv (shifted_powers hc ho).1 (shifted_powers hc ho).2

end ExactResults.OptimalGap
