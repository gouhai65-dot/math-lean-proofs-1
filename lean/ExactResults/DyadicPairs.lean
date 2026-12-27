module

public import ExactResults.Trinomial

/-!
# Sampling at two arbitrary dyadic times

For a unit phase c, the direction c (conj c · v)^(2^k) equals
c^(1-2^k) v^(2^k). The lift back to time zero is explicit and independent
for the two starting directions. No density argument is needed.
-/

@[expose] public section

namespace ExactResults.DyadicPairs

open ComplexConjugate PhaseResidues RotationFrame Balance PhaseChoice SharpGap
open Resonance OptimalGap

variable {k m : ℕ} {z v c : ℂ} {a b d : ℝ}

noncomputable def direction (k : ℕ) (c v : ℂ) := c * (conj c * v)^(2^k : ℕ)

noncomputable def observation (k : ℕ) (c : ℂ) (a b d : ℝ) (z v : ℂ) :=
  (a : ℂ) + b*z^(2^k : ℕ) + d*direction k c v

lemma dir_norm (k : ℕ) (hc : Shift c) (hv : ‖v‖ = 1) : ‖direction k c v‖ = 1 := by
  simp [direction, norm_pow, shift_norm hc, hv]

lemma dir_add (k m : ℕ) (c v : ℂ) :
    direction k c v ^ (2^m : ℕ) = c^(2^m-1 : ℕ) * direction (k+m) c v := by
  unfold direction
  rw [mul_pow, ← pow_mul, ← pow_add, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 0 < (2^m:ℕ) by positivity)]

lemma obs_add (k m : ℕ) (c : ℂ) (a b d : ℝ) (z v : ℂ) :
    c^(2^m-1 : ℕ) * observation (k+m) c a b d z v =
      c^(2^m-1 : ℕ) * (a + (b:ℂ)*(z^(2^k : ℕ))^(2^m : ℕ)) +
        (d:ℂ)*(direction k c v)^(2^m : ℕ) := by
  unfold observation
  rw [dir_add, ← pow_mul, ← pow_add]
  ring

lemma sample_score (hc : Shift c) (a b d : ℝ) (k m : ℕ) (z v : ℂ) :
    max ‖observation k c a b d z v‖ ‖observation (k+m) c a b d z v‖ =
      score (2^m) a b d (z^(2^k : ℕ)) (direction k c v) (c^(2^m-1 : ℕ)) := by
  unfold score
  rw [← obs_add,norm_mul (c^(2^m-1 : ℕ)),norm_pow,shift_norm hc,one_pow,one_mul]
  rfl

lemma lift_unit (k : ℕ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w^(2^k : ℕ) = z := by
  let n : ℕ := 2^k
  have hn : (n:ℝ) ≠ 0 := by unfold n; positivity
  exact ⟨cis (z.arg/n),cis_norm _,by
    rw [← cis_mul,show (↑(2^k:ℕ):ℝ)*(z.arg/n) = z.arg from mul_div_cancel₀ _ hn,cis_arg hz]⟩

lemma lift_last (k : ℕ) (hc : Shift c) (hv : ‖v‖ = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ direction k c w = v := by
  have hn := shift_norm hc
  obtain ⟨y,hy,h⟩ := lift_unit k (show ‖conj c * v‖ = 1 by simp [hn,hv])
  refine ⟨c*y,by simp [hn,hy],?_⟩
  unfold direction
  rw [← mul_assoc (conj c), mul_comm (conj c), unit_conj hn, one_mul,h,← mul_assoc,unit_conj hn,one_mul]

lemma units_at (k : ℕ) (hz : ‖z‖ = 1) : ‖z^(2^k : ℕ)‖ = 1 := by rw [norm_pow,hz,one_pow]

lemma reduce_weights (ha : 0 < a) (hx : observation k c a b d z v = 0) :
    1 + ((b/a : ℝ):ℂ)*z^(2^k : ℕ) + ((d/a : ℝ):ℂ)*direction k c v = 0 := by
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold observation at hx
  push_cast
  field_simp
  linear_combination hx

lemma reduced_second (ha : 0 < a) (hx : observation (k+m) c a b d z v = 0) :
    c^(2^m-1 : ℕ)*(1 + ((b/a : ℝ):ℂ)*(z^(2^k : ℕ))^(2^m : ℕ)) +
      ((d/a : ℝ):ℂ)*(direction k c v)^(2^m : ℕ) = 0 := by
  have f := reduce_weights ha hx
  rw [dir_add,← pow_mul,← pow_add]
  linear_combination c^(2^m-1 : ℕ) * f

theorem maximum_ratio (k : ℕ) (hm : 0 < m) :
    IsGreatest {r : ℝ | ∃ (a b d : ℝ) (z v c : ℂ), 0 < a ∧ 0 < b ∧ 0 < d ∧
      ‖z‖ = 1 ∧ ‖v‖ = 1 ∧ Shift c ∧ observation k c a b d z v = 0 ∧
      observation (k+m) c a b d z v = 0 ∧ r = b/a} (cutoff (2^m)) := by
  have hN : Even (2^m : ℕ) := even_two.pow_of_ne_zero hm.ne'
  rw [← peak_eq hN (by positivity)]
  obtain ⟨f,hr,u,w,y,c,hu,hw,hy,hc,h₁,h₂⟩ := dyadic_peak hm
  constructor
  · obtain ⟨z,hz,ez⟩ := lift_unit k hw
    obtain ⟨v,hv,ev⟩ := lift_last k hc hy
    refine ⟨1,Sector.peak (2^m),u,z,v,c,one_pos,hr,hu,hz,hv,hc,?_,?_,by simp⟩
    · rwa [observation,ez,ev,Complex.ofReal_one]
    · have hh : c^(2^m-1 : ℕ) ≠ 0 := by
        have hh := (shifted_powers hc (Sector.odd_neighbours hN (by positivity)).1).1
        intro e
        simp [e] at hh
      apply mul_left_cancel₀ hh
      rw [obs_add,mul_zero,Complex.ofReal_one,ez,ev]
      exact h₂
  · rintro _ ⟨a,b,d,z,v,i,ha,hb,hd,hz,hv,hi,h₃,h₄,rfl⟩
    exact f _ _ _ _ i (div_pos hb ha) (div_pos hd ha) (units_at k hz) (dir_norm k hi hv)
      hi (reduce_weights ha h₃) (reduced_second ha h₄)

theorem minimum_pair (k : ℕ) (hm : 0 < m) (r : ℝ) :
    IsLeast {t : ℝ | ∃ (a b d : ℝ) (z v c : ℂ), 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧
      a+b+d = 1 ∧ r*a ≤ b ∧ ‖z‖ = 1 ∧ ‖v‖ = 1 ∧ Shift c ∧
      t = max ‖observation k c a b d z v‖ ‖observation (k+m) c a b d z v‖}
      (minimum (2^m) r) := by
  have hN : Even (2^m : ℕ) := even_two.pow_of_ne_zero hm.ne'
  have hn : 0 < (2^m : ℕ) := by positivity
  have ho := (Sector.odd_neighbours hN hn).1
  constructor
  · let t := max r (cutoff (2^m))
    have ht : cutoff (2^m) ≤ t := le_max_right _ _
    have hr : r ≤ t := le_max_left _ _
    obtain ⟨a,d,w,y,ha,hb,hd,he,_,hw,hy,_,hh⟩ :=
      witness hN hn ht (g := γ (2^m)) (Or.inl rfl)
    obtain ⟨c,hc,ec⟩ := quarter_preimage ho
    obtain ⟨z,hz,ez⟩ := lift_unit k hw
    obtain ⟨v,hv,ev⟩ := lift_last k hc hy
    refine ⟨a,t*a,d,z,v,c,ha.le,hb.le,hd.le,he,mul_le_mul_of_nonneg_right hr ha.le,
      hz,hv,hc,?_⟩
    rw [sample_score hc,ez,ev,ec,hh]
    rcases le_total (cutoff (2^m)) r with h | h
    · rw [upper_formula h, show t = r by exact max_eq_left h]
    · rw [show t = cutoff (2^m) by exact max_eq_right h, at_threshold]
      simp [minimum,h]
  · rintro _ ⟨a,b,d,z,v,c,ha,hb,hd,he,hr,hz,hv,hc,rfl⟩
    obtain ⟨hnc,hsc⟩ := shifted_powers hc ho
    rw [sample_score hc]
    exact (exact_minimum hN hn r).2
      ⟨a,b,d,z^(2^k:ℕ),direction k c v,c^(2^m-1:ℕ),ha,hb,hd,he,hr,units_at k hz,
        dir_norm k hc hv,hnc,hsc,rfl⟩

end ExactResults.DyadicPairs
