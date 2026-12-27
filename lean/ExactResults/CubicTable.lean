module

public import ExactResults.DyadicPairs

/-!
# Three consecutive samples

With a unit first weight there are exactly three ordered rows up to
simultaneous conjugation. The last column gives the modulus of the third
sample. In the first row every observation vanishes.
-/

@[expose] public section

namespace ExactResults.CubicTable

open Real ComplexConjugate PhaseResidues Resonance DyadicPairs

variable {r u : ℝ} {z v c : ℂ}

noncomputable def omega3 : ℂ := (-1 + (√3 : ℝ)*Complex.I)/2
noncomputable def last3 : ℂ := -((√3 : ℝ) + Complex.I)/2

def Rows (r u : ℝ) (v c : ℂ) : Prop :=
  (r = 1 ∧ u = 1 ∧ v = omega3^2 ∧ c = 1) ∨
  (r = 2 ∧ u = √3 ∧ v = -Complex.I ∧ c = Complex.I) ∨
  (r = 1/2 ∧ u = √3/2 ∧ v = last3 ∧ c = -Complex.I)

def Cancels (r u : ℝ) (z v c : ℂ) : Prop :=
  1 + (r:ℂ)*z + (u:ℂ)*v = 0 ∧ c*(1 + (r:ℂ)*z^2) + (u:ℂ)*v^2 = 0

lemma sq_three : ((√3 : ℝ):ℂ)^2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma omega_formula : omega3 = cis (2*π/3) := by
  rw [show 2*π/3 = π - π/3 by ring]
  unfold omega3
  apply Complex.ext
  · rw [cis_re, cos_pi_sub,cos_pi_div_three]
    norm_num [Complex.div_ofNat_re]
  · rw [cis_im,sin_pi_sub,show π/3 = π/2-π/6 by ring,
      sin_pi_div_two_sub,cos_pi_div_six]
    norm_num [Complex.div_ofNat_im]

lemma omega_coordinates : omega3.re = -1/2 ∧ omega3.im = √3/2 := by
  rw [omega_formula,show 2*π/3 = π - π/3 by ring,cis_re,cis_im,cos_pi_sub,cos_pi_div_three,
    sin_pi_sub,show π/3 = π/2-π/6 by ring,sin_pi_div_two_sub,cos_pi_div_six]
  exact ⟨by ring,rfl⟩

lemma omega_root : omega3^2 + omega3 + 1 = 0 := by
  unfold omega3
  linear_combination Complex.I^2/4 * sq_three + 3/4 * Complex.I_sq

lemma omega_cube : omega3^3 = 1 := by
  linear_combination (omega3-1)*omega_root

lemma last_cube : last3^3 = -Complex.I := by
  unfold last3
  linear_combination -(((√3:ℝ):ℂ)+3*Complex.I)/8 * sq_three -
    (3*((√3:ℝ):ℂ)+Complex.I)/8 * Complex.I_sq

lemma first_low : 1 + ((1/2:ℝ):ℂ)*omega3 + ((√3/2:ℝ):ℂ)*last3 = 0 := by
  unfold omega3 last3
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  linear_combination -1/4 * sq_three

lemma first_high : 1 + ((2:ℝ):ℂ)*omega3 + ((√3:ℝ):ℂ)*(-Complex.I) = 0 := by
  unfold omega3
  push_cast
  ring

lemma normalize_root (hr : 0 < r) (hu : 0 < u) (hc : Shift c)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) (h : Cancels r u z v c) :
    z = omega3 ∨ conj z = omega3 := by
  obtain ⟨he,_,_⟩ := (coordinate_cases hz (real_coordinate hr hc hz hv h.1 h.2)).resolve_left
    (distinct_units hr hu hc hv h.1 h.2)
  have hsq : z.im^2 = (√3/2)^2 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    nlinarith [Sector.unit_part hz]
  obtain ⟨hre,him⟩ := omega_coordinates
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with f | f
  · left
    exact Complex.ext (by linarith) (by linarith)
  · right
    exact Complex.ext (by rw [Complex.conj_re];linarith) (by rw [Complex.conj_im];linarith)

lemma rows_of_cancel (hr : 0 < r) (hu : 0 < u) (hc : Shift c)
    (hv : ‖v‖ = 1) (h : Cancels r u omega3 v c) : Rows r u v c := by
  have hz : ‖omega3‖ = 1 := by rw [omega_formula,cis_norm]
  have e := (next_iff hr hu hc hz hv h.1).mp h.2
  have hu' := third_length hz hv h.1
  rw [omega_coordinates.1] at hu'
  have eq : ∀ y : ℂ, 1 + (r:ℂ)*omega3 + (u:ℂ)*y = 0 → v = y := by
    intro y hy
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hu.ne')
    linear_combination h.1 - hy
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_pos_of_pos (show (0:ℝ) < 3 by norm_num)
  rcases ratio_cases hr hu hc hz hv h.1 h.2 with ⟨h₁,h₂⟩ | ⟨_,h₃|h₃⟩
  · have h₄ : u = 1 := by nlinarith
    exact Or.inl ⟨h₂,h₄,eq _ (by rw [h₂,h₄,Complex.ofReal_one];linear_combination omega_root),h₁⟩
  · have h₄ : u = √3/2 := by nlinarith
    have hr' : r = 1/2 := by linarith
    have h₅ := eq _ (by rw [hr',h₄];exact first_low : 1+(r:ℂ)*omega3+(u:ℂ)*last3=0)
    exact Or.inr (Or.inr ⟨hr',h₄,h₅,e.2.symm.trans (by rw [h₅,last_cube])⟩)
  · have h₄ : u = √3 := by nlinarith
    have h₅ := eq (-Complex.I) (by rw [h₃,h₄]; exact first_high)
    refine Or.inr (Or.inl ⟨h₃,h₄,h₅,e.2.symm.trans ?_⟩)
    rw [h₅, pow_succ, neg_sq,Complex.I_sq]
    ring

lemma row_equations (h : Rows r u v c) :
    1 + (r:ℂ)*omega3 + (u:ℂ)*v = 0 ∧ v^3 = c := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · refine ⟨by rw [Complex.ofReal_one]; linear_combination omega_root,?_⟩
    rw [← pow_mul, mul_comm (2:ℕ) 3,pow_mul,omega_cube,one_pow]
  · refine ⟨first_high,?_⟩
    rw [pow_succ,neg_sq,Complex.I_sq]
    ring
  · exact ⟨first_low,last_cube⟩

/-- In particular every row actually gives unit directions and a legal shift. -/
lemma rows_suffice (h : Rows r u v c) :
    0 < r ∧ 0 < u ∧ ‖omega3‖ = 1 ∧ ‖v‖ = 1 ∧ Shift c ∧ Cancels r u omega3 v c := by
  have hz : ‖omega3‖ = 1 := by rw [omega_formula,cis_norm]
  have hh : 0 < r ∧ 0 < u ∧ Shift c := by
    rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨one_pos,one_pos,Or.inl rfl⟩
    · exact ⟨by norm_num,by positivity,Or.inr (Or.inl rfl)⟩
    · exact ⟨by norm_num,by positivity,Or.inr (Or.inr rfl)⟩
  obtain ⟨hr,hu,hc⟩ := hh
  obtain ⟨he,hf⟩ := row_equations h
  have hv : ‖v‖ = 1 := by
    have hi := shift_norm hc
    rw [← hf,norm_pow] at hi
    exact (Odd.pow_injective (show Odd (3:ℕ) by decide)) (by simpa only [one_pow] using hi)
  exact ⟨hr,hu,hz,hv,hc,he,(next_iff hr hu hc hz hv he).mpr ⟨omega_root,hf⟩⟩

lemma reflect (h : Cancels r u z v c) : Cancels r u (conj z) (conj v) (conj c) := by
  constructor
  · simpa using congrArg (fun w => conj w) h.1
  · simpa using congrArg (fun w => conj w) h.2

lemma reflect_shift (hc : Shift c) : Shift (conj c) := by
  rcases hc with rfl|rfl|rfl <;> simp [Shift]

lemma first_pair (hc : Shift c) :
    observation 0 c 1 r u z v = 0 ∧ observation 1 c 1 r u z v = 0 ↔ Cancels r u z v c := by
  have h := obs_add 0 1 c 1 r u z v
  have he : direction 0 c v = v := by
    unfold direction
    rw [pow_zero,pow_one,← mul_assoc,unit_conj (shift_norm hc),one_mul]
  norm_num [he] at h
  have hn : c ≠ 0 := by intro e; have hi := shift_norm hc; simp [e] at hi
  have h₀ : observation 0 c 1 r u z v = 1 + (r:ℂ)*z + (u:ℂ)*v := by
    simp [observation,he]
  unfold Cancels
  rw [h₀,← h,mul_eq_zero_iff_left hn]

theorem table_iff (hr : 0 < r) (hu : 0 < u) (hc : Shift c)
    (hz : ‖z‖ = 1) (hv : ‖v‖ = 1) :
    (observation 0 c 1 r u z v = 0 ∧ observation 1 c 1 r u z v = 0) ↔
      (z = omega3 ∧ Rows r u v c) ∨ (conj z = omega3 ∧ Rows r u (conj v) (conj c)) := by
  rw [first_pair hc]
  constructor
  · intro h
    rcases normalize_root hr hu hc hz hv h with e | e
    · exact Or.inl ⟨e,rows_of_cancel hr hu hc hv (e ▸ h)⟩
    · have h' := reflect h
      rw [e] at h'
      exact Or.inr ⟨e,rows_of_cancel hr hu (reflect_shift hc) (by rwa [Complex.norm_conj]) h'⟩
  · rintro (⟨rfl,h⟩|⟨e,h⟩)
    · exact (rows_suffice h).2.2.2.2.2
    · have hf := (rows_suffice h).2.2.2.2.2
      rw [← e] at hf
      simpa only [starRingEnd_self_apply] using reflect hf

theorem all_vanish (k : ℕ) :
    observation k 1 1 1 1 omega3 (omega3^2) = 0 := by
  have h₄ : (omega3^2)^2 = omega3 := by
    rw [← pow_mul,show (2:ℕ)*2 = 3+1 by decide,pow_succ,omega_cube,one_mul]
  have he : omega3^(2^k : ℕ) = omega3 ∨ omega3^(2^k : ℕ) = omega3^2 := by
    induction k with
    | zero => left; simp
    | succ k ih =>
      rw [pow_succ, pow_mul]
      rcases ih with h|h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h,h₄])
  simp only [observation,direction,map_one,one_mul, Complex.ofReal_one]
  rw [← pow_mul,mul_comm (2:ℕ) (2^k),pow_mul]
  rcases he with h|h
  · rw [h]
    linear_combination omega_root
  · rw [h,h₄]
    linear_combination omega_root

lemma third_nonreal (h : Rows r u v c) (hc : c ≠ 1) :
    ‖observation 2 c 1 r u omega3 v‖ = 2*u := by
  obtain ⟨_,hu,_,hv,hi,_⟩ := rows_suffice h
  obtain ⟨e,f⟩ := row_equations h
  have h₃ : c^3 = -c := by
    rcases hi with rfl|rfl|rfl
    · exact False.elim (hc rfl)
    · rw [pow_succ,Complex.I_sq]; ring
    · rw [pow_succ,neg_sq,Complex.I_sq]; ring
  have h₀ : direction 0 c v = v := by
    unfold direction
    rw [pow_zero,pow_one,← mul_assoc,unit_conj (shift_norm hi),one_mul]
  have h₄ : omega3^4 = omega3 := by rw [pow_succ,omega_cube,one_mul]
  have h := obs_add 0 2 c 1 r u omega3 v
  norm_num [h₀] at h
  have h' : c^3 * observation 2 c 1 r u omega3 v = 2*(u:ℂ)*c*v := by
    rw [h,h₄,show v^4 = c*v by rw [pow_succ,f],h₃]
    linear_combination -c * e
  have he := congrArg norm h'
  rw [norm_mul,norm_pow,shift_norm hi,one_pow,one_mul,norm_mul,norm_mul,norm_mul,
    shift_norm hi,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.le] at he
  simpa using he

theorem third_column (h : Rows r u v c) :
    ‖observation 2 c 1 r u omega3 v‖ =
      if r = 1 then 0 else if r = 2 then 2*√3 else √3 := by
  by_cases hc : c = 1
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨_,_,_,e⟩|⟨_,_,_,e⟩
    · simp [all_vanish]
    · have hi := congrArg Complex.im (hc.symm.trans e)
      simp at hi
    · have hi := congrArg Complex.im (hc.symm.trans e)
      simp at hi
  rw [third_nonreal h hc]
  rcases h with ⟨_,_,_,e⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_,_⟩
  · exact False.elim (hc e)
  · norm_num
  · norm_num
    ring

end ExactResults.CubicTable
