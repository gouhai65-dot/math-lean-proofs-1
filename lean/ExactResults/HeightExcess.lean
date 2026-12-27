module

public import ExactResults.TargetDistance

/-!
# Logarithmic excess for the two Pell families

The absolute logarithm is used only after eventual separation is established.
The two branches of the drift lead to different exponents and additive constants.
-/

@[expose] public section

namespace ExactResults.HeightExcess

open Filter Topology Real PellGrowth DriftCoordinate DriftHeight MovingTarget TargetDistance

noncomputable section

def E (v : ℤ) (X Y w : ℕ → ℝ) (d : ℕ) := |log (ratio v X Y w d)|
def h (v : ℤ) (d : ℕ) := log (H v d)
def Separated (v : ℤ) (X Y w : ℕ → ℝ) (d : ℕ) : Prop :=
  0 < along v w d ∧ along v X d ≠ along v Y d ∧
  frac v d ≠ along v X d ∧ frac v d ≠ along v Y d ∧
  0 < ratio v X Y w d ∧ ratio v X Y w d < 1

variable {v : ℤ} {X Y w : ℕ → ℝ} {β a : ℝ} {k : ℕ}

theorem separated (hk : k≠0) (ha : 0 < a)
    (hx : Tendsto X atTop (𝓝 lam)) (hy : Tendsto Y atTop (𝓝 mu))
    (hw : Tendsto w atTop (𝓝 lam))
    (ht : Tendsto (fun d => J d^k * ratio v X Y w d) atTop (𝓝 a)) :
    ∀ᶠ d in atTop, Separated v X Y w d := by
  have hz : Tendsto (ratio v X Y w) atTop (𝓝 0) := by
    apply (ht.div_atTop (J_pow_top k hk)).congr'
    filter_upwards with d
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (J_pos d).ne')
  filter_upwards [ht.eventually_const_lt ha, hz.eventually_lt_const zero_lt_one,
    (along_lim v hx).eventually_const_lt lam_pos,(along_lim v hy).eventually_lt_const mu_neg,
    (along_lim v hw).eventually_const_lt lam_pos] with d hd hu hX hY hW
  have hp : 0 < ratio v X Y w d := pos_of_mul_pos_right hd (pow_pos (J_pos d) _).le
  refine ⟨hW,(lt_trans hY hX).ne',?_,?_,hp,hu⟩
  · intro he
    simp [ratio,he] at hp
  · intro he
    simp [ratio,he] at hp

theorem h_top (hv : v=1 ∨ v=2) : Tendsto (h v) atTop atTop :=
  Real.tendsto_log_atTop.comp (H_top hv)

theorem excess (hv : v=1 ∨ v=2) (hk : k≠0) (ha : 0 < a)
    (hx : Tendsto X atTop (𝓝 lam)) (hy : Tendsto Y atTop (𝓝 mu))
    (hw : Tendsto w atTop (𝓝 lam))
    (ht : Tendsto (fun d => J d^k * ratio v X Y w d) atTop (𝓝 a)) :
    Tendsto (fun d => E v X Y w d - (2*(k:ℝ)/3)*h v d) atTop
      (𝓝 (-log a - (k:ℝ)/3 * log (rate v))) := by
  have hl := (H_ratio hv).log (rate_pos hv).ne'
  apply ((ht.log ha.ne').neg.sub (hl.const_mul ((k:ℝ)/3))).congr'
  filter_upwards [separated hk ha hx hy hw ht] with d hd
  obtain ⟨_,_,_,_,hr,hu⟩ := hd
  rw [E,h,abs_of_neg (Real.log_neg hr hu),
    Real.log_mul (pow_ne_zero k (J_pos d).ne') hr.ne',
    Real.log_div (pow_ne_zero 2 (H_pos hv d).ne') (pow_ne_zero 3 (J_pos d).ne'),
    Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem exponent (hv : v=1 ∨ v=2) {r b : ℝ}
    (ht : Tendsto (fun d => E v X Y w d-r*h v d) atTop (𝓝 b)) :
    Tendsto (fun d => E v X Y w d/h v d) atTop (𝓝 r) := by
  have he := (ht.div_atTop (h_top hv)).add_const r
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [(h_top hv).eventually (eventually_gt_atTop 0)] with d hd
  field_simp
  ring

lemma rate_inv (hv : v=1 ∨ v=2) : √2/((v:ℝ)*B)=(rate v)⁻¹ := by
  have ht := rt_pos
  have hb := B_pos
  have hp := v_pos hv
  rw [rate,c]
  field_simp
  exact rt

lemma seven_constant (hv : v=1 ∨ v=2) :
    -log (1/16) - (7:ℝ)/3 * log (rate v) =
    log (16 * (√2 / ((v:ℝ)*B))^((7:ℝ)/3)) := by
  rw [rate_inv hv,one_div,Real.log_inv,Real.log_mul (by norm_num)
    (Real.rpow_pos_of_pos (inv_pos.mpr (rate_pos hv)) _).ne',
    Real.log_rpow (inv_pos.mpr (rate_pos hv)),Real.log_inv]
  ring

lemma six_constant (hv : v=1 ∨ v=2) (hb : β ≠ 1/8) :
    -log (|β-1/8|/2) - 2 * log (rate v) =
    log (4 / (B^2 * (v:ℝ)^2 * |β-1/8|)) := by
  have hp : 0 < |β-1/8| := abs_pos.mpr (sub_ne_zero.mpr hb)
  have hr := rate_pos hv
  have hvp := v_pos hv
  have hbp := B_pos
  have he : 4 / (B^2 * (v:ℝ)^2 * |β-1/8|) = (|β-1/8|/2 * rate v^2)⁻¹ := by
    rw [rate,mul_pow,c_sq]
    field_simp
    ring
  rw [he,Real.log_inv,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  ring

theorem seven (hv : v=1 ∨ v=2) (hx : Tendsto X atTop (𝓝 lam))
    (hy : Tendsto Y atTop (𝓝 mu)) (hw : Tendsto w atTop (𝓝 lam)) (he : SmallError Y (1/8)) :
    (∀ᶠ d in atTop, Separated v X Y w d) ∧
    Tendsto (fun d => E v X Y w d - 14/3*h v d) atTop
      (𝓝 (log (16 * (√2 / ((v:ℝ)*B))^((7:ℝ)/3)))) ∧
    Tendsto (fun d => E v X Y w d/h v d) atTop (𝓝 (14/3)) := by
  have ht := ratio_seven hv hx hy hw he
  have hh := excess hv (by decide : (7:ℕ) ≠ 0) (by norm_num : (0:ℝ) < 1/16) hx hy hw ht
  rw [show (2:ℝ)*((7:ℕ):ℝ)/3=14/3 by norm_num,
    show ((7:ℕ):ℝ)/3=7/3 by norm_num,seven_constant hv] at hh
  exact ⟨separated (by decide) (by norm_num) hx hy hw ht,hh,exponent hv hh⟩

theorem six (hv : v=1 ∨ v=2) (hx : Tendsto X atTop (𝓝 lam))
    (hy : Tendsto Y atTop (𝓝 mu)) (hw : Tendsto w atTop (𝓝 lam))
    (he : SmallError Y β) (hb : β≠1/8) :
    (∀ᶠ d in atTop, Separated v X Y w d) ∧
    Tendsto (fun d => E v X Y w d - 4*h v d) atTop
      (𝓝 (log (4 / (B^2 * (v:ℝ)^2 * |β-1/8|)))) ∧
    Tendsto (fun d => E v X Y w d/h v d) atTop (𝓝 4) := by
  have hp := div_pos (abs_pos.mpr (sub_ne_zero.mpr hb)) (by norm_num : (0:ℝ)<2)
  have ht := ratio_six hv hx hy hw he
  have hh := excess hv (by decide : (6:ℕ) ≠ 0) hp hx hy hw ht
  rw [show (2:ℝ)*((6:ℕ):ℝ)/3=4 by norm_num,
    show ((6:ℕ):ℝ)/3=2 by norm_num,six_constant hv hb] at hh
  exact ⟨separated (by decide) hp hx hy hw ht,hh,exponent hv hh⟩







end

end ExactResults.HeightExcess
