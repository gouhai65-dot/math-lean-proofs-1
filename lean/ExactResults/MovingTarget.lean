module

public import ExactResults.DriftCoordinate

/-!
# Asymptotic data at the negative root

We require an expansion of M(Y n) only at the negative root. Both a uniform
quadratic error bound and a weaker little-o condition occur in applications.
A moving target can meet a pole at a finite index.
-/

@[expose] public section

namespace ExactResults.MovingTarget

open Filter Topology Real PellGrowth DriftCoordinate

noncomputable section

def err (β n z : ℝ) := M z-n-offset-β/n

def QuadraticError (Y : ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, |err β n (Y n)| ≤ C/(n:ℝ)^2

def SmallError (Y : ℕ → ℝ) (β : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)*√(n:ℝ)*err β n (Y n)) atTop (𝓝 0)

def along (v : ℤ) (X : ℕ → ℝ) (d : ℕ) := X (idx v d)
def residual (v : ℤ) (Y : ℕ → ℝ) (β : ℝ) (d : ℕ) :=
  err β (N v d) (along v Y d)

variable {v : ℤ} {Y : ℕ → ℝ} {β : ℝ}

theorem QuadraticError.small (h : QuadraticError Y β) : SmallError Y β := by
  obtain ⟨C,hC,hb⟩ := h
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  unfold SmallError
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=C)).div_atTop ht)
  · exact Eventually.of_forall fun _ => abs_nonneg _
  · filter_upwards [eventually_gt_atTop 0,hb] with n hn he
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)*√(n:ℝ))]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)*√(n:ℝ))).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt hn'.le]

lemma along_lim (v : ℤ) {z : ℝ} (h : Tendsto Y atTop (𝓝 z)) :
    Tendsto (along v Y) atTop (𝓝 z) := h.comp (index_top v)

lemma scaled_error (v : ℤ) (h : SmallError Y β) :
    Tendsto (fun d => J d^3*residual v Y β d) atTop (𝓝 0) := by
  have he : Tendsto (fun d => N v d*√(N v d)*residual v Y β d) atTop (𝓝 0) :=
    Tendsto.comp h (index_top v)
  have hc := c_pos
  have hr := he.div ((n_ratio v).mul (n_ratio v).sqrt) (by positivity)
  rw [zero_div] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hn := n_pos v hd
  have hj := J_pos d
  change N v d*√(N v d)*residual v Y β d / (R v d * √(R v d)) = J d^3*residual v Y β d
  rw [R,Real.sqrt_div hn.le,Real.sqrt_sq hj.le]
  field_simp

lemma sign_zero (v : ℤ) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun d => delta v d*f d) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply ((tendsto_zero_iff_abs_tendsto_zero f).mp hf).congr'
  filter_upwards with d
  simp only [Function.comp_apply,abs_mul,abs_delta,one_mul]

lemma offset_lim (v : ℤ) (h : SmallError Y β) :
    Tendsto (fun d => M (along v Y d)-N v d) atTop (𝓝 offset) := by
  have hb := (tendsto_const_nhds (x:=β)).div_atTop (n_top v)
  have he := ((((scaled_error v h).div_atTop (J_pow_top 3 (by decide))).add hb).add_const offset)
  rw [zero_add,zero_add] at he
  apply he.congr'
  filter_upwards with d
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (J_pos d).ne'),residual,err]
  ring

lemma M_normal (v : ℤ) (h : SmallError Y β) :
    Tendsto (fun d => M (along v Y d) / J d^2) atTop (𝓝 c) := by
  have he := ((offset_lim v h).div_atTop (J_pow_top 2 (by decide))).add (n_ratio v)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards with d
  rw [R,← add_div,sub_add_cancel]

lemma D_ne (v : ℤ) (h : SmallError Y β) : ∀ᶠ d in atTop, D (along v Y d) ≠ 0 := by
  filter_upwards [(M_normal v h).eventually_ne c_pos.ne'] with d hd
  intro ha
  simp [M,ha] at hd

theorem D_target (v : ℤ) (h : SmallError Y β) (hy : Tendsto Y atTop (𝓝 mu)) :
    Tendsto (fun d => J d^2*D (along v Y d)) atTop (𝓝 scale) := by
  have he := ((along_lim v hy).add_const 1).neg.div (M_normal v h) c_pos.ne'
  rw [←scale_eq] at he
  apply he.congr'
  filter_upwards [(M_normal v h).eventually_ne c_pos.ne',D_ne v h] with d hd hn
  have hj := J_pos d
  apply (div_eq_iff hd).mpr
  rw [M]
  field_simp

lemma leading (hv : v=1 ∨ v=2) :
    Tendsto (fun d => J d^2*(M (frac v d)-N v d-offset-1/(8*N v d))) atTop (𝓝 0) := by
  apply (sign_zero v ((signed_lim hv).div_atTop J_top)).congr'
  filter_upwards with d
  have ht := J_pos d
  rw [←mul_div_assoc,←mul_assoc,←mul_assoc,←sq,delta_sq]
  field_simp

theorem coord_signed (hv : v=1 ∨ v=2) (h : SmallError Y (1/8)) :
    Tendsto (fun d => delta v d * J d^3*(M (frac v d)-M (along v Y d))) atTop (𝓝 drift) := by
  have he := (signed_lim hv).sub (sign_zero v (scaled_error v h))
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards with d
  rw [residual,err,show (1:ℝ)/8/N v d=1/(8*N v d) by rw [div_div]]
  ring

theorem coord_second (hv : v=1 ∨ v=2) (h : SmallError Y β) :
    Tendsto (fun d => J d^2*(M (frac v d)-M (along v Y d))) atTop (𝓝 ((1/8-β)/c)) := by
  have he := ((leading hv).sub ((scaled_error v h).div_atTop J_top)).add
    ((tendsto_const_nhds (x:=(1:ℝ)/8-β)).div (n_ratio v) c_pos.ne')
  rw [sub_zero,zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have ht := J_pos d
  have hn := n_pos v hd
  change J d^2*(M (frac v d)-N v d-offset-1/(8*N v d)) - J d^3*residual v Y β d/J d +
    (1/8-β)/R v d = J d^2*(M (frac v d)-M (along v Y d))
  rw [residual,err,R]
  field_simp
  ring







end

end ExactResults.MovingTarget
