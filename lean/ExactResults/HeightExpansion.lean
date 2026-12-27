module

public import ExactResults.DriftCoordinate

/-!
# A second-order expansion of the height

Normalizing by the critical height makes the coefficient of J⁻² independent
of the family and of parity. We use the fourth power to remove radicals.
-/

@[expose] public section

namespace ExactResults.HeightExpansion

open Filter Topology Real PellGrowth DriftHeight DriftCoordinate

noncomputable section

def L (v : ℤ) (d : ℕ) := H v d / limitHeight v (N v d)
def F (v : ℤ) (d : ℕ) := √2 * R v d
def T (x : ℝ) := 1+x/4
def gapCoeff (d : ℕ) := 1/(2*(U d+c))
def z (d : ℕ) := √2 * gapCoeff d
def A (v : ℤ) (d : ℕ) := (gapCoeff d+(1+2*U d+u v d)/(4*R v d))/B

variable {v : ℤ} {d : ℕ}

lemma u_sq (v : ℤ) (d : ℕ) : u v d^2=((J d)⁻¹)^2 := by
  rw [u,div_pow,delta_sq,inv_pow,one_div]

lemma u_cancel (v : ℤ) (d : ℕ) : J d^2*u v d^2=1 := by
  rw [u_sq,←mul_pow,mul_inv_cancel₀ (J_pos d).ne',one_pow]

lemma U_eq (v : ℤ) (d : ℕ) : U d=c+gapCoeff d*u v d^2 := by
  apply sub_eq_iff_eq_add'.mp
  rw [U_gap,gapCoeff,u_sq]
  have := J_pos d
  have ht := add_pos (u_positive d) c_pos
  field_simp

lemma F_eq (v : ℤ) (d : ℕ) : F v d=(1+z d*u v d^2)*(1-u v d) := by
  have hc : √2*c=1 := by rw [c]; nlinarith [rt]
  rw [F,z,R_eq,U_eq v d,←mul_assoc,mul_add,hc,mul_assoc]

lemma height_eq (hv : v=1 ∨ v=2) (hd : 0 < d) :
    H v d^2 / ((v:ℝ)*B*N v d*J d) = 1+A v d*u v d^2 := by
  have hn := n_pos v hd
  have hp := v_pos hv
  have hj := J_pos d
  have hb := B_pos
  have hr := R_pos v hd
  have he : (1+U d)*R v d+(1+2*U d+u v d)*((J d)⁻¹)^2/4 =
      B*R v d*(1+A v d*u v d^2) := by
    rw [A,←u_sq v,B_eq,←show c=√2/2 from rfl]
    have hbc := add_pos zero_lt_one c_pos
    field_simp
    linear_combination 4*R v d * U_eq v d
  have hh := size_eq hv hd
  rw [he,sizeRatio,R] at hh
  rw [height_value hv hd]
  field_simp at hh ⊢
  exact hh

lemma L_pos (hv : v=1 ∨ v=2) (hd : 0 < d) : 0 < L v d := by
  have hn := n_pos v hd
  have hp := v_pos hv
  have hb := B_pos
  apply div_pos (H_pos hv d)
  unfold limitHeight
  positivity

lemma L_four (hv : v=1 ∨ v=2) (hd : 0 < d) :
    L v d^4 * F v d = (1+A v d*u v d^2)^2 := by
  rw [←height_eq hv hd,L,F,R,show 4=2*2 from rfl, pow_mul,div_pow,
    limit_sq (v_pos hv) (n_pos v hd),div_pow,mul_pow _ (rhs _),rhs,mul_pow B,
    Real.sq_sqrt (mul_pos rt_pos (n_pos v hd)).le]
  have hn := n_pos v hd
  have hp := v_pos hv
  have hj := J_pos d
  have hb := B_pos
  have ht := rt_pos
  field_simp

lemma gap_lim : Tendsto gapCoeff atTop (𝓝 (1/(4*c))) := by
  have hc := c_pos
  have he := (tendsto_const_nhds (x:=(1:ℝ))).div ((U_lim.add_const c).const_mul 2)
    (by positivity)
  rw [show 2*(c+c)=4*c by ring] at he
  exact he

lemma z_lim : Tendsto z atTop (𝓝 (1/2)) := by
  have he := gap_lim.const_mul √2
  rw [show √2*(1/(4*c))=1/2 by rw [c];have := rt_pos; field_simp; norm_num] at he
  exact he

lemma A_lim (v : ℤ) : Tendsto (A v) atTop (𝓝 c) := by
  have hc := c_pos
  have ht := (((U_lim.const_mul 2).const_add 1).add (small_sign v)).div
    ((n_ratio v).const_mul 4) (by positivity)
  have he := (gap_lim.add ht).div_const B
  rw [show (1/(4*c)+(1+2*c+0)/(4*c))/B=c by
    rw [B_eq,←show c=√2/2 from rfl]
    field_simp
    linear_combination -4*(1+c)*c_sq] at he
  exact he

lemma F_lim (v : ℤ) : Tendsto (F v) atTop (𝓝 1) := by
  have he := (n_ratio v).const_mul √2
  rw [show √2*c=1 by rw [c]; nlinarith [rt]] at he
  exact he

lemma T_lim (v : ℤ) : Tendsto (fun d => T (u v d)) atTop (𝓝 1) := by
  have he := ((small_sign v).div_const 4).const_add 1
  rw [zero_div,add_zero] at he
  exact he

theorem L_lim (hv : v=1 ∨ v=2) : Tendsto (L v) atTop (𝓝 1) := by
  have he := (((((A_lim v).mul ((small_sign v).pow 2)).const_add 1).pow 2).div
    (F_lim v) one_ne_zero).sqrt.sqrt
  norm_num at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hp := L_pos hv hd
  have hf := mul_pos rt_pos (R_pos v hd)
  change √(√((1+A v d*u v d^2)^2/F v d))=L v d
  rw [←L_four hv hd,mul_div_cancel_right₀ _ (show F v d ≠ 0 from hf.ne'),
    show 4=2*2 from rfl,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hp.le]

def correction (a z₀ x : ℝ) :=
  2*a+a^2*x^2+5/8+5*x/16+15*x^2/256+x^3/256-z₀*T x^4*(1-x)

lemma fourth_difference (a z₀ x : ℝ) :
    (1+a*x^2)^2-T x^4*((1+z₀*x^2)*(1-x))=x^2*correction a z₀ x := by
  unfold correction T
  ring

lemma correction_eq (hv : v=1 ∨ v=2) (hd : 0 < d) :
    J d^2*(L v d-T (u v d))*
      ((L v d+T (u v d))*(L v d^2+T (u v d)^2)*F v d) =
      correction (A v d) (z d) (u v d) := by
  calc
    _ = J d^2*(L v d^4*F v d-T (u v d)^4*F v d) := by ring
    _ = _ := by
      rw [L_four hv hd,F_eq,fourth_difference,←mul_assoc,u_cancel,one_mul]

lemma correction_lim (v : ℤ) :
    Tendsto (fun d => correction (A v d) (z d) (u v d)) atTop (𝓝 (2*c+1/8)) := by
  have hx := small_sign v
  have ha := A_lim v
  have hb := ((ha.const_mul 2).add ((ha.pow 2).mul (hx.pow 2))).add_const (5/8)
  have hc := ((hb.add ((hx.const_mul 5).div_const 16)).add
    (((hx.pow 2).const_mul 15).div_const 256)).add ((hx.pow 3).div_const 256)
  have he := hc.sub ((z_lim.mul ((T_lim v).pow 4)).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub hx))
  rw [show 2*c+c^2*0^2+5/8+5*0/16+15*0^2/256+0^3/256-1/2*1^4*(1-0)=
    2*c+1/8 by ring] at he
  exact he

theorem second_order (hv : v=1 ∨ v=2) :
    Tendsto (fun d => J d^2*(L v d-(1+delta v d/(4*J d)))) atTop
      (𝓝 (c/2+1/32)) := by
  have hl := L_lim hv
  have ht := T_lim v
  have hb := ((hl.add ht).mul ((hl.pow 2).add (ht.pow 2))).mul (F_lim v)
  have he := (correction_lim v).div hb (by norm_num)
  rw [show (2*c+1/8)/((1+1)*(1^2+1^2)*1)=c/2+1/32 by ring] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0, hb.eventually_ne (by norm_num : ((1:ℝ)+1)*(1^2+1^2)*1≠0)] with d hd hn
  apply (div_eq_iff hn).mpr
  change correction (A v d) (z d) (u v d) = _
  rw [←correction_eq hv hd,show T (u v d)=1+delta v d/(4*J d) by
    rw [T,u,div_div,mul_comm (J d)]]





end

end ExactResults.HeightExpansion
