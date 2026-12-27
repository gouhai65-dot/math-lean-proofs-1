module

public import ExactResults.PellGrowth

/-!
# The rational coordinate along the exceptional families

The value at a rational fraction has an exact expression in terms of the index
and Q/J. The alternating error after the common drift is of order J⁻³.
-/

@[expose] public section

namespace ExactResults.DriftCoordinate

open Filter Topology Real PellIndex DriftTest DriftFamilies PellSquare PellGrowth DriftHeight

noncomputable section

def mu : ℝ := 1-√2
def lam : ℝ := 1+√2
def D (x : ℝ) := x^2-2*x-1
def M (x : ℝ) := -(x+1)/D x
def offset : ℝ := (3-mu)/4
def scale : ℝ := -√2/B
def drift : ℝ := -1/(4*√2)

variable {v : ℤ}

lemma rt : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
lemma rt_pos : 0 < √(2:ℝ) := by positivity
lemma mu_neg : mu < 0 := by unfold mu; nlinarith [rt,rt_pos]
lemma lam_pos : 0 < lam := by unfold lam; positivity
lemma mu_lam : mu*lam= -1 := by unfold mu lam; nlinarith [rt]
lemma offset_eq : offset=(1+c)/2 := by unfold offset mu c; ring
lemma scale_eq : scale= -(mu+1)/c := by
  have := B_pos
  have := c_pos
  rw [scale,B_eq,c,mu]
  have hx := rt_pos
  field_simp
  nlinarith [rt]

lemma j_real (hv : v=1 ∨ v=2) (d : ℕ) :
    2 * Dn v d ^ 2 - (P v d-Dn v d)^2 = (v:ℝ)*J d := by
  have he := (realization d hv).2.2.1
  unfold j at he
  unfold Dn P J
  exact_mod_cast he

lemma k_real (hv : v=1 ∨ v=2) {d : ℕ} (hd : 0 < d) :
    P v d^2 + Dn v d^2 - 2*((v:ℝ)*J d)*N v d = (v:ℝ)*Q d := by
  have hj := (realization d hv).2.2.1
  have he : k (level d v) (numer d v) (denom d v) = v*(term d).im :=
    (realization d hv).2.2.2.1
  rw [k,w,hj] at he
  rw [n_cast v hd]
  unfold Dn P J Q
  exact_mod_cast he

lemma at_frac (hv : v=1 ∨ v=2) (d : ℕ) :
    D (frac v d)= -((v:ℝ)*J d) / Dn v d^2 := by
  have hq := denom_pos hv d
  rw [D,frac]
  field_simp
  linear_combination -j_real hv d

lemma at_frac_neg (hv : v=1 ∨ v=2) (d : ℕ) : D (frac v d)<0 := by
  rw [at_frac hv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (v_pos hv) (J_pos d)))
    (pow_pos (denom_pos hv d) _)

lemma scaled_D (hv : v=1 ∨ v=2) (d : ℕ) :
    J d^2*D (frac v d)= -(v:ℝ) / sizeRatio v d := by
  have ht := J_pos d
  have hq := denom_pos hv d
  rw [at_frac hv,sizeRatio]
  field_simp

theorem D_lim (hv : v=1 ∨ v=2) :
    Tendsto (fun d => J d^2*D (frac v d)) atTop (𝓝 scale) := by
  have he := (tendsto_const_nhds (x:= -(v:ℝ))).div (size_lim hv) (rate_pos hv).ne'
  have hs : -(v:ℝ)/rate v = scale := by
    have := v_pos hv
    have hb := B_pos
    have hr := rt_pos
    rw [rate,scale,c]
    field_simp
    nlinarith [rt]
  rw [hs] at he
  exact he.congr' (Eventually.of_forall (fun d => (scaled_D hv d).symm))

lemma D_zero (hv : v=1 ∨ v=2) :
    Tendsto (fun d => D (frac v d)) atTop (𝓝 0) := by
  apply ((D_lim hv).div_atTop (J_pow_top 2 (by decide))).congr'
  filter_upwards with d
  have := J_pos d
  field_simp

theorem frac_lim (hv : v=1 ∨ v=2) :
    Tendsto (frac v) atTop (𝓝 mu) := by
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (((D_zero hv).const_add 2).sqrt)
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hu : frac v d ≤ 1 := (div_le_one (denom_pos hv d)).2 (p_le hv hd)
  rw [show 2+D (frac v d)=(1-frac v d)^2 by rw [D]; ring,
    Real.sqrt_sq (sub_nonneg.mpr hu)]
  ring

theorem at_coord (hv : v=1 ∨ v=2) {d : ℕ} (hd : 0 < d) :
    M (frac v d) = N v d + (1+U d)/2 := by
  have ht := J_pos d
  have hq := denom_pos hv d
  have hp := v_pos hv
  rw [M,at_frac hv,frac,U]
  field_simp
  linear_combination j_real hv d + k_real hv hd

lemma R_pos (v : ℤ) {d : ℕ} (hd : 0 < d) : 0 < R v d :=
  div_pos (n_pos v hd) (pow_pos (J_pos d) _)

lemma U_gap (d : ℕ) :
    U d-c = 1/(2*J d^2*(U d+c)) := by
  have hh : (U d-c)*(U d+c)=((J d)⁻¹)^2/2 := by
    nlinarith [U_sq d,c_sq]
  have h := J_pos d
  have ht := add_pos (u_positive d) c_pos
  apply (eq_div_iff (by positivity : (2:ℝ)*J d^2*(U d+c)≠0)).mpr
  rw [mul_left_comm,hh]
  field_simp

lemma resid_numer (v : ℤ) (d : ℕ) :
    delta v d * J d * (2*R v d-(U d+c)) =
      u v d/(2*(U d+c))-2*U d := by
  have h := J_pos d
  have ht := add_pos (u_positive d) c_pos
  rw [R_eq, show 2*(U d*(1-u v d))-(U d+c)=U d-c-2*U d*u v d by ring,
    U_gap,u]
  field_simp
  linear_combination -4 * U d * J d * (U d + c) * delta_sq v d

theorem signed_identity (hv : v=1 ∨ v=2) {d : ℕ} (hd : 0 < d) :
    delta v d * J d^3 * (M (frac v d)-N v d-offset-1/(8*N v d)) =
      (u v d/(2*(U d+c))-2*U d) / (8*R v d*(U d+c)) := by
  rw [at_coord hv hd,offset_eq,← resid_numer,
    show N v d+(1+U d)/2-N v d-(1+c)/2=(U d-c)/2 by ring,
    U_gap,R]
  have hn := n_pos v hd
  have h := J_pos d
  have ht := add_pos (u_positive d) c_pos
  field_simp
  ring

theorem signed_lim (hv : v=1 ∨ v=2) :
    Tendsto (fun d => delta v d * J d^3 * (M (frac v d)-N v d-offset-1/(8*N v d)))
      atTop (𝓝 drift) := by
  have hc := c_pos
  have hab := U_lim.add_const c
  have he := (((small_sign v).div (hab.const_mul 2) (by positivity)).sub
    (U_lim.const_mul 2)).div (((n_ratio v).const_mul 8).mul hab) (by positivity)
  rw [show (0/(2*(c+c))-2*c)/(8*c*(c+c))=drift by
       rw [zero_div,zero_sub,drift,c]; have := rt_pos; field_simp; ring] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (signed_identity hv hd).symm

lemma diff_identity (x y : ℝ) (hx : D x ≠ 0) (hy : D y ≠ 0) :
    (M x - M y)*D x*D y=(x-y)*(x*y+x+y-1) := by
  unfold M
  field_simp
  unfold D
  ring







end

end ExactResults.DriftCoordinate
