module

public import ExactResults.MovingTarget

/-!
# From the rational coordinate to distance from a moving target

An exact divided difference suffices. We leave the absolute value to the last
step, so the alternating sign in the resonant case is retained.
-/

@[expose] public section

namespace ExactResults.TargetDistance

open Filter Topology Real PellGrowth DriftCoordinate MovingTarget

noncomputable section

def gap (x y : ℝ) := x*y+x+y-1
def ratio (v : ℤ) (X Y w : ℕ → ℝ) (d : ℕ) :=
  along v w d * |frac v d-along v Y d| / |frac v d-along v X d|

variable {v : ℤ} {X Y w : ℕ → ℝ} {β : ℝ}

lemma gap_mu : gap mu mu=4*mu := by unfold gap mu; nlinarith [rt]

lemma gap_ne : gap mu mu ≠ 0 := by
  rw [gap_mu]
  exact mul_ne_zero (by norm_num) mu_neg.ne

lemma scale_mu : scale=2*mu := by
  rw [scale_eq,mu,c]
  have := rt_pos
  field_simp
  nlinarith [rt]

lemma factor (a : ℝ) : a*scale*scale / gap mu mu=a*mu := by
  rw [scale_mu,gap_mu]
  have := mu_neg.ne
  field_simp
  norm_num

lemma gap_lim (hv : v=1 ∨ v=2) (hy : Tendsto Y atTop (𝓝 mu)) :
    Tendsto (fun d => gap (frac v d) (along v Y d)) atTop (𝓝 (gap mu mu)) := by
  have ht := frac_lim hv
  have hz := along_lim v hy
  exact ((((ht.mul hz).add ht).add hz).sub_const 1)

theorem transfer (hv : v=1 ∨ v=2) (hy : Tendsto Y atTop (𝓝 mu)) (h : SmallError Y β)
    {f : ℕ → ℝ} {a : ℝ}
    (ht : Tendsto (fun d => f d*(M (frac v d)-M (along v Y d))) atTop (𝓝 a)) :
    Tendsto (fun d => f d * J d^4*(frac v d-along v Y d)) atTop (𝓝 (a*mu)) := by
  have hg := gap_lim hv hy
  have he := ((ht.mul (D_lim hv)).mul (D_target v h hy)).div hg gap_ne
  rw [factor] at he
  apply he.congr'
  filter_upwards [hg.eventually_ne gap_ne,D_ne v h] with d hd hn
  apply (div_eq_iff hd).mpr
  have hp := diff_identity (frac v d) (along v Y d) (at_frac_neg hv d).ne hn
  unfold gap
  linear_combination f d * J d^4 * hp

theorem signed_distance (hv : v=1 ∨ v=2) (hy : Tendsto Y atTop (𝓝 mu))
    (h : SmallError Y (1/8)) :
    Tendsto (fun d => delta v d * J d^7*(frac v d-along v Y d)) atTop (𝓝 (drift*mu)) := by
  apply (transfer hv hy h (f:=fun d => delta v d*J d^3) (coord_signed hv h)).congr'
  filter_upwards with d
  ring

theorem distance_second (hv : v=1 ∨ v=2) (hy : Tendsto Y atTop (𝓝 mu))
    (h : SmallError Y β) :
    Tendsto (fun d => J d^6*(frac v d-along v Y d)) atTop (𝓝 ((1/8-β)/c*mu)) := by
  apply (transfer hv hy h (f:=fun d => J d^2) (coord_second hv h)).congr'
  filter_upwards with d
  ring

lemma abs_gap : |mu-lam|=2*√2 := by
  rw [abs_of_neg (sub_neg.mpr (lt_trans mu_neg lam_pos)),mu,lam]
  ring

lemma abs_factor (a : ℝ) : lam*|a*mu| / |mu-lam| = |a|/(2*√2) := by
  rw [abs_gap,abs_mul,abs_of_neg mu_neg,←mul_assoc,mul_comm lam, mul_assoc,
    mul_neg,mul_comm lam mu,mu_lam,neg_neg,mul_one]

theorem ratio_limit (hv : v=1 ∨ v=2) (hx : Tendsto X atTop (𝓝 lam))
    (hw : Tendsto w atTop (𝓝 lam)) {k : ℕ} {a : ℝ}
    (ht : Tendsto (fun d => J d^k*|frac v d-along v Y d|) atTop (𝓝 |a*mu|)) :
    Tendsto (fun d => J d^k*ratio v X Y w d) atTop (𝓝 (|a|/(2*√2))) := by
  have ha : |mu-lam|≠0 := by rw [abs_gap]; positivity
  have he := ((along_lim v hw).mul ht).div ((frac_lim hv).sub (along_lim v hx)).abs ha
  rw [abs_factor] at he
  apply he.congr'
  filter_upwards with d
  rw [Pi.div_apply,ratio]
  ring

lemma drift_factor : |drift|/(2*√2)=1/16 := by
  have hr := rt_pos
  rw [drift,abs_of_neg (by exact div_neg_of_neg_of_pos (by norm_num) (by positivity))]
  field_simp
  nlinarith [rt]

lemma other_factor (β : ℝ) : |(1/8-β)/c|/(2*√2)=|β-1/8|/2 := by
  rw [abs_div,abs_of_pos c_pos,abs_sub_comm,c]
  have hr := rt_pos
  field_simp
  ring_nf
  rw [rt]

theorem ratio_seven (hv : v=1 ∨ v=2) (hx : Tendsto X atTop (𝓝 lam))
    (hy : Tendsto Y atTop (𝓝 mu)) (hw : Tendsto w atTop (𝓝 lam)) (h : SmallError Y (1/8)) :
    Tendsto (fun d => J d^7*ratio v X Y w d) atTop (𝓝 (1/16)) := by
  rw [←drift_factor]
  apply ratio_limit hv hx hw
  apply (signed_distance hv hy h).abs.congr'
  filter_upwards with d
  rw [abs_mul,abs_mul,abs_delta,one_mul,abs_of_pos (pow_pos (J_pos d) _)]

theorem ratio_six (hv : v=1 ∨ v=2) (hx : Tendsto X atTop (𝓝 lam))
    (hy : Tendsto Y atTop (𝓝 mu)) (hw : Tendsto w atTop (𝓝 lam)) (h : SmallError Y β) :
    Tendsto (fun d => J d^6*ratio v X Y w d) atTop (𝓝 (|β-1/8|/2)) := by
  rw [←other_factor]
  apply ratio_limit hv hx hw
  apply (distance_second hv hy h).abs.congr'
  filter_upwards with d
  rw [abs_mul,abs_of_pos (pow_pos (J_pos d) _)]







end

end ExactResults.TargetDistance
