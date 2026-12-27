module

public import ExactResults.DriftHeight
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Heights along the two exceptional families

We keep the sign oscillation explicit. Normalizing by the Pell coordinate J
gives ordinary limits, without a choice of parity subsequence.
-/

@[expose] public section

namespace ExactResults.PellGrowth

open Filter Topology Real PellIndex DriftFamilies PellSquare DriftHeight

noncomputable section

def J (d : ℕ) : ℝ := (term d).re
def Q (d : ℕ) : ℝ := (term d).im
def delta (v : ℤ) (d : ℕ) : ℝ := signAt d v
def idx (v : ℤ) (d : ℕ) := (level d v).toNat
def N (v : ℤ) (d : ℕ) : ℝ := idx v d
def P (v : ℤ) (d : ℕ) : ℝ := numer d v
def Dn (v : ℤ) (d : ℕ) : ℝ := denom d v
def frac (v : ℤ) (d : ℕ) := P v d / Dn v d
def H (v : ℤ) (d : ℕ) : ℝ := height (numer d v) (denom d v)
def c : ℝ := √2/2
def rate (v : ℤ) : ℝ := (v:ℝ)*B*c
def U (d : ℕ) := Q d / J d
def u (v : ℤ) (d : ℕ) := delta v d / J d
def R (v : ℤ) (d : ℕ) := N v d / J d^2
def sizeRatio (v : ℤ) (d : ℕ) := Dn v d^2 / J d^3

variable {v : ℤ}

lemma J_pos (d : ℕ) : 0 < J d := by unfold J; exact_mod_cast (term_pos d).1
lemma Q_pos (d : ℕ) : 0 < Q d := by unfold Q; exact_mod_cast (term_pos d).2
lemma c_pos : 0 < c := by unfold c; positivity
lemma c_sq : c^2 = 1/2 := by
  rw [c,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma v_pos (hv : v=1 ∨ v=2) : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
lemma rate_pos (hv : v=1 ∨ v=2) : 0 < rate v := mul_pos (mul_pos (v_pos hv) B_pos) c_pos

lemma denom_pos (hv : v=1 ∨ v=2) (d : ℕ) : 0 < Dn v d := by
  unfold Dn
  exact_mod_cast (realization d hv).1

lemma delta_cases (v : ℤ) (d : ℕ) : delta v d=1 ∨ delta v d= -1 := by
  unfold delta
  exact_mod_cast sign_alt d v

lemma delta_sq (v : ℤ) (d : ℕ) : delta v d ^ 2 = 1 := by
  rcases delta_cases v d with h|h <;> norm_num [h]

lemma abs_delta (v : ℤ) (d : ℕ) : |delta v d|=1 := by
  rcases delta_cases v d with h|h <;> norm_num [h]

lemma n_eq (v : ℤ) (d : ℕ) : N v d = Q d * (J d-delta v d) := by
  have hj := (term_pos d).1
  have hs := sign_alt d v
  have hh : 0 ≤ level d v := mul_nonneg (term_pos d).2.le (by omega)
  rw [N,idx,←Int.cast_natCast,Int.toNat_of_nonneg hh,level]
  push_cast
  rfl

lemma n_pos (v : ℤ) {d : ℕ} (hd : 0 < d) : 0 < N v d := by
  have h := level_pos hd v
  rw [N,idx]
  exact_mod_cast (show 0 < (level d v).toNat by omega)

lemma j_bound (d : ℕ) : (d:ℝ)+1 ≤ J d := by
  have hb : (d:ℤ)+1 ≤ (term d).re := by
    induction d with
    | zero => decide
    | succ i ih =>
      rw [step_re]
      have := term_pos i
      omega
  unfold J
  exact_mod_cast hb

theorem J_top : Tendsto J atTop atTop :=
  tendsto_atTop_mono (fun d => le_trans (le_add_of_nonneg_right zero_le_one) (j_bound d))
    tendsto_natCast_atTop_atTop

lemma J_inv : Tendsto (fun d => (J d)⁻¹) atTop (𝓝 0) := J_top.inv_tendsto_atTop

lemma small_sign (v : ℤ) : Tendsto (u v) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using J_inv.neg) J_inv
  · filter_upwards with d
    have hh := delta_cases v d
    rw [u,div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_right (show -1 ≤ delta v d by rcases hh with h|h <;> linarith)
      (inv_nonneg.mpr (J_pos d).le)]
  · filter_upwards with d
    rw [u,div_eq_mul_inv]
    have hh := delta_cases v d
    nlinarith [mul_le_mul_of_nonneg_right (show delta v d ≤ 1 by rcases hh with h|h <;> linarith)
      (inv_nonneg.mpr (J_pos d).le)]


lemma pell_real (d : ℕ) : J d ^ 2+1=2*Q d ^ 2 := by
  unfold J Q
  exact_mod_cast pell d

lemma u_positive (d : ℕ) : 0 < U d := div_pos (Q_pos d) (J_pos d)

lemma U_sq (d : ℕ) : U d ^ 2=(1+((J d)⁻¹)^2)/2 := by
  have h := J_pos d
  rw [U,div_pow]
  field_simp
  nlinarith [pell_real d]

lemma U_lim : Tendsto U atTop (𝓝 c) := by
  have hh := ((tendsto_const_nhds (x:=(1:ℝ)) |>.add (J_inv.pow 2)).div_const 2).sqrt
  rw [show √(((1:ℝ)+0^2)/2)=c by rw [show ((1:ℝ)+0^2)/2=c^2 by rw [c_sq];norm_num,
    Real.sqrt_sq c_pos.le]] at hh
  apply hh.congr'
  filter_upwards with d
  rw [←U_sq, Real.sqrt_sq (u_positive d).le]

lemma R_eq (v : ℤ) (d : ℕ) : R v d=U d*(1-u v d) := by
  have h := J_pos d
  rw [R,U,u,n_eq]
  field_simp

theorem n_ratio (v : ℤ) : Tendsto (R v) atTop (𝓝 c) := by
  have he := U_lim.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub (small_sign v))
  simpa only [R_eq,show R v = fun d => U d*(1-u v d) from funext (R_eq v),
    sub_zero,mul_one] using he

theorem J_pow_top (k : ℕ) (hk : k ≠ 0) : Tendsto (fun d => J d ^ k) atTop atTop :=
  (tendsto_pow_atTop hk).comp J_top

theorem n_top (v : ℤ) : Tendsto (N v) atTop atTop := by
  apply ((n_ratio v).pos_mul_atTop c_pos (J_pow_top 2 (by decide))).congr'
  filter_upwards with d
  exact div_mul_cancel₀ _ (pow_ne_zero _ (J_pos d).ne')

theorem index_top (v : ℤ) : Tendsto (idx v) atTop atTop := by
  refine tendsto_atTop.2 (fun m => ?_)
  filter_upwards [(n_top v).eventually (eventually_ge_atTop (m:ℝ))] with d hd
  unfold N at hd
  exact_mod_cast hd

lemma n_cast (v : ℤ) {d : ℕ} (hd : 0 < d) : N v d = ((level d v:ℤ):ℝ) := by
  rw [N,idx,←Int.cast_natCast,Int.toNat_of_nonneg (level_pos hd v).le]

lemma four_sq (hv : v=1 ∨ v=2) {d : ℕ} (hd : 0 < d) :
    4*Dn v d ^ 2 = (v:ℝ)*(4*(J d+Q d)*N v d+J d+2*Q d+delta v d) := by
  have he := (height_formula hd hv).2
  rw [n_cast v hd]
  unfold Dn J Q delta
  exact_mod_cast he

lemma size_eq (hv : v=1 ∨ v=2) {d : ℕ} (hd : 0 < d) :
    sizeRatio v d = (v:ℝ)*((1+U d)*R v d+(1+2*U d+u v d)*((J d)⁻¹)^2/4) := by
  have h := J_pos d
  rw [sizeRatio,U,u,R]
  field_simp
  linear_combination four_sq hv hd

theorem size_lim (hv : v=1 ∨ v=2) :
    Tendsto (sizeRatio v) atTop (𝓝 (rate v)) := by
  have one := tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))
  have he := (((one.add U_lim).mul (n_ratio v)).add
    ((((one.add (U_lim.const_mul 2)).add (small_sign v)).mul (J_inv.pow 2)).div_const 4)).const_mul (v:ℝ)
  rw [show (v:ℝ)*((1+c)*c+(1+2*c+0)*0^2/4)=rate v by rw [rate,B_eq,c];ring] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (size_eq hv hd).symm

lemma height_value (hv : v=1 ∨ v=2) {d : ℕ} (hd : 0 < d) : H v d = Dn v d := by
  unfold H Dn
  rw [(height_formula hd hv).1]

lemma H_pos (hv : v=1 ∨ v=2) (d : ℕ) : 0 < H v d := by
  apply lt_of_lt_of_le (denom_pos hv d)
  unfold Dn H
  exact_mod_cast le_max_right |numer d v| (denom d v)

lemma p_le (hv : v=1 ∨ v=2) {d : ℕ} (hd : 0 < d) : P v d ≤ Dn v d := by
  unfold P Dn
  have hh : numer d v ≤ denom d v := le_trans (le_abs_self _)
    ((max_eq_right_iff.mp (height_formula hd hv).1))
  exact_mod_cast hh

theorem H_ratio (hv : v=1 ∨ v=2) :
    Tendsto (fun d => H v d^2/J d^3) atTop (𝓝 (rate v)) := by
  apply (size_lim hv).congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [height_value hv hd,sizeRatio]

theorem H_top (hv : v=1 ∨ v=2) : Tendsto (H v) atTop atTop := by
  have hh : Tendsto (fun d => H v d ^ 2) atTop atTop := by
    apply ((H_ratio hv).pos_mul_atTop (rate_pos hv) (J_pow_top 3 (by decide))).congr'
    filter_upwards with d
    exact div_mul_cancel₀ _ (pow_ne_zero _ (J_pos d).ne')
  refine tendsto_atTop.2 (fun m => ?_)
  filter_upwards [hh.eventually (eventually_ge_atTop (m^2))] with d hd
  nlinarith [H_pos hv d]

theorem Dn_top (hv : v=1 ∨ v=2) : Tendsto (Dn v) atTop atTop := by
  apply (H_top hv).congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact height_value hv hd






end

end ExactResults.PellGrowth
