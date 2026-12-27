module

public import ExactResults.PhaseRounding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A uniform integral approximation on the actual grid

We compare the sine integral with the left endpoint sum on a mesh of
width h. The last interval may cross 1. Summing the drop of the square
root telescopes, so the final bound is linear in h.
-/

@[expose] public section

namespace ExactResults.KernelIntegral

open Real Finset RieszBump StrideEstimate DivisorBlocks BlockBound ResonantBlock PhaseRounding
open MeasureTheory intervalIntegral

noncomputable section

def root (x : ℝ) := √(1-x)
def integrand (t x : ℝ) := x*root x*sin (2*π*t*x)
def transform (t : ℝ) := ∫ x in (0:ℝ)..1, integrand t x

variable {x y z t h : ℝ} {N q : ℕ}

lemma root_ge (x : ℝ) : 0 ≤ root x := Real.sqrt_nonneg _

lemma root_anti (h : x ≤ y) : root y ≤ root x :=
  Real.sqrt_le_sqrt (by linarith)

lemma root_end (h : 1 ≤ x) : root x=0 :=
  Real.sqrt_eq_zero_of_nonpos (by linarith)

lemma root_start : root 0=1 := by simp [root]

lemma integrand_continuous (t : ℝ) : Continuous (integrand t) := by
  unfold integrand root
  exact (continuous_id.mul (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).mul
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))

lemma integrand_int (t a b : ℝ) : IntervalIntegrable (integrand t) volume a b :=
  (integrand_continuous t).intervalIntegrable a b

lemma integrand_end (t : ℝ) (h : 1 ≤ x) : integrand t x=0 := by
  rw [integrand,root_end h,mul_zero,zero_mul]

lemma bump_unit (hx : 0 ≤ x) : x*root x ≤ 1 := by
  rcases le_total x 1 with he|he
  · exact (mul_le_of_le_one_left (root_ge _) he).trans ((root_anti hx).trans_eq root_start)
  · rw [root_end he,mul_zero]
    norm_num

lemma product_error (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hx' : x ≤ 1) :
    |x*root x-y*root y| ≤ root x-root z+(z-x) := by
  have h₁ := mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr (root_anti hxy))
  have h₂ := root_anti hyz
  have h₃ : root y ≤ 1 := (root_anti (hx.trans hxy)).trans_eq root_start
  have h₄ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hxy)
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (root_anti hxy) hx,root_anti hxy]
  · linarith [mul_le_mul_of_nonneg_right hxy (root_ge y)]

lemma cell_error (ht : 0 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    |integrand t x - integrand t y| ≤ root x-root z + (1+8*t)*(z-x) := by
  have hs : |sin (2*π*t*x)-sin (2*π*t*y)| ≤ 8*t*(z-x) := by
    apply (Real.abs_sin_sub_sin_le _ _).trans
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hxy (by positivity)))]
    linarith [mul_le_mul_of_nonneg_left hyz (by positivity : 0 ≤ 2*π*t),
      mul_le_mul_of_nonneg_right Real.pi_le_four (mul_nonneg ht (sub_nonneg.mpr (hxy.trans hyz)))]
  rw [integrand,integrand,show x*root x*sin (2*π*t*x)-y*root y*sin (2*π*t*y)=
      (x*root x-y*root y)*sin (2*π*t*x)+
      (y*root y)*(sin (2*π*t*x)-sin (2*π*t*y)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg (hx.trans hxy) (root_ge y))]
  have hf := mul_le_of_le_one_right (abs_nonneg (x*root x-y*root y))
    (Real.abs_sin_le_one (2*π*t*x))
  have hg := mul_le_of_le_one_left (abs_nonneg (sin (2*π*t*x)-sin (2*π*t*y)))
    (bump_unit (hx.trans hxy))
  linarith [product_error hx hxy hyz hx']

lemma integral_cell (ht : 0 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ 1) (hxz : x ≤ z) :
    |(z-x)*integrand t x - ∫ y in x..z, integrand t y| ≤
      (root x-root z+(1+8*t)*(z-x))*(z-x) := by
  have he := integral_sub (a:=x) (b:=z) (f:=fun _ => integrand t x) intervalIntegrable_const
    (integrand_int t x z)
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  rw [←he,←Real.norm_eq_abs]
  conv_rhs => rhs; rw [←abs_of_nonneg (sub_nonneg.mpr hxz)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [Set.uIoc_of_le hxz] at hy
  rw [Real.norm_eq_abs]
  exact cell_error ht hx hx' hy.1.le hy.2

lemma beyond_one (t : ℝ) (hz : 1 ≤ z) :
    (∫ x in (0:ℝ)..z, integrand t x) = transform t := by
  have he : (∫ x in (1:ℝ)..z, integrand t x)=0 := by
    have hh : Set.EqOn (integrand t) (fun _ => (0:ℝ)) (Set.uIcc 1 z) := by
      rw [Set.uIcc_of_le hz]
      exact fun _ hx => integrand_end _ hx.1
    rw [integral_congr hh]
    simp
  rw [←integral_add_adjacent_intervals (integrand_int t 0 1) (integrand_int t 1 z),he,add_zero]
  rfl

def mesh (h : ℝ) (i : ℕ) := (i:ℝ)*h
def approx (t h : ℝ) (L : ℕ) := h*∑ i ∈ range (L+1), integrand t (mesh h i)

lemma mesh_step (h : ℝ) (i : ℕ) : mesh h (i+1)-mesh h i=h := by
  simp only [mesh,Nat.cast_add,Nat.cast_one]
  ring

lemma integral_mesh (t h : ℝ) (L : ℕ) (hL : 1 ≤ mesh h (L+1)) :
    (∑ i ∈ range (L+1), ∫ x in mesh h i..mesh h (i+1), integrand t x) =
      transform t := by
  rw [sum_integral_adjacent_intervals (fun i _ => integrand_int t _ _),
    show mesh h 0 = 0 by simp [mesh],beyond_one _ hL]

lemma mesh_error (ht : 0 ≤ t) (hh : 0 ≤ h) (he : h ≤ 1) {L : ℕ} (hl : mesh h L ≤ 1) (hL : 1 ≤ mesh h (L+1)) :
    |approx t h L - transform t| ≤ (3+16*t)*h := by
  have hs : ∑ i ∈ range (L+1), (root (mesh h i)-root (mesh h (i+1))) = 1 := by
    rw [sum_range_sub' (fun i => root (mesh h i)),show mesh h 0=0 by simp [mesh],
      root_start,root_end hL,sub_zero]
  rw [approx,mul_sum,←integral_mesh t h L hL,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range (L+1), (root (mesh h i)-root (mesh h (i+1))+(1+8*t)*h)*h := by
      apply sum_le_sum
      intro i hi
      have hu : mesh h i ≤ 1 := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) hh).trans hl
      have hx : mesh h i ≤ mesh h (i+1) := by linarith [mesh_step h i]
      have hy := integral_cell ht (show 0 ≤ mesh h i by unfold mesh; positivity) hu hx
      rwa [mesh_step] at hy
    _ ≤ _ := by
      rw [←sum_mul,sum_add_distrib,hs,sum_const,card_range,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hh
      have hw : ((L+1:ℕ):ℝ)*h ≤ 2 := by
        have hb := mesh_step h L
        change mesh h (L+1) ≤ 2
        linarith
      linarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ 1+8*t by positivity)]

lemma step_exact (N q m : ℕ) (hn : 0 < N) (t : ℝ) :
    gain (N:ℝ)*integrand ((N:ℝ)*t) (mesh ((q:ℝ)/N) m) =
      f N q m*sin (2*π*((q:ℝ)*t)*m) := by
  have hx : 2*π*((N:ℝ)*t)*mesh ((q:ℝ)/N) m = 2*π*((q:ℝ)*t)*m := by
    unfold mesh
    field_simp
  have hy : 1-mesh ((q:ℝ)/N) m=((N:ℝ)-q*m)/N := by
    unfold mesh
    field_simp
  have hz : √((N:ℝ)-q*m)=√(N:ℝ)*root (mesh ((q:ℝ)/N) m) := by
    rw [root,←Real.sqrt_mul (by positivity)]
    congr 1
    rw [hy]
    field_simp
  rw [gain,integrand,hx,f,bump,hz]
  unfold mesh
  field_simp

lemma wave_exact (hn : 0 < N) (hq : 0 < q) (t : ℝ) :
    wave N q ((q:ℝ)*t)/((N:ℝ)*q^2) =
      gain (N:ℝ)/(q:ℝ)^3*approx ((N:ℝ)*t) ((q:ℝ)/N) (N/q) := by
  rw [wave_short N hq]
  simp_rw [←step_exact N q _ hn t]
  rw [←mul_sum,approx]
  field_simp

theorem block_integral (α : ℝ) (hq : 0 < q) (hn : q ≤ N) :
    |signAt α (nearest α q)*block α N q -
      gain (N:ℝ)/(q:ℝ)^3*transform ((N:ℝ)*gap α q)| ≤
      ((3+16*((N:ℝ)*gap α q))*√(N:ℝ))/(q:ℝ)^2 := by
  have hp : 0 < N := by omega
  have he : (q:ℝ)/N ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact_mod_cast hn
  have h₁ : mesh ((q:ℝ)/N) (N/q) ≤ 1 := by
    rw [mesh,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.div_mul_le_self N q
  have h₂ : 1 ≤ mesh ((q:ℝ)/N) (N/q+1) := by
    rw [mesh,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ N hq).le
  have ht := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (by exact abs_nonneg _ : 0 ≤ gap α q)
  have hs := mesh_error ht (by positivity) he h₁ h₂
  have hg := gain_pos (by positivity : 0 < (N:ℝ))
  rw [sign_block,wave_exact hp hq,←mul_sub,abs_mul,abs_of_pos
    (by positivity : 0 < gain (N:ℝ)/(q:ℝ)^3)]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ gain (N:ℝ)/(q:ℝ)^3)).trans_eq
  unfold gain
  field_simp

end

end ExactResults.KernelIntegral
