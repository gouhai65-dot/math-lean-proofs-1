module

public import ExactResults.HeightExpansion
public import ExactResults.HeightExcess

/-!
# Attainment under the exact height cutoff

Within each exceptional family the sharp threshold is attained along one
parity. The proof provides coprime representatives, unbounded index and height,
eventual separation, and both limits on a single sequence.
-/

@[expose] public section

namespace ExactResults.ExceptionalCutoff

open Filter Topology Real DriftHeight DriftFamilies PellGrowth DriftCoordinate MovingTarget
  HeightExpansion HeightExcess

noncomputable section

def cutoff (v : ℤ) := √(v:ℝ) * (2:ℝ)^((1:ℝ)/8) * √B
def sample (v : ℤ) (i : ℕ) := 2*i+v.toNat
def Attains (v : ℤ) (X Y w : ℕ → ℝ) (C r b : ℝ) : Prop :=
  ∃ τ : ℕ → ℕ, StrictMono τ ∧
    (∀ i, 0 < τ i ∧ 0 < idx v (τ i) ∧ 0 < denom (τ i) v ∧
      IsCoprime (numer (τ i) v) (denom (τ i) v) ∧
      H v (τ i) ≤ C * (N v (τ i))^((3:ℝ)/4)) ∧
    Tendsto (fun i => idx v (τ i)) atTop atTop ∧
    Tendsto (fun i => H v (τ i)) atTop atTop ∧
    (∀ᶠ i in atTop, Separated v X Y w (τ i)) ∧
    Tendsto (fun i => E v X Y w (τ i)-r*h v (τ i)) atTop (𝓝 b) ∧
    Tendsto (fun i => E v X Y w (τ i)/h v (τ i)) atTop (𝓝 r)

variable {v : ℤ} {X Y w : ℕ → ℝ} {β : ℝ}

lemma sample_strict (v : ℤ) : StrictMono (sample v) := by
  intro i j hij
  unfold sample
  omega

lemma sample_pos (hv : v=1 ∨ v=2) (i : ℕ) : 0 < sample v i := by
  unfold sample
  omega

lemma sample_height (hv : v=1 ∨ v=2) (i : ℕ) :
    H v (sample v i) ≤ cutoff v * (N v (sample v i))^((3:ℝ)/4) := by
  have hd := sample_pos hv i
  rw [n_cast v hd]
  apply (boundary_parity hd hv).mpr
  exact ⟨i+v.toNat-1,by unfold sample; omega⟩

theorem height_lim (hv : v=1 ∨ v=2) :
    Tendsto (fun d => H v d / (N v d)^((3:ℝ)/4)) atTop (𝓝 (cutoff v)) := by
  have he := (L_lim hv).mul_const (cutoff v)
  rw [one_mul] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hp := v_pos hv
  have hb := B_pos
  have hc : 0 < cutoff v := by unfold cutoff; positivity
  rw [L,show limitHeight v (N v d)=cutoff v * (N v d)^((3:ℝ)/4) from rfl]
  field_simp

theorem attains_iff (hv : v=1 ∨ v=2) (C r b : ℝ)
    (hs : ∀ᶠ d in atTop, Separated v X Y w d)
    (he : Tendsto (fun d => E v X Y w d-r*h v d) atTop (𝓝 b))
    (hr : Tendsto (fun d => E v X Y w d/h v d) atTop (𝓝 r)) :
    Attains v X Y w C r b ↔ cutoff v ≤ C := by
  constructor
  · rintro ⟨τ,hτ,hh,_⟩
    apply le_of_tendsto ((height_lim hv).comp hτ.tendsto_atTop)
    filter_upwards with i
    obtain ⟨hd,_,_,_,hi⟩ := hh i
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (n_pos v hd) _)).mpr hi
  · intro hc
    have ht := (sample_strict v).tendsto_atTop
    refine ⟨sample v,sample_strict v,?_,(index_top v).comp ht,(H_top hv).comp ht,
      ht.eventually hs,he.comp ht,hr.comp ht⟩
    intro i
    have hd := sample_pos hv i
    have hn := n_pos v hd
    have hi : 0 < idx v (sample v i) := by unfold N at hn; exact_mod_cast hn
    obtain ⟨hq,hp,_⟩ := realization (sample v i) hv
    exact ⟨hd,hi,hq,hp,(sample_height hv i).trans
      (mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hn _).le)⟩

theorem resonant (hv : v=1 ∨ v=2) (hx : Tendsto X atTop (𝓝 lam))
    (hy : Tendsto Y atTop (𝓝 mu)) (hw : Tendsto w atTop (𝓝 lam)) (he : SmallError Y (1/8))
    (C : ℝ) :
    Attains v X Y w C (14/3) (log (16*(√2/((v:ℝ)*B))^((7:ℝ)/3))) ↔ cutoff v ≤ C := by
  obtain ⟨hs,hb,hr⟩ := seven hv hx hy hw he
  exact attains_iff hv C _ _ hs hb hr

theorem perturbed (hv : v=1 ∨ v=2) (hx : Tendsto X atTop (𝓝 lam))
    (hy : Tendsto Y atTop (𝓝 mu)) (hw : Tendsto w atTop (𝓝 lam))
    (he : SmallError Y β) (hb : β≠1/8) (C : ℝ) :
    Attains v X Y w C 4 (log (4/(B^2*(v:ℝ)^2*|β-1/8|))) ↔ cutoff v ≤ C := by
  obtain ⟨hs,ha,hr⟩ := six hv hx hy hw he hb
  exact attains_iff hv C _ _ hs ha hr

def rad (x : ℝ) := 2-2*x+x^2/4
def rootAt (s t : ℝ) := 1-t⁻¹/2+s*√(rad t⁻¹)
def step (b β : ℝ) (n : ℕ) := (n:ℝ)+b+β/n
def model (s b β : ℝ) (n : ℕ) := rootAt s (step b β n)

lemma root_value {s t : ℝ} (hs : s^2=1) (ht : 0 < t) (hr : 0 ≤ rad t⁻¹) :
    M (rootAt s t) = t := by
  have hq : (s*√(rad t⁻¹))^2=rad t⁻¹ := by rw [mul_pow,hs,one_mul,Real.sq_sqrt hr]
  have he : D (rootAt s t)+(rootAt s t+1)*t⁻¹=0 := by
    unfold D rootAt
    unfold rad at *
    linear_combination hq
  rw [←div_eq_mul_inv,←neg_eq_iff_add_eq_zero,eq_div_iff ht.ne'] at he
  have hp : D (rootAt s t) ≠ 0 := by
    intro hz
    rw [hz] at he
    have ha : rootAt s t= -1 := by linarith
    norm_num [ha,D] at hz
  rw [M,div_eq_iff hp]
  linarith

lemma step_top (b β : ℝ) : Tendsto (step b β) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (hn.atTop_add (tendsto_const_nhds (x:=b))).atTop_add
    ((tendsto_const_nhds (x:=β)).div_atTop hn)

theorem model_spec {s : ℝ} (hs : s^2=1) (b β : ℝ) :
    Tendsto (model s b β) atTop (𝓝 (1+s*√2)) ∧
    ∀ᶠ n : ℕ in atTop, M (model s b β n)=(n:ℝ)+b+β/n := by
  have ht := step_top b β
  have hi := ht.inv_tendsto_atTop
  have hr : Tendsto (fun n => rad (step b β n)⁻¹) atTop (𝓝 2) := by
    have he := ((tendsto_const_nhds (x:=(2:ℝ))).sub (hi.const_mul 2)).add ((hi.pow 2).div_const 4)
    rw [show (2:ℝ)-2*0+0^2/4=2 by norm_num] at he
    exact he
  constructor
  · have he := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hi.div_const 2)).add (hr.sqrt.const_mul s)
    rw [zero_div,sub_zero] at he
    exact he
  · filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hr.eventually_const_lt (by norm_num : (0:ℝ)<2)] with n hn hp
    exact root_value hs hn hp.le

theorem targets_exist (α β : ℝ) :
    ∃ X Y : ℕ → ℝ, Tendsto X atTop (𝓝 lam) ∧ Tendsto Y atTop (𝓝 mu) ∧
      (∀ᶠ n : ℕ in atTop, M (X n) = (n:ℝ)+(3-lam)/4+α/n) ∧
      (∀ᶠ n : ℕ in atTop, M (Y n) = (n:ℝ)+offset+β/n) ∧ QuadraticError Y β := by
  obtain ⟨hx,hX⟩ := model_spec (by norm_num : (1:ℝ)^2=1) ((3-lam)/4) α
  obtain ⟨hy,hY⟩ := model_spec (by norm_num : (-1:ℝ)^2=1) offset β
  rw [one_mul] at hx
  rw [neg_one_mul,←sub_eq_add_neg] at hy
  refine ⟨_,_,hx,hy,hX,hY,1,one_pos,?_⟩
  filter_upwards [hY] with n hn
  rw [err,hn,show (n:ℝ)+offset+β/n-n-offset-β/n=0 by ring,abs_zero]
  positivity





end

end ExactResults.ExceptionalCutoff
