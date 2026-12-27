module

public import ExactResults.ApproximationOrder
public import ExactResults.BlockSum
public import ExactResults.ResonantBlock

/-!
# Dyadic and off-resonance bounds from a uniform approximation inequality

We split at a denominator of size t^a. For the complete sum t is the
observation time. Away from one resonant fraction of denominator q the
same comparison works with t = (2q)^(1/(1-a)). At a = 0 the large
denominator branch applies to every positive denominator.
-/

@[expose] public section

namespace ExactResults.PowerEnvelope

open Real Finset DivisorBlocks BlockBound ResonantBlock FractionBins ApproximationOrder

noncomputable section

def admissible (α a K : ℝ) : Prop :=
  1 ≤ K ∧ 0 ≤ a ∧ a ≤ 1/2 ∧ (a=0 ∨ uniform α (1/a) K)

def gamma (a : ℝ) := (1-2*a)/(1-a)
def rate (a : ℝ) := 3/2*(1-2*a)

variable {α a K t : ℝ} {q N d : ℕ}

lemma admissible_zero (α : ℝ) : admissible α 0 1 :=
  ⟨le_rfl,le_rfl,by norm_num,Or.inl rfl⟩

lemma admissible_lt (hα : Irrational α) (ha : 0 ≤ a) (hl : a < rho α) :
    ∃ K, admissible α a K := by
  rcases ha.eq_or_lt with h|h
  · subst a
    exact ⟨1,admissible_zero α⟩
  obtain ⟨K,hK⟩ := uniform_of_not_mem hα (above_order hα h hl)
  exact ⟨K,hK.1,ha,hl.le.trans (rho_range hα).2,Or.inr hK⟩

lemma gamma_ge (ha : a ≤ 1/2) : 0 ≤ gamma a :=
  div_nonneg (by linarith) (by linarith)

lemma reduced_approx (hn : 0 < N) (hK : uniform α (1/a) K) (q : ℕ) :
    reduced α N q ≤ K*((nearest α q).den:ℝ)^(1/a-2) := by
  let r := nearest α q
  have hr := r.den_pos
  have hd : 0 < (r.den:ℝ) := by positivity
  have hm : 0 < max (1/(N:ℝ)) (gap α q) := lt_max_of_lt_left (by positivity)
  have hk : 0 < K := by linarith [hK.1]
  have hu : 1 ≤ K*((r.den:ℝ)^(1/a)*gap α q) := hK.2 r
  have he := hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_max_right (1/(N:ℝ)) (gap α q)) (by positivity : 0 ≤ (r.den:ℝ)^(1/a))) hk.le)
  change 1/((r.den:ℝ)^2 * max (1/(N:ℝ)) (gap α q)) ≤ K*(r.den:ℝ)^(1/a-2)
  rw [Real.rpow_sub hd,Real.rpow_two]
  field_simp
  linarith

lemma reduced_cut (hn : 0 < N) (hK : admissible α a K) (ht : 1 ≤ t)
    (hlarge : t^a ≤ ((nearest α q).den:ℝ) → reduced α N q ≤ t^(1-2*a)) :
    reduced α N q ≤ K*t^(1-2*a) := by
  obtain ⟨hk,ha,hb,hv⟩ := hK
  have ht' : 0 < t := by linarith
  rcases le_or_gt (t^a) ((nearest α q).den:ℝ) with h|h
  · exact (hlarge h).trans (le_mul_of_one_le_left (by positivity) hk)
  have hp : 0 < a := by
    by_contra! hf
    rw [le_antisymm hf ha,Real.rpow_zero] at h
    exact (not_lt_of_ge (by exact_mod_cast (nearest α q).den_pos)) h
  apply (reduced_approx hn (hv.resolve_left hp.ne') q).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  have hu : 0 ≤ 1/a-2 := by
    rw [sub_nonneg,le_div_iff₀ hp]
    linarith
  apply (Real.rpow_le_rpow (by positivity) h.le hu).trans_eq
  rw [←Real.rpow_mul ht'.le,show a*(1/a-2)=1-2*a by field_simp]

lemma reduced_time (hn : 0 < N) (hK : admissible α a K) (q : ℕ) :
    reduced α N q ≤ K*(N:ℝ)^(1-2*a) := by
  apply reduced_cut hn hK (by exact_mod_cast hn)
  intro h
  apply (reach_time hn (nearest α q).den_pos (gap α q)).trans
  rw [Real.rpow_sub (by positivity),Real.rpow_one,mul_comm (2:ℝ) a,
    Real.rpow_mul (by positivity),Real.rpow_two]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) h 2)

variable {C : ℝ}

lemma separated_reach (hn : 0 < N) (hq : 0 < q) (h : nearest α d ≠ nearest α q)
    (hc : 1 ≤ C) (hu : (N:ℝ)*gap α q ≤ C) :
    reduced α N d ≤ 2*((q:ℝ)*C)/(nearest α d).den := by
  let r := nearest α d
  let s := nearest α q
  let w := max (1/(N:ℝ)) (gap α d)
  have hw : 0 < w := lt_max_of_lt_left (by positivity)
  have hr := r.den_pos
  have hs := s.den_pos
  have hc' : 0 < C := by linarith
  have hf : |(r:ℝ)-(s:ℝ)| ≤ 2*C*w := by
    have h₁ : |(r:ℝ)-α| ≤ w := by rw [abs_sub_comm]; exact le_max_right _ _
    have h₂ : |α-(s:ℝ)| ≤ C*w := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) hc'.le)
      rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
      exact hu
    linarith [abs_sub_le (r:ℝ) α (s:ℝ),le_mul_of_one_le_left hw.le hc]
  have hd : (s.den:ℝ) ≤ q := by exact_mod_cast den_le α hq
  have he := (separation r s h).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hd (by positivity)) hf (abs_nonneg _) (by positivity))
  change 1/((r.den:ℝ)^2*w) ≤ 2*((q:ℝ)*C)/r.den
  field_simp
  linarith

lemma reduced_other (hn : 0 < N) (hq : 0 < q) (hK : admissible α a K)
    (h : nearest α d ≠ nearest α q) (hc : 1 ≤ C) (hu : (N:ℝ)*gap α q ≤ C) :
    reduced α N d ≤ K*(2*((q:ℝ)*C))^gamma a := by
  have hc' : 0 < C := by linarith
  have hqc := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq : (1:ℝ) ≤ q) hc
  let t := (2*((q:ℝ)*C))^(1/(1-a))
  have ha := hK.2.2.1
  have hp : 0 < 1-a := by linarith
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith)
    (by positivity)
  have ht' : 0 < t := by linarith
  have he : (2*((q:ℝ)*C))^gamma a=t^(1-2*a) := by
    unfold t gamma
    rw [←Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hx : 2*((q:ℝ)*C)=t^(1-2*a)*t^a := by
    rw [←Real.rpow_add ht']
    unfold t
    rw [←Real.rpow_mul (by positivity),show 1/(1-a)*(1-2*a+a)=1 by field_simp; ring,
      Real.rpow_one]
  rw [he]
  apply reduced_cut hn hK ht
  intro hl
  apply (separated_reach hn hq h hc hu).trans
  have hd := (nearest α d).den_pos
  rw [div_le_iff₀ (by positivity),hx]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

def dy (l : ℕ) : ℝ := ((2^l : ℕ):ℝ)
def sample (α : ℝ) (l : ℕ) := S α (2^l)
def loss (a b : ℝ) := 3/2*(b*gamma a)

lemma dy_eq (l : ℕ) : dy l=(2:ℝ)^l := by unfold dy; push_cast; rfl
lemma dy_ge (l : ℕ) : 1 ≤ dy l := by rw [dy_eq]; exact one_le_pow₀ (by norm_num)
lemma dy_pos (l : ℕ) : 0 < dy l := lt_of_lt_of_le (by norm_num) (dy_ge l)

lemma gain_pow (ht : 0 < t) (u : ℝ) : gain (t^u)=t^(3/2*u) := by
  rw [gain,Real.sqrt_eq_rpow,←Real.rpow_mul ht.le,←Real.rpow_add ht]
  congr 1
  ring

lemma general_upper (hα : Irrational α) (hK : admissible α a K)
    (hn : 0 < N) {l : ℕ} (hL : N ≤ 2^l) :
    |S α N| ≤ 480*gain K*((l:ℝ)+1)^3*(N:ℝ)^rate a := by
  have hk := hK.1
  have hh : 1 ≤ K * (N:ℝ)^(1-2*a) :=
    one_le_mul_of_one_le_of_one_le hk
      (Real.one_le_rpow (by exact_mod_cast hn) (by linarith [hK.2.2.1]))
  have hs : Icc 1 N ⊆ Icc 1 (2^l) := Icc_subset_Icc_right hL
  rw [expansion α hn]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (BlockSum.subset_bound hα hn _ hs hh fun q _ => reduced_time hn hK q).trans_eq
  rw [gain_mul (by linarith : 0 ≤ K),gain_pow (by positivity : 0 < (N:ℝ)),rate]
  ring

theorem global_bound (hα : Irrational α) (hK : admissible α a K) (l : ℕ) :
    |sample α l| ≤ 480*gain K*((l:ℝ)+1)^3*dy l^rate a :=
  general_upper hα hK (by positivity : 0 < 2^l) le_rfl

variable {b : ℝ}

lemma general_main {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hq : 0 < q) (he : (q:ℝ) ≤ 8*t^b) :
    t^rate b/(c*512) ≤ gain t/(c*(q:ℝ)^3) := by
  have hx : t^rate b=gain t/(t^b)^3 := by
    rw [rate,show 3/2*(1-2*b)=3/2*1-b*(↑(3:ℕ):ℝ) by norm_num; ring,
      Real.rpow_sub ht,Real.rpow_mul_natCast ht.le,←gain_pow ht,Real.rpow_one]
  rw [hx,div_div]
  apply div_le_div_of_nonneg_left (gain_nonneg ht.le) (by positivity)
  have h := pow_le_pow_left₀ (by positivity) he 3
  linarith [mul_le_mul_of_nonneg_left h hc.le]

lemma range_error (hα : Irrational α) (hK : admissible α a K)
    (hq : 0 < q) (hn : 0 < N) (hc : 1 ≤ C) (he : (q:ℝ)*C ≤ 8*(N:ℝ)^b)
    (hu : (N:ℝ)*gap α q ≤ C) {l : ℕ} (hL : N ≤ 2^l) :
    ∑ d ∈ others α N (nearest α q), |block α N d| ≤
      480*gain (K*16^gamma a)*((l:ℝ)+1)^3*(N:ℝ)^loss a b := by
  have hk := hK.1
  have hg := gamma_ge hK.2.2.1
  have hd : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < K := by linarith
  have hqc := one_le_mul_of_one_le_of_one_le hd hc
  have hc' : 0 < C := by linarith
  have ha : 1 ≤ K*(2*((q:ℝ)*C))^gamma a :=
    one_le_mul_of_one_le_of_one_le hk (Real.one_le_rpow (by linarith) hg)
  have hw : K*(2*((q:ℝ)*C))^gamma a ≤ K*16^gamma a * (N:ℝ)^(b*gamma a) := by
    rw [Real.rpow_mul (Nat.cast_nonneg N),mul_assoc,←Real.mul_rpow (by norm_num)
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact Real.rpow_le_rpow (by positivity) (by linarith) hg
  have hs : others α N (nearest α q) ⊆ Icc 1 (2^l) := by
    intro d h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨h₁,h₂.trans hL⟩
  apply (BlockSum.subset_bound hα hn _ hs ha
    (fun _ hd => reduced_other hn hq hK (mem_filter.mp hd).2 hc hu)).trans
  apply (mul_le_mul_of_nonneg_left (gain_mono (by positivity) hw)
    (by positivity : (0:ℝ) ≤ 480*((l:ℝ)+1)^3)).trans_eq
  rw [gain_mul (by positivity : 0 ≤ K*16^gamma a),gain_pow (by positivity : (0:ℝ)<N),loss]
  ring

lemma general_error (hα : Irrational α) (hK : admissible α a K)
    (hq : 0 < q) (hn : 0 < N) (he : (q:ℝ) ≤ 8*(N:ℝ)^b)
    (hu : (N:ℝ)*gap α q ≤ 1) {l : ℕ} (hL : N ≤ 2^l) :
    ∑ d ∈ others α N (nearest α q), |block α N d| ≤
      480*gain (K*16^gamma a)*((l:ℝ)+1)^3*(N:ℝ)^loss a b := by
  exact range_error hα hK hq hn (le_refl 1) (by rwa [mul_one]) hu hL

variable {l : ℕ}

theorem competing_bound (hα : Irrational α) (hK : admissible α a K)
    (hq : 0 < q) (hn : 8*q ≤ 2^l) (he : (q:ℝ) ≤ 8*dy l^b)
    (hl : 1/8 ≤ dy l*gap α q) (hu : dy l*gap α q ≤ 1/4) :
    dy l^rate b/262144 ≤ |sample α l| +
      480*gain (K*16^gamma a)*((l:ℝ)+1)^3*dy l^loss a b := by
  rw [show (262144:ℝ)=512*512 by norm_num]
  apply (general_main (dy_pos l) (by norm_num) hq he).trans
  apply (main_and_error hq hn hl hu).trans
  exact add_le_add le_rfl (general_error hα hK hq (by positivity) he
    (hu.trans (by norm_num)) le_rfl)

end

end ExactResults.PowerEnvelope
