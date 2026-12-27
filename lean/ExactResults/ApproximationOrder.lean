module

public import ExactResults.BlockBound

/-!
# Reciprocal irrationality exponent

The numerator is an arbitrary integer and the positive denominator is
unbounded. We use the reciprocal of the real supremum for bounded orders
and zero for unbounded orders, with a separate proof of the latter case.
The exponent two is attained for every irrational centre.
-/

@[expose] public section

namespace ExactResults.ApproximationOrder

open Real Finset DivisorBlocks BlockBound

noncomputable section

def orders (α : ℝ) : Set ℝ :=
  {v | ∀ Q : ℕ, ∃ q : ℕ, 0 < q ∧ Q ≤ q ∧ ∃ p : ℤ, |α-(p:ℝ)/q| < (q:ℝ)^(-v)}

open scoped Classical in
def rho (α : ℝ) : ℝ := if BddAbove (orders α) then 1/sSup (orders α) else 0

variable {α a b v : ℝ} {q : ℕ}

lemma gap_pos (hα : Irrational α) (q : ℕ) : 0 < gap α q :=
  abs_pos.mpr (sub_ne_zero.mpr (hα.ne_rat _))

lemma gap_min (α : ℝ) (hq : 0 < q) (p : ℤ) : gap α q ≤ |α-(p:ℝ)/q| := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < q)
  rw [←offset_abs,offset_eq α hq]
  apply (round_le ((q:ℝ)*α) p).trans_eq
  rw [show (q:ℝ)*α-(p:ℝ)=(q:ℝ)*(α-(p:ℝ)/q) by field_simp,abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<q)]

lemma two_mem (hα : Irrational α) : 2 ∈ orders α := by
  intro Q
  obtain ⟨j,hj,hmin⟩ := exists_min_image (Icc 1 (Q+1)) (fun i => |offset α i|)
    ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  have ht := abs_pos.mpr (offset_ne hα (mem_Icc.mp hj).1)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/|offset α j|)
  have hn' : 0 < n := by exact_mod_cast (lt_trans (by positivity) hn : (0:ℝ)<n)
  obtain ⟨q,hq,hqn,hb⟩ := Real.exists_nat_abs_mul_sub_round_le α hn'
  rw [←offset_eq α hq] at hb
  have h₁ : Q ≤ q := by
    by_contra! h
    have he := (hmin q (mem_Icc.mpr ⟨hq,by omega⟩)).trans hb
    rw [le_div_iff₀ (by positivity)] at he
    rw [div_lt_iff₀ ht] at hn
    nlinarith
  refine ⟨q,hq,h₁,round ((q:ℝ)*α),?_⟩
  rw [←frac_cast,Real.rpow_neg (by positivity),Real.rpow_two,←one_div,lt_div_iff₀ (by positivity)]
  rw [offset_abs] at hb
  have h₂ : (q:ℝ) < (n:ℝ)+1 := by linarith [show (q:ℝ) ≤ n by exact_mod_cast hqn]
  have h₃ := hb.trans_lt (one_div_lt_one_div_of_lt (by positivity) h₂)
  rw [lt_div_iff₀ (by positivity)] at h₃
  change gap α q * (q:ℝ)^2 < 1
  linarith

lemma orders_mono (hv : v ∈ orders α) (ha : a ≤ v) : a ∈ orders α := by
  intro Q
  obtain ⟨q,hq,hQ,p,hp⟩ := hv Q
  refine ⟨q,hq,hQ,p,hp.trans_le ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (neg_le_neg ha)

lemma sup_ge (hα : Irrational α) (h : BddAbove (orders α)) : 2 ≤ sSup (orders α) :=
  le_csSup h (two_mem hα)

lemma rho_bounded (h : BddAbove (orders α)) : rho α=1/sSup (orders α) := by
  rw [rho,ite_eq_left h]

lemma rho_unbounded (h : ¬ BddAbove (orders α)) : rho α=0 := by
  rw [rho,ite_eq_right h]

theorem rho_range (hα : Irrational α) : 0 ≤ rho α ∧ rho α ≤ 1/2 := by
  by_cases h : BddAbove (orders α)
  · rw [rho_bounded h]
    have he := sup_ge hα h
    have : 0 < sSup (orders α) := by linarith
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) he⟩
  · rw [rho_unbounded h]
    norm_num

lemma zero_iff (hα : Irrational α) : rho α=0 ↔ ¬ BddAbove (orders α) := by
  refine ⟨fun he h => ?_,rho_unbounded⟩
  have : 0 < sSup (orders α) := by linarith [sup_ge hα h]
  rw [rho_bounded h] at he
  exact (by positivity : (0:ℝ)<1/sSup (orders α)).ne' he

lemma below_order (hα : Irrational α) (hb : rho α < b) : 1/b ∈ orders α := by
  by_cases h : BddAbove (orders α)
  · have ht : 0 < sSup (orders α) := by linarith [sup_ge hα h]
    rw [rho_bounded h] at hb
    have hu : 0 < b := (by positivity : 0 < 1/sSup (orders α)).trans hb
    have hg : 1/b < sSup (orders α) := by
      rw [div_lt_iff₀ ht] at hb
      rw [div_lt_iff₀ hu,mul_comm]
      exact hb
    obtain ⟨x,hx,hl⟩ := (lt_csSup_iff h ⟨2,two_mem hα⟩).mp hg
    exact orders_mono hx hl.le
  · obtain ⟨x,hx,hl⟩ := not_bddAbove_iff.mp h (1/b)
    exact orders_mono hx hl.le

lemma above_order (hα : Irrational α) (ha : 0 < a) (hl : a < rho α) :
    1/a ∉ orders α := by
  intro hx
  by_cases h : BddAbove (orders α)
  · have ht : 0 < sSup (orders α) := by linarith [sup_ge hα h]
    rw [rho_bounded h,lt_div_iff₀ ht] at hl
    have hb := le_csSup h hx
    rw [div_le_iff₀ ha] at hb
    linarith
  · rw [rho_unbounded h] at hl
    linarith

def uniform (α v K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ r : ℚ, 1 ≤ K * ((r.den:ℝ)^v * |α-(r:ℝ)|)

lemma uniform_of_not_mem (hα : Irrational α) (hv : v ∉ orders α) :
    ∃ K, uniform α v K := by
  change ¬ (∀ Q : ℕ, ∃ q : ℕ, 0 < q ∧ Q ≤ q ∧ ∃ p : ℤ,
    |α-(p:ℝ)/q| < (q:ℝ)^(-v)) at hv
  push Not at hv
  obtain ⟨Q,hQ⟩ := hv
  let cost (d : ℕ) := 1/((d:ℝ)^v * gap α d)
  obtain ⟨j,_,hj⟩ := exists_max_image (Icc 1 (Q+1)) cost
    ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  let K := max 1 (cost j)
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K,hk,fun r => ?_⟩
  have hd := r.den_pos
  have he : 0 < (r.den:ℝ)^v := by positivity
  by_cases h : Q ≤ r.den
  · have ht := hQ _ hd h r.num
    rw [Real.rpow_neg (by positivity),←one_div,div_le_iff₀ he,←Rat.cast_def] at ht
    have ht' : 1 ≤ (r.den:ℝ)^v * |α-(r:ℝ)| := by rwa [mul_comm]
    exact ht'.trans (le_mul_of_one_le_left (by positivity) hk)
  · have hh : cost r.den ≤ K :=
      (hj _ (mem_Icc.mpr ⟨hd,by omega⟩)).trans (le_max_right _ _)
    have hf := gap_pos hα r.den
    unfold cost at hh
    rw [div_le_iff₀ (by positivity)] at hh
    apply hh.trans
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ he.le) (by linarith)
    rw [Rat.cast_def r]
    exact gap_min α hd _

end

end ExactResults.ApproximationOrder
