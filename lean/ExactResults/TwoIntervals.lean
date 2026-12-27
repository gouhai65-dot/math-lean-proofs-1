module

public import ExactResults.PowerWindows

/-!
# Two negative intervals at the endpoint ratio

The first interval has ratio R exactly. A sample just outside it can be
followed by one strictly inside a second interval. The theorem requires
strict margins for this second step and uses the actual sine integral.
-/

@[expose] public section

namespace ExactResults.TwoIntervals

open Real Set Filter DivisorBlocks BlockBound KernelIntegral ApproximationOrder
open GridGrowth SampleTests RatioCriterion PowerWindows

noncomputable section

def follows (E : Set ℕ) (c R : ℝ) : Prop :=
  ∃ L : ℕ, ∀ N ∈ E, L ≤ N → ∃ P ∈ E, c*(N:ℝ) ≤ P ∧ (P:ℝ) ≤ R*(N:ℝ)

variable {E : Set ℕ} {T : Set ℝ} {a b c d e R α s : ℝ}

lemma compact_negative (hT : IsCompact T)
    (hneg : ∀ t ∈ T, 0 < t ∧ transform t < 0)
    (hE : ∀ᶠ x : ℝ in atTop, ∃ N ∈ E, (N:ℝ)/x ∈ T) :
    sees E (-1) := by
  obtain ⟨x,N,_,hn⟩ := hE.exists
  have h0 : T.Nonempty := ⟨_,hn⟩
  obtain ⟨l,hl,hmin⟩ := hT.exists_isMinOn h0 continuous_id.continuousOn
  obtain ⟨u,hu,hmax⟩ := hT.exists_isMaxOn h0 continuous_id.continuousOn
  have hc : Continuous (fun t : ℝ => -1*kernel t) :=
    continuous_const.mul ((continuous_id.mul continuous_id.sqrt).mul transform_continuous)
  obtain ⟨v,hv,hval⟩ := hT.exists_isMinOn h0 hc.continuousOn
  have hp := (hneg l hl).1
  have hq : 0 < -1*kernel v := mul_pos_of_neg_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (gain_pos (hneg v hv).1) (hneg v hv).2)
  intro ε hε
  have hh := (tendsto_rpow_atTop hε).eventually
    (eventually_ge_atTop (max u (max (1/l) (1/(-1*kernel v)))))
  filter_upwards [eventually_gt_atTop (0:ℝ),hE,hh] with x hx hw hr
  obtain ⟨M,hM,ht⟩ := hw
  obtain ⟨h₁,h'⟩ := max_le_iff.mp hr
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h'
  have hm : l ≤ (M:ℝ)/x := isMinOn_iff.mp hmin _ ht
  have hg : (M:ℝ)/x ≤ u := isMaxOn_iff.mp hmax _ ht
  refine ⟨M,hM,(position hx).mpr ⟨le_trans ?_ hm,hg.trans h₁⟩,
    le_trans ?_ (isMinOn_iff.mp hval _ ht)⟩
  · rw [div_le_iff₀ hp] at h₂
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact h₂
  · rw [div_le_iff₀ hq] at h₃
    change 1/x^ε ≤ -1*kernel v
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact h₃

lemma two_hits (hR : 1 < R) (hE : covers E R) (hf : follows E c R)
    (hc : 0 < c) {y z : ℝ} (hz : 0 < z) :
    ∀ᶠ x : ℝ in atTop, ∃ N ∈ E, (N:ℝ)/x ∈ Icc (z/R) y ∪ Icc (c*y) (R*z) := by
  have hr : 0 < R := by linarith
  obtain ⟨X,hX⟩ := hE
  obtain ⟨L,hL⟩ := hf
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (max X (L*R)/z)]
    with x hx hx'
  rw [div_le_iff₀ hz,max_le_iff] at hx'
  obtain ⟨N,hN,hl,hu⟩ := hX (x*z) hx'.1
  have hn : L ≤ N := by
    have : (L:ℝ) ≤ N := ((le_div_iff₀ hr).mpr hx'.2).trans hl
    exact_mod_cast this
  have ha : z/R ≤ (N:ℝ)/x := by
    rw [div_le_iff₀ hr] at hl
    rw [div_le_div_iff₀ hr hx]
    linarith
  rcases le_total ((N:ℝ)/x) y with h|h
  · exact ⟨N,hN,Or.inl ⟨ha,h⟩⟩
  obtain ⟨P,hP,h₁,h₂⟩ := hL N hN hn
  refine ⟨P,hP,Or.inr ⟨?_,?_⟩⟩
  · rw [le_div_iff₀ hx,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ hx).mp h) hc.le).trans h₁
  · rw [div_le_iff₀ hx,mul_assoc,mul_comm z]
    exact h₂.trans (mul_le_mul_of_nonneg_left hu hr.le)

theorem detects_next (hR : 1 < R) (hE : covers E R) (hf : follows E c R)
    (hc : 1 < c) (ha : 0 < a) (hab : a*R ≤ b) (hcb : d < c*b) (hrb : R*b < e)
    (h₁ : ∀ t ∈ Ioo a b, transform t < 0) (h₂ : ∀ t ∈ Ioo d e, transform t < 0) :
    sees E (-1) := by
  have hr : 0 < R := by linarith
  have hp : 0 < c := by linarith
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hab
  have hde : d/c < b := (div_lt_iff₀ hp).mpr (by rwa [mul_comm b])
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hde hb)
  obtain ⟨hd,hy0⟩ := max_lt_iff.mp hy
  obtain ⟨z,hz,hz'⟩ := exists_between ((lt_div_iff₀ hr).mpr
    (show b*R < e by rwa [mul_comm]))
  apply compact_negative (isCompact_Icc.union isCompact_Icc) _
    (two_hits (y:=y) hR hE hf hp (hb.trans hz))
  intro t ht
  rcases ht with h|h
  · have hh := ((lt_div_iff₀ hr).mpr (hab.trans_lt hz)).trans_le h.1
    exact ⟨ha.trans hh,h₁ _ ⟨hh,h.2.trans_lt hy'⟩⟩
  · have hh : d < c*y := by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hd
    have he : R*z < e := by rw [mul_comm]; exact (lt_div_iff₀ hr).mp hz'
    exact ⟨(mul_pos hp hy0).trans_le h.1,h₂ _ ⟨hh.trans_le h.1,h.2.trans_lt he⟩⟩

theorem growth_next (hα : Irrational α) (hs : |s|=1)
    (hR : 1 < R) (hE : covers E R) (hf : follows E c R)
    (hc : 1 < c) (ha : 0 < a) (hab : a*R ≤ b) (hcb : d < c*b) (hrb : R*b < e)
    (h₁ : ∀ t ∈ Ioo a b, transform t < 0) (h₂ : ∀ t ∈ Ioo d e, transform t < 0) :
    growth α s E = 3/2*(1-2*rho α) :=
  growth_of_negative hα hs (detects_next hR hE hf hc ha hab hcb hrb h₁ h₂)

end

end ExactResults.TwoIntervals
