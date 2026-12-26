module

public import ExactResults.Weight
public import Mathlib.MeasureTheory.Group.Integral

/-!
# A nonnegative weight for which the unit step fails

The Fourier zero is needed only at a single dyadic scale.
-/

@[expose] public section

namespace ExactResults.TwoPeaks

open ExactResults.Phase ExactResults.Weight MeasureTheory Set Real

noncomputable section

def double (W : ℝ → ℝ) (x : ℝ) := W x + W (x-2)

theorem quarter_zero {W : ℝ → ℝ} {a D : ℝ} (hc : Continuous W)
    (hs : Function.support W ⊆ Icc a (a+D)) : kernel (double W) (1/4) = 0 := by
  let f := fun x : ℝ => (W x : ℂ) * phase (1/4*x)
  let g := fun x : ℝ => (W (x-2) : ℂ) * phase (1/4*x)
  have hf : Integrable f := by
    have h₁ : Continuous f := by unfold f phase; fun_prop
    apply h₁.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro x hx
    apply hs
    exact fun hz => hx (by simp [f,hz])
  have hg : Integrable g := by
    have h₁ : Continuous g := by unfold g phase; fun_prop
    apply h₁.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (show IsCompact (Icc (a+2) (a+D+2)) from isCompact_Icc)
    intro x hx
    have h₀ := hs (show W (x-2) ≠ 0 from fun hz => hx (by simp [g,hz]))
    constructor <;> linarith [h₀.1,h₀.2]
  have hh : phase (1/2) = -1 := by
    unfold phase
    rw [show 2*π*(1/2) = π by ring,Complex.exp_pi_mul_I]
  have hg' (x : ℝ) : g (x+2) = -f x := by
    unfold f g
    rw [add_sub_cancel_right, show (1:ℝ)/4*(x+2) = 1/4*x+1/2 by ring, phase_add, hh]
    ring
  have he : (∫ x, g x) = -(∫ x, f x) := by
    rw [← integral_add_right_eq_self g 2]
    simp_rw [hg',integral_neg]
  have hfg (x : ℝ) : (double W x : ℂ) * phase (1/4*x) = f x + g x := by
    simp [double, f, g, add_mul]
  unfold kernel integralPhase
  simp_rw [hfg]
  rw [integral_add hf hg,he,add_neg_cancel,mul_zero]

theorem outside_quarter (n : ℤ) (hn : n ≠ -2) : InHalf four (2^n) := by
  by_cases h : n ≤ -3
  · apply half_short (a := 0) (b := 3) _ (by positivity)
    · have hz := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
      norm_num at hz ⊢
      linarith
    · intro p hp
      simp only [four, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  by_cases hn' : n = -1
  · subst n
    refine ⟨1/4, ?_⟩
    intro p hp
    simp only [four, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨1,by norm_num⟩
  have hn₀ : 0 ≤ n := by omega
  have hk : (2:ℝ)^n = ((2:ℤ)^n.toNat:ℤ) := by
    rw [Int.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hn₀]
    norm_num
  refine ⟨0,fun p hp => ?_⟩
  have hp' : ∃ i : ℤ, p = i := by
    simp only [four, Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨2,by norm_num⟩
    · exact ⟨3,by norm_num⟩
  obtain ⟨i,rfl⟩ := hp'
  refine ⟨2^n.toNat*i,?_⟩
  rw [hk,Int.cast_mul,sub_zero,sub_self,abs_zero]
  norm_num

theorem unit_fails {W : ℝ → ℝ} {a D : ℝ} (hc : Continuous W)
    (hs : Function.support W ⊆ Icc a (a+D)) :
    ¬ Detects four (kernel (double W)) := by
  intro h
  obtain ⟨n,hne,hn⟩ := h 1 (by norm_num)
  rw [mul_one] at hne hn
  by_cases he : n = -2
  · subst n
    rw [show (2:ℝ)^(-2:ℤ) = 1/4 by norm_num] at hne
    exact hne (quarter_zero hc hs)
  exact hn (outside_quarter n he)

def tent (x : ℝ) := max 0 (1 - |x-1|)

/-- The same nonzero window fails for spacing one and succeeds for spacing four. -/
theorem two_peaks :
    Continuous (double tent) ∧ 0 ≤ double tent ∧ double tent 1 = 1 ∧
    Function.support (double tent) ⊆ Icc (0:ℝ) 4 ∧
    ¬ Detects four (kernel (double tent)) ∧
    Detects (spaced 4) (kernel (double tent)) := by
  have hc : Continuous tent := by unfold tent; fun_prop
  have hs : Function.support tent ⊆ Icc (0:ℝ) (0+2) := by
    intro x hx
    have hh : 0 < 1 - |x-1| := by
      by_contra! h
      exact hx (max_eq_left h)
    have h' := abs_lt.mp (sub_pos.mp hh)
    constructor <;> linarith [h'.1,h'.2]
  have hcd : Continuous (double tent) := by unfold double; fun_prop
  have hd : 0 ≤ double tent := fun x => add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hn : double tent 1 = 1 := by norm_num [double,tent]
  have hss : Function.support (double tent) ⊆ Icc (0:ℝ) 4 := by
    intro x hx
    by_cases h : tent x = 0
    · have h₂ := hs (show tent (x-2) ≠ 0 from fun h' => hx (by simp [double,h,h']))
      constructor <;> linarith [h₂.1,h₂.2]
    have h₁ := hs h
    constructor <;> linarith [h₁.1,h₁.2]
  refine ⟨hcd,hd,hn,hss,unit_fails hc hs,?_⟩
  apply spaced_detects (a := 0) hcd hd ⟨1,by rw [hn]; norm_num⟩ _ (by norm_num)
  simpa using hss

end

end ExactResults.TwoPeaks
