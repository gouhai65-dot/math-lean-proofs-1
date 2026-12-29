module

public import ExactResults.LiouvillianMain

/-!
# Independence over a prescribed base of parameters

Here the equivalence of the two tuples is required only in closed fields
containing the fixed base. Finite towers are replayed over that base before
using the induction. One application is the inverse of u ↦ u exp(u) when
the target is a logarithm of an algebraic number.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianPowerTower
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Set Cardinal Algebra Submodule

/-- Interalgebraicity of the two tuples relative to a prescribed base. -/
def CoupledAbove {ι : Type} (B : CField) (z : ι → ℂ) : Prop :=
  ∀ K : CField, B ≤ K → Closed K → ((∀ i, z i ∈ K) ↔ ∀ i, Complex.exp (z i) ∈ K)

/-- All branches of the logarithms of nonzero algebraic numbers. -/
abbrev logAlgebraic : Submodule ℚ ℂ := logSpace Qbar closed_Qbar

variable {ι κ : Type} {B K F : CField} {z : ι → ℂ} {v : κ → ℂ}

theorem logAlgebraic_le_L : logAlgebraic ≤ space L :=
  fun x hx ↦ (expLogClosed_closure ∅ x).mpr (qbar_le_L hx)

theorem tracked_above_independent [Finite ι] (sc : SC) (ht : Tracked K z)
    (hc : CoupledAbove B z) (hk : B ≤ K) :
    AlgebraicIndependent K z ∧ AlgebraicIndependent K (Complex.exp ∘ z) := by
  have hx : ∀ i, z i ∈ hull K (range z) := fun i ↦ subset_hull _ _ (mem_range_self i)
  have hy : ∀ i, Complex.exp (z i) ∈ hull K (range (Complex.exp ∘ z)) :=
    fun i ↦ subset_hull _ _ (mem_range_self (f := Complex.exp ∘ z) i)
  exact ⟨recover_independent sc ht hx ((hc _ (hk.trans (base_le_hull ..))
      (closed_hull ..)).mp hx),
    recover_independent sc ht ((hc _ (hk.trans (base_le_hull ..)) (closed_hull ..)).mpr hy) hy⟩

theorem tracked_above_tower [Finite ι] (sc : SC) (hb : Closed B) (ht : Tracked B z)
    (hc : CoupledAbove B z) (htower : Tower B K) : Tracked K z := by
  induction htower with
  | start => exact ht
  | extend h hs hn ih =>
    exact tracked_step (tower_closed hb h) ih (tracked_above_independent sc ih hc (tower_le h))
      hs hn

/-- An entire fixed base may be adjoined before the finite tower of
coefficients. In particular this applies when the seed set is empty. -/
theorem above_transfer [Finite ι] (sc : SC) (hb : Closed B) (ht : Tracked B z)
    (hc : CoupledAbove B z) {S : Set ℂ} (hs : S ⊆ B) :
    AlgebraicIndependent (liouvillianClosure S) z ∧
      AlgebraicIndependent (liouvillianClosure S) (Complex.exp ∘ z) := by
  have h : ∀ F, Reach S F →
      AlgebraicIndependent F z ∧ AlgebraicIndependent F (Complex.exp ∘ z) := by
    rintro F ⟨t, hts, _, hF⟩
    obtain ⟨G, hG, hbg, hfg⟩ := tower_replay hF hb Tower.start
      (hull_le hb (qbar_le hb) (hts.trans hs))
    have hi := tracked_above_independent sc (tracked_above_tower sc hb ht hc hG) hc hbg
    exact ⟨restrict_independent hfg hi.1, restrict_independent hfg hi.2⟩
  exact ⟨independent_of_towers fun F hf ↦ (h F hf).1, independent_of_towers fun F hf ↦ (h F hf).2⟩

/-- It suffices for the exponentials of the parameters to be algebraic
over the field they generate. No reverse recovery is needed for this step. -/
theorem generated_tracked [Finite κ] (sc : SC) (hi : LinearIndependent ℚ (Sum.elim z v))
    (he : ∀ i, Complex.exp (v i) ∈ hull Qbar (range v)) :
    Tracked (hull Qbar (range v)) z := by
  have hv : LinearIndependent ℚ v := hi.comp Sum.inr Sum.inr_injective
  have hm : ∀ i, v i ∈ hull Qbar (range v) := fun i ↦ subset_hull _ _ (mem_range_self i)
  have ha := recover_independent sc (tracked_Qbar hv) hm he
  refine ⟨κ, inferInstance, v, ?_, hm, he, hi⟩
  rw [hull_trdeg, trdeg_eq_zero (R := ℚ) (A := Qbar), zero_add, trdeg_generated ha]

theorem logAlgebraic_independent [Finite κ] (sc : SC) (hv : LinearIndependent ℚ v)
    (he : ∀ i, v i ∈ logAlgebraic) : AlgebraicIndependent Qbar v :=
  recover_independent sc (tracked_Qbar hv) (fun i ↦ subset_hull _ _ (mem_range_self i))
    (fun i ↦ base_le_hull _ _ (he i))

/-- Parameters in the logarithmic subspace are independent from any
family whose images in the quotient are independent. -/
theorem logAlgebraic_tracked [Finite κ] (sc : SC)
    (hz : LinearIndependent ℚ (logAlgebraic.mkQ ∘ z))
    (hv : LinearIndependent ℚ v) (he : ∀ i, v i ∈ logAlgebraic) :
    Tracked (hull Qbar (range v)) z := by
  have hd := Submodule.range_ker_disjoint hz
  rw [ker_mkQ] at hd
  have hle : span ℚ (range v) ≤ logAlgebraic := span_le.mpr (range_subset_iff.mpr he)
  have hi : LinearIndependent ℚ z := .of_comp logAlgebraic.mkQ hz
  exact generated_tracked sc (hi.sum_type hv (hd.mono_right hle))
    fun i ↦ base_le_hull _ _ (he i)

private theorem power_transfer_finite [Finite ι] (sc : SC)
    (hz : LinearIndependent ℚ (logAlgebraic.mkQ ∘ z))
    (hb : ∀ i, z i * Complex.exp (z i) ∈ logAlgebraic) :
    AlgebraicIndependent L z ∧ AlgebraicIndependent L (Complex.exp ∘ z) := by
  let b := fun i ↦ z i * Complex.exp (z i)
  obtain ⟨κ, f, hf, hs, hv⟩ := exists_linearIndependent' ℚ b
  have : Finite κ := Finite.of_injective f hf
  let B := hull Qbar (range (b ∘ f))
  have ht : Tracked B z := logAlgebraic_tracked sc hz hv (fun i ↦ hb (f i))
  have hm : ∀ i, b i ∈ B := by
    have h : span ℚ (range b) ≤ space B := by
      rw [← hs]
      exact span_le.mpr (subset_hull _ _)
    exact fun i ↦ h (subset_span (mem_range_self i))
  apply above_transfer sc (closed_hull ..) ht _ (empty_subset _)
  intro K hK _
  apply forall_congr'
  intro i
  have hi : z i * Complex.exp (z i) ∈ K := hK (hm i)
  have hn : z i ≠ 0 := (LinearIndependent.of_comp logAlgebraic.mkQ hz).ne_zero i
  constructor
  · intro h
    simpa only [mul_div_cancel_left₀ _ hn] using K.div_mem hi h
  · intro h
    simpa only [mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)] using K.div_mem hi h

/-- Quotient independence suffices for both the logarithmic coordinates
and their exponentials, including arbitrary families. -/
theorem power_quotient_transfer (sc : SC)
    (hz : LinearIndependent ℚ (logAlgebraic.mkQ ∘ z))
    (hb : ∀ i, z i * Complex.exp (z i) ∈ logAlgebraic) :
    AlgebraicIndependent L z ∧ AlgebraicIndependent L (Complex.exp ∘ z) := by
  have h (t : Set ι) (ht : t.Finite) := by
    have : Finite t := ht
    exact power_transfer_finite (z := fun i : t ↦ z i) sc
      (hz.comp _ Subtype.val_injective) (fun i ↦ hb i)
  exact ⟨algebraicIndependent_of_finite_type fun t ht ↦ (h t ht).1,
    algebraicIndependent_of_finite_type fun t ht ↦ (h t ht).2⟩

variable {u w : ℂ}

/-- The exceptional coordinates are exactly the rational values of exp u.
In particular u = 0 is included on the exceptional side. -/
theorem power_mem_log_iff (sc : SC) (hb : u * Complex.exp u ∈ logAlgebraic) :
    u ∈ logAlgebraic ↔ ∃ q : ℚ, Complex.exp u = q := by
  constructor
  · intro hm
    by_contra hn
    have hu : u ≠ 0 := by
      intro he
      exact hn ⟨1, by rw [he, Complex.exp_zero, Rat.cast_one]⟩
    let v : Fin 2 → ℂ := ![u * Complex.exp u, u]
    have hv : LinearIndependent ℚ v := by
      apply linearIndependent_fin2.mpr
      refine ⟨hu, ?_⟩
      intro q h
      change q • u = u * Complex.exp u at h
      rw [Rat.smul_def, mul_comm] at h
      exact hn ⟨q, (mul_left_cancel₀ hu h).symm⟩
    have he : ∀ i, v i ∈ logAlgebraic := Fin.forall_fin_two.mpr ⟨hb, hm⟩
    have hi := logAlgebraic_independent sc hv he
    let K := hull Qbar (v '' {0}ᶜ)
    have hm' : u ∈ K := subset_hull _ _ ⟨1, by simp, rfl⟩
    exact outside_deleted_hull hi 0 (K.mul_mem hm' (base_le_hull _ _ hm))
  · rintro ⟨q, he⟩
    change Complex.exp u ∈ Qbar
    rw [he]
    exact Qbar.algebraMap_mem q

theorem power_quotient_ne_zero (sc : SC) (hb : u * Complex.exp u ∈ logAlgebraic)
    (hn : ¬ ∃ q : ℚ, Complex.exp u = q) : logAlgebraic.mkQ u ≠ 0 := by
  rw [mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero, power_mem_log_iff sc hb]
  exact hn

/-- Both coordinates lie outside L when the exponential value is irrational. -/
theorem power_transcendental (sc : SC) (hb : u * Complex.exp u ∈ logAlgebraic)
    (hn : ¬ ∃ q : ℚ, Complex.exp u = q) :
    Transcendental L u ∧ Transcendental L (Complex.exp u) := by
  have hi : LinearIndependent ℚ (logAlgebraic.mkQ ∘ (fun _ : Unit ↦ u)) :=
    linearIndependent_unique_iff.mpr (power_quotient_ne_zero sc hb hn)
  have h := power_quotient_transfer sc hi (fun _ ↦ hb)
  exact ⟨h.1.transcendental (), h.2.transcendental ()⟩

/-- For an irrational value of x at most one logarithm branch can make
x^x algebraic, even when the algebraic target is allowed to vary. -/
theorem power_unique_branch (sc : SC) (hb : u * Complex.exp u ∈ logAlgebraic)
    (hd : w * Complex.exp w ∈ logAlgebraic) (hn : ¬ ∃ q : ℚ, Complex.exp u = q)
    (he : Complex.exp u = Complex.exp w) : u = w := by
  by_contra hne
  have ht : u - w ∈ L := by
    apply logAlgebraic_le_L
    change Complex.exp (u - w) ∈ Qbar
    rw [Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
    exact Qbar.one_mem
  have h : (u - w) * Complex.exp u ∈ L := by
    rw [sub_mul, he]
    exact L.sub_mem (logAlgebraic_le_L (he ▸ hb)) (logAlgebraic_le_L hd)
  apply (power_transcendental sc hb hn).2
  apply alg_of_mem
  simpa only [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)] using L.div_mem h ht

end ExactResults.LiouvillianPowerTower
end
