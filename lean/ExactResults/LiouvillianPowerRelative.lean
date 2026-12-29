module

public import ExactResults.LiouvillianPowerRoots

/-!
# Relative independence after adjoining logarithmic parameters

Coordinates may be paired after adjoining a finite set of logarithms of
algebraic numbers. Quotient independence controls which parameters may enter
a common base. Arbitrary other coordinates can then be adjoined as seeds, and
either member of each remaining pair can be used as an observation.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianPowerRelative
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCurveDegree
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianPairedRoots
open ExactResults.LiouvillianPowerRoots
open ExactResults.LiouvillianPowerTower
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTranslation
open Set Cardinal Algebra Submodule

/-- Each point may use its own finite set of logarithmic parameters. -/
def PairedOverLogs (z : ℂ) : Prop :=
  ∃ t : Set ℂ, t.Finite ∧ t ⊆ logAlgebraic ∧
    ∀ F : CField, Closed F → t ⊆ F → (z ∈ F ↔ Complex.exp z ∈ F)

theorem paired_over_logs_of_paired {z : ℂ} (hp : Paired z) : PairedOverLogs z :=
  ⟨∅, finite_empty, empty_subset _, fun F hF _ ↦ hp F hF⟩

theorem paired_over_logs_of_power {z : ℂ} (hb : z * Complex.exp z ∈ logAlgebraic) :
    PairedOverLogs z := by
  refine ⟨{z * Complex.exp z}, finite_singleton _, singleton_subset_iff.mpr hb, ?_⟩
  intro F _ ht
  have hm := ht (mem_singleton _)
  constructor
  · intro hz
    by_cases h : z = 0
    · rw [h, Complex.exp_zero]
      exact F.one_mem
    · simpa only [mul_div_cancel_left₀ _ h] using F.div_mem hm hz
  · intro he
    simpa only [mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)] using F.div_mem hm he

variable {ι κ : Type} {z w : ι → ℂ} {v : κ → ℂ} {B : CField}

/-- Consolidate all logarithmic parameters into one independent subfamily.
The witness ranks are counted before the ordinary seed coordinates enter. -/
theorem log_parameters_tracked [Finite ι] (sc : SC) (hp : ∀ i, PairedOverLogs (z i))
    (hi : LinearIndependent ℚ (logAlgebraic.mkQ ∘ z)) :
    ∃ B : CField, Closed B ∧ Tracked B z ∧
      ∀ F : CField, B ≤ F → Closed F → ∀ i, z i ∈ F ↔ Complex.exp (z i) ∈ F := by
  choose t ht hl hr using hp
  let T := ⋃ i, t i
  have hT : T.Finite := Set.finite_iUnion ht
  have hL : T ⊆ logAlgebraic := iUnion_subset hl
  obtain ⟨s, hs, he, hv⟩ := exists_linearIndependent ℚ T
  have : Finite s := hT.subset hs
  have h := logAlgebraic_tracked sc hi hv (fun i ↦ hL (hs i.2))
  rw [Subtype.range_coe] at h
  let B := hull Qbar s
  have hm : T ⊆ B := by
    have hle : span ℚ T ≤ space B := by
      rw [← he]
      exact span_le.mpr (subset_hull _ _)
    exact fun _ hx ↦ hle (subset_span hx)
  refine ⟨B, closed_hull .., h, ?_⟩
  intro F hbf hF i
  exact hr i F hF (fun _ hx ↦ hbf (hm (mem_iUnion.mpr ⟨i, hx⟩)))

/-- Move the independent seed coordinates from the observations into the base,
including their exponentials in the same step. -/
theorem tracked_add_seeds (ht : Tracked B (Sum.elim z v)) (hv : AlgebraicIndependent B v)
    (he : ∀ i, Complex.exp (v i) ∈ hull B (range v)) [Finite κ] :
    Tracked (hull B (range v)) z := by
  obtain ⟨α, hα, u, hr, hu, hexp, hi⟩ := ht
  have heq : Sum.elim z (Sum.elim v u) =
      Sum.elim (Sum.elim z v) u ∘ (Equiv.sumAssoc ι κ α).symm := by
    funext i
    rcases i with i|i|i <;> rfl
  refine ⟨κ ⊕ α, inferInstance, Sum.elim v u, ?_, ?_, ?_, ?_⟩
  · rw [hull_trdeg, hr, trdeg_generated hv, mk_sum, lift_id, lift_id, add_comm]
  · rintro (i|i)
    · exact subset_hull _ _ (mem_range_self i)
    · exact base_le_hull _ _ (hu i)
  · rintro (i|i)
    · exact he i
    · exact base_le_hull _ _ (hexp i)
  · rw [heq]
    exact hi.comp _ (Equiv.sumAssoc ι κ α).symm.injective

private theorem log_seed_base [Finite ι] [Finite κ] (sc : SC)
    (hp : ∀ i, PairedOverLogs (z i)) (hv : ∀ i, PairedOverLogs (v i))
    (hi : LinearIndependent ℚ (logAlgebraic.mkQ ∘ Sum.elim z v)) :
    ∃ B : CField, Closed B ∧ Tracked B z ∧ range v ⊆ B ∧
      ∀ F : CField, B ≤ F → Closed F → ∀ i, z i ∈ F ↔ Complex.exp (z i) ∈ F := by
  have hj : ∀ i, PairedOverLogs (Sum.elim z v i) := by
    rintro (i|i)
    · exact hp i
    · exact hv i
  obtain ⟨A, ha, ht, hc⟩ := log_parameters_tracked sc hj hi
  have hu : AlgebraicIndependent A v :=
    (tracked_above_independent sc ht
      (fun F h hF ↦ forall_congr' (hc F h hF)) le_rfl).1.comp Sum.inr Sum.inr_injective
  have he : ∀ i, Complex.exp (v i) ∈ hull A (range v) :=
    fun i ↦ (hc _ (base_le_hull ..) (closed_hull ..) (.inr i)).mp
      (subset_hull _ _ (mem_range_self i))
  exact ⟨_, closed_hull .., tracked_add_seeds ht hu he, subset_hull _ _,
    fun F h hF i ↦ hc F ((base_le_hull ..).trans h) hF (.inl i)⟩

private theorem relative_logs_finite [Finite ι] (sc : SC)
    (hp : ∀ i, PairedOverLogs (z i)) (hv : ∀ j, PairedOverLogs (v j))
    (hi : LinearIndependent ℚ (logAlgebraic.mkQ ∘ Sum.elim z v))
    (hw : ∀ i, w i = z i ∨ w i = Complex.exp (z i)) :
    AlgebraicIndependent (liouvillianClosure (range v)) w := by
  apply independent_of_towers
  rintro F ⟨t, htv, hft, hF⟩
  have : Finite t := hft
  choose f hf using (fun x : t ↦ show ∃ j, v j = (x : ℂ) from htv x.2)
  have hinj : Function.Injective f := fun x y h ↦
    Subtype.ext (by rw [← hf x, ← hf y, h])
  let a : t → ℂ := v ∘ f
  have ht : range a = t := by
    have he : a = ((↑) : t → ℂ) := funext hf
    rw [he, Subtype.range_coe]
  have hi' : LinearIndependent ℚ (logAlgebraic.mkQ ∘ Sum.elim z a) := by
    have he : Sum.elim z a = Sum.elim z v ∘ Sum.map id f := by
      funext i
      rcases i with i|i <;> rfl
    rw [he]
    exact hi.comp _ (Sum.map_injective.mpr ⟨Function.injective_id, hinj⟩)
  obtain ⟨B, hB, hb, hs, hc⟩ := log_seed_base (v := a) sc hp (fun i ↦ hv (f i)) hi'
  rw [ht] at hs
  obtain ⟨G, hG, hbg, hfg⟩ := tower_replay hF hB Tower.start
    (hull_le hB (qbar_le hB) hs)
  have hg := tracked_above_tower sc hB hb (fun K h hk ↦ forall_congr' (hc K h hk)) hG
  have he := hc (hull G (range w)) (hbg.trans (base_le_hull ..)) (closed_hull ..)
  have hm (i : ι) : z i ∈ hull G (range w) := by
    have hwi := subset_hull G (range w) (mem_range_self i)
    rcases hw i with h|h
    · rwa [h] at hwi
    · exact (he i).mpr (h ▸ hwi)
  exact restrict_independent hfg (recover_independent sc hg hm fun i ↦ (he i).mp (hm i))

/-- Relative independence with independent seeds in the same class. At every
index one may keep the argument or its exponential independently. -/
theorem relative_logs_transfer (sc : SC)
    (hp : ∀ i, PairedOverLogs (z i)) (hv : ∀ j, PairedOverLogs (v j))
    (hi : LinearIndependent ℚ (logAlgebraic.mkQ ∘ Sum.elim z v))
    (hw : ∀ i, w i = z i ∨ w i = Complex.exp (z i)) :
    AlgebraicIndependent (liouvillianClosure (range v)) w := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  have : Finite s := hs
  apply relative_logs_finite (z := fun i : s ↦ z i) sc (fun i ↦ hp i) hv _ (fun i ↦ hw i)
  let f : s ⊕ κ → ι ⊕ κ := Sum.map Subtype.val id
  have he : Sum.elim (fun i : s ↦ z i) v = Sum.elim z v ∘ f := by
    funext i
    rcases i with i|i <;> rfl
  rw [he]
  exact hi.comp f (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩)

theorem absolute_logs_transfer (sc : SC) (hp : ∀ i, PairedOverLogs (z i))
    (hi : LinearIndependent ℚ (logAlgebraic.mkQ ∘ z))
    (hw : ∀ i, w i = z i ∨ w i = Complex.exp (z i)) : AlgebraicIndependent L w := by
  let v := (Empty.elim : Empty → ℂ)
  let e := Equiv.sumEmpty ι Empty
  have he : Sum.elim z v = z ∘ e := by
    funext i
    rcases i with i|i
    · rfl
    · exact i.elim
  have hj : LinearIndependent ℚ (logAlgebraic.mkQ ∘ Sum.elim z v) := by
    rw [he]
    exact hi.comp _ e.injective
  have h := relative_logs_transfer (v := v) sc hp (fun i ↦ i.elim) hj hw
  have hr : range v = ∅ := by ext x; simp
  rwa [hr] at h

/-- Adjoining all the exponentials is equivalent to adjoining their chosen
logarithms, because the closure includes all logarithm branches. -/
theorem closure_exp_range (v : κ → ℂ) :
    liouvillianClosure (range (Complex.exp ∘ v)) = liouvillianClosure (range v) := by
  apply le_antisymm
  · apply closure_minimal (closed_closure _) (expLogClosed_closure _)
    rintro _ ⟨i, rfl⟩
    exact (expLogClosed_closure _ (v i)).mp (seed_le _ (mem_range_self i))
  · apply closure_minimal (closed_closure _) (expLogClosed_closure _)
    rintro _ ⟨i, rfl⟩
    exact (expLogClosed_closure _ (v i)).mpr
      (seed_le _ (mem_range_self (f := Complex.exp ∘ v) i))

/-- Power roots, with any disjoint subfamily allowed as parameters. -/
theorem power_relative_transfer (sc : SC)
    (hb : ∀ i, z i * Complex.exp (z i) ∈ logAlgebraic)
    (hd : ∀ j, v j * Complex.exp (v j) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (z i) = q)
    (hm : ∀ j, ¬ ∃ q : ℚ, Complex.exp (v j) = q)
    (hinj : Function.Injective (Sum.elim z v))
    (hw : ∀ i, w i = z i ∨ w i = Complex.exp (z i)) :
    AlgebraicIndependent (liouvillianClosure (range v)) w := by
  refine relative_logs_transfer sc (fun i ↦ paired_over_logs_of_power (hb i))
    (fun j ↦ paired_over_logs_of_power (hd j)) ?_ hw
  apply power_quotient_independent sc _ _ hinj
  · rintro (i|j)
    · exact hb i
    · exact hd j
  · rintro (i|j)
    · exact hn i
    · exact hm j

theorem power_relative_values (sc : SC)
    (hb : ∀ i, z i * Complex.exp (z i) ∈ logAlgebraic)
    (hd : ∀ j, v j * Complex.exp (v j) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (z i) = q)
    (hm : ∀ j, ¬ ∃ q : ℚ, Complex.exp (v j) = q)
    (hinj : Function.Injective (Sum.elim z v)) :
    AlgebraicIndependent (liouvillianClosure (range (Complex.exp ∘ v))) (Complex.exp ∘ z) := by
  rw [closure_exp_range]
  exact power_relative_transfer sc hb hd hn hm hinj (fun _ ↦ Or.inr rfl)

end ExactResults.LiouvillianPowerRelative
end
