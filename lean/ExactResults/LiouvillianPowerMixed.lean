module

public import ExactResults.LiouvillianPowerRelative

/-!
# Joint independence of paired points and irrational power roots

The two kinds of coordinates require different arguments. A power logarithm
cannot be a rational combination of paired points modulo the logarithms of
algebraic numbers. A dependence involving another power logarithm reduces to
the affine rigidity lemma. The same proof permits arbitrary disjoint seeds.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianPowerMixed
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCurveDegree
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianPairedRoots
open ExactResults.LiouvillianPowerRelative
open ExactResults.LiouvillianPowerRoots
open ExactResults.LiouvillianPowerTower
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTranslation
open Set Submodule

variable {ι κ α : Type} {z : κ → ℂ} {u : ι → ℂ} {w : ℂ}

/-- The space of potential additive offsets from the paired family. -/
def logOffsets (z : κ → ℂ) : Submodule ℚ ℂ := logAlgebraic ⊔ span ℚ (range z)

private theorem log_outside_joint [Finite α] (sc : SC) (hz : AlgebraicIndependent L z)
    {v : α → ℂ} (hv : LinearIndependent ℚ v) (he : ∀ i, v i ∈ logAlgebraic) (i : α) :
    v i ∉ hull Qbar (range z ∪ v '' {i}ᶜ) := by
  let : Algebra Qbar L := (IntermediateField.inclusion qbar_le_L).toAlgebra
  have : IsScalarTower Qbar L ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hr : range v ⊆ range (algebraMap L ℂ) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨v j, logAlgebraic_le_L (he j)⟩, rfl⟩
  have ha := (logAlgebraic_independent sc hv he).sumElim_of_tower hr hz
  have hs : range z ∪ v '' {i}ᶜ ⊆ (Sum.elim z v) '' {Sum.inr i}ᶜ := by
    rintro _ (⟨j, rfl⟩|⟨j, hj, rfl⟩)
    · exact ⟨.inl j, by simp, rfl⟩
    · exact ⟨.inr j, by simpa using hj, rfl⟩
  exact fun h ↦ outside_deleted_hull ha (.inr i) (hull_mono le_rfl hs h)

/-- No nonzero logarithm of an algebraic number lies in the algebraic
hull of a tuple independent over L. -/
theorem log_inter_hull_zero (sc : SC) (hz : AlgebraicIndependent L z)
    (hw : w ∈ logAlgebraic) (hm : w ∈ hull Qbar (range z)) : w = 0 := by
  by_contra hn
  have hi : LinearIndependent ℚ (fun _ : Unit ↦ w) := linearIndependent_unique_iff.mpr hn
  exact log_outside_joint sc hz hi (fun _ ↦ hw) ()
    (hull_mono le_rfl subset_union_left hm)

/-- A nonrational power value excludes a logarithm relation supported
entirely on the paired coordinates and logarithms of algebraic numbers. -/
theorem power_not_in_logOffsets (sc : SC) (hz : AlgebraicIndependent L z)
    (hp : ∀ j, Paired (z j)) (hb : w * Complex.exp w ∈ logAlgebraic)
    (hn : ¬ ∃ q : ℚ, Complex.exp w = q) : w ∉ logOffsets z := by
  intro h
  obtain ⟨t, ht, y, hy, hty⟩ := mem_sup.mp h
  let K := hull Qbar (range z)
  have hK : Closed K := closed_hull ..
  have hyK : y ∈ K := by
    have hl : span ℚ (range z) ≤ space K := span_le.mpr (subset_hull _ _)
    exact hl hy
  have hx : Complex.exp w ∈ K := by
    have hl : span ℚ (range z) ≤ logSpace K hK := span_le.mpr
      (range_subset_iff.mpr fun j ↦ (hp j K hK).mp (subset_hull _ _ (mem_range_self j)))
    rw [← hty, Complex.exp_add]
    exact K.mul_mem (base_le_hull _ _ ht) (hl hy)
  have hw : w ≠ 0 := fun h ↦ hn ⟨1, by rw [h, Complex.exp_zero, Rat.cast_one]⟩
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, zero_add] at hty
    have hwK : w ∈ K := hty ▸ hyK
    exact mul_ne_zero hw (Complex.exp_ne_zero _) (log_inter_hull_zero sc hz hb (K.mul_mem hwK hx))
  let v : Fin 2 → ℂ := ![w * Complex.exp w, t]
  have hv : LinearIndependent ℚ v := by
    apply linearIndependent_fin2.mpr
    refine ⟨ht0, ?_⟩
    intro c hc
    change c • t = w * Complex.exp w at hc
    rw [Rat.smul_def] at hc
    have hcx : (c : ℂ) - Complex.exp w ≠ 0 :=
      fun h ↦ hn ⟨c, (sub_eq_zero.mp h).symm⟩
    have hmul : t * ((c : ℂ) - Complex.exp w) = y * Complex.exp w := by
      rw [mul_sub, mul_comm t (c : ℂ), hc, ← sub_mul, ← hty, add_sub_cancel_left]
    have hk : t ∈ K := by
      rw [(eq_div_iff hcx).mpr hmul]
      exact K.div_mem (K.mul_mem hyK hx) (K.sub_mem (K.algebraMap_mem c) hx)
    exact ht0 (log_inter_hull_zero sc hz ht hk)
  have he : ∀ i, v i ∈ logAlgebraic := Fin.forall_fin_two.mpr ⟨hb, ht⟩
  let H := hull Qbar (range z ∪ v '' {0}ᶜ)
  have hkh : K ≤ H := hull_mono le_rfl subset_union_left
  have htH : t ∈ H := subset_hull _ _ (Or.inr ⟨1, by simp, rfl⟩)
  have hwH : w ∈ H := hty ▸ H.add_mem htH (hkh hyK)
  exact log_outside_joint sc hz hv he 0 (H.mul_mem hwH (hkh hx))

private theorem span_log_disjoint (hz : AlgebraicIndependent L z) :
    Disjoint (span ℚ (range z)) logAlgebraic := by
  apply Submodule.disjoint_def.mpr
  intro x hx hl
  obtain ⟨t, ht, h⟩ := mem_span_finite_of_mem_span hx
  choose f hf using (fun j : t ↦ show ∃ i, z i = (j : ℂ) from ht j.2)
  have hinj : Function.Injective f := fun i j he ↦
    Subtype.ext (by rw [← hf i, ← hf j, he])
  have hr : range (z ∘ f) = (t : Set ℂ) := by
    have he : z ∘ f = ((↑) : t → ℂ) := funext hf
    rw [he, Subtype.range_coe]
  apply span_mem_eq_zero (hz.comp f hinj) _ (logAlgebraic_le_L hl)
  rwa [hr]

private theorem lift_mixed_quotient (hz : AlgebraicIndependent L z)
    (hi : LinearIndependent ℚ ((logOffsets z).mkQ ∘ u)) :
    LinearIndependent ℚ (logAlgebraic.mkQ ∘ Sum.elim u z) := by
  have hu := LinearIndependent.of_comp (logOffsets z).mkQ hi
  have hzi : LinearIndependent ℚ z :=
    (hz.restrictScalars (algebraMap ℚ L).injective).linearIndependent
  have hd := Submodule.range_ker_disjoint hi
  rw [ker_mkQ] at hd
  apply (hu.sum_type hzi (hd.mono_right (show span ℚ (range z) ≤ logOffsets z from
    le_sup_right))).map
  rw [ker_mkQ, Sum.elim_range, span_union]
  apply Submodule.disjoint_def.mpr
  intro x hu' hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.mp hu'
  have h₁ : logAlgebraic ≤ logOffsets z := le_sup_left
  have h₂ : span ℚ (range z) ≤ logOffsets z := le_sup_right
  have ha0 : a = 0 := Submodule.disjoint_def.mp hd a ha
    (by simpa only [add_sub_cancel_right] using (logOffsets z).sub_mem (h₁ hx) (h₂ hb))
  rw [ha0, zero_add] at hx ⊢
  exact Submodule.disjoint_def.mp (span_log_disjoint hz) b hb hx

private theorem mixed_log_pairing (hp : ∀ j, Paired (z j))
    (hb : ∀ i, u i * Complex.exp (u i) ∈ logAlgebraic) :
    ∀ i, PairedOverLogs (Sum.elim u z i) := by
  rintro (i|j)
  · exact paired_over_logs_of_power (hb i)
  · exact paired_over_logs_of_paired (hp j)

/-- Any dependence modulo all offsets forces repetition of a power logarithm. -/
theorem power_in_offset_span [Finite ι] (sc : SC) (hz : AlgebraicIndependent L z)
    (hp : ∀ j, Paired (z j))
    (hi : LinearIndependent ℚ ((logOffsets z).mkQ ∘ u))
    (hb : ∀ i, u i * Complex.exp (u i) ∈ logAlgebraic)
    (hw : (logOffsets z).mkQ w ≠ 0) (hd : w * Complex.exp w ∈ logAlgebraic)
    (hs : (logOffsets z).mkQ w ∈ span ℚ (range ((logOffsets z).mkQ ∘ u))) :
    ∃ i, w = u i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).mp hs
  obtain ⟨i, hci⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hn
    exact hw (hc.symm.trans (by simp [hn]))
  have hr : w - ∑ j, c j • u j ∈ logOffsets z := by
    rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply, map_sub, map_sum, sub_eq_zero]
    simp_rw [map_smul]
    exact hc.symm
  have hn : ∀ j, u j ≠ 0 := (LinearIndependent.of_comp (logOffsets z).mkQ hi).ne_zero
  have hw0 : w ≠ 0 := fun h ↦ hw (by rw [h, map_zero])
  have ha : AlgebraicIndependent L (Sum.elim u z) :=
    absolute_logs_transfer sc (mixed_log_pairing hp hb) (lift_mixed_quotient hz hi)
      (fun _ ↦ Or.inl rfl)
  let K := hull L ((Sum.elim u z) '' {Sum.inl i}ᶜ)
  have hK : Closed K := closed_hull ..
  have htr : Transcendental K (u i) := fun h ↦ outside_deleted_hull ha (.inl i) (hK h)
  have ht (W : Submodule ℚ ℂ) (hle : logOffsets z ≤ W) (hW : ∀ j, j ≠ i → u j ∈ W) :
      w - c i • u i ∈ W := by
    have hsum : ∑ j ∈ Finset.univ.erase i, c j • u j ∈ W :=
      W.sum_mem fun j hj ↦ W.smul_mem _ (hW j (Finset.mem_erase.mp hj).1)
    rw [← Finset.sum_erase_add Finset.univ (fun j ↦ c j • u j) (Finset.mem_univ i)] at hr
    have ht' := W.add_mem (hle hr) hsum
    rwa [add_comm (∑ j ∈ Finset.univ.erase i, c j • u j), ← sub_sub, sub_add_cancel] at ht'
  have hle : logAlgebraic ≤ space K := logAlgebraic_le_L.trans (base_le_hull ..)
  have hzK (j : κ) : z j ∈ K := subset_hull _ _ ⟨.inr j, by simp, rfl⟩
  have huK (j : ι) (hj : j ≠ i) : u j ∈ K :=
    subset_hull _ _ ⟨.inl j, by simpa using hj, rfl⟩
  have he (j : ι) (hj : j ≠ i) : Complex.exp (u j) ∈ K := by
    have hm : u j * Complex.exp (u j) ∈ K := hle (hb j)
    simpa only [mul_div_cancel_left₀ _ (hn j)] using K.div_mem hm (huK j hj)
  have h₁ : logOffsets z ≤ space K := sup_le hle (span_le.mpr (range_subset_iff.mpr hzK))
  have h₂ : logOffsets z ≤ logSpace K hK :=
    sup_le (fun _ h ↦ qbar_le hK h)
      (span_le.mpr (range_subset_iff.mpr fun j ↦ (hp j K hK).mp (hzK j)))
  exact ⟨i, power_affine_rigidity htr (hn i) hw0 (hle (hb i)) (hle hd) hci
    (ht (space K) h₁ huK) (ht (logSpace K hK) h₂ he)⟩

private theorem power_mod_offsets_finite [Finite ι] (sc : SC) (hz : AlgebraicIndependent L z)
    (hp : ∀ j, Paired (z j)) (hb : ∀ i, u i * Complex.exp (u i) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (u i) = q) (hinj : Function.Injective u) :
    LinearIndependent ℚ ((logOffsets z).mkQ ∘ u) := by
  let y := (logOffsets z).mkQ ∘ u
  obtain ⟨β, f, hf, hs, hi⟩ := exists_linearIndependent' ℚ y
  have : Finite β := Finite.of_injective f hf
  have hsur : Function.Surjective f := by
    intro i
    have hsi : y i ∈ span ℚ (range (y ∘ f)) := hs.symm ▸ subset_span (mem_range_self i)
    have hw : (logOffsets z).mkQ (u i) ≠ 0 := by
      rw [mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      exact power_not_in_logOffsets sc hz hp (hb i) (hn i)
    obtain ⟨j, he⟩ := power_in_offset_span (u := u ∘ f) sc hz hp hi
      (fun j ↦ hb (f j)) hw (hb i) hsi
    exact ⟨j, (hinj he).symm⟩
  let e := Equiv.ofBijective f ⟨hf, hsur⟩
  have he : y ∘ f ∘ e.symm = y := by
    funext i
    exact congrArg y (e.apply_symm_apply i)
  change LinearIndependent ℚ y
  exact he ▸ hi.comp e.symm e.symm.injective

theorem power_mod_offsets (sc : SC) (hz : AlgebraicIndependent L z)
    (hp : ∀ j, Paired (z j)) (hb : ∀ i, u i * Complex.exp (u i) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (u i) = q) (hinj : Function.Injective u) :
    LinearIndependent ℚ ((logOffsets z).mkQ ∘ u) := by
  apply linearIndependent_iff'ₛ.mpr
  intro s
  apply linearIndepOn_finset_iffₛ.mp
  exact power_mod_offsets_finite (u := fun i : s ↦ u i) sc hz hp (fun i ↦ hb i)
    (fun i ↦ hn i) (hinj.comp Subtype.val_injective)

/-- Combined quotient independence. There is no disjointness hypothesis
between the two classes of equations. -/
theorem mixed_power_quotient (sc : SC) (hz : LinearIndependent ℚ z)
    (hp : ∀ j, Paired (z j)) (hb : ∀ i, u i * Complex.exp (u i) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (u i) = q) (hinj : Function.Injective u) :
    LinearIndependent ℚ (logAlgebraic.mkQ ∘ Sum.elim u z) := by
  have ha := paired_transfer sc hz hp
  exact lift_mixed_quotient ha (power_mod_offsets sc ha hp hb hn hinj)

/-- Choose either coordinate at every index in the combined family. -/
theorem mixed_power_transfer (sc : SC) (hz : LinearIndependent ℚ z)
    (hp : ∀ j, Paired (z j)) (hb : ∀ i, u i * Complex.exp (u i) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (u i) = q) (hinj : Function.Injective u)
    {w : ι ⊕ κ → ℂ}
    (hw : ∀ i, w i = Sum.elim u z i ∨ w i = Complex.exp (Sum.elim u z i)) :
    AlgebraicIndependent L w :=
  absolute_logs_transfer sc (mixed_log_pairing hp hb)
    (mixed_power_quotient sc hz hp hb hn hinj) hw

/-- In particular the irrational power values and the ordinary paired
arguments are jointly algebraically independent over L. -/
theorem mixed_power_values (sc : SC) (hz : LinearIndependent ℚ z)
    (hp : ∀ j, Paired (z j)) (hb : ∀ i, u i * Complex.exp (u i) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (u i) = q) (hinj : Function.Injective u) :
    AlgebraicIndependent L (Sum.elim (Complex.exp ∘ u) z) := by
  apply mixed_power_transfer sc hz hp hb hn hinj
  rintro (i|j)
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Changing any subset of a seed family to its exponentials does not
alter its Liouvillian closure. -/
theorem closure_of_coordinate_choice {r s : κ → ℂ}
    (h : ∀ j, r j = s j ∨ r j = Complex.exp (s j)) :
    liouvillianClosure (range r) = liouvillianClosure (range s) := by
  apply le_antisymm
  · apply closure_minimal (closed_closure _) (expLogClosed_closure _)
    rintro _ ⟨j, rfl⟩
    have hm := seed_le (range s) (mem_range_self j)
    rcases h j with e|e
    · rwa [e]
    · rw [e]
      exact (expLogClosed_closure _ _).mp hm
  · apply closure_minimal (closed_closure _) (expLogClosed_closure _)
    rintro _ ⟨j, rfl⟩
    have hm := seed_le (range r) (mem_range_self j)
    rcases h j with e|e
    · rwa [← e]
    · exact (expLogClosed_closure _ _).mpr (e ▸ hm)

/-- Any disjoint part of the mixed family can serve as seeds. Either
coordinate is allowed at each seed and each observation separately. -/
theorem mixed_power_relative (sc : SC) {ι' κ' : Type} {v : ι' → ℂ} {y : κ' → ℂ}
    (hz : LinearIndependent ℚ (Sum.elim z y)) (hp : ∀ j, Paired (z j))
    (hp' : ∀ j, Paired (y j))
    (hb : ∀ i, u i * Complex.exp (u i) ∈ logAlgebraic)
    (hb' : ∀ i, v i * Complex.exp (v i) ∈ logAlgebraic)
    (hn : ∀ i, ¬ ∃ q : ℚ, Complex.exp (u i) = q)
    (hn' : ∀ i, ¬ ∃ q : ℚ, Complex.exp (v i) = q)
    (hinj : Function.Injective (Sum.elim u v))
    {w : ι ⊕ κ → ℂ} {r : ι' ⊕ κ' → ℂ}
    (hw : ∀ i, w i = Sum.elim u z i ∨ w i = Complex.exp (Sum.elim u z i))
    (hr : ∀ i, r i = Sum.elim v y i ∨ r i = Complex.exp (Sum.elim v y i)) :
    AlgebraicIndependent (liouvillianClosure (range r)) w := by
  rw [closure_of_coordinate_choice hr]
  apply relative_logs_transfer sc (mixed_log_pairing hp hb) (mixed_log_pairing hp' hb') _ hw
  let e := Equiv.sumSumSumComm ι κ ι' κ'
  have he : Sum.elim (Sum.elim u z) (Sum.elim v y) =
      Sum.elim (Sum.elim u v) (Sum.elim z y) ∘ e := by
    funext i
    rcases i with (i|i)|(i|i) <;> rfl
  have hi : LinearIndependent ℚ (logAlgebraic.mkQ ∘
      Sum.elim (Sum.elim u v) (Sum.elim z y)) := by
    apply mixed_power_quotient sc hz _ _ _ hinj
    · rintro (j|j)
      · exact hp j
      · exact hp' j
    · rintro (i|i)
      · exact hb i
      · exact hb' i
    · rintro (i|i)
      · exact hn i
      · exact hn' i
  rw [he]
  exact hi.comp _ e.injective

end ExactResults.LiouvillianPowerMixed
end
