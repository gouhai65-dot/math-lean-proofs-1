module

public import ExactResults.LiouvillianTransfer
public import ExactResults.LiouvillianFiniteSupport

/-!
# Transfer over the entire field, with arbitrary independent seeds
-/

public section
noncomputable section
namespace ExactResults.LiouvillianMain
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer

open Set Cardinal Algebra

variable {ι κ : Type} {K F : CField} {z w : ι → ℂ} {v : κ → ℂ}

theorem restrict_independent (hle : K ≤ F) (h : AlgebraicIndependent F z) :
    AlgebraicIndependent K z := by
  let : Algebra K F := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower K F ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact h.restrictScalars (algebraMap K F).injective

/-- The whole-tuple transfer, under the equality of the two algebraic closures.
No coordinatewise pairing is required for this finite theorem. -/
theorem coupled_transfer [Finite ι] (sc : SC) (hz : LinearIndependent ℚ z) (hc : Coupled z) :
    AlgebraicIndependent L z ∧ AlgebraicIndependent L (Complex.exp ∘ z) := by
  have ht : ∀ K, Reach ∅ K → Tracked K z := by
    rintro K ⟨s, hs, -, ht⟩
    have heq : hull Qbar s = Qbar := le_antisymm
      (hull_le closed_Qbar le_rfl (hs.trans (empty_subset _))) (base_le_hull ..)
    rw [heq] at ht
    exact tracked_tower sc closed_Qbar (tracked_Qbar hz) hc ht
  exact ⟨independent_of_towers fun K h ↦ (tracked_independent sc (ht K h) hc).1,
    independent_of_towers fun K h ↦ (tracked_independent sc (ht K h) hc).2⟩

theorem seed_tracked {t : Set ℂ} (sc : SC) (hf : t.Finite)
    (hv : ∀ x ∈ t, Paired x) (hj : LinearIndependent ℚ (Sum.elim z ((↑) : t → ℂ))) :
    Tracked (hull Qbar t) z := by
  have : Finite t := hf
  let u : t → ℂ := (↑)
  have hi : LinearIndependent ℚ u := hj.comp Sum.inr Sum.inr_injective
  have hc : Coupled u := coupled_of_paired fun i ↦ hv i i.2
  have hu : AlgebraicIndependent Qbar u := (tracked_independent sc (tracked_Qbar hi) hc).1
  have hr := trdeg_generated hu
  have hm : ∀ i, u i ∈ hull Qbar t := fun i ↦ subset_hull _ _ i.2
  refine ⟨t, hf, u, ?_, hm, (hc _ (closed_hull ..)).mp hm, hj⟩
  rw [hull_trdeg, trdeg_eq_zero (R := ℚ) (A := Qbar), zero_add]
  have he : range u = t := Subtype.range_coe
  exact (congrArg (fun s : Set ℂ ↦ trdeg Qbar (IntermediateField.adjoin Qbar s)) he.symm).trans hr

theorem reach_tracked [Finite ι] (sc : SC) (hz : Coupled z)
    (hv : ∀ i, Paired (v i)) (hj : LinearIndependent ℚ (Sum.elim z v))
    (ht : Reach (range v) K) : Tracked K z := by
  obtain ⟨t, htv, hf, hK⟩ := ht
  have hex : ∀ x : t, ∃ i, v i = x := fun x ↦ htv x.2
  choose f h using hex
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (by rw [← h x, ← h y, he])
  have heq : Sum.elim z ((↑) : t → ℂ) = Sum.elim z v ∘ Sum.map id f := by
    funext i
    rcases i with i|i
    · rfl
    · exact (h i).symm
  apply tracked_tower sc (closed_hull ..) _ hz hK
  apply seed_tracked sc hf
  · intro x hx
    obtain ⟨j, rfl⟩ := htv hx
    exact hv j
  · rw [heq]
    exact hj.comp _ (Sum.map_injective.mpr ⟨Function.injective_id, hi⟩)

/-- Recovery permits a change of observables, e.g. from 2ix to x. -/
theorem relative_recovery [Finite ι] (sc : SC) (hz : Coupled z)
    (hv : ∀ i, Paired (v i)) (hj : LinearIndependent ℚ (Sum.elim z v))
    (recover : ∀ K : CField, Closed K → (∀ i, w i ∈ K) → ∀ i, z i ∈ K) :
    AlgebraicIndependent (liouvillianClosure (range v)) w := by
  apply independent_of_towers
  intro F hF
  have hm : ∀ i, z i ∈ hull F (range w) :=
    recover _ (closed_hull ..) fun i ↦ subset_hull _ _ (mem_range_self i)
  exact recover_independent sc (reach_tracked sc hz hv hj hF) hm ((hz _ (closed_hull ..)).mp hm)

/-- Arbitrary index sets of observations and parameters. Each polynomial sees
finitely many observations and a finite tower over finitely many parameters. -/
theorem relative_coordinates (sc : SC) (hz : ∀ i, Paired (z i))
    (hv : ∀ i, Paired (v i)) (hj : LinearIndependent ℚ (Sum.elim z v))
    (recover : ∀ i, ∀ K : CField, Closed K → w i ∈ K → z i ∈ K) :
    AlgebraicIndependent (liouvillianClosure (range v)) w := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  have : Finite t := ht
  apply relative_recovery (z := fun i : t ↦ z i) sc (coupled_of_paired fun i ↦ hz i) hv
  · let f : t ⊕ κ → ι ⊕ κ := Sum.map Subtype.val id
    have heq : Sum.elim (fun i : t ↦ z i) v = Sum.elim z v ∘ f := by
      funext i
      cases i <;> rfl
    rw [heq]
    exact hj.comp f (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩)
  · exact fun K hK hw i ↦ recover i K hK (hw i)

/-- Relative Liouvillian independence. -/
theorem relative_transfer (sc : SC) (hz : ∀ i, Paired (z i))
    (hv : ∀ i, Paired (v i)) (hj : LinearIndependent ℚ (Sum.elim z v)) :
    AlgebraicIndependent (liouvillianClosure (range v)) z :=
  relative_coordinates sc hz hv hj fun _ _ _ h ↦ h

/-- The paired form of Lemma 2, including infinite families. -/
theorem paired_transfer (sc : SC) (hz : LinearIndependent ℚ z) (hp : ∀ i, Paired (z i)) :
    AlgebraicIndependent L z := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  have : Finite t := ht
  exact (coupled_transfer sc (hz.comp (fun i : t ↦ (i : ι)) Subtype.val_injective)
    (coupled_of_paired fun i ↦ hp i)).1

theorem paired_iff_independent (sc : SC) (hp : ∀ i, Paired (z i)) :
    LinearIndependent ℚ z ↔ AlgebraicIndependent L z :=
  ⟨fun h ↦ paired_transfer sc h hp,
    fun h ↦ (h.restrictScalars (algebraMap ℚ L).injective).linearIndependent⟩

theorem paired_trdeg (sc : SC) (hz : LinearIndependent ℚ z) (hp : ∀ i, Paired (z i)) :
    trdeg L (IntermediateField.adjoin L (range z)) = #ι :=
  trdeg_generated (paired_transfer sc hz hp)

end ExactResults.LiouvillianMain
