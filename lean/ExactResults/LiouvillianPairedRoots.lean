module

public import ExactResults.LiouvillianTranslation

/-!
# Dependence among interalgebraic exponential pairs

A rational linear dependence of nonzero paired points forces two points to
be rational multiples. The argument separates the unconditional translation
argument from the single application of Schanuel's conjecture to the basis.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianPairedRoots
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTranslation

open Set Submodule

variable {K : CField} {x w : ℂ}

/-- Rational scaling preserves both directions of algebraic recovery. -/
theorem paired_smul (hx : Paired x) (r : ℚ) : Paired (r • x) := by
  intro F hF
  by_cases hr : r = 0
  · rw [hr, zero_smul, Complex.exp_zero]
    exact iff_of_true F.zero_mem F.one_mem
  change r • x ∈ space F ↔ r • x ∈ logSpace F hF
  rw [(space F).smul_mem_iff hr, (logSpace F hF).smul_mem_iff hr]
  exact hx F hF

/-- If the difference is transcendental inside K and x is outside K, the
two singleton hulls intersect only in the algebraic numbers. -/
theorem intersection_of_difference (hK : Closed K) (hn : x ∉ K)
    (ht : w - x ∈ K) (ht' : w - x ∉ Qbar) {u : ℂ}
    (hx : u ∈ hull Qbar {x}) (hw : u ∈ hull Qbar {w}) : u ∈ Qbar := by
  by_contra hu
  have hw' : w ∈ hull Qbar {x} :=
    hull_le (closed_hull ..) (base_le_hull ..) (singleton_subset_iff.mpr hx)
      (exchange_hull closed_Qbar hu hw)
  have ht'' : w - x ∈ hull Qbar {x} :=
    (hull Qbar {x}).sub_mem hw' (subset_hull _ _ (mem_singleton _))
  exact hn (hull_le hK (qbar_le hK) (singleton_subset_iff.mpr ht)
    (exchange_hull closed_Qbar ht' ht''))

private theorem ratio_in_hull (σ : ℂ →ₐ[K] ℂ) (hx : Paired x) (hs : σ x = x + 1) :
    σ (Complex.exp x) / Complex.exp x ∈ hull Qbar {x} := by
  let A := hull Qbar {x}
  let B := A.comap (σ.restrictScalars ℚ)
  have hA : Closed A := closed_hull ..
  have hB : Closed B := closed_comap hA _
  have ha : x ∈ A := subset_hull _ _ (mem_singleton _)
  have hb : x ∈ B := by
    change σ x ∈ A
    rw [hs]
    exact A.add_mem ha A.one_mem
  exact A.div_mem ((hx B hB).mp hb) ((hx A hA).mp ha)

/-- A translated pair cannot have both its additive and multiplicative
differences in a smaller closed field unless its additive difference is
already algebraic over ℚ. No transcendence conjecture is used here. -/
theorem paired_difference (hK : Closed K) (hn : x ∉ K) (hx : Paired x) (hw : Paired w)
    (ht : w - x ∈ K) (he : Complex.exp (w - x) ∈ K) : w - x ∈ Qbar := by
  by_contra ht'
  obtain ⟨σ, hsx⟩ := exists_translation (F := K) (x := x) (fun h ↦ hn (hK h))
  have hc {u : ℂ} (hu : u ∈ K) : σ u = u := σ.commutes (⟨u, hu⟩ : K)
  have hsw : σ w = w + 1 := by
    have h := hc ht
    rw [map_sub, hsx] at h
    rw [eq_add_of_sub_eq h]
    ring
  have heq : σ (Complex.exp x) / Complex.exp x = σ (Complex.exp w) / Complex.exp w := by
    have h := hc he
    rw [Complex.exp_sub, map_div₀, div_eq_div_iff
      ((map_ne_zero_iff σ σ.injective).mpr (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)] at h
    rw [div_eq_div_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)]
    exact (mul_comm _ _).trans h.symm
  have hm : σ (Complex.exp x) / Complex.exp x ∈ Qbar :=
    intersection_of_difference hK hn ht ht' (ratio_in_hull σ hx hsx)
      (heq.symm ▸ ratio_in_hull σ hw hsw)
  let a : Qbar := ⟨_, hm⟩
  have ha : a ≠ 0 := by
    intro h
    exact div_ne_zero ((map_ne_zero_iff σ σ.injective).mpr (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _) (congrArg Subtype.val h)
  let τ : ℂ →ₐ[Qbar] ℂ := AlgHom.mk' σ.toRingHom (by
    intro c z
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    exact congrArg (fun u ↦ u * σ z) (hc (qbar_le hK c.2)))
  have hy : τ (Complex.exp x) = algebraMap Qbar ℂ a * Complex.exp x :=
    (div_mul_cancel₀ _ (Complex.exp_ne_zero _)).symm
  have h := algebraic_of_translation τ hsx ha hy ((paired_iff _).mp hx).1
  exact hn (qbar_le hK ((hx _ closed_Qbar).mpr (closed_Qbar h)))

variable {ι : Type} {z : ι → ℂ}

/-- For an algebraically independent tuple of paired points, every nonzero
paired point in its rational span belongs to a single coordinate line. -/
theorem paired_in_span [Finite ι] (hi : AlgebraicIndependent Qbar z)
    (hp : ∀ i, Paired (z i)) (hw : Paired w) (h0 : w ≠ 0) (hs : w ∈ span ℚ (range z)) :
    ∃ i, ∃ c : ℚ, c ≠ 0 ∧ w = c • z i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℚ).mp hs
  obtain ⟨i, hci⟩ : ∃ i, c i ≠ 0 := by
    by_contra! hn
    exact h0 (hc.symm.trans (by simp [hn]))
  let K := hull Qbar (z '' {i}ᶜ)
  have hK : Closed K := closed_hull ..
  have hn : c i • z i ∉ K :=
    fun h ↦ outside_deleted_hull hi i (((space K).smul_mem_iff hci).mp h)
  have ht (W : Submodule ℚ ℂ) (hW : ∀ j, j ≠ i → z j ∈ W) : w - c i • z i ∈ W := by
    have he := (Finset.sum_erase_add Finset.univ (fun j ↦ c j • z j)
      (Finset.mem_univ i)).trans hc
    rw [← eq_sub_of_add_eq he]
    exact W.sum_mem fun j hj ↦ W.smul_mem _ (hW j (Finset.mem_erase.mp hj).1)
  have hz (j : ι) (hj : j ≠ i) : z j ∈ K := subset_hull _ _ ⟨j, hj, rfl⟩
  have hm := paired_difference hK hn (paired_smul (hp i) (c i)) hw (ht (space K) hz)
    (ht (logSpace K hK) fun j hj ↦ (hp j _ hK).mp (hz j hj))
  refine ⟨i, c i, hci, sub_eq_zero.mp (span_mem_eq_zero hi ?_ hm)⟩
  exact ht _ (fun j _ ↦ subset_span (mem_range_self j))

private theorem paired_finite_independent [Finite ι] (sc : SC) (hp : ∀ i, Paired (z i))
    (h0 : ∀ i, z i ≠ 0) (hsep : ∀ i j, ∀ c : ℚ, z i = c • z j → i = j) :
    LinearIndependent ℚ z := by
  obtain ⟨κ, f, hf, hs, hi⟩ := exists_linearIndependent' ℚ z
  have : Finite κ := Finite.of_injective f hf
  have hp' : ∀ j, Paired ((z ∘ f) j) := fun j ↦ hp (f j)
  have hai := (tracked_independent sc (tracked_Qbar hi) (coupled_of_paired hp')).1
  have hsur : Function.Surjective f := by
    intro i
    have hsi : z i ∈ span ℚ (range (z ∘ f)) := hs.symm ▸ subset_span (mem_range_self i)
    obtain ⟨j, c, _, he⟩ := paired_in_span hai hp' (hp i) (h0 i) hsi
    exact ⟨j, (hsep i (f j) c he).symm⟩
  let e := Equiv.ofBijective f ⟨hf, hsur⟩
  have he : z ∘ f ∘ e.symm = z := by
    funext i
    exact congrArg z (e.apply_symm_apply i)
  exact he ▸ hi.comp e.symm e.symm.injective

/-- Under SC, a family of nonzero paired coordinates is rationally linearly
independent as soon as no two coordinates are rational multiples. -/
theorem paired_linearIndependent (sc : SC) (hp : ∀ i, Paired (z i))
    (h0 : ∀ i, z i ≠ 0) (hsep : ∀ i j, ∀ c : ℚ, z i = c • z j → i = j) :
    LinearIndependent ℚ z := by
  apply linearIndependent_iff'ₛ.mpr
  intro s
  apply linearIndepOn_finset_iffₛ.mp
  exact paired_finite_independent (z := fun i : s ↦ z i) sc (fun i ↦ hp i) (fun i ↦ h0 i)
    (fun i j c h ↦ Subtype.ext (hsep i j c h))

/-- Pairwise rational separation suffices for algebraic independence over L. -/
theorem paired_separated_transfer (sc : SC) (hp : ∀ i, Paired (z i))
    (h0 : ∀ i, z i ≠ 0) (hsep : ∀ i j, ∀ c : ℚ, z i = c • z j → i = j) :
    AlgebraicIndependent L z :=
  paired_transfer sc (paired_linearIndependent sc hp h0 hsep) hp

/-- Exact criterion including zero entries, repetitions and both signs. -/
theorem paired_iff_separated (sc : SC) (hp : ∀ i, Paired (z i)) :
    AlgebraicIndependent L z ↔ (∀ i, z i ≠ 0) ∧
      ∀ i j, ∀ c : ℚ, z i = c • z j → i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ paired_separated_transfer sc hp h.1 h.2⟩
  have hi := (paired_iff_independent sc hp).mpr h
  exact ⟨hi.ne_zero, fun i j c he ↦ hi.eq_of_smul_apply_eq_smul_apply 1 c i j one_ne_zero
    ((one_smul _ _).trans he)⟩

/-- A nonzero paired point is transcendental over the algebraic numbers. -/
theorem paired_transcendental (sc : SC) (hp : Paired x) (h0 : x ≠ 0) :
    Transcendental Qbar x := by
  have hi : LinearIndependent ℚ (fun _ : Unit ↦ x) :=
    paired_linearIndependent sc (fun _ ↦ hp) (fun _ ↦ h0)
      (fun i j _ _ ↦ Subsingleton.elim i j)
  exact (tracked_independent sc (tracked_Qbar hi) (coupled_of_paired (fun _ ↦ hp))).1.transcendental ()

end ExactResults.LiouvillianPairedRoots
end
