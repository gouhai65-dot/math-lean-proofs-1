module

public import ExactResults.LiouvillianTower
public import ExactResults.LiouvillianLogSpace

/-!
# Independence transfer through a finite tower

The two halves of the induction are separated. A witness records arguments,
their exponentials, the absolute transcendence degree and joint rational
independence. Only after the witness is extended is SC used again.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianTower

open Set Cardinal Algebra Submodule

/-- The two *whole* tuples are interalgebraic over the algebraic numbers. -/
def Coupled {ι : Type*} (z : ι → ℂ) : Prop :=
  ∀ K : CField, Closed K → ((∀ i, z i ∈ K) ↔ ∀ i, Complex.exp (z i) ∈ K)

/-- Coordinatewise interalgebraicity. The pointwise version passes to
subtuples, unlike the whole-tuple hypothesis. -/
def Paired (z : ℂ) : Prop :=
  ∀ K : CField, Closed K → (z ∈ K ↔ Complex.exp z ∈ K)

theorem paired_iff (z : ℂ) : Paired z ↔
    IsAlgebraic (IntermediateField.adjoin Qbar {z}) (Complex.exp z) ∧
    IsAlgebraic (IntermediateField.adjoin Qbar {Complex.exp z}) z := by
  constructor
  · intro h
    exact ⟨mem_hull.mp ((h _ (closed_hull ..)).mp (subset_hull _ _ (mem_singleton z))),
      mem_hull.mp ((h _ (closed_hull ..)).mpr (subset_hull _ _ (mem_singleton _)))⟩
  · rintro ⟨h₁, h₂⟩ K hK
    exact ⟨fun h ↦ hull_le hK (qbar_le hK) (singleton_subset_iff.mpr h) (mem_hull.mpr h₁),
      fun h ↦ hull_le hK (qbar_le hK) (singleton_subset_iff.mpr h) (mem_hull.mpr h₂)⟩

theorem coupled_of_paired {ι : Type*} {z : ι → ℂ} (hp : ∀ i, Paired (z i)) :
    Coupled z := fun K hK ↦ forall_congr' fun i ↦ hp i K hK

/-- A finite witness for an absolute application of SC. -/
def Tracked {ι : Type} (K : CField) (z : ι → ℂ) : Prop :=
  ∃ (α : Type) (_ : Finite α) (u : α → ℂ), trdeg ℚ K = #α ∧
    (∀ i, u i ∈ K) ∧ (∀ i, Complex.exp (u i) ∈ K) ∧ LinearIndependent ℚ (Sum.elim z u)

variable {ι α : Type} {K F : CField} {z w : ι → ℂ} {u : α → ℂ} {a b : ℂ}

theorem tracked_Qbar (h : LinearIndependent ℚ z) : Tracked Qbar z := by
  refine ⟨Empty, inferInstance, Empty.elim, by rw [trdeg_eq_zero, mk_eq_zero_iff.mpr inferInstance],
    fun i ↦ i.elim, fun i ↦ i.elim, ?_⟩
  let e : (ι ⊕ Empty) ≃ ι := Equiv.sumEmpty ι Empty
  have he : Sum.elim z (Empty.elim : Empty → ℂ) = z ∘ e := by
    funext i
    cases i with
    | inl => rfl
    | inr j => exact j.elim
  rw [he]
  exact h.comp _ e.injective

/-- A comparison lemma for any recovery coordinates w of the same length. -/
theorem recover_independent [Finite ι] (sc : SC) (ht : Tracked K z)
    (hx : ∀ i, z i ∈ hull K (range w)) (hy : ∀ i, Complex.exp (z i) ∈ hull K (range w)) :
    AlgebraicIndependent K w := by
  obtain ⟨α, hα, u, hr, hu, he, hi⟩ := ht
  have h := sc_bound sc hi (hull K (range w))
    (by rintro (i|i); exact hx i; exact base_le_hull _ _ (hu i))
    (by rintro (i|i); exact hy i; exact base_le_hull _ _ (he i))
  rw [mk_sum, lift_id, lift_id, hull_trdeg, hr, add_comm (#α)] at h
  exact independent_of_trdeg ((add_le_add_iff_of_lt_aleph0 (mk_lt_aleph0 α)).mp h)

theorem tracked_independent [Finite ι] (sc : SC) (ht : Tracked K z) (hc : Coupled z) :
    AlgebraicIndependent K z ∧ AlgebraicIndependent K (Complex.exp ∘ z) := by
  have hx : ∀ i, z i ∈ hull K (range z) := fun i ↦ subset_hull _ _ (mem_range_self i)
  have hy : ∀ i, Complex.exp (z i) ∈ hull K (range (Complex.exp ∘ z)) :=
    fun i ↦ subset_hull _ _ (mem_range_self (f := Complex.exp ∘ z) i)
  exact ⟨recover_independent sc ht hx ((hc _ (closed_hull ..)).mp hx),
    recover_independent sc ht ((hc _ (closed_hull ..)).mpr hy) hy⟩

/-- Algebraic independence at the *old* level forbids dependence of the
argument of a strict step. This statement itself is unconditional. -/
theorem step_not_span [Finite ι] (hK : Closed K)
    (hz : AlgebraicIndependent K z) (he : AlgebraicIndependent K (Complex.exp ∘ z))
    (hu : ∀ i, u i ∈ K) (hv : ∀ i, Complex.exp (u i) ∈ K)
    (hs : Step K a b) (hn : b ∉ K) :
    a ∉ span ℚ (range (Sum.elim z u)) := by
  have h₁ : span ℚ (range u) ≤ space K := span_le.mpr (range_subset_iff.mpr hu)
  have h₂ : span ℚ (range u) ≤ logSpace K hK := span_le.mpr (range_subset_iff.mpr hv)
  rw [Sum.elim_range, span_union]
  intro h
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sup.mp h
  have hyK : y ∈ K := h₁ hy
  have heyK : Complex.exp y ∈ K := h₂ hy
  apply hn
  rcases hs with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · have hxK : x ∈ K := by simpa only [add_sub_cancel_right] using K.sub_mem ha hyK
    rw [span_mem_eq_zero hz hx hxK, zero_add]
    exact heyK
  · have hxK : Complex.exp x ∈ K := by
      have hh := K.div_mem ha heyK
      rwa [← Complex.exp_sub, add_sub_cancel_right] at hh
    rw [exp_span_eq_zero he hx hxK, zero_add]
    exact hyK

theorem extend_joint (h : LinearIndependent ℚ (Sum.elim z u))
    (ha : a ∉ span ℚ (range (Sum.elim z u))) :
    LinearIndependent ℚ (Sum.elim z (fun i : Option α ↦ i.elim a u)) := by
  let f : (ι ⊕ Option α) → Option (ι ⊕ α) := Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
  have hf : Function.Injective f := by
    rintro (i|(_|i)) (j|(_|j)) <;> simp [f]
  have heq : Sum.elim z (fun i : Option α ↦ i.elim a u) =
      (fun i : Option (ι ⊕ α) ↦ i.elim a (Sum.elim z u)) ∘ f := by
    funext i
    rcases i with i|(_|i) <;> rfl
  rw [heq]
  apply LinearIndependent.comp _ _ hf
  exact linearIndependent_option.mpr ⟨h, ha⟩

theorem tracked_step [Finite ι] (hK : Closed K) (ht : Tracked K z)
    (hi : AlgebraicIndependent K z ∧ AlgebraicIndependent K (Complex.exp ∘ z))
    (hs : Step K a b) (hn : b ∉ K) : Tracked (hull K {b}) z := by
  obtain ⟨α, hα, u, hr, hu, he, h⟩ := ht
  refine ⟨Option α, inferInstance, fun i ↦ i.elim a u, ?_, ?_, ?_,
    extend_joint h (step_not_span hK hi.1 hi.2 hu he hs hn)⟩
  · rw [strict_trdeg_abs hK hn, hr, mk_option]
  · rintro (_|i)
    · exact (step_mem hs).1
    · exact base_le_hull _ _ (hu i)
  · rintro (_|i)
    · exact (step_mem hs).2
    · exact base_le_hull _ _ (he i)

theorem tracked_tower [Finite ι] (sc : SC) (hK : Closed K) (ht : Tracked K z)
    (hc : Coupled z) (htower : Tower K F) : Tracked F z := by
  induction htower with
  | start => exact ht
  | extend h hs hn ih =>
    exact tracked_step (tower_closed hK h) ih (tracked_independent sc ih hc) hs hn

end ExactResults.LiouvillianTransfer
