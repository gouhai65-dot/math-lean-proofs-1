module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Incidence blocks and invariant subspaces

The map from coordinates to labels specifies the blocks. The input algebra
contains every diagonal block and its elements supported away from the
diagonal blocks are nilpotent. These two hypotheses are explicit. Their
derivation from differential forms on the variety is a separate argument.

The relation points from an output label to an input label. The invariant
subspaces of the natural column representation correspond to lower sets.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianIncidence

open Matrix

variable {K α ι : Type} [Field K] [Fintype α] [DecidableEq α]

def incidenceFull (p : α → ι) (D : Subalgebra K (Matrix α α K)) : Prop :=
  ∀ a b, p a = p b → Matrix.single a b (1 : K) ∈ D

def incidenceNil (p : α → ι) (D : Subalgebra K (Matrix α α K)) : Prop :=
  ∀ M ∈ D, (∀ a b, p a = p b → M a b = 0) → IsNilpotent M

def incidenceRel (p : α → ι) (D : Subalgebra K (Matrix α α K)) (i j : ι) : Prop :=
  ∃ M ∈ D, ∃ a b, p a = i ∧ p b = j ∧ M a b ≠ 0

variable {p : α → ι} {D : Subalgebra K (Matrix α α K)} {i j k : ι}
  {M : Matrix α α K} {a b : α}

theorem incidence_single (hd : incidenceFull p D) (h : incidenceRel p D i j)
    (ha : p a = i) (hb : p b = j) (x : K) :
    Matrix.single a b x ∈ D := by
  obtain ⟨N, hN, r, s, hr, hs, hn⟩ := h
  have he := D.mul_mem (D.mul_mem (hd a r (ha.trans hr.symm)) hN)
    (hd s b (hs.trans hb.symm))
  rw [Matrix.single_mul_mul_single, one_mul, mul_one] at he
  have hx := D.smul_mem he (x * (N r s)⁻¹)
  rwa [Matrix.smul_single, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one] at hx

theorem incidence_matrix_iff (hd : incidenceFull p D) :
    M ∈ D ↔ ∀ a b, M a b ≠ 0 → incidenceRel p D (p a) (p b) := by
  refine ⟨fun h a b hn ↦ ⟨M, h, a, b, rfl, rfl, hn⟩, fun h ↦ ?_⟩
  rw [Matrix.matrix_eq_sum_single M]
  refine D.sum_mem fun a _ ↦ D.sum_mem fun b _ ↦ ?_
  by_cases hz : M a b = 0
  · simp [hz]
  exact incidence_single hd (h a b hz) rfl rfl _

theorem incidence_block (hd : incidenceFull p D)
    (hs : ∀ a b, M a b ≠ 0 → p a = i ∧ p b = j) :
    M ∈ D ↔ M = 0 ∨ incidenceRel p D i j := by
  constructor
  · intro hm
    by_cases hz : M = 0
    · exact Or.inl hz
    right
    by_contra hn
    apply hz
    ext a b
    by_contra hne
    exact hn ⟨M, hm, a, b, (hs a b hne).1, (hs a b hne).2, hne⟩
  · rintro (rfl | hr)
    · exact D.zero_mem
    apply (incidence_matrix_iff hd).mpr
    intro a b hne
    rwa [(hs a b hne).1, (hs a b hne).2]

theorem incidence_refl (hd : incidenceFull p D) (hp : Function.Surjective p) (i : ι) :
    incidenceRel p D i i := by
  obtain ⟨a, ha⟩ := hp i
  exact ⟨_, hd a a rfl, a, a, ha, ha, by simp⟩

theorem incidence_trans (hd : incidenceFull p D)
    (hij : incidenceRel p D i j) (hjk : incidenceRel p D j k) :
    incidenceRel p D i k := by
  obtain ⟨_, _, a, b, ha, hb, _⟩ := id hij
  obtain ⟨_, _, _, c, _, hc, _⟩ := id hjk
  have he := D.mul_mem (incidence_single hd hij ha hb 1) (incidence_single hd hjk hb hc 1)
  rw [Matrix.single_mul_single_same, mul_one] at he
  exact ⟨_, he, a, c, ha, hc, by simp⟩

theorem incidence_nil_fixed {v : α → K} (hn : IsNilpotent M) (hv : M *ᵥ v = v) :
    v = 0 := by
  have hpow (n : ℕ) : M ^ n *ᵥ v = v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, ih]
  obtain ⟨n, hzero⟩ := hn
  rw [← hpow n, hzero, Matrix.zero_mulVec]

theorem incidence_antisymm (hd : incidenceFull p D) (hn : incidenceNil p D)
    (hij : incidenceRel p D i j) (hji : incidenceRel p D j i) :
    i = j := by
  by_contra hne
  obtain ⟨_, _, a, b, ha, hb, _⟩ := id hij
  have hab : a ≠ b := fun he ↦ hne (ha.symm.trans ((congrArg p he).trans hb))
  let N := Matrix.single a b (1 : K) + Matrix.single b a (1 : K)
  have hN : N ∈ D := D.add_mem (incidence_single hd hij ha hb 1)
    (incidence_single hd hji hb ha 1)
  have hz : ∀ r s, p r = p s → N r s = 0 := by
    intro r s hrs
    have h₁ : ¬(a = r ∧ b = s) := by
      rintro ⟨rfl, rfl⟩
      exact hne (ha.symm.trans (hrs.trans hb))
    have h₂ : ¬(b = r ∧ a = s) := by
      rintro ⟨rfl, rfl⟩
      exact hne (ha.symm.trans (hrs.symm.trans hb))
    simp [N, h₁, h₂]
  let v : α → K := Pi.single a (1 : K) + Pi.single b (1 : K)
  have hv : N *ᵥ v = v := by
    simp [N, v, Matrix.add_mulVec, Matrix.single_mulVec_eq, hab, hab.symm]
  have he := congrFun (incidence_nil_fixed (hn N hN hz) hv) a
  simp [v, hab] at he

@[instance_reducible] def incidenceOrder (hd : incidenceFull p D) (hp : Function.Surjective p)
    (hn : incidenceNil p D) : PartialOrder ι where
  le := incidenceRel p D
  le_refl := incidence_refl hd hp
  le_trans _ _ _ := incidence_trans hd
  le_antisymm _ _ := incidence_antisymm hd hn

def incidenceStable (D : Subalgebra K (Matrix α α K)) (S : Submodule K (α → K)) : Prop :=
  ∀ M ∈ D, ∀ v ∈ S, M *ᵥ v ∈ S

def incidenceLabels (p : α → ι) (S : Submodule K (α → K)) : Set ι :=
  {i | ∀ a, p a = i → Pi.single a (1 : K) ∈ S}

def incidenceSpace (K : Type) [Field K] (p : α → ι) (I : Set ι) : Submodule K (α → K) where
  carrier := {v | ∀ a, p a ∉ I → v a = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := by
    intro v w hv hw a ha
    rw [Pi.add_apply, hv a ha, hw a ha, add_zero]
  smul_mem' := by
    intro t v hv a ha
    rw [Pi.smul_apply, hv a ha, smul_zero]

variable {S S' : Submodule K (α → K)} {I : Set ι}

theorem incidence_labels_lower (hd : incidenceFull p D) (hs : incidenceStable D S)
    (h : incidenceRel p D i j) (hj : j ∈ incidenceLabels p S) :
    i ∈ incidenceLabels p S := by
  intro a ha
  obtain ⟨_, _, _, b, _, hb, _⟩ := id h
  have he := hs _ (incidence_single hd h ha hb 1) _ (hj b hb)
  simpa only [Matrix.single_mulVec_eq, Pi.single_eq_same, one_mul, one_smul] using he

theorem incidence_space_stable
    (hi : ∀ {i j}, incidenceRel p D i j → j ∈ I → i ∈ I) :
    incidenceStable D (incidenceSpace K p I) := by
  intro N hN v hv a ha
  change ∑ b, N a b * v b = 0
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : p b ∈ I
  · have he : N a b = 0 := by
      by_contra hne
      exact ha (hi ⟨N, hN, a, b, rfl, rfl, hne⟩ hb)
    rw [he, zero_mul]
  rw [hv b hb, mul_zero]

omit [Fintype α] in
theorem incidence_labels_space (K : Type) [Field K] (hp : Function.Surjective p) (I : Set ι) :
    incidenceLabels p (incidenceSpace K p I) = I := by
  ext i
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hp i
    by_contra hi
    have he := h a ha a (by rwa [ha])
    simp at he
  · intro hi a ha b hb
    have h : b ≠ a := by
      rintro rfl
      exact hb (ha.symm ▸ hi)
    simp [h]

theorem incidence_space_labels (hd : incidenceFull p D) (hs : incidenceStable D S) :
    incidenceSpace K p (incidenceLabels p S) = S := by
  apply le_antisymm
  · intro v hv
    have he : (∑ a, v a • Pi.single (M := fun _ : α ↦ K) a (1 : K)) = v := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← he]
    apply S.sum_mem
    intro a _
    by_cases ha : p a ∈ incidenceLabels p S
    · exact S.smul_mem _ (ha a rfl)
    rw [hv a ha, zero_smul]
    exact S.zero_mem
  · intro v hv a ha
    by_contra hne
    apply ha
    intro b hb
    have hm := hs _ (hd b a hb) v hv
    rw [Matrix.single_mulVec_eq, one_mul] at hm
    have he := S.smul_mem (v a)⁻¹ hm
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at he

theorem incidence_labels_le (hd : incidenceFull p D) (hs : incidenceStable D S)
    (hs' : incidenceStable D S') :
    incidenceLabels p S ⊆ incidenceLabels p S' ↔ S ≤ S' := by
  refine ⟨fun h ↦ ?_, fun h _ hi a ha ↦ h (hi a ha)⟩
  rw [← incidence_space_labels hd hs, ← incidence_space_labels hd hs']
  exact fun _ hv a ha ↦ hv a (fun h' ↦ ha (h h'))

def incidenceOrderIso (hd : incidenceFull p D) (hp : Function.Surjective p)
    (hn : incidenceNil p D) :
    letI := incidenceOrder hd hp hn
    {S : Submodule K (α → K) // incidenceStable D S} ≃o LowerSet ι := by
  letI := incidenceOrder hd hp hn
  exact {
    toFun := fun S ↦ ⟨incidenceLabels p S.val, fun _ _ h ↦ incidence_labels_lower hd S.property h⟩
    invFun := fun I ↦ ⟨incidenceSpace K p I, incidence_space_stable (fun h ↦ I.lower h)⟩
    left_inv := fun S ↦ Subtype.ext (incidence_space_labels hd S.property)
    right_inv := fun I ↦ SetLike.ext' (incidence_labels_space K hp I)
    map_rel_iff' := fun {S S'} ↦ incidence_labels_le hd S.property S'.property
  }

theorem incidence_order_is_lower_sets (hd : incidenceFull p D) (hp : Function.Surjective p)
    (hn : incidenceNil p D) :
    letI := incidenceOrder hd hp hn
    Nonempty ({S : Submodule K (α → K) // incidenceStable D S} ≃o LowerSet ι) :=
  ⟨incidenceOrderIso hd hp hn⟩

/-!
A corner of a product through an ordinary block lies in a nilpotent ideal.
The next criterion detects the resulting strict support inside the compressed
algebra by testing left multiples.
-/

theorem incidence_nil_left_zero (hd : incidenceFull p D)
    (hr : ∀ B ∈ D, IsNilpotent (B * M)) (hab : p a = p b) :
    M a b = 0 := by
  by_contra hne
  have hB := D.smul_mem (hd b a hab.symm) (M a b)⁻¹
  rw [Matrix.smul_single, smul_eq_mul, mul_one] at hB
  let v : α → K := Pi.single b 1
  have hv : (Matrix.single b a (M a b)⁻¹ * M) *ᵥ v = v := by
    unfold v
    rw [← Matrix.mulVec_mulVec, Matrix.single_mulVec_eq, Matrix.mulVec_single_one]
    change ((M a b)⁻¹ * M a b) • Pi.single b (1 : K) = Pi.single b (1 : K)
    rw [inv_mul_cancel₀ hne, one_smul]
  have he := congrFun (incidence_nil_fixed (hr _ hB) hv) b
  simp [v] at he

theorem incidence_strict_iff (hd : incidenceFull p D) (hn : incidenceNil p D) (hM : M ∈ D) :
    (∀ B ∈ D, IsNilpotent (B * M)) ↔
    ∀ a b, M a b ≠ 0 → incidenceRel p D (p a) (p b) ∧ p a ≠ p b := by
  constructor
  · intro hr a b hab
    exact ⟨⟨M, hM, a, b, rfl, rfl, hab⟩, fun he ↦ hab (incidence_nil_left_zero hd hr he)⟩
  · intro hs B hB
    apply hn _ (D.mul_mem hB hM)
    intro a b hab
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    by_cases h₁ : B a c = 0
    · rw [h₁, zero_mul]
    by_cases h₂ : M c b = 0
    · rw [h₂, mul_zero]
    have hbc : incidenceRel p D (p b) (p c) := ⟨B, hB, a, c, hab, rfl, h₁⟩
    exact False.elim ((hs c b h₂).2 (incidence_antisymm hd hn (hs c b h₂).1 hbc))

/-!
Conversely, antisymmetry forces nilpotence. Each successive strict factor
loses at least one predecessor label, including the current label itself.
-/

open scoped Classical

def incidencePast (p : α → ι) (D : Subalgebra K (Matrix α α K)) (i : ι) : Finset ι :=
  (Finset.univ.image p).filter fun j ↦ incidenceRel p D j i

theorem incidence_self_past (hd : incidenceFull p D) (a : α) :
    p a ∈ incidencePast p D (p a) :=
  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem p (Finset.mem_univ a),
    _, hd a a rfl, a, a, rfl, rfl, by simp⟩

theorem incidence_strict_past (hd : incidenceFull p D)
    (ha : ∀ i j, incidenceRel p D i j → incidenceRel p D j i → i = j)
    (h : incidenceRel p D (p a) (p b)) (hne : p a ≠ p b) :
    incidencePast p D (p a) ⊂ incidencePast p D (p b) := by
  constructor
  · intro k hk
    obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hm, incidence_trans hd hr h⟩
  · intro hs
    have hr := (Finset.mem_filter.mp (hs (incidence_self_past hd b))).2
    exact hne (ha _ _ h hr)

theorem incidence_power_entry (hd : incidenceFull p D)
    (ha : ∀ i j, incidenceRel p D i j → incidenceRel p D j i → i = j)
    (hM : M ∈ D) (hs : ∀ a b, p a = p b → M a b = 0)
    (n : ℕ) (hne : (M ^ n) a b ≠ 0) :
    n < (incidencePast p D (p b)).card := by
  induction n generalizing b with
  | zero => exact Finset.card_pos.mpr ⟨_, incidence_self_past hd b⟩
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hcb : M c b ≠ 0 := right_ne_zero_of_mul hc
    have hr : incidenceRel p D (p c) (p b) := ⟨M, hM, c, b, rfl, rfl, hcb⟩
    have hp := incidence_strict_past hd ha hr (fun h ↦ hcb (hs c b h))
    exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih (left_ne_zero_of_mul hc)))
      (Finset.card_lt_card hp)

theorem incidence_power_zero (hd : incidenceFull p D)
    (ha : ∀ i j, incidenceRel p D i j → incidenceRel p D j i → i = j)
    (hM : M ∈ D) (hs : ∀ a b, p a = p b → M a b = 0) :
    M ^ (Finset.univ.image p).card = 0 := by
  ext a b
  by_contra h
  have hn := incidence_power_entry hd ha hM hs (Finset.univ.image p).card
    (a := a) (b := b) h
  exact (not_lt_of_ge (Finset.card_le_card (Finset.filter_subset _ _))) hn

theorem incidence_nil_iff_antisymm (hd : incidenceFull p D) :
    incidenceNil p D ↔ ∀ i j, incidenceRel p D i j → incidenceRel p D j i → i = j :=
  ⟨fun hn _ _ ↦ incidence_antisymm hd hn, fun ha _ hM hs ↦
    ⟨_, incidence_power_zero hd ha hM hs⟩⟩

/-!
# Compression by an idempotent

We now work in the whole algebra, before discarding any coordinates. For an
idempotent E and a subspace X in its image, the two bounds on a submodule
with image X are the span of D X and the inverse condition E D v ⊆ X.
No centrality of E is required.
-/

variable {E : Matrix α α K} {X : Submodule K (α → K)} {v : α → K}

def incidenceCorner (D : Subalgebra K (Matrix α α K)) (E : Matrix α α K)
    (X : Submodule K (α → K)) : Prop :=
  (∀ v ∈ X, E *ᵥ v = v) ∧ ∀ A ∈ D, ∀ v ∈ X, E *ᵥ (A *ᵥ v) ∈ X

def incidenceHull (D : Subalgebra K (Matrix α α K)) (X : Submodule K (α → K)) :
    Submodule K (α → K) :=
  Submodule.span K {v | ∃ A ∈ D, ∃ x ∈ X, A *ᵥ x = v}

def incidenceEnvelope (D : Subalgebra K (Matrix α α K)) (E : Matrix α α K)
    (X : Submodule K (α → K)) : Submodule K (α → K) where
  carrier := {v | ∀ A ∈ D, E *ᵥ (A *ᵥ v) ∈ X}
  zero_mem' := by
    intro A _
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
    exact X.zero_mem
  add_mem' := by
    intro x y hx hy A ha
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
    exact X.add_mem (hx A ha) (hy A ha)
  smul_mem' := by
    intro t x hx A ha
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact X.smul_mem t (hx A ha)

def incidenceClosure (D : Subalgebra K (Matrix α α K)) (E : Matrix α α K)
    (S : Submodule K (α → K)) : Submodule K (α → K) :=
  incidenceEnvelope D E (S.map E.mulVecLin)

theorem incidence_mem_image (hE : E ∈ D) (he : E * E = E) (hs : incidenceStable D S) :
    v ∈ S.map E.mulVecLin ↔ v ∈ S ∧ E *ᵥ v = v := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hs E hE x hx, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, he]
  · exact fun h ↦ ⟨v, h.1, h.2⟩

theorem incidence_image_corner (hE : E ∈ D) (he : E * E = E) (hs : incidenceStable D S) :
    incidenceCorner D E (S.map E.mulVecLin) := by
  constructor
  · exact fun _ hv ↦ ((incidence_mem_image hE he hs).mp hv).2
  · intro A ha v hv
    exact ⟨A *ᵥ v, hs A ha v ((incidence_mem_image hE he hs).mp hv).1, rfl⟩

theorem incidence_hull_stable (D : Subalgebra K (Matrix α α K))
    (X : Submodule K (α → K)) : incidenceStable D (incidenceHull D X) := by
  intro A hA v hv
  unfold incidenceHull at *
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, y, hy, rfl⟩ := hx
    exact Submodule.subset_span ⟨A * B, D.mul_mem hA hB, y, hy, (Matrix.mulVec_mulVec ..).symm⟩
  | zero =>
    rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hx hy
  | smul t x _ hx =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ t hx

theorem incidence_envelope_stable (D : Subalgebra K (Matrix α α K)) (E : Matrix α α K)
    (X : Submodule K (α → K)) : incidenceStable D (incidenceEnvelope D E X) := by
  intro A ha v hv B hb
  rw [Matrix.mulVec_mulVec v B A]
  exact hv (B * A) (D.mul_mem hb ha)

theorem incidence_hull_le (hs : incidenceStable D S) :
    incidenceHull D X ≤ S ↔ X ≤ S := by
  constructor
  · exact fun h x hx ↦ h (Submodule.subset_span ⟨1, D.one_mem, x, hx, Matrix.one_mulVec x⟩)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨A, ha, x, hx, rfl⟩
    exact hs A ha x (h hx)

theorem incidence_le_envelope (hs : incidenceStable D S) :
    S ≤ incidenceEnvelope D E X ↔ S.map E.mulVecLin ≤ X := by
  constructor
  · rintro h _ ⟨v, hv, rfl⟩
    have he := h hv 1 D.one_mem
    rwa [Matrix.one_mulVec] at he
  · exact fun h v hv A ha ↦ h ⟨A *ᵥ v, hs A ha v hv, rfl⟩

theorem incidence_hull_envelope (hx : incidenceCorner D E X) :
    incidenceHull D X ≤ incidenceEnvelope D E X :=
  (incidence_hull_le (incidence_envelope_stable D E X)).mpr
    (fun v hv A ha ↦ hx.2 A ha v hv)

theorem incidence_image_interval (hE : E ∈ D) (he : E * E = E)
    (hx : incidenceCorner D E X) (hs : incidenceStable D S) :
    S.map E.mulVecLin = X ↔ incidenceHull D X ≤ S ∧ S ≤ incidenceEnvelope D E X := by
  rw [incidence_hull_le hs, incidence_le_envelope hs]
  constructor
  · intro h
    refine ⟨?_, h.le⟩
    rw [← h]
    exact fun _ hv ↦ ((incidence_mem_image hE he hs).mp hv).1
  · exact fun h ↦ le_antisymm h.2 fun v hv ↦ ⟨v, h.1 hv, hx.1 v hv⟩

theorem incidence_hull_image (hE : E ∈ D) (he : E * E = E) (hx : incidenceCorner D E X) :
    (incidenceHull D X).map E.mulVecLin = X :=
  (incidence_image_interval hE he hx (incidence_hull_stable D X)).mpr
    ⟨le_rfl, incidence_hull_envelope hx⟩

theorem incidence_envelope_image (hE : E ∈ D) (he : E * E = E) (hx : incidenceCorner D E X) :
    (incidenceEnvelope D E X).map E.mulVecLin = X :=
  (incidence_image_interval hE he hx (incidence_envelope_stable D E X)).mpr
    ⟨incidence_hull_envelope hx, le_rfl⟩

theorem incidence_closure_idem (hE : E ∈ D) (he : E * E = E) (hs : incidenceStable D S) :
    incidenceClosure D E (incidenceClosure D E S) = incidenceClosure D E S := by
  unfold incidenceClosure
  rw [incidence_envelope_image hE he (incidence_image_corner hE he hs)]

theorem incidence_closure_interval (hE : E ∈ D) (he : E * E = E)
    (hs : incidenceStable D S) (ht : incidenceStable D S') :
    incidenceClosure D E S' = incidenceClosure D E S ↔
    incidenceHull D (S.map E.mulVecLin) ≤ S' ∧ S' ≤ incidenceClosure D E S := by
  unfold incidenceClosure
  rw [← incidence_image_interval hE he (incidence_image_corner hE he hs) ht]
  constructor
  · intro h
    have hm := congrArg (fun Y : Submodule K (α → K) ↦ Y.map E.mulVecLin) h
    simpa only [incidence_envelope_image hE he (incidence_image_corner hE he ht),
      incidence_envelope_image hE he (incidence_image_corner hE he hs)] using hm
  · intro h
    rw [h]

/-!
# Two ordinary ranks

The input map spans the least generator. The output map tests membership
in the closed space. Inserting either ordinary idempotent gives the rank
of the corresponding matrix of a selected input and output.
-/

open Module

variable {P Q : Matrix α α K}
  {W Z : Type} [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

omit [DecidableEq α] in
theorem incidence_map_rank (Y : Submodule K (α → K)) (L : (α → K) →ₗ[K] Z) :
    finrank K (Y.map L) + finrank K ↥(Y ⊓ L.ker) = finrank K Y := by
  have h := (L.comp Y.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Y.equivSubtypeMap (L.ker.comap Y.subtype)).finrank_eq, Submodule.map_comap_subtype] at h
  exact h

theorem incidence_complement_image (he : E * E = E) (hs : ∀ v ∈ S, E *ᵥ v ∈ S) :
    S.map (1 - E).mulVecLin = S ⊓ E.mulVecLin.ker := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    refine ⟨S.sub_mem hv (hs v hv), ?_⟩
    change E *ᵥ (v - E *ᵥ v) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, he, sub_self]
  · rintro v ⟨hv, hk⟩
    change E *ᵥ v = 0 at hk
    refine ⟨v, hv, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hk, sub_zero]

theorem incidence_split_rank (he : E * E = E) (hs : ∀ v ∈ S, E *ᵥ v ∈ S) :
    finrank K S = finrank K (S.map E.mulVecLin) + finrank K (S.map (1 - E).mulVecLin) := by
  rw [incidence_complement_image he hs, incidence_map_rank]

theorem incidence_three_ranks (he : E * E = E) (hp : P * P = P) (hep : E * P = 0)
    (hpe : P * E = 0) (hsum : E + P + Q = 1)
    (hs : ∀ v ∈ S, E *ᵥ v ∈ S) (ht : ∀ v ∈ S, P *ᵥ v ∈ S) :
    finrank K S = finrank K (S.map E.mulVecLin) +
      finrank K (S.map P.mulVecLin) + finrank K (S.map Q.mulVecLin) := by
  have hpc : P * (1 - E) = P := by rw [mul_sub, mul_one, hpe, sub_zero]
  have hqc : (1 - P) * (1 - E) = Q := by
    rw [sub_mul, one_mul, hpc, sub_sub]
    exact (sub_eq_iff_eq_add').mpr hsum.symm
  have hm : ∀ v ∈ S.map (1 - E).mulVecLin, P *ᵥ v ∈ S.map (1 - E).mulVecLin := by
    rw [incidence_complement_image he hs]
    intro v hv
    refine ⟨ht v hv.1, ?_⟩
    change E *ᵥ (P *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hep, Matrix.zero_mulVec]
  have h := incidence_split_rank hp hm
  rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, hpc, ← Submodule.map_comp,
    ← Matrix.mulVecLin_mul, hqc] at h
  rw [incidence_split_rank he hs, h, add_assoc]

theorem incidence_inf_stable (hs : incidenceStable D S) (ht : incidenceStable D S') :
    incidenceStable D (S ⊓ S') :=
  fun A ha v hv ↦ ⟨hs A ha v hv.1, ht A ha v hv.2⟩

theorem incidence_inf_image (hE : E ∈ D) (he : E * E = E) (hs : incidenceStable D S)
    (ht : incidenceStable D S') :
    (S ⊓ S').map E.mulVecLin = S.map E.mulVecLin ⊓ S' := by
  ext v
  rw [incidence_mem_image hE he (incidence_inf_stable hs ht), Submodule.mem_inf,
    Submodule.mem_inf, incidence_mem_image hE he hs]
  exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

theorem incidence_observed_rank (hE : E ∈ D) (he : E * E = E) (hs : incidenceStable D S)
    (ht : incidenceStable D S') {F : W →ₗ[K] α → K} {L : (α → K) →ₗ[K] Z}
    (hf : F.range = S) (hl : L.ker = S') :
    finrank K (L.comp (E.mulVecLin.comp F)).range +
    finrank K ((S ⊓ S').map E.mulVecLin) = finrank K (S.map E.mulVecLin) := by
  rw [LinearMap.range_comp, LinearMap.range_comp, hf, incidence_inf_image hE he hs ht, ← hl]
  exact incidence_map_rank _ _

theorem incidence_two_costs (hE : E ∈ D) (hP : P ∈ D) (hQ : Q ∈ D)
    (he : E * E = E) (hp : P * P = P) (hq : Q * Q = Q)
    (hep : E * P = 0) (hpe : P * E = 0) (hsum : E + P + Q = 1)
    (hs : incidenceStable D S) (ht : incidenceStable D S')
    {F : W →ₗ[K] α → K} {L : (α → K) →ₗ[K] Z} (hf : F.range = S) (hl : L.ker = S') :
    finrank K S - finrank K ↥(S ⊓ S') =
      (finrank K (S.map E.mulVecLin) - finrank K ((S ⊓ S').map E.mulVecLin)) +
      finrank K (L.comp (P.mulVecLin.comp F)).range +
      finrank K (L.comp (Q.mulVecLin.comp F)).range := by
  have hi := incidence_inf_stable hs ht
  have ha := incidence_three_ranks he hp hep hpe hsum (hs E hE) (hs P hP)
  have hb := incidence_three_ranks he hp hep hpe hsum (hi E hE) (hi P hP)
  have hc := incidence_observed_rank hP hp hs ht hf hl
  have hd := incidence_observed_rank hQ hq hs ht hf hl
  have hg : finrank K ((S ⊓ S').map E.mulVecLin) ≤ finrank K (S.map E.mulVecLin) :=
    Submodule.finrank_mono (Submodule.map_mono inf_le_left)
  omega

def incidenceSpaceEquiv (K : Type) [Field K] (p : α → ι) (I : Set ι) :
    incidenceSpace K p I ≃ₗ[K] ({a : α // p a ∈ I} → K) where
  toFun v a := v.val a.val
  invFun u := ⟨fun a ↦ if h : p a ∈ I then u ⟨a, h⟩ else 0, fun _ h ↦ dite_eq_right h⟩
  left_inv := by
    intro v
    apply Subtype.ext
    funext a
    by_cases h : p a ∈ I
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans (v.property a h).symm
  right_inv := by
    intro u
    funext a
    exact dite_eq_left a.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq α] in
theorem incidence_space_finrank (K : Type) [Field K] (p : α → ι) (I : Set ι) :
    finrank K (incidenceSpace K p I) = (Finset.univ.filter fun a ↦ p a ∈ I).card := by
  rw [(incidenceSpaceEquiv K p I).finrank_eq, Module.finrank_pi]
  exact Fintype.card_subtype _

omit [Fintype α] [DecidableEq α] in
theorem incidence_space_inter (K : Type) [Field K] (p : α → ι) (I J : Set ι) :
    incidenceSpace K p (I ∩ J) = incidenceSpace K p I ⊓ incidenceSpace K p J := by
  ext v
  constructor
  · intro hv
    exact ⟨fun a ha ↦ hv a (fun h ↦ ha h.1), fun a ha ↦ hv a (fun h ↦ ha h.2)⟩
  · intro hv a ha
    by_cases h : p a ∈ I
    · exact hv.2 a (fun h' ↦ ha ⟨h, h'⟩)
    exact hv.1 a h

theorem incidence_image_inter (hE : E ∈ D) (he : E * E = E)
    (hs : incidenceStable D S) (ht : incidenceStable D S') :
    (S ⊓ S').map E.mulVecLin = S.map E.mulVecLin ⊓ S'.map E.mulVecLin := by
  apply le_antisymm (Submodule.map_inf_le _)
  intro v hv
  have h := (incidence_mem_image hE he hs).mp hv.1
  have h' := (incidence_mem_image hE he ht).mp hv.2
  exact (incidence_mem_image hE he (incidence_inf_stable hs ht)).mpr ⟨⟨h.1, h'.1⟩, h.2⟩

variable [Fintype ι] {J : Set ι}

theorem incidence_label_sum (hE : E ∈ D) (he : E * E = E)
    (hs : incidenceStable D S) (ht : incidenceStable D S')
    (hi : S.map E.mulVecLin = incidenceSpace K p I)
    (hj : S'.map E.mulVecLin = incidenceSpace K p J) :
    finrank K (S.map E.mulVecLin) - finrank K ((S ⊓ S').map E.mulVecLin) =
    ∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ I ∧ i ∉ J),
      (Finset.univ.filter fun a ↦ p a = i).card := by
  rw [incidence_image_inter hE he hs ht, hi, hj, ← incidence_space_inter,
    incidence_space_finrank, incidence_space_finrank,
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.univ.filter
      (fun i ↦ i ∈ I ∧ i ∉ J)) p]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun a ↦ p a ∈ I)
    (fun a ↦ p a ∈ J)
  rw [Finset.filter_filter, Finset.filter_filter] at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
  rw [← h, Nat.add_sub_cancel_left]

theorem incidence_cost_formula (hE : E ∈ D) (hP : P ∈ D) (hQ : Q ∈ D)
    (he : E * E = E) (hp : P * P = P) (hq : Q * Q = Q)
    (hep : E * P = 0) (hpe : P * E = 0) (hsum : E + P + Q = 1)
    (hs : incidenceStable D S) (ht : incidenceStable D S')
    (hi : S.map E.mulVecLin = incidenceSpace K p I)
    (hj : S'.map E.mulVecLin = incidenceSpace K p J)
    {F : W →ₗ[K] α → K} {L : (α → K) →ₗ[K] Z} (hf : F.range = S) (hl : L.ker = S') :
    finrank K S - finrank K ↥(S ⊓ S') =
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ I ∧ i ∉ J),
        (Finset.univ.filter fun a ↦ p a = i).card) +
      finrank K (L.comp (P.mulVecLin.comp F)).range +
      finrank K (L.comp (Q.mulVecLin.comp F)).range := by
  rw [incidence_two_costs hE hP hQ he hp hq hep hpe hsum hs ht hf hl,
    incidence_label_sum hE he hs ht hi hj]

/-!
# Matrices from a finite spanning family of the whole algebra

The input columns use the selected coordinates and the output rows use
coordinates outside the old label set. Repeated or dependent algebra
generators are allowed as long as their linear span is the algebra.
-/

variable {β : Type} {A : β → Matrix α α K}

theorem incidence_action_span (ha : Submodule.span K (Set.range A) = D.toSubmodule)
    (hv : ∀ b, A b *ᵥ v ∈ X) (hM : M ∈ D) : M *ᵥ v ∈ X := by
  have hm : M ∈ Submodule.span K (Set.range A) := ha.symm ▸ hM
  clear hM
  induction hm using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨b, rfl⟩ := hB
    exact hv b
  | zero =>
    rw [Matrix.zero_mulVec]
    exact X.zero_mem
  | add B C _ _ hB hC =>
    rw [Matrix.add_mulVec]
    exact X.add_mem hB hC
  | smul t B _ hB =>
    rw [Matrix.smul_mulVec]
    exact X.smul_mem _ hB

def incidenceOutput (p : α → ι) (J : Set ι) (E : Matrix α α K) (A : β → Matrix α α K) :
    (α → K) →ₗ[K] (β × {a : α // p a ∉ J}) → K where
  toFun v r := (E *ᵥ (A r.1 *ᵥ v)) r.2.val
  map_add' := by
    intro x y
    funext r
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply]
    rfl
  map_smul' := by
    intro t x
    funext r
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply]
    rfl

omit [Fintype ι] in
theorem incidence_output_kernel (ha : Submodule.span K (Set.range A) = D.toSubmodule)
    (p : α → ι) (J : Set ι) (E : Matrix α α K) :
    (incidenceOutput p J E A).ker = incidenceEnvelope D E (incidenceSpace K p J) := by
  ext v
  rw [LinearMap.mem_ker]
  constructor
  · intro h M hm
    have hv : ∀ b, A b *ᵥ v ∈ (incidenceSpace K p J).comap E.mulVecLin := by
      intro b a hx
      exact congrFun h (b, ⟨a, hx⟩)
    exact incidence_action_span (v := v) (X := (incidenceSpace K p J).comap E.mulVecLin)
      (M := M) ha hv hm
  · intro h
    funext r
    have hr : A r.1 ∈ D.toSubmodule := by
      rw [← ha]
      exact Submodule.subset_span (Set.mem_range_self r.1)
    exact h _ hr _ r.2.property

variable [Fintype β]

def incidenceInput (p : α → ι) (I : Set ι) (A : β → Matrix α α K) :
    ((β × {a : α // p a ∈ I}) → K) →ₗ[K] α → K :=
  Fintype.linearCombination K fun c ↦ (A c.1).col c.2.val

omit [Fintype ι] in
theorem incidence_input_range (ha : Submodule.span K (Set.range A) = D.toSubmodule)
    (p : α → ι) (I : Set ι) :
    (incidenceInput p I A).range = incidenceHull D (incidenceSpace K p I) := by
  unfold incidenceInput
  rw [Fintype.range_linearCombination]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨b, a⟩, rfl⟩
    have hb : A b ∈ D.toSubmodule := by
      rw [← ha]
      exact Submodule.subset_span (Set.mem_range_self b)
    have hv : Pi.single a.val (1 : K) ∈ incidenceSpace K p I := by
      intro x hx
      have hne : x ≠ a.val := fun he ↦ hx (he.symm ▸ a.property)
      simp [hne]
    exact Submodule.subset_span ⟨A b, hb, _, hv, Matrix.mulVec_single_one _ _⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, v, hv, rfl⟩
    apply incidence_action_span ha _ hm
    intro b
    have hcol : A b *ᵥ v = ∑ a, v a • (A b).col a := by
      funext r
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    rw [hcol]
    apply Submodule.sum_mem
    intro a _
    by_cases hi : p a ∈ I
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨(b, ⟨a, hi⟩), rfl⟩
    rw [hv a hi, zero_smul]
    exact Submodule.zero_mem _

def incidenceTransfer (p : α → ι) (I J : Set ι) (E P : Matrix α α K) (A : β → Matrix α α K) :
    Matrix (β × {a : α // p a ∉ J}) (β × {a : α // p a ∈ I}) K :=
  ((incidenceOutput p J E A).comp (P.mulVecLin.comp (incidenceInput p I A))).toMatrix'

omit [Fintype ι] in
theorem incidence_transfer_entry (p : α → ι) (I J : Set ι)
    (E P : Matrix α α K) (A : β → Matrix α α K)
    (r : β × {a : α // p a ∉ J}) (c : β × {a : α // p a ∈ I}) :
    incidenceTransfer p I J E P A r c = (E * A r.1 * P * A c.1) r.2.val c.2.val := by
  rw [incidenceTransfer, LinearMap.toMatrix'_apply]
  simp only [LinearMap.comp_apply, incidenceInput, Fintype.linearCombination_apply_single,
    one_smul, Matrix.mulVecLin_apply]
  change (E *ᵥ (A r.1 *ᵥ (P *ᵥ (A c.1).col c.2.val))) r.2.val = _
  rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

omit [Fintype ι] in
theorem incidence_transfer_rank (p : α → ι) (I J : Set ι)
    (E P : Matrix α α K) (A : β → Matrix α α K) :
    (incidenceTransfer p I J E P A).rank =
      finrank K ((incidenceOutput p J E A).comp
        (P.mulVecLin.comp (incidenceInput p I A))).range := by
  have hm : (incidenceTransfer p I J E P A).mulVecLin =
      (incidenceOutput p J E A).comp (P.mulVecLin.comp (incidenceInput p I A)) :=
    LinearMap.ext fun v ↦ LinearMap.toMatrix'_mulVec _ v
  rw [← Matrix.cRank_toNat_eq_rank, Matrix.cRank_toNat_eq_finrank, ← Matrix.range_mulVecLin, hm]

theorem incidence_matrix_cost (ha : Submodule.span K (Set.range A) = D.toSubmodule)
    (hE : E ∈ D) (hP : P ∈ D) (hQ : Q ∈ D)
    (he : E * E = E) (hp : P * P = P) (hq : Q * Q = Q)
    (hep : E * P = 0) (hpe : P * E = 0) (hsum : E + P + Q = 1)
    (hi : incidenceCorner D E (incidenceSpace K p I))
    (hj : incidenceCorner D E (incidenceSpace K p J)) :
    let G := incidenceHull D (incidenceSpace K p I)
    let C := incidenceEnvelope D E (incidenceSpace K p J)
    finrank K G - finrank K ↥(G ⊓ C) =
      (∑ i ∈ Finset.univ.filter (fun i ↦ i ∈ I ∧ i ∉ J),
        (Finset.univ.filter fun a ↦ p a = i).card) +
      (incidenceTransfer p I J E P A).rank + (incidenceTransfer p I J E Q A).rank := by
  dsimp only
  rw [incidence_cost_formula hE hP hQ he hp hq hep hpe hsum (incidence_hull_stable D _)
    (incidence_envelope_stable D E _) (incidence_hull_image hE he hi)
    (incidence_envelope_image hE he hj) (incidence_input_range ha p I)
    (incidence_output_kernel ha p J E)]
  rw [incidence_transfer_rank, incidence_transfer_rank]

end ExactResults.LiouvillianIncidence
