module

public import ExactResults.LiouvillianSchedule

/-!
# A dimension bound for parallel constructions

In the intended application the states form the lattice of zero-predimension
subspaces of a fixed finite graph. Dimension is computed *before* taking the
closure under the free operations. Only submodularity and monotonicity of
dimension are used here. No distributivity assumption is needed in this part.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianSchedule

variable {A : Type*} [CompleteLattice A] (c : ClosureOperator A) (d : A → ℕ)
  {x y : A} {i j b : ℕ} {r s : List ℕ} {goal : A → Prop}

/-- Simultaneously take every extension of cost at most the given width, then close. -/
def batch (x : A) (i : ℕ) : A :=
  c (sSup {y : A | x ≤ y ∧ d y ≤ d x + i})

theorem le_batch_of_cost (h : x ≤ y) (hd : d y ≤ d x + i) : y ≤ batch c d x i :=
  (le_sSup (s := {z : A | x ≤ z ∧ d z ≤ d x + i}) ⟨h, hd⟩).trans (c.le_closure _)

theorem le_batch (x : A) (i : ℕ) : x ≤ batch c d x i :=
  le_batch_of_cost c d le_rfl (Nat.le_add_right ..)

theorem batch_le (hc : c.IsClosed y)
    (h : ∀ z, x ≤ z → d z ≤ d x + i → z ≤ y) : batch c d x i ≤ y :=
  hc.closure_le_iff.mpr (sSup_le fun z hz ↦ h z hz.1 hz.2)

theorem batch_closed (x : A) (i : ℕ) : c.IsClosed (batch c d x i) :=
  c.isClosed_closure _

/-- Combining two consecutive batches costs at most the dimension increase of
the first state plus the largest individual cost of the second batch. -/
theorem batch_merge (h : x ≤ y) (hd : d y + i ≤ d x + j) :
    batch c d y i ≤ batch c d x j := by
  apply batch_le c d (batch_closed ..)
  exact fun _ hz hcost ↦ le_batch_of_cost c d (h.trans hz) (hcost.trans hd)

variable (hmon : Monotone d)
  (hsub : ∀ a b : A, d (a ⊔ b) + d (a ⊓ b) ≤ d a + d b)

include hmon hsub

theorem batch_mono (hxy : x ≤ y) (hij : i ≤ j) :
    batch c d x i ≤ batch c d y j := by
  apply batch_le c d (batch_closed ..)
  intro z hz hcost
  have h₁ := hmon (le_inf hxy hz)
  have h₂ := hsub y z
  exact le_sup_right.trans (le_batch_of_cost c d le_sup_left (by omega))

theorem batch_run_mono (hxy : x ≤ y) (hrs : Fits r s) :
    runSchedule (batch c d) x r ≤ runSchedule (batch c d) y s :=
  runSchedule_mono (le_batch c d) (fun _ _ _ _ ↦ batch_mono c d hmon hsub) hxy hrs

variable (hg : Monotone goal)
include hg

/-- Shrinking one width in a successful shortest match would give a false positive. -/
theorem tests_rank_jump (hr : ∀ a ∈ i :: r, a ≤ b)
    (h : TestsSchedule (batch c d) goal b x (i :: r)) :
    d x + i ≤ d (batch c d x i) := by
  obtain ⟨hi, hr'⟩ := List.forall_mem_cons.mp hr
  have hd := hmon (le_batch c d x i)
  by_contra! hn
  have h₁ : goal (runSchedule (batch c d) (batch c d x i) r) :=
    (h _ hr).mpr (fits_refl _)
  have h₂ : batch c d x i ≤ batch c d x (i-1) :=
    le_batch_of_cost c d (le_batch ..) (by omega)
  have h₃ := hg (batch_run_mono c d hmon hsub h₂ (fits_refl r)) h₁
  have hf := (h ((i-1) :: r) (List.forall_mem_cons.mpr ⟨by omega, hr'⟩)).mp h₃
  have := fits_head_bound hf
  omega

/-- Merging two rounds would give a word with too few slots. -/
theorem tests_no_merge (hr : ∀ a ∈ i :: j :: r, a ≤ b)
    (h : TestsSchedule (batch c d) goal b x (i :: j :: r)) :
    d x + b < d (batch c d x i) + j := by
  by_contra! hn
  have h₁ : goal (runSchedule (batch c d) (batch c d (batch c d x i) j) r) :=
    (h _ hr).mpr (fits_refl _)
  have h₂ := batch_merge c d (le_batch c d x i) hn
  have h₃ := hg (batch_run_mono c d hmon hsub h₂ (fits_refl r)) h₁
  have ht := (List.forall_mem_cons.mp (List.forall_mem_cons.mp hr).2).2
  have hf := (h (b :: r) (List.forall_mem_cons.mpr ⟨le_rfl, ht⟩)).mp h₃
  have := fits_length hf
  simp only [List.length_cons] at this
  omega

/-- Sharp lower bound in the abstract batch model. This measures the whole
support of the target, including any intermediate free directions. -/
theorem tests_minSupport (hr : ∀ a ∈ r, a ≤ b)
    (h : TestsSchedule (batch c d) goal b x r) :
    d x + minSupport b r ≤ d (runSchedule (batch c d) x r) := by
  induction r generalizing x with
  | nil => exact le_rfl
  | cons i r ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp hr
    have hj := tests_rank_jump c d hmon hsub hg hr h
    have hrest := ih ht (tests_tail h hi)
    rw [runSchedule_cons]
    cases r with
    | nil => exact hj
    | cons j r =>
      have hm := tests_no_merge c d hmon hsub hg hr h
      rw [minSupport]
      omega

end ExactResults.LiouvillianBatchRank
