module

public import ExactResults.LiouvillianBatchRank
public import ExactResults.LiouvillianForbidden

/-!
# Projection of parallel batches

The geometric input is isolated as a lattice property of a closure operator.
In a finite-height lattice it suffices to prove that property for binary
joins and the empty join. The rank may be any monotone modular function.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianProjection
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianSchedule

variable {A : Type*} [CompleteLattice A] {x y z u : A} {i j b : ℕ} {r s : List ℕ}

/-- Projection through a closed join of arbitrary intermediate states. -/
def ProjectsJoins (c : ClosureOperator A) : Prop :=
  ∀ (u : A) (s : Set A), u ⊓ c (sSup s) ≤ c (sSup ((fun z ↦ u ⊓ z) '' s))

variable (c : ClosureOperator A) (d : A → ℕ)
  (hmon : Monotone d)
  (hmod : ∀ a b : A, d (a ⊔ b) + d (a ⊓ b) = d a + d b)

include hmon hmod in
theorem rank_project {z x : A} (u : A) (hx : x ≤ z) :
    d (u ⊓ z) + d x ≤ d (u ⊓ x) + d z := by
  have h₁ := hmod x (u ⊓ z)
  have h₂ := hmon (sup_le hx (inf_le_right (a := u)))
  have h₃ := hmon (show x ⊓ (u ⊓ z) ≤ u ⊓ x from
    le_inf (inf_le_right.trans inf_le_left) inf_le_left)
  omega

variable (proj : ProjectsJoins c)
include proj

theorem project_batch_le (hc : c.IsClosed y)
    (h : ∀ z, x ≤ z → d z ≤ d x + i → u ⊓ z ≤ y) : u ⊓ batch c d x i ≤ y := by
  refine (proj u {z : A | x ≤ z ∧ d z ≤ d x + i}).trans (hc.closure_le_iff.mpr ?_)
  apply sSup_le
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht.1 ht.2

include hmon hmod

/-- A state which contains the projection of the old one can simulate the
projected next round. The old state need not itself be a subobject of u. -/
theorem project_batch (hxy : u ⊓ x ≤ y) (hij : i ≤ j) :
    u ⊓ batch c d x i ≤ batch c d y j := by
  apply project_batch_le c d proj (batch_closed ..)
  intro z hz hd
  have h₁ := rank_project d hmon hmod u hz
  have h₂ := hmon (le_inf hxy (inf_le_inf_left u hz))
  have h₃ := hmod y (u ⊓ z)
  exact le_sup_right.trans (le_batch_of_cost c d le_sup_left (by omega))

theorem project_run (hxy : u ⊓ x ≤ y) (s : List ℕ) :
    u ⊓ runSchedule (batch c d) x s ≤ runSchedule (batch c d) y s := by
  induction s generalizing x y with
  | nil => exact hxy
  | cons i s ih => exact ih (project_batch c d hmon hmod proj hxy le_rfl)

/-- Projecting an update inside a larger old state permits a smaller budget. -/
theorem project_merge (hxy : x ≤ y)
    (hd : d (u ⊓ y) + i ≤ d (u ⊓ x) + j) :
    u ⊓ batch c d y i ≤ batch c d x j := by
  apply project_batch_le c d proj (batch_closed ..)
  intro z hz hcost
  have h₁ := rank_project d hmon hmod u hz
  have h₂ := hmon (le_inf (inf_le_right (a := u) (b := x)) (inf_le_inf_left u (hxy.trans hz)))
  have h₃ := hmod x (u ⊓ z)
  exact le_sup_right.trans (le_batch_of_cost c d le_sup_left (by omega))

theorem project_success (hxy : u ⊓ x ≤ y) (s : List ℕ)
    (h : u ≤ runSchedule (batch c d) x s) :
    u ≤ runSchedule (batch c d) y s :=
  (le_inf le_rfl h).trans (project_run c d hmon hmod proj hxy s)

theorem tests_rank_inside (hr : ∀ a ∈ r, a ≤ b)
    (h : TestsSchedule (batch c d) (u ≤ ·) b x r) :
    d (u ⊓ x) + minSupport b r ≤ d u := by
  induction r generalizing x with
  | nil => exact hmon inf_le_left
  | cons i r ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp hr
    have hl := le_batch c d x i
    have hd := hmon (inf_le_inf_left u hl)
    have hx : u ≤ runSchedule (batch c d) (batch c d x i) r :=
      (h _ hr).mpr (fits_refl _)
    have hj : d (u ⊓ x) + i ≤ d (u ⊓ batch c d x i) := by
      by_contra! hn
      have h₁ := hmod x (u ⊓ batch c d x i)
      have h₂ := hmon (le_inf (inf_le_right (a := u) (b := x)) (inf_le_inf_left u hl))
      have h₃ : u ⊓ batch c d x i ≤ batch c d x (i-1) :=
        le_sup_right.trans (le_batch_of_cost c d le_sup_left (by omega))
      have hh := project_success c d hmon hmod proj h₃ r hx
      have hf := (h ((i-1) :: r) (List.forall_mem_cons.mpr ⟨by omega, ht⟩)).mp hh
      have := fits_head_bound hf
      omega
    have hrest := ih ht (tests_tail h hi)
    cases r with
    | nil => rw [minSupport]; omega
    | cons j r =>
      have hm : d (u ⊓ x) + b < d (u ⊓ batch c d x i) + j := by
        by_contra! hn
        have h₁ := project_merge c d hmon hmod proj hl hn
        have hh := project_success c d hmon hmod proj h₁ r hx
        have hf := (h (b :: r) (List.forall_mem_cons.mpr
          ⟨le_rfl, (List.forall_mem_cons.mp ht).2⟩)).mp hh
        have := fits_length hf
        simp only [List.length_cons] at this
        omega
      rw [minSupport]
      omega

end ExactResults.LiouvillianProjection
