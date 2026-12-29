module

public import ExactResults.LiouvillianProjection

/-!
# The intersection threshold in a finite-height lattice

A single avoiding schedule covers every intersection below the threshold.
The statement includes all batches at a given width, with a closure applied
after their join. Binary projection implies the required arbitrary projection
in finite height.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianThreshold
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianProjection
open ExactResults.LiouvillianSchedule

variable {A : Type*} [CompleteLattice A] (c : ClosureOperator A) (d : A → ℕ)
  (hd : StrictMono d)

include hd

/-- Realization of an arbitrary projected join reduces to a binary inequality. -/
theorem projectsJoins_of_binary
    (bin : ∀ u x y : A, u ⊓ c (x ⊔ y) ≤ c (u ⊓ x ⊔ u ⊓ y)) :
    ProjectsJoins c := by
  classical
  intro u s
  let z := c (sSup ((fun x ↦ u ⊓ x) '' s))
  have hc : c.IsClosed z := c.isClosed_closure _
  let P := fun k ↦ ∃ x, x ≤ sSup s ∧ u ⊓ c x ≤ z ∧ d x = k
  have hp : P (d ⊥) := ⟨⊥, bot_le, inf_le_right.trans (c.monotone bot_le), rfl⟩
  obtain ⟨x, hx, hn, he⟩ :=
    Nat.findGreatest_spec (P := P) (hd.monotone (bot_le : (⊥ : A) ≤ ⊤)) hp
  have htop : sSup s ≤ x := by
    apply sSup_le
    intro y hy
    have hmem : u ⊓ y ≤ z :=
      (le_sSup (s := (fun x ↦ u ⊓ x) '' s) ⟨y, hy, rfl⟩).trans (c.le_closure _)
    have h₁ : u ⊓ c (x ⊔ y) ≤ z :=
      (bin u x y).trans (hc.closure_le_iff.mpr
        (sup_le ((inf_le_inf_left _ (c.le_closure x)).trans hn) hmem))
    have h₂ : P (d (x ⊔ y)) := ⟨_, sup_le hx (le_sSup hy), h₁, rfl⟩
    have h₃ := Nat.le_findGreatest (hd.monotone (le_top : x ⊔ y ≤ ⊤)) h₂
    by_contra hyx
    have hlt : x < x ⊔ y := lt_of_le_not_ge le_sup_left fun h ↦ hyx (le_sup_right.trans h)
    exact (Nat.not_lt.mpr (he.symm ▸ h₃)) (hd hlt)
  exact (inf_le_inf_left _ (c.monotone htop)).trans hn

variable {b : ℕ} {r : List ℕ}

/-- The threshold obstruction for every projected lattice satisfying the
rank and closure laws. Neither the witness state nor its coefficient field
is assumed to come from a distinguished input system. -/
theorem below_threshold (hmod : ∀ a b : A, d (a ⊔ b) + d (a ⊓ b) = d a + d b)
    (proj : ProjectsJoins c) (x : A) (hx : c.IsClosed x)
    (hne : r ≠ []) (hp : ∀ a ∈ r, 0 < a) (hr : ∀ a ∈ r, a ≤ b) :
    ∃ s : List ℕ, (∀ a ∈ s, a ≤ b) ∧ ¬ Fits r s ∧
      ∀ m < minSupport b r, runSchedule (batch c d) x r ⊓ batch c d x m ≤
        runSchedule (batch c d) x s := by
  have hm : ∀ ⦃x y : A⦄ ⦃i j : ℕ⦄, x ≤ y → i ≤ j → batch c d x i ≤ batch c d y j :=
    fun _ _ _ _ ↦ batch_mono c d hd.monotone (fun a b ↦ (hmod a b).le)
  obtain ⟨s, hs, hn, hmax⟩ := maximal_avoiding_state (batch c d) x (le_batch c d) hm d hd hne hp hr
  refine ⟨s, hs, hn, ?_⟩
  intro m hcost
  have hc : ∀ t, c.IsClosed (runSchedule (batch c d) x t) := by
    intro t
    clear hmax
    induction t generalizing x with
    | nil => exact hx
    | cons i t ih => exact ih _ (batch_closed ..)
  apply project_batch_le c d proj (hc s)
  intro y hxy hdy
  let u := runSchedule (batch c d) x r ⊓ y
  by_contra hu
  have htest : TestsSchedule (batch c d) (u ≤ ·) b x r := by
    intro t ht
    constructor
    · intro hut
      by_contra hf
      exact hu (hut.trans (hmax t ht hf))
    · intro hf
      exact inf_le_left.trans (runSchedule_mono (le_batch c d) hm le_rfl hf)
  have h₁ := tests_rank_inside c d hd.monotone hmod proj hr htest
  have h₂ : d u ≤ d y := hd.monotone inf_le_right
  have h₃ : x ≤ u := le_inf (le_runSchedule (le_batch c d) _ _) hxy
  rw [inf_eq_right.mpr h₃] at h₁
  omega

end ExactResults.LiouvillianThreshold
