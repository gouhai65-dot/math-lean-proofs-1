module

public import ExactResults.LiouvillianThreshold
public import Mathlib.Order.ModularLattice

/-!
# Excluding a diagonal over closed bases

The field geometry enters by two explicit local hypotheses, projection of
one closure and exclusion of three nontrivial blocks with the same pairwise
meets and joins. This file proves the remaining lattice argument. The
original lattice itself need not be distributive and may have infinitely
many elements.
-/

@[expose] public section
namespace ExactResults.LiouvillianDiamond
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianProjection
open ExactResults.LiouvillianSchedule
open ExactResults.LiouvillianThreshold

variable {A : Type*} [CompleteLattice A] (c : ClosureOperator A)

/-- Project one sequence of free operations. -/
def ProjectsClosure : Prop := ∀ u v : A, u ⊓ c v ≤ c (u ⊓ v)

/-- The base is closed. No closedness of the three blocks is required. -/
def NoClosedDiamond : Prop :=
  ∀ a p q r : A, c.IsClosed a →
    p ⊓ q = a → p ⊓ r = a → q ⊓ r = a →
    p ⊔ q = p ⊔ r → p ⊔ q = q ⊔ r → r ≤ a

theorem project_meet (hc : ProjectsClosure c) (x y : A) :
    c x ⊓ c y = c (x ⊓ y) := by
  apply le_antisymm
  · apply (hc (c x) y).trans
    apply (c.isClosed_closure _).closure_le_iff.mpr
    rw [inf_comm, inf_comm x]
    exact hc _ _
  · exact le_inf (c.monotone inf_le_left) (c.monotone inf_le_right)

theorem thicken_pair (hc : ProjectsClosure c) {x y d : A}
    (h : (x ⊔ d) ⊓ (y ⊔ d) ≤ d) : (x ⊔ c d) ⊓ (y ⊔ c d) = c d := by
  refine le_antisymm ?_ (le_inf le_sup_right le_sup_right)
  have hu (p : A) : p ⊔ c d ≤ c (p ⊔ d) :=
    sup_le (le_sup_left.trans (c.le_closure _)) (c.monotone le_sup_right)
  exact (inf_le_inf (hu x) (hu y)).trans ((project_meet c hc _ _).le.trans (c.monotone h))

def commonBase (x y z : A) := (x ⊓ y) ⊔ (x ⊓ z) ⊔ (y ⊓ z)

theorem commonBase_le (x y z : A) : commonBase x y z ≤ x ⊔ (y ⊓ z) :=
  sup_le_sup (sup_le inf_le_left inf_le_left) le_rfl

variable [IsModularLattice A]

theorem commonBase_pair (x y z : A) :
    (x ⊔ commonBase x y z) ⊓ (y ⊔ commonBase x y z) ≤ commonBase x y z := by
  have hx : x ⊔ commonBase x y z ≤ x ⊔ (y ⊓ z) := sup_le le_sup_left (commonBase_le ..)
  have hy : y ⊔ commonBase x y z ≤ y ⊔ (x ⊓ z) := by
    rw [show commonBase x y z = commonBase y x z by unfold commonBase; ac_rfl]
    exact sup_le le_sup_left (commonBase_le ..)
  apply (inf_le_inf hx hy).trans
  rw [sup_comm x, sup_inf_assoc_of_le _ (inf_le_left.trans le_sup_left),
    ← inf_sup_assoc_of_le y (show x ⊓ z ≤ x from inf_le_left)]
  unfold commonBase
  exact le_of_eq (by ac_rfl)

theorem commonBase_inf (x y z : A) :
    x ⊓ commonBase x y z ≤ (x ⊓ y) ⊔ (x ⊓ z) := by
  unfold commonBase
  rw [sup_comm _ (y ⊓ z), ← inf_sup_assoc_of_le (y ⊓ z) (show (x ⊓ y) ⊔ (x ⊓ z) ≤ x from sup_le inf_le_left inf_le_left)]
  exact sup_le (le_sup_of_le_left (inf_le_inf_left _ inf_le_left)) le_rfl

/-- Trim two larger blocks to the parts seen in the third one. -/
theorem diagonal_joins {p q r : A} (h : r ≤ p ⊔ q) :
    (p ⊓ (q ⊔ r)) ⊔ (q ⊓ (p ⊔ r)) = (q ⊓ (p ⊔ r)) ⊔ r := by
  have hx : p ⊓ (q ⊔ r) ≤ p ⊔ r := inf_le_left.trans le_sup_left
  have hy : (p ⊓ (q ⊔ r)) ⊔ q = q ⊔ r := by
    rw [sup_comm, ← sup_inf_assoc_of_le _ le_sup_left, inf_eq_right.mpr]
    exact sup_le le_sup_left (by rwa [sup_comm q p])
  rw [← sup_inf_assoc_of_le _ hx, hy, sup_comm q r,
    sup_inf_assoc_of_le _ le_sup_right, sup_comm r]

theorem exclude_diagonal (hn : NoClosedDiamond c) {a p q r : A} (ha : c.IsClosed a)
    (hpq : p ⊓ q = a) (hpr : p ⊓ r = a) (hqr : q ⊓ r = a) (h : r ≤ p ⊔ q) :
    r ≤ a := by
  have hp : a ≤ p := hpq.ge.trans inf_le_left
  have hq : a ≤ q := hpq.ge.trans inf_le_right
  have hr : a ≤ r := hpr.ge.trans inf_le_right
  have hp' : a ≤ p ⊓ (q ⊔ r) := le_inf hp (hq.trans le_sup_left)
  have hq' : a ≤ q ⊓ (p ⊔ r) := le_inf hq (hp.trans le_sup_left)
  refine hn _ (p ⊓ (q ⊔ r)) (q ⊓ (p ⊔ r)) _ ha
    (le_antisymm ((inf_le_inf inf_le_left inf_le_left).trans hpq.le) (le_inf hp' hq'))
    (le_antisymm ((inf_le_inf_right _ inf_le_left).trans hpr.le) (le_inf hp' hr))
    (le_antisymm ((inf_le_inf_right _ inf_le_left).trans hqr.le) (le_inf hq' hr))
    ?_ (diagonal_joins h)
  rw [sup_comm (p ⊓ (q ⊔ r)) (q ⊓ (p ⊔ r))]
  exact diagonal_joins (show r ≤ q ⊔ p by rwa [sup_comm])

theorem project_binary (hc : ProjectsClosure c) (hn : NoClosedDiamond c) (u x y : A) :
    u ⊓ c (x ⊔ y) ≤ c (u ⊓ x ⊔ u ⊓ y) := by
  let d := commonBase x y u
  let r := u ⊓ (x ⊔ y)
  have hd : d = commonBase u x y := by unfold d commonBase; ac_rfl
  have hr (v w : A) (h : d = commonBase v u w) : (v ⊔ c d) ⊓ (r ⊔ c d) = c d := by
    apply thicken_pair c hc
    apply (inf_le_inf_left _ (sup_le_sup_right (show r ≤ u from inf_le_left) d)).trans
    rw [h]
    exact commonBase_pair ..
  have hxy := thicken_pair c hc (commonBase_pair x y u)
  have hxr := hr x y (by unfold d commonBase; ac_rfl)
  have hyr := hr y x (by unfold d commonBase; ac_rfl)
  have hle : r ⊔ c d ≤ (x ⊔ c d) ⊔ (y ⊔ c d) :=
    sup_le (inf_le_right.trans (sup_le_sup le_sup_left le_sup_left))
      (le_sup_right.trans le_sup_left)
  have hz : r ≤ c d :=
    le_sup_left.trans (exclude_diagonal c hn (c.isClosed_closure d) hxy hxr hyr hle)
  have ht : r ≤ c (u ⊓ d) := (le_inf inf_le_left hz).trans (hc _ _)
  refine (hc u (x ⊔ y)).trans ((c.isClosed_closure _).closure_le_iff.mpr (ht.trans ?_))
  rw [hd]
  exact c.monotone (commonBase_inf ..)

theorem projectsJoins_of_noClosedDiamond (d : A → ℕ) (hd : StrictMono d)
    (hc : ProjectsClosure c) (hn : NoClosedDiamond c) : ProjectsJoins c :=
  projectsJoins_of_binary c d hd (project_binary c hc hn)

end ExactResults.LiouvillianDiamond
