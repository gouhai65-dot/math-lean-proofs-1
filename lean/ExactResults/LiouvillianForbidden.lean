module

public import ExactResults.LiouvillianSchedule
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.List.TakeDrop

/-!
# A cofinal sequence of words avoiding a given match

The avoiding words over a bounded alphabet form a directed family. In an
increasing finite-height process there is a single avoiding word whose state
dominates all other avoiding states.
-/

@[expose] public section
namespace ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianSchedule

variable {r s t : List ℕ} {i j b n : ℕ}

theorem fits_prepend (p : List ℕ) (h : Fits r s) : Fits r (p ++ s) := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact .skip ih

theorem fits_join {u : List ℕ} (h : Fits r s) (k : Fits t u) : Fits (r ++ t) (s ++ u) := by
  induction h with
  | empty => exact fits_prepend _ k
  | skip _ ih => exact .skip ih
  | matchHead h _ ih => exact .matchHead h ih

theorem fits_skip_small (h : i > j) (s : List ℕ) (n : ℕ) :
    Fits (i :: r) (List.replicate n j ++ s) ↔ Fits (i :: r) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, fits_cons_iff]
    simp only [Nat.not_le.mpr h, ↓reduceIte, ih]

/-- A word that avoids r but contains all avoiding words of length at most n.
When a required width is one, the filler is an idle slot. -/
def avoidWord (b n : ℕ) : List ℕ → List ℕ
  | [] => []
  | i :: r => List.replicate n (i-1) ++ (if r = [] then [] else b :: avoidWord b n r)

theorem avoidWord_small (hr : ∀ a ∈ r, a ≤ b) (n : ℕ) :
    ∀ a ∈ avoidWord b n r, a ≤ b := by
  induction r with
  | nil => simp [avoidWord]
  | cons i r ih =>
    obtain ⟨hi, hr⟩ := List.forall_mem_cons.mp hr
    rw [avoidWord]
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      omega
    · split at h
      · contradiction
      · rcases List.mem_cons.mp h with rfl|ha
        · exact le_rfl
        · exact ih hr _ ha

theorem avoidWord_avoids (hne : r ≠ []) (hp : ∀ a ∈ r, 0 < a)
    (hr : ∀ a ∈ r, a ≤ b) (n : ℕ) : ¬ Fits r (avoidWord b n r) := by
  induction r with
  | nil => exact (hne rfl).elim
  | cons i r ih =>
    obtain ⟨hi, hp⟩ := List.forall_mem_cons.mp hp
    obtain ⟨hib, hr⟩ := List.forall_mem_cons.mp hr
    rw [avoidWord, fits_skip_small (show i > i - 1 by omega)]
    split
    · intro h; cases h
    next h =>
      rw [fits_cons_iff]
      simp only [hib, ↓reduceIte]
      exact ih h hp hr

theorem avoidWord_mono (b n : ℕ) (r : List ℕ) :
    Fits (avoidWord b n r) (avoidWord b (n+1) r) := by
  induction r with
  | nil => exact .empty _
  | cons i r ih =>
    rw [avoidWord, avoidWord, List.replicate_succ, List.cons_append]
    apply Fits.skip
    apply fits_join (fits_refl _)
    split
    · exact .empty _
    · exact .matchHead le_rfl ih

theorem avoidWord_cofinal (hs : ∀ a ∈ s, a ≤ b) (hlen : s.length ≤ n)
    (h : ¬ Fits r s) : Fits s (avoidWord b n r) := by
  induction s generalizing n r with
  | nil => exact .empty _
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.forall_mem_cons.mp hs
    simp only [List.length_cons] at hlen
    cases r with
    | nil => exact (h (.empty _)).elim
    | cons i r =>
      rw [fits_cons_iff] at h
      split at h
      next hi =>
        have hn : r ≠ [] := by rintro rfl; exact h (.empty _)
        rw [avoidWord]
        simp only [hn, ↓reduceIte]
        exact fits_prepend _ (.matchHead ha (ih hs (by omega) h))
      next hi =>
        cases n with
        | zero => omega
        | succ n =>
          have hh := ih hs (show s.length ≤ n by omega) h
          rw [avoidWord] at hh
          rw [avoidWord, List.replicate_succ, List.cons_append]
          apply Fits.matchHead (show a ≤ i-1 by omega)
          apply fits_trans hh
          apply fits_join (fits_refl _)
          split
          · exact .empty _
          · exact .matchHead le_rfl (avoidWord_mono ..)

variable {A : Type*} [PartialOrder A] [OrderTop A]

/-- The maximum is attained without a finiteness assumption on the lattice. -/
theorem maximal_avoiding_state (step : A → ℕ → A) (x : A)
    (inc : ∀ x i, x ≤ step x i)
    (mono : ∀ ⦃x y i j⦄, x ≤ y → i ≤ j → step x i ≤ step y j)
    (d : A → ℕ) (hd : StrictMono d)
    (hne : r ≠ []) (hp : ∀ a ∈ r, 0 < a) (hr : ∀ a ∈ r, a ≤ b) :
    ∃ s : List ℕ, (∀ a ∈ s, a ≤ b) ∧ ¬ Fits r s ∧
      ∀ t : List ℕ, (∀ a ∈ t, a ≤ b) → ¬ Fits r t →
        runSchedule step x t ≤ runSchedule step x s := by
  classical
  let P := fun k ↦ ∃ s : List ℕ, (∀ a ∈ s, a ≤ b) ∧ ¬ Fits r s ∧ d (runSchedule step x s) = k
  have hex : P (d x) :=
    ⟨[], by simp, by intro h; cases h; exact hne rfl, rfl⟩
  have hm := Nat.findGreatest_spec (P := P) (hd.monotone (le_top : x ≤ ⊤)) hex
  obtain ⟨s, hs, hn, he⟩ := hm
  refine ⟨s, hs, hn, ?_⟩
  intro t ht hnt
  let u := avoidWord b (s.length + t.length) r
  have hu : P (d (runSchedule step x u)) :=
    ⟨u, avoidWord_small hr _, avoidWord_avoids hne hp hr _, rfl⟩
  have hsu : runSchedule step x s ≤ runSchedule step x u :=
    runSchedule_mono inc mono le_rfl (avoidWord_cofinal hs (by omega) hn)
  have htu : runSchedule step x t ≤ runSchedule step x u :=
    runSchedule_mono inc mono le_rfl (avoidWord_cofinal ht (by omega) hnt)
  have hmax := Nat.le_findGreatest (hd.monotone (le_top : runSchedule step x u ≤ ⊤)) hu
  have eq : runSchedule step x s = runSchedule step x u := by
    by_contra hh
    have hl := hd (lt_of_le_of_ne hsu hh)
    exact (Nat.not_lt.mpr (he.symm ▸ hmax)) hl
  exact eq.symm ▸ htu

end ExactResults.LiouvillianForbidden
