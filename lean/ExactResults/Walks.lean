module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union

/-!
# Exact walk counts and recoverable labels

A word lists the source of every traversed edge. It omits the fixed
terminal vertex. Walks may visit a vertex more than once.
-/

@[expose] public section

namespace ExactResults.Walks

open Finset

variable {V : Type*}

/-- Each edge must be present, the initial position must agree,
and the prescribed terminal vertex must be reached. -/
def Valid (E : V → Finset V) (y : V) : V → List V → Prop
  | x, [] => x = y
  | x, u :: us => u = x ∧ ∃ z ∈ E x, Valid E y z us

/-- Explicit finite set of words, useful for specifying the algorithm. -/
def words [DecidableEq V] (E : V → Finset V) (y : V) : ℕ → V → Finset (List V)
  | 0, x => if x = y then {[]} else ∅
  | n + 1, x => (E x).biUnion fun z => (words E y n z).image (List.cons x)

/-- Each iteration uses only a sum over the immediate successors. -/
def count [DecidableEq V] (E : V → Finset V) (y : V) : ℕ → V → ℕ
  | 0, x => if x = y then 1 else 0
  | n + 1, x => ∑ z ∈ E x, count E y n z

theorem valid_origin {E : V → Finset V} {x x' y : V} {w : List V}
    (h : Valid E y x w) (h' : Valid E y x' w) : x = x' := by
  cases w with
  | nil => exact (show x = y from h).trans (show x' = y from h').symm
  | cons u us =>
    rw [Valid] at h h'
    exact h.1.symm.trans h'.1

theorem mem_words [DecidableEq V] {E : V → Finset V} {x y : V} {n : ℕ} {w : List V} :
    w ∈ words E y n x ↔ w.length = n ∧ Valid E y x w := by
  induction n generalizing x w with
  | zero =>
    cases w <;> by_cases h : x = y <;> simp [words,h,Valid]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons u us =>
      constructor
      · intro h
        rw [words] at h
        obtain ⟨z,hz,hw⟩ := mem_biUnion.mp h
        obtain ⟨v,hv,he⟩ := mem_image.mp hw
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        obtain ⟨hn,hv'⟩ := ih.mp hv
        exact ⟨by simp [hn],by rw [Valid]; exact ⟨rfl,z,hz,hv'⟩⟩
      · rintro ⟨hn,h⟩
        rw [Valid] at h
        obtain ⟨rfl,z,hz,hv⟩ := h
        rw [words]
        exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨us,ih.mpr ⟨by simpa using hn,hv⟩,rfl⟩⟩

theorem count_correct [DecidableEq V] (E : V → Finset V) (y : V) (n : ℕ) (x : V) :
    count E y n x = (words E y n x).card := by
  induction n generalizing x with
  | zero => by_cases h : x = y <;> simp [count,words,h]
  | succ n ih =>
    rw [count,words,card_biUnion]
    · apply sum_congr rfl
      intro z _
      rw [ih,card_image_of_injective]
      exact fun _ _ h => (List.cons.inj h).2
    · intro z _ z' _ hne
      apply disjoint_left.mpr
      intro a ha ha'
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,he⟩ := mem_image.mp ha'
      have eq := (List.cons.inj he).2
      subst v
      exact hne (valid_origin (mem_words.mp hw).2 (mem_words.mp hv).2)

theorem valid_mono {E F : V → Finset V} (h : ∀ x, E x ⊆ F x)
    {x y : V} {w : List V} (hw : Valid E y x w) : Valid F y x w := by
  induction w generalizing x with
  | nil => exact (show x = y from hw)
  | cons u us ih =>
    rw [Valid] at hw ⊢
    obtain ⟨rfl,z,hz,hv⟩ := hw
    exact ⟨rfl,z,h _ hz,ih hv⟩

theorem subgraph_bound [DecidableEq V] {E F : V → Finset V} (h : ∀ x, E x ⊆ F x)
    (y : V) (n : ℕ) (x : V) : count E y n x ≤ count F y n x := by
  rw [count_correct,count_correct]
  apply card_le_card
  intro w hw
  obtain ⟨hn,hv⟩ := mem_words.mp hw
  exact mem_words.mpr ⟨hn,valid_mono h hv⟩

def Reaches (E : V → Finset V) (x y : V) : Prop := ∃ w, Valid E y x w

theorem extend {E : V → Finset V} {a x y : V} {w : List V}
    (h : Valid E x a w) (hy : y ∈ E x) : Valid E y a (w ++ [x]) := by
  induction w generalizing a with
  | nil =>
    have hax : a = x := h
    subst a
    exact ⟨rfl,y,hy,rfl⟩
  | cons u us ih =>
    rw [Valid] at h
    obtain ⟨rfl,z,hz,hv⟩ := h
    rw [List.cons_append, Valid]
    exact ⟨rfl,z,hz,ih hv⟩

/-- A path ending at r stays inside the component of r if its start is reachable from r. -/
theorem retain {E F : V → Finset V} {r x : V} {w : List V}
    (h : ∀ a b, Reaches E r a → b ∈ E a → Reaches E b r → b ∈ F a)
    (hr : Reaches E r x) (hw : Valid E r x w) : Valid F r x w := by
  induction w generalizing x with
  | nil => exact (show x = r from hw)
  | cons u us ih =>
    rw [Valid] at hw ⊢
    obtain ⟨rfl,z,hz,hv⟩ := hw
    refine ⟨rfl,z,h _ _ hr hz ⟨_,hv⟩,ih ?_ hv⟩
    obtain ⟨v,hv'⟩ := hr
    exact ⟨v ++ [u],extend hv' hz⟩

/-- One can discard edges outside the component of r when counting returns to r. -/
theorem component_count [DecidableEq V] {E F : V → Finset V} (r : V) (n : ℕ)
    (hsub : ∀ a, F a ⊆ E a)
    (h : ∀ a b, Reaches E r a → b ∈ E a → Reaches E b r → b ∈ F a) :
    count F r n r = count E r n r := by
  apply le_antisymm (subgraph_bound hsub _ _ _)
  rw [count_correct,count_correct]
  apply card_le_card
  intro w hw
  obtain ⟨hn,hv⟩ := mem_words.mp hw
  exact mem_words.mpr ⟨hn,retain h ⟨[],rfl⟩ hv⟩

variable {L : Type*}

/-- Read the labels backwards from a known terminal vertex. -/
theorem recover {E : V → Finset V} {label : V → L}
    (h : ∀ a b z, z ∈ E a → z ∈ E b → label a = label b → a = b)
    {x x' y : V} {w v : List V} (hw : Valid E y x w) (hv : Valid E y x' v)
    (same : w.map label = v.map label) : x = x' ∧ w = v := by
  induction w generalizing x x' v with
  | nil =>
    cases v with
    | nil => exact ⟨valid_origin hw hv,rfl⟩
    | cons => simp at same
  | cons a ws ih =>
    cases v with
    | nil => simp at same
    | cons b vs =>
      simp only [List.map_cons,List.cons.injEq] at same
      rw [Valid] at hw hv
      obtain ⟨rfl,z,hz,h1⟩ := hw
      obtain ⟨rfl,z',hz',h2⟩ := hv
      obtain ⟨rfl,rfl⟩ := ih h1 h2 same.2
      have hab := h _ _ _ hz hz' same.1
      exact ⟨hab,by rw [hab]⟩

theorem label_count [DecidableEq V] [DecidableEq L] {E : V → Finset V} (label : V → L)
    (h : ∀ a b z, z ∈ E a → z ∈ E b → label a = label b → a = b)
    (y : V) (n : ℕ) (x : V) :
    ((words E y n x).image (List.map label)).card = count E y n x := by
  rw [count_correct]
  apply card_image_of_injOn
  intro w hw v hv same
  exact (recover h (mem_words.mp hw).2 (mem_words.mp hv).2 same).2

abbrev Cell := ℕ × ℕ

def leading (p : Cell) : Cell := (p.1 / 256, p.2 / 256)

def GridEdge (a b : Cell) : Prop :=
  (∃ i : ℕ, i < 2 ∧ b.1 = (2 * a.1 + i) % 512) ∧
  (∃ j : ℕ, j < 2 ∧ b.2 = (2 * a.2 + j) % 512)

theorem recover_coordinate {x y z : ℕ}
    (hx : ∃ i : ℕ, i < 2 ∧ z = (2 * x + i) % 512)
    (hy : ∃ i : ℕ, i < 2 ∧ z = (2 * y + i) % 512)
    (hbit : x / 256 = y / 256) : x = y := by
  obtain ⟨i,hi,ei⟩ := hx
  obtain ⟨j,hj,ej⟩ := hy
  omega

/-- Different return walks give different planar words, including the last eight labels. -/
theorem grid_count {E : Cell → Finset Cell} (hE : ∀ a, ∀ b ∈ E a, GridEdge a b)
    (y : Cell) (n : ℕ) (x : Cell) :
    ((words E y n x).image (List.map leading)).card = count E y n x := by
  apply label_count
  intro a b z ha hb hl
  have h₁ := hE a z ha
  have h₂ := hE b z hb
  exact Prod.ext (recover_coordinate h₁.1 h₂.1 (congrArg Prod.fst hl))
    (recover_coordinate h₁.2 h₂.2 (congrArg Prod.snd hl))

end ExactResults.Walks
