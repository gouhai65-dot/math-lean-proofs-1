module

public import ExactResults.BinaryGrid

/-!
# Concatenating arbitrary blocks and passing the tests at all times

Every block begins at the fixed vertex and returns there. No condition
on the choice of the next block is imposed.
-/

@[expose] public section

namespace ExactResults.Concatenation

open ExactResults.Walks ExactResults.BinaryGrid

variable {V : Type*} {E : V → Finset V} {r x : V} {w : List V}

def visit (r : V) (w : List V) (i : ℕ) : V := w[i]?.getD r

theorem initial (h : Valid E r x w) : visit r w 0 = x := by
  cases w with
  | nil => exact (show x = r from h).symm
  | cons u us =>
    rw [Valid] at h
    exact h.1

theorem terminal (r : V) (w : List V) : visit r w w.length = r := by
  simp [visit]

theorem next_visit (h : Valid E r x w) (i : ℕ) (hi : i < w.length) :
    visit r w (i+1) ∈ E (visit r w i) := by
  induction w generalizing x i with
  | nil => simp at hi
  | cons u us ih =>
    rw [Valid] at h
    obtain ⟨rfl,z,hz,hv⟩ := h
    cases i with
    | zero =>
      change visit r us 0 ∈ E u
      rwa [initial hv]
    | succ i =>
      exact ih hv i (by simpa using hi)

def stream (L : ℕ) (r : V) (blocks : ℕ → List V) (n : ℕ) :=
  visit r (blocks (n/L)) (n%L)

theorem block_visit {L : ℕ} (hl : 0 < L) (r : V) (w : ℕ → List V) (q i : ℕ)
    (hi : i < L) : stream L r w (i + L*q) = visit r (w q) i := by
  simp only [stream, Nat.add_mul_div_left i q hl, Nat.div_eq_of_lt hi, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem all_edges {L : ℕ} (hl : 0 < L) {blocks : ℕ → List V}
    (h : ∀ q, (blocks q).length = L ∧ Valid E r r (blocks q)) (n : ℕ) :
    stream L r blocks (n+1) ∈ E (stream L r blocks n) := by
  have hi := Nat.mod_lt n hl
  have edge := next_visit (h (n/L)).2 (n%L) (by rw [(h (n/L)).1]; exact hi)
  have hn : n+1 = n%L+1+L*(n/L) := by have := Nat.mod_add_div n L; omega
  have eq : stream L r blocks (n+1) = visit r (blocks (n/L)) (n%L+1) := by
    rw [hn]
    by_cases hlt : n%L+1 < L
    · exact block_visit hl _ _ _ _ hlt
    have he : n%L+1 = L := by omega
    rw [he,show L+L*(n/L) = 0+L*(n/L+1) by rw [Nat.mul_succ]; omega,
        block_visit hl _ _ _ _ hl,initial (h _).2]
    exact ((h (n/L)).1 ▸ terminal r (blocks (n/L))).symm
  rw [eq]
  exact edge

theorem initial_return {L : ℕ} (hl : 0 < L) {blocks : ℕ → List V}
    (h : ∀ q, Valid E r r (blocks q)) (q : ℕ) :
    stream L r blocks (L*q) = r := by
  simpa only [zero_add] using (block_visit hl r blocks q 0 hl).trans (initial (h q))

def Passed (cells : ℕ → Cell) (c : ℝ) : Prop :=
  ∀ n : ℕ, c < G (2^n * tail (fun k => (cells k).1) 0)
                   (2^n * tail (fun k => (cells k).2) 0)

/-- Any infinite sequence of return words obeys the geometric inequality,
including all times across consecutive block boundaries. -/
theorem transfer_blocks {F : Cell → Finset Cell} {y : Cell} {c : ℝ} {L : ℕ} (hl : 0 < L)
    (graph : ∀ a, ∀ b ∈ F a, a.1 < 512 ∧ a.2 < 512 ∧ GridEdge a b)
    (safe : ∀ a, ∀ b ∈ F a, ∀ x ∈ interval a.1, ∀ z ∈ interval a.2, c < G x z)
    (blocks : ℕ → List Cell) (hw : ∀ k, blocks k ∈ words F y L y) :
    (∀ k, stream L y blocks (L*k) = y) ∧ Passed (stream L y blocks) c := by
  have hb k := mem_words.mp (hw k)
  refine ⟨initial_return hl (E := F) (fun k => (hb k).2),?_⟩
  intro n
  exact transfer F c graph safe (fun k => (stream L y blocks k).1)
    (fun k => (stream L y blocks k).2) (fun k => all_edges hl hb k) n

/-- A positive count witnesses nonemptiness even if there is just one loop. -/
theorem exists_passed {F : Cell → Finset Cell} {y : Cell} {c : ℝ} {L : ℕ} (hl : 0 < L)
    (graph : ∀ a, ∀ b ∈ F a, a.1 < 512 ∧ a.2 < 512 ∧ GridEdge a b)
    (safe : ∀ a, ∀ b ∈ F a, ∀ x ∈ interval a.1, ∀ z ∈ interval a.2, c < G x z)
    (pos : 0 < count F y L y) :
    ∃ p : ℕ → Cell, (∀ k, p (L*k) = y) ∧ Passed p c := by
  rw [count_correct] at pos
  obtain ⟨w,hw⟩ := Finset.card_pos.mp pos
  exact ⟨_,transfer_blocks hl graph safe (fun _ => w) (fun _ => hw)⟩

end ExactResults.Concatenation
