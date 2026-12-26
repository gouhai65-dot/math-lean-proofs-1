module

public import ExactResults.Walks
public import ExactResults.Angular

/-!
# Transferring a binary grid condition to every iterate

Closed cells permit either expansion of a dyadic point. No limit
interchange at a discontinuity of the doubling map is needed.
-/

@[expose] public section

namespace ExactResults.BinaryGrid

open ExactResults.Walks ExactResults.Angular Real Set

noncomputable section

def streamBit (s : ℕ → ℕ) (n : ℕ) : Fin 2 :=
  ⟨(s n / 256) % 2, Nat.mod_lt _ (by decide)⟩

def tail (s : ℕ → ℕ) (n : ℕ) : ℝ :=
  value 2 (fun j => streamBit s (n+j))

theorem bounds (s : ℕ → ℕ) (n : ℕ) : tail s n ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact value_nonneg (by norm_num) _
  · unfold tail
    simpa using zero_tail (b := 2) (w := fun j => streamBit s (n+j)) (n := 0)
      le_rfl (by simp)

theorem shift (s : ℕ → ℕ) (n : ℕ) :
    2 * tail s n = (streamBit s n).val + tail s (n+1) := by
  have hs := summable_value (b := 2) (by norm_num) (fun j => streamBit s (n+j))
  unfold tail value
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.add_zero,zero_add,pow_one]
  have he : (fun j : ℕ => ((streamBit s (n+(j+1))).val:ℝ) * (2:ℝ)⁻¹ ^ (j+1+1)) =
      fun j : ℕ => ((streamBit s (n+1+j)).val:ℝ) * (2:ℝ)⁻¹ ^ (j+1) * 2⁻¹ := by
    funext j
    rw [show n+(j+1)=n+1+j by omega,pow_succ _ (j+1),mul_assoc]
  rw [he,tsum_mul_right]
  ring

theorem fractional_shift (s : ℕ → ℕ) (n : ℕ) :
    ∃ z : ℤ, (2:ℝ)^n * tail s 0 = tail s n + z := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(streamBit s n).val+2*z,?_⟩
    push_cast
    rw [pow_succ,mul_comm _ 2,mul_assoc,hz]
    linarith [shift s n]

theorem contraction {e : ℕ → ℝ} (hb : ∀ n, -512 ≤ e n)
    (hs : ∀ n, e (n+1) ≤ 2 * e n) (n : ℕ) : 0 ≤ e n := by
  by_contra! hn
  have hg (j : ℕ) : e (n+j) ≤ (j+1:ℝ) * e n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc,Nat.cast_succ]
      nlinarith [hs (n+j),mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) hn.le]
  obtain ⟨m,hm⟩ := exists_nat_gt (512/(-e n))
  have ht := (div_lt_iff₀ (neg_pos.mpr hn)).mp hm
  linarith [hb (n+m),hg m]

def Follow (s : ℕ → ℕ) : Prop :=
  ∀ n, s n < 512 ∧ ∃ i : ℕ, i < 2 ∧ s (n+1) = (2*s n+i)%512

def err (s : ℕ → ℕ) (n : ℕ) := 512 * tail s n - (s n : ℝ)

theorem step {s : ℕ → ℕ} (h : Follow s) (n : ℕ) :
    0 ≤ 2 * err s n - err s (n+1) ∧ 2 * err s n - err s (n+1) ≤ 1 := by
  obtain ⟨h₀,i,hi,he⟩ := h n
  have he' : 512 * (streamBit s n).val + s (n+1) = 2 * s n + i := by
    simp only [streamBit]
    omega
  have he'' : 512 * ((streamBit s n).val:ℝ) + s (n+1) = 2 * (s n:ℝ) + i := by
    exact_mod_cast he'
  have hi' : (i:ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
  unfold err
  constructor <;> linarith [shift s n, Nat.cast_nonneg (α := ℝ) i]

def interval (k : ℕ) : Set ℝ := Icc ((k:ℝ)/512) ((k+1:ℝ)/512)

theorem orbit_cell {s : ℕ → ℕ} (h : Follow s) (n : ℕ) : tail s n ∈ interval (s n) := by
  have hb (k : ℕ) : -512 ≤ err s k ∧ -512 ≤ 1 - err s k := by
    have h₀ : (s k:ℝ) ≤ 512 := by exact_mod_cast (h k).1.le
    have hu := bounds s k
    unfold err
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (s k),hu.1,hu.2]
  have hl := contraction (e := err s) (fun k => (hb k).1) (fun k => by linarith [(step h k).1]) n
  have hu := contraction (e := fun j => 1 - err s j) (fun k => (hb k).2)
    (fun k => by linarith [(step h k).2]) n
  unfold err at hl hu
  constructor <;> linarith

def G (x y : ℝ) := sin (2*π*y) - sin (2*π*x)/2 - sin (4*π*x)/2

theorem periodic (x y : ℝ) (u v : ℤ) : G (x+u) (y+v) = G x y := by
  unfold G
  rw [show 2*π*(y+v) = 2*π*y+v*(2*π) by ring,Real.sin_add_int_mul_two_pi,
      show 2*π*(x+u) = 2*π*x+u*(2*π) by ring,Real.sin_add_int_mul_two_pi,
      show 4*π*(x+u) = 4*π*x+((2*u:ℤ):ℝ)*(2*π) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]

/-- Uniform cell inequalities suffice for all times on any infinite path. -/
theorem transfer (E : Cell → Finset Cell) (c : ℝ)
    (graph : ∀ a, ∀ b ∈ E a, a.1 < 512 ∧ a.2 < 512 ∧ GridEdge a b)
    (safe : ∀ a, ∀ b ∈ E a, ∀ x ∈ interval a.1, ∀ y ∈ interval a.2, c < G x y)
    (s t : ℕ → ℕ) (path : ∀ n, (s (n+1),t (n+1)) ∈ E (s n,t n)) (n : ℕ) :
    c < G (2^n * tail s 0) (2^n * tail t 0) := by
  have edge k := graph _ _ (path k)
  have hs : Follow s := fun k => ⟨(edge k).1,(edge k).2.2.1⟩
  have ht : Follow t := fun k => ⟨(edge k).2.1,(edge k).2.2.2⟩
  obtain ⟨u,hu⟩ := fractional_shift s n
  obtain ⟨v,hv⟩ := fractional_shift t n
  rw [hu,hv,periodic]
  exact safe _ _ (path n) _ (orbit_cell hs n) _ (orbit_cell ht n)

end

end ExactResults.BinaryGrid
