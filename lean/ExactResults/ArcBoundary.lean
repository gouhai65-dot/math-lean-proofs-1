module

public import ExactResults.ArcWindows

/-!
# The first extra grid cell

The strict one-cell allowance is sharp from three binary tests on.
For an arbitrary suffix we also retain the bound with a larger allowance.
-/

@[expose] public section

namespace ExactResults.ArcBoundary

open Finset ExactResults.ArcWindows

noncomputable section
open scoped Classical

variable {P : ℝ → Prop} {M : ℤ} {w : ℝ}
theorem extra_bound (hp : Repeats P M) (hm : 0 < M) (b d r : ℕ)
    (hw : w < (↑((d:ℤ)*M):ℝ) + r + 1) (a : ℝ) :
    #(cells (cut P (b*M) a w) 0 (b*M)) ≤ d * #(cells P 0 M) + r + 2 := by
  have hw' : w < (↑((d:ℤ)*M + r):ℝ) + 1 := by push_cast at *; exact hw
  have hs := lifted_indices (a:=a) (repeats_multiple hp b) hw'
  apply ((card_le_card hs).trans card_image_le).trans
  let l := ⌈a⌉-1
  change #(cells P l (l+(d*M+r)+2)) ≤ _
  have h : l+d*M ≤ l+(d*M+r)+2 := by omega
  rw [count_split (m:=l+d*M) P (le_add_of_nonneg_right (by positivity)) h,
    count_blocks hp hm]
  have h' := count_le P (l+d*M) (l+(d*M+r)+2)
  omega

/-- When the suffix contains zero and one, the two grid edges at
the right and the cell to the left of zero all occur. -/
theorem extra_attained (hp : Repeats P M) (hm : 0 < M)
    (h₀ : P 0) (h₁ : P 1) (b d : ℕ) (h : (d:ℤ)*M+3 ≤ b*M) :
    #(cells (cut P (b*M) 0 (↑((d:ℤ)*M)+1)) 0 (b*M)) =
      d * #(cells P 0 M) + 3 := by
  have hu := extra_bound hp hm b d 1 (w := (↑((d:ℤ)*M):ℝ) + 1)
    (by simp) 0
  refine le_antisymm (by omega) ?_
  let D := (d:ℤ)*M
  let N := (b:ℤ)*M
  change D+3 ≤ N at h
  have hd : 0 ≤ D := by unfold D; positivity
  have hn : 0 < N := by omega
  let S := cells P 0 D
  let T := cells (cut P N 0 ((D:ℝ)+1)) 0 N
  have hs : S ⊆ T := by
    have hh := aligned_prefix (N:=N) (D:=D+1) P (by omega)
    rw [Int.cast_add,Int.cast_one] at hh
    apply Subset.trans _ hh
    intro i hi
    obtain ⟨hi₁,hi₂,hi₃⟩ := mem_cells.mp hi
    exact mem_cells.mpr ⟨hi₁,by omega,hi₃⟩
  have hsc : #S = d * #(cells P 0 M) := by
    simpa only [zero_add] using count_blocks hp hm 0 d
  have hD : (0:ℝ) ≤ D := by exact_mod_cast hd
  have hm0 : P (D:ℝ) := by
    simpa only [D,zero_add,Int.cast_mul] using (hp 0 d).mpr h₀
  have hm1 : P ((D:ℝ)+1) := by
    simpa only [D,Int.cast_mul,add_comm] using (hp 1 d).mpr h₁
  have hr : D ∈ T := by
    refine mem_cells.mpr ⟨hd,by omega,D,le_rfl,by linarith,hm0,0,?_⟩
    simp only [Int.cast_zero,zero_mul,add_zero,zero_add]
    exact ⟨hD,by linarith⟩
  have hr' : D+1 ∈ T := by
    refine mem_cells.mpr ⟨by omega,by omega,(D:ℝ)+1,?_,?_,hm1,0,?_⟩
    · push_cast; exact le_rfl
    · push_cast; linarith
    · simp only [Int.cast_zero,zero_mul,add_zero,zero_add]
      exact ⟨by linarith,le_rfl⟩
  have hw : N-1 ∈ T := aligned_wrap (repeats_multiple hp b) h₀ hn (by linarith)
  have hd₀ : D ∉ S := fun hi => (lt_irrefl _) (mem_cells.mp hi).2.1
  have hd₁ : D+1 ∉ insert D S := by
    intro hi
    rcases mem_insert.mp hi with he|he
    · omega
    · have := (mem_cells.mp he).2.1; omega
  have hn₁ : N-1 ∉ insert (D+1) (insert D S) := by
    intro hi
    rcases mem_insert.mp hi with he|he
    · omega
    rcases mem_insert.mp he with he|he
    · omega
    · have := (mem_cells.mp he).2.1; omega
  have hz := card_le_card (insert_subset hw (insert_subset hr' (insert_subset hr hs)))
  rw [card_insert_of_notMem hn₁,card_insert_of_notMem hd₁,card_insert_of_notMem hd₀,hsc] at hz
  exact hz

def halves (n : ℕ) : List Test := align (halfTests n)

theorem span_halves (n : ℕ) : span (halves n) = (2:ℤ)^n := by
  rw [halves,aligned_span]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show halfTests (n+1) = (⟨2,1,0,0⟩ : Test) :: halfTests n by
      simp only [halfTests,List.replicate_succ],span,ih,pow_succ']
    rfl

theorem passes_one (n : ℕ) : passes (halves n) 1 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [halves,show halfTests (n+1) = (⟨2,1,0,0⟩ : Test) :: halfTests n by
      simp only [halfTests,List.replicate_succ],align,passes]
    have h := span_pos (half_valid n).1
    refine ⟨ih,0,?_⟩
    have hs : (1:ℝ) ≤ span (halfTests n) := by exact_mod_cast (show 1 ≤ span (halfTests n) by omega)
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul]
    exact ⟨zero_le_one,hs⟩

def first (a w : ℝ) (ts : List Test) : List Test :=
  ⟨2,2,a,w⟩ :: ts

theorem first_valid {ts : List Test} (hv : valid ts) (a : ℝ)
    (hw : 0 ≤ w) (hu : w < (span ts:ℝ)+2) : valid (first a w ts) := by
  have h : (1:ℝ) ≤ span ts := by
    exact_mod_cast (show 1 ≤ span ts from span_pos hv)
  refine ⟨show 0 < (2:ℕ) by decide,le_rfl,hw,?_,hv⟩
  change w < (↑((↑(2:ℕ):ℤ)*span ts):ℝ)+1
  push_cast
  linarith only [hu,h]

theorem binary_cap {ts : List Test} (hv : valid ts) (hb : binary ts)
    (hlen : 1 ≤ ts.length) (a : ℝ) (hw : 0 ≤ w) (hu : w < (span ts:ℝ)+2) :
    #(orbitCells (first a w ts)) ≤ 2*(ts.length+1)+1 := by
  rw [actual_count (first_valid hv a hw hu)]
  have e := extra_bound (passes_period ts) (span_pos hv) 2 1 1 (w:=w)
    (by push_cast; linarith) a
  have h := (binary_sharp hv hb).1
  change hits (first a w ts) ≤ 1 * hits ts + 1 + 2 at e
  omega

/-- The first real arc is [0,1/2+1/2^(n+1)] on the circle. The
remaining n arcs are the aligned half-circles. The entry keep=2
only controls the admissible width, never the orbit condition. -/
def edge (n : ℕ) : List Test :=
  first 0 ((span (halves n):ℝ)+1) (halves n)

theorem edge_width (n : ℕ) :
    span (edge n) = 2^(n+1) ∧
    ((span (halves n):ℝ)+1)/(span (edge n):ℝ) = 1/2 + 1/(2:ℝ)^(n+1) := by
  have he : span (edge n) = 2^(n+1) := by
    rw [edge,first,span,span_halves,pow_succ']
    rfl
  refine ⟨he,?_⟩
  rw [he,span_halves]
  push_cast
  rw [add_div,pow_succ]
  have hp : (0:ℝ) < (2:ℝ)^n := by positivity
  rw [show (2:ℝ)^n / (2^n * 2) = 1/2 from
    (div_eq_div_iff (by positivity) (by norm_num)).mpr (by ring)]

theorem sharp_threshold (n : ℕ) (hn : 2 ≤ n) :
    #(orbitCells (edge n)) = 2*(n+1)+1 := by
  have hv : valid (halves n) := aligned_valid (half_valid n).1
  have h₀ := aligned_origin (half_valid n).1
  have hm := span_pos hv
  have hp : 4 ≤ span (halves n) := by
    rw [span_halves]
    calc
      (4:ℤ) = 2^2 := by norm_num
      _ ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  have he : valid (edge n) := by
    unfold edge
    apply first_valid hv
    · have ht : (0:ℝ) < span (halves n) := by exact_mod_cast (show 0 < span (halves n) by omega)
      linarith
    · linarith
  have hl := extra_attained (passes_period (halves n)) hm h₀ (passes_one n) 2 1
    (by push_cast; omega)
  have ha : hits (halves n) = max 1 (2*n) :=
    (actual_count hv).symm.trans (half_attained n)
  rw [actual_count he]
  rw [Nat.cast_one,one_mul] at hl
  change hits (edge n) = 1 * hits (halves n) + 3 at hl
  omega

end

end ExactResults.ArcBoundary
