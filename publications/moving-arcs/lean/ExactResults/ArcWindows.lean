module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Closed cells under a sequence of arc tests

We scale the full circle so the smallest cells have width one.
A suffix of tests is periodic with the product of its remaining
radices. Endpoint cells are counted even for an isolated hit.
-/

@[expose] public section

namespace ExactResults.ArcWindows

open Finset

noncomputable section

open scoped Classical

/-- All cells are closed. The integer indexes the left endpoint. -/
def Hit (P : ℝ → Prop) (i : ℤ) : Prop :=
  ∃ x : ℝ, (i : ℝ) ≤ x ∧ x ≤ i+1 ∧ P x

def cells (P : ℝ → Prop) (l u : ℤ) : Finset ℤ :=
  (Ico l u).filter (Hit P)

def Repeats (P : ℝ → Prop) (M : ℤ) : Prop :=
  ∀ (x : ℝ) (k : ℤ), P (x+k*(M:ℝ)) ↔ P x

/-- A closed interval read modulo N. The last endpoint may wrap. -/
def cut (P : ℝ → Prop) (N : ℤ) (a w : ℝ) (x : ℝ) : Prop :=
  P x ∧ ∃ k : ℤ, a ≤ x+k*(N:ℝ) ∧ x+k*(N:ℝ) ≤ a+w

variable {P Q : ℝ → Prop} {M N i l u : ℤ} {a w : ℝ}

theorem mem_cells : i ∈ cells P l u ↔ l ≤ i ∧ i < u ∧ Hit P i := by
  simp only [cells, mem_filter, mem_Ico, and_assoc]

theorem shift_hit (hp : Repeats P M) (hi : Hit P i) (k : ℤ) :
    Hit P (i+k*M) := by
  obtain ⟨x,hx,hy,h⟩ := hi
  refine ⟨x+k*(M:ℝ),?_,?_,(hp x k).mpr h⟩
  all_goals push_cast; linarith

theorem map_cells (hp : Repeats P M) (hm : 0 < M) (l r : ℤ) :
    cells P l (l+M) ⊆ (cells P r (r+M)).image (fun t => (t-l)%M+l) := by
  intro i hi
  obtain ⟨hl,hu,h⟩ := mem_cells.mp hi
  let k := -((i-r)/M)
  have hk : i+k*M = (i-r)%M+r := by
    unfold k
    linarith only [Int.emod_add_mul_ediv (i-r) M]
  refine mem_image.mpr ⟨i+k*M,mem_cells.mpr ⟨?_,?_,shift_hit hp h k⟩,?_⟩
  · rw [hk]
    linarith only [Int.emod_nonneg (i-r) hm.ne']
  · rw [hk]
    linarith only [Int.emod_lt_of_pos (i-r) hm]
  · rw [show i+k*M-l=i-l+k*M by ring,Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega : 0 ≤ i-l) (by omega : i-l < M)]
    omega

theorem period_count (hp : Repeats P M) (hm : 0 < M) (l r : ℤ) :
    #(cells P l (l+M)) = #(cells P r (r+M)) := by
  exact le_antisymm ((card_le_card (map_cells hp hm l r)).trans card_image_le)
    ((card_le_card (map_cells hp hm r l)).trans card_image_le)

theorem count_split (P : ℝ → Prop) {m : ℤ} (h₁ : l ≤ m) (h₂ : m ≤ u) :
    #(cells P l u) = #(cells P l m) + #(cells P m u) := by
  have h : cells P l u = cells P l m ∪ cells P m u := by
    unfold cells
    rw [← filter_union,Ico_union_Ico_eq_Ico h₁ h₂]
  rw [h,card_union_of_disjoint]
  rw [disjoint_left]
  intro i hi hj
  exact (mem_cells.mp hi).2.1.not_ge (mem_cells.mp hj).1

theorem count_blocks (hp : Repeats P M) (hm : 0 < M) (l : ℤ) (d : ℕ) :
    #(cells P l (l+d*M)) = d * #(cells P 0 M) := by
  induction d with
  | zero => simp [cells]
  | succ d ih =>
    rw [show l+↑(d+1)*M=l+d*M+M by push_cast;ring]
    rw [count_split (m:=l+d*M) P (le_add_of_nonneg_right (by positivity))
        (by omega), ih, period_count hp hm _ 0,zero_add,Nat.succ_mul]

theorem count_le (P : ℝ → Prop) (l u : ℤ) : #(cells P l u) ≤ (u-l).toNat := by
  rw [← Int.card_Ico]
  exact card_filter_le _ _

theorem repeats_multiple (hp : Repeats P M) (b : ℕ) : Repeats P (b*M) := by
  intro x k
  simpa only [Int.cast_mul, mul_assoc] using hp x (k*(b:ℤ))

theorem repeats_cut (hp : Repeats P N) (a w : ℝ) : Repeats (cut P N a w) N := by
  intro x k
  unfold cut
  rw [hp x k]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨k+t,?_⟩
    rw [Int.cast_add,add_mul,← add_assoc]
    exact ht
  · rintro ⟨t,ht⟩
    refine ⟨t-k,?_⟩
    rw [Int.cast_sub, sub_mul, show x+k*(N:ℝ)+(t*N-k*N)=x+t*N by ring]
    exact ht

/-- Every surviving index has a representative in an interval with
at most two cells beyond d full periods of the later tests. -/
theorem lifted_indices (hp : Repeats P N) {D : ℤ}
    (hw : w < (D:ℝ)+1) :
    cells (cut P N a w) 0 N ⊆
      (cells P (⌈a⌉-1) (⌈a⌉-1+D+2)).image (fun i => i%N) := by
  intro i hi
  obtain ⟨hli,hui,x,hx,hy,hp',k,hz,hz'⟩ := mem_cells.mp hi
  have hh : Hit P i := ⟨x,hx,hy,hp'⟩
  refine mem_image.mpr ⟨i+k*N,mem_cells.mpr ⟨?_,?_,shift_hit hp hh k⟩,?_⟩
  · have : ⌈a⌉ ≤ i+k*N+1 := by
      apply Int.ceil_le.mpr
      push_cast
      linarith only [hy,hz]
    omega
  · apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    linarith only [hx,hz',hw,Int.le_ceil a]
  · exact (Int.add_mul_emod_self_right i k N).trans (Int.emod_eq_of_lt hli hui)

theorem cut_bound (hp : Repeats P M) (hm : 0 < M) (b d : ℕ)
    (hw : w < (↑((d:ℤ)*M):ℝ)+1) (a : ℝ) :
    #(cells (cut P (b*M) a w) 0 (b*M)) ≤
      min (b * #(cells P 0 M)) (d * #(cells P 0 M) + 2) := by
  apply le_min
  · have sub : cells (cut P (b*M) a w) 0 (b*M) ⊆ cells P 0 (b*M) := by
      intro i hi
      obtain ⟨hl,hu,x,hx,hy,h,_⟩ := mem_cells.mp hi
      exact mem_cells.mpr ⟨hl,hu,x,hx,hy,h⟩
    apply (card_le_card sub).trans
    simpa only [zero_add] using (count_blocks hp hm 0 b).le
  · have hs := lifted_indices (a:=a) (repeats_multiple hp b) hw
    apply ((card_le_card hs).trans card_image_le).trans
    let l := ⌈a⌉-1
    change #(cells P l (l+d*M+2)) ≤ _
    rw [count_split (m:=l+d*M) P (le_add_of_nonneg_right (by positivity))
      (by omega),count_blocks hp hm]
    exact Nat.add_le_add_left (by simpa using count_le P (l+d*M) (l+d*M+2)) _

theorem aligned_prefix (P : ℝ → Prop)
    {D : ℤ} (hle : D ≤ N) :
    cells P 0 D ⊆ cells (cut P N 0 (D:ℝ)) 0 N := by
  intro i hi
  obtain ⟨h₁,h₂,x,hx,hy,h⟩ := mem_cells.mp hi
  refine mem_cells.mpr ⟨h₁,h₂.trans_le hle,x,hx,hy,h,0,?_⟩
  have hi' : (i:ℝ)+1 ≤ D := by exact_mod_cast (show i+1 ≤ D by omega)
  have h₀ : (0:ℝ) ≤ i := by exact_mod_cast h₁
  simp only [Int.cast_zero,zero_mul,add_zero,zero_add]
  exact ⟨h₀.trans hx,hy.trans hi'⟩

theorem aligned_right (hp : Repeats P M) (h0 : P 0) (hm : 0 < M)
    {d b : ℕ} (h : (d:ℤ)*M < b*M) :
    (d:ℤ)*M ∈ cells (cut P (b*M) 0 (↑((d:ℤ)*M):ℝ)) 0 (b*M) := by
  have hp' : P (↑((d:ℤ)*M):ℝ) := by
    simpa only [zero_add,Int.cast_mul] using (hp 0 d).mpr h0
  refine mem_cells.mpr ⟨by positivity,h,↑((d:ℤ)*M),le_rfl,by linarith,hp',0,?_⟩
  simp only [Int.cast_zero,zero_mul,add_zero,zero_add,le_refl,and_true]
  positivity

theorem aligned_wrap (hp : Repeats P N) (h0 : P 0) (hn : 0 < N)
    (hw : 0 ≤ w) :
    N-1 ∈ cells (cut P N 0 w) 0 N := by
  have hp' : P (N:ℝ) := by
    simpa using (hp 0 1).mpr h0
  refine mem_cells.mpr ⟨by omega,by omega,(N:ℝ),?_,?_,hp',-1,?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · push_cast
    constructor <;> linarith

/-- The bound is attained on the actual point sets. If the first
and last new cell coincide, the number of available copies is the
smaller of the two bounds. -/
theorem aligned_count (hp : Repeats P M) (h0 : P 0) (hm : 0 < M)
    {b d : ℕ} (hb : 0 < b) (hd : d ≤ b) :
    #(cells (cut P (b*M) 0 (↑((d:ℤ)*M):ℝ)) 0 (b*M)) =
      min (b * #(cells P 0 M)) (d * #(cells P 0 M) + 2) := by
  have hu := cut_bound hp hm b d (lt_add_one (↑((d:ℤ)*M):ℝ)) 0
  refine le_antisymm hu ?_
  have hn : 0 < (b:ℤ)*M := by positivity
  have hdb : (d:ℤ) ≤ b := by exact_mod_cast hd
  have hdm := mul_le_mul_of_nonneg_right hdb hm.le
  let S := cells P 0 (d*M)
  let T := cells (cut P (b*M) 0 (↑((d:ℤ)*M):ℝ)) 0 (b*M)
  have hs : S ⊆ T := aligned_prefix P hdm
  have hsc : #S = d * #(cells P 0 M) := by
    simpa only [zero_add] using count_blocks hp hm 0 d
  rcases hd.eq_or_lt with h | h
  · have hb' : b * #(cells P 0 M) = #S := by rw [← h]; exact hsc.symm
    exact (min_le_left _ _).trans (hb'.le.trans (card_le_card hs))
  have hd' : (d:ℤ) * M < b*M := mul_lt_mul_of_pos_right (by exact_mod_cast h) hm
  have hr : (d:ℤ)*M ∈ T := aligned_right hp h0 hm hd'
  have hw : (b:ℤ)*M-1 ∈ T := aligned_wrap (repeats_multiple hp b) h0 hn (by positivity)
  have ht : (d:ℤ)*M ∉ S := fun hi => (lt_irrefl _) (mem_cells.mp hi).2.1
  have hsub := insert_subset hr hs
  by_cases heq : (b:ℤ)*M-1=(d:ℤ)*M
  · have hc : ((b * #(cells P 0 M):ℕ):ℤ) ≤ ↑(d * #(cells P 0 M)+1:ℕ) := by
      have hn' : (↑(#(cells P 0 M)):ℤ) ≤ M := by
        have := count_le P 0 M
        omega
      push_cast
      linarith only [heq,mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr hdb)]
    have hsz := card_le_card hsub
    rw [card_insert_of_notMem ht,hsc] at hsz
    exact (min_le_left _ _).trans (le_trans (by exact_mod_cast hc) hsz)
  · have hw' : (b:ℤ)*M-1 ∉ insert ((d:ℤ)*M) S := by
      intro hi
      obtain hle := (mem_cells.mp ((mem_insert.mp hi).resolve_left heq)).2.1
      omega
    have hsz := card_le_card (insert_subset hw hsub)
    rw [card_insert_of_notMem hw',card_insert_of_notMem ht,hsc] at hsz
    exact (min_le_right _ _).trans hsz

/-- One test on a circle, in coordinates where the final grid has
unit cell size. The width and start can be arbitrary real numbers
subject to the bound in valid. -/
structure Test where
  radix : ℕ
  keep : ℕ
  start : ℝ
  width : ℝ

def span : List Test → ℤ
  | [] => 1
  | t :: ts => t.radix * span ts

def valid : List Test → Prop
  | [] => True
  | t :: ts => 0 < t.radix ∧ t.keep ≤ t.radix ∧
      0 ≤ t.width ∧ t.width < ↑((t.keep:ℤ)*span ts) + 1 ∧ valid ts

/-- The tests are listed in forward order. An unconstrained step can
be encoded by a complete period, with keep equal to the radix. -/
def passes : List Test → ℝ → Prop
  | [] => fun _ => True
  | t :: ts => cut (passes ts) (t.radix * span ts) t.start t.width

def hits (ts : List Test) : ℕ :=
  #(cells (passes ts) 0 (span ts))

def bound : List Test → ℕ
  | [] => 1
  | t :: ts => min (t.radix * bound ts) (t.keep * bound ts + 2)

/-- Align every arc at zero and give it exactly the indicated number
of complete periods of the remaining constraints. -/
def align : List Test → List Test
  | [] => []
  | t :: ts => { t with start := 0, width := ↑((t.keep:ℤ)*span ts) } :: align ts

theorem span_pos {ts : List Test} (hv : valid ts) : 0 < span ts := by
  induction ts with
  | nil => exact zero_lt_one
  | cons t ts ih =>
    rw [valid] at hv
    exact mul_pos (by exact_mod_cast hv.1) (ih hv.2.2.2.2)

theorem passes_period (ts : List Test) : Repeats (passes ts) (span ts) := by
  induction ts with
  | nil => exact fun _ _ => Iff.rfl
  | cons t ts ih => exact repeats_cut (repeats_multiple ih _) _ _

theorem hits_nil : hits [] = 1 := by
  have hc : cells (passes []) 0 1 = Ico 0 1 := by
    ext i
    rw [mem_cells,mem_Ico]
    refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
    exact ⟨(i:ℝ),le_rfl,by linarith,trivial⟩
  rw [hits,span,hc,Int.card_Ico]
  decide

theorem upper {ts : List Test} (hv : valid ts) : hits ts ≤ bound ts := by
  induction ts with
  | nil => exact hits_nil.le
  | cons t ts ih =>
    obtain ⟨_,_,_,hw,hv'⟩ := hv
    have h := ih hv'
    apply (cut_bound (passes_period ts) (span_pos hv') t.radix t.keep hw t.start).trans
    exact min_le_min (Nat.mul_le_mul_left _ h)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

theorem aligned_span (ts : List Test) : span (align ts) = span ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [align,span,ih]

theorem aligned_bound (ts : List Test) : bound (align ts) = bound ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [align,bound,ih]

theorem aligned_valid {ts : List Test} (hv : valid ts) : valid (align ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨hb,hd,_,_,hv'⟩ := hv
    have hp := span_pos hv'
    rw [align,valid,aligned_span]
    exact ⟨hb,hd,by positivity,lt_add_one _,ih hv'⟩

theorem aligned_origin {ts : List Test} (hv : valid ts) : passes (align ts) 0 := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨_,_,_,_,hv'⟩ := hv
    have hp := span_pos hv'
    refine ⟨ih hv',0,?_,?_⟩
    · simp
    · simp only [Int.cast_zero,zero_mul,add_zero,zero_add]
      positivity

theorem optimal {ts : List Test} (hv : valid ts) : hits (align ts) = bound ts := by
  induction ts with
  | nil => exact hits_nil
  | cons t ts ih =>
    obtain ⟨hb,hd,_,_,hv'⟩ := hv
    have hp := aligned_count (passes_period (align ts)) (aligned_origin hv')
      (span_pos (aligned_valid hv')) hb hd
    rw [aligned_span] at hp
    rw [hits,align,passes,span,aligned_span,bound,← ih hv',hits,aligned_span]
    exact hp

def binary (ts : List Test) : Prop :=
  ∀ t ∈ ts, t.radix = 2 ∧ t.keep = 1

theorem binary_bound {ts : List Test} (hb : binary ts) :
    bound ts = max 1 (2*ts.length) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨h₁,h₂⟩ := hb t List.mem_cons_self
    have ht : binary ts := fun u hu => hb u (List.mem_cons_of_mem _ hu)
    rw [bound,h₁,h₂,ih ht,List.length_cons]
    omega

theorem binary_prefix {ts us : List Test} (hb : binary ts) (hu : 2 ≤ bound us) :
    bound (ts ++ us) = 2*ts.length + bound us := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨h₁,h₂⟩ := hb t List.mem_cons_self
    have ht : binary ts := fun u hv => hb u (List.mem_cons_of_mem _ hv)
    rw [List.cons_append,bound,h₁,h₂,ih ht,List.length_cons]
    omega

theorem binary_sharp {ts : List Test} (hv : valid ts) (hb : binary ts) :
    hits ts ≤ max 1 (2*ts.length) ∧ hits (align ts) = max 1 (2*ts.length) := by
  rw [← binary_bound hb]
  exact ⟨upper hv,optimal hv⟩

/-- One omitted test. The two lengths count tests strictly before and
strictly after the omission, so either may be zero. -/
theorem one_omission {ts us : List Test} {t : Test}
    (hv : valid (ts ++ t :: us)) (ht : binary ts) (hu : binary us)
    (h₁ : t.radix = 2) (h₂ : t.keep = 2) :
    hits (ts ++ t :: us) ≤ 2*ts.length + 2*max 1 (2*us.length) ∧
    hits (align (ts ++ t :: us)) = 2*ts.length + 2*max 1 (2*us.length) := by
  have h : bound (t :: us) = 2*max 1 (2*us.length) := by
    rw [bound,h₁,h₂,binary_bound hu]
    omega
  have hz : 2 ≤ bound (t :: us) := by rw [h]; omega
  rw [← h,← binary_prefix ht hz]
  exact ⟨upper hv,optimal hv⟩

/-- In circle coordinates the argument is multiplied by the current
radix before the next test. The start and end here are normalized by
the product of the remaining radices. -/
def orbit : List Test → ℝ → Prop
  | [], _ => True
  | t :: ts, x =>
    orbit ts (t.radix*x) ∧ ∃ k : ℤ, t.start/(span (t :: ts):ℝ) ≤ x+k ∧
      x+k ≤ (t.start+t.width)/(span (t :: ts):ℝ)

theorem normalize {ts : List Test} (hv : valid ts) (x : ℝ) :
    orbit ts x ↔ passes ts (x * (span ts:ℝ)) := by
  induction ts generalizing x with
  | nil => exact Iff.rfl
  | cons t ts ih =>
    have hpos : (0:ℝ) < span (t :: ts) := by exact_mod_cast span_pos hv
    have : (t.radix*x)*(span ts:ℝ) = x*(span (t :: ts):ℝ) := by
      rw [span]; push_cast; ring
    rw [orbit,ih hv.2.2.2.2,this,passes,cut]
    apply and_congr_right
    intro _
    apply exists_congr
    intro k
    rw [div_le_iff₀ hpos,le_div_iff₀ hpos,add_mul]
    rfl

/-- Closed grid cells in the unit interval. Endpoints use either
representative of a point of the circle. -/
def orbitCells (ts : List Test) : Finset ℤ :=
  (Ico (0:ℤ) (span ts)).filter (fun i => ∃ x : ℝ,
    i / (span ts:ℝ) ≤ x ∧ x ≤ ((i:ℝ)+1)/(span ts:ℝ) ∧ orbit ts x)

theorem actual_count {ts : List Test} (hv : valid ts) :
    #(orbitCells ts) = hits ts := by
  have hp : (0:ℝ) < span ts := by exact_mod_cast span_pos hv
  have he : orbitCells ts = cells (passes ts) 0 (span ts) := by
    ext i
    rw [orbitCells,cells,mem_filter,mem_filter]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨x,hx,hy,h⟩
      exact ⟨x*(span ts:ℝ),(div_le_iff₀ hp).mp hx,(le_div_iff₀ hp).mp hy,
        (normalize hv x).mp h⟩
    · rintro ⟨x,hx,hy,h⟩
      refine ⟨x/(span ts:ℝ),div_le_div_of_nonneg_right hx hp.le,
        div_le_div_of_nonneg_right hy hp.le,(normalize hv _).mpr ?_⟩
      rwa [div_mul_cancel₀ _ hp.ne']
  rw [he,hits]

theorem sharp_circle {ts : List Test} (hv : valid ts) :
    #(orbitCells ts) ≤ bound ts ∧ valid (align ts) ∧
    span (align ts) = span ts ∧ #(orbitCells (align ts)) = bound ts := by
  rw [actual_count hv,actual_count (aligned_valid hv)]
  exact ⟨upper hv, aligned_valid hv,aligned_span ts,optimal hv⟩

def halfTests (n : ℕ) : List Test :=
  List.replicate n ⟨2,1,0,0⟩

theorem half_valid (n : ℕ) : valid (halfTests n) ∧ binary (halfTests n) := by
  induction n with
  | zero =>
    constructor
    · trivial
    · intro t ht
      simp [halfTests] at ht
  | succ n ih =>
    rw [show halfTests (n+1) = (⟨2,1,0,0⟩ : Test) :: halfTests n by
      simp only [halfTests,List.replicate_succ]]
    constructor
    · have hp := span_pos ih.1
      exact ⟨by decide,by decide,le_rfl,by positivity,ih.1⟩
    · intro u hu
      rcases List.mem_cons.mp hu with h | h
      · subst u; exact ⟨rfl,rfl⟩
      · exact ih.2 u h

theorem half_attained (n : ℕ) :
    #(orbitCells (align (halfTests n))) = max 1 (2*n) := by
  obtain ⟨hv,hb⟩ := half_valid n
  rw [actual_count (aligned_valid hv),(binary_sharp hv hb).2]
  simp only [halfTests,List.length_replicate]

end

end ExactResults.ArcWindows
