module

public import ExactResults.ArcAttainment

/-!
# A sharp cell count with an arbitrary budget of missed arc tests

All starts and widths here are measured on the unit circle. Tests
occur at x, 2x, 4x, and so on. For each cell one point must supply
all but at most r of the tests. Its missed positions need not be fixed
in advance or be the same as those for any other cell.
-/

@[expose] public section

namespace ExactResults.TolerantArcs

open Finset ExactResults.Pairs ExactResults.ArcCost ExactResults.ArcAttainment

noncomputable section
open scoped Classical

def within (t : Arc) (x : ℝ) : Prop :=
  ∃ j : ℤ, t.start ≤ x + j ∧ x + j ≤ t.start + t.width

def errors : List Arc → ℝ → ℕ
  | [], _ => 0
  | t :: ts, x => errors ts (2*x) + if within t x then 0 else 1

def cellsMet (ts : List Arc) (r : ℕ) : Finset ℤ :=
  (Ico (0:ℤ) (period ts)).filter (fun i => ∃ x : ℝ,
    i / (period ts:ℝ) ≤ x ∧ x ≤ ((i:ℝ)+1)/(period ts:ℝ) ∧ errors ts x ≤ r)

def permitted : List Arc → Prop
  | [] => True
  | t :: ts => 0 ≤ t.width ∧ t.width < 1/2 + 1/(period (t :: ts):ℝ) ∧ permitted ts

def semicircles (ts : List Arc) := ∀ t ∈ ts, t.width = 1/2

def inflate : List Arc → List Arc
  | [] => []
  | t :: ts =>
    ⟨t.start * period (t :: ts),t.width * period (t :: ts)⟩ :: inflate ts

def shrink : List Arc → List Arc
  | [] => []
  | t :: ts =>
    ⟨t.start / period (t :: ts),t.width / period (t :: ts)⟩ :: shrink ts

theorem len_inflate (ts : List Arc) : (inflate ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [inflate,List.length_cons,ih]

theorem len_shrink (ts : List Arc) : (shrink ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [shrink,List.length_cons,ih]

theorem inflate_scale (ts : List Arc) : period (inflate ts) = period ts := by
  simp only [period,len_inflate]

theorem shrink_scale (ts : List Arc) : period (shrink ts) = period ts := by
  simp only [period,len_shrink]

theorem pos (ts : List Arc) : 0 < (period ts:ℝ) := by exact_mod_cast period_pos ts

theorem half_length (t : Arc) (ts : List Arc) :
    (1/2:ℝ) * period (t :: ts) = period ts := by
  rw [period_cons]
  push_cast
  ring

theorem reverse_scale (ts : List Arc) : inflate (shrink ts) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h : period (shrink (t :: ts)) = period (t :: ts) := shrink_scale _
    rw [shrink] at h
    simp only [shrink,inflate,h,ih,div_mul_cancel₀ _ (pos (t :: ts)).ne']

theorem regular {ts : List Arc} (ha : permitted ts) : valid (inflate ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ha
    have he := mul_lt_mul_of_pos_right h₂ (pos (t :: ts))
    rw [add_mul,half_length,div_mul_cancel₀ _ (pos _).ne'] at he
    rw [inflate,valid,inflate_scale]
    exact ⟨mul_nonneg h₁ (pos _).le,he,ih h₃⟩

theorem pure_permitted {ts : List Arc} (hs : semicircles ts) : permitted ts := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    refine ⟨?_,?_,ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))⟩
    · rw [hs t List.mem_cons_self]
      norm_num
    · rw [hs t List.mem_cons_self]
      exact lt_add_of_pos_right _ (one_div_pos.mpr (pos _))

theorem pure_shrink {ts : List Arc} (hh : Halves ts) : semicircles (shrink ts) := by
  induction ts with
  | nil => intro t ht; simp [shrink] at ht
  | cons t ts ih =>
    intro u hu
    rw [shrink] at hu
    rcases List.mem_cons.mp hu with hu|hu
    · subst u
      apply (div_eq_iff (pos (t :: ts)).ne').mpr
      rw [half_length]
      exact hh.1
    · exact ih hh.2 u hu

theorem scaled_errors (ts : List Arc) (x : ℝ) :
    miss (inflate ts) (x*(period ts:ℝ)) = errors ts x := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    have hl : x * (period (t :: ts):ℝ) = 2*x * (period ts:ℝ) := by
      rw [period_cons]
      push_cast
      ring
    have ht : Test (2 * period (inflate ts))
        ⟨t.start * period (t :: ts),t.width * period (t :: ts)⟩
        (x*(period (t :: ts):ℝ)) ↔ within t x := by
      rw [inflate_scale,← period_cons t ts,Test,within]
      apply exists_congr
      intro j
      simp only [← add_mul,mul_le_mul_iff_left₀ (pos (t :: ts))]
    rw [inflate,miss,errors,ht,hl,ih]

theorem scaled_hits (ts : List Arc) (r : ℕ) :
    cellsMet ts r = hits (inflate ts) r := by
  have h := pos ts
  ext i
  rw [cellsMet,hits,inflate_scale,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,hx,hy,he⟩
    exact ⟨x*(period ts:ℝ),⟨(div_le_iff₀ h).mp hx,(le_div_iff₀ h).mp hy⟩,
      (scaled_errors ts x).le.trans he⟩
  · rintro ⟨x,⟨hx,hy⟩,he⟩
    refine ⟨x/(period ts:ℝ),div_le_div_of_nonneg_right hx h.le,
      div_le_div_of_nonneg_right hy h.le,?_⟩
    rwa [← scaled_errors,div_mul_cancel₀ _ h.ne']

theorem maximum (r p : ℕ) :
    (∀ ts : List Arc, ts.length = p+1 → permitted ts →
      (#(cellsMet ts r) : ℤ) ≤ result r p) ∧
    (∃ ts : List Arc, ts.length = p+1 ∧ permitted ts ∧ semicircles ts ∧
      (#(cellsMet ts r) : ℤ) = result r p) := by
  obtain ⟨hb,ys,hy,_,hh,he⟩ := sharp r p
  constructor
  · intro ts ht hs
    rw [scaled_hits]
    exact hb _ ((len_inflate ts).trans ht) (regular hs)
  · have hn := pure_shrink hh
    refine ⟨shrink ys,(len_shrink ys).trans hy,pure_permitted hn,hn,?_⟩
    rwa [scaled_hits,reverse_scale]

theorem empty (r : ℕ) : #(cellsMet [] r) = 1 := by
  have he : cellsMet [] r = Ico 0 1 := by
    ext i
    rw [cellsMet,mem_filter]
    constructor
    · exact fun h => h.1
    intro hi
    exact ⟨hi,(i:ℝ),by simp [period],by simp [period],Nat.zero_le r⟩
  rw [he,Int.card_Ico]
  decide


end

end ExactResults.TolerantArcs
