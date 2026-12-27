module

public import ExactResults.FHFinite
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The difference of two distinct convergent tails is transcendental. -/

@[expose] public section

namespace ExactResults.FHOriginal

open Finset
open FHFinite

noncomputable section

/-- The actual real tails, including the full series at zero. -/
def original (n : ℕ) : ℝ := 1 / ((n : ℝ)^3 * Real.sin n ^ 2)
def rest (N : ℕ) : ℝ := ∑' i : ℕ, original (i + (N+1))

theorem rest_sub {N M : ℕ} (hlt : N < M) (hs : Summable (fun n => original (n+1))) :
    ((rest N - rest M : ℝ) : ℂ) = ∑ n ∈ Ico (N+1) (M+1), atom n := by
  have ht : Summable original := (summable_nat_add_iff 1).mp hs
  have h1 : ∑ i ∈ range (N+1), original i + rest N = ∑' n, original n :=
    ht.sum_add_tsum_nat_add _
  have h2 : ∑ i ∈ range (M+1), original i + rest M = ∑' n, original n :=
    ht.sum_add_tsum_nat_add _
  have he : rest N - rest M = ∑ n ∈ Ico (N+1) (M+1), original n := by
    rw [sum_Ico_eq_sub original (by omega)]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (rest M)]; simpa [add_comm] using h1.trans h2.symm)
  rw [he, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  have hie := (mem_Ico.mp hi).1
  simp [atom,original,show i ≠ 0 by omega]

theorem rest_sub_transcendental {N M : ℕ} (hlt : N < M)
    (hs : Summable (fun n => original (n+1))) :
    Transcendental ℚ (((rest N - rest M : ℝ)) : ℂ) := by
  rw [rest_sub hlt hs]
  exact subsum_transcendental _ (nonempty_Ico.mpr (by omega)) (by simp)

/-- The only input about the infinite series is convergence. -/
theorem algebraic_rest_subsingleton (hs : Summable (fun n => original (n+1))) :
    {N : ℕ | IsAlgebraic ℚ (rest N)}.Subsingleton := by
  intro n hn m hm
  change IsAlgebraic ℚ (rest n) at hn
  change IsAlgebraic ℚ (rest m) at hm
  rcases lt_trichotomy n m with h|h|h
  · exact (rest_sub_transcendental h hs ((hn.sub hm).algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))).elim
  · exact h
  · exact (rest_sub_transcendental h hs ((hm.sub hn).algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))).elim

end

end ExactResults.FHOriginal
