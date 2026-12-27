module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Predecessor chains of large increments

Here X records logarithmic scales and U records digit costs. An increment of X
can be slightly smaller than the corresponding cost. The second estimate
passes from witnesses at peaks of U/X to *all* sufficiently late positions.
-/

@[expose] public section

namespace ExactResults.Chains

open Finset

noncomputable section

variable {X U : ℕ → ℝ} {H h c b d E θ C : ℝ} {J : ℕ}

/-- Cost before j, retaining exactly the indices strictly above H. -/
def cost (U : ℕ → ℝ) (H : ℝ) (j : ℕ) :=
  ∑ i ∈ range j, if H < U i then U i else 0

theorem cost_mono (hU : ∀ i, 0 ≤ U i) : Monotone (cost U H) := by
  intro i j hij
  apply sum_le_sum_of_subset_of_nonneg (range_mono hij)
  intro k _ _
  split
  · exact hU k
  · exact le_rfl

theorem cost_step (hU : ∀ i, 0 ≤ U i) {i j : ℕ} (hij : i < j) (hi : H < U i) :
    cost U H i + U i ≤ cost U H j := by
  have hg := cost_mono (H := H) hU (show i+1 ≤ j from hij)
  simpa only [cost,sum_range_succ,ite_eq_left hi] using hg

/-- The predecessor is selected separately at every index.
Choices do not have to be monotone or consecutive. -/
def HasLinks (X U : ℕ → ℝ) (H h c b d : ℝ) (J : ℕ) : Prop :=
  ∀ j, J ≤ j → ∃ i, i < j ∧ H < U i ∧ d * U i ≤ c * X i ∧
    (1+c) * X j + b * U j < X (i+1) + h * U i

theorem propagate (hU : ∀ i, 0 ≤ U i)
    (hX : ∀ i, X (i+1) ≤ X i + U i) (hp : 0 ≤ 1+h-b-d)
    {i j : ℕ} (hij : i < j) (hi : H < U i) (hd : d * U i ≤ c * X i)
    (hb : (1+c) * X i + b * U i ≤ (1+h-b-d) * cost U H i + C) :
    X (i+1) + h * U i ≤ (1+h-b-d) * cost U H j + C := by
  have hj := mul_le_mul_of_nonneg_left (cost_step hU hij hi) hp
  linarith only [hj,hd,hb,hX i]

theorem chain_bound (hU : ∀ i, 0 ≤ U i)
    (hX : ∀ i, X (i+1) ≤ X i + U i) (hp : 0 ≤ 1+h-b-d)
    (links : HasLinks X U H h c b d J) :
    ∃ C : ℝ, ∀ j, (1+c) * X j + b * U j ≤ (1+h-b-d) * cost U H j + C := by
  let F := fun j => (1+c) * X j + b * U j - (1+h-b-d) * cost U H j
  let C := ∑ j ∈ range J, |F j|
  refine ⟨C, fun j => ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases lt_or_ge j J with hl | hl
    · have hh : |F j| ≤ C := single_le_sum (f := fun k => |F k|)
        (fun _ _ => abs_nonneg _) (mem_range.mpr hl)
      have hj := (le_abs_self (F j)).trans hh
      unfold F at hj
      linarith only [hj]
    obtain ⟨i,hij,hi,hd,hv⟩ := links j hl
    exact hv.le.trans (propagate hU hX hp hij hi hd (ih i hij))

/-- A sufficiently large peak forces every eligible predecessor above
the same threshold, with a fixed allowance E in the logarithmic increment. -/
theorem predecessor_peak (hh : 0 ≤ h) (hθ : 0 ≤ θ)
    (hb : 0 ≤ b) (hm : Monotone X) (he : ∀ i, X i + U i - E ≤ X (i+1))
    {i k : ℕ} (hik : i < k)
    (hk : θ * X k ≤ U k) (hv : (1+c) * X k + b * U k < X (i+1) + h * U i)
    (hg : h*θ*E < ((c+b*θ)*(1+θ)-h*θ) * X k) :
    θ * X i ≤ U i := by
  by_contra! hsmall
  have hxi : X (i+1) ≤ X k := hm hik
  have hi : (1+θ)*U i ≤ θ*(X k + E) := by
    have hz : X i + U i ≤ X k + E := by linarith only [hxi,he i]
    linarith only [hsmall, mul_le_mul_of_nonneg_left hz hθ]
  have hx : (c+b*θ)*X k < h * U i := by
    linarith only [hv,hxi, mul_le_mul_of_nonneg_left hk hb]
  have hpos : 0 < 1+θ := by linarith
  linarith only [hg,mul_le_mul_of_nonneg_left hi hh,mul_lt_mul_of_pos_left hx hpos]

/-- A uniform bound at *every* late scale. A link of the first future
peak must originate strictly before the queried index. -/
theorem all_scales (hU : ∀ i, 0 ≤ U i) (hX : ∀ i, X (i+1) ≤ X i + U i)
    (hp : 0 ≤ 1+h-b-d) (links : HasLinks X U H h c b d J)
    (hh : 0 ≤ h) (hθ : 0 ≤ θ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : Monotone X) (he : ∀ i, X i + U i - E ≤ X (i+1))
    (hx : ∀ z : ℝ, ∃ n, z < X n)
    (hgap : h*θ < (c+b*θ)*(1+θ))
    (peaks : ∀ n, ∃ k, n ≤ k ∧ θ * X k ≤ U k) :
    ∃ C : ℝ, ∃ n : ℕ, ∀ j, n ≤ j →
      (1+c+b*θ)*X j ≤ (1+h-b-d)*cost U H j + C := by
  classical
  obtain ⟨C,hC⟩ := chain_bound hU hX hp links
  obtain ⟨n,hn⟩ := hx (h*θ*E / ((c+b*θ)*(1+θ)-h*θ))
  refine ⟨C,max J n,fun j hj => ?_⟩
  let k := Nat.find (peaks j)
  obtain ⟨hjk,hk⟩ := Nat.find_spec (peaks j)
  have hmj := max_le_iff.mp hj
  obtain ⟨i,hik,hi,hd,hv⟩ := links k (hmj.1.trans hjk)
  have hg := (div_lt_iff₀ (sub_pos.mpr hgap)).mp
    (hn.trans_le (hm (hmj.2.trans hjk)))
  have hpeak := predecessor_peak hh hθ hb hm he hik hk hv (by rwa [mul_comm _ (X k)])
  have hij : i < j := by
    by_contra! hij
    exact Nat.find_min (peaks j) hik ⟨hij,hpeak⟩
  have hbound := propagate hU hX hp hij hi hd (hC i)
  have hk' : (1+c+b*θ)*X k < X (i+1) + h * U i := by
    linarith only [hv,mul_le_mul_of_nonneg_left hk hb]
  have hn' : 0 ≤ 1+c+b*θ := add_nonneg (add_nonneg zero_le_one hc) (mul_nonneg hb hθ)
  exact (mul_le_mul_of_nonneg_left (hm hjk) hn').trans (hk'.le.trans hbound)

end

end ExactResults.Chains
