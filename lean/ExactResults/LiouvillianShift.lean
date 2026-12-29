module

public import ExactResults.LiouvillianLiftDual

/-!
# Triangularity of a translation

Only the top two coefficients of a translated power are needed. These
identities are valid before any use of the numerical bound.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianShift
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianDisjoint
open ExactResults.LiouvillianDisjointBase
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianTangent
open ExactResults.LiouvillianTangentAnalytic
open ExactResults.LiouvillianTangentFields
open ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianTensorDomain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTrace
open ExactResults.LiouvillianTransfer

open Set Submodule

variable {B F K : CField} {x y z w : ℂ} {ι : Type} {u : ι → ℂ}

theorem map_shift_succ (g : ℂ →ₗ[K] ℂ) (hy : y ∈ K) (z w : ℂ) (n : ℕ) :
    g ((z + y) ^ (n + 1) * w) =
      g ((z + y) ^ n * (z * w)) + y * g ((z + y) ^ n * w) := by
  rw [← map_mul_mem g hy, ← map_add]
  congr 1
  ring

theorem map_shift_top (g : ℂ →ₗ[K] ℂ) (hy : y ∈ K) (n : ℕ)
    (h : ∀ j < n, g (z ^ j * w) = 0) :
    g ((z + y) ^ n * w) = g (z ^ n * w) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have h₁ : ∀ j < n, g (z ^ j * (z * w)) = 0 := by
      intro j hj
      rw [← mul_assoc, ← pow_succ]
      exact h _ (by omega)
    rw [map_shift_succ g hy, ih h₁, ih (fun j hj ↦ h j (by omega)), h _ (by omega),
      mul_zero, add_zero, ← mul_assoc, ← pow_succ]

theorem map_shift_next (g : ℂ →ₗ[K] ℂ) (hy : y ∈ K) (n : ℕ)
    (h : ∀ j < n, g (z ^ j * w) = 0) :
    g ((z + y) ^ (n + 1) * w) = g (z ^ (n + 1) * w) + (n + 1 : ℕ) * y * g (z ^ n * w) := by
  induction n generalizing w with
  | zero => rw [map_shift_succ g hy]; simp
  | succ n ih =>
    have h₁ : ∀ j < n, g (z ^ j * (z * w)) = 0 := by
      intro j hj
      rw [← mul_assoc, ← pow_succ]
      exact h _ (by omega)
    rw [map_shift_succ g hy, ih h₁, map_shift_top g hy (n+1) h,
      ← mul_assoc (z ^ (n+1)), ← mul_assoc (z ^ n), ← pow_succ, ← pow_succ]
    push_cast
    ring

def mixedPower (x : ℂ) (u : ι → ℂ) (p : ι × ℕ) := x ^ p.2 * u p.1

def LowerPowers (s : Set (ι × ℕ)) : Prop :=
  ∀ p ∈ s, ∀ j ≤ p.2, (p.1, j) ∈ s

theorem mixedPower_mem (hx : x ∈ F) (hu : ∀ i, u i ∈ F) (p : ι × ℕ) :
    mixedPower x u p ∈ F := F.mul_mem (pow_mem hx p.2) (hu p.1)

theorem map_span_ratio (g : ℂ →ₗ[K] ℂ) (hk : B ≤ K) {a : ℂ} {s : Set ι}
    (hu : ∀ i ∈ s, g (u i) / a ∈ B) (hx : x ∈ span B (u '' s)) :
    g x / a ∈ B := by
  induction hx using Submodule.span_induction with
  | mem z h => obtain ⟨i, hi, rfl⟩ := h; exact hu i hi
  | zero => rw [map_zero, zero_div]; exact B.zero_mem
  | add z t _ _ hz ht => rw [map_add, add_div]; exact B.add_mem hz ht
  | smul r z _ hz => rw [map_smul_subfield g hk, mul_div_assoc]; exact B.mul_mem r.2 hz

theorem cast_mul_mem_cancel {n : ℕ} (hn : n ≠ 0) (h : (n : ℂ) * y ∈ B) : y ∈ B := by
  have h' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simpa only [mul_div_cancel_left₀ _ h'] using B.div_mem h (B.natCast_mem n)

end ExactResults.LiouvillianShift
