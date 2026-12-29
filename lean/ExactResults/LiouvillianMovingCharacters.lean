module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A fibre of the character tests

A primitive integer column d and a positive common multiplier k are given.
First solve all equations X^(k dᵢ) = bᵢ simultaneously, including negative
and zero rows. The compatibility condition uses d rather than k d.
Then count the solutions in the nonzero complex numbers.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianMovingCharacters

open Finset

variable {ι G : Type} [CommGroup G]

theorem character_zpow_of_sum (s : Finset ι) (d : ι → ℤ) (x : G) :
    (∏ i ∈ s, x ^ d i) = x ^ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha h => rw [prod_insert ha, sum_insert ha, h, zpow_add]

def characterCompatible (d : ι → ℤ) (b : ι → G) : Prop :=
  ∀ i j, (b i) ^ d j = (b j) ^ d i

theorem characterCompatible_of_solution {d : ι → ℤ} {b : ι → G} {x : G}
    (h : ∀ i, x ^ d i = b i) : characterCompatible d b := by
  intro i j
  rw [← h, ← h, ← zpow_mul, ← zpow_mul, mul_comm]

variable [Fintype ι]

theorem characterCompatible_iff {d t : ι → ℤ} (ht : ∑ i, d i * t i = 1)
    {b : ι → G} :
    characterCompatible d b ↔ ∀ i, (∏ j, b j ^ t j) ^ d i = b i := by
  refine ⟨fun h i => ?_, characterCompatible_of_solution⟩
  rw [← prod_zpow]
  calc
    _ = ∏ j, b i ^ (d j * t j) := by
      apply prod_congr rfl
      intro j _
      rw [← zpow_mul, mul_comm, zpow_mul, h j i, zpow_mul]
    _ = b i := by rw [character_zpow_of_sum univ (fun j => d j * t j), ht, zpow_one]

theorem characterSystem_iff {d t : ι → ℤ} (ht : ∑ i, d i * t i = 1)
    (k : ℕ) (b : ι → G) (x : G) :
    (∀ i, x ^ ((k : ℤ) * d i) = b i) ↔
      characterCompatible d b ∧ x ^ k = ∏ j, b j ^ t j := by
  simp only [zpow_mul, zpow_natCast]
  constructor
  · intro h
    refine ⟨characterCompatible_of_solution h, ?_⟩
    symm
    calc
      _ = ∏ j, (x ^ k) ^ (d j * t j) := by
        apply prod_congr rfl
        intro j _
        rw [← h j, zpow_mul]
      _ = x ^ k := by rw [character_zpow_of_sum univ (fun j => d j * t j), ht, zpow_one]
  · rintro ⟨hb, hx⟩ i
    rw [hx, (characterCompatible_iff ht).mp hb i]

theorem complex_unit_power_card (k : ℕ) (hk : 0 < k) (b : ℂˣ) :
    Nat.card {x : ℂˣ // x ^ k = b} = k := by
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (b : ℂ) hk
  have hnz : z ≠ 0 := by
    intro he
    apply b.ne_zero
    rw [← hz, he, zero_pow hk.ne']
  let w := Units.mk0 z hnz
  have hw : w ^ k = b := Units.ext (by simpa [w] using hz)
  have hmem : ∀ x : ℂˣ, x ^ k = b ↔ (Equiv.mulRight w⁻¹ x) ∈ rootsOfUnity k ℂ := by
    intro x
    change _ ↔ x * w⁻¹ ∈ rootsOfUnity k ℂ
    rw [mem_rootsOfUnity, mul_pow, inv_pow, hw, mul_inv_eq_one]
  exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulRight w⁻¹) hmem)).trans
    (Complex.card_rootsOfUnity k)

theorem characterSystem_card {d t : ι → ℤ} (ht : ∑ i, d i * t i = 1)
    (k : ℕ) (hk : 0 < k) (b : ι → ℂˣ) [Decidable (characterCompatible d b)] :
    Nat.card {x : ℂˣ // ∀ i, x ^ ((k : ℤ) * d i) = b i} =
      if characterCompatible d b then k else 0 := by
  by_cases h : characterCompatible d b
  · simp only [h, ↓reduceIte]
    let h' : ∀ x : ℂˣ, (∀ i, x ^ ((k : ℤ) * d i) = b i) ↔
        Equiv.refl ℂˣ x ^ k = ∏ j, b j ^ t j := fun x => by
      simpa [h] using characterSystem_iff ht k b x
    exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl ℂˣ) h')).trans
      (complex_unit_power_card k hk _)
  · simp only [h, ↓reduceIte]
    have he : IsEmpty {x : ℂˣ // ∀ i, x ^ ((k : ℤ) * d i) = b i} :=
      ⟨fun x => h ((characterSystem_iff ht k b x.val).mp x.property).1⟩
    simp

end ExactResults.LiouvillianMovingCharacters
