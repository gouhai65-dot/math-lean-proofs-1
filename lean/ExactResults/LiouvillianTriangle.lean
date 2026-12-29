module

public import ExactResults.LiouvillianCharacter

/-!
# A mixed additive and multiplicative triangle

If two fields are each linearly disjoint from a third over B, and one
graph point is the group translate of the other by a free point of that
third field, the first has more independent coordinates than a balanced
point could have. This argument does not use the numerical hypothesis.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianTriangle
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianCharacter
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
open ExactResults.LiouvillianMixedPower
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianShift
open ExactResults.LiouvillianTangent
open ExactResults.LiouvillianTangentAnalytic
open ExactResults.LiouvillianTangentFields
open ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianTensorDomain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTrace
open ExactResults.LiouvillianTransfer

open Set

variable {B F H K : CField} {ι : Type} {x y z : ℂ} {u v w : ι → ℂ}

def multiplicativeWord (u : ι → ℂ) (m : ι →₀ ℕ) : ℂ := m.prod fun i n ↦ u i ^ n

def withScalar (x : ℂ) (u : ι → ℂ) (i : Option ι) : ℂ := i.elim x u

theorem independent_of_words (h : LinearIndependent B
    (fun m : ι →₀ ℕ ↦ multiplicativeWord u m)) : AlgebraicIndependent B u := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  have he : ∑ m ∈ p.support, p.coeff m • multiplicativeWord u m = 0 := by
    conv_rhs => rw [← hp, MvPolynomial.as_sum p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.aeval_monomial]
    rfl
  have hc := linearIndependent_iff'.mp h p.support (fun m ↦ p.coeff m) he
  rcases p.support.eq_empty_or_nonempty with h|⟨m, hm⟩
  · rw [MvPolynomial.as_sum p, h, Finset.sum_empty]
  · exact ((MvPolynomial.mem_support_iff.mp hm) (hc m hm)).elim

theorem mixed_independent (h : LinearIndependent B (mixedPower x (multiplicativeWord u))) :
    AlgebraicIndependent B (withScalar x u) := by
  let e : (Option ι →₀ ℕ) ≃ (ι →₀ ℕ) × ℕ :=
    Finsupp.optionEquiv.trans (Equiv.prodComm ..)
  apply independent_of_words
  have he : (fun m : Option ι →₀ ℕ ↦ multiplicativeWord (withScalar x u) m) =
      mixedPower x (multiplicativeWord u) ∘ e := by
    funext m
    unfold multiplicativeWord
    rw [Finsupp.prod_option_index _ _ (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add ..)]
    rfl
  rw [he]
  exact h.comp e e.injective

theorem word_mem (hu : ∀ i, u i ∈ F) (m : ι →₀ ℕ) : multiplicativeWord u m ∈ F := by
  unfold multiplicativeWord Finsupp.prod
  exact prod_mem (fun i _ ↦ pow_mem (hu i) (m i))

theorem word_mul (hm : ∀ i, u i = v i * w i) (m : ι →₀ ℕ) :
    multiplicativeWord u m = multiplicativeWord v m * multiplicativeWord w m := by
  simp only [multiplicativeWord, Finsupp.prod, hm, mul_pow, Finset.prod_mul_distrib]

theorem word_ne_zero (hu : ∀ i, u i ≠ 0) (m : ι →₀ ℕ) : multiplicativeWord u m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (hu i))

/-- Only H and F individually need to be disjoint from K. -/
theorem free_triangle (hd : LiftDual B H K) (hd' : LiftDual B F K) (hk : B ≤ K)
    (hx : x ∈ F) (hz : z ∈ H) (hy : y ∈ K) (hn : y ∉ B) (he : x = z + y)
    (hu : ∀ i, u i ∈ F) (hw : ∀ i, w i ∈ H) (hv : ∀ i, v i ∈ K)
    (hm : ∀ i, u i = v i * w i) (hne : ∀ i, u i ≠ 0)
    (hr : ∀ m n : ι →₀ ℕ, n ≠ m → multiplicativeWord v n / multiplicativeWord v m ∉ B) :
    AlgebraicIndependent B (withScalar x u) :=
  mixed_independent (mixedPower_independent hd hd' hk hx hz hy hn he
    (word_mem hu) (word_mem hw) (word_mem hv) (word_mul hm) (word_ne_zero hne) hr)

def natWeight [Fintype ι] (u : ι → ℂ) (m : ι →₀ ℕ) := ∑ i, (m i : ℚ) • u i

theorem exp_natWeight [Fintype ι] (u : ι → ℂ) (m : ι →₀ ℕ) :
    Complex.exp (natWeight u m) = multiplicativeWord (Complex.exp ∘ u) m := by
  rw [natWeight, multiplicativeWord, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.cast_smul_eq_nsmul, Complex.exp_nsmul]
  rfl

theorem natWeight_mem [Fintype ι] {V : Directions} (hu : ∀ i, u i ∈ V)
    (m : ι →₀ ℕ) : natWeight u m ∈ V :=
  V.sum_mem fun i _ ↦ V.smul_mem _ (hu i)

theorem natWeight_injective [Fintype ι] (hu : LinearIndependent ℚ u) :
    Function.Injective (natWeight u) := by
  intro m n h
  have he : ∑ i, ((m i : ℚ) - (n i : ℚ)) • u i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  apply Finsupp.ext
  intro i
  have ht := sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hu) _ he i)
  exact_mod_cast ht

end ExactResults.LiouvillianTriangle
