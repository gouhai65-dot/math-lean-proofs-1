module

public import ExactResults.LiouvillianTower
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Descent of coefficients and the universal property of the field -/

public section
noncomputable section
namespace ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianTower

open Set MvPolynomial

variable {S T : Set ℂ} {K F : CField} {ι : Type*} {x : ι → ℂ}

theorem closed_iff_isAlgClosed (K : CField) : Closed K ↔ IsAlgClosed K := by
  rw [← IsAlgClosed.algebraicClosure_eq_bot_iff K ℂ]
  constructor
  · intro h
    apply le_bot_iff.mp
    intro x hx
    exact IntermediateField.mem_bot.mpr ⟨⟨x, h (mem_algebraicClosure_iff.mp hx)⟩, rfl⟩
  · intro h x hx
    have hx' := mem_algebraicClosure_iff.mpr hx
    rw [h] at hx'
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hx'
    exact a.property

/-- For any directed cover with the indicated coefficient property, lift
independence from the covering fields. The index set need not be finite. -/
theorem independent_of_cover (P : CField → Prop)
    (cover : ∀ t : Set ℂ, t.Finite → t ⊆ F → ∃ K, P K ∧ K ≤ F ∧ t ⊆ K)
    (hi : ∀ K, P K → AlgebraicIndependent K x) : AlgebraicIndependent F x := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  obtain ⟨K, hK, hKF, hsub⟩ := cover (Subtype.val '' (p.coeffs : Set F))
    (p.coeffs.finite_toSet.image _) (by rintro _ ⟨a, -, rfl⟩; exact a.property)
  let : Algebra K F := (IntermediateField.inclusion hKF).toAlgebra
  have : IsScalarTower K F ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨q, hq⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K F) (x := p)).mpr
    (fun c hc ↦ ⟨⟨c.1, hsub ⟨c, hc, rfl⟩⟩, Subtype.ext rfl⟩)
  have he : aeval x q = 0 := by rw [← aeval_map_algebraMap F x q, hq, hp]
  rw [← hq, (hi K hK).eq_zero_of_aeval_eq_zero _ he, map_zero]

theorem independent_of_towers (hi : ∀ K, Reach S K → AlgebraicIndependent K x) :
    AlgebraicIndependent (liouvillianClosure S) x := by
  apply independent_of_cover (Reach S) _ hi
  intro t ht hs
  obtain ⟨K, hK, hsub⟩ := finite_tower_cover ht hs
  exact ⟨K, hK, reach_le hK, hsub⟩

theorem closed_closure (S : Set ℂ) : Closed (liouvillianClosure S) := by
  intro x h
  by_contra hn
  apply (algebraicIndependent_iff_transcendental.mp
    (independent_of_towers (S := S) (x := ![x]) ?_)) h
  intro K hK
  exact algebraicIndependent_iff_transcendental.mpr fun hx ↦ hn (reach_le hK (reach_closed hK hx))

theorem algClosed_closure (S : Set ℂ) : IsAlgClosed (liouvillianClosure S) :=
  (closed_iff_isAlgClosed _).mp (closed_closure S)

theorem closure_mono (hs : S ⊆ T) : liouvillianClosure S ≤ liouvillianClosure T :=
  closure_minimal (closed_closure _) (expLogClosed_closure _) (hs.trans (seed_le _))

/-- Thus the definition via a union is exactly the minimal-field definition. -/
theorem closure_eq_sInf (S : Set ℂ) : liouvillianClosure S =
    sInf {K : CField | S ⊆ K ∧ IsAlgClosed K ∧ ExpLogClosed K} := by
  apply le_antisymm
  · apply le_sInf
    rintro K ⟨hs, hc, he⟩
    exact closure_minimal ((closed_iff_isAlgClosed _).mpr hc) he hs
  · exact sInf_le (s := {K : CField | S ⊆ K ∧ IsAlgClosed K ∧ ExpLogClosed K})
      ⟨seed_le _, algClosed_closure _, expLogClosed_closure _⟩

theorem qbar_le_L : Qbar ≤ L := qbar_le (closed_closure ∅)

theorem finite_L_cover (h : T.Finite) (ht : T ⊆ L) :
    ∃ K, Tower Qbar K ∧ T ⊆ K := by
  obtain ⟨K, ⟨s, hs, _, hK⟩, ht⟩ := finite_tower_cover h ht
  have he : hull Qbar s = Qbar := le_antisymm
    (hull_le closed_Qbar le_rfl (hs.trans (empty_subset _))) (base_le_hull ..)
  rw [he] at hK
  exact ⟨K, hK, ht⟩

end ExactResults.LiouvillianFiniteSupport
