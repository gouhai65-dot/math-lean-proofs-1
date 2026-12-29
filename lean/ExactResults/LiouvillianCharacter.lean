module

public import ExactResults.LiouvillianMixedPower

/-!
# One translated additive coordinate and a family of characters

Every finite relation is contained in a finite set of powers closed under
decreasing the degree. Removing a maximal power preserves this condition.
At each step both sides of a translation are proved independent together.
-/

public section
noncomputable section
namespace ExactResults.LiouvillianCharacter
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

variable {B F H K : CField} {x y z : ℂ} {ι : Type} {u v w : ι → ℂ}

theorem lower_erase {s : Set (ι × ℕ)} (hl : LowerPowers s) {p : ι × ℕ}
    (hm : ∀ q ∈ s, q.2 ≤ p.2) : LowerPowers (s \ {p}) := by
  intro q hq n hn
  refine ⟨hl q hq.1 n hn, ?_⟩
  intro h
  have h' : (q.1, n) = p := h
  have he : q.2 ≤ n := by simpa only [← h'] using hm q hq.1
  have hq' : q = (q.1, n) := Prod.ext rfl (le_antisymm he hn)
  exact hq.2 (hq'.trans h')

theorem mixedPower_insert
    (hd : LiftDual B H K) (hk : B ≤ K)
    (hz : z ∈ H) (hy : y ∈ K) (hn : y ∉ B) (hx : x = z + y)
    (hw : ∀ i, w i ∈ H) (hv : ∀ i, v i ∈ K) (hu : ∀ i, u i = v i * w i)
    (hne : ∀ i, u i ≠ 0) (hr : ∀ i j, j ≠ i → v j / v i ∉ B)
    {s : Set (ι × ℕ)} (hl : LowerPowers s) {p : ι × ℕ} (hp : p ∈ s)
    (hm : ∀ q ∈ s, q.2 ≤ p.2)
    (hs : LinearIndepOn B (mixedPower z w) (s \ {p}))
    (ht : LinearIndepOn B (mixedPower x u) (s \ {p})) :
    LinearIndepOn B (mixedPower x u) s := by
  have hi : p ∉ s \ {p} := fun hh ↦ hh.2 rfl
  have hmem : mixedPower x u p ∉ Submodule.span B (mixedPower x u '' (s \ {p})) := by
    obtain ⟨i, _|n⟩ := p
    · exact mixedPower_zero hd hk hz hw hv hs hu (hne i) (hr i) hi fun q hq ↦
        Nat.eq_zero_of_le_zero (hm q hq.1)
    · have hprev : (i,n) ∈ s \ {(i,n+1)} :=
        ⟨hl _ hp n (Nat.le_succ n), by simp⟩
      exact mixedPower_positive hd hk hz hy hn hx hw hv
        (left_ne_zero_of_mul (show v i * w i ≠ 0 from by rw [← hu]; exact hne i)) hu
        (lower_erase hl hm) hs hprev hi
  simpa only [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp] using ht.insert hmem

theorem mixedPower_pair (hd : LiftDual B H K) (hd' : LiftDual B F K) (hk : B ≤ K)
    (hx : x ∈ F) (hz : z ∈ H) (hy : y ∈ K) (hn : y ∉ B) (he : x = z + y)
    (hu : ∀ i, u i ∈ F) (hw : ∀ i, w i ∈ H) (hv : ∀ i, v i ∈ K)
    (hm : ∀ i, u i = v i * w i) (hne : ∀ i, u i ≠ 0)
    (hr : ∀ i j, j ≠ i → v j / v i ∉ B)
    (s : Finset (ι × ℕ)) (hl : LowerPowers (s : Set (ι × ℕ))) :
    LinearIndepOn B (mixedPower x u) s ∧ LinearIndepOn B (mixedPower z w) s := by
  classical
  have hn' (i : ι) : v i * w i ≠ 0 := by rw [← hm]; exact hne i
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; simp
    obtain ⟨p, hp, hmax⟩ := s.exists_max_image Prod.snd h
    have hlow : LowerPowers (↑(s.erase p) : Set (ι × ℕ)) := by
      rw [Finset.coe_erase]
      exact lower_erase hl hmax
    have h := ih _ (Finset.erase_ssubset hp) hlow
    rw [Finset.coe_erase] at h
    refine ⟨mixedPower_insert hd hk hz hy hn he hw hv hm hne hr hl hp hmax h.2 h.1,
      mixedPower_insert hd' hk hx (K.neg_mem hy) ?_ ?_ hu (fun i ↦ K.inv_mem (hv i))
        ?_ (fun i ↦ right_ne_zero_of_mul (hn' i)) ?_ hl hp hmax h.1 h.2⟩
    · exact fun hneg ↦ hn (by simpa only [neg_neg] using B.neg_mem hneg)
    · rw [he]; abel
    · intro i
      rw [hm, inv_mul_cancel_left₀ (left_ne_zero_of_mul (hn' i))]
    · intro i j hji
      rw [inv_div_inv]
      exact hr _ _ hji.symm

theorem mixedPower_independent (hd : LiftDual B H K) (hd' : LiftDual B F K) (hk : B ≤ K)
    (hx : x ∈ F) (hz : z ∈ H) (hy : y ∈ K) (hn : y ∉ B) (he : x = z + y)
    (hu : ∀ i, u i ∈ F) (hw : ∀ i, w i ∈ H) (hv : ∀ i, v i ∈ K)
    (hm : ∀ i, u i = v i * w i) (hne : ∀ i, u i ≠ 0)
    (hr : ∀ i j, j ≠ i → v j / v i ∉ B) :
    LinearIndependent B (mixedPower x u) := by
  classical
  apply linearIndependent_iff'.mpr
  intro t c hc
  let s := t.image Prod.fst ×ˢ Finset.range (t.sup Prod.snd + 1)
  have hl : LowerPowers (s : Set (ι × ℕ)) := by
    intro p hp j hj
    have h := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨h.1, Finset.mem_range.mpr
      (lt_of_le_of_lt hj (Finset.mem_range.mp h.2))⟩
  have hsub : (t : Set (ι × ℕ)) ⊆ s := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp))⟩
  have hi := (mixedPower_pair hd hd' hk hx hz hy hn he hu hw hv hm hne hr s hl).1
  exact linearIndepOn_iff'.mp hi t c hsub hc

end ExactResults.LiouvillianCharacter
