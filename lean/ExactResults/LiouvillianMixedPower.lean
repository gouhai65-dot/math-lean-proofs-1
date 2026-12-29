module

public import ExactResults.LiouvillianShift

/-!
# Removing a maximal power from a finite relation

For the additive step the coefficient immediately below the removed term
detects a translation outside the base. At degree zero the ratio of two
distinct characters detects the obstruction.
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianMixedPower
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
open ExactResults.LiouvillianShift
open ExactResults.LiouvillianTangent
open ExactResults.LiouvillianTangentAnalytic
open ExactResults.LiouvillianTangentFields
open ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianTensorDomain
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTrace
open ExactResults.LiouvillianTransfer

open Set Submodule

variable {B F K : CField} {x y z : ℂ} {ι : Type} {u v w : ι → ℂ} {i : ι} {s : Set (ι × ℕ)}

theorem map_mixedPower (g : ℂ →ₗ[K] ℂ) (hv : ∀ i, v i ∈ K) (hu : ∀ i, u i = v i * w i)
    (x : ℂ) (p : ι × ℕ) :
    g (mixedPower x u p) = v p.1 * g (x ^ p.2 * w p.1) := by
  unfold mixedPower
  rw [hu, mul_left_comm, map_mul_mem g (hv _)]

theorem mixedPower_positive (hd : LiftDual B F K) (hk : B ≤ K)
    (hz : z ∈ F) (hy : y ∈ K) (hn : y ∉ B) (hx : x = z + y)
    (hw : ∀ i, w i ∈ F) (hv : ∀ i, v i ∈ K) (hne : v i ≠ 0) (hu : ∀ i, u i = v i * w i)
    (hl : LowerPowers s) (hs : LinearIndepOn B (mixedPower z w) s)
    {n : ℕ} (hi : (i,n) ∈ s) (hi' : (i,n+1) ∉ s) :
    mixedPower x u (i,n+1) ∉ span B (mixedPower x u '' s) := by
  subst x
  obtain ⟨g, hg, h1, h0⟩ := lift_coordinate hd (mixedPower_mem hz hw) hs hi
  have he (p : ι × ℕ) (hp : p ∈ s) (j : ℕ) (hj : j < p.2) : g (z ^ j * w p.1) = 0 := by
    refine h0 (p.1, j) (hl p hp j hj.le) ?_
    intro h
    obtain ⟨e, rfl⟩ := Prod.mk.inj h
    apply hi'
    rw [← e]
    exact hl p hp _ hj
  have hratio (p : ι × ℕ) (hp : p ∈ s) : g (mixedPower (z + y) u p) / v i ∈ B := by
    rw [map_mixedPower g hv hu, map_shift_top g hy _ (he _ hp)]
    change v p.1 * g (mixedPower z w p) / v i ∈ B
    by_cases hpi : p = (i, n)
    · subst p
      rw [h1, mul_one, div_self hne]
      exact B.one_mem
    · rw [h0 p hp hpi, mul_zero, zero_div]
      exact B.zero_mem
  intro h
  have hm := map_span_ratio g hk hratio h
  rw [map_mixedPower g hv hu] at hm
  change v i * g ((z + y) ^ (n+1) * w i) / v i ∈ B at hm
  have he' : ∀ j < n, g (z ^ j * w i) = 0 := he _ hi
  change g (z ^ n * w i) = 1 at h1
  rw [mul_div_cancel_left₀ _ hne, map_shift_next g hy n he', h1, mul_one] at hm
  have hand : g (z ^ (n+1) * w i) ∈ B := hg _ (mixedPower_mem hz hw (i,n+1))
  apply hn
  apply cast_mul_mem_cancel (Nat.succ_ne_zero n)
  simpa only [add_sub_cancel_left] using B.sub_mem hm hand

theorem mixedPower_zero (hd : LiftDual B F K) (hk : B ≤ K)
    (hz : z ∈ F) (hw : ∀ i, w i ∈ F) (hv : ∀ i, v i ∈ K)
    (hs : LinearIndepOn B (mixedPower z w) s)
    (hu : ∀ i, u i = v i * w i) (hne : u i ≠ 0)
    (hr : ∀ j, j ≠ i → v j / v i ∉ B) (hi' : (i,0) ∉ s) (h0 : ∀ p ∈ s, p.2 = 0) :
    mixedPower x u (i,0) ∉ span B (mixedPower x u '' s) := by
  classical
  intro h
  obtain ⟨t, ht, c, hc⟩ := (mem_span_image_iff_exists_fun B).mp h
  have hex : ∃ j, c j ≠ 0 := by
    by_contra! hno
    exact hne (by simpa [hno, mixedPower] using hc.symm)
  obtain ⟨j, hj⟩ := hex
  have hj' : j.val.1 ≠ i := by
    intro heq
    have hh : j.val = (i,0) := Prod.ext heq (h0 _ (ht j.2))
    exact hi' (hh ▸ ht j.2)
  obtain ⟨g, hg, h1, hzero⟩ := lift_coordinate hd (mixedPower_mem hz hw) hs (ht j.2)
  have hmap (p : ι × ℕ) (hp : p.2 = 0) :
      g (mixedPower x u p) = v p.1 * g (mixedPower z w p) := by
    rw [map_mixedPower g hv hu]
    simp only [mixedPower, hp, pow_zero]
  have hh := congrArg g hc
  rw [map_sum, Finset.sum_eq_single j, map_smul_subfield g hk, hmap _ (h0 _ (ht j.2)),
    h1, mul_one, hmap _ rfl] at hh
  · have ht' : g (mixedPower z w (i,0)) ∈ B := hg _ (mixedPower_mem hz hw _)
    have hii : v i ≠ 0 := left_ne_zero_of_mul (hu i ▸ hne)
    have hc' : (c j : ℂ) ≠ 0 := fun h ↦ hj (Subtype.ext h)
    have hq : v j.val.1 / v i = g (mixedPower z w (i,0)) / (c j : ℂ) := by
      rw [div_eq_div_iff hii hc', mul_comm, mul_comm _ (v i)]
      exact hh
    apply hr _ hj'
    rw [hq]
    exact B.div_mem ht' (c j).property
  · intro k _ hkj
    rw [map_smul_subfield g hk, hmap _ (h0 _ (ht k.2)), hzero _ (ht k.2)
      (fun he ↦ hkj (Subtype.ext he)), mul_zero, mul_zero]
  · simp

end ExactResults.LiouvillianMixedPower
