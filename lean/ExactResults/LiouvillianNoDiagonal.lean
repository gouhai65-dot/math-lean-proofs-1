module

public import ExactResults.LiouvillianTriangle

/-!
# Excluding a diagonal over a saturated base

Choose a complement in just one of the three subspaces. No choice of
compatible bases in the other two is necessary. A nonzero complement of
rank n would give n + 1 independent elements in an extension of rank n.
-/

public section
noncomputable section
namespace ExactResults.LiouvillianNoDiagonal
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
open ExactResults.LiouvillianTriangle

open Algebra Set Submodule Cardinal

variable {B U P Q R V : Directions} {ι : Type} {x y z : ι → ℂ}

theorem rational_complement (hb : B ≤ R) (hn : ¬ R ≤ B) :
    ∃ V : Directions, V ≤ R ∧ V ≠ ⊥ ∧ Disjoint V B ∧ B ⊔ V = R := by
  obtain ⟨W, hw⟩ := Submodule.exists_isCompl B
  have he : B ⊔ (W ⊓ R) = R := by
    rw [← sup_inf_assoc_of_le W hb, hw.sup_eq_top, top_inf_eq]
  refine ⟨W ⊓ R, inf_le_right, fun h ↦ hn ?_, hw.disjoint.symm.mono_left inf_le_left, he⟩
  rw [h, sup_bot_eq] at he
  exact he.ge

theorem weight_add [Fintype ι] (h : ∀ i, x i = z i + y i) (m : ι →₀ ℕ) :
    natWeight x m = natWeight z m + natWeight y m := by
  simp only [natWeight, h, smul_add, Finset.sum_add_distrib]

theorem projected_weights [Fintype ι] (h₁ : R ⊓ P = B) (h₂ : B ≤ P)
    (hvr : V ≤ R) (hd : Disjoint V B) (hv : ∀ i, x i ∈ V) (hx : LinearIndependent ℚ x)
    (hz : ∀ i, z i ∈ P) (he : ∀ i, x i = z i + y i)
    {m n : ι →₀ ℕ} (hn : n ≠ m) : natWeight y n - natWeight y m ∉ B := by
  intro h
  have hp : natWeight x n - natWeight x m ∈ P := by
    rw [weight_add he n, weight_add he m, add_sub_add_comm]
    exact P.add_mem (P.sub_mem (natWeight_mem hz _) (natWeight_mem hz _)) (h₂ h)
  have ht := V.sub_mem (natWeight_mem hv n) (natWeight_mem hv m)
  have heq : natWeight x n - natWeight x m ∈ V ⊓ B := ⟨ht, h₁.le ⟨hvr ht, hp⟩⟩
  rw [hd.eq_bot] at heq
  have ht' : natWeight x n - natWeight x m = 0 := by simpa using heq
  exact hn (natWeight_injective hx (sub_eq_zero.mp ht'))

theorem free_projected_words [Fintype ι] (hs : SaturatedIn B U) (hqu : Q ≤ U)
    (hy : ∀ i, y i ∈ Q)
    (h : ∀ m n : ι →₀ ℕ, n ≠ m → natWeight y n - natWeight y m ∉ B)
    (m n : ι →₀ ℕ) (hn : n ≠ m) :
    multiplicativeWord (Complex.exp ∘ y) n / multiplicativeWord (Complex.exp ∘ y) m ∉ graphOf B := by
  rw [← exp_natWeight, ← exp_natWeight, ← Complex.exp_sub]
  exact fun he ↦ h m n hn (hs _ (hqu (Q.sub_mem (natWeight_mem hy _) (natWeight_mem hy _))) (.inr he))

theorem no_extra_coordinate (hb : Balanced B) (hr : Balanced R) (hbr : B ≤ R)
    (hm : Module.rank ℚ R = Module.rank ℚ B + #ι)
    {u : Option ι → ℂ} (hu : ∀ i, u i ∈ graphOf R)
    (hi : AlgebraicIndependent (graphOf B) u) : False := by
  have h := abs_trdeg_mono (hull_le (graphOf_closed R) (graphOf_mono hbr)
    (range_subset_iff.mpr hu))
  rw [hull_trdeg, trdeg_generated hi, mk_option, ← add_assoc, hb.2, ← hm, hr.2, add_comm] at h
  have hh : (1 : Cardinal) ≤ 0 :=
    (add_le_add_iff_of_lt_aleph0 hr.1).mp (by rwa [zero_add])
  exact one_ne_zero (le_bot_iff.mp hh)

theorem graph_lift_dual (sc : SC) (hp : Balanced P) (hq : Balanced Q) (h : P ⊓ Q = B) :
    LiftDual (graphOf B) (graphOf P) (graphOf Q) := by
  subst B
  exact liftDual_of_disjoint _ _ (balanced_fields_disjoint sc hp hq)

theorem no_diagonal (sc : SC) (hb : Balanced B) (hp : Balanced P) (hq : Balanced Q)
    (hr : Balanced R) (hs : SaturatedIn B U) (hqu : Q ≤ U)
    (hpq : P ⊓ Q = B) (hpr : P ⊓ R = B) (hqr : Q ⊓ R = B)
    (hle : R ≤ P ⊔ Q) : R ≤ B := by
  by_contra hn
  have hbr : B ≤ R := hpr.ge.trans inf_le_right
  have hbp : B ≤ P := hpq.ge.trans inf_le_left
  obtain ⟨V, hvr, hnV, hd, hsum⟩ := rational_complement hbr hn
  obtain ⟨κ, a, hi, hsp, he⟩ := directions_basis V
  have : Finite κ := mk_lt_aleph0_iff.mp (he.trans_lt ((Submodule.rank_mono hvr).trans_lt hr.1))
  let := Fintype.ofFinite κ
  have ha : ∀ i, a i ∈ V := by
    intro i
    rw [← hsp]
    exact subset_span (mem_range_self _)
  have hne : Nonempty κ := by
    by_contra! h
    exact hnV (by rw [← hsp, Set.range_eq_empty, Submodule.span_empty])
  obtain ⟨j⟩ := hne
  have hex (i : κ) : ∃ c ∈ P, ∃ b ∈ Q, a i = c + b := by
    obtain ⟨c, hc, b, hb', hh⟩ := Submodule.mem_sup.mp (hle (hvr (ha i)))
    exact ⟨c, hc, b, hb', hh.symm⟩
  choose c hc b hq' hadd using hex
  have h₁ : R ⊓ P = B := by rw [inf_comm, hpr]
  have h₂ : R ⊓ Q = B := by rw [inf_comm, hqr]
  have hb' : b j ∉ graphOf B := by
    intro h
    have hh' : a j ∈ P := by
      rw [hadd]
      exact P.add_mem (hc j) (hbp (hs _ (hqu (hq' j)) (.inl h)))
    have hh : a j ∈ V ⊓ B := ⟨ha j, h₁.le ⟨hvr (ha j), hh'⟩⟩
    rw [hd.eq_bot] at hh
    exact hi.ne_zero j (by simpa using hh)
  have hword := free_projected_words hs hqu hq'
    (fun _ _ ↦ projected_weights h₁ hbp hvr hd ha hi hc hadd)
  have ha' (i : κ) := graphOf_pair (hvr (ha i))
  have hthree := free_triangle (graph_lift_dual sc hp hq hpq) (graph_lift_dual sc hr hq h₂)
    (graphOf_mono (hpq.ge.trans inf_le_right)) (ha' j).1 (graphOf_pair (hc j)).1
    (graphOf_pair (hq' j)).1 hb' (hadd j) (u := Complex.exp ∘ a) (w := Complex.exp ∘ c)
    (fun i ↦ (ha' i).2) (fun i ↦ (graphOf_pair (hc i)).2)
    (fun i ↦ (graphOf_pair (hq' i)).2)
    (fun i ↦ by simp only [Function.comp_apply, hadd, Complex.exp_add]; rw [mul_comm])
    (fun i ↦ Complex.exp_ne_zero _) hword
  have hdim := Submodule.rank_sup_add_rank_inf_eq B V
  rw [hsum, hd.symm.eq_bot, rank_bot, add_zero, ← he] at hdim
  apply no_extra_coordinate hb hr hbr hdim _ hthree
  rintro (_|i)
  · exact (ha' j).1
  · exact (ha' i).2

end ExactResults.LiouvillianNoDiagonal
