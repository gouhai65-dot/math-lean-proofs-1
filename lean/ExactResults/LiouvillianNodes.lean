module

public import ExactResults.LiouvillianLeast

/-!
# Compact fields and their join-irreducibles
-/

@[expose] public section
noncomputable section
namespace ExactResults.LiouvillianNodes
open ExactResults.LiouvillianAmalgam
open ExactResults.LiouvillianApplications
open ExactResults.LiouvillianBasic
open ExactResults.LiouvillianBatchRank
open ExactResults.LiouvillianBlock
open ExactResults.LiouvillianBlockProjection
open ExactResults.LiouvillianCharacter
open ExactResults.LiouvillianClosure
open ExactResults.LiouvillianCovered
open ExactResults.LiouvillianDiamond
open ExactResults.LiouvillianDirections
open ExactResults.LiouvillianDisjoint
open ExactResults.LiouvillianDisjointBase
open ExactResults.LiouvillianDomains
open ExactResults.LiouvillianEndpoint
open ExactResults.LiouvillianFieldRank
open ExactResults.LiouvillianFiniteSupport
open ExactResults.LiouvillianForbidden
open ExactResults.LiouvillianGraphField
open ExactResults.LiouvillianGraphJoin
open ExactResults.LiouvillianLeast
open ExactResults.LiouvillianLiftDual
open ExactResults.LiouvillianLogSpace
open ExactResults.LiouvillianMain
open ExactResults.LiouvillianMixedPower
open ExactResults.LiouvillianNoDiagonal
open ExactResults.LiouvillianProjectTower
open ExactResults.LiouvillianProjection
open ExactResults.LiouvillianRational
open ExactResults.LiouvillianRelations
open ExactResults.LiouvillianRoundField
open ExactResults.LiouvillianSchedule
open ExactResults.LiouvillianScheduleField
open ExactResults.LiouvillianShift
open ExactResults.LiouvillianTangent
open ExactResults.LiouvillianTangentAnalytic
open ExactResults.LiouvillianTangentFields
open ExactResults.LiouvillianTangentRoots
open ExactResults.LiouvillianTensorDomain
open ExactResults.LiouvillianThreshold
open ExactResults.LiouvillianTower
open ExactResults.LiouvillianTrace
open ExactResults.LiouvillianTransfer
open ExactResults.LiouvillianTriangle

open Set

variable {sc : SC} {X Y Z : Domain sc} {s : Set (Domain sc)}

theorem principal_compact (hx : PrincipalDomain X) : IsCompactElement X := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro s hn hd h
  obtain ⟨T, ht⟩ := hn
  let p := fun W ↦ ∃ Y ∈ s, W = X ⊓ Y
  obtain ⟨W, hw, ⟨Y, hy, he⟩, hm⟩ := principal_maximum hx p
    ⟨_, inf_le_left, T, ht, rfl⟩
  have hb : X ⊓ sSup s ≤ W := by
    apply domain_frame
    intro A ha
    obtain ⟨B, hb, hY, hA⟩ := hd Y hy A ha
    exact (inf_le_inf_left X hA).trans (hm _ inf_le_left ⟨B, hb, rfl⟩
      (he.le.trans (inf_le_inf_left X hY)))
  exact ⟨Y, hy, (le_inf le_rfl h).trans (hb.trans (he.le.trans inf_le_right))⟩

theorem principal_bot (sc : SC) : PrincipalDomain (⊥ : Domain sc) :=
  ⟨⊥, balanced_bot, graphClosure_bot.symm⟩

theorem domain_compact_iff (X : Domain sc) : IsCompactElement X ↔ PrincipalDomain X := by
  refine ⟨fun hx ↦ ?_, principal_compact⟩
  let s := {Y | PrincipalDomain Y ∧ Y ≤ X}
  have hn : s.Nonempty := ⟨⊥, principal_bot sc, bot_le⟩
  have hd : DirectedOn (· ≤ ·) s := by
    intro A ha B hb
    exact ⟨A ⊔ B, ⟨principal_join ha.1 hb.1, sup_le ha.2 hb.2⟩, le_sup_left, le_sup_right⟩
  have h : X ≤ sSup s := by
    by_contra hm
    obtain ⟨W, hw, hle, hn⟩ := principal_separate hm
    exact hn (le_sSup (show W ∈ s from ⟨hw, hle⟩))
  obtain ⟨W, hw, hle⟩ := (isCompactElement_iff_le_of_directed_sSup_le X).mp hx s hn hd h
  exact principal_below hw.1 hle

def IsNode (X : Domain sc) : Prop :=
  PrincipalDomain X ∧ ∃ Y, Y < X ∧ ∀ Z, Z < X → Z ≤ Y

abbrev Node (sc : SC) := {X : Domain sc // IsNode X}

theorem node_prime (hx : IsNode X) (h : X ≤ sSup s) : ∃ Y ∈ s, X ≤ Y := by
  by_contra hn
  obtain ⟨Y, hy, hm⟩ := hx.2
  apply hy.not_ge
  apply (le_inf (le_refl X) h).trans
  apply domain_frame
  intro Z hz
  exact hm _ (lt_of_le_not_ge inf_le_left (fun hl ↦ hn ⟨Z, hz, hl.trans inf_le_right⟩))

theorem node_binary (hx : IsNode X) (h : X ≤ Y ⊔ Z) : X ≤ Y ∨ X ≤ Z := by
  rw [← sSup_pair] at h
  obtain ⟨W, hw, hle⟩ := node_prime hx h
  rcases mem_insert_iff.mp hw with rfl | h'
  · exact .inl hle
  · rw [mem_singleton_iff.mp h'] at hle
    exact .inr hle

theorem domain_split (hx : PrincipalDomain X) (hn : X ≠ ⊥) (hi : ¬IsNode X) :
    ∃ Y Z, Y < X ∧ Z < X ∧ X = Y ⊔ Z := by
  obtain ⟨Y, _, hy, hm⟩ := principal_maximum hx (fun W ↦ W < X)
    ⟨⊥, bot_le, bot_lt_iff_ne_bot.mpr hn⟩
  have he : ∃ Z, Z < X ∧ ¬ Z ≤ Y := by
    by_contra h
    exact hi ⟨hx, Y, hy, fun Z hz ↦ Classical.byContradiction (fun hn ↦ h ⟨Z, hz, hn⟩)⟩
  obtain ⟨Z, hz, hZ⟩ := he
  refine ⟨Y, Z, hy, hz, ?_⟩
  have hk := sup_le hy.le hz.le
  exact hk.eq_or_lt.elim Eq.symm (fun hl ↦ (hZ (le_sup_right.trans
    (hm _ hk hl le_sup_left))).elim)

theorem node_irreducible (X : Domain sc) :
    IsNode X ↔ IsCompactElement X ∧ X ≠ ⊥ ∧ ∀ A B, X = A ⊔ B → X = A ∨ X = B := by
  rw [domain_compact_iff]
  constructor
  · intro hx
    obtain ⟨Y, hy, _⟩ := hx.2
    refine ⟨hx.1, fun he ↦ hy.not_ge (he.le.trans bot_le), fun A B h ↦ ?_⟩
    exact (node_binary hx h.le).imp
      (fun hl ↦ le_antisymm hl (le_sup_left.trans h.ge))
      (fun hl ↦ le_antisymm hl (le_sup_right.trans h.ge))
  · rintro ⟨hx, hn, h⟩
    by_contra hi
    obtain ⟨A, B, ha, hb, he⟩ := domain_split hx hn hi
    exact (h A B he).elim (fun he ↦ ha.ne he.symm) (fun he ↦ hb.ne he.symm)

theorem node_separates (h : ¬ X ≤ Y) : ∃ j : Node sc, j.val ≤ X ∧ ¬ j.val ≤ Y := by
  classical
  let p := fun n ↦ ∃ W, PrincipalDomain W ∧ W ≤ X ∧ ¬ W ≤ Y ∧ supportDim W = n
  have hp : ∃ n, p n := by
    obtain ⟨W, hw, hle, hn⟩ := principal_separate h
    exact ⟨_, W, hw, hle, hn, rfl⟩
  obtain ⟨W, hw, hle, hn, he⟩ := Nat.find_spec hp
  have hsm : ∀ Z, Z < W → Z ≤ Y := by
    intro Z hz
    by_contra h'
    have hb := Nat.find_min' hp (show p (supportDim Z) from
      ⟨Z, principal_below hw hz.le, hz.le.trans hle, h', rfl⟩)
    exact (supportDim_strict hw hz).not_ge (he.le.trans hb)
  have hi : IsNode W := by
    by_contra h'
    obtain ⟨A, B, ha, hb, heq⟩ := domain_split hw
      (fun heq ↦ hn (heq.le.trans bot_le)) h'
    exact hn (heq.le.trans (sup_le (hsm _ ha) (hsm _ hb)))
  exact ⟨⟨W, hi⟩, hle, hn⟩

end ExactResults.LiouvillianNodes
