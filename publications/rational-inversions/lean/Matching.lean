import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/- The field argument must supply the transition hypotheses. This file treats
   them as inputs. It checks the counting conclusion and the sign obstruction. -/
namespace InversionMatching

theorem match_of_first_loss {m s : ℕ}
    (known : Fin (s + 1) → Fin m → Prop) (allowed : Fin s → Fin m → Prop)
    (initial : ∀ z, ¬ known 0 z) (final_state : ∀ z, known (Fin.last s) z)
    (compatible : ∀ j z, ¬ known (Fin.castSucc j) z → known (Fin.succ j) z → allowed j z)
    (single : ∀ j x y, ¬ known (Fin.castSucc j) x → known (Fin.succ j) x →
      ¬ known (Fin.castSucc j) y → known (Fin.succ j) y → x = y) :
    ∃ f : Fin m → Fin s, Function.Injective f ∧ ∀ z, allowed (f z) z := by
  classical
  have hit (z : Fin m) : ∃ j : Fin s, ¬ known j.castSucc z ∧ known j.succ z := by
    by_contra h
    have absent : ∀ i : Fin (s + 1), ¬ known i z := by
      intro i
      induction i using Fin.induction with
      | zero => exact initial z
      | succ i ih => exact fun hz => h ⟨i, ih, hz⟩
    exact absent (Fin.last s) (final_state z)
  choose f hf using hit
  refine ⟨f, ?_, fun z => compatible _ _ (hf z).1 (hf z).2⟩
  intro x y he
  have hx := hf x
  rw [he] at hx
  exact single (f y) x y hx.1 hx.2 (hf y).1 (hf y).2

theorem cardinal_bound {m s : ℕ} {ok : Fin s → Fin m → Prop}
    (matching : ∃ f : Fin m → Fin s, Function.Injective f ∧ ∀ z, ok (f z) z) : m ≤ s := by
  obtain ⟨f,hf,_⟩ := matching
  simpa using Fintype.card_le_of_injective f hf

/-- Clearing the dilation denominator cannot make both a zero and a pole
    have nonnegative orders. -/
theorem mixed_orders {d n p q a b : ℤ} (hd : 0 < d) (hn : n ≠ 0) (hp : 0 < p) (hq : q < 0)
    (ha : d * a = n * p) (hb : d * b = n * q) : ¬ (0 ≤ a ∧ 0 ≤ b) := by
  rintro ⟨h1,h2⟩
  rcases lt_or_gt_of_ne hn with h | h
  · exact (not_lt_of_ge (mul_nonneg hd.le h1)) (ha.symm ▸ mul_neg_of_neg_of_pos h hp)
  · exact (not_lt_of_ge (mul_nonneg hd.le h2)) (hb.symm ▸ mul_neg_of_pos_of_neg h hq)

end InversionMatching

#print axioms InversionMatching.match_of_first_loss
#print axioms InversionMatching.cardinal_bound
#print axioms InversionMatching.mixed_orders
