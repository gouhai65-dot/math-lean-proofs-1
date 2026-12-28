module
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.Normed.Module.Connected
public import ExactResults.EllipseRelations

/-! Quasi-periods on an actual Mathlib lattice. We prove independence of the
base point and of the chosen primitive. Existence of the primitive is separate. -/

@[expose] public section
namespace ExactResults.EllipseLattice
open ExactResults.EllipseRelations
noncomputable section
variable {L : PeriodPair} {Z W : ℂ → ℂ}

def IsPrimitive (L : PeriodPair) (Z : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z ∉ L.lattice → HasDerivAt Z (-L.weierstrassP z) z

theorem lattice_connected (L : PeriodPair) :
    IsPreconnected (L.lattice : Set ℂ)ᶜ := by
  refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
  exact countable_of_Lindelof_of_discrete (X := L.lattice)

private theorem diff_constant {f : ℂ → ℂ}
    (h : ∀ z, z ∉ L.lattice → HasDerivAt f 0 z)
    {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) : f z = f w := by
  apply L.isClosed_lattice.isOpen_compl.is_const_of_deriv_eq_zero (lattice_connected L)
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt) _ hz hw
  exact fun x hx => (h x hx).deriv

theorem primitive_difference (hZ : IsPrimitive L Z) (hW : IsPrimitive L W)
    {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    Z z - W z = Z w - W w := by
  refine diff_constant (L := L) (f := fun t => Z t - W t) ?_ hz hw
  intro t ht
  simpa only [sub_self] using! (hZ t ht).sub (hW t ht)

theorem shift_outside (l : L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    z + l.val ∉ L.lattice := by
  intro hm
  exact hz (by simpa using sub_mem hm l.property)

def increment (L : PeriodPair) (Z : ℂ → ℂ) (l : L.lattice) :=
  Z (L.ω₁ / 2 + l.val) - Z (L.ω₁ / 2)

theorem shift_primitive (hZ : IsPrimitive L Z) (l : L.lattice) :
    IsPrimitive L (fun t => Z (t + l.val)) := by
  intro t ht
  have h := (hZ _ (shift_outside l ht)).comp t ((hasDerivAt_id' t).add_const l.val)
  simpa only [Function.comp_def, mul_one, L.weierstrassP_add_coe] using h

theorem zeta_shift (hZ : IsPrimitive L Z) (l : L.lattice)
    {z : ℂ} (hz : z ∉ L.lattice) :
    Z (z + l.val) = Z z + increment L Z l := by
  have h := primitive_difference (shift_primitive hZ l) hZ hz L.ω₁_div_two_notMem_lattice
  exact (sub_eq_iff_eq_add'.mp h)

theorem increment_unique (hZ : IsPrimitive L Z) (hW : IsPrimitive L W) (l : L.lattice) :
    increment L Z l = increment L W l := by
  have h := primitive_difference hZ hW (shift_outside l L.ω₁_div_two_notMem_lattice)
    L.ω₁_div_two_notMem_lattice
  unfold increment
  linear_combination h

theorem increment_add (hZ : IsPrimitive L Z) (l m : L.lattice) :
    increment L Z (l + m) = increment L Z l + increment L Z m := by
  have h := zeta_shift hZ m (shift_outside l L.ω₁_div_two_notMem_lattice)
  unfold increment at *
  rw [Submodule.coe_add, ← add_assoc, h]
  ring

theorem increment_half (hZ : IsPrimitive L Z) (ho : Function.Odd Z)
    (l : L.lattice) (hh : l.val / 2 ∉ L.lattice) :
    increment L Z l = 2 * Z (l.val / 2) := by
  have hn : -(l.val / 2) ∉ L.lattice := by
    intro h
    exact hh (by simpa using neg_mem h)
  have h := zeta_shift hZ l hn
  rw [ho, show -(l.val / 2) + l.val = l.val / 2 by ring] at h
  linear_combination -h

theorem wp_legendre_equation (L : PeriodPair) (m z : ℂ)
    (h₂ : L.g₂ = 4/3*(1-m+m^2))
    (h₃ : L.g₃ = 4/27*(2-m)*(1-2*m)*(1+m)) (hz : z ∉ L.lattice) :
    let x := L.weierstrassP z + (1+m)/3
    (L.derivWeierstrassP z/2)^2 = x*(x-1)*(x-m) := by
  dsimp only
  rw [div_pow,L.derivWeierstrassP_sq z hz,h₂,h₃]
  ring

end
end ExactResults.EllipseLattice
