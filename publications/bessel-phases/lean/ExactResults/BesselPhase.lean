module

public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Quadratic slopes in a lattice of phases

Clear the common denominator first. Only two limits are used. The arithmetic
result includes the case of a vanishing first asymptotic correction.
-/

@[expose] public section
noncomputable section
namespace ExactResults.BesselPhase
open Filter Topology

variable {S : Type*}

/-- An integer-valued net whose limit times π² is algebraic eventually vanishes. -/
theorem discrete_pi {f : Filter S} [f.NeBot] {u : S → ℤ} {b : ℝ}
    (hu : Tendsto (fun s ↦ (u s : ℝ)) f (𝓝 b))
    (hb : IsAlgebraic ℤ (b * Real.pi ^ 2)) : ∀ᶠ s in f, u s = 0 := by
  have hcl : IsClosed (Set.range (Int.cast : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isClosed_range
  obtain ⟨k, hk⟩ := hcl.mem_of_tendsto hu (Eventually.of_forall fun s ↦ ⟨u s, rfl⟩)
  have h0 : b = 0 := by
    by_contra h
    have ha : IsAlgebraic ℤ b := hk ▸ isAlgebraic_intCast k
    exact (Real.transcendental_pi.pow (by decide : 0 < 2))
      (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h) ha hb)
  rw [h0] at hu
  filter_upwards [Metric.tendsto_nhds.mp hu 1 one_pos] with s hs
  by_contra hn
  have hi : (1 : ℝ) ≤ |(u s : ℝ)| := by exact_mod_cast (Int.one_le_abs hn)
  exact hi.not_gt (by simpa [Real.dist_eq] using hs)

/-- The quadratic norm cannot vanish on an integer pair with nonzero
first coordinate when one root of the form is irrational. -/
theorem norm_nonzero {a b h k l : ℤ} {r : ℝ} (ha : a ≠ 0) (hh : h ≠ 0)
    (hr : Irrational r) (he : (h : ℝ) * r ^ 2 + k * r + l = 0) :
    h * b ^ 2 + k * a * b + l * a ^ 2 ≠ 0 := by
  intro hz
  have hq : (h : ℝ) * (b : ℝ) ^ 2 + k * a * b + l * (a : ℝ) ^ 2 = 0 := by
    exact_mod_cast hz
  have hp : ((b : ℝ) - r * a) * (h * b + (k + h * r) * a) = 0 := by
    linear_combination hq - (a : ℝ)^2 * he
  rcases mul_eq_zero.mp hp with hp | hp
  · apply hr.ne_rational b a
    exact (eq_div_iff (Int.cast_ne_zero.mpr ha)).mpr (sub_eq_zero.mp hp).symm
  · apply hr.ne_rational (-(h*b+k*a)) (h*a)
    rw [eq_div_iff (Int.cast_ne_zero.mpr (mul_ne_zero hh ha))]
    push_cast
    linear_combination hp

/-- Finiteness of the whole index type of hits at quadratic irrational
slope, assuming only the limiting linear and inverse-linear terms. -/
theorem quadratic_finite {a b : S → ℤ} {h k l : ℤ} {r c : ℝ}
    (ha : ∀ s, a s ≠ 0) (hh : h ≠ 0)
    (hr : Irrational r) (he : (h : ℝ) * r ^ 2 + k * r + l = 0)
    (hc : IsAlgebraic ℤ c)
    (hzero : Tendsto (fun s ↦ (b s : ℝ) - r * a s) cofinite (𝓝 0))
    (hfirst : Tendsto (fun s ↦ (a s : ℝ) * (b s - r * a s)) cofinite
      (𝓝 (c / Real.pi ^ 2))) : Finite S := by
  by_contra hinf
  let _ : Infinite S := ⟨hinf⟩
  let u : S → ℤ := fun s ↦ h * b s ^ 2 + k * a s * b s + l * a s ^ 2
  let d : ℝ := 2 * h * r + k
  have hd : IsAlgebraic ℤ d := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    have hid : d ^ 2 = ((k^2 - 4*h*l : ℤ) : ℝ) := by
      dsimp [d]
      push_cast
      linear_combination 4 * (h : ℝ) * he
    rw [hid]
    exact isAlgebraic_intCast _
  have hu : Tendsto (fun s ↦ (u s : ℝ)) cofinite (𝓝 (d * (c / Real.pi ^ 2))) := by
    have ht := ((hzero.mul hzero).const_mul (h : ℝ)).add (hfirst.const_mul d)
    rw [zero_mul, mul_zero, zero_add] at ht
    refine ht.congr' (Eventually.of_forall fun s ↦ ?_)
    dsimp [u, d]
    push_cast
    linear_combination -(a s : ℝ)^2 * he
  have ht : IsAlgebraic ℤ (d * (c / Real.pi ^ 2) * Real.pi ^ 2) := by
    rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ Real.pi_ne_zero)]
    exact hd.mul hc
  obtain ⟨s, hs⟩ := (discrete_pi hu ht).exists
  exact norm_nonzero (a := a s) (b := b s) (ha s) hh hr he hs

/-- If the leading correction cancels, this factorization controls the
next correction for the two orders. -/
theorem next_correction {q t r : ℝ} (he : t = r ^ 2 * q) :
    t * (t - 6) / 24 - r ^ 4 * (q * (q - 6) / 24) =
      q * r ^ 2 * (r ^ 2 - 1) / 4 := by
  rw [he]
  ring

/-- Ideal oriented area of the two phase vectors at arguments x and y. -/
def area (c x y : ℝ) := c * (x / y - y / x)

/-- The unknown slope cancels. -/
theorem cancel_slope (r c x y : ℝ) :
    x * (r*y + c/y) - y * (r*x + c/x) = area c x y := by
  unfold area
  simp only [div_eq_mul_inv]
  ring

/-- Exact polynomial relation behind the three-point gap estimate. -/
theorem three_point (c : ℝ) {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    let u := area c x y
    let v := area c y z
    let w := area c x z
    c ^ 2 * ((w ^ 2 - u ^ 2 - v ^ 2) ^ 2 - 4 * u ^ 2 * v ^ 2) = (u*v*w) ^ 2 := by
  dsimp [area]
  field_simp
  ring

end ExactResults.BesselPhase
