module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Riccati slopes and the linear equation with potential z^n

A solution records the two entire coordinates and their actual complex
derivatives. The constructions start from given solutions. They do not
assume that a quotient is defined at a zero of its denominator.
-/

@[expose] public section
noncomputable section
namespace ExactResults.BesselODE
open Filter Topology

/-- A global solution of the first order system for u'' + z^n u = 0. -/
structure Solution (n : ℕ) where
  val : ℂ → ℂ
  vel : ℂ → ℂ
  first : ∀ z, HasDerivAt val (vel z) z
  second : ∀ z, HasDerivAt vel (-(z ^ n) * val z) z

variable {n : ℕ} {u v w r : Solution n} {a b c d e z ζ : ℂ}

/-- The normalized linear data corresponding to initial Riccati value b at a. -/
def Init (u : Solution n) (a b : ℂ) : Prop :=
  u.val a = 1 ∧ u.vel a = -b

/-- The negative logarithmic derivative, used at points with nonzero value. -/
def slope (u : Solution n) (z : ℂ) : ℂ := -u.vel z / u.val z

def wronskian (u v : Solution n) (z : ℂ) : ℂ :=
  u.val z * v.vel z - u.vel z * v.val z

theorem slope_initial (hu : Init u a b) : slope u a = b := by
  simp [slope, hu.1, hu.2]

/-- Direct differentiation on the complement of the zeros of the linear solution. -/
theorem riccati (hz : u.val z ≠ 0) :
    HasDerivAt (slope u) (z ^ n + slope u z ^ 2) z := by
  refine (((u.second z).neg.div (u.first z) hz).congr_deriv ?_)
  change (-(-(z ^ n) * u.val z) * u.val z - -u.vel z * u.vel z) / u.val z ^ 2 =
    z ^ n + slope u z ^ 2
  unfold slope
  field_simp
  ring

theorem wronskian_derivative (u v : Solution n) (z : ℂ) :
    HasDerivAt (wronskian u v) 0 z := by
  refine (((u.first z).mul (v.second z)).sub
    ((u.second z).mul (v.first z))).congr_deriv ?_
  ring

/-- Abel's identity on the full complex plane. -/
theorem wronskian_constant (u v : Solution n) (z a : ℂ) :
    wronskian u v z = wronskian u v a :=
  is_const_of_deriv_eq_zero
    (fun x ↦ (wronskian_derivative u v x).differentiableAt)
    (fun x ↦ (wronskian_derivative u v x).deriv) z a

theorem normalized_wronskian (hu : Init u a b) (hv : Init v a c) (z : ℂ) :
    wronskian u v z = b - c := by
  rw [wronskian_constant u v z a]
  unfold wronskian
  rw [hu.1, hu.2, hv.1, hv.2]
  ring

theorem slope_sub (hu : Init u a b) (hv : Init v a c)
    (hz : u.val z ≠ 0) (ht : v.val z ≠ 0) :
    slope u z - slope v z = (b - c) / (u.val z * v.val z) := by
  rw [← normalized_wronskian hu hv z]
  unfold slope wronskian
  field_simp
  ring

theorem distinct_slopes (hu : Init u a b) (hv : Init v a c) (hbc : b ≠ c)
    (hz : u.val z ≠ 0) (ht : v.val z ≠ 0) : slope u z ≠ slope v z := by
  rw [← sub_ne_zero, slope_sub hu hv hz ht]
  exact div_ne_zero (sub_ne_zero.mpr hbc) (mul_ne_zero hz ht)

/-- A second solution with different normalized data witnesses simplicity
of the first solution's zero and cannot vanish there. -/
theorem zero_separation (hu : Init u a b) (hv : Init v a c) (hbc : b ≠ c)
    (hz : u.val z = 0) : deriv u.val z ≠ 0 ∧ v.val z ≠ 0 := by
  have h : wronskian u v z ≠ 0 := by
    rw [normalized_wronskian hu hv z]
    exact sub_ne_zero.mpr hbc
  rw [wronskian, hz, zero_mul, zero_sub, neg_ne_zero] at h
  rw [(u.first z).deriv]
  exact mul_ne_zero_iff.mp h

/-- At a simple zero the negative logarithmic derivative has principal
term -1/(x-z). The limit uses a punctured complex neighborhood. -/
theorem pole_limit (hz : u.val z = 0) (hv : u.vel z ≠ 0) :
    Tendsto (fun x ↦ (x - z) * slope u x) (𝓝[≠] z) (𝓝 (-1)) := by
  have h1 := (u.first z).tendsto_slope
  rw [slope_fun_def_field, hz] at h1
  have h2 : Tendsto (fun x ↦ -u.vel x) (𝓝[≠] z) (𝓝 (-u.vel z)) :=
    (u.second z).continuousAt.neg.continuousWithinAt
  have h := h2.div h1 hv
  rw [neg_div, div_self hv] at h
  refine h.congr' (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.div_apply, sub_zero, slope, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Cross-ratio transport for four finite observations. -/
theorem cross_ratio (hu : Init u a b) (hv : Init v a c) (hw : Init w a d)
    (hr : Init r a e) (hbe : b ≠ e) (hcd : c ≠ d)
    (hx : u.val z ≠ 0) (hy : v.val z ≠ 0) (ht : w.val z ≠ 0) (hs : r.val z ≠ 0) :
    ((slope u z - slope w z) * (slope v z - slope r z)) /
      ((slope u z - slope r z) * (slope v z - slope w z)) =
    ((b - d) * (c - e)) / ((b - e) * (c - d)) := by
  have hden := mul_ne_zero (sub_ne_zero.mpr (distinct_slopes hu hr hbe hx hs))
    (sub_ne_zero.mpr (distinct_slopes hv hw hcd hy ht))
  rw [div_eq_div_iff hden (mul_ne_zero (sub_ne_zero.mpr hbe) (sub_ne_zero.mpr hcd)),
    slope_sub hu hw hx ht, slope_sub hv hr hy hs, slope_sub hu hr hx hs, slope_sub hv hw hy ht]
  field_simp

/-- Two columns forming the identity matrix at the base point. -/
def Frame (u v : Solution n) (a : ℂ) : Prop :=
  u.val a = 1 ∧ u.vel a = 0 ∧ v.val a = 0 ∧ v.vel a = 1

theorem frame_wronskian (h : Frame u v a) (z : ℂ) : wronskian u v z = 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [wronskian_constant u v z a]
  simp [wronskian, h₁, h₂, h₃, h₄]

/-- Every solution is recovered globally from its two initial coordinates. -/
theorem frame_coordinates (h : Frame u v a) (w : Solution n) (z : ℂ) :
    w.val z = w.val a * u.val z + w.vel a * v.val z ∧
    w.vel z = w.val a * u.vel z + w.vel a * v.vel z := by
  have hdet := frame_wronskian h z
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hval : w.val a = wronskian w v z := by
    rw [wronskian_constant w v z a]
    simp [wronskian, h₃, h₄]
  have hvel : w.vel a = wronskian u w z := by
    rw [wronskian_constant u w z a]
    simp [wronskian, h₁, h₂]
  rw [hval, hvel]
  constructor
  · calc
      w.val z = w.val z * wronskian u v z := by rw [hdet, mul_one]
      _ = _ := by unfold wronskian; ring
  · calc
      w.vel z = w.vel z * wronskian u v z := by rw [hdet, mul_one]
      _ = _ := by unfold wronskian; ring

/-- The finite chart of the transfer map for initial Riccati value b. -/
theorem transfer (h : Frame u v a) (hw : Init w a b) (hz : u.val z - b * v.val z ≠ 0) :
    w.val z ≠ 0 ∧ slope w z = (b * v.vel z - u.vel z) / (u.val z - b * v.val z) := by
  obtain ⟨hv, hd⟩ := frame_coordinates h w z
  rw [hw.1, hw.2, one_mul, neg_mul, ← sub_eq_add_neg] at hv hd
  unfold slope
  rw [hv, hd, neg_sub]
  exact ⟨hz, rfl⟩

/-- The velocity coordinate is determined by the entire value coordinate. -/
theorem solution_ext (h : u.val = v.val) : u = v := by
  have hvel : u.vel = v.vel := by
    funext x
    rw [← (u.first x).deriv, ← (v.first x).deriv, h]
  cases u with
  | mk f f' _ _ =>
    cases v with
    | mk g g' _ _ =>
      change f = g at h
      change f' = g' at hvel
      subst g
      subst g'
      rfl

def combine (u v : Solution n) (s t : ℂ) : Solution n where
  val x := s * u.val x + t * v.val x
  vel x := s * u.vel x + t * v.vel x
  first x := ((u.first x).const_mul s).add ((v.first x).const_mul t)
  second x := by
    refine (((u.second x).const_mul s).add ((v.second x).const_mul t)).congr_deriv ?_
    ring

/-- Recenter a single given fundamental pair at an arbitrary complex point. -/
theorem frame_at (h : Frame u v a) (x : ℂ) : ∃ f g : Solution n, Frame f g x := by
  have hd := frame_wronskian h x
  refine ⟨combine u v (v.vel x) (-u.vel x), combine u v (-v.val x) (u.val x),
    ?_, ?_, ?_, ?_⟩ <;> simp only [combine]
  · rw [← hd]
    unfold wronskian
    ring
  · ring
  · ring
  · rw [← hd]
    unfold wronskian
    ring

/-- One fundamental pair suffices for existence and uniqueness of the
normalized linear data at every point of the complex plane. -/
theorem normalized_existsUnique (h : Frame u v a) (x b : ℂ) :
    ∃! w : Solution n, Init w x b := by
  obtain ⟨f, g, hfg⟩ := frame_at h x
  let r := combine f g 1 (-b)
  have hr : Init r x b := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hfg
    simp [Init, r, combine, h₁, h₂, h₃, h₄]
  refine ⟨r, hr, fun w hw ↦ ?_⟩
  apply solution_ext
  funext z
  rw [(frame_coordinates hfg w z).1, (frame_coordinates hfg r z).1,
    hw.1, hw.2, hr.1, hr.2]

/-- Every zero of a normalized solution is simple and gives the same
principal coefficient for the corresponding Riccati slope. -/
theorem normalized_pole (h : Frame u v a) (hw : Init w b c) (hz : w.val z = 0) :
    deriv w.val z ≠ 0 ∧ Tendsto (fun x ↦ (x - z) * slope w x) (𝓝[≠] z) (𝓝 (-1)) := by
  obtain ⟨f, hf, _⟩ := normalized_existsUnique h b (c + 1)
  have hn : c ≠ c + 1 := by simp
  have hd := (zero_separation hw hf hn hz).1
  exact ⟨hd, pole_limit hz (by rw [← (w.first z).deriv]; exact hd)⟩

/-- Pullback by a root of unity of order dividing n+2. -/
def rotate (u : Solution n) (hζ : ζ ^ (n + 2) = 1) : Solution n where
  val x := u.val (ζ * x)
  vel x := ζ * u.vel (ζ * x)
  first x := by
    have hf : HasDerivAt (fun t : ℂ ↦ ζ * t) ζ x := by
      simpa using (hasDerivAt_id' x).const_mul ζ
    exact ((u.first (ζ * x)).comp x hf).congr_deriv (mul_comm _ _)
  second x := by
    have hf : HasDerivAt (fun t : ℂ ↦ ζ * t) ζ x := by
      simpa using (hasDerivAt_id' x).const_mul ζ
    refine (((u.second (ζ * x)).comp x hf).const_mul ζ).congr_deriv ?_
    calc
      ζ * (-((ζ * x) ^ n) * u.val (ζ * x) * ζ) =
          ζ ^ (n + 2) * (-(x ^ n) * u.val (ζ * x)) := by rw [mul_pow, pow_add]; ring
      _ = _ := by rw [hζ, one_mul]

theorem rotate_initial (hζ : ζ ^ (n + 2) = 1) (hu : Init u (ζ * a) b) :
    Init (rotate u hζ) a (ζ * b) := by
  refine ⟨hu.1, ?_⟩
  change ζ * u.vel (ζ * a) = -(ζ * b)
  rw [hu.2, mul_neg]

/-- Covariance for two solutions given at the corresponding rotated data. -/
theorem rotate_slope (hζ : ζ ^ (n + 2) = 1) (hu : Init u (ζ * a) b)
    (hv : Init v a (ζ * b)) (hx : u.val (ζ * z) ≠ 0) (hy : v.val z ≠ 0) :
    ζ * slope u (ζ * z) = slope v z := by
  have hs := slope_sub (rotate_initial hζ hu) hv (z := z) hx hy
  rw [sub_self, zero_div, sub_eq_zero] at hs
  rw [← hs]
  change ζ * (-u.vel (ζ * z) / u.val (ζ * z)) = -(ζ * u.vel (ζ * z)) / u.val (ζ * z)
  rw [← mul_div_assoc, mul_neg]

/-- The two columns at the origin have rotation weights zero and one. -/
theorem rotate_frame (hζ : ζ ^ (n + 2) = 1) (h : Frame u v 0) (z : ℂ) :
    (u.val (ζ * z) = u.val z ∧ ζ * u.vel (ζ * z) = u.vel z) ∧
    (v.val (ζ * z) = ζ * v.val z ∧ ζ * v.vel (ζ * z) = ζ * v.vel z) := by
  have hu := frame_coordinates h (rotate u hζ) z
  have hv := frame_coordinates h (rotate v hζ) z
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simpa [rotate, h₁, h₂, h₃, h₄] using And.intro hu hv

end ExactResults.BesselODE
