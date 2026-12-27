module

public import ExactResults.OptimalGap
public import ExactResults.Incline

/-!
# Geometry of the two residues

Angles are kept in ℝ until the last possible step. The discrepancy of
the weighted sum is measured by the shortest representative on the circle.
The coefficient and its parity correction are those of the upper odd order.
-/

@[expose] public section

namespace ExactResults.PhaseResidues

open ComplexConjugate Real

noncomputable def cis (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)

variable {N : ℕ} {x y σ : ℝ}

lemma cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma cis_arg {z : ℂ} (hz : ‖z‖ = 1) : cis z.arg = z := Turning.unit_exp hz

lemma cis_re (x : ℝ) : (cis x).re = cos x := Complex.exp_ofReal_mul_I_re _

lemma cis_im (x : ℝ) : (cis x).im = sin x := Complex.exp_ofReal_mul_I_im _

lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma cis_quarter : cis (π/2) = Complex.I := by
  unfold cis
  push_cast
  exact Complex.exp_pi_div_two_mul_I

lemma cis_half : cis π = -1 := Complex.exp_pi_mul_I

lemma cis_neg (x : ℝ) : cis (-x) = conj (cis x) := by
  apply Complex.ext <;> simp [cis_re, cis_im]

lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis, add_mul, Complex.exp_add]

lemma cis_sub (x y : ℝ) : cis (x-y) = cis x * conj (cis y) := by
  rw [sub_eq_add_neg, cis_add, cis_neg]

lemma cis_mul (n : ℕ) (x : ℝ) : cis (n*x) = cis x ^ n := by
  unfold cis
  push_cast
  rw [mul_assoc, Complex.exp_natCast_mul]

lemma cis_same {u v : ℝ} (hu : cis x = cis u) (hv : cis y = cis v) (n : ℕ) (a : ℝ) :
    cis (n*x+y+a) = cis (n*u+v+a) := by
  rw [cis_add, cis_add, cis_mul, hu, hv, cis_add ((n:ℝ)*u+v), cis_add, cis_mul]

/-- The reference angle and its even-power correction. -/
noncomputable def θ (n : ℕ) := Sector.angle (n + 1)
noncomputable def γ (n : ℕ) := if (n + 1) % 4 = 1 then 2*θ n else 0

lemma θ_prod (n : ℕ) : (n+1 : ℝ) * θ n = π/2 := by
  simpa [θ] using Sector.angle_mul (L := n+1) (by omega)

lemma θ_pos (n : ℕ) : 0 < θ n := (Sector.angle_bounds (Nat.succ_pos n)).1

lemma θ_small (hN : Even N) (hn : 0 < N) : θ N ≤ π/6 := by
  have h : (2 : ℝ) ≤ N := by
    have := Nat.even_iff.mp hN
    exact_mod_cast (show 2 ≤ N by omega)
  linarith [θ_prod N, mul_le_mul_of_nonneg_right h (θ_pos N).le]

lemma θ_smaller (hn : 4 ≤ N) : θ N ≤ π/10 := by
  have h : (4 : ℝ) ≤ N := by exact_mod_cast hn
  linarith [θ_prod N, mul_le_mul_of_nonneg_right h (θ_pos N).le]

lemma γ_range (hN : Even N) (hn : 0 < N) :
    0 ≤ γ N ∧ γ N ≤ 2*θ N ∧ γ N ≤ π/5 := by
  have := θ_pos N
  have := Nat.even_iff.mp hN
  unfold γ
  split
  · have := θ_smaller (N := N) (by omega)
    exact ⟨by linarith, le_rfl, by linarith⟩
  · exact ⟨le_rfl, by linarith [θ_pos N], by linarith [pi_pos]⟩

lemma γ_cos (n : ℕ) : cos (γ n) = Sector.factor (n + 1) := by
  unfold γ Sector.factor θ
  split <;> simp

lemma residue_range (hN : Even N) (hn : 0 < N)
    (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2) :
    |γ N - σ| ≤ π/5 ∧ |γ N - σ| ≤ 2*θ N := by
  obtain ⟨hg,hg',hg''⟩ := γ_range hN hn
  have := θ_small hN hn
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

lemma phase_offset (hN : Even N) (σ : ℝ) :
    cis ((N+1 : ℝ)*σ - (N+2 : ℝ)*(π/2)) = cis ((N+1 : ℝ)*(σ-γ N)) := by
  rw [mul_sub, cis_sub, cis_sub, show (N+2 : ℝ) = (↑(N+1 : ℕ):ℝ) + 1 by push_cast; ring,
    add_mul _ _ (π/2), one_mul, cis_add _ (π/2), cis_mul (N+1), cis_quarter]
  unfold γ
  have ho := Even.add_one hN
  split
  next e =>
    rw [Sector.I_residue e, show (N+1 : ℝ)*(2*θ N) = π by linarith [θ_prod N],
      cis_half, Complex.I_mul_I]
  next e =>
    rw [Sector.residue_three ho e, mul_zero, cis_zero, neg_mul, Complex.I_mul_I, neg_neg]

/-- Principal signed representative and its unsigned radius. -/
noncomputable def rep (x : ℝ) := (cis x).arg
noncomputable def rad (x : ℝ) := |rep x|

lemma rep_cis (x : ℝ) : cis (rep x) = cis x := cis_arg (cis_norm x)

lemma rad_bounds (x : ℝ) : 0 ≤ rad x ∧ rad x ≤ π :=
  ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩

lemma rad_cos (x : ℝ) : cos (rad x) = cos x := by
  unfold rad
  rw [cos_abs, ← cis_re, rep_cis, cis_re]

lemma shortest {u v : ℝ} (hu : |u| ≤ π) (h : cis u = cis v) : |u| ≤ |v| := by
  by_contra! hv
  have he := strictAntiOn_cos ⟨abs_nonneg _, hv.le.trans hu⟩ ⟨abs_nonneg _, hu⟩ hv
  rw [cos_abs, cos_abs, ← cis_re u, h, cis_re] at he
  exact lt_irrefl _ he

noncomputable def delta (x p σ : ℝ) := x - p + σ - π/2

lemma joint (hN : Even N) (x p q σ : ℝ) :
    cis ((N : ℝ)*rep (delta x p σ) + rep (delta (-((N:ℝ)*x)) q σ) +
        ((N : ℝ)*p+q-π/2)) = cis ((N+1 : ℝ)*(σ-γ N)) := by
  rw [cis_same (rep_cis _) (rep_cis _) N, ← phase_offset hN]
  unfold delta
  congr 1
  ring

theorem residue_bound (hN : Even N) (hn : 0 < N)
    (hσ : 0 ≤ σ) (hs : σ ≤ θ N/2) {p q : ℝ} (hpq : π/2 ≤ (N:ℝ)*p+q) (x : ℝ) :
    (N+1 : ℝ)*|γ N-σ| ≤ (N:ℝ)*rad (delta x p σ) +
      rad (delta (-((N:ℝ)*x)) q σ) + ((N:ℝ)*p+q-π/2) := by
  have hn' : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hu : |(N+1 : ℝ)*(σ-γ N)| ≤ π := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (N+1:ℝ)), abs_sub_comm]
    linarith [mul_le_mul_of_nonneg_left (residue_range hN hn hσ hs).2
      (by linarith : 0 ≤ (N+1:ℝ)), θ_prod N]
  have hv := shortest hu (joint hN x p q σ).symm
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (N+1:ℝ)), abs_sub_comm σ] at hv
  apply hv.trans
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
  apply add_le_add_left
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hn']
  exact le_rfl

end ExactResults.PhaseResidues
