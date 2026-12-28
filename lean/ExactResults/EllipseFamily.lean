module

public import ExactResults.EllipseInteger

/-!
# A homogeneous family of perimeter quadrics

For p > q > 0 put m = p²+q², v = (p²−q²)/m and w = 2pq/m.
The middle two ellipses have complementary moduli v and w. A Landen
step in each direction gives the two outer ellipses. No arithmetic
hypothesis is needed for the relation or its two-family elimination.
-/

@[expose] public section
noncomputable section
open Real
namespace ExactResults.EllipseFamily
open ExactResults.EllipseAnalysis
open ExactResults.EllipseGeometry
open ExactResults.EllipseInteger
open ExactResults.EllipseLegendre
open ExactResults.EllipseRelations

private theorem family_landen {a b k : ℝ} (ha : 0 < a)
    (hk : 0 < k) (hl : k < 1) (he : (1+k)*(a+b) = 2*a) :
    perimeter a b = 2*(a+b)*(2*E k - (1-k^2)*K k) := by
  have hp : 0 < 1+k := by linarith
  have hd : b*(1+k) = a*(1-k) := by linear_combination he
  have hm : b^2 = a^2 * (1 - (up k)^2) := by
    rw [up_sq hk.le]
    field_simp
    linear_combination (b*(1+k) + a*(1-k)) * hd
  rw [perimeter_eq ha hm, landen_E hk.le hl]
  rw [← mul_div_assoc]
  apply (div_eq_iff hp.ne').mpr
  linear_combination -2 * (2*E k - (1-k^2)*K k) * he

private theorem family_eliminate {m j h A B C D X Y : ℝ}
    (hm : 0 < m) (hx : m*(B-A) = j*X) (hy : m*(2*C-D) = h*Y)
    (he : X*C + Y*B - m*X*Y = 8*m*π) :
    h*(B-A)*C + j*B*(2*C-D) - m^2*(B-A)*(2*C-D) = 8*j*h*π := by
  apply mul_left_cancel₀ hm.ne'
  linear_combination (h*C - m^2*(2*C-D))*hx + (j*B - m*j*X)*hy + j*h*he

/-- The polynomial in the four measured lengths. -/
def familyForm (p q A B C D : ℝ) : ℝ :=
  ((p^2+q^2)^2 + 4*p^2*q^2)*A*C - (p^2+q^2)^2*B*C +
    (p^4+q^4)*B*D - (p^2+q^2)^2*A*D

/-- Substitute full-turn length integrals at the four indicated pairs of semiaxes. -/
def familyQuadric (p q : ℝ) : ℝ :=
  familyForm p q (perimeter (p^2) (q^2)) (perimeter (p^2+q^2) (2*p*q))
    (perimeter (p^2+q^2) (p^2-q^2)) (perimeter ((p+q)^2) ((p-q)^2))

set_option maxHeartbeats 800000 in
theorem perimeter_family {p q : ℝ} (hq : 0 < q) (hpq : q < p) :
    familyQuadric p q = 16*p^2*q^2*(p^2-q^2)^2*π := by
  let m := p^2+q^2
  let v := (p^2-q^2)/m
  let w := 2*p*q/m
  have hp := hq.trans hpq
  have hm : 0 < m := by unfold m; positivity
  have hv : 0 < v := div_pos (by nlinarith) hm
  have hw : 0 < w := div_pos (by positivity) hm
  have hv' : v < 1 := (div_lt_one hm).mpr (by unfold m; nlinarith)
  have hw' : w < 1 := (div_lt_one hm).mpr (by unfold m; nlinarith [sq_pos_of_pos (sub_pos.mpr hpq)])
  have h₀ : (1+v)*(p^2+q^2) = 2*p^2 := by
    change (1+v)*m = _
    rw [add_mul, one_mul, show v*m = p^2-q^2 from div_mul_cancel₀ _ hm.ne']
    unfold m
    ring
  have h₁ : (1+w)*((p+q)^2+(p-q)^2) = 2*(p+q)^2 := by
    rw [show (p+q)^2+(p-q)^2 = 2*m by unfold m; ring]
    rw [mul_left_comm, add_mul, one_mul, show w*m = 2*p*q from div_mul_cancel₀ _ hm.ne']
    unfold m
    ring
  have hvw : v^2+w^2 = 1 := by
    unfold v w
    field_simp
    unfold m
    ring
  have hb : (2*p*q)^2 = m^2*(1-v^2) := by
    rw [show 1-v^2 = w^2 by linarith, ← mul_pow, mul_comm m,
      show w*m = 2*p*q from div_mul_cancel₀ _ hm.ne']
  have hc : (p^2-q^2)^2 = m^2*(1-w^2) := by
    rw [show 1-w^2 = v^2 by linarith, ← mul_pow, mul_comm m,
      show v*m = p^2-q^2 from div_mul_cancel₀ _ hm.ne']
  let A := perimeter (p^2) (q^2)
  let B := perimeter m (2*p*q)
  let C := perimeter m (p^2-q^2)
  let D := perimeter ((p+q)^2) ((p-q)^2)
  have hx : m*(B-A) = 2*p^2*q^2*(4*K v) := by
    unfold A B
    rw [family_landen (by positivity) hv hv' h₀, perimeter_eq hm hb]
    change m*(4*m*E v-2*m*(2*E v-(1-v^2)*K v)) = _
    linear_combination -2*K v * hb
  have hy : m*(2*C-D) = (p^2-q^2)^2*(4*K w) := by
    unfold C D
    rw [family_landen (by positivity) hw hw' h₁, perimeter_eq hm hc,
      show (p+q)^2+(p-q)^2 = 2*m by unfold m; ring]
    linear_combination -4*K w * hc
  have he : 4*K v*C + 4*K w*B - m*(4*K v)*(4*K w) = 8*m*π := by
    unfold B C
    rw [perimeter_eq hm hc, perimeter_eq hm hb]
    linear_combination 16*m * legendre hv hw hvw
  have h := family_eliminate hm hx hy he
  change familyForm p q A B C D = _
  unfold familyForm
  dsimp only [m] at h
  linear_combination h

/-- Elimination of π between any two parameter pairs. -/
theorem perimeter_two_families {p q r s : ℝ}
    (hq : 0 < q) (hpq : q < p) (hs : 0 < s) (hrs : s < r) :
    r^2*s^2*(r^2-s^2)^2 * familyQuadric p q =
      p^2*q^2*(p^2-q^2)^2 * familyQuadric r s := by
  rw [perimeter_family hq hpq, perimeter_family hs hrs]
  ring

end ExactResults.EllipseFamily
end
