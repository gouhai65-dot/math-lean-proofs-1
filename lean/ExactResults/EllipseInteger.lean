module

public import ExactResults.EllipseGeometry
public import ExactResults.EllipseLegendre
public import ExactResults.EllipseRelations

/-!
# A quadratic relation on four integer-axis perimeters

All four lengths are full-turn speed integrals. The conclusion has no
formal period variables, field-independence inputs or Landen hypotheses.
-/

@[expose] public section
noncomputable section
open Real
namespace ExactResults.EllipseInteger
open ExactResults.EllipseAnalysis
open ExactResults.EllipseGeometry
open ExactResults.EllipseLegendre
open ExactResults.EllipseRelations

theorem perimeter_4_1 : perimeter 4 1 = 16 * E (up (3/5)) := by
  have hm : (1:ℝ)^2 = 4^2 * (1 - up (3/5)^2) := by
    rw [up_sq (by norm_num)]
    norm_num
  rw [perimeter_eq (by norm_num) hm]
  ring

theorem perimeter_5_4 : perimeter 5 4 = 20 * E (3/5) := by
  have hm : (4:ℝ)^2 = 5^2 * (1 - (3/5)^2) := by norm_num
  rw [perimeter_eq (by norm_num) hm]
  ring

theorem perimeter_5_3 : perimeter 5 3 = 20 * E (4/5) := by
  have hm : (3:ℝ)^2 = 5^2 * (1 - (4/5)^2) := by norm_num
  rw [perimeter_eq (by norm_num) hm]
  ring

theorem perimeter_9_1 : perimeter 9 1 = 36 * E (up (4/5)) := by
  have hm : (1:ℝ)^2 = 9^2 * (1 - up (4/5)^2) := by
    rw [up_sq (by norm_num)]
    norm_num
  rw [perimeter_eq (by norm_num) hm]
  ring

theorem perimeter_integer_quadric :
    41 * perimeter 4 1 * perimeter 5 3 - 25 * perimeter 5 4 * perimeter 5 3 +
      17 * perimeter 5 4 * perimeter 9 1 - 25 * perimeter 4 1 * perimeter 9 1 = 576 * π := by
  apply integer_quadric _ _ _ _ (4 * K (3/5)) (4 * K (4/5)) π
  · rw [perimeter_4_1, perimeter_5_4, landen_E (by norm_num) (by norm_num)]
    ring
  · rw [perimeter_9_1, perimeter_5_3, landen_E (by norm_num) (by norm_num)]
    ring
  · rw [perimeter_5_4, perimeter_5_3]
    linear_combination 80 * legendre (by norm_num : (0:ℝ) < 3/5)
      (by norm_num : (0:ℝ) < 4/5) (by norm_num)

theorem self_complementary (k : ℝ) (hk : 0 < k) (hs : k^2 = 1/2) :
    4 * K k * E k - 2 * K k ^ 2 = π := by
  linear_combination 2 * legendre hk hk (by linarith)

end ExactResults.EllipseInteger
end
