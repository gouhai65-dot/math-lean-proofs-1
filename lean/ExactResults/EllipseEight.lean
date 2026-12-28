module

public import ExactResults.EllipseInteger

/-! Two disjoint integer-axis quadruples with a common area period.
Eliminating π gives a homogeneous quadratic relation on eight lengths. -/

@[expose] public section
noncomputable section
open Real
namespace ExactResults.EllipseEight
open ExactResults.EllipseAnalysis
open ExactResults.EllipseGeometry
open ExactResults.EllipseInteger
open ExactResults.EllipseLegendre
open ExactResults.EllipseRelations

theorem perimeter_16_1 : perimeter 16 1 = 64 * E (up (15/17)) := by
  have hm : (1:ℝ)^2 = 16^2 * (1 - up (15/17)^2) := by
    rw [up_sq (by norm_num)]
    norm_num
  rw [perimeter_eq (by norm_num) hm]
  ring

theorem perimeter_17_8 : perimeter 17 8 = 68 * E (15/17) := by
  have hm : (8:ℝ)^2 = 17^2 * (1 - (15/17)^2) := by norm_num
  rw [perimeter_eq (by norm_num) hm]
  ring

theorem perimeter_17_15 : perimeter 17 15 = 68 * E (8/17) := by
  have hm : (15:ℝ)^2 = 17^2 * (1 - (8/17)^2) := by norm_num
  rw [perimeter_eq (by norm_num) hm]
  ring

theorem perimeter_25_9 : perimeter 25 9 = 100 * E (up (8/17)) := by
  have hm : (9:ℝ)^2 = 25^2 * (1 - up (8/17)^2) := by
    rw [up_sq (by norm_num)]
    norm_num
  rw [perimeter_eq (by norm_num) hm]
  ring

theorem perimeter_second_quadric :
    353 * perimeter 16 1 * perimeter 17 15 - 289 * perimeter 17 8 * perimeter 17 15 +
      257 * perimeter 17 8 * perimeter 25 9 - 289 * perimeter 16 1 * perimeter 25 9 =
        57600 * π := by
  rw [perimeter_16_1, perimeter_17_8, perimeter_17_15, perimeter_25_9,
    landen_E (by norm_num : (0:ℝ) ≤ 15/17) (by norm_num),
    landen_E (by norm_num : (0:ℝ) ≤ 8/17) (by norm_num)]
  linear_combination 115200 * legendre (by norm_num : (0:ℝ) < 15/17)
    (by norm_num : (0:ℝ) < 8/17) (by norm_num)

theorem perimeter_eight :
    353 * perimeter 16 1 * perimeter 17 15 - 289 * perimeter 17 8 * perimeter 17 15 +
      257 * perimeter 17 8 * perimeter 25 9 - 289 * perimeter 16 1 * perimeter 25 9 =
    100 * (41 * perimeter 4 1 * perimeter 5 3 - 25 * perimeter 5 4 * perimeter 5 3 +
      17 * perimeter 5 4 * perimeter 9 1 - 25 * perimeter 4 1 * perimeter 9 1) := by
  rw [perimeter_second_quadric, perimeter_integer_quadric]
  ring

end ExactResults.EllipseEight
end
