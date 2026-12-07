import KuramotoSync.NearStray
import KuramotoSync.CertNear.Cases

/-!
# Near-Region Cover for `μ = 702 / 1000`, `D_4 ∈ (0, 1 / 1000000]`

Combines the verified 4-Case Rational Pythagorean Rhombus certificates:
- `Case 0` (`d ∈ [0, 1/25]`, rhombus `(9799/10001, 10199/10001)`),
- `Case 1` (`d ∈ [1/25, 2/25]`, rhombus `(967/1013, 1057/1013)`),
- `Case 2` (`d ∈ [2/25, 13/100]`, rhombus `(727/785, 839/785)`),
- `Case 3` (`d ∈ [13/100, 1]`, rhombus `(287/325, 359/325)`),
strengthened with the exact 4-cut torque-degree inequality `E_4cut`,
via `NearStray.near_region_impossible_4case`.
-/

namespace KuramotoSync.NearCover

open KuramotoSync.NearChecker
open KuramotoSync.CertNear.Params
open KuramotoSync.CertNear.Cases

/-- No linearly stable macrostate at `μ = 702 / 1000` can have `0 < D_4 ≤ 1 / 1000000`. -/
theorem near_region_impossible_702 {m : ℕ} (T : Macrostate m)
    (hLS : Macrostate.LinearlyStable ((702 : ℝ) / 1000) T)
    (hD4_pos : 0 < T.D4) (hD4_le : T.D4 ≤ (1 : ℝ) / 1000000) :
    False := by
  have hmu : ((np702.mu : Rat) : ℝ) = (702 : ℝ) / 1000 := by norm_num [np702]
  have hDel : ((np702.Delta : Rat) : ℝ) = (1 : ℝ) / 1000000 := by norm_num [np702]
  rw [← hmu] at hLS
  rw [← hDel] at hD4_le
  exact NearStray.near_region_impossible_4case
    check_near_scalars
    check_case0_scalars check_case1_scalars check_case2_scalars check_case3_scalars
    rfl rfl rfl rfl rfl
    mainTree0 stray0Tree0 stray1Tree0
    mainTree1 stray0Tree1 stray1Tree1
    mainTree2 stray0Tree2 stray1Tree2
    mainTree3 stray0Tree3 stray1Tree3
    check_main_tree0 check_stray0_tree0 check_stray1_tree0
    check_main_tree1 check_stray0_tree1 check_stray1_tree1
    check_main_tree2 check_stray0_tree2 check_stray1_tree2
    check_main_tree3 check_stray0_tree3 check_stray1_tree3
    T hLS hD4_pos hD4_le

end KuramotoSync.NearCover
