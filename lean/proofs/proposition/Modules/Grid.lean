import Target
import Visibility
import Minor

namespace CommonMap

lemma grid_range (i : Fin 100) : 0 < routReportVisibility i ∧ routReportVisibility i ≤ 1 := by
  have h : (i.val : ℝ) ≤ 99 := by exact_mod_cast (show i.val ≤ 99 by omega)
  unfold routReportVisibility
  constructor
  · positivity
  linarith

lemma grid_top (i : Fin 100) : routReportVisibility i = 1 ↔ i.val = 99 := by
  unfold routReportVisibility
  rw [div_eq_iff (by norm_num : (100 : ℝ) ≠ 0)]
  constructor
  · intro e
    exact_mod_cast (show (i.val : ℝ) = 99 by linarith)
  intro e
  rw [e]
  norm_num

/-- All 9900 grid points with non-unit state visibility fail the rank test. -/
theorem grid_necessary {i j : Fin 100}
    (h : routSameMapRealizes (routReportVisibility i) (routReportVisibility j)) :
    i.val = 99 := by
  apply (grid_top i).mp
  exact (grid_range i).2.eq_or_lt.resolve_right fun lt =>
    exclusion (grid_range i).1 lt (grid_range j).1 h

/-- The first 58 columns admit exactly one state visibility each. -/
theorem first_columns (i j : Fin 100) (h : j.val < 58) :
    routSameMapRealizes (routReportVisibility i) (routReportVisibility j) ↔ i.val = 99 := by
  refine ⟨grid_necessary, fun e => ?_⟩
  rw [(grid_top i).mpr e]
  apply interval (grid_range j).1.le
  have h' : (j.val : ℝ) ≤ 57 := by exact_mod_cast (show j.val ≤ 57 by omega)
  unfold routReportVisibility
  linarith

end CommonMap
