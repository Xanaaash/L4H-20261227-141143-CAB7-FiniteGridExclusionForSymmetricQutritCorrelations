import Target
import Grid
import Noiseless

/- Rout, Bhattacharya and Horodecki, arXiv:2412.00213v2, p. 29.
   Issue 2 records a point at indices (99,19). The parameterized channel
   from our continuous calculation also reaches (99,57). -/
theorem CommonMap.grid_window {i j : Fin 100}
    (h : routSameMapRealizes (routReportVisibility i) (routReportVisibility j)) :
    i.val = 99 ∧ j.val < 99 := by
  have e := CommonMap.grid_necessary h
  refine ⟨e,?_⟩
  by_contra bad
  rw [(CommonMap.grid_top i).mpr e, (CommonMap.grid_top j).mpr (by omega)] at h
  exact CommonMap.noiseless h

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact h 99 57 ((CommonMap.first_columns 99 57 (by decide)).mpr rfl)
