import Target

noncomputable section
namespace CommonMap
open Matrix

def block (p u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => routTable7 p u i.castSucc j.castSucc

lemma block_det (p u : ℝ) :
    (block p u).det = p^3 * u^6 * (1-p) / 248832 := by
  rw [det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, det_fin_three, submatrix_apply, block, routTable7,
    routTable7Numerator, Fin.succAbove, Fin.castSucc]
  ring

theorem exclusion {p u : ℝ} (hp : 0 < p) (hp' : p < 1) (hu : 0 < u) :
    ¬ routSameMapRealizes p u := by
  rintro ⟨s,l,_,_,h⟩
  let A : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i k => s i.castSucc k
  let B : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of fun k j => ∑ m : Fin 3, l k m * s j.castSucc m
  have factor : block p u = A * B := by
    ext i j
    change routTable7 p u _ _ = _
    rw [← h]
    simp only [routSameMapProbability, mul_apply, A, B, of_apply, Finset.mul_sum, mul_assoc]
  have full : IsUnit (block p u) := by
    rw [isUnit_iff_isUnit_det, block_det, isUnit_iff_ne_zero]
    have : 0 < 1-p := by linarith
    positivity
  have bound := (rank_mul_le_left A B).trans (rank_le_card_width A)
  rw [← factor, rank_of_isUnit _ full, Fintype.card_fin, Fintype.card_fin] at bound
  omega

end CommonMap
end
