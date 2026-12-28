import Target

namespace CommonMap
open scoped Classical

/-- Partition the subsets of a three-element set into three inclusion chains. -/
noncomputable def chain (P : Fin 3 → Prop) : Fin 3 :=
  if P 1 ∧ ¬ P 0 then 1 else if P 2 ∧ ¬ P 1 then 2 else 0

lemma comparable (P Q : Fin 3 → Prop) (e : chain P = chain Q) :
    (∀ i, P i → Q i) ∨ (∀ i, Q i → P i) := by
  simp only [Fin.forall_fin_succ] at *
  unfold chain at e
  split_ifs at e <;> first | contradiction | grind

lemma zero_diagonal (i : Fin 4) :
    routTable7 1 1 i.castSucc i.castSucc = 0 := by
  fin_cases i <;> norm_num [routTable7, routTable7Numerator]

lemma positive_off {i j : Fin 4} (ne : i ≠ j) :
    0 < routTable7 1 1 i.castSucc j.castSucc := by
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [routTable7, routTable7Numerator]

/-- Four pairwise incomparable row supports are impossible with three inputs. -/
theorem noiseless : ¬ routSameMapRealizes 1 1 := by
  rintro ⟨s,l,hs,hl,h⟩
  let P (i : Fin 4) (a : Fin 3) := 0 < s i.castSucc a
  have anti (i j : Fin 4) (sub : ∀ a, P i a → P j a) : i = j := by
    by_contra ne
    have diag := (h j.castSucc j.castSucc).trans (zero_diagonal j)
    have nn (a b : Fin 3) : 0 ≤ s j.castSucc a * l a b * s j.castSucc b :=
      mul_nonneg (mul_nonneg (hs.1 _ _) (hl.1 _ _)) (hs.1 _ _)
    have all := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg (fun b _ => nn a b))).mp diag
    have eq : routSameMapProbability s l i.castSucc j.castSucc = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      have each := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => nn a b)).mp (all a (Finset.mem_univ _))
      apply Finset.sum_eq_zero
      intro b _
      rcases (hs.1 i.castSucc a).eq_or_lt with f|f
      · rw [← f,zero_mul,zero_mul]
      have pos : 0 < s j.castSucc a := sub a f
      have z := each b (Finset.mem_univ _)
      rw [mul_assoc] at z ⊢
      rw [(mul_eq_zero.mp z).resolve_left pos.ne',mul_zero]
    exact (positive_off ne).ne ((h _ _).symm.trans eq).symm
  have inj : Function.Injective (fun i => chain (P i)) := by
    intro i j eq
    rcases comparable (P i) (P j) eq with a|a
    · exact anti i j a
    exact (anti j i a).symm
  have := Fintype.card_le_of_injective _ inj
  simp at this

end CommonMap
