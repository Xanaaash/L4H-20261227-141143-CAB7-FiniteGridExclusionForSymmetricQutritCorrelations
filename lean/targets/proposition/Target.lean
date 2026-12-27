import Mathlib

open scoped BigOperators

/-- Numerators of the publisher's Table 7 over the common denominator 144.
The arguments are the state visibility p and the measurement visibility u. -/
def routTable7Numerator (p u : ℝ) : Fin 5 → Fin 5 → ℝ :=
  let l := p * u
  let q := p * u ^ 2
  ![ ![16 - 16*q, 8 + 4*q, 8 + 4*q, 8 + 4*l + 12*q, 8 - 4*l - 4*q],
     ![8 + 4*q, 4 - 4*q, 4 + 2*q, 4 + 2*l - 3*q, 4 - 2*l + q],
     ![8 + 4*q, 4 + 2*q, 4 - 4*q, 4 + 2*l - 3*q, 4 - 2*l + q],
     ![8 + 4*l + 12*q, 4 + 2*l - 3*q, 4 + 2*l - 3*q, 4 + 4*l - 8*q, 4 + 2*q],
     ![8 - 4*l - 4*q, 4 - 2*l + q, 4 - 2*l + q, 4 + 2*q, 4 - 4*l] ]

noncomputable def routTable7 (p u : ℝ) (a b : Fin 5) : ℝ :=
  routTable7Numerator p u a b / 144

def routColumnStochastic (s : Fin 5 → Fin 3 → ℝ) : Prop :=
  (∀ a i, 0 ≤ s a i) ∧ ∀ i, (∑ a : Fin 5, s a i) = 1

def routLatentLaw (l : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j, 0 ≤ l i j) ∧ (∑ i : Fin 3, ∑ j : Fin 3, l i j) = 1

def routSameMapProbability (s : Fin 5 → Fin 3 → ℝ)
    (l : Fin 3 → Fin 3 → ℝ) (a b : Fin 5) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, s a i * l i j * s b j

def routSameMapRealizes (p u : ℝ) : Prop :=
  ∃ (s : Fin 5 → Fin 3 → ℝ) (l : Fin 3 → Fin 3 → ℝ),
    routColumnStochastic s ∧ routLatentLaw l ∧
      ∀ a b, routSameMapProbability s l a b = routTable7 p u a b

/-- V2 §IV.B.2 uses all ordered pairs in the 100-point rational grid. -/
noncomputable def routReportVisibility (i : Fin 100) : ℝ :=
  ((i.val : ℝ) + 1) / 100

def routFiniteGridExclusion : Prop :=
  ∀ i j : Fin 100, ¬ routSameMapRealizes (routReportVisibility i) (routReportVisibility j)

def wishpool_target_prop : Prop := routFiniteGridExclusion
