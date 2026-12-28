import Target

noncomputable section
namespace CommonMap

/-- Put the first column on the face where the fourth probability vanishes. -/
def channel (u : ℝ) : Fin 5 → Fin 3 → ℝ :=
  ![![(5+u)/9, 0, 0],
    ![(4-u)/36, 1/2, 0],
    ![(4-u)/36, 0, 1/2],
    ![0, (5+u)/12, (5+u)/12],
    ![(4-u)/18, (1-u)/12, (1-u)/12]]

def margin (u : ℝ) : ℝ := 12 + 12*u - 49*u^2 - 10*u^3 - u^4

def weights (u : ℝ) : Fin 3 → Fin 3 → ℝ :=
  let a := 108*(1-u^2)
  let b := 18*(3*u^2+u+2)
  let c := u^4+10*u^3+u^2+12*u+12
  ![![a,b,b], ![b,margin u,c], ![b,c,margin u]]

def mass (u : ℝ) := 12*(u+5)^2

def law (u : ℝ) (i j : Fin 3) := weights u i j / mass u

lemma stochastic {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    routColumnStochastic (channel u) := by
  constructor
  · intro a i
    fin_cases a <;> fin_cases i <;> norm_num [channel] <;> linarith
  · intro i
    fin_cases i <;> norm_num [channel, Fin.sum_univ_succ] <;> ring

lemma latent {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (h : 0 ≤ margin u) :
    routLatentLaw (law u) := by
  have hm : 0 < mass u := by unfold mass; positivity
  have ha : 0 ≤ 1-u^2 := by nlinarith
  constructor
  · intro i j
    apply div_nonneg _ hm.le
    have h₀ : 0 ≤ 108*(1-u^2) := by positivity
    have h₁ : 0 ≤ 18*(3*u^2+u+2) := by positivity
    have h₂ : 0 ≤ u^4+10*u^3+u^2+12*u+12 := by positivity
    fin_cases i <;> fin_cases j <;> first | exact h | exact h₀ | exact h₁ | exact h₂
  · unfold law
    simp only [← Finset.sum_div]
    apply (div_eq_iff hm.ne').mpr
    norm_num [weights, margin, mass, Fin.sum_univ_succ]
    ring

lemma probability (u : ℝ) (a b : Fin 5) :
    routSameMapProbability (channel u) (law u) a b =
      routSameMapProbability (channel u) (weights u) a b / mass u := by
  simp only [routSameMapProbability, law, ← mul_div_assoc, div_mul_eq_mul_div,
    Finset.sum_div]

lemma row0 (u : ℝ) (b : Fin 5) :
    routSameMapProbability (channel u) (weights u) 0 b = routTable7 1 u 0 b * mass u := by
  fin_cases b <;> norm_num [routSameMapProbability, channel, weights, margin, mass,
    Fin.sum_univ_succ, routTable7, routTable7Numerator] <;> ring

lemma row1 (u : ℝ) (b : Fin 5) :
    routSameMapProbability (channel u) (weights u) 1 b = routTable7 1 u 1 b * mass u := by
  fin_cases b <;> norm_num [routSameMapProbability, channel, weights, margin, mass,
    Fin.sum_univ_succ, routTable7, routTable7Numerator] <;> ring

lemma row2 (u : ℝ) (b : Fin 5) :
    routSameMapProbability (channel u) (weights u) 2 b = routTable7 1 u 2 b * mass u := by
  fin_cases b <;> norm_num [routSameMapProbability, channel, weights, margin, mass,
    Fin.sum_univ_succ, routTable7, routTable7Numerator] <;> ring

lemma row3 (u : ℝ) (b : Fin 5) :
    routSameMapProbability (channel u) (weights u) 3 b = routTable7 1 u 3 b * mass u := by
  fin_cases b <;> norm_num [routSameMapProbability, channel, weights, margin, mass,
    Fin.sum_univ_succ, routTable7, routTable7Numerator] <;> ring

lemma row4 (u : ℝ) (b : Fin 5) :
    routSameMapProbability (channel u) (weights u) 4 b = routTable7 1 u 4 b * mass u := by
  fin_cases b <;> norm_num [routSameMapProbability, channel, weights, margin, mass,
    Fin.sum_univ_succ, routTable7, routTable7Numerator] <;> ring

theorem realize {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (h : 0 ≤ margin u) :
    routSameMapRealizes 1 u := by
  refine ⟨channel u, law u, stochastic hu hv, latent hu hv h, ?_⟩
  intro a b
  have hm : 0 < mass u := by unfold mass; positivity
  rw [probability, div_eq_iff hm.ne']
  fin_cases a
  · exact row0 u b
  · exact row1 u b
  · exact row2 u b
  · exact row3 u b
  · exact row4 u b

/-- An interval including 58 positive grid points in Section IV.B.2. -/
theorem interval {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 29/50) :
    routSameMapRealizes 1 u := by
  apply realize hu (by linarith)
  let t : ℝ := 29/50
  have h₁ : 0 ≤ t-u := sub_nonneg.mpr hv
  have ht : 0 < t := by unfold t; norm_num
  have h₂ : 0 ≤ 49*t-12 := by unfold t; norm_num
  have h₃ : 0 ≤ margin t := by norm_num [margin, t]
  rw [show margin u = margin t + (t-u) *
      ((49*t-12) + 49*u + 10*(t^2 + t*u + u^2) + (t+u)*(t^2+u^2)) by
        unfold margin; ring]
  positivity

end CommonMap
end
