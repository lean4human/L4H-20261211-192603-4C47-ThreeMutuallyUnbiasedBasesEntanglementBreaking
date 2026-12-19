import Target
import SwapWitness

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hnonneg : ∀ j, 0 ≤ ThreeRealBases.eigenvalue j := by
    intro j
    fin_cases j <;> norm_num [ThreeRealBases.eigenvalue]
  have hCP :
      -1 / ((4 : ℝ) - 1) ≤
          ThreeRealBases.eigenvalue 0 + ThreeRealBases.eigenvalue 1 + ThreeRealBases.eigenvalue 2 +
            ((4 : ℝ) - 2) * ThreeRealBases.eigenvalue 3 ∧
      ∀ j, ThreeRealBases.eigenvalue 0 + ThreeRealBases.eigenvalue 1 + ThreeRealBases.eigenvalue 2 +
            ((4 : ℝ) - 2) * ThreeRealBases.eigenvalue 3 ≤
          1 + (4 : ℝ) * ThreeRealBases.eigenvalue j := by
    constructor
    · norm_num [ThreeRealBases.eigenvalue]
    · intro j
      fin_cases j <;> norm_num [ThreeRealBases.eigenvalue]
  have hbound :
      ThreeRealBases.eigenvalue 0 + ThreeRealBases.eigenvalue 1 + ThreeRealBases.eigenvalue 2 +
        ((4 : ℝ) - 2) * ThreeRealBases.eigenvalue 3 ≤ 1 := by
    norm_num [ThreeRealBases.eigenvalue]
  obtain ⟨terms, weight, left, right, hw, _, _, heq⟩ :=
    h 4 (by decide) ThreeRealBases.basis ThreeRealBases.eigenvalue
      ThreeRealBases.orthonormal ThreeRealBases.unbiased hnonneg hCP hbound
  have hentries (i a j b : Fin 4) :
      ThreeRealBases.choi i a j b =
        ∑ t, (weight t : ℂ) * (left t i * star (left t j)) *
          (right t a * star (right t b)) := by
    simpa only [ThreeRealBases.choi, ThreeRealBases.delta, Nat.cast_ofNat] using heq i a j b
  have hswap := ThreeRealBases.separable_swap weight left right hw
  simp only [← hentries] at hswap
  rw [ThreeRealBases.negative_swap] at hswap
  norm_num at hswap
