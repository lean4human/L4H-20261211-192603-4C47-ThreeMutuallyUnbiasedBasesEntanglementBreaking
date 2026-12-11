import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
    ∀ (basis : Fin 3 → Fin d → Fin d → ℂ) (eigenvalue : Fin 4 → ℝ),
      let inner (first second : Fin 3) (i j : Fin d) : ℂ :=
        ∑ row : Fin d, star (basis first row i) * basis second row j
      let delta (i j : Fin d) : ℂ := if i = j then 1 else 0
      let weightedSum : ℝ :=
        eigenvalue 0 + eigenvalue 1 + eigenvalue 2 + ((d : ℝ) - 2) * eigenvalue 3
      let depolarizingWeight : ℝ :=
        1 - (eigenvalue 0 + eigenvalue 1 + eigenvalue 2) + 2 * eigenvalue 3
      let dephasedUnit (basisIndex : Fin 3)
          (inputRow outputRow inputColumn outputColumn : Fin d) : ℂ :=
        ∑ k : Fin d,
          star (basis basisIndex inputRow k) * basis basisIndex inputColumn k *
            basis basisIndex outputRow k * star (basis basisIndex outputColumn k)
      let choi (inputRow outputRow inputColumn outputColumn : Fin d) : ℂ :=
        (1 / (d : ℂ)) *
          ((eigenvalue 3 : ℂ) * delta inputRow outputRow * delta inputColumn outputColumn +
            (∑ basisIndex : Fin 3,
              ((eigenvalue (Fin.castSucc basisIndex) - eigenvalue 3 : ℝ) : ℂ) *
                dephasedUnit basisIndex inputRow outputRow inputColumn outputColumn) +
            ((depolarizingWeight : ℂ) / (d : ℂ)) *
              delta inputRow inputColumn * delta outputRow outputColumn)
      (∀ basisIndex i j, inner basisIndex basisIndex i j = delta i j) →
      (∀ first second, first ≠ second →
        ∀ i j, Complex.normSq (inner first second i j) = 1 / (d : ℝ)) →
      (∀ index, 0 ≤ eigenvalue index) →
      (-1 / ((d : ℝ) - 1) ≤ weightedSum ∧
        ∀ index, weightedSum ≤ 1 + (d : ℝ) * eigenvalue index) →
      weightedSum ≤ 1 →
      ∃ (terms : ℕ) (weight : Fin terms → ℝ)
        (left right : Fin terms → Fin d → ℂ),
        (∀ term, 0 ≤ weight term) ∧
        (∑ term, weight term) = 1 ∧
        (∀ term, (∑ i, Complex.normSq (left term i)) = 1 ∧
          (∑ a, Complex.normSq (right term a)) = 1) ∧
        ∀ i a j b, choi i a j b =
          ∑ term, (weight term : ℂ) *
            (left term i * star (left term j)) * (right term a * star (right term b))
