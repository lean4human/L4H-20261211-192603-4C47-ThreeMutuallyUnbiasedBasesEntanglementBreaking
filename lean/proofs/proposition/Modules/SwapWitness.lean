import Mathlib

open scoped BigOperators

namespace ThreeRealBases

noncomputable section

/-- The standard basis, the scaled Sylvester matrix, and the latter
with its first row negated. Entries are indexed by row, then column. -/
def realBasis : Fin 3 → Fin 4 → Fin 4 → ℝ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1/2, 1/2, 1/2, 1/2], ![1/2, -1/2, 1/2, -1/2],
      ![1/2, 1/2, -1/2, -1/2], ![1/2, -1/2, -1/2, 1/2]],
    ![![-1/2, -1/2, -1/2, -1/2], ![1/2, -1/2, 1/2, -1/2],
      ![1/2, 1/2, -1/2, -1/2], ![1/2, -1/2, -1/2, 1/2]]]

def basis (b : Fin 3) (i k : Fin 4) : ℂ := (realBasis b i k : ℂ)

def eigenvalue : Fin 4 → ℝ := ![0, 0, 0, 1/2]

def delta (i j : Fin 4) : ℂ := if i = j then 1 else 0

theorem orthonormal (b : Fin 3) (i j : Fin 4) :
    (∑ row : Fin 4, star (basis b row i) * basis b row j) = delta i j := by
  apply Complex.ext <;>
    fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [basis, realBasis, delta, Fin.sum_univ_four,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

theorem unbiased (b c : Fin 3) (h : b ≠ c) (i j : Fin 4) :
    Complex.normSq (∑ row : Fin 4, star (basis b row i) * basis c row j) =
      1 / (4 : ℝ) := by
  fin_cases b <;> fin_cases c <;>
    (first
      | contradiction
      | fin_cases i <;> fin_cases j <;>
        norm_num [basis, realBasis, Fin.sum_univ_four, Complex.normSq_apply,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im])

/-- A product rank-one positive operator has nonnegative swap expectation. -/
theorem product_swap {d : ℕ} (u v : Fin d → ℂ) :
    (∑ i, ∑ a, (u i * star (u a)) * (v a * star (v i))).re =
      Complex.normSq (∑ i, u i * star (v i)) := by
  have h :
      (∑ i, ∑ a, (u i * star (u a)) * (v a * star (v i))) =
        (∑ i, u i * star (v i)) * (starRingEnd ℂ) (∑ i, u i * star (v i)) := by
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [map_mul, starRingEnd_apply, star_star]
    ring
  rw [h, mul_comm, ← Complex.normSq_eq_conj_mul_self]
  simp

theorem separable_swap {d terms : ℕ} (weight : Fin terms → ℝ)
    (left right : Fin terms → Fin d → ℂ)
    (hw : ∀ t, 0 ≤ weight t) :
    0 ≤ (∑ i, ∑ a, ∑ t,
      (weight t : ℂ) * (left t i * star (left t a)) *
        (right t a * star (right t i))).re := by
  have h :
      (∑ i, ∑ a, ∑ t,
        (weight t : ℂ) * (left t i * star (left t a)) *
          (right t a * star (right t i))) =
      ∑ t, (weight t : ℂ) * ∑ i, ∑ a,
        (left t i * star (left t a)) * (right t a * star (right t i)) := by
    simp only [Finset.mul_sum, mul_assoc]
    calc
      _ = ∑ i, ∑ t, ∑ a, (weight t : ℂ) *
          (left t i * (star (left t a) * (right t a * star (right t i)))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [h, Complex.re_sum]
  apply Finset.sum_nonneg
  intro t _
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [product_swap]
  exact mul_nonneg (hw t) (Complex.normSq_nonneg _)

/-- The frozen target's Choi formula at d = 4 and the chosen bases and eigenvalues. -/
def choi (i a j b : Fin 4) : ℂ :=
  (1 / (4 : ℂ)) *
    ((eigenvalue 3 : ℂ) * delta i a * delta j b +
      (∑ c : Fin 3, ((eigenvalue (Fin.castSucc c) - eigenvalue 3 : ℝ) : ℂ) *
        ∑ k : Fin 4, star (basis c i k) * basis c j k *
          basis c a k * star (basis c b k)) +
      (((1 - (eigenvalue 0 + eigenvalue 1 + eigenvalue 2) + 2 * eigenvalue 3 : ℝ) : ℂ)
        / (4 : ℂ)) * delta i j * delta a b)

/-- Explicit rational values of the sixteen entries contracted with the swap. -/
theorem swap_entry (i a : Fin 4) :
    (choi i a a i).re = if i = a then 1/16 else -1/16 := by
  fin_cases i <;> fin_cases a <;>
    norm_num [choi, eigenvalue, basis, realBasis, delta, Fin.sum_univ_four,
      Fin.sum_univ_three, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem negative_swap : (∑ i, ∑ a, choi i a a i).re = -1/2 := by
  simp only [Complex.re_sum, swap_entry]
  norm_num [Fin.sum_univ_four]

end

end ThreeRealBases
