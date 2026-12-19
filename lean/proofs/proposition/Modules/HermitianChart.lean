import BlockCayley

open Matrix

namespace LdoiCayley

variable {ι : Type*} [LinearOrder ι]

/-- For each upper pair, the upper slot is its real coordinate and the lower slot is its
imaginary coordinate. Over complex coordinates this is a linear change of coordinates. -/
noncomputable def chartMatrix (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    if i < j then Z i j + Complex.I * Z j i
    else if j < i then Z j i - Complex.I * Z i j
    else Z i j

noncomputable def chartCoordinates (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    if i < j then (H i j + H j i) / 2
    else if j < i then (H j i - H i j) / (2 * Complex.I)
    else H i j

theorem chartCoordinates_chartMatrix (Z : Matrix ι ι ℂ) :
    chartCoordinates (chartMatrix Z) = Z := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [chartCoordinates, chartMatrix, h, not_lt_of_gt h]
  · simp [chartCoordinates, chartMatrix]
  · simp [chartCoordinates, chartMatrix, h, not_lt_of_gt h]
    field_simp
    ring

theorem chartMatrix_chartCoordinates (H : Matrix ι ι ℂ) :
    chartMatrix (chartCoordinates H) = H := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [chartCoordinates, chartMatrix, h, not_lt_of_gt h]
    field_simp
    ring
  · simp [chartCoordinates, chartMatrix]
  · simp [chartCoordinates, chartMatrix, h, not_lt_of_gt h]
    field_simp
    ring

noncomputable def hermitianChart : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix ι ι ℂ where
  toFun := chartMatrix
  invFun := chartCoordinates
  left_inv := chartCoordinates_chartMatrix
  right_inv := chartMatrix_chartCoordinates
  map_add' Z W := by
    ext i j
    by_cases h₁ : i < j <;> by_cases h₂ : j < i <;>
      simp [chartMatrix, h₁, h₂] <;> ring
  map_smul' c Z := by
    ext i j
    by_cases h₁ : i < j <;> by_cases h₂ : j < i <;>
      simp [chartMatrix, h₁, h₂] <;> ring

noncomputable def hermitianOfReal (Z : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  hermitianChart (Z.map Complex.ofReal)

theorem hermitianOfReal_isHermitian (Z : Matrix ι ι ℝ) :
    (hermitianOfReal Z).IsHermitian := by
  ext i j
  change star (chartMatrix (Z.map Complex.ofReal) j i) = chartMatrix (Z.map Complex.ofReal) i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [chartMatrix, h, not_lt_of_gt h, Complex.conj_I]
  · simp [chartMatrix]
  · simp [chartMatrix, h, not_lt_of_gt h, Complex.conj_I, sub_eq_add_neg]

end LdoiCayley
