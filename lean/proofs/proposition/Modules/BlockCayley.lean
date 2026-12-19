import Mathlib

open Matrix
open scoped ComplexOrder MatrixOrder

namespace LdoiCayley

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def plus (H : Matrix ι ι ℂ) : Matrix ι ι ℂ := 1 + Complex.I • H
def minus (H : Matrix ι ι ℂ) : Matrix ι ι ℂ := 1 - Complex.I • H

noncomputable def cayley (H : Matrix ι ι ℂ) : Matrix ι ι ℂ := plus H * (minus H)⁻¹

noncomputable def recover (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (-Complex.I) • ((U - 1) * (U + 1)⁻¹)

private theorem plus_mul_minus (H : Matrix ι ι ℂ) :
    plus H * minus H = 1 + H * H := by
  simp only [plus, minus, add_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  abel

private theorem minus_mul_plus (H : Matrix ι ι ℂ) :
    minus H * plus H = 1 + H * H := by
  simp only [plus, minus, sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  abel

theorem isUnit_plus_minus {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    IsUnit (plus H) ∧ IsUnit (minus H) := by
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self H
  rw [hH.eq] at hpsd
  have hpos := Matrix.PosDef.one.add_posSemidef hpsd
  have hprod : IsUnit (plus H * minus H) := by
    rw [plus_mul_minus]
    exact hpos.isUnit
  exact ⟨isUnit_of_mul_isUnit_left hprod, isUnit_of_mul_isUnit_right hprod⟩

omit [Fintype ι] in
private theorem minus_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (minus H)ᴴ = plus H := by
  simp [plus, minus, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hH.eq, Complex.conj_I]

omit [Fintype ι] in
private theorem plus_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (plus H)ᴴ = minus H := by
  rw [← minus_conjTranspose hH, Matrix.conjTranspose_conjTranspose]

theorem cayley_unitary {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (cayley H)ᴴ * cayley H = 1 ∧ cayley H * (cayley H)ᴴ = 1 := by
  obtain ⟨hp, hm⟩ := isUnit_plus_minus hH
  have hpd := ((plus H).isUnit_iff_isUnit_det).mp hp
  have hmd := ((minus H).isUnit_iff_isUnit_det).mp hm
  have he : (cayley H)ᴴ * cayley H = 1 := by
    simp only [cayley, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
      minus_conjTranspose hH, plus_conjTranspose hH]
    calc
      _ = (plus H)⁻¹ * ((minus H * plus H) * (minus H)⁻¹) := by simp only [mul_assoc]
      _ = (plus H)⁻¹ * ((plus H * minus H) * (minus H)⁻¹) := by rw [plus_mul_minus, minus_mul_plus]
      _ = 1 := by rw [Matrix.mul_nonsing_inv_cancel_right _ _ hmd, Matrix.nonsing_inv_mul _ hpd]
  exact ⟨he, mul_eq_one_comm.mp he⟩

omit [Fintype ι] in
private theorem plus_add_minus (H : Matrix ι ι ℂ) :
    plus H + minus H = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
  simp only [plus, minus]
  module

omit [Fintype ι] in
private theorem plus_sub_minus (H : Matrix ι ι ℂ) :
    plus H - minus H = (2 * Complex.I : ℂ) • H := by
  simp only [plus, minus]
  module

theorem cayley_add_one {H : Matrix ι ι ℂ} (hd : IsUnit (minus H).det) :
    cayley H + 1 = (2 : ℂ) • (minus H)⁻¹ := by
  calc
    _ = (plus H + minus H) * (minus H)⁻¹ := by
      rw [add_mul, Matrix.mul_nonsing_inv _ hd, cayley]
    _ = _ := by rw [plus_add_minus, Matrix.smul_mul, one_mul]

theorem cayley_sub_one {H : Matrix ι ι ℂ} (hd : IsUnit (minus H).det) :
    cayley H - 1 = (2 * Complex.I : ℂ) • (H * (minus H)⁻¹) := by
  calc
    _ = (plus H - minus H) * (minus H)⁻¹ := by
      rw [sub_mul, Matrix.mul_nonsing_inv _ hd, cayley]
    _ = _ := by rw [plus_sub_minus, Matrix.smul_mul]

theorem cayley_add_one_right_inverse {H : Matrix ι ι ℂ} (hd : IsUnit (minus H).det) :
    (cayley H + 1) * ((1 / 2 : ℂ) • minus H) = 1 := by
  rw [cayley_add_one hd, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hd]
  norm_num

theorem recover_cayley {H : Matrix ι ι ℂ} (hd : IsUnit (minus H).det) :
    recover (cayley H) = H := by
  rw [recover, cayley_sub_one hd, Matrix.inv_eq_right_inv (cayley_add_one_right_inverse hd),
    Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul_cancel_right _ _ hd,
    smul_smul, smul_smul]
  have hcoef : -Complex.I * (2 * Complex.I) * (1 / 2) = 1 := by
    calc
      _ = -(Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg]
  rw [hcoef, one_smul]

private theorem I_smul_recover (U : Matrix ι ι ℂ) :
    Complex.I • recover U = (U - 1) * (U + 1)⁻¹ := by
  rw [recover, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

theorem minus_recover {U : Matrix ι ι ℂ} (hd : IsUnit (U + 1).det) :
    minus (recover U) = (2 : ℂ) • (U + 1)⁻¹ := by
  rw [minus, I_smul_recover]
  calc
    _ = ((U + 1) - (U - 1)) * (U + 1)⁻¹ := by
      rw [sub_mul (U + 1) (U - 1), Matrix.mul_nonsing_inv _ hd]
    _ = _ := by
      rw [show U + 1 - (U - 1) = (2 : ℂ) • (1 : Matrix ι ι ℂ) by module,
        Matrix.smul_mul, one_mul]

theorem plus_recover {U : Matrix ι ι ℂ} (hd : IsUnit (U + 1).det) :
    plus (recover U) = (2 : ℂ) • (U * (U + 1)⁻¹) := by
  rw [plus, I_smul_recover]
  calc
    _ = ((U + 1) + (U - 1)) * (U + 1)⁻¹ := by
      rw [add_mul, Matrix.mul_nonsing_inv _ hd]
    _ = _ := by
      rw [show U + 1 + (U - 1) = (2 : ℂ) • U by module, Matrix.smul_mul]

theorem minus_recover_right_inverse {U : Matrix ι ι ℂ} (hd : IsUnit (U + 1).det) :
    minus (recover U) * ((1 / 2 : ℂ) • (U + 1)) = 1 := by
  rw [minus_recover hd, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hd]
  norm_num

theorem cayley_recover {U : Matrix ι ι ℂ} (hd : IsUnit (U + 1).det) :
    cayley (recover U) = U := by
  rw [cayley, plus_recover hd, Matrix.inv_eq_right_inv (minus_recover_right_inverse hd),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul_cancel_right _ _ hd]
  norm_num

/-- The Cayley map preserves transpose symmetry when the starting block has it. -/
theorem cayley_transpose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ht : Hᵀ = H) :
    (cayley H)ᵀ = cayley H := by
  have hmd := ((minus H).isUnit_iff_isUnit_det).mp (isUnit_plus_minus hH).2
  have hc : Commute (plus H) (minus H) := (plus_mul_minus H).trans (minus_mul_plus H).symm
  let _ := Matrix.invertibleOfIsUnitDet _ hmd
  have hi : Commute (plus H) (minus H)⁻¹ := by
    rw [← Matrix.invOf_eq_nonsing_inv]
    exact hc.invOf_right
  simp only [cayley, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, plus, minus,
    Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, ht]
  exact hi.eq.symm

end LdoiCayley
