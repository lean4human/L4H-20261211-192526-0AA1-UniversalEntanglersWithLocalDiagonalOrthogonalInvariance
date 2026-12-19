import Mathlib

open Finset

namespace ZeroAA1

variable {d : ℕ}

private def diagonalCoords (s : Finset (Fin d)) : Finset (Fin d × Fin d) :=
  s.image fun i => (i,i)

private theorem card_diagonalCoords (s : Finset (Fin d)) : (diagonalCoords s).card = s.card :=
  Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

private def symmetrizedRectangle (I J : Finset (Fin d)) : Finset (Fin d × Fin d) :=
  (I ×ˢ J) ∪ (J ×ˢ I)

/-- Ordered off-diagonal coordinates in the active sign blocks. -/
def offDiagonalActive (I J : Finset (Fin d)) : Finset (Fin d × Fin d) :=
  (symmetrizedRectangle I J).filter fun p => p.1 ≠ p.2

/-- All coordinates in active sign blocks, including the entire diagonal
block whenever the two support sets meet. -/
def activeCoords (I J : Finset (Fin d)) : Finset (Fin d × Fin d) :=
  (if (I ∩ J).Nonempty then diagonalCoords univ else ∅) ∪ offDiagonalActive I J

theorem mem_activeCoords {I J : Finset (Fin d)} {p : Fin d × Fin d} :
    p ∈ activeCoords I J ↔
      (p.1 = p.2 ∧ (I ∩ J).Nonempty) ∨
      (p.1 ≠ p.2 ∧ ((p.1 ∈ I ∧ p.2 ∈ J) ∨ (p.2 ∈ I ∧ p.1 ∈ J))) := by
  rcases p with ⟨i,j⟩
  by_cases h : (I ∩ J).Nonempty
  · simp [activeCoords, h, diagonalCoords, offDiagonalActive, symmetrizedRectangle,
      Prod.mk.injEq, eq_comm]
    tauto
  · simp [activeCoords, h, offDiagonalActive, symmetrizedRectangle]
    tauto

theorem card_offDiagonalActive (I J : Finset (Fin d)) :
    (offDiagonalActive I J).card + (I ∩ J).card * (I ∩ J).card + (I ∩ J).card =
      2 * I.card * J.card := by
  have hrect : (I ×ˢ J) ∩ (J ×ˢ I) = (I ∩ J) ×ˢ (I ∩ J) := by
    ext p
    simp
    tauto
  have hrectCount := card_union_add_card_inter (I ×ˢ J) (J ×ˢ I)
  rw [hrect, card_product, card_product, card_product] at hrectCount
  have hdiag :
      ((symmetrizedRectangle I J).filter fun p => p.1 = p.2) = diagonalCoords (I ∩ J) := by
    ext ⟨i,j⟩
    constructor
    · intro hp
      have heq : i = j := (mem_filter.mp hp).2
      subst j
      refine mem_image.mpr ⟨i, ?_, rfl⟩
      obtain h | h := mem_union.mp (mem_filter.mp hp).1
      · exact mem_inter.mpr (mem_product.mp h)
      · exact mem_inter.mpr (mem_product.mp h).symm
    · intro hp
      obtain ⟨k,hk,heq⟩ := mem_image.mp hp
      rw [← heq]
      exact mem_filter.mpr ⟨mem_union_left _ (mem_product.mpr (mem_inter.mp hk)),rfl⟩
  have hfilter := card_filter_add_card_filter_not (s := symmetrizedRectangle I J)
    (p := fun p : Fin d × Fin d => p.1 = p.2)
  rw [hdiag, card_diagonalCoords] at hfilter
  change _ + (offDiagonalActive I J).card = _ at hfilter
  change (symmetrizedRectangle I J).card + (I ∩ J).card * (I ∩ J).card = _ at hrectCount
  rw [Nat.mul_comm J.card I.card] at hrectCount
  rw [Nat.mul_assoc]
  omega

/-- The exact active dimension, without truncated natural subtraction. -/
theorem card_activeCoords (I J : Finset (Fin d)) :
    (activeCoords I J).card + (I ∩ J).card * (I ∩ J).card + (I ∩ J).card =
      (if (I ∩ J).Nonempty then d else 0) + 2 * I.card * J.card := by
  have hdisj :
      Disjoint (if (I ∩ J).Nonempty then diagonalCoords univ else ∅) (offDiagonalActive I J) := by
    by_cases h : (I ∩ J).Nonempty
    · simp only [h, ite_true]
      rw [Finset.disjoint_left]
      intro p hp hq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hq).2 rfl
    · simp [h]
  have Hoff := card_offDiagonalActive I J
  rw [activeCoords, card_union_of_disjoint hdisj]
  by_cases h : (I ∩ J).Nonempty <;>
    simp only [h, ite_true, ite_false, card_diagonalCoords, card_univ, Fintype.card_fin, card_empty]
  · omega
  · omega

/-- Number of free coordinates after normalizing each nonzero factor. -/
def productSupportDimension (I J : Finset (Fin d)) : ℕ :=
  (I.card - 1) + (J.card - 1)

private theorem active_dimension_arithmetic (d a b c D : ℕ) (hd : 4 ≤ d)
    (ha : 0 < a) (hb : 0 < b) (hca : c ≤ a) (hcb : c ≤ b)
    (hD : D + c*c+c = (if 0 < c then d else 0) + 2*a*b) :
    2*((a-1)+(b-1))+2 ≤ D := by
  have ha' : 1 ≤ (a : ℤ) := by exact_mod_cast ha
  have hb' : 1 ≤ (b : ℤ) := by exact_mod_cast hb
  suffices h : 2*((a : ℤ)+(b : ℤ))-2 ≤ (D : ℤ) by
    zify [Nat.succ_le_of_lt ha, Nat.succ_le_of_lt hb]
    omega
  by_cases hc : 0 < c
  · simp only [hc, ite_true] at hD
    have hD' : (D : ℤ) + c*c+c = d+2*a*b := by exact_mod_cast hD
    have hc' : 1 ≤ (c : ℤ) := by exact_mod_cast hc
    have hca' : (c : ℤ) ≤ a := by exact_mod_cast hca
    have hcb' : (c : ℤ) ≤ b := by exact_mod_cast hcb
    have hd' : 4 ≤ (d : ℤ) := by exact_mod_cast hd
    have hcmp := mul_le_mul
      (show (c : ℤ)-1 ≤ a-1 by omega) (show (c : ℤ)-1 ≤ b-1 by omega)
      (show 0 ≤ (c : ℤ)-1 by omega) (show 0 ≤ (a : ℤ)-1 by omega)
    have hgap : 0 ≤ ((c : ℤ)-2) * ((c : ℤ)-3) := by
      by_cases h : c ≤ 2
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith only [hD', hd', hcmp, hgap]
  · have hcz : c = 0 := by omega
    subst c
    have hD' : (D : ℤ) = 2*a*b := by
      simp at hD
      exact_mod_cast hD
    have hpos : 0 ≤ ((a : ℤ)-1)*((b : ℤ)-1) := mul_nonneg (by omega) (by omega)
    nlinarith only [hD', hpos]

theorem twice_productSupportDimension_add_two_le_card_activeCoords
    (hd : 4 ≤ d) {I J : Finset (Fin d)} (hI : I.Nonempty) (hJ : J.Nonempty) :
    2 * productSupportDimension I J + 2 ≤ (activeCoords I J).card := by
  apply active_dimension_arithmetic d I.card J.card (I ∩ J).card _
    hd hI.card_pos hJ.card_pos (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  simpa only [card_pos] using card_activeCoords I J

/-- Two product supports allowed by the same invertible block action have
total normalized dimension at most the active dimension minus two. -/
theorem compatible_productSupportDimension_bound (hd : 4 ≤ d)
    {I J I' J' : Finset (Fin d)} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hI' : I'.Nonempty) (hJ' : J'.Nonempty) (hpattern : activeCoords I J = activeCoords I' J') :
    productSupportDimension I J + productSupportDimension I' J' + 2 ≤
      (activeCoords I J).card := by
  have h := twice_productSupportDimension_add_two_le_card_activeCoords hd hI hJ
  have h' := twice_productSupportDimension_add_two_le_card_activeCoords hd hI' hJ'
  rw [← hpattern] at h'
  omega

end ZeroAA1
