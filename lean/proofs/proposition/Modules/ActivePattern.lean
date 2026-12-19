import EntryCount

open Matrix

namespace ZeroAA1

variable {d : ℕ}

theorem sameBlock_symm {p q : Coordinate d} (h : sameBlock p q) : sameBlock q p := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (by simpa using (congrArg Prod.swap h).symm))

theorem sameBlock_trans {p q r : Coordinate d} (h₁ : sameBlock p q)
    (h₂ : sameBlock q r) : sameBlock p r := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,e⟩
  rcases r with ⟨f,g⟩
  simp only [sameBlock, Prod.mk.injEq, Prod.swap_prod_mk] at *
  grind

def productVector {L : Type*} [Mul L] (x y : Fin d → L) : Coordinate d → L :=
  fun p => x p.1 * y p.2

theorem productVector_ne_zero {L : Type*} [Field L] {x y : Fin d → L}
    (hx : x ≠ 0) (hy : y ≠ 0) : productVector x y ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := coordinateSupport_nonempty hx
  obtain ⟨j,hj⟩ := coordinateSupport_nonempty hy
  intro h
  exact mul_ne_zero (mem_coordinateSupport.mp hi) (mem_coordinateSupport.mp hj)
    (congrFun h (i,j))

/-- A block-diagonal linear map cannot activate an input block on which the
product vector vanishes. -/
theorem activeCoords_subset_of_mulVec_product {L : Type*} [Field L] [DecidableEq L]
    (U : Matrix (Coordinate d) (Coordinate d) L)
    (hu : ∀ i j, ¬sameBlock i j → U i j = 0)
    (x y a b : Fin d → L) {scale : L} (hscale : scale ≠ 0)
    (heq : U *ᵥ productVector x y = scale • productVector a b) :
    activeCoords (coordinateSupport a) (coordinateSupport b) ⊆
      activeCoords (coordinateSupport x) (coordinateSupport y) := by
  intro p hp
  by_contra hpin
  obtain ⟨i,hpi,hi⟩ := (mem_activeCoords_iff_exists_nonzero_in_block a b p).mp hp
  have hzero : (U *ᵥ productVector x y) i = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : sameBlock i j
    · have hterm : x j.1 * y j.2 = 0 := by
        by_contra hn
        exact hpin ((mem_activeCoords_iff_exists_nonzero_in_block x y p).mpr
          ⟨j,sameBlock_trans hpi hij,hn⟩)
      exact mul_eq_zero.mpr (Or.inr hterm)
    · exact mul_eq_zero.mpr (Or.inl (hu i j hij))
  have hh := congrFun heq i
  rw [hzero] at hh
  exact (mul_ne_zero hscale hi) hh.symm

theorem activeCoords_eq_of_unitary_mulVec_product
    (U : Matrix (Coordinate d) (Coordinate d) ℂ) (hU : Uᴴ * U = 1)
    (hu : ∀ i j, ¬sameBlock i j → U i j = 0)
    (x y a b : Fin d → ℂ) {scale : ℂ} (hscale : scale ≠ 0)
    (heq : U *ᵥ productVector x y = scale • productVector a b) :
    activeCoords (coordinateSupport x) (coordinateSupport y) =
      activeCoords (coordinateSupport a) (coordinateSupport b) := by
  have hback : Uᴴ *ᵥ productVector a b = scale⁻¹ • productVector x y := by
    have h := congrArg (fun v => Uᴴ *ᵥ v) heq
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_smul] at h
    rw [h, smul_smul, inv_mul_cancel₀ hscale, one_smul]
  have hu' (i j : Coordinate d) (hij : ¬sameBlock i j) : Uᴴ i j = 0 := by
    rw [Matrix.conjTranspose_apply, hu j i (fun h => hij (sameBlock_symm h)), star_zero]
  exact Finset.Subset.antisymm
    (activeCoords_subset_of_mulVec_product Uᴴ hu' a b x y (inv_ne_zero hscale) hback)
    (activeCoords_subset_of_mulVec_product U hu x y a b hscale heq)

end ZeroAA1
