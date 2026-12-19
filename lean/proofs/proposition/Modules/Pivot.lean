import Mathlib

open Matrix

namespace ZeroAA1

/-- Each row has one constrained entry whenever it meets a nonzero input
coordinate. A pivot can be chosen separately for every such row. -/
theorem coefficients_mem_of_row_equations {ι K L : Type*}
    [Fintype ι] [DecidableEq ι] [Field K] [Field L] [Algebra K L]
    (F : IntermediateField K L) (U : Matrix ι ι L) (x y : ι → L) (scale : L)
    (pivot : ι → Option ι) (hScale : scale ∈ F) (hx : ∀ j, x j ∈ F) (hy : ∀ j, y j ∈ F)
    (hEq : U *ᵥ x = scale • y)
    (hfree : ∀ i j, pivot i ≠ some j → U i j ∈ F)
    (hPivot : ∀ i j, pivot i = some j → x j ≠ 0) :
    ∀ i j, U i j ∈ F := by
  intro i j
  by_cases hp : pivot i = some j
  · have he := congrFun hEq i
    change (∑ k, U i k * x k) = scale * y i at he
    let remainder : L := ∑ k ∈ Finset.univ.erase j, U i k * x k
    have hrem : remainder ∈ F := by
      apply F.sum_mem
      intro k hk
      have hne : k ≠ j := (Finset.mem_erase.mp hk).1
      refine F.mul_mem (hfree i k ?_) (hx k)
      intro heq
      exact hne (Option.some.inj (heq.symm.trans hp))
    have hsplit : remainder + U i j * x j = scale * y i := by
      dsimp [remainder]
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
      exact he
    have hprod : U i j * x j = scale * y i - remainder := by
      rw [← hsplit, add_comm, add_sub_cancel_right]
    have hcol : U i j = (scale * y i - remainder) / x j := by
      rw [← hprod, mul_div_cancel_right₀ _ (hPivot i j hp)]
    rw [hcol]
    exact F.div_mem (F.sub_mem (F.mul_mem hScale (hy i)) hrem) (hx j)
  · exact hfree i j hp

end ZeroAA1
