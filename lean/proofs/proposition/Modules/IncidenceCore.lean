import Pivot
import TranscendenceObstruction

open Matrix Set

namespace ZeroAA1

universe u

/-- A branch equation eliminates one entry per pivot row using fewer
scalar parameters than the number of allowed entries. -/
theorem small_field_of_row_incidence {ι L : Type u} {K : Type*}
    [Fintype ι] [DecidableEq ι] [Field K] [Field L] [Algebra K L]
    (allowed : Finset (ι × ι)) (U : Matrix ι ι L)
    (hu : ∀ i j, (i,j) ∉ allowed → U i j = 0)
    (x y : ι → L) (scale : L) (pivot : ι → Option ι)
    (base : Finset L)
    (hscale : scale ∈ base)
    (hx : ∀ j, x j ∈ IntermediateField.adjoin K (base : Set L))
    (hy : ∀ j, y j ∈ IntermediateField.adjoin K (base : Set L))
    (hp : ∀ i j, pivot i = some j → (i,j) ∈ allowed ∧ x j ≠ 0)
    (hbudget : base.card < (Finset.univ.filter fun i => ∃ j, pivot i = some j).card)
    (heq : U *ᵥ x = scale • y) :
    ∃ parameters : Finset L, parameters.card < allowed.card ∧
      ∀ i j, U i j ∈ IntermediateField.adjoin K (parameters : Set L) := by
  classical
  let constrained := allowed.filter (fun ij => pivot ij.1 = some ij.2)
  let free := allowed.filter (fun ij => pivot ij.1 ≠ some ij.2)
  let parameters := base ∪ free.image (fun ij => U ij.1 ij.2)
  let F := IntermediateField.adjoin K (parameters : Set L)
  have himage : constrained.image Prod.fst =
      Finset.univ.filter (fun i => ∃ j, pivot i = some j) := by
    ext i
    constructor
    · intro hi
      obtain ⟨⟨k,j⟩,hk,hki⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hki ▸ (Finset.mem_filter.mp hk).2⟩
    · intro hi
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨(hp i j hj).1,hj⟩,rfl⟩
  have hinj : Set.InjOn Prod.fst (constrained : Set (ι × ι)) := by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl hi
    change i = k at hi
    subst k
    have h₁ : pivot i = some j := (Finset.mem_filter.mp hij).2
    have h₂ : pivot i = some l := (Finset.mem_filter.mp hkl).2
    rw [Option.some.inj (h₁.symm.trans h₂)]
  have hcon : constrained.card = (Finset.univ.filter fun i => ∃ j, pivot i = some j).card := by
    rw [← himage]
    exact (Finset.card_image_iff.mpr hinj).symm
  have htotal : constrained.card + free.card = allowed.card :=
    Finset.card_filter_add_card_filter_not (s := allowed) (fun ij => pivot ij.1 = some ij.2)
  have hcount : parameters.card < allowed.card := by
    have hcard : parameters.card ≤ base.card + free.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le base.card)
    omega
  have hmono : IntermediateField.adjoin K (base : Set L) ≤ F :=
    IntermediateField.adjoin.mono K (base : Set L) (parameters : Set L) (by
      intro p hp'
      exact Finset.mem_union_left _ hp')
  have hall := coefficients_mem_of_row_equations F U x y scale pivot
    (hmono (IntermediateField.subset_adjoin _ _ hscale))
    (fun j => hmono (hx j)) (fun j => hmono (hy j)) heq
    (fun i j hneq => by
      by_cases ha : (i,j) ∈ allowed
      · exact IntermediateField.subset_adjoin _ _
          (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(i,j),Finset.mem_filter.mpr ⟨ha,hneq⟩,rfl⟩))
      · rw [hu i j ha]
        exact F.zero_mem)
    (fun i j h => (hp i j h).2)
  exact ⟨parameters,hcount,hall⟩

end ZeroAA1
