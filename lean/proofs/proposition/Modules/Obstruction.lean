import FieldRecovery
import ProductSupport

open Matrix

namespace ZeroAA1

open LdoiCayley

theorem assembled_zero_off_blocks (z : Fin 40 → ℝ)
    (p q : Fin 4 × Fin 4) (h : ¬ sameBlock p q) :
    assembledFromCoordinates z p q = 0 := by
  obtain ⟨⟨b,i⟩,rfl⟩ := blockBasis.surjective p
  obtain ⟨⟨c,j⟩,rfl⟩ := blockBasis.surjective q
  have hbc : b ≠ c := by
    intro heq
    apply h
    exact (blockBasis_sameBlock ⟨b,i⟩ ⟨c,j⟩).mp heq
  exact assemble_apply_ne _ hbc i j

theorem coordinates_exclude_small_field (z : Fin 40 → ℝ)
    (hind : AlgebraicIndependent GaussianRational (fun i => (z i : ℂ)))
    (parameters : Finset ℂ) (hcount : parameters.card < 40) :
    ¬ (∀ i j, assembledFromCoordinates z i j ∈
      IntermediateField.adjoin GaussianRational (parameters : Set ℂ)) := by
  intro h
  have hAll := real_coordinates_mem_of_assembled_mem
    (IntermediateField.adjoin GaussianRational (parameters : Set ℂ)) z h
  have hrange : Set.range (Subtype.val : ↥parameters → ℂ) = (parameters : Set ℂ) := by
    ext p
    exact ⟨by rintro ⟨j,rfl⟩; exact j.2, fun hp => ⟨⟨p,hp⟩,rfl⟩⟩
  exact (not_algebraicIndependent_of_mem_adjoin (ι := Fin 40) (κ := ↥parameters)
    (fun i => (z i : ℂ)) (Subtype.val : ↥parameters → ℂ)
    (by simpa using hcount) (by simpa only [hrange] using hAll)) hind

end ZeroAA1
