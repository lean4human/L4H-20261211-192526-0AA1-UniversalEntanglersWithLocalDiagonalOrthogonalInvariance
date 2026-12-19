import Target
import Obstruction
import NormalizedIncidence

open Matrix
open ZeroAA1

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨z,hz⟩ := exists_real_algebraicIndependent_Qi 40
  let U := LdoiCayley.assembledFromCoordinates z
  obtain ⟨hUnit, hSigns⟩ := LdoiCayley.assembledFromCoordinates_admissible z
  refine ⟨4, by norm_num, U, hUnit, hSigns, ?_⟩
  intro x y hx hy hout
  obtain ⟨a,b,hab⟩ := hout
  have heq : U *ᵥ productVector x y = productVector a b := funext hab
  obtain ⟨parameters, hCount, hField⟩ := normalized_incidence_small_field
    U hUnit (fun i j h => assembled_zero_off_blocks z i j h) x y a b hx hy heq
  exact coordinates_exclude_small_field z hz parameters hCount hField
