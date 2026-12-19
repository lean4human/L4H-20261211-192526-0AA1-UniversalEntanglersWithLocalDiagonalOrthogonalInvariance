import LdoiBlocks
import TranscendenceObstruction

open Matrix

namespace ZeroAA1

private theorem det_mem {ι K L : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Field L] [Algebra K L] (F : IntermediateField K L)
    (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ F) : A.det ∈ F := by
  let B : Matrix ι ι F := Matrix.of fun i j => ⟨A i j,hA i j⟩
  have h : B.map F.val = A := by ext i j; rfl
  rw [← h]
  change (F.val.toRingHom.mapMatrix B).det ∈ F
  rw [← F.val.toRingHom.map_det B]
  exact B.det.property

private theorem inverse_entry_mem {ι K L : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Field L] [Algebra K L] (F : IntermediateField K L)
    (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ F) (i j : ι) : A⁻¹ i j ∈ F := by
  let B : Matrix ι ι F := Matrix.of fun i j => ⟨A i j,hA i j⟩
  have h : F.val.mapMatrix B = A := by ext i j; rfl
  have hadd : A.adjugate i j ∈ F := by
    rw [← h, ← AlgHom.map_adjugate]
    exact (B.adjugate i j).property
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact F.mul_mem (F.inv_mem (det_mem F A hA)) hadd

open LdoiCayley

private theorem recover_entries_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : IntermediateField GaussianRational ℂ) (U : Matrix ι ι ℂ)
    (hU : ∀ i j, U i j ∈ F) (i j : ι) : recover U i j ∈ F := by
  have hI : Complex.I ∈ F := by
    let ii : GaussianRational :=
      ⟨Complex.I, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
    exact F.algebraMap_mem ii
  have hOne (i j : ι) : (1 : Matrix ι ι ℂ) i j ∈ F := by
    by_cases h : i=j <;> simp [Matrix.one_apply,h,F.one_mem,F.zero_mem]
  have hplus (i j : ι) : (U+1) i j ∈ F := F.add_mem (hU i j) (hOne i j)
  unfold recover
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine F.mul_mem (F.neg_mem hI) ?_
  exact F.sum_mem (fun k _ =>
    F.mul_mem (F.sub_mem (hU i k) (hOne i k)) (inverse_entry_mem F (U+1) hplus k j))

private theorem chart_entries_mem {ι : Type*} [LinearOrder ι]
    (F : IntermediateField GaussianRational ℂ) (H : Matrix ι ι ℂ)
    (hH : ∀ i j, H i j ∈ F) (i j : ι) : chartCoordinates H i j ∈ F := by
  have hI : Complex.I ∈ F := by
    let ii : GaussianRational :=
      ⟨Complex.I, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
    exact F.algebraMap_mem ii
  have h2 : (2 : ℂ) ∈ F := by exact F.natCast_mem 2
  unfold chartCoordinates
  simp only [Matrix.of_apply]
  split_ifs
  · exact F.div_mem (F.add_mem (hH i j) (hH j i)) h2
  · exact F.div_mem (F.sub_mem (hH j i) (hH i j)) (F.mul_mem h2 hI)
  · exact hH i j

/-- Reading a Cayley matrix in any intermediate field recovers the original
real coordinates in that same field. -/
theorem real_coordinates_mem_of_assembled_mem
    (F : IntermediateField GaussianRational ℂ) (z : Fin 40 → ℝ)
    (hU : ∀ i j, assembledFromCoordinates z i j ∈ F) :
    ∀ i : Fin 40, (z i : ℂ) ∈ F := by
  intro i
  obtain ⟨⟨b,j,k⟩,rfl⟩ := coordinateOrder.surjective i
  let H := hermitianOfReal (coordinatesInBlocks z b)
  have hC (s t : Fin (blockSize b)) : cayley H s t ∈ F := by
    have hp := hU (blockBasis ⟨b,s⟩) (blockBasis ⟨b,t⟩)
    simpa only [assembledFromCoordinates, assembledCayley, assemble_apply_same, H] using hp
  have recoverH : recover (cayley H) = H := recover_cayley
    (((minus H).isUnit_iff_isUnit_det).mp (isUnit_plus_minus (hermitianOfReal_isHermitian _)).2)
  have hH (s t : Fin (blockSize b)) : H s t ∈ F := by
    rw [← recoverH]
    exact recover_entries_mem F _ hC s t
  have hm := chart_entries_mem F H hH j k
  change (z (blockCoordinateIndex b j k) : ℂ) ∈ F
  change chartCoordinates (chartMatrix ((coordinatesInBlocks z b).map Complex.ofReal))
    j k ∈ F at hm
  simpa only [chartCoordinates_chartMatrix, Matrix.map_apply,
    coordinatesInBlocks, Matrix.of_apply] using hm

end ZeroAA1
