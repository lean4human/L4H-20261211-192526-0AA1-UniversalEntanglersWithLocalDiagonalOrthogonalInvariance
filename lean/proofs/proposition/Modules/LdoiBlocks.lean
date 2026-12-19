import HermitianChart

open Matrix

namespace LdoiCayley

def blockSize (b : Fin 7) : ℕ := if b = 0 then 4 else 2

abbrev BlockIndex := Σ b : Fin 7, Fin (blockSize b)
abbrev PhysicalIndex := Fin 4 × Fin 4

def blockEdge : Fin 7 → PhysicalIndex :=
  ![(0,0), (0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def blockBasisPoint (b : Fin 7) (i : Fin (blockSize b)) : PhysicalIndex :=
  if hb : b = 0 then
    let a : Fin 4 := ⟨i.val, by simpa [blockSize, hb] using i.isLt⟩
    (a,a)
  else if i.val = 0 then blockEdge b else (blockEdge b).swap

def blockBasisMap (x : BlockIndex) : PhysicalIndex := blockBasisPoint x.1 x.2

private theorem blockBasisMap_bijective : Function.Bijective blockBasisMap := by
  classical
  constructor
  · change ∀ x y : BlockIndex, blockBasisMap x = blockBasisMap y → x = y
    decide +kernel
  · change ∀ p : PhysicalIndex, ∃ x : BlockIndex, blockBasisMap x = p
    decide +kernel

noncomputable def blockBasis : BlockIndex ≃ PhysicalIndex :=
  Equiv.ofBijective blockBasisMap blockBasisMap_bijective

theorem blockBasis_sameBlock (x y : BlockIndex) :
    x.1 = y.1 ↔
      ((blockBasis x).1 = (blockBasis x).2 ∧ (blockBasis y).1 = (blockBasis y).2) ∨
        blockBasis x = blockBasis y ∨ blockBasis x = (blockBasis y).swap := by
  change x.1 = y.1 ↔
    ((blockBasisMap x).1 = (blockBasisMap x).2 ∧ (blockBasisMap y).1 = (blockBasisMap y).2) ∨
      blockBasisMap x = blockBasisMap y ∨ blockBasisMap x = (blockBasisMap y).swap
  revert x y
  decide +kernel

noncomputable def assemble (M : ∀ b : Fin 7, Matrix (Fin (blockSize b)) (Fin (blockSize b)) ℂ) :
    Matrix PhysicalIndex PhysicalIndex ℂ :=
  Matrix.reindex blockBasis blockBasis (Matrix.blockDiagonal' M)

theorem assemble_apply_same
    (M : ∀ b : Fin 7, Matrix (Fin (blockSize b)) (Fin (blockSize b)) ℂ)
    (b : Fin 7) (i j : Fin (blockSize b)) :
    assemble M (blockBasis ⟨b,i⟩) (blockBasis ⟨b,j⟩) = M b i j := by
  simp [assemble, Matrix.reindex_apply]

theorem assemble_apply_ne
    (M : ∀ b : Fin 7, Matrix (Fin (blockSize b)) (Fin (blockSize b)) ℂ)
    {b c : Fin 7} (h : b ≠ c) (i : Fin (blockSize b)) (j : Fin (blockSize c)) :
    assemble M (blockBasis ⟨b,i⟩) (blockBasis ⟨c,j⟩) = 0 := by
  simpa [assemble, Matrix.reindex_apply] using Matrix.blockDiagonal'_apply_ne M i j h

theorem assemble_unitary
    (M : ∀ b : Fin 7, Matrix (Fin (blockSize b)) (Fin (blockSize b)) ℂ)
    (hM : ∀ b, (M b)ᴴ * M b = 1) :
    (assemble M)ᴴ * assemble M = 1 := by
  have hB : (Matrix.blockDiagonal' M)ᴴ * Matrix.blockDiagonal' M = 1 := by
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have he : (fun b => (M b)ᴴ * M b) = fun _ => 1 := funext hM
    rw [he]
    exact Matrix.blockDiagonal'_one
  let e := Matrix.reindexAlgEquiv ℂ ℂ blockBasis
  have hstar : (assemble M)ᴴ = e (Matrix.blockDiagonal' M)ᴴ := by
    ext i j
    rfl
  change (assemble M)ᴴ * e (Matrix.blockDiagonal' M) = 1
  rw [hstar, ← map_mul, hB, map_one]

private theorem sign_square (signs : Fin 4 → ℂ) (h : ∀ i, signs i = 1 ∨ signs i = -1)
    (i : Fin 4) : signs i * signs i = 1 := by
  rcases h i with h | h <;> simp [h]

private theorem pairSign_same {p q : PhysicalIndex} (signs : Fin 4 → ℂ)
    (hs : ∀ i, signs i = 1 ∨ signs i = -1)
    (hpq : (p.1 = p.2 ∧ q.1 = q.2) ∨ p = q ∨ p = q.swap) :
    (signs p.1 * signs p.2) * (signs q.1 * signs q.2) = 1 := by
  rcases hpq with ⟨hp,hq⟩ | hp | hp
  · rw [hp, hq, sign_square signs hs, sign_square signs hs, one_mul]
  · subst q
    calc
      _ = (signs p.1 * signs p.1) * (signs p.2 * signs p.2) := by ring
      _ = 1 := by rw [sign_square signs hs, sign_square signs hs, one_mul]
  · subst p
    calc
      _ = (signs q.1 * signs q.1) * (signs q.2 * signs q.2) := by
        dsimp
        ring
      _ = 1 := by rw [sign_square signs hs, sign_square signs hs, one_mul]

theorem assemble_sign_invariant
    (M : ∀ b : Fin 7, Matrix (Fin (blockSize b)) (Fin (blockSize b)) ℂ)
    (signs : Fin 4 → ℂ) (hs : ∀ i, signs i = 1 ∨ signs i = -1)
    (p q : PhysicalIndex) :
    (signs p.1 * signs p.2) * assemble M p q * (signs q.1 * signs q.2) = assemble M p q := by
  obtain ⟨⟨b,i⟩, rfl⟩ := blockBasis.surjective p
  obtain ⟨⟨c,j⟩, rfl⟩ := blockBasis.surjective q
  by_cases h : b = c
  · have hpq := (blockBasis_sameBlock ⟨b,i⟩ ⟨c,j⟩).mp h
    rw [mul_right_comm, pairSign_same signs hs hpq, one_mul]
  · rw [assemble_apply_ne M h, mul_zero, zero_mul]

noncomputable def assembledCayley
    (z : ∀ b : Fin 7, Matrix (Fin (blockSize b)) (Fin (blockSize b)) ℝ) :
    Matrix PhysicalIndex PhysicalIndex ℂ :=
  assemble (fun b => cayley (hermitianOfReal (z b)))

theorem assembledCayley_admissible
    (z : ∀ b : Fin 7, Matrix (Fin (blockSize b)) (Fin (blockSize b)) ℝ) :
    (assembledCayley z)ᴴ * assembledCayley z = 1 ∧
      ∀ signs : Fin 4 → ℂ, (∀ i, signs i = 1 ∨ signs i = -1) →
        ∀ p q : PhysicalIndex,
          (signs p.1 * signs p.2) * assembledCayley z p q * (signs q.1 * signs q.2) =
            assembledCayley z p q := by
  exact ⟨assemble_unitary _ (fun b => (cayley_unitary (hermitianOfReal_isHermitian (z b))).1),
    assemble_sign_invariant _⟩

/-- Each local slot points to the global real-coordinate index.
    The diagonal slots precede the real and imaginary slots for the ordered upper pairs. -/
def blockCoordinateIndex (b : Fin 7) (i j : Fin (blockSize b)) : Fin 40 :=
  if hb : b = 0 then
    let i₄ : Fin 4 := ⟨i.val, by simpa [blockSize, hb] using i.isLt⟩
    let j₄ : Fin 4 := ⟨j.val, by simpa [blockSize, hb] using j.isLt⟩
    let slots : Matrix (Fin 4) (Fin 4) (Fin 16) :=
      !![0, 4, 6, 8; 5, 1, 10, 12; 7, 11, 2, 14; 9, 13, 15, 3]
    ⟨(slots i₄ j₄).val, by omega⟩
  else
    let i₂ : Fin 2 := ⟨i.val, by simpa [blockSize, hb] using i.isLt⟩
    let j₂ : Fin 2 := ⟨j.val, by simpa [blockSize, hb] using j.isLt⟩
    let slots : Matrix (Fin 2) (Fin 2) (Fin 4) := !![0, 2; 3, 1]
    ⟨16 + 4 * (b.val - 1) + (slots i₂ j₂).val, by omega⟩

abbrev CoordinateSlot := Σ b : Fin 7, Fin (blockSize b) × Fin (blockSize b)

def coordinateSlotMap (x : CoordinateSlot) : Fin 40 :=
  blockCoordinateIndex x.1 x.2.1 x.2.2

private theorem coordinateSlotMap_bijective : Function.Bijective coordinateSlotMap := by
  classical
  constructor
  · change ∀ x y : CoordinateSlot, coordinateSlotMap x = coordinateSlotMap y → x = y
    decide +kernel
  · change ∀ t : Fin 40, ∃ x : CoordinateSlot, coordinateSlotMap x = t
    decide +kernel

noncomputable def coordinateOrder : CoordinateSlot ≃ Fin 40 :=
  Equiv.ofBijective coordinateSlotMap coordinateSlotMap_bijective

def coordinatesInBlocks {K : Type*} (z : Fin 40 → K) (b : Fin 7) :
    Matrix (Fin (blockSize b)) (Fin (blockSize b)) K :=
  Matrix.of fun i j => z (blockCoordinateIndex b i j)

noncomputable def assembledFromCoordinates (z : Fin 40 → ℝ) :
    Matrix PhysicalIndex PhysicalIndex ℂ :=
  assembledCayley (coordinatesInBlocks z)

theorem assembledFromCoordinates_admissible (z : Fin 40 → ℝ) :
    (assembledFromCoordinates z)ᴴ * assembledFromCoordinates z = 1 ∧
      ∀ signs : Fin 4 → ℂ, (∀ i, signs i = 1 ∨ signs i = -1) →
        ∀ p q : PhysicalIndex,
          (signs p.1 * signs p.2) * assembledFromCoordinates z p q * (signs q.1 * signs q.2) =
            assembledFromCoordinates z p q :=
  assembledCayley_admissible _

end LdoiCayley
