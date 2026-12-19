import ActivePattern
import IncidenceCore

open Matrix Finset

namespace ZeroAA1

private theorem productVector_scale {d : ℕ}
    {x y X Y : Fin d → ℂ} {c e : ℂ}
    (hx : ∀ i, x i = c * X i) (hy : ∀ i, y i = e * Y i) :
    productVector x y = (c * e) • productVector X Y := by
  funext p
  change x p.1 * y p.2 = c * e * (X p.1 * Y p.2)
  rw [hx, hy]
  ring

private theorem normalizedFactor_mem (F : IntermediateField GaussianRational ℂ)
    {d : ℕ} {I : Finset (Fin d)} {pivot : Fin d} (u : ↥(I.erase pivot) → ℂ)
    (h : ∀ i, u i ∈ F) (i : Fin d) : normalizedFactor I pivot u i ∈ F := by
  unfold normalizedFactor
  split
  · exact F.one_mem
  · split
    · exact h _
    · exact F.zero_mem

/-- Any four-dimensional block unitary carrying a nonzero product vector
to a product vector has all its entries in a field with fewer than forty
complex generators over the Gaussian rationals. -/
theorem normalized_incidence_small_field
    (U : Matrix (Coordinate 4) (Coordinate 4) ℂ) (hU : Uᴴ * U = 1)
    (hu : ∀ i j, ¬sameBlock i j → U i j = 0)
    (x y a b : Fin 4 → ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (heq : U *ᵥ productVector x y = productVector a b) :
    ∃ parameters : Finset ℂ, parameters.card < 40 ∧
      ∀ i j, U i j ∈ IntermediateField.adjoin GaussianRational (parameters : Set ℂ) := by
  classical
  have hOut : productVector a b ≠ 0 := by
    intro hz
    apply productVector_ne_zero hx hy
    calc
      productVector x y = Uᴴ *ᵥ (U *ᵥ productVector x y) := by
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      _ = 0 := by rw [heq, hz, Matrix.mulVec_zero]
  have ha : a ≠ 0 := by
    intro h
    apply hOut
    funext i
    simp [h, productVector]
  have hb : b ≠ 0 := by
    intro h
    apply hOut
    funext i
    simp [h, productVector]
  let I := coordinateSupport x
  let J := coordinateSupport y
  let I' := coordinateSupport a
  let J' := coordinateSupport b
  have hI : I.Nonempty := coordinateSupport_nonempty hx
  have hJ : J.Nonempty := coordinateSupport_nonempty hy
  have hI' : I'.Nonempty := coordinateSupport_nonempty ha
  have hJ' : J'.Nonempty := coordinateSupport_nonempty hb
  have hpattern : activeCoords I J = activeCoords I' J' :=
    activeCoords_eq_of_unitary_mulVec_product U hU hu x y a b
      (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using heq)
  obtain ⟨ix,hix⟩ := hI
  obtain ⟨iy,hiy⟩ := hJ
  obtain ⟨ia,hia⟩ := hI'
  obtain ⟨ib,hib⟩ := hJ'
  obtain ⟨u,_,hX⟩ := exists_normalizedFactor x rfl hix
  obtain ⟨v,_,hY⟩ := exists_normalizedFactor y rfl hiy
  obtain ⟨r,_,hA⟩ := exists_normalizedFactor a rfl hia
  obtain ⟨s,_,hB⟩ := exists_normalizedFactor b rfl hib
  let z := productVector (normalizedFactor I ix u) (normalizedFactor J iy v)
  let w := productVector (normalizedFactor I' ia r) (normalizedFactor J' ib s)
  let scale := (x ix * y iy)⁻¹ * (a ia * b ib)
  have hscaleInput : x ix * y iy ≠ 0 :=
    mul_ne_zero (mem_coordinateSupport.mp hix) (mem_coordinateSupport.mp hiy)
  have hz : productVector x y = (x ix * y iy) • z := productVector_scale hX hY
  have hw : productVector a b = (a ia * b ib) • w := productVector_scale hA hB
  have hnorm : U *ᵥ z = scale • w := by
    rw [hz, hw, Matrix.mulVec_smul] at heq
    calc
      U *ᵥ z = (x ix * y iy)⁻¹ • ((x ix * y iy) • (U *ᵥ z)) := by
        rw [smul_smul, inv_mul_cancel₀ hscaleInput, one_smul]
      _ = scale • w := by rw [heq, smul_smul]
  let T := ((↥(I.erase ix) ⊕ ↥(J.erase iy)) ⊕ (↥(I'.erase ia) ⊕ ↥(J'.erase ib))) ⊕ Unit
  let value : T → ℂ := Sum.elim (Sum.elim (Sum.elim u v) (Sum.elim r s)) fun _ => scale
  let base := Finset.univ.image value
  let F := IntermediateField.adjoin GaussianRational (base : Set ℂ)
  have hbase (t : T) : value t ∈ base := Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have hval (t : T) : value t ∈ F := IntermediateField.subset_adjoin _ _ (hbase t)
  have hbaseSize : base.card ≤
      productSupportDimension I J + productSupportDimension I' J' + 1 := by
    have h := Finset.card_image_le (s := (Finset.univ : Finset T)) (f := value)
    simpa only [Finset.card_univ, T, Fintype.card_sum, Fintype.card_unit,
      card_normalizedFactor_coordinates hix, card_normalizedFactor_coordinates hiy,
      card_normalizedFactor_coordinates hia, card_normalizedFactor_coordinates hib,
      productSupportDimension] using h
  have hzF (i : Coordinate 4) : z i ∈ F :=
    F.mul_mem
      (normalizedFactor_mem F u (fun j => hval (.inl (.inl (.inl j)))) i.1)
      (normalizedFactor_mem F v (fun j => hval (.inl (.inl (.inr j)))) i.2)
  have hwF (i : Coordinate 4) : w i ∈ F :=
    F.mul_mem
      (normalizedFactor_mem F r (fun j => hval (.inl (.inr (.inl j)))) i.1)
      (normalizedFactor_mem F s (fun j => hval (.inl (.inr (.inr j)))) i.2)
  have hex (i : ↥(activeCoords I J)) :
      ∃ j, sameBlock i.val j ∧ productVector x y j ≠ 0 :=
    (mem_activeCoords_iff_exists_nonzero_in_block x y i.val).mp i.property
  choose jPivot hPivot using hex
  let pivot (i : Coordinate 4) : Option (Coordinate 4) :=
    if hi : i ∈ activeCoords I J then some (jPivot ⟨i,hi⟩) else none
  have hp (i j : Coordinate 4) (h : pivot i = some j) :
      (i,j) ∈ allowedEntries 4 ∧ z j ≠ 0 := by
    by_cases hi : i ∈ activeCoords I J
    · have hj : jPivot ⟨i,hi⟩ = j := by simpa [pivot, hi] using h
      have ⟨hblock, hn⟩ := hPivot ⟨i,hi⟩
      rw [hj] at hblock hn
      refine ⟨mem_allowedEntries.mpr hblock, ?_⟩
      intro hz0
      apply hn
      rw [hz, Pi.smul_apply, hz0, smul_zero]
    · simp [pivot, hi] at h
  have hrows : Finset.univ.filter (fun i => ∃ j, pivot i = some j) = activeCoords I J := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ activeCoords I J
    · exact ⟨fun _ => hi, fun _ => ⟨jPivot ⟨i,hi⟩, by simp [pivot,hi]⟩⟩
    · simp [pivot,hi]
  have hbudget : base.card < (Finset.univ.filter fun i => ∃ j, pivot i = some j).card := by
    rw [hrows]
    have h := compatible_productSupportDimension_bound (by decide : 4 ≤ 4)
      ⟨ix,hix⟩ ⟨iy,hiy⟩ ⟨ia,hia⟩ ⟨ib,hib⟩ hpattern
    omega
  obtain ⟨parameters,hlt,hparams⟩ :=
    small_field_of_row_incidence (K := GaussianRational) (allowedEntries 4) U
      (fun i j h => hu i j (fun h' => h (mem_allowedEntries.mpr h'))) z w scale pivot
      base (hbase (.inr ())) hzF hwF hp hbudget hnorm
  rw [card_allowedEntries_four] at hlt
  exact ⟨parameters,hlt,hparams⟩

end ZeroAA1
