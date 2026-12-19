import SupportCount

open Finset

namespace ZeroAA1

variable {d : ℕ}

def coordinateSupport {K : Type*} [Zero K] [DecidableEq K] (x : Fin d → K) : Finset (Fin d) :=
  univ.filter fun i => x i ≠ 0

theorem mem_coordinateSupport {K : Type*} [Zero K] [DecidableEq K]
    {x : Fin d → K} {i : Fin d} : i ∈ coordinateSupport x ↔ x i ≠ 0 := by
  simp [coordinateSupport]

theorem coordinateSupport_nonempty {K : Type*} [Zero K] [DecidableEq K]
    {x : Fin d → K} (hx : x ≠ 0) : (coordinateSupport x).Nonempty := by
  by_contra hempty
  apply hx
  funext i
  by_contra hi
  exact hempty ⟨i, mem_coordinateSupport.mpr hi⟩

/-- Projective coordinates with the selected pivot coordinate set to one. -/
def normalizedFactor {K : Type*} [Zero K] [One K]
    (I : Finset (Fin d)) (pivot : Fin d) (u : ↥(I.erase pivot) → K) (i : Fin d) : K :=
  if i = pivot then 1 else if hi : i ∈ I.erase pivot then u ⟨i,hi⟩ else 0

@[simp] theorem normalizedFactor_pivot {K : Type*} [Zero K] [One K]
    (I : Finset (Fin d)) (pivot : Fin d) (u : ↥(I.erase pivot) → K) :
    normalizedFactor I pivot u pivot = 1 := by
  simp [normalizedFactor]

theorem normalizedFactor_eq_of_mem_erase {K : Type*} [Zero K] [One K]
    {I : Finset (Fin d)} {pivot i : Fin d} (u : ↥(I.erase pivot) → K)
    (hi : i ∈ I.erase pivot) : normalizedFactor I pivot u i = u ⟨i,hi⟩ := by
  simp [normalizedFactor, (mem_erase.mp hi).1, hi]

theorem exists_normalizedFactor {K : Type*} [Field K] [DecidableEq K]
    (x : Fin d → K) {I : Finset (Fin d)} (hI : coordinateSupport x = I)
    {pivot : Fin d} (hp : pivot ∈ I) :
    ∃ u : ↥(I.erase pivot) → K,
      (∀ i, u i ≠ 0) ∧ ∀ i, x i = x pivot * normalizedFactor I pivot u i := by
  have hp0 : x pivot ≠ 0 := mem_coordinateSupport.mp (hI ▸ hp)
  let u : ↥(I.erase pivot) → K := fun i => x i / x pivot
  refine ⟨u, ?_, ?_⟩
  · intro i
    have hi : x i ≠ 0 := mem_coordinateSupport.mp (hI ▸ (mem_erase.mp i.property).2)
    exact div_ne_zero hi hp0
  · intro i
    by_cases hi : i = pivot
    · subst i
      simp
    · by_cases hmem : i ∈ I.erase pivot
      · rw [normalizedFactor_eq_of_mem_erase u hmem]
        dsimp only [u]
        field_simp
      · have hx0 : x i = 0 := by
          by_contra hx
          exact hmem (mem_erase.mpr ⟨hi, hI ▸ mem_coordinateSupport.mpr hx⟩)
        simp [normalizedFactor, hi, hmem, hx0]

theorem card_normalizedFactor_coordinates {I : Finset (Fin d)} {pivot : Fin d}
    (hp : pivot ∈ I) : Fintype.card ↥(I.erase pivot) = I.card-1 := by
  rw [Fintype.card_coe, card_erase_of_mem hp]

/-- The diagonal forms one block, and each off-diagonal pair is grouped
with its reversed orientation. -/
def sameBlock (p q : Fin d × Fin d) : Prop :=
  (p.1 = p.2 ∧ q.1 = q.2) ∨ p = q ∨ p = q.swap

theorem mem_activeCoords_iff_exists_nonzero_in_block
    {K : Type*} [Field K] [DecidableEq K] (x y : Fin d → K) (p : Fin d × Fin d) :
    p ∈ activeCoords (coordinateSupport x) (coordinateSupport y) ↔
      ∃ q : Fin d × Fin d, sameBlock p q ∧ x q.1 * y q.2 ≠ 0 := by
  rw [mem_activeCoords]
  rcases p with ⟨i,j⟩
  change (i = j ∧ (coordinateSupport x ∩ coordinateSupport y).Nonempty) ∨
      (i ≠ j ∧ ((i ∈ coordinateSupport x ∧ j ∈ coordinateSupport y) ∨
        (j ∈ coordinateSupport x ∧ i ∈ coordinateSupport y))) ↔ _
  simp only [mem_coordinateSupport]
  constructor
  · rintro (⟨rfl,⟨k,hk⟩⟩ | ⟨_,h | h⟩)
    · have ⟨hx,hy⟩ := mem_inter.mp hk
      exact ⟨(k,k), Or.inl ⟨rfl,rfl⟩,
        mul_ne_zero (mem_coordinateSupport.mp hx) (mem_coordinateSupport.mp hy)⟩
    · exact ⟨(i,j), Or.inr (Or.inl rfl), mul_ne_zero h.1 h.2⟩
    · exact ⟨(j,i), Or.inr (Or.inr rfl), mul_ne_zero h.1 h.2⟩
  · rintro ⟨⟨k,l⟩, hblock, hp⟩
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hp
    rcases hblock with h | h | h
    · obtain ⟨hij,hkl⟩ := h
      change k = l at hkl
      subst l
      exact Or.inl ⟨hij,⟨k,mem_inter.mpr ⟨mem_coordinateSupport.mpr hx,
        mem_coordinateSupport.mpr hy⟩⟩⟩
    · cases h
      by_cases heq : i = j
      · subst j
        exact Or.inl ⟨rfl,⟨i,mem_inter.mpr ⟨mem_coordinateSupport.mpr hx,
          mem_coordinateSupport.mpr hy⟩⟩⟩
      · exact Or.inr ⟨heq, Or.inl ⟨hx,hy⟩⟩
    · change (i,j) = (l,k) at h
      cases h
      by_cases heq : i = j
      · subst j
        exact Or.inl ⟨rfl,⟨i,mem_inter.mpr ⟨mem_coordinateSupport.mpr hx,
          mem_coordinateSupport.mpr hy⟩⟩⟩
      · exact Or.inr ⟨heq, Or.inr ⟨hx,hy⟩⟩

theorem incidenceParameterCount_lt (hd : 4 ≤ d) (N : ℕ)
    {I J I' J' : Finset (Fin d)} (hI : I.Nonempty) (hJ : J.Nonempty)
    (hI' : I'.Nonempty) (hJ' : J'.Nonempty)
    (hpattern : activeCoords I J = activeCoords I' J') (hN : (activeCoords I J).card ≤ N) :
    N - (activeCoords I J).card + productSupportDimension I J +
      productSupportDimension I' J' + 1 < N := by
  have h := compatible_productSupportDimension_bound hd hI hJ hI' hJ' hpattern
  omega

end ZeroAA1
