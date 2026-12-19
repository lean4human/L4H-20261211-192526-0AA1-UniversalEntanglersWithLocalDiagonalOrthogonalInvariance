import ProductSupport

open Finset

namespace ZeroAA1

abbrev Coordinate (d : ℕ) := Fin d × Fin d

instance {d : ℕ} (p q : Coordinate d) : Decidable (sameBlock p q) :=
  inferInstanceAs (Decidable ((p.1 = p.2 ∧ q.1 = q.2) ∨ p = q ∨ p = q.swap))

/-- Matrix coordinates allowed by the diagonal sign symmetry. -/
def allowedEntries (d : ℕ) : Finset (Coordinate d × Coordinate d) :=
  univ.filter fun e => sameBlock e.1 e.2

theorem mem_allowedEntries {d : ℕ} {p q : Coordinate d} :
    (p,q) ∈ allowedEntries d ↔ sameBlock p q := by
  simp [allowedEntries]

theorem card_allowedEntries_four : (allowedEntries 4).card = 40 := by
  decide

/-- One pivot-column entry is eliminated in each active row. -/
def eliminatedEntries {d : ℕ} (I J : Finset (Fin d))
    (pivot : ↥(activeCoords I J) → Coordinate d) : Finset (Coordinate d × Coordinate d) :=
  (activeCoords I J).attach.image fun p => (p.val,pivot p)

def freeEntries {d : ℕ} (I J : Finset (Fin d))
    (pivot : ↥(activeCoords I J) → Coordinate d) : Finset (Coordinate d × Coordinate d) :=
  allowedEntries d \ eliminatedEntries I J pivot

theorem card_eliminatedEntries {d : ℕ} (I J : Finset (Fin d))
    (pivot : ↥(activeCoords I J) → Coordinate d) :
    (eliminatedEntries I J pivot).card = (activeCoords I J).card := by
  unfold eliminatedEntries
  rw [Finset.card_image_of_injective _ (fun p q h => Subtype.ext (congrArg Prod.fst h)),
    Finset.card_attach]

theorem eliminatedEntries_subset_allowedEntries {d : ℕ} {I J : Finset (Fin d)}
    {pivot : ↥(activeCoords I J) → Coordinate d}
    (hp : ∀ p, sameBlock p.val (pivot p)) :
    eliminatedEntries I J pivot ⊆ allowedEntries d := by
  intro e he
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
  exact mem_allowedEntries.mpr (hp p)

theorem card_freeEntries {d : ℕ} {I J : Finset (Fin d)}
    {pivot : ↥(activeCoords I J) → Coordinate d} (hp : ∀ p, sameBlock p.val (pivot p)) :
    (freeEntries I J pivot).card = (allowedEntries d).card - (activeCoords I J).card := by
  rw [freeEntries, Finset.card_sdiff_of_subset (eliminatedEntries_subset_allowedEntries hp),
    card_eliminatedEntries]

/-- At dimension four the normalized product factors, scalar, and free
matrix entries require fewer than the forty ambient coordinates. -/
theorem card_incidence_generators_four {I J I' J' : Finset (Fin 4)}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hI' : I'.Nonempty) (hJ' : J'.Nonempty)
    (hpattern : activeCoords I J = activeCoords I' J')
    {pivot : ↥(activeCoords I J) → Coordinate 4} (hp : ∀ p, sameBlock p.val (pivot p)) :
    (freeEntries I J pivot).card + productSupportDimension I J +
      productSupportDimension I' J' + 1 < 40 := by
  have hN := Finset.card_le_card (eliminatedEntries_subset_allowedEntries hp)
  rw [card_eliminatedEntries, card_allowedEntries_four] at hN
  rw [card_freeEntries hp, card_allowedEntries_four]
  exact incidenceParameterCount_lt (by decide : 4 ≤ 4) 40 hI hJ hI' hJ' hpattern hN

end ZeroAA1
