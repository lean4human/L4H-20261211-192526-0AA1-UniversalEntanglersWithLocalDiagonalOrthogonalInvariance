import Mathlib

def wishpool_target_prop : Prop :=
  ∃ d : ℕ, 0 < d ∧
    ∃ U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      U.conjTranspose * U = 1 ∧
      (∀ signs : Fin d → ℂ,
        (∀ i, signs i = 1 ∨ signs i = -1) →
        ∀ p q : Fin d × Fin d,
          (signs p.1 * signs p.2) * U p q * (signs q.1 * signs q.2) = U p q) ∧
      (∀ x y : Fin d → ℂ, x ≠ 0 → y ≠ 0 →
        ¬ ∃ a b : Fin d → ℂ, ∀ p : Fin d × Fin d,
          Finset.univ.sum (fun q : Fin d × Fin d => U p q * (x q.1 * y q.2)) =
            a p.1 * b p.2)
