import Mathlib

namespace Unit08.Erdos1070

abbrev CertificateRow := ℤ × Finset (Fin 29) × Finset (Fin 29)

/-- The independent-set inequalities and congruences with specified integer coefficients. -/
def NumericalCertificate (d n : ℤ) : Prop :=
  ∃ p : Fin 29 → ℂ, ∃ C : List CertificateRow,
    (∀ r ∈ C, ∃ a b : ℂ, ‖a‖ = 1 ∧
      (r.2.1.image (fun i ↦ a * p i + b) = r.2.2.image p ∨
        r.2.1.image (fun i ↦ a * star (p i) + b) = r.2.2.image p)) ∧
    0 < d ∧ 0 < n ∧
    ∀ I : Finset (Fin 29), (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≠ 1) →
      n * (if 0 ∈ I then 1 else 0) ≤ d +
        (C.map fun r ↦ r.1 * ((if r.2.1 ⊆ I then 1 else 0) -
          (if r.2.2 ⊆ I then 1 else 0))).sum

end Unit08.Erdos1070
