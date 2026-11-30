import IndependentControls

/-! The first two examples check the types of the actual registered inputs. -/
example : OMA.R_Green26_green_26_variants_open_R1.H3 := OMA.solution

example : OMA.R_Green26_green_26_variants_open_R1.H2 ↔
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ C : ℕ, ∀ n : ℕ,
      ∀ B : Fin C → Matrix (Fin n) (Fin n) (ZMod p), (∀ i, IsUnit (B i).det) →
        ∃ σ : Fin (p - 1) × Fin n ↪ Fin C × Fin n,
          (Matrix.of fun r c : Fin (p - 1) × Fin n => B (σ c).1 r.2 (σ c).2).permanent ≠ 0 :=
  Iff.rfl

#print axioms Green26.green_26
#print axioms Green26.green_26.variants.yu25
#print axioms Green26.green_26.variants.alm91
#print axioms Green26.green_26.variants.open
