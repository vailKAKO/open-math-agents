import SquarefreeFuglede

/-!
Check the imported H1 and H2 against the native clauses of the proof.
Each square-free theorem below keeps the entire native conclusion.
-/

namespace FugledeSquarefreeConsumer

open FugledePrimePower FugledeSquarefree Finset

theorem exact_H2 :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ (N : ℕ) (_ : NeZero N), CommonAt N := Iff.rfl

theorem exact_H1 :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 ↔
      ∀ (N : ℕ) (_ : NeZero N), IndividualAt N := Iff.rfl

theorem native_H2_squarefree :
    ∀ (N : ℕ) (_ : NeZero N), Squarefree N →
    ∀ (m : ℕ), 0 < m →
      ∀ (Λ : Finset (ZMod N)) (ℬ : Finset (Finset (ZMod N))),
        Λ.card = m →
        (∀ S ∈ ℬ, S.card = m ∧
          ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ →
            ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I *
              (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (k.val : ℝ) / (N : ℝ))) = 0) →
        ∃ B : Finset (ZMod N), ∀ S ∈ ℬ, ∀ x : ZMod N,
          ∃! q : {k // k ∈ S} × {b // b ∈ B}, q.1.1 + q.2.1 = x :=
  fun N inst hs => @squarefree_common N inst hs

theorem native_H1_squarefree :
    ∀ (N : ℕ) (_ : NeZero N), Squarefree N →
    ∀ W K : Finset (ZMod N), 0 < W.card → K.card = W.card →
      (∀ ξ₁ ∈ K, ∀ ξ₂ ∈ K, ξ₁ ≠ ξ₂ →
        ∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I *
          (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * (w.val : ℝ) / (N : ℝ))) = 0) →
      ∃ C : Finset (ZMod N), ∀ x : ZMod N,
        ∃! q : {w // w ∈ W} × {c // c ∈ C}, q.1.1 + q.2.1 = x :=
  fun N inst hs => @squarefree_individual N inst hs

/-- The fallback has a native input with positive prescribed size and no
divisibility of the modulus. -/
theorem empty_family_without_divisibility :
    let K : Finset (ZMod 6) := {0, 1, 2, 3}
    K.card = 4 ∧ ¬4 ∣ 6 ∧ canonicalComplement 6 4 = ∅ ∧
      ∃ C : Finset (ZMod 6), ∀ W ∈ (∅ : Finset (Finset (ZMod 6))), TilesWith W C := by
  let K : Finset (ZMod 6) := {0, 1, 2, 3}
  have hK : K.card = 4 := by decide
  have hnd : ¬4 ∣ 6 := by decide
  refine ⟨hK, hnd, dif_neg hnd, ?_⟩
  have hs : Squarefree (6 : ℕ) :=
    Nat.squarefree_mul_iff.mpr ⟨show Nat.Coprime 2 3 by decide,
      (Nat.prime_iff.mp Nat.prime_two).squarefree, (Nat.prime_iff.mp Nat.prime_three).squarefree⟩
  exact native_H2_squarefree 6 (by infer_instance) hs 4 (by decide)
    K ∅ hK (fun W hW => (notMem_empty W hW).elim)

theorem modulus_one : CommonAt 1 :=
  squarefree_common 1 squarefree_one

end FugledeSquarefreeConsumer

#print axioms FugledeSquarefreeConsumer.exact_H2
#print axioms FugledeSquarefreeConsumer.exact_H1
#print axioms FugledeSquarefreeConsumer.native_H2_squarefree
#print axioms FugledeSquarefreeConsumer.native_H1_squarefree
#print axioms FugledeSquarefreeConsumer.empty_family_without_divisibility
#print axioms FugledeSquarefreeConsumer.modulus_one
