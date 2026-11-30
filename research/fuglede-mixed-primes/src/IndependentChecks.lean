import MixedPrimeFuglede

/-! Verify boundary cases and an empty family with a colliding projected spectrum. -/

namespace FugledeMixedPrimeReview

open FugledeMixedPrime FugledePrimePower Finset

theorem exact_common_type :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ (N : ℕ), NeZero N → ∀ size : ℕ, 0 < size → CommonFamilyAtSize N size :=
  registered_commonAtSize

private theorem three_is_allowed (size : ℕ) (h : ¬ 3 ∣ size) :
    ∀ q ∈ ([3] : List ℕ), q.Prime ∧ 3 ≤ q ∧ q ≠ 2 ∧ ¬ q ∣ size := by
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact ⟨Nat.prime_three, le_rfl, by decide, h⟩

theorem base_modulus_one :
    CommonFamilyAtSize 3 1 :=
  commonFamily_mixedPrimes 2 0 1 Nat.prime_two (by decide) [3] (by decide)
    (three_is_allowed 1 (by decide))

theorem two_removed_primes :
    CommonFamilyAtSize 120 4 := by
  apply commonFamily_mixedPrimes 2 3 4 Nat.prime_two (by decide) [3, 5] (by decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> decide

/-- The quotient cardinality is not known when the family is empty, even
with positive native cardinality and a removable odd prime. -/
theorem empty_family_with_collision :
    let K : Finset (ZMod 24) := {0, 8}
    K.card = 2 ∧ (K.image (FugledeAudit.reducePrimeFactor 3 8)).card = 1 ∧
      ∃ C : Finset (ZMod 24),
        ∀ W ∈ (∅ : Finset (Finset (ZMod 24))), TilesWith W C := by
  let K : Finset (ZMod 24) := {0, 8}
  let π := FugledeAudit.reducePrimeFactor 3 8
  have hK : K.card = 2 := by decide
  have h0 : π (0 : ZMod 24) = 0 := map_zero π
  have h8 : π (8 : ZMod 24) = 0 := (map_natCast π 8).trans (ZMod.natCast_self 8)
  have hKπ : (K.image π).card = 1 := by
    simp only [K, image_insert, image_singleton, h0, h8, insert_eq_of_mem (mem_singleton_self _),
      card_singleton]
  refine ⟨hK, hKπ, ?_⟩
  exact commonFamily_mixedPrimes 2 3 2 Nat.prime_two (by decide) [3] (by decide)
    (three_is_allowed 2 (by decide)) K ∅ hK (fun W hW => (notMem_empty W hW).elim)

end FugledeMixedPrimeReview

#print axioms FugledeMixedPrimeReview.exact_common_type
#print axioms FugledeMixedPrimeReview.base_modulus_one
#print axioms FugledeMixedPrimeReview.two_removed_primes
#print axioms FugledeMixedPrimeReview.empty_family_with_collision
