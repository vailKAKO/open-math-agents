import FrozenWindowMoments

/-!
# Pairs and occupancy in the native Erdős 912 quotient fibres

The multiplicity, finite windows and binomial moment are from the frozen
Erdős 912 moment criterion. The auxiliary tail leaves the upper endpoint
at the native bound j ≤ n.
-/

open Finset Erdos912WindowMoments

namespace Erdos912PrimeCollisionTail

noncomputable def tailBins (a : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n + 1)).filter fun j => a * scale n < (j : ℝ)

noncomputable def tailCollision (a : ℝ) (n : ℕ) : ℝ :=
  binomialMoment (tailBins a n) (primeMultiplicity n) 1 / scale n

private def largePrimes (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun p => p.Prime ∧ n < p * p

noncomputable def tailOccupied (a : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact ((largePrimes n).image fun p => n / p).filter fun j => a * scale n < (j : ℝ)

noncomputable def tailPrimes (a : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (largePrimes n).filter fun p => a * scale n < ((n / p : ℕ) : ℝ)

theorem mem_primeFibre_iff {n j p : ℕ} :
    p ∈ primeFibre n j ↔ p ≤ n ∧ p.Prime ∧ n < p * p ∧ n / p = j := by
  change p ∈ (largePrimes n).filter (fun p => n / p = j) ↔ _
  simp only [largePrimes, mem_filter, mem_range, Nat.lt_succ_iff, and_assoc]

def orderedPairs (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  (P ×ˢ P).filter fun pq => pq.1 < pq.2

private theorem card_orderedPairs (P : Finset ℕ) :
    (orderedPairs P).card = P.card.choose 2 := by
  rw [← card_powersetCard]
  refine card_bij (fun pq _ => {pq.1, pq.2}) ?_ ?_ ?_
  · intro pq hpq
    obtain ⟨hp, hq⟩ := mem_product.mp (mem_filter.mp hpq).1
    refine mem_powersetCard.mpr ⟨?_, card_eq_two.mpr ⟨pq.1, pq.2, (mem_filter.mp hpq).2.ne, rfl⟩⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  · rintro ⟨p, q⟩ hpq ⟨r, s⟩ hrs he
    have hp : p = r ∨ p = s := by
      have h : p ∈ ({r, s} : Finset ℕ) := he ▸ (mem_insert_self p {q})
      simpa using h
    have hq : q = r ∨ q = s := by
      have h : q ∈ ({r, s} : Finset ℕ) := he ▸ mem_insert_of_mem (mem_singleton_self q)
      simpa using h
    have hpqlt : p < q := (mem_filter.mp hpq).2
    have hrslt : r < s := (mem_filter.mp hrs).2
    exact Prod.ext (by omega) (by omega)
  · intro S hS
    obtain ⟨hP, hcard⟩ := mem_powersetCard.mp hS
    obtain ⟨p, q, hne, rfl⟩ := card_eq_two.mp hcard
    have hp : p ∈ P := hP (mem_insert_self p {q})
    have hq : q ∈ P := hP (mem_insert_of_mem (mem_singleton_self q))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, hlt⟩, rfl⟩
    · exact ⟨(q, p), mem_filter.mpr ⟨mem_product.mpr ⟨hq, hp⟩, hlt⟩, pair_comm q p⟩

theorem second_moment_eq_pairs (n : ℕ) (I : Finset ℕ) :
    binomialMoment I (primeMultiplicity n) 1 =
      ((I.biUnion fun j => orderedPairs (primeFibre n j)).card : ℝ) := by
  rw [Finset.card_biUnion]
  · simp [binomialMoment, primeMultiplicity, card_orderedPairs]
  · intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro pq hj hk
    have hj' := (mem_primeFibre_iff.mp (mem_product.mp (mem_filter.mp hj).1).1).2.2.2
    have hk' := (mem_primeFibre_iff.mp (mem_product.mp (mem_filter.mp hk).1).1).2.2.2
    exact hjk (hj'.symm.trans hk')

theorem tailOccupied_eq (a : ℝ) (n : ℕ) :
    tailOccupied a n = (tailBins a n).filter (fun j => 0 < primeMultiplicity n j) := by
  classical
  ext j
  constructor
  · intro hj
    obtain ⟨himage, hcut⟩ := mem_filter.mp hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp himage
    obtain ⟨hn, hprime, hsq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _)), hcut⟩,
      card_pos.mpr ⟨p, mem_primeFibre_iff.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hn), hprime, hsq, rfl⟩⟩⟩
  · intro hj
    obtain ⟨hbin, hcard⟩ := mem_filter.mp hj
    obtain ⟨p, hp⟩ := card_pos.mp hcard
    obtain ⟨hn, hprime, hsq, hquot⟩ := mem_primeFibre_iff.mp hp
    have hp' : p ∈ largePrimes n :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn), hprime, hsq⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨p, hp', hquot⟩, (mem_filter.mp hbin).2⟩

theorem first_tail_moment_eq_primes (a : ℝ) (n : ℕ) :
    binomialMoment (tailBins a n) (primeMultiplicity n) 0 = ((tailPrimes a n).card : ℝ) := by
  classical
  have hmaps : ∀ p ∈ tailPrimes a n, n / p ∈ tailBins a n := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _)),
      (mem_filter.mp hp).2⟩
  have hfibre (j : ℕ) (hj : j ∈ tailBins a n) :
      (tailPrimes a n).filter (fun p => n / p = j) = primeFibre n j := by
    change (tailPrimes a n).filter (fun p => n / p = j) =
      (largePrimes n).filter (fun p => n / p = j)
    ext p
    simp only [tailPrimes, mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hquot⟩
      exact ⟨hp, hquot⟩
    · rintro ⟨hp, rfl⟩
      exact ⟨⟨hp, (mem_filter.mp hj).2⟩, rfl⟩
  calc
    _ = ∑ j ∈ tailBins a n, ∑ p ∈ (tailPrimes a n).filter (fun p => n / p = j), (1 : ℝ) := by
      simp only [binomialMoment, zero_add, Nat.choose_one_right]
      apply sum_congr rfl
      intro j hj
      rw [hfibre j hj]
      simp [primeMultiplicity]
    _ = ∑ p ∈ tailPrimes a n, (1 : ℝ) := sum_fiberwise_of_maps_to hmaps _
    _ = _ := by simp

theorem abs_tail_occupancy_deficit (a : ℝ) (n : ℕ) (hy : 0 < scale n) :
    |((tailOccupied a n).card : ℝ) / scale n - ((tailPrimes a n).card : ℝ) / scale n|
      ≤ tailCollision a n := by
  have h := scaled_occupied_remainder (tailBins a n) (primeMultiplicity n) 1 hy
  simpa only [tailOccupied_eq, range_one, sum_singleton, pow_zero, one_mul,
    first_tail_moment_eq_primes, tailCollision] using h

end Erdos912PrimeCollisionTail
