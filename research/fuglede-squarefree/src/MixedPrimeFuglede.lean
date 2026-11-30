import FugledePrimePower
import FugledeAudit.ActualTilingLift
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Common complements after removing coprime odd prime coordinates

The spectral descent and quotient tiling lift are from Jiahui Liang's
square-free Fuglede formalization, commit 3c043465f7be7e2ab534cd5230852c18d06ab984.
The complement is chosen from the projected common spectrum. Its full
inverse image works for every compatible set at the original modulus.
-/

namespace FugledeMixedPrime

open FugledePrimePower Finset

/-- At a fixed cardinality the complement is chosen before the sets it tiles.
The size requirement on the spectrum is used only for an eligible set. -/
def UniformComplementAt (N size : ℕ) : Prop :=
  ∀ K : Finset (ZMod N), ∃ C : Finset (ZMod N),
    ∀ W : Finset (ZMod N), W.card = size → K.card = size →
      OrthogonalOn K W → TilesWith W C

/-- The matrix library uses the same character pairing after the signed cast. -/
theorem spectralPair_matches {N : ℕ} [NeZero N] (W K : Finset (ZMod N)) :
    FugledeAudit.IsCyclicSpectralPair W K ↔
      W.Nonempty ∧ W.card = K.card ∧ OrthogonalOn K W := by
  unfold FugledeAudit.IsCyclicSpectralPair FugledeAudit.cyclicFourierEntry OrthogonalOn
  simp only [literalPhase_eq_stdAddChar, mul_comm]

theorem uniformComplement_primePow (p n size : ℕ) (hp : p.Prime) (hs : 0 < size) :
    UniformComplementAt (p ^ n) size := by
  intro K
  obtain ⟨C, _, _, hC⟩ := exists_complement_primePow p n hp K
  refine ⟨C, fun W hW hK horth => ?_⟩
  exact hC W (hW.symm ▸ hs) (hK.trans hW.symm) horth

/-- Take the full preimage of one quotient complement. Descent is applied
separately to each spectral pair, after the complement has been chosen. -/
theorem uniformComplement_mul_odd_prime (q H size : ℕ) [NeZero q] [NeZero H]
    (hq : q.Prime) (hqodd : 3 ≤ q) (hcop : q.Coprime H) (hs : 0 < size)
    (hqd : ¬ q ∣ size) (base : UniformComplementAt H size) :
    UniformComplementAt (q * H) size := by
  classical
  intro K
  let π := FugledeAudit.reducePrimeFactor q H
  obtain ⟨C, hC⟩ := base (K.image π)
  refine ⟨univ.filter (fun t : ZMod (q * H) => π t ∈ C), ?_⟩
  intro W hW hK horth
  have sp : FugledeAudit.IsCyclicSpectralPair W K :=
    (spectralPair_matches W K).2 ⟨card_pos.mp (hW.symm ▸ hs), hW.trans hK.symm, horth⟩
  have noDvd : ¬ q ∣ W.card := by simpa only [hW] using hqd
  obtain ⟨hWinj, hKinj, hspec, _, _⟩ :=
    FugledeAudit.automatic_prime_step_descent q H hq hqodd hcop W K sp noDvd
  have hWproj : (W.image π).card = size := (card_image_of_injOn hWinj).trans hW
  have hKproj : (K.image π).card = size := (card_image_of_injOn hKinj).trans hK
  have hProj := (spectralPair_matches (W.image π) (K.image π)).1 hspec
  have hTile := hC (W.image π) hWproj hKproj hProj.2.2
  exact FugledeAudit.quotient_lifts_exact_tiling π.toAddMonoidHom W C hWinj hTile

/-- The removed primes occur once, differ from the base prime, and are
coprime to the required size of a spectral pair. -/
theorem uniformComplement_mixedPrimes (p n size : ℕ) (hp : p.Prime) (hs : 0 < size)
    (qs : List ℕ) (hdistinct : qs.Nodup)
    (hqs : ∀ q ∈ qs, q.Prime ∧ 3 ≤ q ∧ q ≠ p ∧ ¬ q ∣ size) :
    UniformComplementAt (qs.prod * p ^ n) size := by
  induction qs with
  | nil => simpa using uniformComplement_primePow p n size hp hs
  | cons q qs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hdistinct
    obtain ⟨hq, hqodd, hqp, hdiv⟩ := hqs q (by simp)
    have ht r (hr : r ∈ qs) := hqs r (List.mem_cons_of_mem q hr)
    have hprod : 0 < qs.prod := List.prod_pos fun r hr => (ht r hr).1.pos
    have hcTail : q.Coprime qs.prod := Nat.coprime_list_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hq (ht r hr).1).mpr fun e => hnot (e ▸ hr)
    have hcBase : q.Coprime (p ^ n) := ((Nat.coprime_primes hq hp).mpr hqp).pow_right n
    let : NeZero q := ⟨hq.ne_zero⟩
    let : NeZero (qs.prod * p ^ n) := ⟨mul_ne_zero hprod.ne' (pow_ne_zero _ hp.ne_zero)⟩
    simpa only [List.prod_cons, mul_assoc] using
      uniformComplement_mul_odd_prime q (qs.prod * p ^ n) size hq hqodd
        (hcTail.mul_right hcBase) hs hdiv (ih htail ht)

/-- The exact family clause of the registered H2 for the specified size. -/
def CommonFamilyAtSize (N size : ℕ) : Prop :=
  ∀ (K : Finset (ZMod N)) (family : Finset (Finset (ZMod N))),
    K.card = size →
    (∀ W ∈ family, W.card = size ∧ OrthogonalOn K W) →
    ∃ C : Finset (ZMod N), ∀ W ∈ family, TilesWith W C

theorem registered_commonAtSize :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ (N : ℕ), NeZero N → ∀ (size : ℕ), 0 < size → CommonFamilyAtSize N size := Iff.rfl

theorem commonFamily_mixedPrimes (p n size : ℕ) (hp : p.Prime) (hs : 0 < size)
    (qs : List ℕ) (hdistinct : qs.Nodup)
    (hqs : ∀ q ∈ qs, q.Prime ∧ 3 ≤ q ∧ q ≠ p ∧ ¬ q ∣ size) :
    CommonFamilyAtSize (qs.prod * p ^ n) size := by
  intro K family hK hf
  obtain ⟨C, hC⟩ := uniformComplement_mixedPrimes p n size hp hs qs hdistinct hqs K
  exact ⟨C, fun W hW => hC W (hf W hW).1 hK (hf W hW).2⟩

/-- The exact individual-set clause of the registered H1 on the same domain. -/
theorem individual_mixedPrimes (p n : ℕ) (hp : p.Prime) (qs : List ℕ) (hdistinct : qs.Nodup)
    (W K : Finset (ZMod (qs.prod * p ^ n))) (hW : 0 < W.card) (hK : K.card = W.card)
    (horth : OrthogonalOn K W)
    (hqs : ∀ q ∈ qs, q.Prime ∧ 3 ≤ q ∧ q ≠ p ∧ ¬ q ∣ W.card) :
    ∃ C : Finset (ZMod (qs.prod * p ^ n)), TilesWith W C := by
  obtain ⟨C, hC⟩ := uniformComplement_mixedPrimes p n W.card hp hW qs hdistinct hqs K
  exact ⟨C, hC W rfl hK horth⟩

end FugledeMixedPrime
