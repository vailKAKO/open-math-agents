import MixedPrimeFuglede
import FugledeAudit.SquarefreeClosure

/-!
# A canonical common tiling complement at square-free moduli

The transversality argument is Tan and Zhang, arXiv:2610.02218v1,
Proposition 3.1. The odd-prime projection, half-order collision exclusion,
and arithmetic lemmas come from Jiahui Liang's square-free Fuglede
formalization at commit 3c043465f7be7e2ab534cd5230852c18d06ab984.

The exact common-family conclusion uses the kernel of the residue map onto
the cyclic group of the common size. The witness depends only on the modulus
and size, including when there are no compatible sets.
-/

namespace FugledeSquarefree

open Finset FugledePrimePower

private theorem spectral_reduction_injective :
    ∀ (N m : ℕ) [NeZero N], Squarefree N → 0 < m →
      ∀ (W K : Finset (ZMod N)), W.card = m → FugledeAudit.IsCyclicSpectralPair W K →
        ∃ hd : m ∣ N, Set.InjOn (ZMod.castHom hd (ZMod m)) (W : Set (ZMod N)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro m inst hs hm W K hcard hspec
    classical
    by_cases hex : ∃ q, q.Prime ∧ 3 ≤ q ∧ q ∣ N ∧ ¬q ∣ m
    · obtain ⟨q, hq, hq3, ⟨H, rfl⟩, hnd⟩ := hex
      have hH : H ≠ 0 := by
        intro h0
        exact NeZero.ne (q * H) (by simp [h0])
      let : NeZero q := ⟨hq.ne_zero⟩
      let : NeZero H := ⟨hH⟩
      have hlt : H < q * H := by
        nlinarith [hq.two_le, Nat.pos_of_ne_zero hH]
      have hnd' : ¬q ∣ W.card := by simpa only [hcard] using hnd
      obtain ⟨hWi, _, hproj, _, _⟩ := FugledeAudit.automatic_prime_step_descent
        q H hq hq3 (Nat.coprime_of_squarefree_mul hs) W K hspec hnd'
      let π := FugledeAudit.reducePrimeFactor q H
      have hsize : (W.image π).card = m := (card_image_of_injOn hWi).trans hcard
      obtain ⟨hdiv, hinj⟩ :=
        ih H hlt m hs.of_mul_right hm (W.image π) (K.image π) hsize hproj
      refine ⟨hdiv.trans (dvd_mul_left H q), ?_⟩
      have hcomp := hinj.comp hWi (fun x hx => Finset.mem_image_of_mem _ hx)
      change Set.InjOn ((ZMod.castHom hdiv (ZMod m)).comp π) (W : Set (ZMod (q * H))) at hcomp
      simpa only [π, FugledeAudit.reducePrimeFactor, ZMod.castHom_comp] using hcomp
    · have hp : ∀ q, q.Prime → 3 ≤ q → q ∣ N → q ∣ m := by
        intro q hq hq3 hqN
        by_contra hnd
        exact hex ⟨q, hq, hq3, hqN, hnd⟩
      have hle : m ≤ N := by simpa only [hcard, ZMod.card] using W.card_le_univ
      have hd := FugledeAudit.squarefree_dvd_twice_of_odd_primes_dvd N m hs hm hp
      rcases FugledeAudit.size_eq_order_or_half N m hm hle hd with heq | hhalf
      · clear hcard
        subst m
        refine ⟨dvd_rfl, ?_⟩
        rw [ZMod.castHom_self]
        exact Function.injective_id.injOn
      · subst N
        let : NeZero m := ⟨hm.ne'⟩
        have hcop := Nat.coprime_of_squarefree_mul hs
        have hnd : ¬2 ∣ W.card := by
          rw [hcard]
          exact Nat.prime_two.coprime_iff_not_dvd.mp hcop
        exact ⟨dvd_mul_left m 2, FugledeAudit.spectral_physical_projection_injective_any_prime
          2 m Nat.prime_two hcop W K hspec hnd⟩

/-- At a square-free modulus, each spectral set is a complete system of
residue representatives modulo its cardinality. -/
theorem spectral_transversal {N m : ℕ} [NeZero N] (hs : Squarefree N) (hm : 0 < m)
    (W K : Finset (ZMod N)) (hcard : W.card = m) (hspec : FugledeAudit.IsCyclicSpectralPair W K) :
    ∃ hd : m ∣ N, Set.BijOn (ZMod.castHom hd (ZMod m)) (W : Set (ZMod N)) Set.univ := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨hd, hinj⟩ := spectral_reduction_injective N m hs hm W K hcard hspec
  have hfull : W.image (ZMod.castHom hd (ZMod m)) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, hcard, ZMod.card]
  refine ⟨hd, fun _ _ => Set.mem_univ _, hinj, ?_⟩
  intro x _
  exact mem_image.mp (hfull.symm ▸ mem_univ x)

/-- The zero fiber of reduction modulo the intended size. The fallback handles
the empty family even when its prescribed size does not divide the modulus. -/
def canonicalComplement (N m : ℕ) [NeZero N] : Finset (ZMod N) :=
  if hd : m ∣ N then univ.filter (fun c => ZMod.castHom hd (ZMod m) c = 0) else ∅

private theorem whole_tiles_zero {m : ℕ} [NeZero m] :
    TilesWith (univ : Finset (ZMod m)) {0} := by
  intro x
  refine ⟨(⟨x, mem_univ x⟩, ⟨0, mem_singleton_self 0⟩), add_zero x, ?_⟩
  rintro ⟨a, b⟩ hab
  have hb : b.val = 0 := mem_singleton.mp b.property
  exact Prod.ext (Subtype.ext (by simpa only [hb, add_zero] using hab)) (Subtype.ext hb)

/-- Every compatible set tiles with the same complement, even across different
spectra of the same cardinality. -/
theorem canonical_tiles {N m : ℕ} [NeZero N] (hs : Squarefree N) (hm : 0 < m)
    (W K : Finset (ZMod N)) (hW : W.card = m) (hK : K.card = m)
    (horth : OrthogonalOn K W) : TilesWith W (canonicalComplement N m) := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  have hspec := (FugledeMixedPrime.spectralPair_matches W K).2
    ⟨card_pos.mp (hW.symm ▸ hm), hW.trans hK.symm, horth⟩
  obtain ⟨hd, hbij⟩ := spectral_transversal hs hm W K hW hspec
  let π := ZMod.castHom hd (ZMod m)
  have hfull : W.image π = univ :=
    eq_univ_of_forall fun x => mem_image.mpr (hbij.surjOn (Set.mem_univ x))
  have ht : TilesWith (W.image π) {0} := by
    rw [hfull]
    exact whole_tiles_zero
  rw [canonicalComplement, dif_pos hd]
  change FugledeAudit.IsExactTilingPair W (univ.filter (fun c => π.toAddMonoidHom c = 0))
  simpa only [mem_singleton] using
    FugledeAudit.quotient_lifts_exact_tiling π.toAddMonoidHom W {0} hbij.injOn ht

/-- The registered common-family clause at a square-free modulus. -/
theorem squarefree_common (N : ℕ) [NeZero N] (hs : Squarefree N) : CommonAt N := by
  intro m hm K family hK hfamily
  exact ⟨canonicalComplement N m, fun W hW =>
    canonical_tiles hs hm W K (hfamily W hW).1 hK (hfamily W hW).2⟩

/-- The registered individual clause at a square-free modulus. -/
theorem squarefree_individual (N : ℕ) [NeZero N] (hs : Squarefree N) : IndividualAt N :=
  individual_of_common (squarefree_common N hs)

end FugledeSquarefree
