import RegisteredConsumer

/-! Logical remainders of both actual registrations and saturation consequences for the original indexed points. -/

namespace FugledeTwoPrimeConsumerReview
open FugledePrimePower FugledeTwoPrimePower FugledeTwoPrimePowerConsumer Finset

def covered (N m : ℕ) : Prop :=
  ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ N = p^a*q^b ∧ ¬ q ∣ m

def commonSize (N m : ℕ) : Prop :=
  ∀ (K : Finset (ZMod N)) (family : Finset (Finset (ZMod N))), K.card = m →
    (∀ W ∈ family, W.card = m ∧ OrthogonalOn K W) →
    ∃ C : Finset (ZMod N), ∀ W ∈ family, TilesWith W C

/-- The specialization closes exactly the covered cases in either factor order. -/
theorem common_remainder :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ N : ℕ, NeZero N → ∀ m, 0 < m → ¬covered N m → commonSize N m := by
  rw [exact_H2]
  constructor
  · exact fun hall N nz m hm _ => hall N nz m hm
  · intro outside N nz m hm
    by_cases hc : covered N m
    · obtain ⟨p,q,a,b,hp,hq,hpq,rfl,hnd⟩ := hc
      exact native_H2_twoPrimePowers p q a b hp hq hpq m hm hnd
    · exact outside N nz m hm hc

theorem individual_remainder :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 ↔
      ∀ N : ℕ, NeZero N → ∀ W K : Finset (ZMod N), 0 < W.card → K.card = W.card →
        OrthogonalOn K W → ¬covered N W.card → ∃ C, TilesWith W C := by
  rw [exact_H1]
  constructor
  · exact fun hall N nz W K hw hk ho _ => hall N nz W K hw hk ho
  · intro outside N nz W K hw hk ho
    by_cases hc : covered N W.card
    · obtain ⟨p,q,a,b,hp,hq,hpq,rfl,hnd⟩ := hc
      exact native_H1_twoPrimePowers p q a b hp hq hpq W K hw hk hnd ho
    · exact outside N nz W K hw hk ho hc

/-- Equal fibers are counted on original W × C. Only after bijectivity do we deduce that reducing W is injective. -/
theorem original_points_saturate (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (W K : Finset (ZMod (p^a*q^b))) (hcard : K.card = W.card) (hnd : ¬ q ∣ W.card)
    (ho : OrthogonalOn K W) :
    Set.InjOn (reduceLeft (p^a) (q^b)) (W : Set (ZMod (p^a*q^b))) ∧ W.card ∣ p^a := by
  let : NeZero (p^a) := ⟨pow_ne_zero a hp.ne_zero⟩
  obtain ⟨C, hc, _, h⟩ := common_quotient_bijection p q a b hp hq hpq K
  have bij := h W hcard hnd ho
  have eqcard : W.card * C.card = p^a := by
    simpa only [Fintype.card_prod, Fintype.card_coe, ZMod.card] using Fintype.card_congr (Equiv.ofBijective _ bij)
  refine ⟨?_, ⟨C.card,eqcard.symm⟩⟩
  have hpos : 0 < C.card := hc ▸ pow_pos hp.pos _
  obtain ⟨c,hc'⟩ := card_pos.mp hpos
  intro x hx y hy hxy
  let u : W × C := (⟨x,hx⟩,⟨c,hc'⟩)
  let v : W × C := (⟨y,hy⟩,⟨c,hc'⟩)
  have huv : u = v := bij.1 (show reduceLeft (p^a) (q^b) u.1.val + u.2.val =
    reduceLeft (p^a) (q^b) v.1.val + v.2.val from congrArg (· + c) hxy)
  exact congrArg (fun t : W × C => t.1.val) huv

end FugledeTwoPrimeConsumerReview

#print axioms FugledeTwoPrimeConsumerReview.common_remainder
#print axioms FugledeTwoPrimeConsumerReview.individual_remainder
#print axioms FugledeTwoPrimeConsumerReview.original_points_saturate
