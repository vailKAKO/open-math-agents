import FugledePrimePower
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! Arithmetic and cyclotomic facts used in the characteristic-q proof of
Malikiosis's two-prime-power spectral-to-tiling theorem, §6. -/

namespace FugledeTwoPrimePower

open Finset Polynomial FugledePrimePower

noncomputable section

/-- The literal reduction from a product order onto its left factor. -/
def reduceLeft (M L : ℕ) : ZMod (M * L) →+* ZMod M :=
  ZMod.castHom (dvd_mul_right M L) (ZMod M)

private def reduceRight (M L : ℕ) : ZMod (M * L) →+* ZMod L :=
  ZMod.castHom (dvd_mul_left L M) (ZMod L)

private theorem order_dvd_modulus {M : ℕ} [NeZero M] (x : ZMod M) : addOrderOf x ∣ M := by
  simpa only [ZMod.card] using (addOrderOf_dvd_card (x := x))

/-- The two component orders are coprime, so their product is the original
order. -/
theorem order_eq_components {M L : ℕ} [NeZero M] [NeZero L] (hcop : M.Coprime L)
    (z : ZMod (M * L)) :
    addOrderOf z = addOrderOf (reduceLeft M L z) * addOrderOf (reduceRight M L z) := by
  let f := reduceLeft M L
  let g := reduceRight M L
  let e := ZMod.chineseRemainder hcop
  let : NeZero (M * L) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne L)⟩
  have pair (z : ZMod (M * L)) : e z = (f z, g z) := by
    rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast, map_natCast]
    rfl
  have hf : addOrderOf (f z) ∣ addOrderOf z := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  have hg : addOrderOf (g z) ∣ addOrderOf z := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  have hcop' : (addOrderOf (f z)).Coprime (addOrderOf (g z)) :=
    hcop.of_dvd (order_dvd_modulus _) (order_dvd_modulus _)
  refine Nat.dvd_antisymm ?_ (hcop'.mul_dvd_of_dvd_of_dvd hf hg)
  apply addOrderOf_dvd_of_nsmul_eq_zero
  apply e.injective
  rw [pair, pair, map_zero, map_zero, map_nsmul, map_nsmul]
  exact Prod.ext ((addOrderOf_dvd_iff_nsmul_eq_zero).mp (dvd_mul_right _ _))
    ((addOrderOf_dvd_iff_nsmul_eq_zero).mp (dvd_mul_left _ _))

/-- Every additive order at the mixed modulus has the displayed left order
and some power of the right prime. -/
theorem order_eq_left_mul_primePow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (z : ZMod (p ^ a * q ^ b)) :
    ∃ i ≤ b, addOrderOf z = addOrderOf (reduceLeft (p ^ a) (q ^ b) z) * q ^ i := by
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (q ^ b) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hcop : (p ^ a).Coprime (q ^ b) := ((Nat.coprime_primes hp hq).2 hpq).pow _ _
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hq).mp
    (order_dvd_modulus (reduceRight (p ^ a) (q ^ b) z))
  exact ⟨i, hi, (order_eq_components hcop z).trans (congrArg (_ * ·) he)⟩

/-- A pure q-order vanishing would make the common cardinality divisible
by q, so no two frequencies collide in the p-component. -/
theorem injective_spectrum_projection {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (W K : Finset (ZMod (p ^ a * q ^ b))) (hnd : ¬q ∣ W.card)
    (horth : OrthogonalOn K W) :
    Set.InjOn (reduceLeft (p ^ a) (q ^ b)) (K : Set (ZMod (p ^ a * q ^ b))) := by
  let : NeZero (p ^ a * q ^ b) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)⟩
  intro x hx y hy he
  by_contra hxy
  have hz := horth x hx y hy hxy
  have hz' : characterSum W (x - y) = 0 := by
    simpa only [literalPhase_eq_stdAddChar, characterSum] using hz
  obtain ⟨i, _, hi⟩ := order_eq_left_mul_primePow hp hq hpq (x - y)
  rw [map_sub, he, sub_self, addOrderOf_zero, one_mul] at hi
  have hi0 : i ≠ 0 := by
    intro hi0
    subst i
    rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hi
    exact hxy (sub_eq_zero.mp hi)
  have hd := (cyclotomic_dvd_mask_iff W (x - y) _ (pow_pos hq.pos _) hi).mpr hz'
  have hd' : cyclotomic (q ^ ((i - 1) + 1)) ℤ ∣ mask W := by
    simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using hd
  apply hnd
  simpa only [card_singleton, pow_one] using
    card_dvd_of_cyclotomic hq {i - 1} W (fun j hj => mem_singleton.mp hj ▸ hd')

/-- In characteristic q the q-part of the order is removed from the
cyclotomic divisor. The exponent in the characteristic-q formula is positive. -/
theorem cyclotomic_projection_divisor {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (P : ℤ[X]) (hdiv : cyclotomic (p ^ (j + 1) * q ^ i) ℤ ∣ P) :
    cyclotomic (p ^ (j + 1)) (ZMod q) ∣ P.map (Int.castRingHom (ZMod q)) := by
  let : Fact q.Prime := ⟨hq⟩
  have hd := Polynomial.map_dvd (Int.castRingHom (ZMod q)) hdiv
  rw [map_cyclotomic_int] at hd
  by_cases hi : i = 0
  · simpa only [hi, pow_zero, mul_one] using hd
  have hnd : ¬q ∣ p ^ (j + 1) := by
    intro h
    have hqp := hq.dvd_of_dvd_pow h
    exact hpq ((hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one).symm
  have hlt : q ^ (i - 1) < q ^ i :=
    Nat.pow_lt_pow_right hq.one_lt (by omega)
  rw [mul_comm, cyclotomic_mul_prime_pow_eq (ZMod q) hnd (Nat.pos_of_ne_zero hi)] at hd
  exact (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hlt)).trans hd

/-- Evaluating a mask after coefficient transport sums the character over
the original finite set, retaining multiplicities of its projected points. -/
theorem eval_mask_eq_projected_sum {F : Type*} [Field F] {N M : ℕ} [NeZero N]
    (π : ZMod N →+* ZMod M) (χ : AddChar (ZMod M) F) (W : Finset (ZMod N)) (k : ZMod M) :
    ((mask W).map (Int.castRingHom F)).eval (χ k) = ∑ w ∈ W, χ (k * π w) := by
  simp only [mask, Polynomial.map_sum, Polynomial.map_pow, map_X, eval_finsetSum, eval_pow, eval_X]
  apply sum_congr rfl
  intro w _
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  have he : (w.val : ZMod M) = π w := by
    rw [← map_natCast π, ZMod.natCast_zmod_val]
  rw [he]

end

end FugledeTwoPrimePower
