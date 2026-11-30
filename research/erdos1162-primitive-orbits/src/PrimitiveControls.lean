import PrimitiveAffine

/-! Regular actions of prime degree satisfy the primitive hypothesis.
The cyclic regular action of degree four fails it. -/

namespace Unit19PrimitiveControls

open Unit19PrimitiveAffine

theorem cyclic_three_is_primitive :
    MulAction.IsPreprimitive (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3)) := by
  apply MulAction.IsPreprimitive.of_prime_card
  change Nat.Prime (Nat.card (ZMod 3))
  rw [Nat.card_eq_fintype_card, ZMod.card]
  decide

theorem cyclic_four_not_primitive :
    ¬ MulAction.IsPreprimitive (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) := by
  intro hprim
  let C := Multiplicative (ZMod 4)
  let _ : MulAction.IsPreprimitive C C := hprim
  let t : C := Multiplicative.ofAdd (1 : ZMod 4)
  let _ : Nontrivial C := ⟨⟨t, 1, by change (1 : ZMod 4) ≠ 0; decide⟩⟩
  obtain ⟨N, p, _, hp, _, hpow, hreg⟩ := regular_prime_exponent (G := C) (1 : C)
  obtain ⟨a, ha⟩ := hreg.surjective t
  change (a : C) * 1 = t at ha
  have ha' : (a : C) = t := by simpa only [mul_one] using ha
  have htp : t ^ p = 1 := by
    rw [← ha']
    exact congrArg (fun x : N => (x : C)) (hpow a)
  change p • (1 : ZMod 4) = 0 at htp
  have hzero : (p : ZMod 4) = 0 := by simpa [nsmul_eq_mul] using htp
  have hdvd : 4 ∣ p := (CharP.cast_eq_zero_iff (ZMod 4) 4 p).mp hzero
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · omega
  · subst p
    exact (by decide : ¬ Nat.Prime 4) hp

end Unit19PrimitiveControls

#print axioms Unit19PrimitiveControls.cyclic_three_is_primitive
#print axioms Unit19PrimitiveControls.cyclic_four_not_primitive
