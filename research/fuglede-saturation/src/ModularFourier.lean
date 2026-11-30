import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Finite Fourier counting over a field

An injective additive character on a finite cyclic group detects missing values
of a sum map. This gives the modular counting step in the two-prime-power case
of Malikiosis, *On the structure of spectral and tiling subsets of cyclic
groups*, Theorem 6.1.
-/

open scoped BigOperators

namespace FugledeModularFourier

/-- A cyclic group of order coprime to `q` has a faithful character over the
algebraic closure of the field with prime order `q`. -/
theorem exists_injective_character (q M : ℕ) [Fact q.Prime] [NeZero M]
    (h : ¬ q ∣ M) :
    ∃ χ : AddChar (ZMod M) (AlgebraicClosure (ZMod q)), Function.Injective χ := by
  let : NeZero (M : ZMod q) := ⟨fun hz => h ((ZMod.natCast_eq_zero_iff M q).mp hz)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod q)) M
  refine ⟨AddChar.zmodChar M hζ.pow_eq_one, ?_⟩
  intro x y heq
  exact ZMod.val_injective M (hζ.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) heq)

/-- Evaluating a faithful character preserves the order of each element. -/
theorem isPrimitiveRoot_apply {M : ℕ} [NeZero M] {F : Type*} [Field F]
    (χ : AddChar (ZMod M) F) (hinj : Function.Injective χ) (k : ZMod M) :
    IsPrimitiveRoot (χ k) (addOrderOf k) := by
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, χ.map_zero_eq_one]
  · intro n hn
    rw [← AddChar.map_nsmul_eq_pow, ← χ.map_zero_eq_one] at hn
    exact addOrderOf_dvd_of_nsmul_eq_zero (hinj hn)

/-- Vanishing of the nonconstant Fourier coefficients forces surjectivity of
the sum map when its total mass survives in `F`. The cardinal upper bound then
gives uniqueness of each representation. -/
theorem bijective_add_of_fourier {M : ℕ} [NeZero M] {F : Type*} [Field F]
    {A B : Type*} [Fintype A] [Fintype B] (χ : AddChar (ZMod M) F)
    (hinj : Function.Injective χ) (f : A → ZMod M) (g : B → ZMod M)
    (hmass : Fintype.card A * Fintype.card B ≤ M)
    (hnz : ((Fintype.card A * Fintype.card B : ℕ) : F) ≠ 0)
    (hzeros : ∀ k : ZMod M, k ≠ 0 →
      (∑ a : A, χ (k * f a)) * (∑ b : B, χ (k * g b)) = 0) :
    Function.Bijective (fun pair : A × B => f pair.1 + g pair.2) := by
  classical
  have hprim : χ.IsPrimitive :=
    AddChar.zmod_char_primitive_of_eq_one_only_at_zero M χ
      (fun _ hx => hinj (hx.trans χ.map_zero_eq_one.symm))
  have hsurj : Function.Surjective (fun pair : A × B => f pair.1 + g pair.2) := by
    intro x
    by_contra hx
    let kernel (ab : A × B) (k : ZMod M) := χ (k * (f ab.1 + g ab.2 - x))
    have hspace (ab : A × B) : (∑ k, kernel ab k) = 0 := by
      have hne : f ab.1 + g ab.2 ≠ x := fun h => hx ⟨ab, h⟩
      simpa only [kernel, if_neg (sub_ne_zero.mpr hne), Nat.cast_zero] using
        AddChar.sum_mulShift (f ab.1 + g ab.2 - x) hprim
    have hfreq (k : ZMod M) : (∑ ab, kernel ab k) =
        if k = 0 then ((Fintype.card A * Fintype.card B : ℕ) : F) else 0 := by
      by_cases hk : k = 0
      · subst k
        simp [kernel]
      · rw [if_neg hk]
        calc
          _ = ∑ a : A, ∑ b : B, χ (k * f a) * χ (k * g b) * χ (k * -x) := by
              rw [Fintype.sum_prod_type]
              simp only [kernel, sub_eq_add_neg, mul_add, AddChar.map_add_eq_mul]
          _ = ((∑ a : A, χ (k * f a)) * (∑ b : B, χ (k * g b))) * χ (k * -x) := by
              simp only [← Finset.sum_mul, ← Finset.mul_sum]
          _ = 0 := by rw [hzeros k hk, zero_mul]
    apply hnz
    calc
      _ = ∑ k : ZMod M, ∑ ab : A × B, kernel ab k := by simp [hfreq]
      _ = ∑ ab : A × B, ∑ k : ZMod M, kernel ab k := Finset.sum_comm
      _ = 0 := by simp [hspace]
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  exact ⟨hsurj, le_antisymm (by simpa only [Fintype.card_prod, ZMod.card] using hmass)
    (Fintype.card_le_of_surjective _ hsurj)⟩

end FugledeModularFourier

#print axioms FugledeModularFourier.exists_injective_character
#print axioms FugledeModularFourier.isPrimitiveRoot_apply
#print axioms FugledeModularFourier.bijective_add_of_fourier
