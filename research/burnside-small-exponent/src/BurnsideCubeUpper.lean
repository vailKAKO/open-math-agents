import Mathlib

namespace BurnsideSmallExponent

open scoped commutatorElement

universe u

/-- In a two-generated group of exponent dividing three, commutation with conjugates
makes the basic commutator central. The quotient by that commutator is covered by
the product of the two cyclic generator subgroups. -/
theorem card_le_twentySeven_of_two_generators {G : Type u} [Group G] [Finite G] {a b : G}
    (hcube : ∀ g : G, g ^ 3 = 1) (hcomm : ∀ x y : G, Commute x (y * x * y⁻¹))
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) : Nat.card G ≤ 27 := by
  have gen_le (K : Subgroup G) (ha : a ∈ K) (hb : b ∈ K) : ⊤ ≤ K := by
    rw [← hgen, Subgroup.closure_le]
    simpa only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] using
      And.intro ha hb
  let c : G := ⁅a, b⁆
  have hac : Commute a c := by
    simpa only [c, commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc] using
      (Commute.refl a).mul_right (hcomm a b).inv_right
  have hbc : Commute b c :=
    (hcomm b a).mul_right (Commute.refl b).inv_right
  have central (g : G) : Commute g c :=
    Subgroup.mem_centralizer_singleton_iff.mp <|
      gen_le (Subgroup.centralizer {c}) (Subgroup.mem_centralizer_singleton_iff.mpr hac)
        (Subgroup.mem_centralizer_singleton_iff.mpr hbc) (Subgroup.mem_top g)
  let N := Subgroup.zpowers c
  let : N.Normal := ⟨by
    rintro _ ⟨i, rfl⟩ g
    rw [((central g).zpow_right i).eq, mul_assoc, mul_inv_cancel, mul_one]
    exact Subgroup.zpow_mem_zpowers c i⟩
  let q := QuotientGroup.mk' N
  have hab : Commute (q a) (q b) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement q]
    exact (QuotientGroup.eq_one_iff c).mpr (Subgroup.mem_zpowers c)
  let A := Subgroup.zpowers a
  let B := Subgroup.zpowers b
  let f : A × B →* G ⧸ N :=
    (q.comp A.subtype).noncommCoprod (q.comp B.subtype) (by
      rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
      change Commute (q (a ^ i)) (q (b ^ j))
      simpa only [map_zpow] using hab.zpow_zpow i j)
  have ha : a ∈ f.range.comap q := by
    refine ⟨(⟨a, Subgroup.mem_zpowers a⟩, 1), ?_⟩
    change q a * q 1 = q a
    simp
  have hb : b ∈ f.range.comap q := by
    refine ⟨(1, ⟨b, Subgroup.mem_zpowers b⟩), ?_⟩
    change q 1 * q b = q b
    simp
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
    exact gen_le _ ha hb (Subgroup.mem_top g)
  have hcyc (g : G) : Nat.card (Subgroup.zpowers g) ≤ 3 := by
    rw [Nat.card_zpowers]
    exact orderOf_le_of_pow_eq_one (by decide) (hcube g)
  calc
    Nat.card G = Nat.card (G ⧸ N) * Nat.card N :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup N
    _ ≤ Nat.card (A × B) * Nat.card N :=
      Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective f hsurj)
    _ = (Nat.card A * Nat.card B) * Nat.card N := by rw [Nat.card_prod]
    _ ≤ (3 * 3) * 3 := Nat.mul_le_mul (Nat.mul_le_mul (hcyc a) (hcyc b)) (hcyc c)
    _ = 27 := rfl

#print axioms card_le_twentySeven_of_two_generators

end BurnsideSmallExponent
