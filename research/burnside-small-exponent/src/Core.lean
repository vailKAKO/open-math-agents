import Mathlib

/-!
# Finiteness for the small exponents in the Burnside problem

William Burnside proved the exponent-three case in “On an unsettled question in
the theory of discontinuous groups”, Q. J. Pure Appl. Math. 33 (1902), 230–238.
The commuting-conjugates calculation is also discussed in Gunnar Traustason's
“Engel groups”, §1. The finiteness proof here uses induction on a finite
generating set through normal closures of individual generators.

For two generators, the explicit Heisenberg model and the central-commutator
upper bound give the classical order 27. See also F. Levi and B. L. van der
Waerden, “Über eine besondere Klasse von Gruppen”, Abh. Math. Sem. Univ.
Hamburg 9, 154–158, DOI 10.1007/BF02940639, for the general exponent-three
theory. The final statements use the original Formal Conjectures proposition
and the merged OMA quotient presentation.
-/

namespace BurnsideSmallExponent

open scoped IsMulCommutative

universe u

private theorem square_eq_inv {G : Type*} [Group G] (h : ∀ g : G, g ^ 3 = 1) (g : G) :
    g ^ 2 = g⁻¹ :=
  eq_inv_iff_mul_eq_one.mpr (by simpa only [pow_succ g 2] using h g)

theorem commute_conjugate_of_cube {G : Type*} [Group G] (h : ∀ g : G, g ^ 3 = 1)
    (x y : G) : Commute x (y * x * y⁻¹) := by
  change x * (y * x * y⁻¹) = (y * x * y⁻¹) * x
  calc
    _ = (x * y) ^ 2 * y := by simp only [pow_two, ← square_eq_inv h y, mul_assoc]
    _ = y⁻¹ * x⁻¹ * y := by rw [square_eq_inv h (x * y), mul_inv_rev]
    _ = y * (x * y⁻¹) ^ 2 * y := by
      rw [square_eq_inv h (x * y⁻¹), mul_inv_rev, inv_inv, ← square_eq_inv h y]
      simp only [pow_two, mul_assoc]
    _ = _ := by rw [pow_two]; group

private theorem normalClosure_singleton_commutative {G : Type u} [Group G]
    (hcomm : ∀ x y : G, Commute x (y * x * y⁻¹)) (a : G) :
    IsMulCommutative (Subgroup.normalClosure ({a} : Set G)) := by
  apply Subgroup.isMulCommutative_closure
  intro x hx y hy
  have hconj {z : G} (hz : z ∈ Group.conjugatesOfSet ({a} : Set G)) : IsConj a z := by
    obtain ⟨w, hw, hwz⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    rwa [Set.mem_singleton_iff.mp hw] at hwz
  obtain ⟨s, rfl⟩ := isConj_iff.mp (hconj hx)
  obtain ⟨t, rfl⟩ := isConj_iff.mp (hconj hy)
  let k := s⁻¹ * t
  have h := (hcomm a k).map (MulAut.conj s)
  change Commute (s * a * s⁻¹) (s * (k * a * k⁻¹) * s⁻¹) at h
  have heq : s * (k * a * k⁻¹) * s⁻¹ = t * a * t⁻¹ := by dsimp [k]; group
  rw [heq] at h
  exact h.eq

private theorem finite_with_generator_bound (d : ℕ) :
    ∀ {G : Type u} [Group G], IsMulTorsion G →
      (∀ x y : G, Commute x (y * x * y⁻¹)) →
      ∀ S : Finset G, S.card ≤ d → Subgroup.closure (S : Set G) = ⊤ → Finite G := by
  classical
  induction d with
  | zero =>
      intro G _ _ _ S hcard hgen
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have htop : (⊥ : Subgroup G) = ⊤ := by simpa [hS] using hgen
      have hone (x : G) : x = 1 := Subgroup.mem_bot.mp (htop.symm ▸ Subgroup.mem_top x)
      let : Subsingleton G := ⟨fun x y => (hone x).trans (hone y).symm⟩
      infer_instance
  | succ d ih =>
      intro G _ htors hcomm S hcard hgen
      by_cases hsmall : S.card ≤ d
      · exact ih htors hcomm S hsmall hgen
      have hsize : S.card = d + 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let N := Subgroup.normalClosure ({a} : Set G)
      let π : G →* G ⧸ N := QuotientGroup.mk' N
      have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
      have haπ : π a = 1 := (QuotientGroup.eq_one_iff a).mpr (Subgroup.subset_normalClosure (by simp))
      let T := (S.erase a).image π
      have hT : T.card ≤ d := by
        calc
          T.card ≤ (S.erase a).card := Finset.card_image_le
          _ = d := by rw [Finset.card_erase_of_mem ha, hsize]; omega
      have hgenQ : Subgroup.closure (T : Set (G ⧸ N)) = ⊤ := by
        have hcontain : Subgroup.closure (S : Set G) ≤ (Subgroup.closure (T : Set (G ⧸ N))).comap π := by
          rw [Subgroup.closure_le]
          intro x hx
          change π x ∈ Subgroup.closure (T : Set (G ⧸ N))
          by_cases hxa : x = a
          · rw [hxa, haπ]
            exact Subgroup.one_mem _
          · exact Subgroup.subset_closure (show π x ∈ T from
              Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, hx⟩, rfl⟩)
        rw [hgen] at hcontain
        apply eq_top_iff.mpr
        intro z _
        obtain ⟨x, rfl⟩ := hsurj z
        exact hcontain (Subgroup.mem_top x)
      have hquotComm : ∀ x y : G ⧸ N, Commute x (y * x * y⁻¹) := by
        intro x y
        obtain ⟨x, rfl⟩ := hsurj x
        obtain ⟨y, rfl⟩ := hsurj y
        simpa only [map_mul, map_inv] using (hcomm x y).map π
      let : Finite (G ⧸ N) := ih (IsMulTorsion.of_surjective hsurj htors) hquotComm T hT hgenQ
      let : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      let : Group.FG G := Group.fg_iff'.mpr ⟨S.card, S, rfl, hgen⟩
      let : Group.FG N := Subgroup.fg_of_index_ne_zero N
      let : IsMulCommutative N := normalClosure_singleton_commutative hcomm a
      have htorsN : IsMulTorsion N := htors.subgroup N
      exact (Subgroup.finite_iff_finite_and_finiteIndex N).mpr
        ⟨CommGroup.finite_of_fg_isMulTorsion N htorsN, inferInstance⟩

/-- A finitely generated torsion group whose elements commute with all their conjugates is finite. -/
theorem finite_of_torsion_commuting_conjugates {G : Type u} [Group G] (hfg : Group.FG G)
    (htors : IsMulTorsion G) (hcomm : ∀ x y : G, Commute x (y * x * y⁻¹)) : Finite G := by
  obtain ⟨d, S, hcard, hgen⟩ := Group.fg_iff'.mp hfg
  exact finite_with_generator_bound d htors hcomm S hcard.le hgen

/-- Burnside's finiteness theorem at exponent three. -/
theorem finite_of_exponent_three {G : Type u} [Group G] (hfg : Group.FG G)
    (h : ∀ g : G, g ^ 3 = 1) : Finite G :=
  finite_of_torsion_commuting_conjugates hfg
    (fun x => isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, h x⟩) (commute_conjugate_of_cube h)

private theorem commute_of_square {G : Type u} [Group G] (h : ∀ g : G, g ^ 2 = 1) (x y : G) :
    Commute x y := by
  have hinv (g : G) : g = g⁻¹ := eq_inv_iff_mul_eq_one.mpr (by simpa only [pow_two] using h g)
  change x * y = y * x
  calc
    x * y = (x * y)⁻¹ := hinv _
    _ = y * x := by rw [mul_inv_rev, ← hinv y, ← hinv x]

/-- The original finiteness implication holds for every positive exponent at most three. -/
theorem finite_of_small_exponent {G : Type u} [Group G] (hfg : Group.FG G) {n : ℕ}
    (hn : 0 < n) (hle : n ≤ 3) (h : ∀ g : G, g ^ n = 1) : Finite G := by
  have htors : IsMulTorsion G := fun x => isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h x⟩
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hone (x : G) : x = 1 := by simpa only [pow_one] using h x
    let : Subsingleton G := ⟨fun x y => (hone x).trans (hone y).symm⟩
    infer_instance
  · exact finite_of_torsion_commuting_conjugates hfg htors (fun x y => commute_of_square h x (y * x * y⁻¹))
  · exact finite_of_exponent_three hfg h

#print axioms commute_conjugate_of_cube
#print axioms finite_of_torsion_commuting_conjugates
#print axioms finite_of_exponent_three
#print axioms finite_of_small_exponent

end BurnsideSmallExponent
