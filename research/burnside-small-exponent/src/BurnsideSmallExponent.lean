import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1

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

namespace BurnsideSmallExponent

/-- The entries above the diagonal of a unitriangular three-by-three matrix over `ZMod 3`.
The coordinates in order are the entries in positions (1,2), (2,3), and (1,3). -/
@[ext] structure CubeHeisenberg where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3
  deriving DecidableEq, Fintype

namespace CubeHeisenberg

instance : Group CubeHeisenberg where
  one := ⟨0, 0, 0⟩
  mul p q := ⟨p.x + q.x, p.y + q.y, p.z + q.z + p.x * q.y⟩
  inv p := ⟨-p.x, -p.y, -p.z + p.x * p.y⟩
  mul_assoc p q r := by
    apply CubeHeisenberg.ext (add_assoc _ _ _) (add_assoc _ _ _)
    change p.z + q.z + p.x * q.y + r.z + (p.x + q.x) * r.y =
      p.z + (q.z + r.z + q.x * r.y) + p.x * (q.y + r.y)
    ring
  one_mul p := by
    apply CubeHeisenberg.ext (zero_add _) (zero_add _)
    change 0 + p.z + 0 * p.y = p.z
    simp
  mul_one p := by
    apply CubeHeisenberg.ext (add_zero _) (add_zero _)
    change p.z + 0 + p.x * 0 = p.z
    simp
  inv_mul_cancel p := by
    apply CubeHeisenberg.ext (neg_add_cancel _) (neg_add_cancel _)
    change -p.z + p.x * p.y + p.z + -p.x * p.y = 0
    ring

@[simp] private theorem mul_x (p q : CubeHeisenberg) : (p * q).x = p.x + q.x := rfl
@[simp] private theorem mul_y (p q : CubeHeisenberg) : (p * q).y = p.y + q.y := rfl
@[simp] private theorem mul_z (p q : CubeHeisenberg) : (p * q).z = p.z + q.z + p.x * q.y := rfl

theorem card : Nat.card CubeHeisenberg = 27 := by
  let coordinates : CubeHeisenberg ≃ ZMod 3 × ZMod 3 × ZMod 3 :=
    ⟨fun p ↦ (p.x, p.y, p.z), fun t ↦ ⟨t.1, t.2.1, t.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr coordinates, Nat.card_prod, Nat.card_prod, Nat.card_zmod]

/-- Both linear coordinates and the quadratic term in the central coordinate vanish in a cube. -/
theorem cube_eq_one (p : CubeHeisenberg) : p ^ 3 = 1 := by
  obtain ⟨x, y, z⟩ := p
  have h : (3 : ZMod 3) = 0 := by decide
  simp only [pow_succ, pow_zero, one_mul]
  apply CubeHeisenberg.ext
  · change x + x + x = 0
    linear_combination x * h
  · change y + y + y = 0
    linear_combination y * h
  · change z + z + x * y + z + (x + x) * y = 0
    linear_combination (z + x * y) * h

def first : CubeHeisenberg := ⟨1, 0, 0⟩
def second : CubeHeisenberg := ⟨0, 1, 0⟩

theorem generators_do_not_commute : first * second ≠ second * first := by decide

private def centralUnit : CubeHeisenberg := ⟨0, 0, 1⟩

private theorem generator_commutator :
    first * second * first⁻¹ * second⁻¹ = centralUnit := by decide

private theorem first_pow (n : ℕ) : first ^ n = ⟨n, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply CubeHeisenberg.ext <;> simp [first]

private theorem second_pow (n : ℕ) : second ^ n = ⟨0, n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply CubeHeisenberg.ext <;> simp [second]

private theorem centralUnit_pow (n : ℕ) : centralUnit ^ n = ⟨0, 0, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply CubeHeisenberg.ext <;> simp [centralUnit]

/-- The reversed order of the two horizontal generators makes the central exponent precisely
the third coordinate. -/
theorem generator_word (x y z : ZMod 3) :
    second ^ y.val * first ^ x.val * (first * second * first⁻¹ * second⁻¹) ^ z.val =
      ⟨x, y, z⟩ := by
  rw [second_pow, first_pow, generator_commutator, centralUnit_pow]
  apply CubeHeisenberg.ext <;> simp

def generators : Fin 2 → CubeHeisenberg := ![first, second]

private def fromFreeGroup : FreeGroup (Fin 2) →* CubeHeisenberg := FreeGroup.lift generators

private theorem fromFreeGroup_surjective : Function.Surjective fromFreeGroup := by
  rintro ⟨x, y, z⟩
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  refine ⟨b ^ y.val * a ^ x.val * (a * b * a⁻¹ * b⁻¹) ^ z.val, ?_⟩
  simp only [map_mul, map_pow, map_inv, fromFreeGroup, a, b, FreeGroup.lift_apply_of]
  exact generator_word x y z

theorem closure_generators : Subgroup.closure (Set.range generators) = ⊤ :=
  FreeGroup.lift_surjective_iff_closure_range_eq_top.1 fromFreeGroup_surjective

private theorem cubes_in_kernel :
    Subgroup.normalClosure {y : FreeGroup (Fin 2) | ∃ x : FreeGroup (Fin 2), y = x ^ 3}
      ≤ fromFreeGroup.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨x, rfl⟩
  exact MonoidHom.mem_ker.2 (by rw [map_pow, cube_eq_one])

/-- The map from the native quotient by all cubes evaluating its two generators at
the elementary unitriangular matrices. -/
def fromCubeQuotient :
    (FreeGroup (Fin 2) ⧸
      Subgroup.normalClosure {y : FreeGroup (Fin 2) | ∃ x : FreeGroup (Fin 2), y = x ^ 3})
    →* CubeHeisenberg :=
  QuotientGroup.lift _ fromFreeGroup cubes_in_kernel

theorem fromCubeQuotient_surjective : Function.Surjective fromCubeQuotient :=
  QuotientGroup.lift_surjective_of_surjective _ fromFreeGroup fromFreeGroup_surjective cubes_in_kernel

end CubeHeisenberg

/-- The concrete three-dimensional Heisenberg quotient gives the lower bound for the finite
free two-generator group of exponent three, in the native quotient presentation. -/
theorem twentySeven_le_card_literal_cube_quotient
    (hfin : Finite (FreeGroup (Fin 2) ⧸
      Subgroup.normalClosure {y : FreeGroup (Fin 2) | ∃ x : FreeGroup (Fin 2), y = x ^ 3})) :
    27 ≤ Nat.card (FreeGroup (Fin 2) ⧸
      Subgroup.normalClosure {y : FreeGroup (Fin 2) | ∃ x : FreeGroup (Fin 2), y = x ^ 3}) := by
  rw [← CubeHeisenberg.card]
  exact Nat.card_le_card_of_surjective _ CubeHeisenberg.fromCubeQuotient_surjective

end BurnsideSmallExponent

#print axioms BurnsideSmallExponent.CubeHeisenberg.card
#print axioms BurnsideSmallExponent.CubeHeisenberg.cube_eq_one
#print axioms BurnsideSmallExponent.CubeHeisenberg.generators_do_not_commute
#print axioms BurnsideSmallExponent.CubeHeisenberg.generator_word
#print axioms BurnsideSmallExponent.CubeHeisenberg.closure_generators
#print axioms BurnsideSmallExponent.CubeHeisenberg.fromCubeQuotient_surjective
#print axioms BurnsideSmallExponent.twentySeven_le_card_literal_cube_quotient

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

namespace BurnsideSmallExponent

universe u

/-- The free group on `α` subject to the exponent-`n` law. For `α = Fin 2` this is
the quotient in `OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1.H2`. -/
abbrev FreeExponentQuotient (α : Type u) (n : ℕ) :=
  FreeGroup α ⧸ Subgroup.normalClosure {y : FreeGroup α | ∃ x : FreeGroup α, y = x ^ n}

theorem power_law_freeExponentQuotient (α : Type u) (n : ℕ)
    (g : FreeExponentQuotient α n) : g ^ n = 1 := by
  let N := Subgroup.normalClosure {y : FreeGroup α | ∃ x : FreeGroup α, y = x ^ n}
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N g
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (N := N) _).mpr (Subgroup.subset_normalClosure ⟨x, rfl⟩)

theorem finite_freeExponentQuotient_small (α : Type u) [Finite α] {n : ℕ}
    (hn : 0 < n) (hle : n ≤ 3) : Finite (FreeExponentQuotient α n) :=
  finite_of_small_exponent inferInstance hn hle (power_law_freeExponentQuotient α n)

/-- The original counterexample assertion can equivalently quantify over exponents at least four. -/
theorem bounded_burnside_iff_counterexample_at_least_four :
    (type_of% @BoundedBurnsideProblem.bounded_burnside_problem) ↔
      ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (n : ℕ),
        4 ≤ n ∧ (∀ g : G, g ^ n = 1) ∧ Infinite G := by
  constructor
  · intro h
    by_contra hnone
    apply h
    intro G _ hfg n hn hp
    by_cases hbig : 4 ≤ n
    · by_contra hfin
      exact hnone ⟨G, inferInstance, hfg, n, hbig, hp, not_finite_iff_infinite.mp hfin⟩
    · exact finite_of_small_exponent hfg hn (by omega) hp
  · rintro ⟨G, inst, hfg, n, hbig, hp, hinf⟩ hall
    let : Group G := inst
    exact not_finite_iff_infinite.mpr hinf (hall G hfg n (by omega) hp)

private theorem closure_pair_cubeQuotient :
    let q : FreeGroup (Fin 2) →* FreeExponentQuotient (Fin 2) 3 := QuotientGroup.mk' _
    Subgroup.closure ({q (FreeGroup.of 0), q (FreeGroup.of 1)} :
      Set (FreeExponentQuotient (Fin 2) 3)) = ⊤ := by
  dsimp only
  let q : FreeGroup (Fin 2) →* FreeExponentQuotient (Fin 2) 3 := QuotientGroup.mk' _
  let K := Subgroup.closure ({q (FreeGroup.of 0), q (FreeGroup.of 1)} :
    Set (FreeExponentQuotient (Fin 2) 3))
  change K = ⊤
  have h : Subgroup.closure (Set.range (FreeGroup.of : Fin 2 → FreeGroup (Fin 2))) ≤
      K.comap q := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    apply Subgroup.subset_closure
    fin_cases i <;> simp
  rw [FreeGroup.closure_range_of] at h
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ g
  exact h (Subgroup.mem_top w)

/-- The literal two-generator free Burnside group at exponent three has order 27. -/
theorem card_freeExponentQuotient_two_three :
    Nat.card (FreeExponentQuotient (Fin 2) 3) = 27 := by
  let : Finite (FreeExponentQuotient (Fin 2) 3) :=
    finite_freeExponentQuotient_small (Fin 2) (by decide) (by decide)
  have h := power_law_freeExponentQuotient (Fin 2) 3
  exact le_antisymm
    (card_le_twentySeven_of_two_generators h (commute_conjugate_of_cube h) closure_pair_cubeQuotient)
    (twentySeven_le_card_literal_cube_quotient inferInstance)

/-- The canonical map evaluating the two generators identifies the free quotient with
the unitriangular group over `ZMod 3`. -/
noncomputable def cubeQuotientMulEquivHeisenberg :
    FreeExponentQuotient (Fin 2) 3 ≃* CubeHeisenberg := by
  let : Finite (FreeExponentQuotient (Fin 2) 3) :=
    finite_freeExponentQuotient_small (Fin 2) (by decide) (by decide)
  apply MulEquiv.ofBijective CubeHeisenberg.fromCubeQuotient
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  exact ⟨CubeHeisenberg.fromCubeQuotient_surjective,
    card_freeExponentQuotient_two_three.trans CubeHeisenberg.card.symm⟩

/-- The exact all-exponents quotient in the first registered reduction, evaluated at three.
The registered assertion supplies its hypotheses in the same order as the finite-group theorem. -/
theorem finite_at_three_using_R1_H2
    (h : OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1.H2) :
    Finite (FreeExponentQuotient (Fin 2) 3) :=
  finite_of_exponent_three (h 3).1 (h 3).2

#print axioms power_law_freeExponentQuotient
#print axioms finite_freeExponentQuotient_small
#print axioms bounded_burnside_iff_counterexample_at_least_four
#print axioms card_freeExponentQuotient_two_three
#print axioms cubeQuotientMulEquivHeisenberg
#print axioms finite_at_three_using_R1_H2

end BurnsideSmallExponent
