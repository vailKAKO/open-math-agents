import Mathlib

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
