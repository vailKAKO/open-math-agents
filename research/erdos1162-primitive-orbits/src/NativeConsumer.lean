import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1
import PrimitiveAffine
import Unit19GeneratorBounds

/-!
# Primitive input to the registered Roney-Dougal–Tracey transfer

These statements use the subgroup of `Equiv.Perm (Fin n)` and its action from
the actual imported transfer. The primitive-action hypothesis is explicit.
-/

namespace Unit19Native

open Unit19PrimitiveAffine Unit19GeneratorBounds
open scoped BigOperators

open OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1
  in
example : H2 =
    (∃ (C : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g : ℕ → ℝ, Monotone g →
      (∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
        (∀ i : Fin n, Nat.card (MulAction.orbit D i) < C) →
        (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
      ∀ n : ℕ, (Nat.card {A : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable A} : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + K * n * Real.sqrt n)) := rfl

theorem primitive_order (n : ℕ) (h₂ : 2 ≤ n) (D : Subgroup (Equiv.Perm (Fin n)))
    (hsolv : Group.IsSolvable D) (hprim : MulAction.IsPreprimitive D (Fin n)) :
    Nat.card D ≤ n ^ (Nat.log 2 n + 1) := by
  let _ : Group.IsSolvable D := hsolv
  let _ : MulAction.IsPreprimitive D (Fin n) := hprim
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩,
    fun h => by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega⟩⟩
  simpa only [Nat.card_fin] using card_le_pow_log (G := D) (X := Fin n)

theorem large_primitive_rank {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))),
      Group.IsSolvable D → MulAction.IsPreprimitive D (Fin n) → C ≤ n →
      (Group.rank D : ℝ) ≤ ε * n := by
  obtain ⟨C, hC⟩ := exists_rank_threshold hε
  refine ⟨max C 2, ?_⟩
  intro n D hsolv hprim hn
  have hn' : C ≤ n := (le_max_left C 2).trans hn
  have h₂ : 2 ≤ n := (le_max_right C 2).trans hn
  exact hC n D hn' h₂ (primitive_order n h₂ D hsolv hprim)

/-- A uniform bound for the cost of the affine-base argument on a large orbit. -/
private theorem exists_log_square_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ m : ℕ, C ≤ m → (((Nat.log 2 m + 1 : ℕ) : ℝ)) ^ 2 ≤ ε * m := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ≥ N, (k : ℝ) ^ 2 / 2 ^ k < ε / 2 :=
    Filter.eventually_atTop.1
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).eventually
        (gt_mem_nhds (half_pos hε)))
  refine ⟨2 ^ N, fun m hm => ?_⟩
  let k := Nat.log 2 m + 1
  have hk : N ≤ k := (Nat.le_log_of_pow_le (by decide : 1 < 2) hm).trans (Nat.le_succ _)
  have hm0 : m ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2 ^ N) hm).ne'
  have hpow : (2 : ℝ) ^ k ≤ (m : ℝ) * 2 := by
    have h := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hm0)
    dsimp [k]
    rw [pow_succ]
    exact_mod_cast h
  calc
    (k : ℝ) ^ 2 ≤ ε / 2 * 2 ^ k := ((div_lt_iff₀ (by positivity)).mp (hN k hk)).le
    _ ≤ ε / 2 * ((m : ℝ) * 2) := mul_le_mul_of_nonneg_left hpow (half_pos hε).le
    _ = ε * m := by ring

/-- The faithful action induced on one orbit. -/
abbrev orbitImage {G X : Type*} [Group G] [MulAction G X]
    (o : MulAction.orbitRel.Quotient G X) : Subgroup (Equiv.Perm o.orbit) :=
  (MulAction.toPermHom G o.orbit).range

/-- The large-orbit estimate of Proposition 6.2 for solvable groups whose
nontrivial orbit images are primitive. Fixed points contribute zero. -/
theorem large_primitive_orbit_rank {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
      (∀ o : MulAction.orbitRel.Quotient D (Fin n), Nat.card o.orbit = 1 ∨
        (C ≤ Nat.card o.orbit ∧ MulAction.IsPreprimitive (orbitImage o) o.orbit)) →
      (Group.rank D : ℝ) ≤ ε * n := by
  classical
  obtain ⟨C, hC⟩ := exists_log_square_threshold hε
  refine ⟨max C 2, fun n D hsolv horbits => ?_⟩
  let _ : Group.IsSolvable D := hsolv
  let Ω := MulAction.orbitRel.Quotient D (Fin n)
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let m (o : Ω) := Nat.card o.orbit
  let weight (o : Ω) := if m o = 1 then 0 else (Nat.log 2 (m o) + 1) ^ 2
  let f (g : D) (o : Ω) : orbitImage o := (MulAction.toPermHom D o.orbit).rangeRestrict g
  have hf : Function.Injective f := by
    intro g h heq
    apply eq_of_smul_eq_smul (α := Fin n)
    intro x
    let o : Ω := Quotient.mk'' x
    let y : o.orbit := ⟨x, MulAction.orbitRel.Quotient.mem_orbit.mpr rfl⟩
    exact congrArg (fun a : ∀ o : Ω, orbitImage o => ((a o : Equiv.Perm o.orbit) y).val) heq
  have hcard (o : Ω) : Nat.card (orbitImage o) ≤ 2 ^ weight o := by
    rcases horbits o with hs | ⟨hbig, hp⟩
    · let _ : Subsingleton o.orbit := (Nat.card_eq_one_iff_unique.mp hs).1
      let _ : Subsingleton (orbitImage o) :=
        ⟨fun a b => Subtype.ext (Equiv.ext fun _ => Subsingleton.elim _ _)⟩
      have hs' : m o = 1 := hs
      dsimp only [weight]
      rw [if_pos hs', pow_zero]
      exact (Nat.card_unique (α := orbitImage o)).le
    · have h₂ : 2 ≤ m o := (le_max_right C 2).trans hbig
      have hne : m o ≠ 1 := by omega
      let _ : Nontrivial o.orbit := Finite.one_lt_card_iff_nontrivial.mp (show 1 < m o by omega)
      let _ : MulAction.IsPreprimitive (orbitImage o) o.orbit := hp
      let _ : Group.IsSolvable (orbitImage o) :=
        Group.isSolvable_of_surjective (MulAction.toPermHom D o.orbit).rangeRestrict_surjective
      let k := Nat.log 2 (m o) + 1
      have horder : Nat.card (orbitImage o) ≤ m o ^ k := card_le_pow_log
      change Nat.card (orbitImage o) ≤ 2 ^ (if m o = 1 then 0 else k ^ 2)
      rw [if_neg hne]
      calc
        Nat.card (orbitImage o) ≤ m o ^ k := horder
        _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) (m o)).le k
        _ = 2 ^ (k ^ 2) := by rw [← pow_mul, pow_two]
  have hsum : Group.rank D ≤ ∑ o : Ω, weight o := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2 ^ Group.rank D ≤ Nat.card D := two_pow_rank_le_card D
      _ ≤ Nat.card (∀ o : Ω, orbitImage o) := Nat.card_le_card_of_injective f hf
      _ = ∏ o : Ω, Nat.card (orbitImage o) := Nat.card_pi
      _ ≤ ∏ o : Ω, 2 ^ weight o := Finset.prod_le_prod' (fun o _ => hcard o)
      _ = 2 ^ (∑ o : Ω, weight o) := Finset.prod_pow_eq_pow_sum _ _ _
  have hdeg : ∑ o : Ω, m o = n := by
    have h := Nat.card_congr (MulAction.selfEquivSigmaOrbits' D (Fin n))
    rwa [Nat.card_fin, Nat.card_sigma, eq_comm] at h
  have hweight (o : Ω) : (weight o : ℝ) ≤ ε * m o := by
    rcases horbits o with hs | ⟨hbig, _⟩
    · simp only [weight, m, hs, if_true, Nat.cast_zero, Nat.cast_one, mul_one, hε.le]
    · have h₂ : 2 ≤ m o := (le_max_right C 2).trans hbig
      have hne : m o ≠ 1 := by omega
      simpa only [weight, if_neg hne, Nat.cast_pow] using hC (m o) ((le_max_left C 2).trans hbig)
  calc
    (Group.rank D : ℝ) ≤ (∑ o : Ω, weight o : ℕ) := by exact_mod_cast hsum
    _ = ∑ o : Ω, (weight o : ℝ) := by norm_cast
    _ ≤ ∑ o : Ω, ε * m o := Finset.sum_le_sum (fun o _ => hweight o)
    _ = ε * n := by rw [← Finset.mul_sum, ← Nat.cast_sum, hdeg]

end Unit19Native

#print axioms Unit19Native.primitive_order
#print axioms Unit19Native.large_primitive_rank
#print axioms Unit19Native.large_primitive_orbit_rank
