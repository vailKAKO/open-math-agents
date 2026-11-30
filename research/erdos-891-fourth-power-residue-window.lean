import Mathlib

/-!
The partially addressed target is H1 of rickmanelius's merged reduction #38051,
Erdos891.erdos_891.variants.case_k_2.R1.H3.R1.
<https://github.com/lefttosolve2/open-math-agents/pull/38051>

The original problem is from Erdős and Selfridge, *Some Problems on the Prime
Factors of Consecutive Integers* (1967).
<https://www.renyi.hu/~p_erdos/1967-21.pdf>
-/

open ArithmeticFunction Filter Finset
open scoped ArithmeticFunction.omega

namespace KnownNumber.Erdos891

/-- The exact hypothesis of the merged reduction. -/
def H1 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → M = 2 ^ a * 3 ^ b → a % 4 = 0 → b % 4 = 2 →
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m

private lemma coprime_24_of_mod_23 {q : ℕ} (hq : q % 24 = 23) : Nat.Coprime 24 q := by
  rw [Nat.Coprime, Nat.gcd_rec, hq]
  decide

private lemma unit_square_mod_24 {p : ℕ} (hp : Nat.Coprime 24 p) :
    (p : ZMod 24) ^ 2 = 1 := by
  have finite : ∀ r : Fin 24, Nat.Coprime r.val 24 → (r.val : ZMod 24) ^ 2 = 1 := by
    decide +kernel
  rw [Nat.Coprime, Nat.gcd_rec] at hp
  simpa only [ZMod.natCast_mod] using finite ⟨p % 24, Nat.mod_lt _ (by decide)⟩ hp

private lemma two_factors_of_mod_23 {q p : ℕ} (hq : q % 24 = 23)
    (hp : p.Prime) (hd : p ∣ q) (hres : p % 24 ≠ 23) : 2 ≤ ω q := by
  have hpos := cardDistinctFactors_pos.mpr (show 1 < q by omega)
  by_contra! h
  have hone : ω q = 1 := by omega
  obtain ⟨r, e, hr, _, he⟩ := (isPrimePow_nat_iff q).mp (cardDistinctFactors_eq_one_iff.mp hone)
  have hpr := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow (he ▸ hd))
  subst r
  have hs := unit_square_mod_24 ((coprime_24_of_mod_23 hq).of_dvd_right hd)
  have hcast : (q : ZMod 24) = 23 := by rw [← ZMod.natCast_mod q 24, hq]; norm_num
  rw [← he, Nat.cast_pow] at hcast
  rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩
  · simp only [pow_mul, hs, one_pow] at hcast
    exact (by decide : (1 : ZMod 24) ≠ 23) hcast
  · simp only [pow_succ, pow_mul, hs, one_pow, one_mul] at hcast
    have hval : (23 : ZMod 24).val = 23 := by decide
    exact hres (by simpa [hval] using congrArg ZMod.val hcast)

/-- A prime divisor in a different residue class forces a third distinct factor. -/
theorem window_of_cofactor {M d q p : ℕ} (hd : d.Prime) (hd3 : d ≤ 3)
    (hd24 : d ∣ 24) (hfactor : M - d = d * q) (hq : q % 24 = 23)
    (hp : p.Prime) (hdvd : p ∣ q) (hres : p % 24 ≠ 23) :
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  refine ⟨M - d, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [hfactor, cardDistinctFactors_mul ((coprime_24_of_mod_23 hq).of_dvd_left hd24),
    cardDistinctFactors_apply_prime hd]
  have := two_factors_of_mod_23 hq hp hdvd hres
  omega

private lemma power_remainder {R : Type*} [Monoid R] {x : R} {k : ℕ} (hx : x ^ k = 1) (n : ℕ) :
    x ^ n = x ^ (n % k) := by
  conv_lhs => rw [← Nat.mod_add_div n k, pow_add, pow_mul, hx, one_pow, mul_one]

/-- This includes part of the prior residual class u ≡ 2 (mod 3), v ≡ 4 (mod 6). -/
theorem window_mod_31 (u v : ℕ) (hu : 0 < u) (hu5 : u % 5 = 2) (hv30 : v % 30 = 10) :
    let M := 9 * (2 ^ u * 3 ^ v) ^ 4
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  let M := 9 * ((2 : ℕ) ^ u * 3 ^ v) ^ 4
  have h31 : M % 31 = 2 := by
    apply (ZMod.natCast_eq_natCast_iff M 2 31).mp
    dsimp [M]
    push_cast
    rw [power_remainder (by decide : (2 : ZMod 31) ^ 5 = 1) u,
      power_remainder (by decide : (3 : ZMod 31) ^ 30 = 1) v, hu5, hv30]
    decide
  have h48 : 48 ∣ M := by
    have hEven : 2 ∣ (2 : ℕ) ^ u * 3 ^ v := dvd_mul_of_dvd_left (dvd_pow_self 2 hu.ne') _
    exact mul_dvd_mul (by decide : 3 ∣ 9) (pow_dvd_pow_of_dvd hEven 4)
  have hM : 0 < M := by dsimp [M]; positivity
  exact window_of_cofactor Nat.prime_two (by decide) (by decide) (q := M / 2 - 1)
    (by omega) (by omega) (p := 31) (by decide) (by omega) (by decide)

#print axioms window_of_cofactor
#print axioms window_mod_31

end KnownNumber.Erdos891
