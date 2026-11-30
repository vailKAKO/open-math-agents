import Mathlib

/-!
A190638 fourth-power residue obstruction, 2026-11-30.
Source predicate: https://oeis.org/A190638, Alzhekeyev Ascar M (2011),
Lean translation @bear20252026. The baseline `term_facts` is copied from
the frozen Compatibility.lean and credits @ellisjr R1 and
@YevhenDiachenko0 R2, upstream 23ad832c97ae0637c8780023bfb7687327e9af96.
No conjecture-containing statement module is imported.
-/

namespace A190638FourthPower

def isTerm (n : ℕ) : Prop :=
  1 ≤ n ∧
    let b := n * (2 * n - 1)
    let x := (2 ^ (b - 1) - 1) % b
    let y := ((2 * n - 1) ^ (b - 1) - 1) % b
    x % n = 0 ∧ y % n = 0 ∧ y - x = n

lemma cast_mod_dvd {m b : ℕ} (hmb : m ∣ b) (A : ℕ) :
    ((A % b : ℕ) : ZMod m) = (A : ZMod m) := by
  obtain ⟨c, rfl⟩ := hmb
  conv_rhs => rw [← Nat.mod_add_div A (m * c)]
  push_cast
  simp

-- A term is at least 2, is 1 modulo 4, and satisfies 2^b = -1 modulo m (after R1).
lemma term_facts (n : ℕ) (h : isTerm n) :
    n % 4 = 1 ∧ 2 ≤ n ∧ (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1 := by
  obtain ⟨hn1, h2⟩ := h
  simp only at h2
  obtain ⟨_, _, hyx⟩ := h2
  rcases Nat.eq_or_lt_of_le hn1 with h1 | hn2
  · subst h1; norm_num at hyx
  set m := 2 * n - 1 with hm
  set b := n * m with hb
  have hm3 : 3 ≤ m := by omega
  have hmodd : Odd m := ⟨n - 1, by omega⟩
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  have hyx' : ((m) ^ (b - 1) - 1) % b = (2 ^ (b - 1) - 1) % b + n := by omega
  have hc := congrArg (Nat.cast : ℕ → ZMod m) hyx'
  have hmb : m ∣ b := Dvd.intro_left n rfl
  push_cast [cast_mod_dvd hmb] at hc
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_sub Nat.one_le_two_pow] at hc
  push_cast at hc
  rw [ZMod.natCast_self, zero_pow (by omega)] at hc
  have hn2' : (2 * n : ZMod m) = 1 := by
    have : 2 * n = m + 1 := by omega
    have h' := congrArg (Nat.cast : ℕ → ZMod m) this
    push_cast at h'
    rw [h', ZMod.natCast_self, zero_add]
  have hpow : (2 : ZMod m) ^ b = -1 := by
    have : b = (b - 1) + 1 := by omega
    rw [this, pow_succ]
    linear_combination (-2) * hc - hn2'
  refine ⟨?_, hn2, hpow⟩
  rcases Nat.even_or_odd b with ⟨c, hcb⟩ | ⟨c, hcb⟩
  · have hsq : IsSquare (((-1 : ℤ)) : ZMod m) := ⟨2 ^ c, by
      push_cast; rw [← pow_add, ← hcb, hpow]⟩
    have hJ : jacobiSym (-1) m ≠ -1 := fun hj => ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq
    rw [jacobiSym.at_neg_one hmodd] at hJ
    have hne : Even n := by
      have : Even b := ⟨c, hcb⟩
      rw [hb, Nat.even_mul] at this
      rcases this with h | h
      · exact h
      · exact absurd h (Nat.not_even_iff_odd.mpr hmodd)
    have h3 : m % 4 = 3 := by obtain ⟨k, hk⟩ := hne; omega
    exact absurd (ZMod.χ₄_nat_three_mod_four h3) hJ
  · have hsq : IsSquare (((-2 : ℤ)) : ZMod m) := ⟨2 * 2 ^ c, by
      have : (2 * 2 ^ c) * (2 * 2 ^ c) = (2 : ZMod m) * 2 ^ (2 * c + 1) := by ring
      rw [this, ← hcb, hpow]; push_cast; ring⟩
    have hJ : jacobiSym (-2) m ≠ -1 := fun hj => ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq
    rw [jacobiSym.at_neg_two hmodd, ZMod.χ₈'_nat_eq_if_mod_eight] at hJ
    have hno : Odd n := by
      have : Odd b := ⟨c, hcb⟩
      rw [hb, Nat.odd_mul] at this
      exact this.1
    obtain ⟨k, hk⟩ := hno
    by_contra hcon
    have h5 : m % 8 = 5 := by omega
    have h2 : m % 2 = 1 := by omega
    simp [h5, h2] at hJ



/-- The local signature of a fourth root of -1; its Legendre symbol is
determined by the prime modulo 16. -/
lemma prime_fourth_root_signature (x : ℤ) (q : ℕ) (hq : q.Prime)
    (hodd : Odd q) (hpow : (x : ZMod q) ^ 4 = -1) :
    (q % 16 = 1 ∧ jacobiSym x q = 1) ∨
    (q % 16 = 9 ∧ jacobiSym x q = -1) := by
  let : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by intro h; subst q; norm_num at hodd
  have hneg : (-1 : ZMod q) ≠ 1 := by
    intro h
    have hz : (2 : ZMod q) = 0 := by linear_combination -h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hx : (x : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at hpow
    exact neg_ne_zero.mpr one_ne_zero hpow.symm
  have ho : orderOf (x : ZMod q) = 8 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 2)
    · norm_num only [Nat.reducePow]
      rw [hpow]
      exact hneg
    · change (x : ZMod q) ^ (4 * 2) = 1
      rw [pow_mul, hpow]
      norm_num
  have hd : 8 ∣ q - 1 := by
    rw [← ho]
    exact ZMod.orderOf_dvd_card_sub_one hx
  have hq8 : q % 8 = 1 := by
    obtain ⟨k, hk⟩ := hd
    have := hq.two_le
    omega
  have he : q / 2 = 4 * (q / 8) := by omega
  have hcast : (legendreSym q x : ZMod q) = (-1 : ZMod q) ^ (q / 8) := by
    rw [legendreSym.eq_pow, he, pow_mul, hpow]
  have hcases := legendreSym.eq_one_or_neg_one q hx
  have hres : q % 16 = 1 ∨ q % 16 = 9 := by omega
  rcases hres with h1 | h9
  · left
    refine ⟨h1, ?_⟩
    have heven : Even (q / 8) := by exact ⟨q / 16, by omega⟩
    rw [heven.neg_one_pow] at hcast
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    rcases hcases with h | h
    · exact h
    · rw [h] at hcast
      push_cast at hcast
      exact (hneg hcast).elim
  · right
    refine ⟨h9, ?_⟩
    have hodd' : Odd (q / 8) := by exact ⟨q / 16, by omega⟩
    rw [hodd'.neg_one_pow] at hcast
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    rcases hcases with h | h
    · rw [h] at hcast
      push_cast at hcast
      exact (hneg hcast.symm).elim
    · exact h

/-- Multiplicativity makes the local signs cancel exactly when the modulus
is 1 modulo 16. No primality or squarefreeness of the modulus is assumed. -/
lemma fourth_root_signature (x : ℤ) (m : ℕ) (hodd : Odd m)
    (hpow : (x : ZMod m) ^ 4 = -1) :
    (m % 16 = 1 ∧ jacobiSym x m = 1) ∨
    (m % 16 = 9 ∧ jacobiSym x m = -1) := by
  induction m using Nat.recOnMul with
  | zero => simp at hodd
  | one => exact Or.inl ⟨by norm_num, jacobiSym.one_right x⟩
  | prime q hq => exact prime_fourth_root_signature x q hq hodd hpow
  | mul u v ihu ihv =>
    obtain ⟨hu, hv⟩ := Nat.odd_mul.mp hodd
    have hu0 : u ≠ 0 := by intro h; subst u; simp at hu
    have hv0 : v ≠ 0 := by intro h; subst v; simp at hv
    have hpu : (x : ZMod u) ^ 4 = -1 := by
      have hc := congrArg (ZMod.castHom (dvd_mul_right u v) (ZMod u)) hpow
      simpa only [map_pow, map_intCast, map_neg, map_one] using hc
    have hpv : (x : ZMod v) ^ 4 = -1 := by
      have hc := congrArg (ZMod.castHom (dvd_mul_left v u) (ZMod v)) hpow
      simpa only [map_pow, map_intCast, map_neg, map_one] using hc
    rcases ihu hu hpu with ⟨hu1, hju⟩ | ⟨hu9, hju⟩ <;>
      rcases ihv hv hpv with ⟨hv1, hjv⟩ | ⟨hv9, hjv⟩ <;>
      simp [Nat.mul_mod, jacobiSym.mul_right' x hu0 hv0, *]

/-- A fourth root of -1 modulo an odd integer that is 1 modulo 16 has
Jacobi symbol 1, even though it need not be a square modulo that integer. -/
lemma jacobi_one_of_fourth_root (x : ℤ) (m : ℕ) (hm : m % 16 = 1)
    (hpow : (x : ZMod m) ^ 4 = -1) : jacobiSym x m = 1 := by
  have hodd : Odd m := ⟨m / 2, by omega⟩
  rcases fourth_root_signature x m hodd hpow with h | h
  · exact h.2
  · omega

/-- Odd powers preserve the Jacobi symbol, including its zero value. -/
lemma jacobi_odd_power (a : ℤ) (m b : ℕ) (hb : Odd b) :
    jacobiSym (a ^ b) m = jacobiSym a m := by
  rw [jacobiSym.pow_left]
  rcases jacobiSym.trichotomy a m with h | h | h
  · rw [h, zero_pow (show b ≠ 0 by obtain ⟨k, hk⟩ := hb; omega)]
  · rw [h, one_pow]
  · rw [h, hb.neg_one_pow]

/-- The same local-to-global signature holds after an arbitrary odd power. -/
lemma odd_fourth_power_signature (a : ℤ) (m b : ℕ)
    (hm : Odd m) (hb : Odd b)
    (hpow : (a : ZMod m) ^ (4 * b) = -1) :
    (m % 16 = 1 ∧ jacobiSym a m = 1) ∨
    (m % 16 = 9 ∧ jacobiSym a m = -1) := by
  have hroot : ((a ^ b : ℤ) : ZMod m) ^ 4 = -1 := by
    push_cast
    rw [← pow_mul, Nat.mul_comm b 4]
    exact hpow
  simpa only [jacobi_odd_power a m b hb] using fourth_root_signature (a ^ b) m hm hroot

/-- The odd power can be removed after taking the Jacobi symbol. -/
lemma jacobi_one_of_odd_fourth_power (a : ℤ) (m b : ℕ)
    (hm : m % 16 = 1) (hb : Odd b)
    (hpow : (a : ZMod m) ^ (4 * b) = -1) : jacobiSym a m = 1 := by
  have hodd : Odd m := ⟨m / 2, by omega⟩
  rcases odd_fourth_power_signature a m b hodd hb hpow with h | h
  · exact h.2
  · omega

/-- The complementary congruence converts a half-power into a root of -1. -/
lemma neg_one_of_half_power {R : Type*} [CommRing R] (a : R) (r b : ℕ)
    (hhalf : 2 * a ^ r = 1) (hpow : (2 : R) ^ b = -1) :
    a ^ (r * b) = -1 := by
  have hc := congrArg (fun y : R => y ^ b) hhalf
  rw [mul_pow, hpow, one_pow, ← pow_mul] at hc
  linear_combination -hc

/-- For this unbounded family of exact complementary moduli, no odd
exponent of 2 can give -1. The A190638 exponent is one special case. -/
theorem no_odd_negative_power_of_three_mod_four (a b : ℕ)
    (ha : a % 4 = 3) (hbodd : Odd b) :
    (2 : ZMod (2 * a ^ 4 - 1)) ^ b ≠ -1 := by
  intro hpow
  have ha3 : 3 ≤ a := by omega
  have hn : 2 ≤ a ^ 4 := by
    have hh := pow_le_pow_left' ha3 4
    norm_num at hh
    omega
  set m := 2 * a ^ 4 - 1 with hm
  have haodd : Odd a := ⟨a / 2, by omega⟩
  have ha8 : a % 8 = 3 ∨ a % 8 = 7 := by omega
  have ha4mod8 : a ^ 4 % 8 = 1 := by
    rcases ha8 with ha8 | ha8 <;> simp [Nat.pow_mod, ha8]
  have hm16 : m % 16 = 1 := by omega
  have hhalf : (2 : ZMod m) * (a : ZMod m) ^ 4 = 1 := by
    have hnat : 2 * a ^ 4 = m + 1 := by omega
    have hc := congrArg (Nat.cast : ℕ → ZMod m) hnat
    push_cast at hc
    simpa using hc
  have hroot := neg_one_of_half_power (a : ZMod m) 4 b hhalf hpow
  have hj : jacobiSym (a : ℤ) m = 1 := by
    apply jacobi_one_of_odd_fourth_power (a : ℤ) m b hm16 hbodd
    simpa only [Int.cast_natCast] using hroot
  have hm4 : m % 4 = 1 := by omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' haodd hm4] at hj
  have hjmod : jacobiSym (m : ℤ) a = jacobiSym (-1) a := by
    apply jacobiSym.mod_left'
    have he : (m : ℤ) = 2 * (a : ℤ) ^ 4 - 1 := by
      rw [hm, Nat.cast_sub (by omega : 1 ≤ 2 * a ^ 4)]
      push_cast
      ring
    rw [he]
    change Int.ModEq (a : ℤ) (2 * (a : ℤ) ^ 4 - 1) (-1)
    have hd : (a : ℤ) ∣ 2 * (a : ℤ) ^ 4 := ⟨2 * (a : ℤ) ^ 3, by ring⟩
    have hh := (Int.modEq_zero_iff_dvd.mpr hd).sub (Int.ModEq.refl 1)
    simpa only [zero_sub] using hh
  rw [hjmod, jacobiSym.at_neg_one haodd, ZMod.χ₄_nat_three_mod_four ha] at hj
  norm_num at hj

/-- All fourth powers with base 3 modulo 4 are excluded from the exact
source predicate, using the preceding B-only obstruction. -/
theorem not_term_fourth_power_three_mod_four (a : ℕ) (ha : a % 4 = 3) :
    ¬ isTerm (a ^ 4) := by
  intro h
  obtain ⟨_, hn, hpow⟩ := term_facts (a ^ 4) h
  have haodd : Odd a := ⟨a / 2, by omega⟩
  have hmodd : Odd (2 * a ^ 4 - 1) := ⟨a ^ 4 - 1, by omega⟩
  have hbodd : Odd (a ^ 4 * (2 * a ^ 4 - 1)) := haodd.pow.mul hmodd
  exact no_odd_negative_power_of_three_mod_four a _ ha hbodd hpow

/-- A prime fourth-power term would have prime base 1 modulo 4.
The argument in fact applies to every natural base. -/
theorem fourth_power_base_one_mod_four (a : ℕ) (h : isTerm (a ^ 4)) : a % 4 = 1 := by
  have hn4 := (term_facts (a ^ 4) h).1
  have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases ha4 with h0 | h1 | h2 | h3
  · simp [Nat.pow_mod, h0] at hn4
  · exact h1
  · simp [Nat.pow_mod, h2] at hn4
  · exact (not_term_fourth_power_three_mod_four a h3 h).elim

/-- Every divisor of the complementary modulus has this exact signature.
For a prime divisor q, the second component is the Legendre symbol of a.
In particular all prime divisors are 1 modulo 8. -/
theorem fourth_power_divisor_signature (a d : ℕ) (h : isTerm (a ^ 4))
    (hd : d ∣ 2 * a ^ 4 - 1) :
    (d % 16 = 1 ∧ jacobiSym (a : ℤ) d = 1) ∨
    (d % 16 = 9 ∧ jacobiSym (a : ℤ) d = -1) := by
  obtain ⟨_, hn, hpow⟩ := term_facts (a ^ 4) h
  have ha4 := fourth_power_base_one_mod_four a h
  have haodd : Odd a := ⟨a / 2, by omega⟩
  set m := 2 * a ^ 4 - 1 with hm
  set b := a ^ 4 * m with hb
  have hmodd : Odd m := ⟨a ^ 4 - 1, by omega⟩
  have hbodd : Odd b := haodd.pow.mul hmodd
  have hdodd : Odd d := by
    obtain ⟨c, hc⟩ := hd
    rw [hc, Nat.odd_mul] at hmodd
    exact hmodd.1
  have hhalf : (2 : ZMod m) * (a : ZMod m) ^ 4 = 1 := by
    have hnat : 2 * a ^ 4 = m + 1 := by omega
    have hc := congrArg (Nat.cast : ℕ → ZMod m) hnat
    push_cast at hc
    simpa using hc
  have hroot := neg_one_of_half_power (a : ZMod m) 4 b hhalf hpow
  have hrootd : (a : ZMod d) ^ (4 * b) = -1 := by
    have hc := congrArg (ZMod.castHom hd (ZMod d)) hroot
    simpa only [map_pow, map_natCast, map_neg, map_one] using hc
  apply odd_fourth_power_signature (a : ℤ) d b hdodd hbodd
  simpa only [Int.cast_natCast] using hrootd

#print axioms prime_fourth_root_signature
#print axioms fourth_root_signature
#print axioms jacobi_one_of_odd_fourth_power
#print axioms no_odd_negative_power_of_three_mod_four
#print axioms not_term_fourth_power_three_mod_four
#print axioms fourth_power_base_one_mod_four
#print axioms fourth_power_divisor_signature

end A190638FourthPower
