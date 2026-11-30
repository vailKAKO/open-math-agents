import Mathlib

/-!
Standalone research on OEIS A190638, 2026-11-30.
Source: https://oeis.org/A190638 (Alzhekeyev Ascar M, 2011).
The exact source definition, translated by @bear20252026, is copied below. `cast_mod_dvd` and `term_facts`
are reproduced from local R2 by @YevhenDiachenko0
(upstream commit 23ad832c97ae0637c8780023bfb7687327e9af96); the modulo-4 argument is credited there to
ellisjr's R1. Prior related work: @leonidasbuechler, desk note #501098 (2026-11-29),
already proved the prime-square Wieferich obstruction and exclusion of9.
The corresponding lemmas below were independently derived and are not new results.
The note also states the two-power characterization informally; this file
supplies its checked reverse CRT implication.
No target statement module containing `sorry` is imported.
-/
namespace A190638Research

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


/-- The defining x congruence, absent from the previous least-prime-factor reduction. -/
lemma term_pow_one (n : ℕ) (h : isTerm n) :
    (2 : ZMod n) ^ (n * (2 * n - 1) - 1) = 1 := by
  have hx := h.2.1
  have hc := congrArg (Nat.cast : ℕ → ZMod n) hx
  rw [ZMod.natCast_mod] at hc
  rw [cast_mod_dvd (dvd_mul_right n (2 * n - 1))] at hc
  rw [Nat.cast_sub Nat.one_le_two_pow] at hc
  push_cast at hc
  linear_combination hc

/-- Every divisor of n inherits the x congruence. -/
lemma term_pow_one_of_dvd (n d : ℕ) (h : isTerm n) (hd : d ∣ n) :
    (2 : ZMod d) ^ (n * (2 * n - 1) - 1) = 1 := by
  have hc := congrArg (ZMod.castHom hd (ZMod d)) (term_pow_one n h)
  simpa only [map_pow, map_ofNat, map_one] using hc

/-- The order of 2 modulo n is relatively prime to all of n(2n-1). -/
lemma term_order_coprime (n : ℕ) (h : isTerm n) :
    (orderOf (2 : ZMod n)).Coprime (n * (2 * n - 1)) := by
  have hn := (term_facts n h).2.1
  have hb : 1 ≤ n * (2 * n - 1) := Nat.mul_pos (by omega) (by omega)
  have hd := orderOf_dvd_of_pow_eq_one (term_pow_one n h)
  apply Nat.Coprime.of_dvd_left hd
  have hc : (n * (2 * n - 1) - 1).Coprime ((n * (2 * n - 1) - 1) + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  simpa only [Nat.sub_add_cancel hb] using hc

/-- A prime square dividing a term forces a base-2 Wieferich congruence. -/
lemma prime_square_wieferich (n p : ℕ) (h : isTerm n) (hp : p.Prime)
    (hpp : p ^ 2 ∣ n) : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  have h4 := (term_facts n h).1
  have hn := (term_facts n h).2.1
  have h2n : Nat.Coprime 2 n := by
    rw [Nat.coprime_two_left]
    exact ⟨n / 2, by omega⟩
  have h2pp : Nat.Coprime 2 (p ^ 2) := h2n.of_dvd_right hpp
  have heuler : (2 : ZMod (p ^ 2)) ^ ((p ^ 2).totient) = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff (2 ^ (p ^ 2).totient) 1 (p ^ 2)).mpr
      (Nat.ModEq.pow_totient h2pp)
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hh
  rw [Nat.totient_prime_pow_succ hp 1, pow_one] at heuler
  have hord := orderOf_dvd_of_pow_eq_one (term_pow_one_of_dvd n (p ^ 2) h hpp)
  have hb : 1 ≤ n * (2 * n - 1) := Nat.mul_pos (by omega) (by omega)
  have hc : (n * (2 * n - 1) - 1).Coprime (n * (2 * n - 1)) := by
    have hc : (n * (2 * n - 1) - 1).Coprime ((n * (2 * n - 1) - 1) + 1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    simpa only [Nat.sub_add_cancel hb] using hc
  have hpb : p ∣ n * (2 * n - 1) :=
    (dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) hpp).trans (dvd_mul_right n _)
  have hcop := Nat.Coprime.of_dvd hord hpb hc
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact hcop.dvd_mul_left.mp (orderOf_dvd_of_pow_eq_one heuler)

lemma nine_not_dvd (n : ℕ) (h : isTerm n) : ¬ 9 ∣ n := by
  intro hn
  have hh := prime_square_wieferich n 3 h Nat.prime_three hn
  norm_num at hh
  exact (by decide : (4 : ZMod 9) ≠ 1) hh

lemma twentyfive_not_dvd (n : ℕ) (h : isTerm n) : ¬ 25 ∣ n := by
  intro hn
  have hh := prime_square_wieferich n 5 h (by norm_num) hn
  norm_num at hh
  exact (by decide : (16 : ZMod 25) ≠ 1) hh

/-- A prime factor of 2n-1 with no order support in n(2n-1) must be 3. -/
lemma prime_factor_eq_three_of_coprime (n q : ℕ) (h : isTerm n) (hq : q.Prime)
    (hqm : q ∣ 2 * n - 1) (hcop : (n * (2 * n - 1)).Coprime (q - 1)) : q = 3 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn := (term_facts n h).2.1
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hqm
    omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpowq : (2 : ZMod q) ^ (n * (2 * n - 1)) = -1 := by
    have hh := congrArg (ZMod.castHom hqm (ZMod q)) (term_facts n h).2.2
    simpa only [map_pow, map_neg, map_one, map_ofNat] using hh
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro hzero
    have hdiv := (ZMod.natCast_eq_zero_iff 2 q).mp hzero
    have := Nat.le_of_dvd (by norm_num) hdiv
    omega
  have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hsq : (2 : ZMod q) ^ (2 * (n * (2 * n - 1))) = 1 := by
    rw [mul_comm, pow_mul, hpowq]
    norm_num
  have hg2 : Nat.gcd (2 * (n * (2 * n - 1))) (q - 1) ∣ 2 := by
    rw [Nat.Coprime.gcd_mul_right_cancel 2 hcop]
    exact Nat.gcd_dvd_left _ _
  have hgpow : (2 : ZMod q) ^ Nat.gcd (2 * (n * (2 * n - 1))) (q - 1) = 1 :=
    pow_gcd_eq_one.mpr ⟨hsq, hf⟩
  have h4one : (2 : ZMod q) ^ 2 = 1 := by
    obtain ⟨c, hc⟩ := hg2
    rw [hc, pow_mul, hgpow, one_pow]
  have h3zero : ((3 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination h4one
  have h3dvd := (ZMod.natCast_eq_zero_iff 3 q).mp h3zero
  exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3dvd

/-- The complementary factor 2n-1 is always composite. -/
lemma complementary_factor_not_prime (n : ℕ) (h : isTerm n) : ¬ (2 * n - 1).Prime := by
  intro hmprime
  have h4 := (term_facts n h).1
  have hn := (term_facts n h).2.1
  have hnodd : Odd n := ⟨n / 2, by omega⟩
  have hn1 : n.Coprime (n - 1) :=
    (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right n)
  have hnm : n.Coprime ((2 * n - 1) - 1) := by
    have he : 2 * n - 1 - 1 = 2 * (n - 1) := by omega
    rw [he]
    exact hnodd.coprime_two_right.mul_right hn1
  have hmm : (2 * n - 1).Coprime ((2 * n - 1) - 1) :=
    (Nat.coprime_self_sub_right (by omega)).mpr (Nat.coprime_one_right _)
  have heq := prime_factor_eq_three_of_coprime n (2 * n - 1) h hmprime
    (dvd_refl _) (hnm.mul_left hmm)
  omega

lemma seven_not_dvd_complement (n : ℕ) (h : isTerm n) : ¬ 7 ∣ 2 * n - 1 := by
  intro hd
  have hb : (2 : ZMod 7) ^ (n * (2 * n - 1)) = -1 := by
    have hh := congrArg (ZMod.castHom hd (ZMod 7)) (term_facts n h).2.2
    simpa only [map_pow, map_neg, map_one, map_ofNat] using hh
  have hcube : ((2 : ZMod 7) ^ (n * (2 * n - 1))) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have hperiod : (2 : ZMod 7) ^ 3 = 1 := by decide
    rw [hperiod, one_pow]
  rw [hb] at hcube
  exact (by decide : (-1 : ZMod 7) ^ 3 ≠ 1) hcube

/-- For a fixed cofactor c, the other prime factor is confined to a fixed Mersenne divisor. -/
lemma prime_cofactor_divides (c p : ℕ) (hc : 1 ≤ c) (hp : p.Prime)
    (h : isTerm (c * p)) : p ∣ 2 ^ (c * (2 * c - 1) - 1) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro he
    have h4 := (term_facts (c * p) h).1
    rw [he] at h4
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    have := Nat.le_of_dvd (by norm_num) hdiv
    have := hp.two_le
    omega
  have hf := ZMod.pow_card_sub_one_eq_one h2ne
  have hpmod : p ≡ 1 [MOD p - 1] := Nat.modEq_sub hp.one_le
  have hnmod : c * p ≡ c [MOD p - 1] := by
    simpa using (Nat.ModEq.refl c).mul hpmod
  have hm : 2 * (c * p) - 1 ≡ 2 * c - 1 [MOD p - 1] :=
    (hnmod.mul_left 2).sub_right (by have := hp.two_le; nlinarith) (by omega)
  have hcp : 1 ≤ c * p := Nat.mul_pos (by omega) hp.pos
  have he : c * p * (2 * (c * p) - 1) - 1 ≡ c * (2 * c - 1) - 1 [MOD p - 1] :=
    (hnmod.mul hm).sub_right
      (Nat.mul_pos hcp (by omega))
      (Nat.mul_pos (by omega) (by omega))
  have hpow := term_pow_one_of_dvd (c * p) p h (dvd_mul_left p c)
  rw [pow_eq_pow_of_modEq he hf] at hpow
  have hz : ((2 ^ (c * (2 * c - 1) - 1) - 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    rw [hpow]
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

lemma not_term_three_times_prime (p : ℕ) (hp : p.Prime) : ¬ isTerm (3 * p) := by
  intro h
  have hd := prime_cofactor_divides 3 p (by norm_num) hp h
  norm_num at hd
  have hfac : 16383 = 3 * 43 * 127 := by norm_num
  rw [hfac] at hd
  rcases hp.dvd_mul.mp hd with hleft | h127
  · rcases hp.dvd_mul.mp hleft with h3 | h43
    · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      subst p
      exact nine_not_dvd 9 h (dvd_refl 9)
    · have hp43 : p = 43 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h43
      subst p
      have hb := (term_facts 129 h).2.2
      change (2 : ZMod 257) ^ 33153 = -1 at hb
      have hf : (2 : ZMod 257) ^ 16 = 1 := by decide
      have he : 33153 ≡ 1 [MOD 16] := by decide
      rw [pow_eq_pow_of_modEq he hf, pow_one] at hb
      exact (by decide : (2 : ZMod 257) ≠ -1) hb
  · have hp127 : p = 127 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h127
    subst p
    have hb := (term_facts 381 h).2.2
    change (2 : ZMod 761) ^ 289941 = -1 at hb
    have hf : (2 : ZMod 761) ^ 380 = 1 := by decide +kernel
    have he : 289941 ≡ 1 [MOD 380] := by decide
    rw [pow_eq_pow_of_modEq he hf, pow_one] at hb
    exact (by decide : (2 : ZMod 761) ≠ -1) hb

lemma not_term_five_times_prime (p : ℕ) (hp : p.Prime) : ¬ isTerm (5 * p) := by
  intro h
  have hd := prime_cofactor_divides 5 p (by norm_num) hp h
  have hfac : 2 ^ (5 * (2 * 5 - 1) - 1) - 1 = 3 * 5 * 23 * 89 * 397 * 683 * 2113 := by norm_num
  rw [hfac] at hd
  have hcases : p = 3 ∨ p = 5 ∨ p = 23 ∨ p = 89 ∨ p = 397 ∨ p = 683 ∨ p = 2113 := by
    simpa only [hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 89),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 397),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 683),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2113), or_assoc] using hd
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h4 := (term_facts 15 h).1
    norm_num at h4
  · exact twentyfive_not_dvd 25 h (dvd_refl _)
  · have h4 := (term_facts 115 h).1
    norm_num at h4
  · exact seven_not_dvd_complement 445 h (by norm_num)
  · exact seven_not_dvd_complement 1985 h (by norm_num)
  · have h4 := (term_facts 3415 h).1
    norm_num at h4
  · have heq := prime_factor_eq_three_of_coprime 10565 7043 h (by norm_num)
      (by norm_num) (by decide)
    norm_num at heq

lemma not_term_seven_times_prime (p : ℕ) (hp : p.Prime) : ¬ isTerm (7 * p) := by
  intro h
  have hd := prime_cofactor_divides 7 p (by norm_num) hp h
  have hfac : 2 ^ (7 * (2 * 7 - 1) - 1) - 1 =
      3 ^ 3 * 7 * 11 * 19 * 31 * 73 * 151 * 331 * 631 * 23311 * 18837001 := by norm_num
  rw [hfac] at hd
  have hp3iff : p ∣ 3 ^ 3 ↔ p ∣ 3 :=
    ⟨hp.dvd_of_dvd_pow, fun hd => hd.trans (dvd_pow_self 3 (by decide : 3 ≠ 0))⟩
  have hcases : p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 19 ∨ p = 31 ∨ p = 73 ∨
      p = 151 ∨ p = 331 ∨ p = 631 ∨ p = 23311 ∨ p = 18837001 := by
    simpa only [hp.dvd_mul, hp3iff,
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 73),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 151),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 331),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 631),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23311),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 18837001), or_assoc] using hd
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact complementary_factor_not_prime 21 h (by norm_num)
  · exact complementary_factor_not_prime 49 h (by norm_num)
  · have heq := prime_factor_eq_three_of_coprime 77 17 h (by norm_num) (by norm_num) (by decide)
    norm_num at heq
  · have heq := prime_factor_eq_three_of_coprime 133 5 h (by norm_num) (by norm_num) (by decide)
    norm_num at heq
  · exact complementary_factor_not_prime 217 h (by norm_num)
  · have h4 := (term_facts 511 h).1
    norm_num at h4
  · exact complementary_factor_not_prime 1057 h (by norm_num)
  · have heq := prime_factor_eq_three_of_coprime 2317 41 h (by norm_num) (by norm_num) (by decide)
    norm_num at heq
  · have heq := prime_factor_eq_three_of_coprime 4417 73 h (by norm_num) (by norm_num) (by decide)
    norm_num at heq
  · exact complementary_factor_not_prime 163177 h (by norm_num)
  · have h4 := (term_facts 131859007 h).1
    norm_num at h4

/-- Two coprime residue equations identify representatives in a common interval. -/
lemma residue_unique {n m x y : ℕ} (hc : n.Coprime m)
    (hn : (x : ZMod n) = (y : ZMod n))
    (hm : (x : ZMod m) = (y : ZMod m))
    (hx : x < n * m) (hy : y < n * m) : x = y := by
  have he : x ≡ y [MOD n * m] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp hn,
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hm⟩
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using he

/-- The full source predicate is equivalent to two power congruences.
The first congruence carries the remaining composite-number obstruction. -/
lemma isTerm_iff_power_system (n : ℕ) : isTerm n ↔
    2 ≤ n ∧ Odd n ∧
      (2 : ZMod n) ^ (n * (2 * n - 1) - 1) = 1 ∧
      (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1 := by
  constructor
  · intro h
    obtain ⟨h4, hn, hb⟩ := term_facts n h
    exact ⟨hn, ⟨n / 2, by omega⟩, term_pow_one n h, hb⟩
  · rintro ⟨hn, hnodd, hpn, hpm⟩
    set m := 2 * n - 1 with hm
    set b := n * m with hb
    have hn3 : 3 ≤ n := by obtain ⟨c, hc⟩ := hnodd; omega
    have hm5 : 5 ≤ m := by omega
    have hbpos : 0 < b := by rw [hb]; positivity
    have hble : 3 * n < b := by rw [hb]; nlinarith
    have hm1 : 1 ≤ m := by omega
    have hepos : b - 1 ≠ 0 := by omega
    have hmodd : Odd m := ⟨n - 1, by omega⟩
    have hbodd : Odd b := by rw [hb, Nat.odd_mul]; exact ⟨hnodd, hmodd⟩
    have heven : Even (b - 1) := by obtain ⟨c, hc⟩ := hbodd; exact ⟨c, by omega⟩
    have hcop : n.Coprime m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have he : 2 * n - m = 1 := by omega
      rw [← he]
      exact Nat.dvd_sub ((Nat.gcd_dvd_left n m).mul_left 2) (Nat.gcd_dvd_right n m)
    have hn_dvd : n ∣ b := by rw [hb]; exact dvd_mul_right _ _
    have hm_dvd : m ∣ b := by rw [hb]; exact dvd_mul_left _ _
    have hn_cast : (2 * n : ZMod m) = 1 := by
      have hnat : 2 * n = m + 1 := by omega
      have hh := congrArg (Nat.cast : ℕ → ZMod m) hnat
      push_cast at hh
      simpa using hh
    have hm_cast : (m : ZMod n) = -1 := by
      have hnat : m + 1 = 2 * n := by omega
      have hh := congrArg (Nat.cast : ℕ → ZMod n) hnat
      push_cast at hh
      rw [ZMod.natCast_self] at hh
      linear_combination hh
    have hxpow : (2 : ZMod m) ^ (b - 1) = -(n : ZMod m) := by
      have hsucc : b = (b - 1) + 1 := by omega
      rw [hsucc, pow_succ] at hpm
      linear_combination (n : ZMod m) * hpm - (2 : ZMod m) ^ (b - 1) * hn_cast
    have hy_n : (((m ^ (b - 1) - 1) % b : ℕ) : ZMod n) = 0 := by
      rw [cast_mod_dvd hn_dvd, Nat.cast_sub (Nat.one_le_pow _ _ hm1)]
      push_cast
      rw [hm_cast, heven.neg_one_pow]
      ring
    have hy_m : (((m ^ (b - 1) - 1) % b : ℕ) : ZMod m) = -1 := by
      rw [cast_mod_dvd hm_dvd, Nat.cast_sub (Nat.one_le_pow _ _ hm1)]
      push_cast
      rw [ZMod.natCast_self, zero_pow hepos]
      ring
    have hx_n : (((2 ^ (b - 1) - 1) % b : ℕ) : ZMod n) = 0 := by
      rw [cast_mod_dvd hn_dvd, Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      rw [hpn]
      ring
    have hx_m : (((2 ^ (b - 1) - 1) % b : ℕ) : ZMod m) = -(3 * n : ZMod m) := by
      rw [cast_mod_dvd hm_dvd, Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      rw [hxpow]
      linear_combination hn_cast
    have hy : (m ^ (b - 1) - 1) % b = b - 2 * n := by
      apply residue_unique hcop
      · rw [hy_n, Nat.cast_sub (by omega : 2 * n ≤ b)]
        have hcast : (b : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn_dvd
        push_cast
        rw [hcast, ZMod.natCast_self]
        ring
      · rw [hy_m, Nat.cast_sub (by omega : 2 * n ≤ b)]
        have hcast : (b : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hm_dvd
        push_cast
        rw [hcast, hn_cast]
        ring
      · exact Nat.mod_lt _ hbpos
      · change b - 2 * n < b
        omega
    have hx : (2 ^ (b - 1) - 1) % b = b - 3 * n := by
      apply residue_unique hcop
      · rw [hx_n, Nat.cast_sub (by omega : 3 * n ≤ b)]
        have hcast : (b : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hn_dvd
        push_cast
        rw [hcast, ZMod.natCast_self]
        ring
      · rw [hx_m, Nat.cast_sub (by omega : 3 * n ≤ b)]
        have hcast : (b : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hm_dvd
        push_cast
        rw [hcast]
        ring
      · exact Nat.mod_lt _ hbpos
      · change b - 3 * n < b
        omega
    refine ⟨by omega, ?_⟩
    change ((2 ^ (b - 1) - 1) % b) % n = 0 ∧
      ((m ^ (b - 1) - 1) % b) % n = 0 ∧
      (m ^ (b - 1) - 1) % b - (2 ^ (b - 1) - 1) % b = n
    refine ⟨?_, ?_, ?_⟩
    · rw [hx]
      exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_sub hn_dvd (dvd_mul_left n 3))
    · rw [hy]
      exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_sub hn_dvd (dvd_mul_left n 2))
    · rw [hy, hx]
      omega

#print axioms term_pow_one
#print axioms term_order_coprime
#print axioms prime_square_wieferich
#print axioms nine_not_dvd
#print axioms twentyfive_not_dvd
#print axioms prime_cofactor_divides
#print axioms not_term_three_times_prime
#print axioms not_term_five_times_prime
#print axioms not_term_seven_times_prime
#print axioms complementary_factor_not_prime
#print axioms isTerm_iff_power_system

end A190638Research
