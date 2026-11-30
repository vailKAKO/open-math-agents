import Mathlib

/-!
Standalone research on OEIS A190638, 2026-11-30.
Source: https://oeis.org/A190638 (Alzhekeyev Ascar M, 2011).
The exact source definition is copied below. `cast_mod_dvd` and `term_facts`
are reproduced from @YevhenDiachenko0's accepted R2, commit
23ad832c97ae0637c8780023bfb7687327e9af96; the modulo-4 argument is credited
there to @ellisjr's R1. The exact statement translation is by @bear20252026. No target statement module containing `sorry` is imported.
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

#print axioms term_pow_one
#print axioms term_order_coprime
#print axioms prime_square_wieferich
#print axioms nine_not_dvd
#print axioms twentyfive_not_dvd
#print axioms prime_cofactor_divides
#print axioms not_term_three_times_prime

end A190638Research
