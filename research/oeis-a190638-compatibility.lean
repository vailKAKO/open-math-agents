import Mathlib

/-!
Continued A190638 compatibility research, 2026-11-30.
Completed Composite.lean, Characterization.lean, and Countermodels.lean are frozen.
Parent desk note 501098 by @leonidasbuechler was read before this continuation;
its Wieferich/no-9 results and scalar/structured searches are not repeated here.
Source: https://oeis.org/A190638 (Alzhekeyev Ascar M, 2011).
The exact source definition is copied below. `cast_mod_dvd` and `term_facts`
are reproduced from local R2 by @YevhenDiachenko0
(upstream commit 23ad832c97ae0637c8780023bfb7687327e9af96); the modulo-4 argument is credited there to
ellisjr's R1. No target statement module containing `sorry` is imported.
-/
namespace A190638Compatibility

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

/-- An explicit square root obtained by passing from a fourth root of -1
through the identity 2a²=1. -/
lemma square_of_half_square {R : Type*} [CommRing R] (a : R) (b : ℕ)
    (hb : Odd b) (hhalf : 2 * a ^ 2 = 1) (hpow : (2 : R) ^ b = -1) : IsSquare a := by
  obtain ⟨k, hk⟩ := hb
  have hi : (a ^ b) ^ 2 = -1 := by
    have hc := congrArg (fun x : R => x ^ b) hhalf
    rw [mul_pow, hpow, one_pow] at hc
    have he : (a ^ b) ^ 2 = (a ^ 2) ^ b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm b 2]
    rw [he]
    linear_combination -hc
  have hz : ((1 + a ^ b) * a) ^ 2 = a ^ b := by
    linear_combination a ^ 2 * hi + (a ^ b) * hhalf
  have hinv : a * (2 * a) = 1 := by linear_combination hhalf
  have hc : a ^ k * (2 * a) ^ k = 1 := by rw [← mul_pow, hinv, one_pow]
  have hroot : (((1 + a ^ b) * a) * (2 * a) ^ k) ^ 2 = a := by
    rw [mul_pow, hz, hk, pow_add, mul_comm 2 k, pow_mul, pow_one]
    calc
      (a ^ k) ^ 2 * a * ((2 * a) ^ k) ^ 2 = a * (a ^ k * (2 * a) ^ k) ^ 2 := by ring
      _ = a := by rw [hc]; ring
  exact ⟨((1 + a ^ b) * a) * (2 * a) ^ k, by rw [← pow_two, hroot]⟩

/-- Every square with square root 3 modulo 4 is excluded, an unbounded family
in the two unresolved modulo-3 classes. -/
lemma not_term_square_three_mod_four (a : ℕ) (ha : a % 4 = 3) : ¬ isTerm (a ^ 2) := by
  intro h
  obtain ⟨hn4, hn, hpow⟩ := term_facts (a ^ 2) h
  set m := 2 * a ^ 2 - 1 with hm
  set b := a ^ 2 * m with hb
  have ha3 : 3 ≤ a := by omega
  have haodd : Odd a := ⟨a / 2, by omega⟩
  have hmodd : Odd m := ⟨a ^ 2 - 1, by omega⟩
  have hnod : Odd (a ^ 2) := by exact haodd.pow
  have hbodd : Odd b := by rw [hb, Nat.odd_mul]; exact ⟨hnod, hmodd⟩
  have hhalf : (2 : ZMod m) * (a : ZMod m) ^ 2 = 1 := by
    have hnat : 2 * a ^ 2 = m + 1 := by omega
    have hh := congrArg (Nat.cast : ℕ → ZMod m) hnat
    push_cast at hh
    simpa using hh
  have hsq : IsSquare (((a : ℤ)) : ZMod m) := by
    norm_cast
    exact square_of_half_square (a : ZMod m) b hbodd hhalf hpow
  have hJ : jacobiSym (a : ℤ) m ≠ -1 :=
    fun hj => ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq
  have hm4 : m % 4 = 1 := by omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' haodd hm4] at hJ
  have hjmod : jacobiSym (m : ℤ) a = jacobiSym (-1) a := by
    apply jacobiSym.mod_left'
    have he : (m : ℤ) = 2 * (a : ℤ) ^ 2 - 1 := by
      rw [hm, Nat.cast_sub (by omega : 1 ≤ 2 * a ^ 2)]
      push_cast
      ring
    rw [he]
    change Int.ModEq (a : ℤ) (2 * (a : ℤ) ^ 2 - 1) (-1)
    have hd : (a : ℤ) ∣ 2 * (a : ℤ) ^ 2 := ⟨2 * a, by ring⟩
    have hh := (Int.modEq_zero_iff_dvd.mpr hd).sub (Int.ModEq.refl 1)
    simpa only [zero_sub] using hh
  rw [hjmod, jacobiSym.at_neg_one haodd, ZMod.χ₄_nat_three_mod_four ha] at hJ
  exact hJ rfl

/-- A cross-factor divisibility needs enough room for two different large factors. -/
lemma cross_factor_bound (n p q : ℕ) (hn : 2 ≤ n) (hodd : Odd n)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hpn : p ∣ n) (hqm : q ∣ 2 * n - 1)
    (hpq : p ∣ q - 1) : 2 * p ^ 2 ≤ n := by
  have hpodd : Odd p := by
    obtain ⟨k, hk⟩ := hpn
    rw [hk, Nat.odd_mul] at hodd
    exact hodd.1
  obtain ⟨r, hr⟩ := hqm
  have hm_odd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  rw [hr, Nat.odd_mul] at hm_odd
  obtain ⟨hqodd, hrodd⟩ := hm_odd
  have h2n : 2 * n = q * r + 1 := by omega
  obtain ⟨s, hs⟩ := hpq
  have hqeq : q = p * s + 1 := by omega
  have hs2 : 2 ≤ s := by
    by_contra hh
    interval_cases s
    · omega
    · obtain ⟨u, hu⟩ := hpodd
      obtain ⟨v, hv⟩ := hqodd
      omega
  have hqlow : 2 * p + 1 ≤ q := by nlinarith
  have hrdiv : p ∣ r + 1 := by
    have hd : p ∣ q * r + 1 := by rw [← h2n]; exact hpn.mul_left 2
    have he : q * r + 1 = p * (s * r) + (r + 1) := by rw [hqeq]; ring
    rw [he] at hd
    have hh := Nat.dvd_sub hd (dvd_mul_right p (s * r))
    simpa only [Nat.add_sub_cancel_left] using hh
  obtain ⟨t, ht⟩ := hrdiv
  have ht2 : 2 ≤ t := by
    by_contra hh
    interval_cases t
    · omega
    · obtain ⟨u, hu⟩ := hpodd
      obtain ⟨v, hv⟩ := hrodd
      omega
  have hrsum : 2 * p ≤ r + 1 := by nlinarith
  have hrlow : 2 * p - 1 ≤ r := by omega
  have hprod := Nat.mul_le_mul hqlow hrlow
  have hsub : 2 * p - 1 + 1 = 2 * p := by omega
  nlinarith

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


/-- The modulo-3 claim holds when every prime factor of n is large enough.
This extends the previous least-prime comparison to balanced semiprimes. -/
lemma three_dvd_of_large_prime_factors (n : ℕ) (h : isTerm n)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ n → n < 2 * p ^ 2) : 3 ∣ 2 * n - 1 := by
  have hn := (term_facts n h).2.1
  have h4 := (term_facts n h).1
  have hnodd : Odd n := ⟨n / 2, by omega⟩
  set m := 2 * n - 1 with hm
  have hm1 : m ≠ 1 := by omega
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm1
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    have hqne : q ≠ 2 := by
      intro he
      rw [he] at hqm
      obtain ⟨c, hc⟩ := hqm
      omega
    omega
  have hcop : (n * m).Coprime (q - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hpb : p ∣ n * m := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpq : p ∣ q - 1 := hpd.trans (Nat.gcd_dvd_right _ _)
    have hplt : p < q := by have := Nat.le_of_dvd (by omega) hpq; omega
    rcases hp.dvd_mul.mp hpb with hpn | hpm
    · have hb := cross_factor_bound n p q hn hnodd hp.two_le hq.two_le hpn hqm hpq
      exact (not_lt_of_ge hb) (hlarge p hp hpn)
    · have hh := Nat.minFac_le_of_dvd hp.two_le hpm
      omega
  have heq := prime_factor_eq_three_of_coprime n q h hq hqm hcop
  rwa [heq] at hqm

/-- The full 12k+5 conclusion for all semiprimes with q less than twice p. -/
lemma balanced_semiprime_conclusion (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hqp : q < 2 * p) (h : isTerm (p * q)) :
    ∃ k : ℕ, p * q = 12 * k + 5 := by
  have hlarge : ∀ r : ℕ, r.Prime → r ∣ p * q → p * q < 2 * r ^ 2 := by
    intro r hr hrd
    rcases hr.dvd_mul.mp hrd with hrp | hrq
    · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      rw [heq]
      have := hp.two_le
      nlinarith
    · have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      rw [heq]
      have := hq.two_le
      nlinarith
  have h3 := three_dvd_of_large_prime_factors (p * q) h hlarge
  have h4 := (term_facts (p * q) h).1
  obtain ⟨c, hc⟩ := h3
  exact ⟨p * q / 12, by omega⟩

/-- No square of a prime is a term, including all Wieferich-prime squares. -/
lemma not_term_prime_square (p : ℕ) (hp : p.Prime) : ¬ isTerm (p ^ 2) := by
  intro h
  have hh : isTerm (p * p) := by simpa only [pow_two] using h
  obtain ⟨k, hk⟩ := balanced_semiprime_conclusion p p hp hp (le_refl p)
    (by have := hp.two_le; omega) hh
  have hres : (p * p) % 3 = 2 := by omega
  have hpmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hpmod with hmod | hmod | hmod <;> rw [Nat.mul_mod, hmod] at hres <;> norm_num at hres

#print axioms square_of_half_square
#print axioms not_term_square_three_mod_four
#print axioms cross_factor_bound
#print axioms three_dvd_of_large_prime_factors
#print axioms balanced_semiprime_conclusion
#print axioms not_term_prime_square

end A190638Compatibility
