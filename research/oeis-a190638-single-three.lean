import Mathlib

/-!
Removing one factor 3 from the A190638 B exponent, 2026-11-30.
Exact consumers:
* `not_term_three_times_prime_cube`: every prime p gives ¬isTerm(3*p^3).
* `not_term_three_times_semiprime_range`: for primes p,q, the strict bounds
  3*p<2*q and 3*q+2<4*p^2 give ¬isTerm(3*(p*q)).
Both follow already from the weaker BCompatible condition; A is not used.

The parent A190638 worker generalized the frozen cubic dependency bound and
proved both source-level consumers. The isolated exponent3 pruning lemma was
implemented by the aux_single_three Codex CLI worker, configured as
gpt-6.2-sol/max, then independently read and compiled here by the parent.
The underlying one-seed bound came from the reviewed gpt-6-astra/max
aux_support checkpoint. These are single-task observations, not a claim of
model superiority. All earlier research files remain frozen.

Original source: https://oeis.org/A190638, Alzhekeyev Ascar M (2011).
Exact Lean translation: @bear20252026. R1 modulo-four proof: @ellisjr.
R2 gcd-of-exponents mechanism and baseline term facts: @YevhenDiachenko0,
upstream commit23ad832c97ae0637c8780023bfb7687327e9af96.
Parent note501098 by @leonidasbuechler already includes Wieferich/no9 and
broad scalar/structured searches. No such search is performed or claimed here.
The original isTerm definition is copied exactly. Only Mathlib is imported.
General H1/H2 remain unresolved.
-/
namespace A190638SingleThree

def isTerm (n : ℕ) : Prop :=
  1 ≤ n ∧
    let b := n * (2 * n - 1)
    let x := (2 ^ (b - 1) - 1) % b
    let y := ((2 * n - 1) ^ (b - 1) - 1) % b
    x % n = 0 ∧ y % n = 0 ∧ y - x = n

/-- The R1 congruence and size facts, deliberately omitting actual A. -/
def BCompatible (n : ℕ) : Prop :=
  n % 4 = 1 ∧ 2 ≤ n ∧ (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1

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
lemma prime_factor_eq_three_of_coprime (n q : ℕ) (h : BCompatible n) (hq : q.Prime)
    (hqm : q ∣ 2 * n - 1) (hcop : (n * (2 * n - 1)).Coprime (q - 1)) : q = 3 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn := h.2.1
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hqm
    omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpowq : (2 : ZMod q) ^ (n * (2 * n - 1)) = -1 := by
    have hh := congrArg (ZMod.castHom hqm (ZMod q)) h.2.2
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


lemma odd_factor_lower_bound (p r : ℕ) (_hp : 2 ≤ p) (hr : 2 ≤ r)
    (hpo : Odd p) (hro : Odd r) (hpr : p ∣ r - 1) : 2 * p + 1 ≤ r := by
  obtain ⟨a, ha⟩ := hpr
  have heq : r = p * a + 1 := by omega
  have ha2 : 2 ≤ a := by
    by_contra hh
    interval_cases a
    · omega
    · obtain ⟨u, hu⟩ := hpo
      obtain ⟨v, hv⟩ := hro
      omega
  nlinarith

lemma right_factor_plus_one (n p r s : ℕ) (hn : 1 ≤ n) (hpn : p ∣ n)
    (hr : 1 ≤ r) (hm : 2 * n - 1 = r * s) (hpr : p ∣ r - 1) : p ∣ s + 1 := by
  obtain ⟨a, ha⟩ := hpr
  have hre : r = p * a + 1 := by omega
  have hdm : p ∣ r * s + 1 := by
    have he : r * s + 1 = 2 * n := by omega
    rw [he]
    exact hpn.mul_left 2
  have he : r * s + 1 = p * (a * s) + (s + 1) := by rw [hre]; ring
  rw [he] at hdm
  have hh := Nat.dvd_sub hdm (dvd_mul_right p (a * s))
  simpa only [Nat.add_sub_cancel_left] using hh

/-- Two consecutive dependencies cost a cubic amount when the product is -1 mod p. -/
lemma two_link_product_bound (p r s : ℕ) (hp : 3 ≤ p) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hpo : Odd p) (hro : Odd r) (hso : Odd s)
    (hpr : p ∣ r - 1) (hps : p ∣ s + 1) (hrs : r ∣ s - 1) :
    8 * p ^ 3 ≤ r * s + 4 * p + 1 := by
  have hrlow := odd_factor_lower_bound p r (by omega) hr hpo hro hpr
  obtain ⟨a, ha⟩ := hpr
  obtain ⟨b, hb⟩ := hrs
  have hre : r = p * a + 1 := by omega
  have hse : s = r * b + 1 := by omega
  have hbe : Even b := by
    have hres := congrArg (fun x : ℕ => x % 2) hse
    have hrmod := Nat.odd_iff.mp hro
    have hsmod := Nat.odd_iff.mp hso
    rw [hsmod, Nat.add_mod, Nat.mul_mod, hrmod] at hres
    norm_num at hres
    exact Nat.even_iff.mpr (by omega)
  obtain ⟨t, ht⟩ := hbe
  have hpb : p ∣ b + 2 := by
    have he : s + 1 = p * (a * b) + (b + 2) := by rw [hse, hre]; ring
    rw [he] at hps
    have hh := Nat.dvd_sub hps (dvd_mul_right p (a * b))
    simpa only [Nat.add_sub_cancel_left] using hh
  have hpt : p ∣ t + 1 := by
    have he : b + 2 = 2 * (t + 1) := by omega
    rw [he] at hpb
    exact hpo.coprime_two_right.dvd_mul_left.mp hpb
  have htl : p ≤ t + 1 := Nat.le_of_dvd (by omega) hpt
  have hsbound : 2 * r * (p - 1) + 1 ≤ s := by
    have hpm : p - 1 ≤ t := by omega
    have hh := Nat.mul_le_mul_left (2 * r) hpm
    nlinarith
  have hpm : p - 1 + 1 = p := by omega
  have hmul := Nat.mul_le_mul_right (2 * (p - 1)) hrlow
  have hslow : 4 * p ^ 2 ≤ s + 2 * p + 1 := by nlinarith
  have hrprod := Nat.mul_le_mul_right s hrlow
  have hsprod := Nat.mul_le_mul_left (2 * p + 1) hslow
  nlinarith

/-- The single external prime after permitted exponent factors are removed. -/
def PrimeDependency (n p : ℕ) : Prop :=
  ∀ s : ℕ, s.Prime → s ∣ 2 * n - 1 →
    p ∣ s - 1 ∨ ∃ t : ℕ, t.Prime ∧ t ∣ 2 * n - 1 ∧ t ∣ s - 1

lemma least_seed_of_dependency (n p : ℕ) (hn : 2 ≤ n) (hdep : PrimeDependency n p) :
    p ∣ (2 * n - 1).minFac - 1 := by
  let r := (2 * n - 1).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrm : r ∣ 2 * n - 1 := Nat.minFac_dvd _
  rcases hdep r hr hrm with hpr | ⟨t, ht, htm, htr⟩
  · exact hpr
  · have hle := Nat.minFac_le_of_dvd ht.two_le htm
    have hr2 := hr.two_le
    have hlt := Nat.le_of_dvd (by omega : 0 < r - 1) htr
    omega

lemma dependency_cubic_bound (n p : ℕ) (hn : 2 ≤ n) (hno : Odd n)
    (hp : p.Prime) (hpn : p ∣ n) (hdep : PrimeDependency n p) : 4 * p ^ 3 ≤ n + 2 * p := by
  have hpo : Odd p := by
    obtain ⟨u, hu⟩ := hpn
    rw [hu, Nat.odd_mul] at hno
    exact hno.1
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    have hpmod := Nat.odd_iff.mp hpo
    omega
  let m := 2 * n - 1
  let r := m.minFac
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  have hmo : Odd m := ⟨n - 1, by dsimp [m]; omega⟩
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrm : r ∣ m := Nat.minFac_dvd m
  have hro : Odd r := by
    obtain ⟨s, hs⟩ := hrm
    rw [hs, Nat.odd_mul] at hmo
    exact hmo.1
  have hpr : p ∣ r - 1 := least_seed_of_dependency n p hn hdep
  have hrlow := odd_factor_lower_bound p r hp.two_le hr.two_le hpo hro hpr
  by_cases hbig : (2 * p + 1) ^ 3 ≤ m
  · have he : m + 1 = 2 * n := by dsimp [m]; omega
    nlinarith
  obtain ⟨s, hms⟩ := hrm
  have hspos : 0 < s := by nlinarith [hr.two_le]
  have hps := right_factor_plus_one n p r s (by omega) hpn hr.one_le hms hpr
  have hs2 : 2 ≤ s := by
    by_contra hh
    have hse : s = 1 := by omega
    rw [hse] at hps
    have hh := Nat.le_of_dvd (by norm_num : 0 < 1 + 1) hps
    omega
  have hs : s.Prime := by
    by_contra hsn
    let t := s.minFac
    have ht : t.Prime := Nat.minFac_prime (by omega)
    have htd : t ∣ m := by
      rw [hms]
      exact (Nat.minFac_dvd s).trans (dvd_mul_left s r)
    have htr : r ≤ t := Nat.minFac_le_of_dvd ht.two_le htd
    have htsq := Nat.minFac_sq_le_self hspos hsn
    have hrt : 2 * p + 1 ≤ t := le_trans hrlow htr
    have hsq : (2 * p + 1) ^ 2 ≤ s := by nlinarith
    have hprod := Nat.mul_le_mul hrlow hsq
    have hcube : (2 * p + 1) ^ 3 ≤ m := by nlinarith
    exact hbig hcube
  have hsm : s ∣ 2 * n - 1 := by change s ∣ m; rw [hms]; exact dvd_mul_left s r
  have hso : Odd s := by rw [hms, Nat.odd_mul] at hmo; exact hmo.2
  have hpns : ¬ p ∣ s - 1 := by
    intro hpd
    have he : s + 1 - (s - 1) = 2 := by omega
    have hpd2 : p ∣ 2 := he ▸ Nat.dvd_sub hps hpd
    have hh := Nat.le_of_dvd (by norm_num : 0 < 2) hpd2
    omega
  obtain ⟨t, ht, htm, hts⟩ := (hdep s hs hsm).resolve_left hpns
  have hrt : t = r := by
    change t ∣ m at htm
    rw [hms] at htm
    rcases ht.dvd_mul.mp htm with htr | hts'
    · exact (Nat.prime_dvd_prime_iff_eq ht hr).mp htr
    · have he := (Nat.prime_dvd_prime_iff_eq ht hs).mp hts'
      have hle := Nat.le_of_dvd (by have := hs.two_le; omega) hts
      omega
  have hrs : r ∣ s - 1 := hrt ▸ hts
  have hbound := two_link_product_bound p r s hp3 hr.two_le hs.two_le hpo hro hso hpr hps hrs
  have he : m + 1 = 2 * n := by dsimp [m]; omega
  nlinarith


#print axioms dependency_cubic_bound

end A190638SingleThree

namespace A190638Aux

/-- If `c` is odd and coprime to `q - 1`, a prime modulus with `2^(3*c) = -1` is `3`. -/
theorem prime_eq_three_of_two_pow_three_mul_eq_neg_one_of_coprime {q c : ℕ}
    (hq : q.Prime) (hc : Odd c) (hpow : (2 : ZMod q) ^ (3 * c) = -1)
    (hcop : c.Coprime (q - 1)) : q = 3 := by
  let : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hzero
    have hpos : 3 * c ≠ 0 := Nat.mul_ne_zero (by norm_num) hc.pos.ne'
    rw [hzero, zero_pow hpos] at hpow
    exact neg_ne_zero.mpr one_ne_zero hpow.symm
  have hfermat := ZMod.pow_card_sub_one_eq_one htwo
  have hsquare : (2 : ZMod q) ^ (6 * c) = 1 := by
    rw [show 6 * c = (3 * c) * 2 by omega, pow_mul, hpow, neg_one_sq]
  have hgcd_dvd : (6 * c).gcd (q - 1) ∣ 6 := by
    rw [Nat.Coprime.gcd_mul_right_cancel 6 hcop]
    exact Nat.gcd_dvd_left _ _
  have hgcd_pow : (2 : ZMod q) ^ (6 * c).gcd (q - 1) = 1 :=
    pow_gcd_eq_one.mpr ⟨hsquare, hfermat⟩
  have hsix : (2 : ZMod q) ^ 6 = 1 := by
    obtain ⟨k, hk⟩ := hgcd_dvd
    rw [hk, pow_mul, hgcd_pow, one_pow]
  have hmod : 3 * c ≡ 3 [MOD 6] := by
    obtain ⟨k, hk⟩ := hc
    change (3 * c) % 6 = 3 % 6
    omega
  have hcube : (2 : ZMod q) ^ 3 = -1 :=
    (pow_eq_pow_of_modEq hmod hsix).symm.trans hpow
  have hdvd : q ∣ 3 ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination hcube
  exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hdvd)

/-- For `q ≠ 3`, a prime divides both the cofactor `c` of the exponent and `q - 1`. -/
theorem exists_prime_dvd_exponent_and_sub_one_of_ne_three {q c : ℕ}
    (hq : q.Prime) (hc : Odd c) (hpow : (2 : ZMod q) ^ (3 * c) = -1) (hne : q ≠ 3) :
    ∃ t : ℕ, t.Prime ∧ t ∣ c ∧ t ∣ q - 1 := by
  have hgcd : c.gcd (q - 1) ≠ 1 := fun hcop =>
    hne (prime_eq_three_of_two_pow_three_mul_eq_neg_one_of_coprime hq hc hpow hcop)
  obtain ⟨t, ht, htdvd⟩ := Nat.exists_prime_and_dvd hgcd
  exact ⟨t, ht, htdvd.trans (Nat.gcd_dvd_left _ _), htdvd.trans (Nat.gcd_dvd_right _ _)⟩

#print axioms prime_eq_three_of_two_pow_three_mul_eq_neg_one_of_coprime
#print axioms exists_prime_dvd_exponent_and_sub_one_of_ne_three

end A190638Aux

namespace A190638SingleThree

/-- Removing the single factor 3 from the exponent preserves a nontrivial
prime dependency at every complementary prime. -/
lemma complementary_dependency_after_three (u s : ℕ) (h : BCompatible (3 * u))
    (hs : s.Prime) (hsm : s ∣ 2 * (3 * u) - 1) :
    ∃ t : ℕ, t.Prime ∧ t ∣ u * (2 * (3 * u) - 1) ∧ t ∣ s - 1 := by
  have h4 := h.1
  have hn := h.2.1
  have hno : Odd (3 * u) := ⟨3 * u / 2, by omega⟩
  have huo : Odd u := (Nat.odd_mul.mp hno).2
  have hmo : Odd (2 * (3 * u) - 1) := ⟨3 * u - 1, by omega⟩
  have hco : Odd (u * (2 * (3 * u) - 1)) := huo.mul hmo
  have hne : s ≠ 3 := by
    intro he
    rw [he] at hsm
    obtain ⟨c, hc⟩ := hsm
    omega
  have hpowq := congrArg (ZMod.castHom hsm (ZMod s)) h.2.2
  simp only [map_pow, map_ofNat, map_neg, map_one] at hpowq
  have hpow' : (2 : ZMod s) ^ (3 * (u * (2 * (3 * u) - 1))) = -1 := by
    simpa only [Nat.mul_assoc] using hpowq
  exact A190638Aux.exists_prime_dvd_exponent_and_sub_one_of_ne_three hs hco hpow' hne

lemma prime_power_dependency_after_three (p k : ℕ) (hp : p.Prime)
    (h : BCompatible (3 * p ^ k)) : PrimeDependency (3 * p ^ k) p := by
  intro s hs hsm
  obtain ⟨t, ht, htd, hts⟩ := complementary_dependency_after_three (p ^ k) s h hs hsm
  rcases ht.dvd_mul.mp htd with htp | htm
  · left
    have he := (Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow htp)
    exact he ▸ hts
  · right
    exact ⟨t, ht, htm, hts⟩

/-- A new unbounded family in the unwanted residue class 0 modulo 3. -/
theorem not_BCompatible_three_times_prime_cube (p : ℕ) (hp : p.Prime) :
    ¬ BCompatible (3 * p ^ 3) := by
  intro h
  have h4 := h.1
  have hno : Odd (3 * p ^ 3) := ⟨3 * p ^ 3 / 2, by omega⟩
  have hpd : p ∣ 3 * p ^ 3 := dvd_mul_of_dvd_right (dvd_pow_self p (by norm_num)) 3
  have hb := dependency_cubic_bound (3 * p ^ 3) p h.2.1 hno hp hpd
    (prime_power_dependency_after_three p 3 hp h)
  have hp2 := hp.two_le
  have hs : 4 ≤ p ^ 2 := by nlinarith only [hp2]
  have hm := Nat.mul_le_mul_left p hs
  nlinarith only [hb, hm, hp2]

theorem not_term_three_times_prime_cube (p : ℕ) (hp : p.Prime) :
    ¬ isTerm (3 * p ^ 3) := by
  intro h
  exact not_BCompatible_three_times_prime_cube p hp (term_facts _ h)

/-- A sufficiently large second prime cannot be an external dependency. -/
lemma semiprime_dependency_after_three (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hseparation : 3 * p < 2 * q) (h : BCompatible (3 * (p * q))) :
    PrimeDependency (3 * (p * q)) p := by
  intro s hs hsm
  obtain ⟨t, ht, htd, hts⟩ := complementary_dependency_after_three (p * q) s h hs hsm
  rcases ht.dvd_mul.mp htd with htpq | htm
  · rcases ht.dvd_mul.mp htpq with htp | htq
    · left
      exact (Nat.prime_dvd_prime_iff_eq ht hp).mp htp ▸ hts
    · have he := (Nat.prime_dvd_prime_iff_eq ht hq).mp htq
      have h4 := h.1
      have hno : Odd (3 * (p * q)) := ⟨3 * (p * q) / 2, by omega⟩
      have hqd : q ∣ 3 * (p * q) := dvd_mul_of_dvd_right (dvd_mul_left q p) 3
      have hb := cross_factor_bound (3 * (p * q)) q s h.2.1 hno hq.two_le hs.two_le
        hqd hsm (he ▸ hts)
      have hlt := Nat.mul_lt_mul_of_pos_right hseparation hq.pos
      nlinarith only [hb, hlt]
  · right
    exact ⟨t, ht, htm, hts⟩

/-- A two-parameter unbounded range in residue 0 modulo 3, without
factor enumeration: 3p < 2q and 3q+2 < 4p^2 exclude 3pq. -/
theorem not_BCompatible_three_times_semiprime_range (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hseparation : 3 * p < 2 * q)
    (hsmall : 3 * q + 2 < 4 * p ^ 2) : ¬ BCompatible (3 * (p * q)) := by
  intro h
  have h4 := h.1
  have hno : Odd (3 * (p * q)) := ⟨3 * (p * q) / 2, by omega⟩
  have hpd : p ∣ 3 * (p * q) := dvd_mul_of_dvd_right (dvd_mul_right p q) 3
  have hb := dependency_cubic_bound (3 * (p * q)) p h.2.1 hno hp hpd
    (semiprime_dependency_after_three p q hp hq hseparation h)
  have hlt := Nat.mul_lt_mul_of_pos_left hsmall hp.pos
  nlinarith only [hb, hlt]

theorem not_term_three_times_semiprime_range (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hseparation : 3 * p < 2 * q)
    (hsmall : 3 * q + 2 < 4 * p ^ 2) : ¬ isTerm (3 * (p * q)) := by
  intro h
  exact not_BCompatible_three_times_semiprime_range p q hp hq hseparation hsmall (term_facts _ h)

#print axioms complementary_dependency_after_three
#print axioms not_BCompatible_three_times_prime_cube
#print axioms not_term_three_times_prime_cube
#print axioms not_BCompatible_three_times_semiprime_range
#print axioms not_term_three_times_semiprime_range

end A190638SingleThree
