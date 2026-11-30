import Mathlib

/-!
Prime fourth powers are excluded from OEIS A190638, 2026-11-30.
The main consumer is `A190638PrimeFourth.not_term_prime_fourth`:
for every prime p, the exact source predicate fails at p^4. The stronger
`not_BCompatible_prime_fourth` uses only B plus the established R1 residue.

The parent A190638 worker developed the two-factor exact-power obstruction
and assembled the full proof. The gpt-6-astra/max auxiliary aux_three_factor
formalized the disjoint three-factor inequality; the parent independently
read and recompiled that proof as part of this standalone assembly.
The one-seed foundations were developed by gpt-6-astra/max aux_support and
independently reviewed in the frozen PrimeChains checkpoints.

Original source: https://oeis.org/A190638, Alzhekeyev Ascar M (2011).
Exact Lean translation: @bear20252026. R1 modulo-four proof: @ellisjr.
R2 gcd-of-exponents mechanism and baseline term facts: @YevhenDiachenko0,
upstream commit 23ad832c97ae0637c8780023bfb7687327e9af96.
Parent desk note501098 by @leonidasbuechler already contains Wieferich/no9
observations and broad scalar/structured searches; they are not repeated or
claimed here. This proof performs no scalar or fixed-cofactor search.
Only Mathlib is imported. General H1/H2 remain unresolved.
-/
namespace A190638PrimeFourth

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


/-- All dependencies from a complementary prime back into n use one prime p. -/
def oneSeed (n p : ℕ) : Prop :=
  ∀ t s : ℕ, t.Prime → t ∣ n → s.Prime → s ∣ 2 * n - 1 → t ∣ s - 1 → t = p

lemma complementary_prime_dependency (n s : ℕ) (h : BCompatible n) (hs : s.Prime)
    (hsm : s ∣ 2 * n - 1) (h3 : ¬ 3 ∣ 2 * n - 1) :
    ∃ t : ℕ, t.Prime ∧ t ∣ n * (2 * n - 1) ∧ t ∣ s - 1 := by
  have hcop : ¬ (n * (2 * n - 1)).Coprime (s - 1) := by
    intro hc
    have he := prime_factor_eq_three_of_coprime n s h hs hsm hc
    exact h3 (he ▸ hsm)
  have hg : Nat.gcd (n * (2 * n - 1)) (s - 1) ≠ 1 := hcop
  obtain ⟨t, ht, htd⟩ := Nat.exists_prime_and_dvd hg
  exact ⟨t, ht, htd.trans (Nat.gcd_dvd_left _ _), htd.trans (Nat.gcd_dvd_right _ _)⟩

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

lemma complementary_least_seed (n p : ℕ) (h : BCompatible n) (hseed : oneSeed n p)
    (h3 : ¬ 3 ∣ 2 * n - 1) : p ∣ (2 * n - 1).minFac - 1 := by
  have hn := h.2.1
  let r := (2 * n - 1).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrm : r ∣ 2 * n - 1 := Nat.minFac_dvd _
  obtain ⟨t, ht, htd, htr⟩ := complementary_prime_dependency n r h hr hrm h3
  rcases ht.dvd_mul.mp htd with htn | htm
  · have he := hseed t r ht htn hr hrm htr
    exact he ▸ htr
  · have hle := Nat.minFac_le_of_dvd ht.two_le htm
    have hr2 := hr.two_le
    have hlt := Nat.le_of_dvd (by have := hr.two_le; omega) htr
    omega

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

/-- With a single prime seed, failure of the modulo-3 conclusion needs n at least cubic in p. -/
lemma oneSeed_cubic_bound (n p : ℕ) (h : BCompatible n) (hp : p.Prime) (hpn : p ∣ n)
    (hseed : oneSeed n p) (h3 : ¬ 3 ∣ 2 * n - 1) : 4 * p ^ 3 ≤ n + 2 * p := by
  have h4 := h.1
  have hn := h.2.1
  have hno : Odd n := ⟨n / 2, by omega⟩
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
  have hpr : p ∣ r - 1 := complementary_least_seed n p h hseed h3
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
  obtain ⟨t, ht, htd, hts⟩ := complementary_prime_dependency n s h hs hsm h3
  have hrt : t = r := by
    rcases ht.dvd_mul.mp htd with htn | htm
    · have he := hseed t s ht htn hs hsm hts
      exact False.elim (hpns (he ▸ hts))
    · change t ∣ m at htm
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

lemma prime_power_oneSeed (p k : ℕ) (hp : p.Prime) : oneSeed (p ^ k) p := by
  intro t s ht htd _ _ _
  exact (Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow htd)


end A190638PrimeFourth


/-!
Arithmetic obstruction for the two-complementary-prime case of n=p^4.
This is the parent A190638 worker's new exact-power argument. It is independent
of the three-factor inequality being developed in aux_three_factor.
The dependency setup follows R2 (@YevhenDiachenko0, upstream
23ad832c97ae0637c8780023bfb7687327e9af96) and the frozen one-seed chain checkpoint.
-/
namespace A190638FourthTwo

lemma odd_dependency_parameter (p r : ℕ) (_hp : 1 ≤ p) (hr : 2 ≤ r)
    (hpo : Odd p) (hro : Odd r) (hpr : p ∣ r - 1) :
    ∃ a : ℕ, 1 ≤ a ∧ r = 2 * p * a + 1 := by
  obtain ⟨k, hk⟩ := hpr
  have hre : r = p * k + 1 := by omega
  have hkEven : Even k := by
    have he := congrArg (fun x : ℕ => x % 2) hre
    rw [Nat.odd_iff.mp hro, Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp hpo] at he
    norm_num at he
    exact Nat.even_iff.mpr (by omega)
  obtain ⟨a, ha⟩ := hkEven
  refine ⟨a, ?_, ?_⟩
  · by_contra hh
    have ha0 : a = 0 := by omega
    subst a
    simp only [zero_add] at ha
    nlinarith
  · nlinarith

lemma two_factor_fourth_power_impossible (p r s : ℕ) (hp : 3 ≤ p)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hpo : Odd p) (hro : Odd r) (hso : Odd s)
    (hpr : p ∣ r - 1) (hrs : r ∣ s - 1)
    (heq : r * s + 1 = 2 * p ^ 4) : False := by
  obtain ⟨a, ha, hre⟩ := odd_dependency_parameter p r (by omega) hr hpo hro hpr
  obtain ⟨b, hb, hse⟩ := odd_dependency_parameter r s (by omega) hs hro hso hrs
  have hpdiv : p ∣ r * s + 1 := by
    rw [heq]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by norm_num)) 2
  have hexpand : r * s + 1 =
      p * (8 * p * a ^ 2 * b + 8 * a * b + 2 * a) + 2 * (b + 1) := by
    rw [hse, hre]
    ring
  rw [hexpand] at hpdiv
  have hpd2 : p ∣ 2 * (b + 1) := by
    have hh := Nat.dvd_sub hpdiv (dvd_mul_right p (8 * p * a ^ 2 * b + 8 * a * b + 2 * a))
    simpa only [Nat.add_sub_cancel_left] using hh
  have hpbc : p ∣ b + 1 := hpo.coprime_two_right.dvd_mul_left.mp hpd2
  obtain ⟨c, hbc⟩ := hpbc
  have hc : 1 ≤ c := by
    by_contra hh
    have hc0 : c = 0 := by omega
    simp [hc0] at hbc
  have hbasic : p ^ 4 = r ^ 2 * b + p * a + 1 := by
    have hh := heq
    rw [hse] at hh
    nlinarith only [hh, hre]
  have hrsq : 4 * p ^ 2 * a ^ 2 ≤ r ^ 2 := by rw [hre]; nlinarith
  have hprod := Nat.mul_le_mul_right b hrsq
  have hprod' : p ^ 2 * (4 * b * a ^ 2) ≤ p ^ 2 * p ^ 2 := by
    nlinarith only [hprod, hbasic]
  have hbound : 4 * b * a ^ 2 ≤ p ^ 2 :=
    Nat.le_of_mul_le_mul_left hprod' (by positivity)
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have hbound_b : 4 * b ≤ p ^ 2 := by nlinarith only [Nat.mul_le_mul_left (4 * b) ha2, hbound]
  have hcsmall : c < p := by
    by_contra hnot
    have hpc := Nat.mul_le_mul_left p (show p ≤ c by omega)
    have hp2 : 9 ≤ p ^ 2 := by nlinarith
    nlinarith only [hpc, hp2, hbc, hbound_b]
  have hasmall : 3 * a < p := by
    by_contra hnot
    have hpa : p ≤ 3 * a := by omega
    have hp2 : p ^ 2 ≤ 9 * a ^ 2 := by nlinarith only [hpa]
    have hbb : a ^ 2 * (4 * b) ≤ a ^ 2 * 9 := by nlinarith only [hbound, hp2]
    have hbsmall : 4 * b ≤ 9 := Nat.le_of_mul_le_mul_left hbb (by positivity)
    have hb2 : b = 2 := by
      have hpc := Nat.mul_le_mul_left p hc
      simp only [mul_one] at hpc
      omega
    have hp3 : p = 3 := by
      have hpc := Nat.mul_le_mul_left p hc
      simp only [mul_one] at hpc
      omega
    have hr7 : 7 ≤ r := by rw [hre, hp3]; omega
    subst p
    subst b
    norm_num at hbasic
    nlinarith only [hbasic, hr7]
  have hcancel : p * (p ^ 3 + 3 * a + 4 * p * a ^ 2) =
      p * (c + 4 * p * a * c + 4 * p ^ 2 * a ^ 2 * c) := by
    have hh := hbasic
    rw [hre] at hh
    have hbmul := congrArg (fun x : ℕ => x * (2 * p * a + 1) ^ 2) hbc
    nlinarith only [hh, hbmul]
  have hsmall_eq : p ^ 3 + 3 * a + 4 * p * a ^ 2 =
      c + 4 * p * a * c + 4 * p ^ 2 * a ^ 2 * c :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) hcancel
  have hmod : 3 * a ≡ c [MOD p] := by
    have hh := congrArg (Nat.cast : ℕ → ZMod p) hsmall_eq
    push_cast at hh
    simp only [ZMod.natCast_self, zero_pow (by decide : 3 ≠ 0),
      zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, zero_add, add_zero] at hh
    exact (ZMod.natCast_eq_natCast_iff (3 * a) c p).mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh)
  have hca : c = 3 * a := (hmod.eq_of_lt_of_lt hasmall hcsmall).symm
  rw [hca] at hsmall_eq
  have heven : Even (p ^ 3) := ⟨4 * p * a ^ 2 + 6 * p ^ 2 * a ^ 3, by nlinarith only [hsmall_eq]⟩
  exact (Nat.not_even_iff_odd.mpr (show Odd (p ^ 3) from hpo.pow)) heven

#print axioms two_factor_fourth_power_impossible

end A190638FourthTwo


/-!
# An abstract obstruction for three odd dependent factors

This file proves only the abstract arithmetic inequality used in the
three-factor branch of the A190638 prime-dependency argument. It imports no
project files and uses neither primality nor an ordering of the factors.

Context supplied by the parent: OEIS A190638, Alzhekeyev Ascar M;
translation by @bear20252026, R1 by @ellisjr, R2 by @YevhenDiachenko0
(23ad832c97ae0637c8780023bfb7687327e9af96). The argument below is independent
of the parent prime-chain construction and of all finite searches.

Proof outline: an odd divisor `d` of an odd factor minus one gives the factor
as `2*d*u+1`, with `u ≥ 1`. Reduce the product modulo the odd number `p` and
cancel `2`. If both remaining factors are `1` modulo `p`, then `p ∣ 2`, which
contradicts `p ≥ 3`. With only one cross-dependency, the reduction gives
`p ∣ u+1`; monotonicity then gives `8*p^4 ≤ r*s*t`. With both factors depending
on `r`, it gives `p ∣ 2*u*v+u+v+1 ≤ 5*u*v`, hence
`32*p^4 ≤ 5*(r*s*t)`. For the chain through `s`, it instead gives
`p ∣ (2*u+1)^2*v+u+1 ≤ 11*u^2*v`, hence `64*p^4 ≤ 11*(r*s*t)`.
Each bound implies the asserted strict inequality after adding one.
-/

namespace A190638ThreeFactor

private lemma odd_dependency {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (hb1 : 1 < b) (hab : a ∣ b - 1) :
    ∃ u : ℕ, 1 ≤ u ∧ b = 2 * a * u + 1 := by
  obtain ⟨k, hk⟩ := hab
  have hbk : b = a * k + 1 := by omega
  have he : Even (a * k) := by
    obtain ⟨j, hj⟩ := hb
    exact ⟨j, by omega⟩
  have hek : Even k := (Nat.even_mul.mp he).resolve_left (Nat.not_even_iff_odd.mpr ha)
  obtain ⟨u, hu⟩ := hek
  have hbu : b = 2 * a * u + 1 := by rw [hbk, hu]; ring
  refine ⟨u, ?_, hbu⟩
  by_contra h
  have : u = 0 := by omega
  simp [this] at hbu
  omega

private lemma cast_eq_one {p a : ℕ} (ha : 1 ≤ a) (h : p ∣ a - 1) :
    (a : ZMod p) = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff (a - 1) p).mpr h
  rw [Nat.cast_sub ha, Nat.cast_one] at hz
  exact sub_eq_zero.mp hz

private lemma dvd_of_twice_cast_eq_zero {p k : ℕ} (hp : Odd p)
    (h : (2 : ZMod p) * k = 0) : p ∣ k := by
  apply (Nat.coprime_two_right.mpr hp).dvd_of_dvd_mul_left
  apply (ZMod.natCast_eq_zero_iff (2 * k) p).mp
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

private lemma single_large_factor_bound {p a b d u : ℕ}
    (ha : 2 * p ≤ a) (hb : 2 * p ≤ b) (hd : 2 * p ≤ d)
    (hu : 1 ≤ u) (hpu : p ≤ u + 1) :
    2 * p ^ 4 < a * b * (2 * d * u + 1) + 1 := by
  have hbig : 2 * p ^ 2 ≤ 2 * d * u + 1 := by
    have h := Nat.mul_le_mul hd (show p ≤ 2 * u by omega)
    nlinarith only [h]
  have hprod : 8 * p ^ 4 ≤ a * b * (2 * d * u + 1) := by
    calc
      8 * p ^ 4 = (2 * p) * (2 * p) * (2 * p ^ 2) := by ring
      _ ≤ a * b * (2 * d * u + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hbig
  omega

private lemma fork_bound {p r s t u v : ℕ}
    (hr : 2 * p ≤ r) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : s = 2 * r * u + 1) (ht : t = 2 * r * v + 1)
    (hpk : p ∣ 2 * u * v + u + v + 1) :
    2 * p ^ 4 < r * s * t + 1 := by
  have hp : p ≤ 2 * u * v + u + v + 1 := Nat.le_of_dvd (by omega) hpk
  have huv : u ≤ u * v := by simpa using Nat.mul_le_mul_left u hv
  have hvu : v ≤ u * v := by simpa using Nat.mul_le_mul_right v hu
  have huv1 : 1 ≤ u * v := by simpa using Nat.mul_le_mul hu hv
  have hpk' : p ≤ 5 * u * v := by nlinarith only [hp, huv, hvu, huv1]
  have hsmall : 4 * r ^ 3 * u * v ≤ r * s * t := by
    calc
      4 * r ^ 3 * u * v = r * (2 * r * u) * (2 * r * v) := by ring
      _ ≤ r * s * t := Nat.mul_le_mul
        (Nat.mul_le_mul_left r (by omega : 2 * r * u ≤ s))
        (by omega : 2 * r * v ≤ t)
  have hprod : 32 * p ^ 4 ≤ 5 * (r * s * t) := by
    calc
      32 * p ^ 4 = 4 * ((2 * p) ^ 3 * p) := by ring
      _ ≤ 4 * (r ^ 3 * (5 * u * v)) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.pow_le_pow_left hr 3) hpk')
      _ = 5 * (4 * r ^ 3 * u * v) := by ring
      _ ≤ 5 * (r * s * t) := Nat.mul_le_mul_left 5 hsmall
  omega

private lemma chain_bound {p r s t u v : ℕ}
    (hr : 2 * p ≤ r) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : s = 2 * r * u + 1) (ht : t = 2 * s * v + 1)
    (hpk : p ∣ (2 * u + 1) ^ 2 * v + u + 1) :
    2 * p ^ 4 < r * s * t + 1 := by
  have hp : p ≤ (2 * u + 1) ^ 2 * v + u + 1 := Nat.le_of_dvd (by omega) hpk
  have huu : u ≤ u ^ 2 := by nlinarith only [hu]
  have huv : u * v ≤ u ^ 2 * v := Nat.mul_le_mul_right v huu
  have hvu : v ≤ u ^ 2 * v := by
    simpa using Nat.mul_le_mul_right v (show 1 ≤ u ^ 2 by omega)
  have hu1 : u ≤ u ^ 2 * v := le_trans
    (by simpa using Nat.mul_le_mul_left u hv) huv
  have hpk' : p ≤ 11 * u ^ 2 * v := by
    calc
      p ≤ (2 * u + 1) ^ 2 * v + u + 1 := hp
      _ = 4 * (u ^ 2 * v) + 4 * (u * v) + v + u + 1 := by ring
      _ ≤ 11 * (u ^ 2 * v) := by omega
      _ = 11 * u ^ 2 * v := by ring
  have hsu : 2 * r * u ≤ s := by omega
  have htv : 2 * s * v ≤ t := by omega
  have hsmall : 8 * r ^ 3 * u ^ 2 * v ≤ r * s * t := by
    calc
      8 * r ^ 3 * u ^ 2 * v = r * (2 * r * u) * (2 * (2 * r * u) * v) := by ring
      _ ≤ r * s * (2 * s * v) := Nat.mul_le_mul (Nat.mul_le_mul_left r hsu)
        (Nat.mul_le_mul_right v (Nat.mul_le_mul_left 2 hsu))
      _ ≤ r * s * t := Nat.mul_le_mul_left (r * s) htv
  have hprod : 64 * p ^ 4 ≤ 11 * (r * s * t) := by
    calc
      64 * p ^ 4 = 8 * ((2 * p) ^ 3 * p) := by ring
      _ ≤ 8 * (r ^ 3 * (11 * u ^ 2 * v)) :=
        Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.pow_le_pow_left hr 3) hpk')
      _ = 11 * (8 * r ^ 3 * u ^ 2 * v) := by ring
      _ ≤ 11 * (r * s * t) := Nat.mul_le_mul_left 11 hsmall
  omega

/-- Three odd factors with the stated acyclic divisibility dependencies are
too large for their product plus one to equal twice the fourth power of `p`.
No primality or ordering hypotheses are required. -/
theorem three_factor_bound {p r s t : ℕ}
    (hp3 : 3 ≤ p) (hpodd : Odd p)
    (hrodd : Odd r) (hsodd : Odd s) (htodd : Odd t)
    (hr : 2 * p + 1 ≤ r) (hs : 2 * p + 1 ≤ s) (ht : 2 * p + 1 ≤ t)
    (hpr : p ∣ r - 1) (hprod : p ∣ r * s * t + 1)
    (hdepS : p ∣ s - 1 ∨ r ∣ s - 1)
    (hdepT : p ∣ t - 1 ∨ r ∣ t - 1 ∨ s ∣ t - 1) :
    2 * p ^ 4 < r * s * t + 1 := by
  have hrmod : (r : ZMod p) = 1 := cast_eq_one (by omega) hpr
  have hmod : (r : ZMod p) * s * t + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (r * s * t + 1) p).mpr hprod
  rw [hrmod, one_mul] at hmod
  rcases hdepS with hsp | hsr
  · have hsmod : (s : ZMod p) = 1 := cast_eq_one (by omega) hsp
    rw [hsmod, one_mul] at hmod
    rcases hdepT with htp | htr | hts
    · have htmod : (t : ZMod p) = 1 := cast_eq_one (by omega) htp
      have hz : (2 : ZMod p) = 0 := by linear_combination hmod - htmod
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    · obtain ⟨u, hu, htu⟩ := odd_dependency hrodd htodd (by omega) htr
      have hpu : p ∣ u + 1 := by
        apply dvd_of_twice_cast_eq_zero hpodd
        have htu' : (t : ZMod p) = 2 * r * u + 1 := by
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
            congrArg (Nat.cast : ℕ → ZMod p) htu
        rw [hrmod] at htu'
        push_cast
        linear_combination hmod - htu'
      have hb := single_large_factor_bound (by omega : 2 * p ≤ r)
        (by omega : 2 * p ≤ s) (by omega : 2 * p ≤ r) hu
        (Nat.le_of_dvd (by omega) hpu)
      simpa only [htu] using hb
    · obtain ⟨u, hu, htu⟩ := odd_dependency hsodd htodd (by omega) hts
      have hpu : p ∣ u + 1 := by
        apply dvd_of_twice_cast_eq_zero hpodd
        have htu' : (t : ZMod p) = 2 * s * u + 1 := by
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
            congrArg (Nat.cast : ℕ → ZMod p) htu
        rw [hsmod] at htu'
        push_cast
        linear_combination hmod - htu'
      have hb := single_large_factor_bound (by omega : 2 * p ≤ r)
        (by omega : 2 * p ≤ s) (by omega : 2 * p ≤ s) hu
        (Nat.le_of_dvd (by omega) hpu)
      simpa only [htu] using hb
  · obtain ⟨u, hu, hsu⟩ := odd_dependency hrodd hsodd (by omega) hsr
    have hsu' : (s : ZMod p) = 2 * u + 1 := by
      have hh : (s : ZMod p) = 2 * r * u + 1 := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          congrArg (Nat.cast : ℕ → ZMod p) hsu
      simpa only [hrmod, mul_one] using hh
    rcases hdepT with htp | htr | hts
    · have htmod : (t : ZMod p) = 1 := cast_eq_one (by omega) htp
      have hpu : p ∣ u + 1 := by
        apply dvd_of_twice_cast_eq_zero hpodd
        rw [htmod, mul_one, hsu'] at hmod
        push_cast
        linear_combination hmod
      have hb := single_large_factor_bound (by omega : 2 * p ≤ r)
        (by omega : 2 * p ≤ t) (by omega : 2 * p ≤ r) hu
        (Nat.le_of_dvd (by omega) hpu)
      simpa only [hsu, mul_assoc, mul_comm, mul_left_comm] using hb
    · obtain ⟨v, hv, htv⟩ := odd_dependency hrodd htodd (by omega) htr
      have htv' : (t : ZMod p) = 2 * v + 1 := by
        have hh : (t : ZMod p) = 2 * r * v + 1 := by
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
            congrArg (Nat.cast : ℕ → ZMod p) htv
        simpa only [hrmod, mul_one] using hh
      have hpk : p ∣ 2 * u * v + u + v + 1 := by
        apply dvd_of_twice_cast_eq_zero hpodd
        rw [hsu', htv'] at hmod
        push_cast
        linear_combination hmod
      exact fork_bound (by omega) hu hv hsu htv hpk
    · obtain ⟨v, hv, htv⟩ := odd_dependency hsodd htodd (by omega) hts
      have htv' : (t : ZMod p) = 2 * (2 * u + 1) * v + 1 := by
        have hh : (t : ZMod p) = 2 * s * v + 1 := by
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
            congrArg (Nat.cast : ℕ → ZMod p) htv
        simpa only [hsu'] using hh
      have hpk : p ∣ (2 * u + 1) ^ 2 * v + u + 1 := by
        apply dvd_of_twice_cast_eq_zero hpodd
        rw [hsu', htv'] at hmod
        push_cast
        linear_combination hmod
      exact chain_bound (by omega) hu hv hsu htv hpk

/-- Equality form for direct use when the surrounding argument has already
identified the product plus one as `2 * p ^ 4`. -/
theorem three_factor_ne_twice_fourth_power {p r s t : ℕ}
    (hp3 : 3 ≤ p) (hpodd : Odd p)
    (hrodd : Odd r) (hsodd : Odd s) (htodd : Odd t)
    (hr : 2 * p + 1 ≤ r) (hs : 2 * p + 1 ≤ s) (ht : 2 * p + 1 ≤ t)
    (hpr : p ∣ r - 1) (hprod : p ∣ r * s * t + 1)
    (hdepS : p ∣ s - 1 ∨ r ∣ s - 1)
    (hdepT : p ∣ t - 1 ∨ r ∣ t - 1 ∨ s ∣ t - 1) :
    r * s * t + 1 ≠ 2 * p ^ 4 :=
  ne_of_gt (three_factor_bound hp3 hpodd hrodd hsodd htodd hr hs ht hpr hprod hdepS hdepT)

end A190638ThreeFactor

#print axioms A190638ThreeFactor.three_factor_bound
#print axioms A190638ThreeFactor.three_factor_ne_twice_fourth_power

namespace A190638PrimeFourth

lemma fourth_power_mod_three (p : ℕ) : p ^ 4 % 3 = 0 ∨ p ^ 4 % 3 = 1 := by
  have hpmod := Nat.mod_lt p (by decide : 0 < 3)
  interval_cases hpm : p % 3 <;> norm_num [Nat.pow_mod, hpm]

lemma fourth_power_complement_not_three (p : ℕ) (hp : 2 ≤ p ^ 4) :
    ¬ 3 ∣ 2 * p ^ 4 - 1 := by
  intro hd
  obtain ⟨c, hc⟩ := hd
  rcases fourth_power_mod_three p with hmod | hmod <;> omega

/-- No prime fourth power even satisfies the weaker B-plus-R1 system. -/
theorem not_BCompatible_prime_fourth (p : ℕ) (hp : p.Prime) :
    ¬ BCompatible (p ^ 4) := by
  intro h
  have h4 := h.1
  have hn := h.2.1
  have hno : Odd (p ^ 4) := ⟨p ^ 4 / 2, by omega⟩
  have hpo : Odd p := by
    rcases hp.eq_two_or_odd with he | ho
    · rw [he] at h4
      norm_num at h4
    · exact Nat.odd_iff.mpr ho
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le
    have hpmod := Nat.odd_iff.mp hpo
    omega
  have h3 := fourth_power_complement_not_three p hn
  have hseed := prime_power_oneSeed p 4 hp
  have hpn : p ∣ p ^ 4 := dvd_pow_self p (by norm_num)
  let m := 2 * p ^ 4 - 1
  let r := m.minFac
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  have hmo : Odd m := ⟨p ^ 4 - 1, by dsimp [m]; omega⟩
  have hmplus : m + 1 = 2 * p ^ 4 := by dsimp [m]; omega
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrm : r ∣ m := Nat.minFac_dvd m
  have hro : Odd r := by
    obtain ⟨v, hv⟩ := hrm
    rw [hv, Nat.odd_mul] at hmo
    exact hmo.1
  have hpr : p ∣ r - 1 := complementary_least_seed (p ^ 4) p h hseed h3
  have hrlow : 2 * p + 1 ≤ r := odd_factor_lower_bound p r hp.two_le hr.two_le hpo hro hpr
  obtain ⟨v, hmv⟩ := hrm
  have hvpos : 0 < v := by nlinarith only [hmv, hm3]
  have hpv : p ∣ v + 1 := right_factor_plus_one (p ^ 4) p r v (by omega) hpn hr.one_le hmv hpr
  have hv2 : 2 ≤ v := by
    by_contra hh
    have hve : v = 1 := by omega
    rw [hve] at hpv
    have hh := Nat.le_of_dvd (by decide : 0 < 1 + 1) hpv
    omega
  have hvo : Odd v := by
    rw [hmv, Nat.odd_mul] at hmo
    exact hmo.2
  have hvm : v ∣ 2 * p ^ 4 - 1 := by
    change v ∣ m
    rw [hmv]
    exact dvd_mul_left v r
  by_cases hv : v.Prime
  · have hpnotv : ¬ p ∣ v - 1 := by
      intro hd
      have he : v + 1 - (v - 1) = 2 := by omega
      have hp2 : p ∣ 2 := he ▸ Nat.dvd_sub hpv hd
      have hh := Nat.le_of_dvd (by decide : 0 < 2) hp2
      omega
    obtain ⟨t, ht, htd, htv⟩ := complementary_prime_dependency (p ^ 4) v h hv hvm h3
    have hrt : t = r := by
      rcases ht.dvd_mul.mp htd with htn | htm
      · have he := hseed t v ht htn hv hvm htv
        exact False.elim (hpnotv (he ▸ htv))
      · change t ∣ m at htm
        rw [hmv] at htm
        rcases ht.dvd_mul.mp htm with htr | htv'
        · exact (Nat.prime_dvd_prime_iff_eq ht hr).mp htr
        · have he := (Nat.prime_dvd_prime_iff_eq ht hv).mp htv'
          have hh := Nat.le_of_dvd (by omega : 0 < v - 1) htv
          omega
    exact A190638FourthTwo.two_factor_fourth_power_impossible p r v hp3 hr.two_le hv.two_le
      hpo hro hvo hpr (hrt ▸ htv) (by omega)
  · let s := v.minFac
    have hs : s.Prime := Nat.minFac_prime (by omega)
    have hsv : s ∣ v := Nat.minFac_dvd v
    have hsm : s ∣ m := hsv.trans (hmv ▸ dvd_mul_left v r)
    have hrs : r ≤ s := Nat.minFac_le_of_dvd hs.two_le hsm
    have hslow : 2 * p + 1 ≤ s := hrlow.trans hrs
    obtain ⟨u, hvu⟩ := hsv
    have hupos : 0 < u := by nlinarith only [hvu, hvpos]
    have hu2 : 2 ≤ u := by
      by_contra hh
      have hue : u = 1 := by omega
      have hve : v = s := by simpa [hue] using hvu
      exact hv (hve ▸ hs)
    have hum : u ∣ m := (dvd_mul_left u s).trans (hvu ▸ hmv ▸ dvd_mul_left v r)
    have hus : s ≤ u := Nat.minFac_le_of_dvd (by omega) (hvu ▸ dvd_mul_left u s)
    have hulow : 2 * p + 1 ≤ u := hslow.trans hus
    have hso : Odd s := by rw [hvu, Nat.odd_mul] at hvo; exact hvo.1
    have huo : Odd u := by rw [hvu, Nat.odd_mul] at hvo; exact hvo.2
    have hu : u.Prime := by
      by_contra hun
      let t := u.minFac
      have ht : t.Prime := Nat.minFac_prime (by omega)
      have htm : t ∣ m := (Nat.minFac_dvd u).trans hum
      have hrt : r ≤ t := Nat.minFac_le_of_dvd ht.two_le htm
      have htl : 2 * p ≤ t := by omega
      have htsq := Nat.minFac_sq_le_self hupos hun
      have huL : (2 * p) ^ 2 ≤ u := (Nat.pow_le_pow_left htl 2).trans htsq
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul
        (show 2 * p ≤ r by omega) (show 2 * p ≤ s by omega)) huL
      have hprod' : 16 * p ^ 4 ≤ m := by
        rw [hmv, hvu]
        nlinarith only [hprod]
      have hp4 : 1 ≤ p ^ 4 := Nat.one_le_pow _ _ hp.one_le
      nlinarith only [hprod', hmplus, hp4]
    have heq : r * s * u + 1 = 2 * p ^ 4 := by
      rw [hmv, hvu] at hmplus
      nlinarith only [hmplus]
    have hp_prod : p ∣ r * s * u + 1 := by
      rw [heq]
      exact dvd_mul_of_dvd_right hpn 2
    have hsm' : s ∣ 2 * p ^ 4 - 1 := hsm
    have hum' : u ∣ 2 * p ^ 4 - 1 := hum
    have hdepS : p ∣ s - 1 ∨ r ∣ s - 1 := by
      obtain ⟨t, ht, htd, hts⟩ := complementary_prime_dependency (p ^ 4) s h hs hsm' h3
      rcases ht.dvd_mul.mp htd with htn | htm
      · left
        exact (hseed t s ht htn hs hsm' hts) ▸ hts
      · change t ∣ m at htm
        rw [hmv, hvu] at htm
        rcases ht.dvd_mul.mp htm with htr | htsu
        · right
          exact (Nat.prime_dvd_prime_iff_eq ht hr).mp htr ▸ hts
        · rcases ht.dvd_mul.mp htsu with hts' | htu
          · have he := (Nat.prime_dvd_prime_iff_eq ht hs).mp hts'
            have hh := Nat.le_of_dvd (by have := hs.two_le; omega : 0 < s - 1) hts
            omega
          · have he := (Nat.prime_dvd_prime_iff_eq ht hu).mp htu
            have hh := Nat.le_of_dvd (by have := hs.two_le; omega : 0 < s - 1) hts
            omega
    have hdepU : p ∣ u - 1 ∨ r ∣ u - 1 ∨ s ∣ u - 1 := by
      obtain ⟨t, ht, htd, htu⟩ := complementary_prime_dependency (p ^ 4) u h hu hum' h3
      rcases ht.dvd_mul.mp htd with htn | htm
      · left
        exact (hseed t u ht htn hu hum' htu) ▸ htu
      · change t ∣ m at htm
        rw [hmv, hvu] at htm
        rcases ht.dvd_mul.mp htm with htr | htsu
        · right; left
          exact (Nat.prime_dvd_prime_iff_eq ht hr).mp htr ▸ htu
        · rcases ht.dvd_mul.mp htsu with hts | htu'
          · right; right
            exact (Nat.prime_dvd_prime_iff_eq ht hs).mp hts ▸ htu
          · have he := (Nat.prime_dvd_prime_iff_eq ht hu).mp htu'
            have hh := Nat.le_of_dvd (by omega : 0 < u - 1) htu
            omega
    exact A190638ThreeFactor.three_factor_ne_twice_fourth_power hp3 hpo hro hso huo
      hrlow hslow hulow hpr hp_prod hdepS hdepU heq

/-- Every prime fourth power is excluded from the exact original sequence. -/
theorem not_term_prime_fourth (p : ℕ) (hp : p.Prime) : ¬ isTerm (p ^ 4) := by
  intro h
  exact not_BCompatible_prime_fourth p hp (term_facts (p ^ 4) h)

#print axioms not_BCompatible_prime_fourth
#print axioms not_term_prime_fourth

end A190638PrimeFourth
