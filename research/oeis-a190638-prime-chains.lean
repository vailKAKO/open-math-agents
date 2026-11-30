import Mathlib

/-!
Independent A190638 one-seed prime-chain research, 2026-11-30.
This checkpoint was produced by the gpt-6-astra/max auxiliary aux_support
and independently reviewed and compiled by its parent A190638 worker.
The exact source translation is credited to @bear20252026.
The definitions and baseline lemmas below are copied, with attribution, from
the frozen parent Compatibility.lean. New results start at `oneSeed`.
Completed Composite.lean, Characterization.lean, and Countermodels.lean are frozen.
Parent desk note 501098 by @leonidasbuechler was read before this continuation;
its Wieferich/no-9 results and scalar/structured searches are not repeated here.
Source: https://oeis.org/A190638 (Alzhekeyev Ascar M, 2011).
The exact source definition is copied below. `cast_mod_dvd` and `term_facts`
are reproduced from local R2 by @YevhenDiachenko0
(upstream commit 23ad832c97ae0637c8780023bfb7687327e9af96); the modulo-4 argument is credited there to
ellisjr's R1. No target statement module containing `sorry` is imported.
-/
namespace A190638Aux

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


/-- All dependencies from a complementary prime back into n use one prime p. -/
def oneSeed (n p : ℕ) : Prop :=
  ∀ t s : ℕ, t.Prime → t ∣ n → s.Prime → s ∣ 2 * n - 1 → t ∣ s - 1 → t = p

lemma complementary_prime_dependency (n s : ℕ) (h : isTerm n) (hs : s.Prime)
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

lemma complementary_least_seed (n p : ℕ) (h : isTerm n) (hseed : oneSeed n p)
    (h3 : ¬ 3 ∣ 2 * n - 1) : p ∣ (2 * n - 1).minFac - 1 := by
  have hn := (term_facts n h).2.1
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
lemma oneSeed_cubic_bound (n p : ℕ) (h : isTerm n) (hp : p.Prime) (hpn : p ∣ n)
    (hseed : oneSeed n p) (h3 : ¬ 3 ∣ 2 * n - 1) : 4 * p ^ 3 ≤ n + 2 * p := by
  obtain ⟨h4, hn, _⟩ := term_facts n h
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
    have htd : t ∣ m := (Nat.minFac_dvd s).trans (dvd_mul_left s r) |>.trans (hms ▸ dvd_refl m)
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

lemma semiprime_oneSeed (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (h : isTerm (p * q)) : oneSeed (p * q) p := by
  intro t s ht htd hs hsm hts
  rcases ht.dvd_mul.mp htd with htp | htq
  · exact (Nat.prime_dvd_prime_iff_eq ht hp).mp htp
  · have he := (Nat.prime_dvd_prime_iff_eq ht hq).mp htq
    have hf := term_facts (p * q) h
    have hodd : Odd (p * q) := ⟨p * q / 2, by omega⟩
    have hb := cross_factor_bound (p * q) q s hf.2.1 hodd hq.two_le hs.two_le
      (dvd_mul_left q p) hsm (he ▸ hts)
    have hmul := Nat.mul_le_mul_right q hpq
    have hq2 := hq.two_le
    nlinarith

/-- Every prime cube obeys the original 12k+5 conclusion. -/
theorem prime_cube_conclusion (p : ℕ) (hp : p.Prime) (h : isTerm (p ^ 3)) :
    ∃ k : ℕ, p ^ 3 = 12 * k + 5 := by
  have h3 : 3 ∣ 2 * p ^ 3 - 1 := by
    by_contra hn3
    have hpd : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
    have hb := oneSeed_cubic_bound (p ^ 3) p h hp hpd (prime_power_oneSeed p 3 hp) hn3
    have hp2 := hp.two_le
    have hsq : 1 ≤ p ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul_left p hsq
    nlinarith
  have h4 := (term_facts (p ^ 3) h).1
  obtain ⟨c, hc⟩ := h3
  exact ⟨p ^ 3 / 12, by omega⟩

/-- A possible semiprime exception has q at least quadratic in p. -/
theorem semiprime_counterexample_bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (h : isTerm (p * q)) (h3 : ¬ 3 ∣ 2 * (p * q) - 1) :
    4 * p ^ 2 ≤ q + 2 := by
  have hb := oneSeed_cubic_bound (p * q) p h hp (dvd_mul_right p q)
    (semiprime_oneSeed p q hp hq hpq h) h3
  have hp2 := hp.two_le
  nlinarith

/-- This includes unbalanced semiprimes, extending the frozen q<2p theorem. -/
theorem semiprime_quadratic_range_conclusion (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hsmall : q + 2 < 4 * p ^ 2) (h : isTerm (p * q)) :
    ∃ k : ℕ, p * q = 12 * k + 5 := by
  have h3 : 3 ∣ 2 * (p * q) - 1 := by
    by_contra hn3
    exact (not_lt_of_ge (semiprime_counterexample_bound p q hp hq hpq h hn3)) hsmall
  have h4 := (term_facts (p * q) h).1
  obtain ⟨c, hc⟩ := h3
  exact ⟨p * q / 12, by omega⟩

#print axioms oneSeed_cubic_bound
#print axioms prime_cube_conclusion
#print axioms semiprime_counterexample_bound
#print axioms semiprime_quadratic_range_conclusion

end A190638Aux
