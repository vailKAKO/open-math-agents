import Mathlib

/-!
# Conditional periodicity from persistent three-update resets

This file proves a conditional family only. The orbit from (1,8) has a
thirteen-update reset increase 3 to 9 and does not meet the regular-return
hypothesis below. The rank is not asserted to decrease for arbitrary returns.

Source: https://oeis.org/A117339 . The definitions below are copied exactly from
`statements/oeis-a117339.lean`, in a separate namespace to avoid importing the
open conjecture. The reduction-factor lemma follows the checked argument of
@ehsanmok and @vailKAKO in the R1 entry proof and entry-bound research file.
The largest-prime-factor recurrence is different from Conway's smallest-factor
recurrence studied by Guy, Khovanova and Salazar, arXiv:1207.5099.
-/

namespace A117339Regular

def reduceSum (sum : ℕ) : ℕ :=
  if sum.Prime then sum else sum / (sum.primeFactorsList.getLastD 1)

def term (first second : ℕ) : ℕ → ℕ
  | 0 => first
  | 1 => second
  | n + 2 => reduceSum (term first second n + term first second (n + 1))

lemma reduction (s : ℕ) (hs : 2 ≤ s) :
    (s.Prime ∧ reduceSum s = s) ∨
    (¬ s.Prime ∧ ∃ p, p.Prime ∧ reduceSum s * p = s ∧
      ∀ q, q.Prime → q ∣ s → q ≤ p) := by
  by_cases hp : s.Prime
  · exact Or.inl ⟨hp, by simp [reduceSum, hp]⟩
  have hne : s.primeFactorsList ≠ [] := by
    simpa [Nat.primeFactorsList_eq_nil] using (show s ≠ 0 ∧ s ≠ 1 by omega)
  have hm := List.getLast_mem hne
  refine Or.inr ⟨hp, s.primeFactorsList.getLast hne,
    Nat.prime_of_mem_primeFactorsList hm, ?_, ?_⟩
  · simpa [reduceSum, hp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne] using
      Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactorsList hm)
  · intro q hq hd
    exact (Nat.primeFactorsList_sorted s).pairwise.rel_getLast
      ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hd⟩)

lemma reduce_dvd (s : ℕ) (hs : 2 ≤ s) : reduceSum s ∣ s := by
  rcases reduction s hs with ⟨_, he⟩ | ⟨_, p, _, he, _⟩
  · rw [he]
  · exact ⟨p, he.symm⟩

lemma reduce_ge_two (s : ℕ) (hs : 2 ≤ s) : 2 ≤ reduceSum s := by
  rcases reduction s hs with ⟨_, he⟩ | ⟨hn, p, hp, he, _⟩
  · omega
  · have hn0 : reduceSum s ≠ 0 := by intro hz; simp [hz] at he; omega
    have hn1 : reduceSum s ≠ 1 := by intro hz; simp [hz] at he; exact hn (he ▸ hp)
    omega

lemma reduce_parity (s : ℕ) (hs : 2 ≤ s) : reduceSum s % 2 = s % 2 := by
  rcases reduction s hs with ⟨_, he⟩ | ⟨_, p, hp, he, hmax⟩
  · rw [he]
  rcases hp.eq_two_or_odd with rfl | hodd
  · have hz := reduce_ge_two s hs
    have hpow : reduceSum s = 2 ^ (reduceSum s).primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun hq hd =>
        le_antisymm (hmax _ hq (hd.trans (reduce_dvd s hs))) hq.two_le
    have hexp : 0 < (reduceSum s).primeFactorsList.length := by
      by_contra hn
      have he0 : (reduceSum s).primeFactorsList.length = 0 := by omega
      simp [he0] at hpow
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hexp)
    rw [hk, pow_succ] at hpow
    have hmod : reduceSum s % 2 = 0 := by omega
    have hsmod : s % 2 = 0 := by omega
    omega
  · have hm := congrArg (fun n => n % 2) he
    simpa [Nat.mul_mod, hodd] using hm

lemma positive (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) : 0 < term a b n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more n h₀ h₁ =>
    exact lt_of_lt_of_le (by decide : 0 < 2) (reduce_ge_two _ (by omega))

lemma later_ge_two (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    2 ≤ term a b (n + 2) :=
  reduce_ge_two _ (by have := positive a b ha hb n; have := positive a b ha hb (n+1); omega)

lemma parity_step (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    term a b (n + 2) % 2 = (term a b n + term a b (n + 1)) % 2 := by
  exact reduce_parity _ (by have := positive a b ha hb n; have := positive a b ha hb (n+1); omega)

lemma parity_period_three (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    term a b (n + 3) % 2 = term a b n % 2 := by
  have h₀ := parity_step a b n ha hb
  have h₁ : term a b (n+3) % 2 = (term a b (n+1) + term a b (n+2)) % 2 := by
    simpa [Nat.add_assoc] using parity_step a b (n+1) ha hb
  rw [Nat.add_mod] at h₀ h₁
  omega

lemma no_even_pair (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : a % 2 ≠ 0 ∨ b % 2 ≠ 0) (n : ℕ) :
    term a b n % 2 ≠ 0 ∨ term a b (n+1) % 2 ≠ 0 := by
  induction n with
  | zero => simpa [term] using h
  | succ n ih =>
    change term a b (n+1) % 2 ≠ 0 ∨ term a b (n+2) % 2 ≠ 0
    have hs := parity_step a b n ha hb
    rw [Nat.add_mod] at hs
    rcases ih with ih | ih
    · omega
    · exact Or.inl ih

lemma coprime_step (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    b.Coprime (reduceSum (a+b)) :=
  Nat.Coprime.of_dvd_right (reduce_dvd _ (by omega))
    (Nat.coprime_add_self_right.mpr h.symm)

lemma coprime_terms (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) (n : ℕ) :
    (term a b n).Coprime (term a b (n+1)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact coprime_step _ _ (positive a b ha hb n) (positive a b ha hb (n+1)) ih

lemma prime_three_not_dvd (p : ℕ) (hp : p.Prime) (h : 3 < p) : ¬ 3 ∣ p := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp hd
  omega

lemma prime_progression (p c : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (h₁ : (p+c).Prime) (h₂ : (p+2*c).Prime) : 3 ∣ c := by
  have h₀ := prime_three_not_dvd p hp hp3
  have hd₁ := prime_three_not_dvd (p+c) h₁ (by omega)
  have hd₂ := prime_three_not_dvd (p+2*c) h₂ (by omega)
  have hm₀ : p % 3 ≠ 0 := fun hh => h₀ (Nat.dvd_of_mod_eq_zero hh)
  have hm₁ : (p+c) % 3 ≠ 0 := fun hh => hd₁ (Nat.dvd_of_mod_eq_zero hh)
  have hm₂ : (p+2*c) % 3 ≠ 0 := fun hh => hd₂ (Nat.dvd_of_mod_eq_zero hh)
  apply Nat.dvd_of_mod_eq_zero
  have hpmod := Nat.mod_lt p (by decide : 0 < 3)
  have hcmod := Nat.mod_lt c (by decide : 0 < 3)
  interval_cases hprem : p % 3 <;> interval_cases hcrem : c % 3 <;>
    simp_all [Nat.add_mod, Nat.mul_mod]

/-- Two consecutive two-prime growth blocks cannot occur beyond the prime 3. -/
theorem prime_growth_obstruction (p c : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (h₁ : (p+c).Prime) (h₂ : (p+2*c).Prime) :
    let nextEven := reduceSum (2*p+3*c)
    ¬ ((p+2*c+nextEven).Prime ∧ (p+2*c+2*nextEven).Prime) := by
  dsimp only
  intro h
  have hc := prime_progression p c hp hp3 h₁ h₂
  have he := prime_progression (p+2*c) (reduceSum (2*p+3*c)) h₂ (by omega) h.1 h.2
  have hs := he.trans (reduce_dvd (2*p+3*c) (by omega))
  have hnp := prime_three_not_dvd p hp hp3
  apply hnp
  apply Nat.dvd_of_mod_eq_zero
  have hcmod := Nat.mod_eq_zero_of_dvd hc
  have hsmod := Nat.mod_eq_zero_of_dvd hs
  omega


lemma parity_mod_three (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    term a b n % 2 = term a b (n % 3) % 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 3
    · rw [Nat.mod_eq_of_lt hn]
    have hsplit : n = (n-3)+3 := by omega
    calc
      term a b n % 2 = term a b (n-3) % 2 := by
        conv_lhs => rw [hsplit]
        exact parity_period_three a b ha hb (n-3)
      _ = term a b ((n-3)%3) % 2 := ih (n-3) (by omega)
      _ = term a b (n%3) % 2 := by congr 2; omega

/-- If at least one positive seed is odd, every eventual period is divisible by three. -/
theorem three_dvd_period (a b s d : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hodd : a % 2 ≠ 0 ∨ b % 2 ≠ 0)
    (hper : ∀ n ≥ s, term a b (n+d) = term a b n) : 3 ∣ d := by
  have h₀ := congrArg (fun x => x % 2) (hper s (by omega))
  have h₁ := congrArg (fun x => x % 2) (hper (s+1) (by omega))
  rw [parity_mod_three a b ha hb (s+d), parity_mod_three a b ha hb s] at h₀
  rw [parity_mod_three a b ha hb (s+1+d), parity_mod_three a b ha hb (s+1)] at h₁
  have hstep := parity_step a b 0 ha hb
  have hsbound := Nat.mod_lt s (by decide : 0 < 3)
  have hdbound := Nat.mod_lt d (by decide : 0 < 3)
  apply Nat.dvd_of_mod_eq_zero
  interval_cases hsrem : s % 3 <;> interval_cases hdrem : d % 3 <;>
    norm_num [Nat.add_mod, hsrem, hdrem] at h₀ h₁ ⊢ <;>
    simp only [term] at h₀ h₁ hstep <;> omega

lemma fixed_power (x : ℕ) (hx : 0 < x) (hf : reduceSum (x+x) = x) :
    ∃ k : ℕ, 0 < k ∧ x = 2 ^ k := by
  rcases reduction (x+x) (by omega) with ⟨hp, he⟩ | ⟨hn, p, hp, he, hmax⟩
  · omega
  rw [hf] at he
  have hp2 : p = 2 := by nlinarith [hp.two_le]
  have hpow : x = 2 ^ x.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hx.ne' fun hq hd =>
      le_antisymm (by simpa [hp2] using hmax _ hq (dvd_add hd hd)) hq.two_le
  refine ⟨x.primeFactorsList.length, ?_, hpow⟩
  by_contra hh
  have he0 : x.primeFactorsList.length = 0 := by omega
  have hx1 : x = 1 := by simpa [he0] using hpow
  exact hn (by simpa [hx1] using Nat.prime_two)

lemma three_cycle_max (x y z : ℕ) (_hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hxy : y ≤ x) (hxz : z ≤ x)
    (h₀ : reduceSum (y+z) = x) (h₁ : reduceSum (z+x) = y)
    (h₂ : reduceSum (x+y) = z) : x = y ∧ y = z := by
  rcases reduction (y+z) (by omega) with ⟨hp, he⟩ | ⟨_, p, hp, he, _⟩
  · have hxp : x.Prime := by rwa [← h₀, he]
    have heq : x = y+z := h₀.symm.trans he
    have hyl : y < x := by omega
    have hzl : z < x := by omega
    have hyc : y.Coprime x := (hxp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) hyl)).symm
    have hzc : z.Coprime x := (hxp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) hzl)).symm
    have hyd : y ∣ 2*x := by
      have hd : y ∣ z+x := by simpa [h₁] using reduce_dvd (z+x) (by omega)
      have hd' := dvd_add hd (dvd_refl y)
      have hs : z+x+y = 2*x := by omega
      simpa only [hs] using hd'
    have hzd : z ∣ 2*x := by
      have hd : z ∣ x+y := by simpa [h₂] using reduce_dvd (x+y) (by omega)
      have hd' := dvd_add hd (dvd_refl z)
      have hs : x+y+z = 2*x := by omega
      simpa only [hs] using hd'
    have hy2 : y = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) (hyc.dvd_of_dvd_mul_right hyd); omega
    have hz2 : z = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) (hzc.dvd_of_dvd_mul_right hzd); omega
    norm_num [heq, hy2, hz2] at hxp
  · rw [h₀] at he
    have := hp.two_le
    constructor <;> nlinarith

/-- Any positive orbit returning after three updates is a fixed power-of-two pair. -/
theorem three_cycle_fixed (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h₃ : term a b 3 = a) (h₄ : term a b 4 = b) :
    a = b ∧ reduceSum (a+b) = a ∧ ∃ k : ℕ, 0 < k ∧ a = 2 ^ k := by
  let c := reduceSum (a+b)
  have ha2 : 2 ≤ a := h₃ ▸ later_ge_two a b 1 ha hb
  have hb2 : 2 ≤ b := h₄ ▸ later_ge_two a b 2 ha hb
  have hc2 : 2 ≤ c := reduce_ge_two _ (by omega)
  have hca : reduceSum (b+c) = a := h₃
  have hcb : reduceSum (c+a) = b := by
    change reduceSum (c + term a b 3) = b at h₄
    simpa only [h₃] using h₄
  have habc : reduceSum (a+b) = c := rfl
  have heq : a = b ∧ c = a := by
    rcases le_total b a with hba | hab
    · rcases le_total c a with hca' | hac
      · have h := three_cycle_max a b c ha2 hb2 hc2 hba hca' hca hcb habc
        omega
      · have h := three_cycle_max c a b hc2 ha2 hb2 hac (by omega) habc hca hcb
        omega
    · rcases le_total c b with hcb' | hbc
      · have h := three_cycle_max b c a hb2 hc2 ha2 hcb' hab hcb habc hca
        omega
      · have h := three_cycle_max c a b hc2 ha2 hb2 (by omega) hbc habc hca hcb
        omega
  refine ⟨heq.1, heq.2, fixed_power a ha ?_⟩
  simpa only [c, ← heq.1] using heq.2

/-- The divisor actually used by the recurrence; prime sums have divisor one. -/
def divisor (s : ℕ) : ℕ := if s.Prime then 1 else s.primeFactorsList.getLastD 1

def signature (a b n : ℕ) : ℕ := divisor (term a b n + term a b (n+1))

lemma divisor_mul (s : ℕ) (hs : 2 ≤ s) : reduceSum s * divisor s = s := by
  by_cases hp : s.Prime
  · simp [reduceSum, divisor, hp]
  have hne : s.primeFactorsList ≠ [] := by
    simpa [Nat.primeFactorsList_eq_nil] using (show s ≠ 0 ∧ s ≠ 1 by omega)
  have hd := Nat.dvd_of_mem_primeFactorsList (List.getLast_mem hne)
  simpa [reduceSum, divisor, hp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne] using
    Nat.div_mul_cancel hd

lemma factor_le_divisor (s : ℕ) (hs : 2 ≤ s) (hnp : ¬ s.Prime)
    (q : ℕ) (hq : q.Prime) (hd : q ∣ s) : q ≤ divisor s := by
  have hne : s.primeFactorsList ≠ [] := by
    simpa [Nat.primeFactorsList_eq_nil] using (show s ≠ 0 ∧ s ≠ 1 by omega)
  have hb := (Nat.primeFactorsList_sorted s).pairwise.rel_getLast
    ((Nat.mem_primeFactorsList (by omega : s ≠ 0)).mpr ⟨hq, hd⟩)
  simpa [divisor, hnp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne] using hb

lemma odd_divisor_three_power (s : ℕ) (hs : 2 ≤ s)
    (hodd : s % 2 = 1) (hdiv : divisor s = 3) :
    ∃ k : ℕ, reduceSum s = 3 ^ k := by
  have hnp : ¬ s.Prime := by intro hp; simp [divisor, hp] at hdiv
  have hpos := reduce_ge_two s hs
  refine ⟨(reduceSum s).primeFactorsList.length, ?_⟩
  apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
  intro q hq hd
  have hds : q ∣ s := hd.trans (reduce_dvd s hs)
  have hq3 : q ≤ 3 := by simpa [hdiv] using factor_le_divisor s hs hnp q hq hds
  have hq2 := hq.two_le
  have hne2 : q ≠ 2 := by
    intro hh
    have hm := Nat.mod_eq_zero_of_dvd (hh ▸ hds)
    omega
  omega

lemma signature_equation (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    term a b (n+2) * signature a b n = term a b n + term a b (n+1) := by
  exact divisor_mul _ (by have := positive a b ha hb n; have := positive a b ha hb (n+1); omega)

lemma powers_three_gap (c d : ℕ) (hc : ∃ i, c = 3 ^ i) (hd : ∃ j, d = 3 ^ j)
    (hcd : c < d) (hdc : d < 3*c) : False := by
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, rfl⟩ := hd
  have hij : i < j := by
    by_contra hn
    have hh : 3 ^ j ≤ 3 ^ i := by gcongr <;> omega
    omega
  have hh : 3 ^ (i+1) ≤ 3 ^ j := by gcongr <;> omega
  rw [pow_succ] at hh
  omega

def growthWord : ℕ → ℕ
  | 0 => 3
  | 1 => 7
  | 2 => 1
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | 6 => 1
  | 7 => 5
  | 8 => 1
  | 9 => 3
  | _ => 1

/-- The expanding nine-step word cannot be followed by another divisor-three
step. Congruence restrictions modulo thirty alone permit this word. The proof
uses the spacing between powers of three, which is lost in that abstraction. -/
theorem forbidden_growth_word (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hodd : (a+b) % 2 = 1) :
    ¬ (∀ n < 10, signature a b n = growthWord n) := by
  intro hsig
  have h_eq (n : ℕ) (hn : n < 10) :
      term a b (n+2) * growthWord n = term a b n + term a b (n+1) := by
    rw [← hsig n hn]
    exact signature_equation a b n ha hb
  have h₀ := h_eq 0 (by decide)
  have h₁ := h_eq 1 (by decide)
  have h₂ := h_eq 2 (by decide)
  have h₃ := h_eq 3 (by decide)
  have h₄ := h_eq 4 (by decide)
  have h₅ := h_eq 5 (by decide)
  have h₆ := h_eq 6 (by decide)
  have h₇ := h_eq 7 (by decide)
  have h₈ := h_eq 8 (by decide)
  have h₉ := h_eq 9 (by decide)
  norm_num only [growthWord, Nat.reduceAdd, mul_one] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have hbase₀ : term a b 0 = a := rfl
  have hbase₁ : term a b 1 = b := rfl
  have hlinear : 1575 * term a b 11 = 677*a + 1091*b := by omega
  have hbetween : term a b 2 < term a b 11 ∧ term a b 11 < 3 * term a b 2 := by
    constructor <;> omega
  have hc : ∃ i, term a b 2 = 3 ^ i := by
    apply odd_divisor_three_power (a+b) (by omega) hodd
    simpa only [signature, term, growthWord] using hsig 0 (by decide)
  have hpar9 := parity_mod_three a b ha hb 9
  have hpar10 := parity_mod_three a b ha hb 10
  change term a b 9 % 2 = a % 2 at hpar9
  change term a b 10 % 2 = b % 2 at hpar10
  have hsodd : (term a b 9 + term a b 10) % 2 = 1 := by
    rw [Nat.add_mod, hpar9, hpar10, ← Nat.add_mod]
    exact hodd
  have hd : ∃ j, term a b 11 = 3 ^ j := by
    change ∃ j, reduceSum (term a b 9 + term a b 10) = 3 ^ j
    apply odd_divisor_three_power (term a b 9 + term a b 10)
      (by have := positive a b ha hb 9; have := positive a b ha hb 10; omega) hsodd
    simpa only [signature, growthWord, Nat.reduceAdd] using hsig 9 (by decide)
  exact powers_three_gap _ _ hc hd hbetween.1 hbetween.2


lemma reduce_le (s : ℕ) : reduceSum s ≤ s := by
  unfold reduceSum
  split_ifs
  · exact le_rfl
  · exact Nat.div_le_self _ _

lemma sum_parity_multiple_three (a b n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hn : n % 3 = 0) :
    (term a b n + term a b (n+1)) % 2 = (a+b) % 2 := by
  have h₀ := parity_mod_three a b ha hb n
  have h₁ := parity_mod_three a b ha hb (n+1)
  have hn₁ : (n+1) % 3 = 1 := by omega
  rw [hn] at h₀
  rw [hn₁] at h₁
  change term a b n % 2 = a % 2 at h₀
  change term a b (n+1) % 2 = b % 2 at h₁
  rw [Nat.add_mod, h₀, h₁, ← Nat.add_mod]

lemma power_three_at_reset (a b n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hodd : (a+b) % 2 = 1) (hn : n % 3 = 0) (hdiv : signature a b n = 3) :
    ∃ k : ℕ, term a b (n+2) = 3 ^ k := by
  apply odd_divisor_three_power _
    (by have := positive a b ha hb n; have := positive a b ha hb (n+1); omega)
  · rw [sum_parity_multiple_three a b n ha hb hn]
    exact hodd
  · exact hdiv

/-- A family of nine-step returns to a power of three cannot increase that power.
All three intervening reductions in the same phase have divisors at least five;
the other four updates are unrestricted (and may all be prime additions). -/
theorem three_reset_nine_step_nonincrease (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hodd : (a+b) % 2 = 1)
    (hfirst : signature a b 0 = 3) (hlast : signature a b 9 = 3)
    (hd₁ : 5 ≤ signature a b 1) (hd₄ : 5 ≤ signature a b 4)
    (hd₇ : 5 ≤ signature a b 7) : term a b 11 ≤ term a b 2 := by
  have hbound (n : ℕ) : term a b (n+2) ≤ term a b n + term a b (n+1) := reduce_le _
  have hscaled (n : ℕ) (hn : 5 ≤ signature a b n) :
      5 * term a b (n+2) ≤ term a b n + term a b (n+1) := by
    have he := signature_equation a b n ha hb
    nlinarith
  have h₀ := signature_equation a b 0 ha hb
  have h₉ := signature_equation a b 9 ha hb
  rw [hfirst] at h₀
  rw [hlast] at h₉
  have h₁ := hscaled 1 hd₁
  have h₂ := hbound 2
  have h₃ := hbound 3
  have h₄ := hscaled 4 hd₄
  have h₅ := hbound 5
  have h₆ := hbound 6
  have h₇ := hscaled 7 hd₇
  have h₈ := hbound 8
  norm_num only [Nat.reduceAdd] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have hbase₀ : term a b 0 = a := rfl
  have hbase₁ : term a b 1 = b := rfl
  have hlinear : 1125 * term a b 11 ≤ 523*a + 937*b := by omega
  have hlt : term a b 11 < 3 * term a b 2 := by omega
  have hc : ∃ k, term a b 2 = 3 ^ k := power_three_at_reset a b 0 ha hb hodd (by decide) hfirst
  have hd : ∃ k, term a b 11 = 3 ^ k := power_three_at_reset a b 9 ha hb hodd (by decide) hlast
  by_contra hh
  exact powers_three_gap (term a b 2) (term a b 11) hc hd (by omega) hlt


lemma composite_half_bound (s : ℕ) (hs : 2 ≤ s) (hnp : ¬ s.Prime) :
    2 * reduceSum s ≤ s := by
  rcases (reduction s hs).resolve_left (fun h => hnp h.1) with ⟨_, p, hp, he, _⟩
  nlinarith [hp.two_le]

/-- Two divisor-three reductions in the same odd phase, three updates apart,
cannot increase their power-of-three output. No assumptions on the intervening
divisors or on coprimality are needed. -/
theorem three_reset_three_step_nonincrease (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hodd : (a+b) % 2 = 1)
    (hfirst : signature a b 0 = 3) (hlast : signature a b 3 = 3) :
    term a b 5 ≤ term a b 2 := by
  have hc := later_ge_two a b 0 ha hb
  change 2 ≤ term a b 2 at hc
  have hcodd : term a b 2 % 2 = 1 := by
    change reduceSum (a+b) % 2 = 1
    rw [reduce_parity _ (by omega)]
    exact hodd
  have h₀ := signature_equation a b 0 ha hb
  rw [hfirst] at h₀
  change term a b 2 * 3 = a+b at h₀
  have h₃ := signature_equation a b 3 ha hb
  rw [hlast] at h₃
  change term a b 5 * 3 = term a b 3 + term a b 4 at h₃
  have he := reduce_le (term a b 2 + term a b 3)
  change term a b 4 ≤ term a b 2 + term a b 3 at he
  have hlt : term a b 5 < 3 * term a b 2 := by
    by_cases hp : (b + term a b 2).Prime
    · have hd : term a b 3 = b + term a b 2 := by
        change reduceSum (b + term a b 2) = b + term a b 2
        simp [reduceSum, hp]
      have hdodd : term a b 3 % 2 = 1 := by
        rcases hp.eq_two_or_odd with hh | hh
        · omega
        · simpa only [hd] using hh
      have hn : ¬ (term a b 2 + term a b 3).Prime := by
        intro hprime
        rcases hprime.eq_two_or_odd with hh | hh
        · omega
        · rw [Nat.add_mod, hcodd, hdodd] at hh
          norm_num at hh
      have hhalf := composite_half_bound (term a b 2 + term a b 3) (by omega) hn
      change 2 * term a b 4 ≤ term a b 2 + term a b 3 at hhalf
      omega
    · have hhalf := composite_half_bound (b + term a b 2) (by omega) hp
      change 2 * term a b 3 ≤ b + term a b 2 at hhalf
      omega
  have hpc : ∃ k, term a b 2 = 3 ^ k := power_three_at_reset a b 0 ha hb hodd (by decide) hfirst
  have hpf : ∃ k, term a b 5 = 3 ^ k := power_three_at_reset a b 3 ha hb hodd (by decide) hlast
  by_contra hh
  exact powers_three_gap (term a b 2) (term a b 5) hpc hpf (by omega) hlt


lemma two_le_divisor_four (n : ℕ) (hn : 2 ≤ n) (hd : n ∣ 4) : n = 2 ∨ n = 4 := by
  have hu := Nat.le_of_dvd (by decide : 0 < 4) hd
  interval_cases n <;> norm_num at *

/-- Equality of the power-of-three reset forces its new neighbor to divide four.
The exceptional value four occurs only in the known small cycle. -/
theorem plateau_neighbors (b c d e : ℕ) (hb : 0 < b) (hc : 3 ≤ c)
    (hodd : c % 2 = 1) (hbound : b < 3*c)
    (hd : reduceSum (b+c) = d) (he : reduceSum (c+d) = e)
    (hsum : d+e = 3*c) (hcop : e.Coprime c) :
    (c = 3 ∧ b = 2 ∧ e = 4) ∨ (b+2 = 2*c ∧ e = 2) := by
  have hd2 : 2 ≤ d := hd ▸ reduce_ge_two (b+c) (by omega)
  have he2 : 2 ≤ e := he ▸ reduce_ge_two (c+d) (by omega)
  have hediv : e ∣ c+d := by simpa only [he] using reduce_dvd (c+d) (by omega)
  have hefour : e ∣ 4 := by
    have hh := dvd_add hediv (dvd_refl e)
    have hsum' : c+d+e = 4*c := by omega
    rw [hsum'] at hh
    exact hcop.dvd_of_dvd_mul_right hh
  rcases two_le_divisor_four e he2 hefour with heq | heq
  · right
    have hp : (b+c).Prime := by
      by_contra hh
      have hhalf := composite_half_bound (b+c) (by omega) hh
      rw [hd] at hhalf
      omega
    have hd' : d = b+c := by simpa [reduceSum, hp] using hd.symm
    exact ⟨by omega, heq⟩
  · left
    have hdodd : d % 2 = 1 := by omega
    have hnp : ¬ (c+d).Prime := by
      intro hp
      rcases hp.eq_two_or_odd with hh | hh
      · omega
      · rw [Nat.add_mod, hodd, hdodd] at hh
        norm_num at hh
    obtain ⟨_, p, hp, hprod, _⟩ :=
      (reduction (c+d) (by omega)).resolve_left (fun h => hnp h.1)
    rw [he, heq] at hprod
    have hpc : p+1=c := by omega
    have hp2 : p=2 := by rcases hp.eq_two_or_odd with hh | hh <;> omega
    have hc3 : c=3 := by omega
    have hd5 : d=5 := by omega
    have hb2 : b=2 := by
      rcases reduction (b+c) (by omega) with ⟨hp', hsum'⟩ | ⟨_, q, hq, hprod', hmax⟩
      · rw [hd] at hsum'
        omega
      · have hdiv : 5 ∣ b+c := by simpa only [hd, hd5] using reduce_dvd (b+c) (by omega)
        have hq5 : 5 ≤ q := hmax 5 (by norm_num) hdiv
        rw [hd, hd5] at hprod'
        nlinarith
    exact ⟨hc3, hb2, heq⟩


lemma return_window_bound (b c d e f : ℕ) (hb : 0 < b) (hc : 3 ≤ c)
    (hodd : c % 2 = 1) (hbound : b < 3*c)
    (hd : reduceSum (b+c) = d) (he : reduceSum (c+d) = e)
    (hsum : d+e = 3*f) : f < 3*c := by
  have hd2 : 2 ≤ d := hd ▸ reduce_ge_two (b+c) (by omega)
  have heb : e ≤ c+d := by simpa only [he] using reduce_le (c+d)
  by_cases hp : (b+c).Prime
  · have hd' : d=b+c := by simpa [reduceSum, hp] using hd.symm
    have hdodd : d % 2 = 1 := by rcases hp.eq_two_or_odd with hh | hh <;> omega
    have hn : ¬ (c+d).Prime := by
      intro hprime
      rcases hprime.eq_two_or_odd with hh | hh
      · omega
      · rw [Nat.add_mod, hodd, hdodd] at hh
        norm_num at hh
    have hh := composite_half_bound (c+d) (by omega) hn
    rw [he] at hh
    omega
  · have hh := composite_half_bound (b+c) (by omega) hp
    rw [hd] at hh
    omega

/-- The new neighbor is constrained by the ratio between the old and new reset
values, not just by their numerical sizes. -/
theorem neighbor_divides_scale (c d e f t : ℕ) (hscale : c=t*f)
    (he : reduceSum (c+d) = e) (hs : 2 ≤ c+d)
    (hsum : d+e=3*f) (hcop : e.Coprime f) : e ∣ t+3 := by
  have hediv : e ∣ c+d := by simpa only [he] using reduce_dvd (c+d) hs
  have hh := dvd_add hediv (dvd_refl e)
  have heq : c+d+e = (t+3)*f := by nlinarith
  rw [heq] at hh
  exact hcop.dvd_of_dvd_mul_right hh

/-- A primitive odd divisor-three return cannot drop by exactly a factor three. -/
theorem no_triple_drop (c d e f : ℕ) (_hf : 3 ≤ f) (hfodd : f % 2 = 1)
    (hf3 : 3 ∣ f) (hscale : c=3*f) (he : reduceSum (c+d)=e)
    (hsum : d+e=3*f) (hcop : e.Coprime f) : False := by
  have he2 : 2 ≤ e := he ▸ reduce_ge_two (c+d) (by omega)
  have he6 : e ∣ 6 := by
    simpa using neighbor_divides_scale c d e f 3 hscale he (by omega) hsum hcop
  have hec3 : e.Coprime 3 := Nat.Coprime.of_dvd_right hf3 hcop
  have hediv2 : e ∣ 2 := hec3.dvd_of_dvd_mul_right he6
  have heq : e=2 := by have := Nat.le_of_dvd (by decide : 0 < 2) hediv2; omega
  have hdodd : d % 2 = 1 := by omega
  have hcodd : c % 2 = 1 := by omega
  have hn : ¬ (c+d).Prime := by
    intro hp
    rcases hp.eq_two_or_odd with hh | hh
    · omega
    · rw [Nat.add_mod, hcodd, hdodd] at hh
      norm_num at hh
  obtain ⟨_, p, hp, hprod, _⟩ :=
    (reduction (c+d) (by omega)).resolve_left (fun h => hn h.1)
  rw [he, heq] at hprod
  have hpf : p+1=3*f := by omega
  rcases hp.eq_two_or_odd with hh | hh <;> omega

lemma power_three_odd (k : ℕ) : 3 ^ k % 2 = 1 := by simp [Nat.pow_mod]

lemma power_three_ge_three (k : ℕ) (hk : 0 < k) : 3 ≤ 3 ^ k := by
  calc
    3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ k := by gcongr <;> omega

lemma power_three_dvd (k : ℕ) (hk : 0 < k) : 3 ∣ 3 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [pow_succ]
  exact dvd_mul_left _ _

/-- State for the induced map: neighbor b and exponent k of the odd reset 3^k. -/
def ResetState (b k : ℕ) : Prop :=
  0 < b ∧ 0 < k ∧ b < 3 * 3 ^ k ∧ b.Coprime (3 ^ k)

def resetRank (b k : ℕ) : ℕ := k + if b = 2 then 0 else 1


/-- The induced return map has a strict two-state rank decrease, except at the
known cycle state (neighbor, exponent)=(2,1). A strict power decrease skips at
least one exponent; a plateau changes the neighbor to two. -/
theorem return_step_rank (b k : ℕ) (hstate : ResetState b k)
    (hreturn : signature b (3 ^ k) 2 = 3) :
    ∃ l : ℕ, ResetState (term b (3 ^ k) 3) l ∧
      term b (3 ^ k) 4 = 3 ^ l ∧
      (resetRank (term b (3 ^ k) 3) l < resetRank b k ∨ (b=2 ∧ k=1)) := by
  rcases hstate with ⟨hb, hk, hbound, hcop⟩
  let c := 3 ^ k
  let d := term b c 2
  let e := term b c 3
  let f := term b c 4
  have hc : 3 ≤ c := power_three_ge_three k hk
  have hcodd : c % 2 = 1 := power_three_odd k
  have hd : reduceSum (b+c) = d := rfl
  have he : reduceSum (c+d) = e := rfl
  have hd2 : 2 ≤ d := later_ge_two b c 0 hb (by omega)
  have he2 : 2 ≤ e := later_ge_two b c 1 hb (by omega)
  have hf2 : 2 ≤ f := later_ge_two b c 2 hb (by omega)
  have hecop : e.Coprime f := coprime_terms b c hb (by omega) hcop 3
  have hsum : d+e=3*f := by
    have hh := signature_equation b c 2 hb (by omega)
    change f * signature b (3 ^ k) 2 = d+e at hh
    rw [hreturn] at hh
    omega
  have hfodd : f % 2 = 1 := by
    have hh := parity_period_three b c hb (by omega) 1
    change f % 2 = c % 2 at hh
    omega
  have hsodd : (d+e) % 2 = 1 := by
    have hh := parity_step b c 2 hb (by omega)
    change f % 2 = (d+e) % 2 at hh
    omega
  obtain ⟨l, hfl⟩ : ∃ l, f=3^l := by
    apply odd_divisor_three_power (d+e) (by omega) hsodd
    exact hreturn
  have hl : 0 < l := by
    by_contra hh
    have hl0 : l=0 := by omega
    simp only [hl0, pow_zero] at hfl
    omega
  have hnew : ResetState e l := by
    refine ⟨by omega, hl, ?_, ?_⟩
    · rw [← hfl]
      omega
    · simpa only [hfl] using hecop
  have hfc : f ≤ c := by
    have hh := return_window_bound b c d e f hb hc hcodd hbound hd he hsum
    by_contra hn
    exact powers_three_gap c f ⟨k, rfl⟩ ⟨l, hfl⟩ (by omega) hh
  refine ⟨l, hnew, hfl, ?_⟩
  by_cases heq : f=c
  · have hecopc : e.Coprime c := by simpa only [heq] using hecop
    have hsumc : d+e=3*c := by omega
    rcases plateau_neighbors b c d e hb hc hcodd hbound hd he hsumc hecopc with hh | hh
    · right
      refine ⟨hh.2.1, ?_⟩
      apply Nat.pow_right_injective (by decide : 2 ≤ 3)
      simpa only [pow_one] using hh.1
    · left
      have hlk : l=k := Nat.pow_right_injective (by decide : 2 ≤ 3) (hfl.symm.trans heq)
      have hbne : b≠2 := by omega
      change resetRank e l < resetRank b k
      simp [resetRank, hh.2, hbne, hlk]
  · left
    have hlt : f<c := by omega
    have hlk : l<k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
      (by simpa only [← hfl] using hlt)
    have hgap : l+2 ≤ k := by
      by_contra hn
      have heqk : k=l+1 := by omega
      have hscale : c=3*f := by
        dsimp [c]
        rw [heqk, pow_succ, ← hfl]
        omega
      exact no_triple_drop c d e f (by omega) hfodd
        (by rw [hfl]; exact power_three_dvd l hl) hscale he hsum hecop
    change resetRank e l < resetRank b k
    unfold resetRank
    split_ifs <;> omega


lemma shift (a b i n : ℕ) :
    term (term a b i) (term a b (i+1)) n = term a b (i+n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_ + _) = reduceSum (_ + _)
    rw [h₀, h₁]
    simp [Nat.add_assoc]

lemma signature_shift (a b i n : ℕ) :
    signature (term a b i) (term a b (i+1)) n = signature a b (i+n) := by
  unfold signature
  rw [shift, shift]
  simp only [Nat.add_assoc]

def RegularReturns (b k : ℕ) : Prop :=
  ∀ n : ℕ, signature b (3 ^ k) (3*n+2) = 3

private lemma regular_reach_aux (N : ℕ) :
    ∀ b k, resetRank b k ≤ N → ResetState b k → RegularReturns b k →
      ∃ n, n ≤ N ∧ term b (3^k) (3*n) = 2 ∧ term b (3^k) (3*n+1) = 3 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro b k hN hstate hregular
    obtain ⟨l, hnew, hf, hdrop | hcycle⟩ := return_step_rank b k hstate (hregular 0)
    · let e := term b (3^k) 3
      have hregnew : RegularReturns e l := by
        intro n
        rw [← hf]
        change signature (term b (3^k) 3) (term b (3^k) (3+1)) (3*n+2) = 3
        rw [signature_shift]
        have hi : 3+(3*n+2) = 3*(n+1)+2 := by omega
        rw [hi]
        exact hregular (n+1)
      have hlt : resetRank e l < N := lt_of_lt_of_le hdrop hN
      obtain ⟨m, hm, hz, ho⟩ := ih (resetRank e l) hlt e l le_rfl hnew hregnew
      have hz' : term b (3^k) (3+3*m) = 2 := by
        rw [← shift b (3^k) 3 (3*m)]
        simpa only [hf] using hz
      have ho' : term b (3^k) (3+(3*m+1)) = 3 := by
        rw [← shift b (3^k) 3 (3*m+1)]
        simpa only [hf] using ho
      refine ⟨m+1, by omega, ?_, ?_⟩
      · have hidx : 3*(m+1) = 3+3*m := by omega
        rw [hidx]
        exact hz'
      · have hidx : 3*(m+1)+1 = 3+(3*m+1) := by omega
        rw [hidx]
        exact ho'
    · refine ⟨0, by omega, ?_, ?_⟩ <;> simp [hcycle.1, hcycle.2, term]

/-- Persistent three-update divisor-three returns force entry into the known
six-cycle in at most k+[b≠2] return updates, for arbitrary initial exponent k. -/
theorem regular_returns_reach_cycle (b k : ℕ) (hstate : ResetState b k)
    (hregular : RegularReturns b k) :
    ∃ n, n ≤ resetRank b k ∧
      term b (3^k) (3*n) = 2 ∧ term b (3^k) (3*n+1) = 3 :=
  regular_reach_aux (resetRank b k) b k le_rfl hstate hregular

lemma known_cycle_pair : term 2 3 6 = 2 ∧ term 2 3 7 = 3 := by decide +kernel

lemma known_cycle_period (n : ℕ) : term 2 3 (n+6) = term 2 3 n := by
  have hh := shift 2 3 6 n
  rw [known_cycle_pair.1, known_cycle_pair.2] at hh
  simpa only [Nat.add_comm] using hh.symm

/-- A complete eventual-periodicity theorem for the explicitly constrained
regular-return family. It is not the unrestricted OEIS conjecture. -/
theorem regular_returns_periodic (b k : ℕ) (hstate : ResetState b k)
    (hregular : RegularReturns b k) :
    ∃ start, start ≤ 3 * resetRank b k ∧
      ∀ n ≥ start, term b (3^k) (n+6) = term b (3^k) n := by
  obtain ⟨i, hi, hz, ho⟩ := regular_returns_reach_cycle b k hstate hregular
  refine ⟨3*i, by omega, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n=3*i+m := ⟨n-3*i, by omega⟩
  rw [Nat.add_assoc]
  rw [← shift b (3^k) (3*i) (m+6), ← shift b (3^k) (3*i) m]
  rw [hz, ho]
  exact known_cycle_period m

#print axioms regular_returns_reach_cycle
#print axioms regular_returns_periodic
end A117339Regular
