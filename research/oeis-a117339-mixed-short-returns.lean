import Mathlib

/-! Integration of independently reviewed short-return components.
Largest-prime-factor recurrence only. All component definitions are unchanged. -/


/-!
# Induced return map for odd divisor-three resets

Source: https://oeis.org/A117339 . The definitions below are copied exactly from
`statements/oeis-a117339.lean`, in a separate namespace to avoid importing the
open conjecture. The reduction-factor lemma follows the checked argument of
@ehsanmok and @vailKAKO in the R1 entry proof and entry-bound research file.
The largest-prime-factor recurrence is different from Conway's smallest-factor
recurrence studied by Guy, Khovanova and Salazar, arXiv:1207.5099.
-/

namespace A117339Return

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

#print axioms plateau_neighbors
#print axioms neighbor_divides_scale
#print axioms no_triple_drop
#print axioms return_step_rank
end A117339Return


set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace A117339Small

def reduceSum (sum : ℕ) : ℕ :=
  if sum.Prime then sum else sum / (sum.primeFactorsList.getLastD 1)

def term (first second : ℕ) : ℕ → ℕ
  | 0 => first
  | 1 => second
  | n + 2 => reduceSum (term first second n + term first second (n + 1))

def pairOrbit (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,b)
  | n+1 => let p := pairOrbit a b n; (p.2, reduceSum (p.1+p.2))

lemma pairOrbit_term (a b n : ℕ) :
    pairOrbit a b n = (term a b n, term a b (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairOrbit, ih, term]

lemma shift (a b i n : ℕ) :
    term (term a b i) (term a b (i+1)) n = term a b (i+n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_ + _) = reduceSum (_ + _)
    rw [h₀, h₁]
    simp [Nat.add_assoc]

def Known (p : ℕ × ℕ) : Prop := p=(2,3) ∨ p=(2,5)
instance (p : ℕ × ℕ) : Decidable (Known p) := inferInstanceAs (Decidable (_ ∨ _))

def witness3 (b : ℕ) : ℕ := [0,2,0,0,3,11,0,2,24].getD b 0

def witness9 (b : ℕ) : ℕ :=
  [0,29,6,0,3,29,0,8,6,0,18,11,0,29,6,0,6,29,0,11,6,0,27,14,0,29,6].getD b 0

lemma table3 : ∀ b : Fin 9, b.val%3≠0 →
    witness3 b.val ≤ 29 ∧ Known (pairOrbit b.val 3 (witness3 b.val)) := by
  decide +kernel

lemma table9 : ∀ b : Fin 27, b.val%3≠0 →
    witness9 b.val ≤ 29 ∧ Known (pairOrbit b.val 9 (witness9 b.val)) := by
  decide +kernel

/-- Every primitive reset state with power-of-three coordinate at most nine
reaches one of the two known six-cycles within twenty-nine updates. -/
theorem small_reset_reaches_cycle (b c : ℕ) (hc : c=3 ∨ c=9)
    (hbound : b < 3*c) (hcop : b.Coprime c) :
    ∃ n ≤ 29, Known (term b c n, term b c (n+1)) := by
  have hcdiv : 3 ∣ c := by rcases hc with rfl | rfl <;> norm_num
  have hb3 : b%3≠0 := by
    have hcop3 : b.Coprime 3 := hcop.of_dvd_right hcdiv
    exact mt Nat.dvd_of_mod_eq_zero ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp hcop3.symm)
  rcases hc with rfl | rfl
  · obtain ⟨hn, hh⟩ := table3 ⟨b, by omega⟩ hb3
    refine ⟨witness3 b, hn, ?_⟩
    simpa only [pairOrbit_term] using hh
  · obtain ⟨hn, hh⟩ := table9 ⟨b, by omega⟩ hb3
    refine ⟨witness9 b, hn, ?_⟩
    simpa only [pairOrbit_term] using hh

lemma cycle3 : pairOrbit 2 3 6 = (2,3) := by decide +kernel
lemma cycle5 : pairOrbit 2 5 6 = (2,5) := by decide +kernel

lemma known_periodic (a b : ℕ) (hknown : Known (a,b)) (n : ℕ) :
    term a b (n+6)=term a b n := by
  have hp : (term a b 6,term a b 7)=(a,b) := by
    rcases hknown with hp | hp
    · have he : a=2 ∧ b=3 := Prod.mk.inj hp
      simpa only [he.1,he.2,pairOrbit_term] using cycle3
    · have he : a=2 ∧ b=5 := Prod.mk.inj hp
      simpa only [he.1,he.2,pairOrbit_term] using cycle5
  have hh := shift a b 6 n
  rw [Prod.mk.inj hp |>.1, Prod.mk.inj hp |>.2] at hh
  simpa only [Nat.add_comm] using hh.symm

/-- The small primitive reset basin has an unconditional uniform period-six
entry bound, including the exceptional thirteen-update increase from three
to nine. This is a finite base case, not a global return descent theorem. -/
theorem small_reset_periodic (b c : ℕ) (hc : c=3 ∨ c=9)
    (hbound : b < 3*c) (hcop : b.Coprime c) :
    ∃ start ≤ 29, ∀ n ≥ start, term b c (n+6)=term b c n := by
  obtain ⟨i, hi, hknown⟩ := small_reset_reaches_cycle b c hc hbound hcop
  refine ⟨i, hi, ?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=i+m := ⟨n-i, by omega⟩
  rw [Nat.add_assoc]
  rw [← shift b c i (m+6), ← shift b c i m]
  exact known_periodic _ _ hknown m

#print axioms small_reset_reaches_cycle
#print axioms small_reset_periodic
end A117339Small


/-!
# Four-update primitive odd divisor-three first returns

Source: https://oeis.org/A117339 . The definitions `reduceSum` and `term`
are copied exactly from `statements/oeis-a117339.lean`, as preserved in
../ReturnMap.lean. We import only Mathlib, not the open conjecture.
The reduction-factor foundation follows the checked work of @ehsanmok and
@vailKAKO; parity, coprimality, and prime-power spacing are copied from the
parent's ReturnMap.lean. Parent audit: ../RESEARCH.txt and
/Users/kako/mathplaying/open-math-agents/.oma/briefs/oeis-a117339-parent-audit.txt.
This is the LARGEST-prime-factor recurrence, different from Conway's
smallest-factor recurrence studied by Guy, Khovanova and Salazar,
arXiv:1207.5099. No novelty or full-periodicity claim is made.
-/

namespace A117339Gap4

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


lemma reduce_le (s : ℕ) : reduceSum s ≤ s := by
  unfold reduceSum
  split_ifs
  · exact le_rfl
  · exact Nat.div_le_self _ _


lemma composite_half_bound (s : ℕ) (hs : 2 ≤ s) (hnp : ¬ s.Prime) :
    2 * reduceSum s ≤ s := by
  rcases (reduction s hs).resolve_left (fun h => hnp h.1) with ⟨_, p, hp, he, _⟩
  nlinarith [hp.two_le]


lemma power_three_odd (k : ℕ) : 3 ^ k % 2 = 1 := by simp [Nat.pow_mod]

lemma power_three_ge_three (k : ℕ) (hk : 0 < k) : 3 ≤ 3 ^ k := by
  calc
    3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ k := by gcongr <;> omega

lemma power_three_dvd (k : ℕ) (hk : 0 < k) : 3 ∣ 3 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [pow_succ]
  exact dvd_mul_left _ _


lemma divisor_prime (s : ℕ) (hs : 2 ≤ s) (hnp : ¬ s.Prime) :
    (divisor s).Prime := by
  have hne : s.primeFactorsList ≠ [] := by
    simpa [Nat.primeFactorsList_eq_nil] using (show s ≠ 0 ∧ s ≠ 1 by omega)
  simpa [divisor, hnp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne] using
    Nat.prime_of_mem_primeFactorsList (List.getLast_mem hne)

lemma four_update_parities (b c d e g f : ℕ) (hb : 0 < b) (hc : 3 ≤ c)
    (hcodd : c % 2 = 1)
    (hd : reduceSum (b+c) = d) (he : reduceSum (c+d) = e)
    (hg : reduceSum (d+e) = g) (hf : reduceSum (e+g) = f)
    (hfodd : f % 2 = 1) :
    b % 2 = 0 ∧ d % 2 = 1 ∧ e % 2 = 0 ∧ g % 2 = 1 := by
  have hd2 : 2 ≤ d := hd ▸ reduce_ge_two (b+c) (by omega)
  have he2 : 2 ≤ e := he ▸ reduce_ge_two (c+d) (by omega)
  have hg2 : 2 ≤ g := hg ▸ reduce_ge_two (d+e) (by omega)
  have hp₀ := reduce_parity (b+c) (by omega)
  have hp₁ := reduce_parity (c+d) (by omega)
  have hp₂ := reduce_parity (d+e) (by omega)
  have hp₃ := reduce_parity (e+g) (by omega)
  rw [hd, Nat.add_mod] at hp₀
  rw [he, Nat.add_mod] at hp₁
  rw [hg, Nat.add_mod] at hp₂
  rw [hf, Nat.add_mod] at hp₃
  omega

lemma four_middle_coprime (b c d e : ℕ) (hb : 0 < b) (hc : 3 ≤ c)
    (hcop : b.Coprime c)
    (hd : reduceSum (b+c) = d) (he : reduceSum (c+d) = e) : c.Coprime e := by
  have hcd : c.Coprime d := by simpa only [hd] using coprime_step b c hb (by omega) hcop
  apply Nat.Coprime.of_dvd_right (show e ∣ c+d by
    simpa only [he] using reduce_dvd (c+d) (by omega))
  exact Nat.coprime_self_add_right.mpr hcd

lemma coprime_three_not_dvd (c e : ℕ) (hc3 : 3 ∣ c) (hcop : c.Coprime e) :
    ¬ 3 ∣ e := by
  intro he3
  have hh : 3 ∣ Nat.gcd c e := Nat.dvd_gcd hc3 he3
  have heq : Nat.gcd c e = 1 := hcop
  rw [heq] at hh
  norm_num at hh

/-- The arithmetic bound only needs to exclude the odd divisor-three output at
update index two. The full first-return condition implies this exclusion. -/
theorem four_update_window_bound (b c d e g f : ℕ)
    (hb : 0 < b) (hc : 3 ≤ c) (hcodd : c % 2 = 1) (hc3 : 3 ∣ c)
    (hbound : b < 3*c) (hcop : b.Coprime c)
    (hd : reduceSum (b+c) = d) (he : reduceSum (c+d) = e)
    (hg : reduceSum (d+e) = g) (hf : reduceSum (e+g) = f)
    (hlast : divisor (e+g) = 3) (hfodd : f % 2 = 1)
    (hno₂ : divisor (d+e) ≠ 3) : f < 3*c := by
  have hd2 : 2 ≤ d := hd ▸ reduce_ge_two (b+c) (by omega)
  have he2 : 2 ≤ e := he ▸ reduce_ge_two (c+d) (by omega)
  have hg2 : 2 ≤ g := hg ▸ reduce_ge_two (d+e) (by omega)
  obtain ⟨hbpar, hdpar, hepar, hgpar⟩ :=
    four_update_parities b c d e g f hb hc hcodd hd he hg hf hfodd
  have hdb : d ≤ b+c := by simpa only [hd] using reduce_le (b+c)
  have hsum : e+g = 3*f := by
    have hh := divisor_mul (e+g) (by omega)
    rw [hf, hlast] at hh
    omega
  have hnotq : ¬ (c+d).Prime := by
    intro hp
    rcases hp.eq_two_or_odd with hh | hh
    · omega
    · rw [Nat.add_mod, hcodd, hdpar] at hh
      norm_num at hh
  have hehalf : 2*e ≤ c+d := by
    simpa only [he] using composite_half_bound (c+d) (by omega) hnotq
  by_cases hpg : (d+e).Prime
  · have hgeq : g = d+e := by simpa [reduceSum, hpg] using hg.symm
    have hq := divisor_prime (c+d) (by omega) hnotq
    have hqe : e * divisor (c+d) = c+d := by
      simpa only [he] using divisor_mul (c+d) (by omega)
    have he3 : ¬ 3 ∣ e := coprime_three_not_dvd c e hc3
      (four_middle_coprime b c d e hb hc hcop hd he)
    have hlinear : (divisor (c+d)+2)*e = c+3*f := by nlinarith
    have hqdiv : 3 ∣ divisor (c+d)+2 := by
      have hmul : 3 ∣ (divisor (c+d)+2)*e := by
        rw [hlinear]
        exact dvd_add hc3 (dvd_mul_right 3 f)
      exact ((by norm_num : Nat.Prime 3).dvd_mul.mp hmul).resolve_right he3
    have hqmod := Nat.mod_eq_zero_of_dvd hqdiv
    have hq7 : 7 ≤ divisor (c+d) := by
      have hq2 := hq.two_le
      rcases hq.eq_two_or_odd with hh | hh <;> omega
    have hscaled : 7*e ≤ c+d := by nlinarith
    omega
  · have hr := divisor_prime (d+e) (by omega) hpg
    have hre : g * divisor (d+e) = d+e := by
      simpa only [hg] using divisor_mul (d+e) (by omega)
    have hr2 : divisor (d+e) ≠ 2 := by
      intro hh
      rw [hh] at hre
      omega
    have hr5 : 5 ≤ divisor (d+e) := by
      have hh := hr.two_le
      rcases hr.eq_two_or_odd with hh | hh <;> omega
    have hscaled : 5*g ≤ d+e := by nlinarith
    omega

/-- Every earlier odd divisor-three output is excluded; indices 0,1,2 are the
three updates before the return at index 3. -/
def FirstReturn4 (b c : ℕ) : Prop :=
  signature b c 3 = 3 ∧ term b c 5 % 2 = 1 ∧
    ∀ i < 3, ¬ (signature b c i = 3 ∧ term b c (i+2) % 2 = 1)

def ResetState (b k : ℕ) : Prop :=
  0 < b ∧ 0 < k ∧ b < 3 * 3 ^ k ∧ b.Coprime (3 ^ k)

/-- Arbitrary-exponent nonincrease and the even-to-odd neighbor parity flip.
Only the previous odd output at update index two needs explicit exclusion. -/
theorem four_return_nonincrease_and_parity (b k : ℕ) (hstate : ResetState b k)
    (hlast : signature b (3^k) 3 = 3)
    (hfodd : term b (3^k) 5 % 2 = 1)
    (hno₂ : signature b (3^k) 2 ≠ 3) :
    term b (3^k) 5 ≤ 3^k ∧ b % 2 = 0 ∧ term b (3^k) 4 % 2 = 1 := by
  rcases hstate with ⟨hb, hk, hbound, hcop⟩
  let c := 3^k
  let d := term b c 2
  let e := term b c 3
  let g := term b c 4
  let f := term b c 5
  have hc : 3 ≤ c := power_three_ge_three k hk
  have hcodd : c % 2 = 1 := power_three_odd k
  have hc3 : 3 ∣ c := power_three_dvd k hk
  have hd : reduceSum (b+c) = d := rfl
  have he : reduceSum (c+d) = e := rfl
  have hg : reduceSum (d+e) = g := rfl
  have hf : reduceSum (e+g) = f := rfl
  have hpar := four_update_parities b c d e g f hb hc hcodd hd he hg hf hfodd
  have hlt : f < 3*c := four_update_window_bound b c d e g f hb hc hcodd hc3
    hbound hcop hd he hg hf hlast hfodd hno₂
  have he2 : 2 ≤ e := later_ge_two b c 1 hb (by omega)
  have hg2 : 2 ≤ g := later_ge_two b c 2 hb (by omega)
  have hsodd : (e+g) % 2 = 1 := by
    have hh := reduce_parity (e+g) (by omega)
    rw [hf] at hh
    omega
  have hfpow : ∃ l, f = 3^l := odd_divisor_three_power (e+g) (by omega) hsodd hlast
  refine ⟨?_, hpar.1, hpar.2.2.2⟩
  change f ≤ c
  by_contra hn
  exact powers_three_gap c f ⟨k, rfl⟩ hfpow (by omega) hlt

theorem first_return_four_nonincrease_and_parity (b k : ℕ)
    (hstate : ResetState b k) (hfirst : FirstReturn4 b (3^k)) :
    term b (3^k) 5 ≤ 3^k ∧ b % 2 = 0 ∧ term b (3^k) 4 % 2 = 1 := by
  have hc := power_three_ge_three k hstate.2.1
  have hpar := four_update_parities b (3^k) (term b (3^k) 2) (term b (3^k) 3)
    (term b (3^k) 4) (term b (3^k) 5) hstate.1 hc (power_three_odd k)
    rfl rfl rfl rfl hfirst.2.1
  apply four_return_nonincrease_and_parity b k hstate hfirst.1 hfirst.2.1
  intro hh
  exact hfirst.2.2 2 (by omega) ⟨hh, hpar.2.2.2⟩

/-- For primitive reset states, excluding update index two is exactly the
first-return condition once the fourth output is an odd divisor-three output. -/
theorem first_return_four_iff (b k : ℕ) (hstate : ResetState b k) :
    FirstReturn4 b (3^k) ↔
      signature b (3^k) 3 = 3 ∧ term b (3^k) 5 % 2 = 1 ∧
        signature b (3^k) 2 ≠ 3 := by
  have hb := hstate.1
  have hk := hstate.2.1
  have hc := power_three_ge_three k hk
  have hc3 := power_three_dvd k hk
  constructor
  · intro hh
    refine ⟨hh.1, hh.2.1, ?_⟩
    have hpar := (first_return_four_nonincrease_and_parity b k hstate hh).2.2
    intro hsig
    exact hh.2.2 2 (by omega) ⟨hsig, hpar⟩
  · rintro ⟨hlast, hfodd, hno₂⟩
    refine ⟨hlast, hfodd, ?_⟩
    have hpar := four_update_parities b (3^k) (term b (3^k) 2) (term b (3^k) 3)
      (term b (3^k) 4) (term b (3^k) 5) hb hc (power_three_odd k)
      rfl rfl rfl rfl hfodd
    intro i hi hh
    interval_cases i
    · have hsum3 : 3 ∣ b+3^k := by
        have heq := signature_equation b (3^k) 0 hb (by omega)
        rw [hh.1] at heq
        change term b (3^k) 2 * 3 = b+3^k at heq
        exact ⟨term b (3^k) 2, by omega⟩
      have hcop : (3^k).Coprime (b+3^k) :=
        Nat.coprime_add_self_right.mpr hstate.2.2.2.symm
      exact coprime_three_not_dvd (3^k) (b+3^k) hc3 hcop hsum3
    · have hepar := hpar.2.2.1
      have hhodd : term b (3^k) 3 % 2 = 1 := hh.2
      omega
    · exact hno₂ hh.1

/-- The state remains primitive and the exponent does not increase. -/
theorem four_return_state (b k : ℕ) (hstate : ResetState b k)
    (hfirst : FirstReturn4 b (3^k)) :
    ∃ l, ResetState (term b (3^k) 4) l ∧ term b (3^k) 5 = 3^l ∧
      l ≤ k ∧ b % 2 = 0 ∧ term b (3^k) 4 % 2 = 1 := by
  have hb := hstate.1
  have hc := power_three_ge_three k hstate.2.1
  have hbasic := first_return_four_nonincrease_and_parity b k hstate hfirst
  have he2 := later_ge_two b (3^k) 1 hb (by omega)
  have hg2 := later_ge_two b (3^k) 2 hb (by omega)
  have hf2 := later_ge_two b (3^k) 3 hb (by omega)
  norm_num only [Nat.reduceAdd] at he2 hg2 hf2
  have hsum : term b (3^k) 3 + term b (3^k) 4 = 3 * term b (3^k) 5 := by
    have hh := signature_equation b (3^k) 3 hb (by omega)
    rw [hfirst.1] at hh
    norm_num only [Nat.reduceAdd] at hh
    omega
  have hsodd : (term b (3^k) 3 + term b (3^k) 4) % 2 = 1 := by
    have hh := parity_step b (3^k) 3 hb (by omega)
    have hfodd := hfirst.2.1
    norm_num only [Nat.reduceAdd] at hh
    omega
  obtain ⟨l, hl⟩ : ∃ l, term b (3^k) 5 = 3^l :=
    odd_divisor_three_power (term b (3^k) 3 + term b (3^k) 4)
      (by omega) hsodd hfirst.1
  have hlpos : 0 < l := by
    by_contra hn
    have hl0 : l=0 := by omega
    simp only [hl0, pow_zero] at hl
    omega
  have hlk : l ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    simpa only [← hl] using hbasic.1
  refine ⟨l, ⟨by omega, hlpos, ?_, ?_⟩, hl, hlk, hbasic.2⟩
  · rw [← hl]
    omega
  · have hcop := coprime_terms b (3^k) hb (by omega) hstate.2.2.2 4
    simpa only [hl] using hcop

/-- This component is supplied for the parent's mixed-short-return potential.
The theorem concerns only the four-update returns specified above. -/
def shortReturnPotential (b k : ℕ) : ℕ :=
  3*k + 2*(if b % 2 = 0 then 1 else 0) + (if b ≠ 2 then 1 else 0)

theorem four_return_potential_decrease (b k : ℕ) (hstate : ResetState b k)
    (hfirst : FirstReturn4 b (3^k)) :
    ∃ l, ResetState (term b (3^k) 4) l ∧ term b (3^k) 5 = 3^l ∧
      shortReturnPotential (term b (3^k) 4) l < shortReturnPotential b k := by
  obtain ⟨l, hnew, heq, hlk, hbpar, hgpar⟩ := four_return_state b k hstate hfirst
  refine ⟨l, hnew, heq, ?_⟩
  have hgne : term b (3^k) 4 ≠ 2 := by omega
  have hleft : shortReturnPotential (term b (3^k) 4) l = 3*l+1 := by
    simp [shortReturnPotential, hgpar, hgne]
  rw [hleft]
  unfold shortReturnPotential
  rw [if_pos hbpar]
  split_ifs <;> omega

#print axioms four_update_window_bound
#print axioms four_return_nonincrease_and_parity
#print axioms first_return_four_nonincrease_and_parity
#print axioms first_return_four_iff
#print axioms four_return_state
#print axioms four_return_potential_decrease

end A117339Gap4



/-!
# Primitive five-update first returns at odd divisor-three outputs

Source: https://oeis.org/A117339 . `reduceSum` and `term` are copied exactly
from the definitions in the parent's ReturnMap.lean, which copies
`statements/oeis-a117339.lean`. The divisor and supporting checked lemmas are
also copied from ReturnMap.lean into a separate namespace. No open target is
imported. Reduction-factor machinery retains attribution to @ehsanmok and
@vailKAKO (R1 entry proof and entry-bound research).

The recurrence divides composite sums by their LARGEST prime factor. The
SMALLEST-factor recurrence of Guy, Khovanova and Salazar, arXiv:1207.5099,
is a different recurrence. Parent source audit: ../RESEARCH.txt and
.oma/briefs/oeis-a117339-parent-audit.txt (2026-11-30T05:40Z).

The unrestricted thirteen-update 3 -> 9 reset counterexample at seeds (1,8)
remains valid. The results below concern five-update FIRST returns only and
make no claim of global monotonicity or eventual periodicity.
-/

namespace A117339GapFive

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

lemma reduce_le (s : ℕ) : reduceSum s ≤ s := by
  unfold reduceSum
  split_ifs
  · exact le_rfl
  · exact Nat.div_le_self _ _

lemma composite_half_bound (s : ℕ) (hs : 2 ≤ s) (hnp : ¬ s.Prime) :
    2 * reduceSum s ≤ s := by
  rcases (reduction s hs).resolve_left (fun h => hnp h.1) with ⟨_, p, hp, he, _⟩
  nlinarith [hp.two_le]

lemma power_three_odd (k : ℕ) : 3 ^ k % 2 = 1 := by simp [Nat.pow_mod]

lemma power_three_ge_three (k : ℕ) (hk : 0 < k) : 3 ≤ 3 ^ k := by
  calc
    3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ k := by gcongr <;> omega

lemma power_three_dvd (k : ℕ) (hk : 0 < k) : 3 ∣ 3 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [pow_succ]
  exact dvd_mul_left _ _

def ResetState (b k : ℕ) : Prop :=
  0 < b ∧ 0 < k ∧ b < 3 * 3 ^ k ∧ b.Coprime (3 ^ k)

/-! New gap-five arguments start here. -/

structure FiveTrace (b c d e f g h : ℕ) : Prop where
  hd : reduceSum (b+c) = d
  he : reduceSum (c+d) = e
  hf : reduceSum (d+e) = f
  hg : reduceSum (e+f) = g
  hh : reduceSum (f+g) = h

/-- Updates are numbered zero through four; the fifth update is the first
one whose actual divisor is three and whose output is odd. -/
def FirstReturnFive (b c : ℕ) : Prop :=
  signature b c 4 = 3 ∧ term b c 6 % 2 = 1 ∧
    ∀ i < 4, ¬ (signature b c i = 3 ∧ term b c (i+2) % 2 = 1)

lemma trace_sizes {b c d e f g h : ℕ} (H : FiveTrace b c d e f g h)
    (hb : 0 < b) (hc : 0 < c) :
    2 ≤ d ∧ 2 ≤ e ∧ 2 ≤ f ∧ 2 ≤ g ∧ 2 ≤ h := by
  have hd := H.hd ▸ reduce_ge_two (b+c) (by omega)
  have he := H.he ▸ reduce_ge_two (c+d) (by omega)
  have hf := H.hf ▸ reduce_ge_two (d+e) (by omega)
  have hg := H.hg ▸ reduce_ge_two (e+f) (by omega)
  have hh := H.hh ▸ reduce_ge_two (f+g) (by omega)
  exact ⟨hd, he, hf, hg, hh⟩

lemma trace_parities {b c d e f g h : ℕ} (H : FiveTrace b c d e f g h)
    (hb : 0 < b) (hc : 0 < c) (hcodd : c % 2 = 1) (hhodd : h % 2 = 1) :
    b % 2 = 1 ∧ d % 2 = 0 ∧ e % 2 = 1 ∧ f % 2 = 1 ∧ g % 2 = 0 := by
  obtain ⟨hd, he, hf, hg, _⟩ := trace_sizes H hb hc
  have pd := reduce_parity (b+c) (by omega)
  have pe := reduce_parity (c+d) (by omega)
  have pf := reduce_parity (d+e) (by omega)
  have pg := reduce_parity (e+f) (by omega)
  have ph := reduce_parity (f+g) (by omega)
  rw [H.hd, Nat.add_mod] at pd
  rw [H.he, Nat.add_mod] at pe
  rw [H.hf, Nat.add_mod] at pf
  rw [H.hg, Nat.add_mod] at pg
  rw [H.hh, Nat.add_mod] at ph
  omega

lemma even_composite (s : ℕ) (hs : 2 < s) (heven : s % 2 = 0) :
    ¬ s.Prime := by
  intro hp
  rcases hp.eq_two_or_odd with hh | hh <;> omega

lemma divisor_cases (s : ℕ) (hs : 2 ≤ s) :
    (divisor s = 1 ∧ s.Prime) ∨ (divisor s).Prime := by
  by_cases hp : s.Prime
  · left
    simp [divisor, hp]
  · right
    have hn : s.primeFactorsList ≠ [] := by
      simpa [Nat.primeFactorsList_eq_nil] using
        (show s ≠ 0 ∧ s ≠ 1 by omega)
    simpa [divisor, hp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn]
      using Nat.prime_of_mem_primeFactorsList (List.getLast_mem hn)

lemma divisor_eq_one_iff (s : ℕ) (hs : 2 ≤ s) : divisor s = 1 ↔ s.Prime := by
  constructor
  · intro hh
    rcases divisor_cases s hs with h | h
    · exact h.2
    · rw [hh] at h
      norm_num at h
  · intro hp
    simp [divisor, hp]

lemma divisor_prime (s : ℕ) (hs : 2 ≤ s) (hn : ¬ s.Prime) :
    (divisor s).Prime := by
  rcases divisor_cases s hs with h | h
  · exact False.elim (hn h.2)
  · exact h

lemma prime_not_three_dvd (s : ℕ) (hp : s.Prime) (hs : 3 < s) : ¬ 3 ∣ s := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp hd
  omega

lemma coprime_no_three {x c : ℕ} (hcop : x.Coprime c) (hc : 3 ∣ c) : ¬ 3 ∣ x := by
  intro hx
  have hh := Nat.dvd_gcd hx hc
  rw [hcop] at hh
  norm_num at hh

lemma three_residue_sum (d e f : ℕ) (hfeq : f=d+e)
    (hd : d%3≠0) (he : e%3≠0) (hf : f%3≠0) : 3 ∣ e+f := by
  have hdm := Nat.mod_lt d (by decide : 0 < 3)
  have hem := Nat.mod_lt e (by decide : 0 < 3)
  have hfm := Nat.mod_lt f (by decide : 0 < 3)
  have hsum := congrArg (fun x => x%3) hfeq
  rw [Nat.add_mod] at hsum
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod]
  have hd12 : d%3=1 ∨ d%3=2 := by omega
  have he12 : e%3=1 ∨ e%3=2 := by omega
  have hf12 : f%3=1 ∨ f%3=2 := by omega
  rcases hd12 with hd1 | hd2 <;> rcases he12 with he1 | he2 <;>
    rcases hf12 with hf1 | hf2 <;> simp_all

lemma five_window_bound {b c d e f g h : ℕ} (H : FiveTrace b c d e f g h)
    (hb : 0 < b) (hc : 3 ≤ c) (hcodd : c % 2 = 1) (hbound : b < 3*c)
    (hdiv : divisor (f+g) = 3) (hhodd : h % 2 = 1) :
    d < 2*c ∧ e < 3*c ∧ h < 3*c := by
  obtain ⟨hd2, he2, hf2, hg2, _⟩ := trace_sizes H hb (by omega)
  obtain ⟨pb, _, pe, pf, _⟩ := trace_parities H hb (by omega) hcodd hhodd
  have hbc : ¬ (b+c).Prime := even_composite _ (by omega) (by omega)
  have hef : ¬ (e+f).Prime := even_composite _ (by omega) (by omega)
  have hdb := composite_half_bound (b+c) (by omega) hbc
  have heb := reduce_le (c+d)
  have hfb := reduce_le (d+e)
  have hgb := composite_half_bound (e+f) (by omega) hef
  have hh := divisor_mul (f+g) (by omega)
  rw [H.hd] at hdb
  rw [H.he] at heb
  rw [H.hf] at hfb
  rw [H.hg] at hgb
  rw [H.hh, hdiv] at hh
  omega

/-- This window bound does not require coprimality or the FIRST-return condition. -/
theorem five_return_nonincrease_local {b c d e f g h k : ℕ}
    (H : FiveTrace b c d e f g h) (hb : 0 < b) (hk : 0 < k)
    (hc : c = 3^k) (hbound : b < 3*c)
    (hdiv : divisor (f+g) = 3) (hhodd : h % 2 = 1) : h ≤ c := by
  have hc3 : 3 ≤ c := hc ▸ power_three_ge_three k hk
  have hco : c % 2 = 1 := hc ▸ power_three_odd k
  have hh3 := (five_window_bound H hb hc3 hco hbound hdiv hhodd).2.2
  obtain ⟨_, _, hf2, hg2, _⟩ := trace_sizes H hb (by omega)
  have hpar := reduce_parity (f+g) (by omega)
  rw [H.hh] at hpar
  obtain ⟨l, hl⟩ := odd_divisor_three_power (f+g) (by omega) (by omega) hdiv
  rw [H.hh] at hl
  by_contra hn
  exact powers_three_gap c h ⟨k, hc⟩ ⟨l, hl⟩ (by omega) hh3

lemma plateau_middle_prime {b c d e f g h : ℕ} (H : FiveTrace b c d e f g h)
    (hb : 0 < b) (hc : 3 ≤ c) (hcodd : c % 2 = 1) (hbound : b < 3*c)
    (hdiv : divisor (f+g) = 3) (hhodd : h % 2 = 1)
    (heq : h = c) (hfirst : divisor (d+e) ≠ 3) : (d+e).Prime := by
  obtain ⟨hd2, he2, hf2, _, _⟩ := trace_sizes H hb (by omega)
  obtain ⟨_, pd, pe, pf, _⟩ := trace_parities H hb (by omega) hcodd hhodd
  obtain ⟨hdb, heb, _⟩ := five_window_bound H hb hc hcodd hbound hdiv hhodd
  by_contra hn
  have hq := divisor_prime (d+e) (by omega) hn
  have hprod := divisor_mul (d+e) (by omega)
  rw [H.hf] at hprod
  have hq5 : 5 ≤ divisor (d+e) := by
    have hq2 := hq.two_le
    rcases hq.eq_two_or_odd with hh | hh
    · rw [hh] at hprod
      omega
    · omega
  have hfb : 5*f ≤ d+e := by nlinarith
  have hgb := composite_half_bound (e+f) (by omega)
    (even_composite _ (by omega) (by omega))
  rw [H.hg] at hgb
  have hsum := divisor_mul (f+g) (by omega)
  rw [H.hh, hdiv, heq] at hsum
  omega

lemma plateau_arithmetic {c d e f g k q r : ℕ}
    (hc : c = 3^k) (hk : 0 < k) (hd2 : 2 ≤ d) (he2 : 2 ≤ e)
    (hdb : d < 2*c) (hcd : c.Coprime d) (hec : e.Coprime c)
    (hqe : e*q = c+d) (hfed : f = d+e) (hgr : g*r = e+f)
    (hsum : f+g = 3*c) (hq : q = 1 ∨ 7 ≤ q)
    (hr : r.Prime) (hr3 : 3 ≤ r) :
    c = 9 ∧ d = 4 ∧ e = 13 ∧ f = 17 ∧ g = 10 := by
  have hc3 : 3 ∣ c := hc ▸ power_three_dvd k hk
  rcases hq with hq | hq
  · rw [hq, mul_one] at hqe
    have hlinear : (2*r+3)*d = 2*(r-1)*c := by
      have hsub : r-1+1=r := by omega
      nlinarith
    have hcdv : c ∣ 2*r+3 := by
      apply hcd.dvd_of_dvd_mul_right
      exact ⟨2*(r-1), by nlinarith [hlinear]⟩
    have hrdiv : 3 ∣ r := by
      have hh := hc3.trans hcdv
      have hm := Nat.mod_eq_zero_of_dvd hh
      apply Nat.dvd_of_mod_eq_zero
      omega
    have hrq : r=3 := by
      have hh := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hr).mp hrdiv
      omega
    rw [hrq] at hgr
    have h9d : 9*d=4*c := by omega
    have hd4 : d ∣ 4 := by
      apply hcd.symm.dvd_of_dvd_mul_right
      exact ⟨9, by omega⟩
    have hdu := Nat.le_of_dvd (by decide : 0 < 4) hd4
    interval_cases d <;> norm_num at hd4 <;> omega
  · have hrq : r=3 := by
      by_contra hn
      have hr5 : 5 ≤ r := by rcases hr.eq_two_or_odd with hh | hh <;> omega
      have h7e : 7*e ≤ c+d := by nlinarith
      have h5g : 5*g ≤ e+f := by nlinarith
      omega
    rw [hrq] at hgr
    have hlinear : (4*q+5)*e=13*c := by nlinarith
    have he13 : e ∣ 13 := by
      apply hec.dvd_of_dvd_mul_right
      exact ⟨4*q+5, by nlinarith [hlinear]⟩
    have heq : e=13 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 13)).mp he13 with hh | hh <;> omega
    rw [heq] at hlinear hqe hfed hgr
    have hcq : c=4*q+5 := by omega
    have hcu : c<65 := by omega
    have hku : k<4 := by
      by_contra hn
      have hh : 3^4 ≤ 3^k := by gcongr <;> omega
      norm_num at hh
      omega
    interval_cases k <;> norm_num at hc <;> omega

/-- Under the necessary third-update first-return restriction, equality can
only have the small trace 9,4,13,17,10,9. -/
theorem five_plateau_trace {b c d e f g h k : ℕ}
    (H : FiveTrace b c d e f g h) (hb : 0 < b) (hk : 0 < k)
    (hc : c=3^k) (hbound : b<3*c) (hcop : b.Coprime c)
    (hdiv : divisor (f+g)=3) (hhodd : h%2=1)
    (hfirst : divisor (d+e) ≠ 3) (heq : h=c) :
    c=9 ∧ d=4 ∧ e=13 ∧ f=17 ∧ g=10 := by
  have hc3 : 3 ≤ c := hc ▸ power_three_ge_three k hk
  have hcodd : c%2=1 := hc ▸ power_three_odd k
  have hcdiv : 3 ∣ c := hc ▸ power_three_dvd k hk
  obtain ⟨hd2, he2, hf2, hg2, _⟩ := trace_sizes H hb (by omega)
  obtain ⟨_, pd, pe, pf, _⟩ := trace_parities H hb (by omega) hcodd hhodd
  obtain ⟨hdb, _, _⟩ := five_window_bound H hb hc3 hcodd hbound hdiv hhodd
  have hcd : c.Coprime d := by simpa only [H.hd] using coprime_step b c hb (by omega) hcop
  have hec : e.Coprime c := by
    have hh : c.Coprime (c+d) := by
      simpa only [Nat.add_comm] using Nat.coprime_add_self_right.mpr hcd
    exact (Nat.Coprime.of_dvd_right
      (by simpa only [H.he] using reduce_dvd (c+d) (by omega)) hh).symm
  have hd3 := coprime_no_three hcd.symm hcdiv
  have he3 := coprime_no_three hec hcdiv
  have hp := plateau_middle_prime H hb hc3 hcodd hbound hdiv hhodd heq hfirst
  have hfeq : f=d+e := by simpa [reduceSum, hp] using H.hf.symm
  have hfp : f.Prime := hfeq ▸ hp
  have hf3 := prime_not_three_dvd f hfp (by omega)
  have hnd : d%3≠0 := fun hh => hd3 (Nat.dvd_of_mod_eq_zero hh)
  have hne : e%3≠0 := fun hh => he3 (Nat.dvd_of_mod_eq_zero hh)
  have hnf : f%3≠0 := fun hh => hf3 (Nat.dvd_of_mod_eq_zero hh)
  have hcd3 := Nat.mod_eq_zero_of_dvd hcdiv
  have hef3 : 3 ∣ e+f := three_residue_sum d e f hfeq hnd hne hnf
  have hqprod := divisor_mul (c+d) (by omega)
  rw [H.he] at hqprod
  have hq : divisor (c+d)=1 ∨ 7 ≤ divisor (c+d) := by
    rcases divisor_cases (c+d) (by omega) with hh | hh
    · exact Or.inl hh.1
    · right
      have hq2 := hh.two_le
      have hn2 : divisor (c+d) ≠ 2 := by intro h; rw [h] at hqprod; omega
      have hn3 : divisor (c+d) ≠ 3 := by intro h; rw [h] at hqprod; omega
      have hn5 : divisor (c+d) ≠ 5 := by intro h; rw [h] at hqprod; omega
      rcases hh.eq_two_or_odd with h | h <;> omega
  have hefnp := even_composite (e+f) (by omega) (by omega)
  have hr := divisor_prime (e+f) (by omega) hefnp
  have hr3 := factor_le_divisor (e+f) (by omega) hefnp 3 (by norm_num) hef3
  have hrprod := divisor_mul (e+f) (by omega)
  rw [H.hg] at hrprod
  have hsum := divisor_mul (f+g) (by omega)
  rw [H.hh, hdiv, heq] at hsum
  exact plateau_arithmetic hc hk hd2 he2 hdb hcd hec hqprod hfeq hrprod
    (by omega) hq hr hr3

lemma term_trace (b c : ℕ) :
    FiveTrace b c (term b c 2) (term b c 3) (term b c 4) (term b c 5) (term b c 6) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma first_return_third_ne (b k : ℕ) (hb : 0 < b) (hk : 0 < k)
    (hfirst : FirstReturnFive b (3^k)) : signature b (3^k) 2 ≠ 3 := by
  have hc := power_three_ge_three k hk
  have ho := power_three_odd k
  have hf := parity_period_three b (3^k) hb (by omega) 1
  change term b (3^k) 4 % 2 = 3^k%2 at hf
  have hf1 : term b (3^k) 4 % 2=1 := hf.trans ho
  intro hh
  exact hfirst.2.2 2 (by decide) ⟨hh, hf1⟩

/-- For a five-update odd divisor-three return, nonincrease holds even without
coprimality and without requiring the return to be first. -/
theorem five_return_nonincrease (b k : ℕ) (hb : 0 < b) (hk : 0 < k)
    (hbound : b < 3*3^k) (hdiv : signature b (3^k) 4=3)
    (hodd : term b (3^k) 6 % 2=1) : term b (3^k) 6 ≤ 3^k := by
  exact five_return_nonincrease_local (term_trace b (3^k)) hb hk rfl hbound hdiv hodd

/-- Every primitive five-update FIRST return strictly drops the power.
The sole algebraic plateau candidate fails the largest-prime-factor rule:
R(13+17)=6, not 10. There are no small plateau exceptions. -/
theorem five_first_return_strict (b k : ℕ) (hstate : ResetState b k)
    (hfirst : FirstReturnFive b (3^k)) : term b (3^k) 6 < 3^k := by
  obtain ⟨hb, hk, hbound, hcop⟩ := hstate
  have hle := five_return_nonincrease b k hb hk hbound hfirst.1 hfirst.2.1
  by_contra hlt
  have heq : term b (3^k) 6=3^k := by omega
  have hthird := first_return_third_ne b k hb hk hfirst
  obtain ⟨_, _, he13, hf17, hg10⟩ := five_plateau_trace (term_trace b (3^k))
    hb hk rfl hbound hcop hfirst.1 hfirst.2.1 hthird heq
  have hbad := (term_trace b (3^k)).hg
  rw [he13, hf17, hg10] at hbad
  have hactual : reduceSum (13+17)=6 := by decide +kernel
  omega

/-- The first-return restriction is automatic for primitive five-update odd
divisor-three returns from a power-of-three state. -/
theorem five_return_is_first (b k : ℕ) (hstate : ResetState b k)
    (hdiv : signature b (3^k) 4=3) (hodd : term b (3^k) 6%2=1) :
    FirstReturnFive b (3^k) := by
  obtain ⟨hb, hk, hbound, hcop⟩ := hstate
  let c := 3^k
  let d := term b c 2
  let e := term b c 3
  let f := term b c 4
  let g := term b c 5
  let h := term b c 6
  have H : FiveTrace b c d e f g h := term_trace b c
  have hc : 3 ≤ c := power_three_ge_three k hk
  have hco : c%2=1 := power_three_odd k
  have hc3 : 3 ∣ c := power_three_dvd k hk
  obtain ⟨hd2, he2, hf2, hg2, _⟩ := trace_sizes H hb (by omega)
  obtain ⟨_, pd, pe, pf, pg⟩ := trace_parities H hb (by omega) hco hodd
  have hcd : c.Coprime d := by simpa only [H.hd] using coprime_step b c hb (by omega) hcop
  have hnd : d%3≠0 := fun hh => coprime_no_three hcd.symm hc3 (Nat.dvd_of_mod_eq_zero hh)
  have hcmod := Nat.mod_eq_zero_of_dvd hc3
  have hfirst1 : divisor (c+d) ≠ 3 := by
    intro hh
    have hp := divisor_mul (c+d) (by omega)
    rw [H.he, hh] at hp
    omega
  have hfirst2 : divisor (d+e) ≠ 3 := by
    intro hh
    have hsodd : (d+e)%2=1 := by omega
    obtain ⟨l, hl⟩ := odd_divisor_three_power (d+e) (by omega) hsodd hh
    rw [H.hf] at hl
    have hlpos : 0<l := by
      by_contra hn
      have hl0 : l=0 := by omega
      simp only [hl0, pow_zero] at hl
      omega
    have hf3 : 3 ∣ f := hl ▸ power_three_dvd l hlpos
    have hfmod := Nat.mod_eq_zero_of_dvd hf3
    have hp := divisor_mul (f+g) (by omega)
    have hlast : divisor (f+g)=3 := hdiv
    rw [H.hh, hlast] at hp
    have hg3 : 3 ∣ g := by apply Nat.dvd_of_mod_eq_zero; omega
    have hfg : f.Coprime g := coprime_terms b c hb (by omega) hcop 4
    exact coprime_no_three hfg hg3 hf3
  refine ⟨hdiv, hodd, ?_⟩
  intro i hi hbad
  interval_cases i
  · have hh : d%2=1 := hbad.2
    omega
  · exact hfirst1 hbad.1
  · exact hfirst2 hbad.1
  · have hh : g%2=1 := hbad.2
    omega

/-- Stronger form: every primitive five-update odd divisor-three return
strictly decreases, whether or not FIRST was separately assumed. -/
theorem five_return_strict (b k : ℕ) (hstate : ResetState b k)
    (hdiv : signature b (3^k) 4=3) (hodd : term b (3^k) 6%2=1) :
    term b (3^k) 6 < 3^k :=
  five_first_return_strict b k hstate (five_return_is_first b k hstate hdiv hodd)

/-- The returned state is primitive, has an even neighbor, and loses at least
one exponent. The initial neighbor is necessarily odd. -/
theorem five_first_return_transition (b k : ℕ) (hstate : ResetState b k)
    (hfirst : FirstReturnFive b (3^k)) :
    ∃ l : ℕ, l < k ∧ ResetState (term b (3^k) 5) l ∧
      term b (3^k) 6=3^l ∧ b%2=1 ∧ term b (3^k) 5%2=0 := by
  have hlt := five_first_return_strict b k hstate hfirst
  obtain ⟨hb, hk, _, hcop⟩ := hstate
  have H := term_trace b (3^k)
  have hc := power_three_ge_three k hk
  have hco := power_three_odd k
  obtain ⟨_, _, hf2, hg2, hh2⟩ := trace_sizes H hb (by omega)
  obtain ⟨pb, _, _, pf, pg⟩ := trace_parities H hb (by omega) hco hfirst.2.1
  have hsodd : (term b (3^k) 4 + term b (3^k) 5)%2=1 := by omega
  obtain ⟨l, hl⟩ := odd_divisor_three_power
    (term b (3^k) 4 + term b (3^k) 5) (by omega) hsodd hfirst.1
  rw [H.hh] at hl
  have hlpos : 0<l := by
    by_contra hn
    have hl0 : l=0 := by omega
    simp only [hl0, pow_zero] at hl
    omega
  have hlk : l<k := by
    by_contra hn
    have hh : 3^k ≤ 3^l := by gcongr <;> omega
    omega
  have hsum := divisor_mul (term b (3^k) 4 + term b (3^k) 5) (by omega)
  rw [H.hh, show divisor (term b (3^k) 4 + term b (3^k) 5)=3 from hfirst.1] at hsum
  have hnewcop := coprime_terms b (3^k) hb (by omega) hcop 5
  refine ⟨l, hlk, ?_, hl, pb, pg⟩
  refine ⟨by omega, hlpos, ?_, ?_⟩
  · rw [← hl]
    omega
  · simpa only [hl] using hnewcop

theorem five_first_return_factor_drop (b k : ℕ) (hstate : ResetState b k)
    (hfirst : FirstReturnFive b (3^k)) : 3 * term b (3^k) 6 ≤ 3^k := by
  obtain ⟨l, hlk, _, hl, _, _⟩ := five_first_return_transition b k hstate hfirst
  have hh : 3^(l+1) ≤ 3^k := by gcongr <;> omega
  rw [pow_succ, ← hl] at hh
  omega

theorem five_return_transition (b k : ℕ) (hstate : ResetState b k)
    (hdiv : signature b (3^k) 4=3) (hodd : term b (3^k) 6%2=1) :
    ∃ l : ℕ, l < k ∧ ResetState (term b (3^k) 5) l ∧
      term b (3^k) 6=3^l ∧ b%2=1 ∧ term b (3^k) 5%2=0 :=
  five_first_return_transition b k hstate (five_return_is_first b k hstate hdiv hodd)

theorem no_five_first_return_at_three (b : ℕ) (hstate : ResetState b 1) :
    ¬ FirstReturnFive b 3 := by
  intro hfirst
  obtain ⟨l, hlk, hnew, _, _, _⟩ := five_first_return_transition b 1 hstate hfirst
  have hlpos := hnew.2.1
  omega

/-- The proposed small plateau states actually have these divisor words and
outputs; neither is a five-update odd divisor-three return. -/
theorem proposed_plateaus_are_not_returns :
    (List.range 5).map (signature 11 9) = [5,1,1,5,1] ∧
    term 11 9 2=4 ∧ term 11 9 3=13 ∧ term 11 9 4=17 ∧
    term 11 9 5=6 ∧ term 11 9 6=23 ∧
    (List.range 5).map (signature 19 9) = [7,1,1,5,1] ∧
    term 19 9 2=4 ∧ term 19 9 3=13 ∧ term 19 9 4=17 ∧
    term 19 9 5=6 ∧ term 19 9 6=23 := by
  decide +kernel

/-- Retained counterexample to unrestricted reset monotonicity, independently
kernel-checked here; it is not a five-update first-return counterexample. -/
theorem unrestricted_thirteen_step_growth :
    Nat.Coprime 1 8 ∧ signature 1 8 0=3 ∧ signature 1 8 13=3 ∧
    term 1 8 2=3 ∧ term 1 8 15=9 := by
  decide +kernel

#print axioms five_return_nonincrease
#print axioms five_plateau_trace
#print axioms five_first_return_strict
#print axioms five_return_is_first
#print axioms five_return_strict
#print axioms five_first_return_transition
#print axioms five_first_return_factor_drop
#print axioms five_return_transition
#print axioms no_five_first_return_at_three
#print axioms proposed_plateaus_are_not_returns
#print axioms unrestricted_thirteen_step_growth

end A117339GapFive

namespace A117339Mixed
open A117339Return

lemma small_term_eq (a b n : ℕ) : A117339Small.term a b n = term a b n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_+_) = reduceSum (_+_)
    rw [h₀,h₁]

lemma gap4_term_eq (a b n : ℕ) : A117339Gap4.term a b n = term a b n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_+_) = reduceSum (_+_)
    rw [h₀,h₁]

lemma gap4_signature_eq (a b n : ℕ) :
    A117339Gap4.signature a b n = signature a b n := by
  unfold A117339Gap4.signature signature
  rw [gap4_term_eq,gap4_term_eq]
  rfl

lemma gap5_term_eq (a b n : ℕ) : A117339GapFive.term a b n = term a b n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_+_) = reduceSum (_+_)
    rw [h₀,h₁]

lemma gap5_signature_eq (a b n : ℕ) :
    A117339GapFive.signature a b n = signature a b n := by
  unfold A117339GapFive.signature signature
  rw [gap5_term_eq,gap5_term_eq]
  rfl

def FirstReturn (b c L : ℕ) : Prop :=
  0<L ∧ signature b c (L-1)=3 ∧ term b c (L+1)%2=1 ∧
    ∀ i<L-1, ¬ (signature b c i=3 ∧ term b c (i+2)%2=1)

def shortPotential (b k : ℕ) : ℕ :=
  3*k + 2*(if b%2=0 then 1 else 0) + (if b≠2 then 1 else 0)

lemma shift (a b i n : ℕ) :
    term (term a b i) (term a b (i+1)) n = term a b (i+n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_ + _) = reduceSum (_ + _)
    rw [h₀,h₁]
    simp [Nat.add_assoc]

lemma state_after_reset (a b n : ℕ) (ha : 0<a) (hb : 0<b) (hcop : a.Coprime b)
    (hdiv : signature a b n=3) (hodd : term a b (n+2)%2=1) :
    ∃ l, ResetState (term a b (n+1)) l ∧ term a b (n+2)=3^l := by
  have hn := positive a b ha hb n
  have hn1 := positive a b ha hb (n+1)
  have hn2 := later_ge_two a b n ha hb
  have hs := signature_equation a b n ha hb
  rw [hdiv] at hs
  have hsumodd : (term a b n+term a b (n+1))%2=1 := by
    rw [← parity_step a b n ha hb]
    exact hodd
  obtain ⟨l,hl⟩ := odd_divisor_three_power (term a b n+term a b (n+1))
    (by omega) hsumodd hdiv
  have hterm : term a b (n+2)=3^l := hl
  have hlpos : 0<l := by
    by_contra hh
    have hl0 : l=0 := by omega
    simp only [hl0,pow_zero] at hterm
    omega
  refine ⟨l, ⟨hn1,hlpos,?_,?_⟩, hterm⟩
  · rw [← hterm]
    omega
  · have hc := coprime_terms a b ha hb hcop (n+1)
    simpa only [Nat.add_assoc,hterm] using hc

lemma three_return_potential_decrease (b k : ℕ) (hstate : ResetState b k)
    (hk : 3≤k) (hfirst : FirstReturn b (3^k) 3) :
    ∃ l, ResetState (term b (3^k) 3) l ∧ term b (3^k) 4=3^l ∧
      shortPotential (term b (3^k) 3) l < shortPotential b k := by
  obtain ⟨l,hnew,heq,hdrop|hcycle⟩ := return_step_rank b k hstate hfirst.2.1
  · refine ⟨l,hnew,heq,?_⟩
    have hphase : term b (3^k) 3%2=b%2 := by
      simpa only [term] using parity_period_three b (3^k) hstate.1
        (by positivity) 0
    unfold resetRank at hdrop
    unfold shortPotential
    rw [hphase]
    split_ifs at hdrop ⊢ <;> omega
  · omega

/-- Every large primitive reset encountered in this orbit has an odd divisor-three
first return within five updates. Nothing is assumed after exponent <=2. -/
def ShortReturns (a b : ℕ) : Prop :=
  ∀ i k, 3≤k → ResetState (term a b i) k → term a b (i+1)=3^k →
    ∃ L, 3≤L ∧ L≤5 ∧ FirstReturn (term a b i) (3^k) L

lemma short_returns_shift (a b i : ℕ) (h : ShortReturns a b) :
    ShortReturns (term a b i) (term a b (i+1)) := by
  intro j k hk hstate hterm
  rw [shift] at hstate
  rw [shift] at hterm
  have hh := h (i+j) k hk hstate (by simpa only [Nat.add_assoc] using hterm)
  simpa only [shift] using hh

#print axioms state_after_reset
#print axioms three_return_potential_decrease

lemma four_return_potential_decrease (b k : ℕ) (hstate : ResetState b k)
    (hfirst : FirstReturn b (3^k) 4) :
    ∃ l, ResetState (term b (3^k) 4) l ∧ term b (3^k) 5=3^l ∧
      shortPotential (term b (3^k) 4) l < shortPotential b k := by
  have hfirst4 : A117339Gap4.FirstReturn4 b (3^k) := by
    simpa only [A117339Gap4.FirstReturn4,gap4_signature_eq,gap4_term_eq,
      Nat.reduceAdd,Nat.reduceSub] using hfirst.2
  simpa only [gap4_term_eq,A117339Gap4.shortReturnPotential,shortPotential,
    A117339Gap4.ResetState,ResetState] using
    A117339Gap4.four_return_potential_decrease b k hstate hfirst4

private lemma short_reach_aux
    (hstep : ∀ b k L, ResetState b k → 3≤k → 3≤L → L≤5 →
      FirstReturn b (3^k) L →
      ∃ l, ResetState (term b (3^k) L) l ∧ term b (3^k) (L+1)=3^l ∧
        shortPotential (term b (3^k) L) l < shortPotential b k)
    (N : ℕ) :
    ∀ b k, shortPotential b k ≤ N → ResetState b k → ShortReturns b (3^k) →
      ∃ start ≤ 5*N+29,
        A117339Small.Known (term b (3^k) start,term b (3^k) (start+1)) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro b k hN hstate hreturns
    by_cases hk : k≤2
    · have hc : 3^k=3 ∨ 3^k=9 := by
        have hkpos := hstate.2.1
        have hh : k=1 ∨ k=2 := by omega
        rcases hh with rfl|rfl <;> norm_num
      obtain ⟨i,hi,hknown⟩ := A117339Small.small_reset_reaches_cycle b (3^k)
        hc hstate.2.2.1 hstate.2.2.2
      exact ⟨i,by omega,by simpa only [small_term_eq] using hknown⟩
    · have hk3 : 3≤k := by omega
      obtain ⟨L,hL3,hL5,hfirst⟩ := hreturns 0 k hk3 hstate rfl
      obtain ⟨l,hnew,heq,hdrop⟩ := hstep b k L hstate hk3 hL3 hL5 hfirst
      let e := term b (3^k) L
      change shortPotential e l < shortPotential b k at hdrop
      have hnext : ShortReturns e (3^l) := by
        rw [← heq]
        exact short_returns_shift b (3^k) L hreturns
      obtain ⟨m,hm,hknown⟩ := ih (shortPotential e l) (by omega) e l
        le_rfl hnew hnext
      refine ⟨L+m,by omega,?_⟩
      have he0 : term e (3^l) m = term b (3^k) (L+m) := by
        rw [← heq]
        exact shift b (3^k) L m
      have he1 : term e (3^l) (m+1) = term b (3^k) (L+m+1) := by
        rw [← heq]
        simpa only [Nat.add_assoc] using shift b (3^k) L (m+1)
      change A117339Small.Known (term e (3^l) m,term e (3^l) (m+1)) at hknown
      simpa only [he0,he1] using hknown

#print axioms four_return_potential_decrease


lemma five_return_potential_decrease (b k : ℕ) (hstate : ResetState b k)
    (hfirst : FirstReturn b (3^k) 5) :
    ∃ l, ResetState (term b (3^k) 5) l ∧ term b (3^k) 6=3^l ∧
      shortPotential (term b (3^k) 5) l < shortPotential b k := by
  have hfirst5 : A117339GapFive.FirstReturnFive b (3^k) := by
    simpa only [A117339GapFive.FirstReturnFive,gap5_signature_eq,gap5_term_eq,
      Nat.reduceAdd,Nat.reduceSub] using hfirst.2
  have hh := A117339GapFive.five_first_return_transition b k hstate hfirst5
  simp only [gap5_term_eq] at hh
  obtain ⟨l,hlk,hnew,heq,hodd,heven⟩ := hh
  refine ⟨l,hnew,heq,?_⟩
  have hbne : b≠2 := by omega
  have hleft : shortPotential b k=3*k+1 := by simp [shortPotential,hodd,hbne]
  rw [hleft]
  simp only [shortPotential,heven,if_true]
  split_ifs <;> omega

lemma short_return_potential_decrease (b k L : ℕ) (hstate : ResetState b k)
    (hk : 3≤k) (hL3 : 3≤L) (hL5 : L≤5) (hfirst : FirstReturn b (3^k) L) :
    ∃ l, ResetState (term b (3^k) L) l ∧ term b (3^k) (L+1)=3^l ∧
      shortPotential (term b (3^k) L) l < shortPotential b k := by
  interval_cases L
  · exact three_return_potential_decrease b k hstate hk hfirst
  · exact four_return_potential_decrease b k hstate hfirst
  · exact five_return_potential_decrease b k hstate hfirst

/-- Primitive resets whose large-height first-return gaps are at most five
reach one of the known six-cycles. The condition is imposed only while k>=3. -/
theorem short_returns_reach_cycle (b k : ℕ) (hstate : ResetState b k)
    (hreturns : ShortReturns b (3^k)) :
    ∃ start ≤ 5*shortPotential b k+29,
      A117339Small.Known (term b (3^k) start,term b (3^k) (start+1)) :=
  short_reach_aux short_return_potential_decrease (shortPotential b k)
    b k le_rfl hstate hreturns

/-- Complete conditional period-six theorem for arbitrary exponents and any
mixture of three-, four-, and five-update first returns above height nine.
Arbitrary longer excursions remain outside this theorem. -/
theorem short_returns_periodic (b k : ℕ) (hstate : ResetState b k)
    (hreturns : ShortReturns b (3^k)) :
    ∃ start ≤ 5*shortPotential b k+29,
      ∀ n≥start, term b (3^k) (n+6)=term b (3^k) n := by
  obtain ⟨i,hi,hknown⟩ := short_returns_reach_cycle b k hstate hreturns
  refine ⟨i,hi,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=i+m := ⟨n-i,by omega⟩
  rw [Nat.add_assoc]
  rw [← shift b (3^k) i (m+6), ← shift b (3^k) i m]
  have hp := A117339Small.known_periodic _ _ hknown m
  simpa only [small_term_eq] using hp

#print axioms five_return_potential_decrease
#print axioms short_return_potential_decrease
#print axioms short_returns_reach_cycle
#print axioms short_returns_periodic

end A117339Mixed
