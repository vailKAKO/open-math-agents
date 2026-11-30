import Mathlib

/-! Bounded complexity of actual primitive power-of-three returns forces
eventual periodicity. This theorem does not assert a global complexity bound. -/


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


/-!
# Arbitrary-length continuant obstruction for A117339 returns

Source: https://oeis.org/A117339 . The recurrence definitions are copied exactly
from the frozen ../ReturnMap.lean (SHA-256
f2569e8bd2c4aaed210b2cf00a8a9812799c13b5835e413ca16426b65c0d501b),
which copies statements/oeis-a117339.lean without importing its open target.
The reduction-factor foundation retains credit to @ehsanmok and @vailKAKO.
The return-map and signature context is the parent's RESEARCH.txt. Signature
methods have antecedents in Guy, Khovanova and Salazar, arXiv:1207.5099, whose
smallest-prime-factor recurrence is different from this largest-factor target.
No novelty or full eventual-periodicity claim is made.

Here L is any number of updates, with no first-return or phase restriction.
The off-diagonal coefficient is nonnegative, so it is represented in Nat and
also identified with the entry of an integer transfer matrix.
-/

namespace A117339Continuant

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

lemma reduce_ge_two (s : ℕ) (hs : 2 ≤ s) : 2 ≤ reduceSum s := by
  rcases reduction s hs with ⟨_, he⟩ | ⟨hn, p, hp, he, _⟩
  · omega
  · have hn0 : reduceSum s ≠ 0 := by intro hz; simp [hz] at he; omega
    have hn1 : reduceSum s ≠ 1 := by intro hz; simp [hz] at he; exact hn (he ▸ hp)
    omega

lemma positive (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) : 0 < term a b n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more n h₀ h₁ =>
    exact lt_of_lt_of_le (by decide : 0 < 2) (reduce_ge_two _ (by omega))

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

lemma signature_equation (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    term a b (n+2) * signature a b n = term a b n + term a b (n+1) := by
  exact divisor_mul _ (by have := positive a b ha hb n; have := positive a b ha hb (n+1); omega)

def ResetState (b k : ℕ) : Prop :=
  0 < b ∧ 0 < k ∧ b < 3 * 3 ^ k ∧ b.Coprime (3 ^ k)

/-- The lower-left numerator coefficient after L updates. -/
def continuant (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => continuant q (n + 1) + q n * continuant q n

/-- The lower-right numerator coefficient after L updates. -/
def companion (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => companion q (n + 1) + q n * companion q n

def denominator (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => denominator q n * q n

lemma denominator_eq_prod (q : ℕ → ℕ) (L : ℕ) :
    denominator q L = ∏ i ∈ Finset.range L, q i := by
  induction L with
  | zero => simp [denominator]
  | succ L ih => simp [denominator, Finset.prod_range_succ, ih]

/-- N_i = [[0,q_i],[1,1]], over the integers. -/
def stepMatrix (q : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, (q : ℤ); 1, 1]

/-- The ordered product N_(L-1) ... N_0, with the empty product equal to I. -/
def transfer (q : ℕ → ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | n + 1 => stepMatrix (q n) * transfer q n

lemma transfer_entries (q : ℕ → ℕ) (n : ℕ) :
    transfer q (n + 1) =
      !![((q n * continuant q n : ℕ) : ℤ), ((q n * companion q n : ℕ) : ℤ);
         (continuant q (n + 1) : ℤ), (companion q (n + 1) : ℤ)] := by
  induction n with
  | zero => simp [transfer, stepMatrix, continuant, companion, Matrix.one_fin_two]
  | succ n ih =>
    rw [transfer, ih]
    simp [stepMatrix, continuant, companion, Nat.cast_add,
      Nat.cast_mul, add_comm]

lemma transfer_congr_prefix (q r : ℕ → ℕ) (L : ℕ)
    (h : ∀ i < L, q i = r i) : transfer q L = transfer r L := by
  induction L with
  | zero => rfl
  | succ n ih =>
    change stepMatrix (q n) * transfer q n = stepMatrix (r n) * transfer r n
    rw [h n (by omega), ih (fun i hi => h i (by omega))]

lemma denominator_congr_prefix (q r : ℕ → ℕ) (L : ℕ)
    (h : ∀ i < L, q i = r i) : denominator q L = denominator r L := by
  induction L with
  | zero => rfl
  | succ n ih =>
    change denominator q n * q n = denominator r n * r n
    rw [h n (by omega), ih (fun i hi => h i (by omega))]

lemma transfer_lower_left (q : ℕ → ℕ) (L : ℕ) :
    transfer q L 1 0 = (continuant q L : ℤ) := by
  cases L with
  | zero => simp [transfer, continuant]
  | succ n => rw [transfer_entries]; rfl

lemma transfer_lower_right (q : ℕ → ℕ) (L : ℕ) :
    transfer q L 1 1 = (companion q L : ℤ) := by
  cases L with
  | zero => simp [transfer, companion]
  | succ n => rw [transfer_entries]; rfl

/-- Algebraic transfer identity for every sequence with q_n*t_(n+2)=t_n+t_(n+1).
No primality, positivity, or division assumptions are used here. -/
theorem continuant_identity (t q : ℕ → ℕ)
    (hstep : ∀ n, t (n + 2) * q n = t n + t (n + 1)) (L : ℕ) :
    denominator q L * t (L + 1) =
      continuant q L * t 0 + companion q L * t 1 := by
  induction L using Nat.twoStepInduction with
  | zero => simp [denominator, continuant, companion]
  | one => simpa [denominator, continuant, companion, mul_comm] using hstep 0
  | more n ih₀ ih₁ =>
    calc
      denominator q (n + 2) * t (n + 2 + 1) =
          denominator q (n + 1) * (t (n + 1) + t (n + 2)) := by
        rw [denominator]
        have hs := hstep (n + 1)
        simp only [Nat.add_assoc] at hs ⊢
        nlinarith [hs]
      _ = q n * (denominator q n * t (n + 1)) +
          denominator q (n + 1) * t (n + 2) := by
        rw [denominator]
        ring
      _ = continuant q (n + 2) * t 0 + companion q (n + 2) * t 1 := by
        rw [ih₀, ih₁, continuant, companion]
        ring

/-- Any common divisor of the old second coordinate and P_L times the new
second coordinate divides the continuant, provided the two initial coordinates
are coprime. -/
theorem scaled_common_divisor_dvd_continuant (t q : ℕ → ℕ)
    (hstep : ∀ n, t (n + 2) * q n = t n + t (n + 1))
    (hcop : (t 0).Coprime (t 1)) (L m : ℕ)
    (hc : m ∣ t 1) (hf : m ∣ denominator q L * t (L + 1)) :
    m ∣ continuant q L := by
  have he := continuant_identity t q hstep L
  have hd : m ∣ continuant q L * t 0 + companion q L * t 1 := by
    rw [← he]
    exact hf
  have hdc : m ∣ companion q L * t 1 := dvd_mul_of_dvd_right hc _
  have hdb : m ∣ continuant q L * t 0 := (Nat.dvd_add_iff_left hdc).mpr hd
  exact (Nat.Coprime.of_dvd_right hc hcop).symm.dvd_of_dvd_mul_right hdb

theorem common_divisor_dvd_continuant (t q : ℕ → ℕ)
    (hstep : ∀ n, t (n + 2) * q n = t n + t (n + 1))
    (hcop : (t 0).Coprime (t 1)) (L m : ℕ)
    (hc : m ∣ t 1) (hf : m ∣ t (L + 1)) : m ∣ continuant q L :=
  scaled_common_divisor_dvd_continuant t q hstep hcop L m hc
    (dvd_mul_of_dvd_right hf _)

theorem orbit_transfer_identity (b c L : ℕ) (hb : 0 < b) (hc : 0 < c) :
    denominator (signature b c) L * term b c (L + 1) =
      continuant (signature b c) L * b + companion (signature b c) L * c :=
  continuant_identity (term b c) (signature b c)
    (fun n => signature_equation b c n hb hc) L

theorem integer_transfer_identity (b c L : ℕ) (hb : 0 < b) (hc : 0 < c) :
    (denominator (signature b c) L : ℤ) * (term b c (L + 1) : ℤ) =
      transfer (signature b c) L 1 0 * (b : ℤ) +
      transfer (signature b c) L 1 1 * (c : ℤ) := by
  rw [transfer_lower_left, transfer_lower_right]
  exact_mod_cast orbit_transfer_identity b c L hb hc

/-- Necessary condition for returns between arbitrary powers of three.
This is stronger than the reset-state version: no b < 3*c, positivity of the
exponents, final divisor 3, or first-return assumption is needed. -/
theorem power_return_dvd_continuant (b k l L : ℕ) (hb : 0 < b)
    (hcop : b.Coprime (3 ^ k))
    (hreturn : term b (3 ^ k) (L + 1) = 3 ^ l) :
    3 ^ min k l ∣ continuant (signature b (3 ^ k)) L := by
  apply common_divisor_dvd_continuant (term b (3 ^ k)) (signature b (3 ^ k))
    (fun n => signature_equation b (3 ^ k) n hb (by positivity)) hcop L
  · exact pow_dvd_pow 3 (min_le_left k l)
  · rw [hreturn]
    exact pow_dvd_pow 3 (min_le_right k l)

/-- The requested integer off-diagonal form, valid at every positive gap. -/
theorem reset_return_dvd_integer_transfer (b k l L : ℕ)
    (hstate : ResetState b k) (_hl : 0 < l) (_hL : 1 ≤ L)
    (hreturn : term b (3 ^ k) (L + 1) = 3 ^ l) :
    (3 : ℤ) ^ min k l ∣ transfer (signature b (3 ^ k)) L 1 0 := by
  rw [transfer_lower_left]
  exact_mod_cast
    (power_return_dvd_continuant b k l L hstate.1 hstate.2.2.2 hreturn)

lemma continuant_two (q : ℕ → ℕ) : continuant q 2 = 1 := by
  simp [continuant]

lemma continuant_three (q : ℕ → ℕ) : continuant q 3 = 1 + q 1 := by
  simp [continuant]

lemma continuant_pos (q : ℕ → ℕ) (L : ℕ) (hL : 0 < L) :
    0 < continuant q L := by
  induction L using Nat.twoStepInduction with
  | zero => omega
  | one => simp [continuant]
  | more n ih₀ ih₁ =>
    rw [continuant]
    have := ih₁ (by omega)
    omega

/-- Only internal divisors q_1,...,q_(L-2) affect B_L. -/
theorem continuant_congr_internal (q r : ℕ → ℕ) (L : ℕ)
    (h : ∀ i, 1 ≤ i → i + 2 ≤ L → q i = r i) :
    continuant q L = continuant r L := by
  induction L using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ =>
    cases n with
    | zero => simp [continuant]
    | succ n =>
      change continuant q (n + 1 + 1) + q (n + 1) * continuant q (n + 1) =
        continuant r (n + 1 + 1) + r (n + 1) * continuant r (n + 1)
      rw [ih₀ (fun i hi hb => h i hi (by omega)),
        ih₁ (fun i hi hb => h i hi (by omega)),
        h (n + 1) (by omega) (by omega)]

/-- The denominator contributes additional powers of three to the obstruction. -/
theorem power_return_denominator_dvd_continuant (b k l L r : ℕ) (hb : 0 < b)
    (hcop : b.Coprime (3 ^ k))
    (hreturn : term b (3 ^ k) (L + 1) = 3 ^ l)
    (hden : 3 ^ r ∣ denominator (signature b (3 ^ k)) L) :
    3 ^ min k (l + r) ∣ continuant (signature b (3 ^ k)) L := by
  apply scaled_common_divisor_dvd_continuant (term b (3 ^ k)) (signature b (3 ^ k))
    (fun n => signature_equation b (3 ^ k) n hb (by positivity)) hcop L
  · exact pow_dvd_pow 3 (min_le_left k (l + r))
  · apply (pow_dvd_pow 3 (min_le_right k (l + r))).trans
    rw [hreturn, pow_add]
    rw [mul_comm (3 ^ l) (3 ^ r)]
    exact mul_dvd_mul hden (dvd_refl (3 ^ l))

/-- For an actual final divisor-three reset, one extra factor of three is
available. The gap n+1 is arbitrary. -/
theorem final_three_return_dvd_continuant (b k l n : ℕ) (hb : 0 < b)
    (hcop : b.Coprime (3 ^ k))
    (hreturn : term b (3 ^ k) (n + 2) = 3 ^ l)
    (hlast : signature b (3 ^ k) n = 3) :
    3 ^ min k (l + 1) ∣ continuant (signature b (3 ^ k)) (n + 1) := by
  apply power_return_denominator_dvd_continuant b k l (n + 1) 1 hb hcop hreturn
  simp only [denominator, hlast, pow_one]
  exact dvd_mul_left 3 _

lemma continuant_le_succ (q : ℕ → ℕ) (n : ℕ) :
    continuant q n ≤ continuant q (n + 1) := by
  cases n with
  | zero => simp [continuant]
  | succ n => change continuant q (n + 1) ≤ continuant q (n + 1) + _; omega

/-- If the n internal divisors are at most Q, B_(n+2) ≤ (Q+1)^n.
The first and last divisors are unrestricted. -/
theorem continuant_bound (q : ℕ → ℕ) (Q n : ℕ)
    (hbound : ∀ i, 1 ≤ i → i ≤ n → q i ≤ Q) :
    continuant q (n + 2) ≤ (Q + 1) ^ n := by
  induction n with
  | zero => simp [continuant]
  | succ n ih =>
    have hi := ih (fun i hi hn => hbound i hi (by omega))
    have hq := hbound (n + 1) (by omega) (by omega)
    have hm := continuant_le_succ q (n + 1)
    calc
      continuant q (n + 1 + 2) =
          continuant q (n + 2) + q (n + 1) * continuant q (n + 1) := rfl
      _ ≤ (Q + 1) * continuant q (n + 2) := by nlinarith
      _ ≤ (Q + 1) * (Q + 1) ^ n := Nat.mul_le_mul_left _ hi
      _ = (Q + 1) ^ (n + 1) := by rw [pow_succ]; ring

theorem return_height_le_continuant (b k l L : ℕ) (hb : 0 < b)
    (hcop : b.Coprime (3 ^ k)) (hL : 0 < L)
    (hreturn : term b (3 ^ k) (L + 1) = 3 ^ l) :
    3 ^ min k l ≤ continuant (signature b (3 ^ k)) L :=
  Nat.le_of_dvd (continuant_pos _ L hL)
    (power_return_dvd_continuant b k l L hb hcop hreturn)

/-- Bounded internal divisors force a quantitative tradeoff between reset
height and return length. No bound on actual divisor words is assumed globally. -/
theorem bounded_internal_return (b k l n Q : ℕ) (hb : 0 < b)
    (hcop : b.Coprime (3 ^ k))
    (hreturn : term b (3 ^ k) (n + 3) = 3 ^ l)
    (hbound : ∀ i, 1 ≤ i → i ≤ n → signature b (3 ^ k) i ≤ Q) :
    3 ^ min k l ≤ (Q + 1) ^ n := by
  exact (return_height_le_continuant b k l (n + 2) hb hcop (by omega) hreturn).trans
    (continuant_bound _ Q n hbound)

/-- No positive-power return is possible after only one or two updates. -/
theorem power_return_gap_ge_three (b k l L : ℕ) (hb : 0 < b)
    (hk : 0 < k) (hl : 0 < l) (hcop : b.Coprime (3 ^ k)) (hL : 0 < L)
    (hreturn : term b (3 ^ k) (L + 1) = 3 ^ l) : 3 ≤ L := by
  have hd := power_return_dvd_continuant b k l L hb hcop hreturn
  have hthree : 3 ∣ continuant (signature b (3 ^ k)) L :=
    (show 3 ∣ 3 ^ min k l by
      simpa only [pow_one] using pow_dvd_pow (3 : ℕ) (show 1 ≤ min k l by omega)).trans hd
  by_contra hh
  have hs : L = 1 ∨ L = 2 := by omega
  rcases hs with rfl | rfl <;> norm_num [continuant] at hthree

/-- The word exhibited by the parent's checked 3-to-9 counterexample.
This file proves restrictions on arbitrary realizations, not that example again. -/
def exceptionalWord : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | 2 => 1
  | 3 => 5
  | 4 => 2
  | 5 => 1
  | 6 => 1
  | 7 => 5
  | 8 => 5
  | 9 => 1
  | 10 => 2
  | 11 => 1
  | 12 => 3
  | _ => 1

lemma exceptional_word_coefficients :
    continuant exceptionalWord 13 = 8238 ∧
    companion exceptionalWord 13 = 9532 ∧ denominator exceptionalWord 13 = 10500 := by
  norm_num [continuant, companion, denominator, exceptionalWord]

lemma exceptional_word_matrix :
    transfer exceptionalWord 13 = !![17391, 20124; 8238, 9532] := by
  rw [show 13 = 12 + 1 from rfl, transfer_entries]
  norm_num [continuant, companion, exceptionalWord]

/-- Merely the internal eleven divisors exclude two reset heights both ≥ 9;
even the first and last divisors need not agree with the exhibited word. -/
theorem exceptional_internal_word_height_cap (b k l : ℕ) (hb : 0 < b)
    (hcop : b.Coprime (3 ^ k)) (hreturn : term b (3 ^ k) 14 = 3 ^ l)
    (hword : ∀ i, 1 ≤ i → i ≤ 11 → signature b (3 ^ k) i = exceptionalWord i) :
    min k l ≤ 1 := by
  have heq : continuant (signature b (3 ^ k)) 13 = 8238 := by
    rw [continuant_congr_internal _ exceptionalWord 13 (fun i hi hn => hword i hi (by omega))]
    exact exceptional_word_coefficients.1
  have hd := power_return_dvd_continuant b k l 13 hb hcop hreturn
  rw [heq] at hd
  by_contra hn
  have h9 : 9 ∣ 8238 :=
    (show 9 ∣ 3 ^ min k l by
      simpa only [Nat.reducePow] using
        pow_dvd_pow (3 : ℕ) (show 2 ≤ min k l by omega)).trans hd
  norm_num at h9

/-- With the final divisor 3, this internal word can only start at c=3.
The conclusion is stronger than excluding the case k,l≥2. -/
theorem exceptional_reset_word_initial_exponent (b k l : ℕ) (hb : 0 < b)
    (hk : 0 < k) (hl : 0 < l) (hcop : b.Coprime (3 ^ k))
    (hreturn : term b (3 ^ k) 14 = 3 ^ l)
    (hword : ∀ i, 1 ≤ i → i ≤ 12 → signature b (3 ^ k) i = exceptionalWord i) :
    k = 1 := by
  have heq : continuant (signature b (3 ^ k)) 13 = 8238 := by
    rw [continuant_congr_internal _ exceptionalWord 13 (fun i hi hn => hword i hi (by omega))]
    exact exceptional_word_coefficients.1
  have hlast : signature b (3 ^ k) 12 = 3 := by
    simpa only [exceptionalWord] using hword 12 (by omega) (by omega)
  have hd := final_three_return_dvd_continuant b k l 12 hb hcop hreturn hlast
  rw [heq] at hd
  by_contra hn
  have h9 : 9 ∣ 8238 :=
    (show 9 ∣ 3 ^ min k (l + 1) by
      simpa only [Nat.reducePow] using
        pow_dvd_pow (3 : ℕ) (show 2 ≤ min k (l + 1) by omega)).trans hd
  norm_num at h9

/-- Under the reset window b<3c, the complete exhibited word has at most the
single power-to-power realization (b,c,f)=(8,3,9). This is a conditional
uniqueness result, and does not duplicate the parent's existence computation. -/
theorem exceptional_reset_word_unique (b k l : ℕ) (hstate : ResetState b k)
    (hl : 0 < l) (hreturn : term b (3 ^ k) 14 = 3 ^ l)
    (hword : ∀ i < 13, signature b (3 ^ k) i = exceptionalWord i) :
    b = 8 ∧ k = 1 ∧ l = 2 := by
  have hk : k = 1 := exceptional_reset_word_initial_exponent b k l hstate.1
    hstate.2.1 hl hstate.2.2.2 hreturn (fun i _ hi => hword i (by omega))
  have hmat := transfer_congr_prefix (signature b (3 ^ k)) exceptionalWord 13 hword
  have hB : continuant (signature b (3 ^ k)) 13 = 8238 := by
    rw [continuant_congr_internal _ exceptionalWord 13
      (fun i _ hn => hword i (by omega))]
    exact exceptional_word_coefficients.1
  have hD : companion (signature b (3 ^ k)) 13 = 9532 := by
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hmat
    rw [transfer_lower_right, exceptional_word_matrix] at hentry
    change (companion (signature b (3 ^ k)) 13 : ℤ) = (9532 : ℕ) at hentry
    exact Int.ofNat.inj hentry
  have hP : denominator (signature b (3 ^ k)) 13 = 10500 :=
    (denominator_congr_prefix _ exceptionalWord 13 hword).trans
      exceptional_word_coefficients.2.2
  have he := orbit_transfer_identity b (3 ^ k) 13 hstate.1 (by positivity)
  rw [hB, hD, hP, hreturn, hk] at he
  norm_num at he
  have hb : b < 9 := by simpa only [hk, pow_one, Nat.reduceMul] using hstate.2.2.1
  have hf : 3 ^ l ≤ 9 := by omega
  have hl₂ : l ≤ 2 := by
    by_contra hn
    have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ l by omega)
    norm_num at hp
    omega
  have hl' : l = 2 := by
    have hs : l = 1 ∨ l = 2 := by omega
    rcases hs with hs | hs
    · norm_num [hs] at he
      omega
    · exact hs
  norm_num [hl'] at he
  exact ⟨by omega, hk, hl'⟩

/-- For the constant-one word the transfer coefficient is Fibonacci. -/
lemma continuant_ones (L : ℕ) : continuant (fun _ => 1) L = Nat.fib L := by
  induction L using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ =>
    simp only [continuant, Nat.fib_add_two, ih₀, ih₁, one_mul, add_comm]

lemma fib_triple_succ (n : ℕ) :
    Nat.fib (3 * (n + 1)) = Nat.fib (n + 1) *
      (3 * Nat.fib n ^ 2 + 3 * Nat.fib n * Nat.fib (n + 1) +
        2 * Nat.fib (n + 1) ^ 2) := by
  rw [show 3 * (n + 1) = (2 * n + 1) + (n + 1) + 1 by omega, Nat.fib_add]
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega,
    Nat.fib_two_mul_add_one, Nat.fib_two_mul_add_two, Nat.fib_add_two]
  ring

lemma three_mul_fib_dvd_triple (n : ℕ) (h : 3 ∣ Nat.fib n) :
    3 * Nat.fib n ∣ Nat.fib (3 * n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [fib_triple_succ]
    have hf : 3 ∣ 3 * Nat.fib n ^ 2 + 3 * Nat.fib n * Nat.fib (n + 1) +
        2 * Nat.fib (n + 1) ^ 2 := by
      obtain ⟨x, hx⟩ := h
      refine ⟨Nat.fib n ^ 2 + 3 * Nat.fib n * x + 6 * x ^ 2, ?_⟩
      rw [hx]
      ring
    rw [mul_comm 3 (Nat.fib (n + 1))]
    exact mul_dvd_mul (dvd_refl _) hf

lemma power_three_dvd_fib (k : ℕ) : 3 ^ (k + 1) ∣ Nat.fib (4 * 3 ^ k) := by
  induction k with
  | zero => norm_num [Nat.fib]
  | succ k ih =>
    have hthree : 3 ∣ Nat.fib (4 * 3 ^ k) :=
      (show 3 ∣ 3 ^ (k + 1) by
        simpa only [pow_one] using pow_dvd_pow (3 : ℕ) (show 1 ≤ k + 1 by omega)).trans ih
    have hm : 3 * 3 ^ (k + 1) ∣ 3 * Nat.fib (4 * 3 ^ k) :=
      mul_dvd_mul (dvd_refl 3) ih
    have hd := hm.trans (three_mul_fib_dvd_triple _ hthree)
    convert hd using 1 <;> congr 1 <;> simp only [pow_succ] <;> ring

/-- Precise limitation of the necessary condition: for every exponent and
length threshold, bounded positive abstract words (all divisors 1) have a
longer coefficient divisible by that power. These are NOT claimed to be
signatures of actual recurrence returns. -/
theorem unbounded_abstract_words (k M : ℕ) :
    ∃ L, M < L ∧ 3 ^ k ∣ continuant (fun _ => 1) L := by
  let a := 4 * 3 ^ k
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a * (M + 1), by nlinarith, ?_⟩
  rw [continuant_ones]
  have hd : 3 ^ k ∣ Nat.fib a :=
    (pow_dvd_pow 3 (show k ≤ k + 1 by omega)).trans (power_three_dvd_fib k)
  exact hd.trans (Nat.fib_dvd a (a * (M + 1)) (dvd_mul_right a (M + 1)))

/-- The same obstruction persists for abstract words ending in divisor 3,
with every earlier divisor equal to 1. Realizability by the largest-factor
recurrence is an additional condition, absent from this algebraic example. -/
theorem unbounded_abstract_final_three_words (k M : ℕ) :
    ∃ L q, M < L ∧ q (L - 1) = 3 ∧
      (∀ i, i + 1 < L → q i = 1) ∧ 3 ^ k ∣ continuant q L := by
  obtain ⟨L, hL, hd⟩ := unbounded_abstract_words k (M + 1)
  let q : ℕ → ℕ := fun i => if i + 1 = L then 3 else 1
  refine ⟨L, q, by omega, ?_, ?_, ?_⟩
  · simp only [q, show L - 1 + 1 = L by omega, if_true]
  · intro i hi
    simp only [q, show i + 1 ≠ L by omega, if_false]
  · have he : continuant q L = continuant (fun _ => 1) L := by
      apply continuant_congr_internal
      intro i _ hi
      simp only [q, show i + 1 ≠ L by omega, if_false]
    rw [he]
    exact hd

#print axioms denominator_eq_prod
#print axioms transfer_entries
#print axioms integer_transfer_identity
#print axioms continuant_identity
#print axioms scaled_common_divisor_dvd_continuant
#print axioms common_divisor_dvd_continuant
#print axioms power_return_dvd_continuant
#print axioms reset_return_dvd_integer_transfer
#print axioms continuant_pos
#print axioms continuant_congr_internal
#print axioms power_return_denominator_dvd_continuant
#print axioms final_three_return_dvd_continuant
#print axioms continuant_bound
#print axioms bounded_internal_return
#print axioms power_return_gap_ge_three
#print axioms exceptional_word_coefficients
#print axioms exceptional_word_matrix
#print axioms exceptional_internal_word_height_cap
#print axioms exceptional_reset_word_initial_exponent
#print axioms exceptional_reset_word_unique
#print axioms continuant_ones
#print axioms power_three_dvd_fib
#print axioms unbounded_abstract_words
#print axioms unbounded_abstract_final_three_words

end A117339Continuant


namespace A117339Complexity
open A117339Return

lemma continuant_term_eq (a b n : ℕ) : A117339Continuant.term a b n=term a b n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_+_)=reduceSum (_+_)
    rw [h₀,h₁]

lemma continuant_signature_eq (a b n : ℕ) :
    A117339Continuant.signature a b n=signature a b n := by
  unfold A117339Continuant.signature signature
  rw [continuant_term_eq,continuant_term_eq]
  rfl

lemma shift (a b i n : ℕ) :
    term (term a b i) (term a b (i+1)) n=term a b (i+n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term]
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (_+_)=reduceSum (_+_)
    rw [h₀,h₁]
    simp [Nat.add_assoc]

lemma signature_shift (a b i n : ℕ) :
    signature (term a b i) (term a b (i+1)) n=signature a b (i+n) := by
  unfold signature
  rw [shift,shift]
  simp only [Nat.add_assoc]

def EventuallyPeriodic (a b : ℕ) : Prop :=
  ∃ start period : ℕ, 0 < period ∧ ∀ n ≥ start, term a b (n+period)=term a b n

lemma periodic_of_pair_repeat (a b i j : ℕ) (hij : i < j)
    (hzero : term a b i=term a b j)
    (hone : term a b (i+1)=term a b (j+1)) : EventuallyPeriodic a b := by
  refine ⟨i,j-i,by omega,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=i+m := ⟨n-i,by omega⟩
  have hidx : i+m+(j-i)=j+m := by omega
  rw [hidx,← shift a b j m,← shift a b i m,hzero,hone]

lemma bounded_visits_periodic (a b C : ℕ) (r : ℕ→ℕ) (hr : StrictMono r)
    (hbound : ∀ n, term a b (r n) < 3*C ∧ term a b (r n+1) ≤ C) :
    EventuallyPeriodic a b := by
  let coords : ℕ→Fin (3*C)×Fin (C+1) := fun n =>
    (⟨term a b (r n),(hbound n).1⟩,⟨term a b (r n+1),by have := (hbound n).2; omega⟩)
  obtain ⟨i,j,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite coords
  have hzero : term a b (r i)=term a b (r j) :=
    congrArg (fun p : Fin (3*C)×Fin (C+1) => p.1.val) heq
  have hone : term a b (r i+1)=term a b (r j+1) :=
    congrArg (fun p : Fin (3*C)×Fin (C+1) => p.2.val) heq
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact periodic_of_pair_repeat a b (r i) (r j) (hr hlt) hzero hone
  · exact periodic_of_pair_repeat a b (r j) (r i) (hr hlt) hzero.symm hone.symm

/-- An infinite increasing schedule of actual primitive power-three pairs
inside the divisor-three reset window. No FIRST-return condition is imposed. -/
def ResetSchedule (a b : ℕ) (r k : ℕ→ℕ) : Prop :=
  StrictMono r ∧ ∀ j, ResetState (term a b (r j)) (k j) ∧ term a b (r j+1)=3^(k j)

def returnGap (r : ℕ→ℕ) (j : ℕ) : ℕ := r (j+1)-r j

def returnCoefficient (a b : ℕ) (r : ℕ→ℕ) (j : ℕ) : ℕ :=
  A117339Continuant.continuant
    (A117339Continuant.signature (term a b (r j)) (term a b (r j+1))) (returnGap r j)

lemma scheduled_return (a b : ℕ) (r k : ℕ→ℕ) (hs : ResetSchedule a b r k) (j : ℕ) :
    term (term a b (r j)) (3^(k j)) (returnGap r j+1)=3^(k (j+1)) := by
  rw [← (hs.2 j).2,shift]
  have hidx : r j+(returnGap r j+1)=r (j+1)+1 := by
    have hh : r j < r (j+1) := hs.1 (by omega : j < j+1)
    unfold returnGap
    omega
  rw [hidx]
  exact (hs.2 (j+1)).2

lemma scheduled_gap_ge_three (a b : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k) (j : ℕ) : 3 ≤ returnGap r j := by
  have hh := scheduled_return a b r k hs j
  have hstate := (hs.2 j).1
  apply A117339Continuant.power_return_gap_ge_three (term a b (r j))
    (k j) (k (j+1)) (returnGap r j) hstate.1 hstate.2.1
    (hs.2 (j+1)).1.2.1 hstate.2.2.2
  · have hm : r j < r (j+1) := hs.1 (by omega : j < j+1)
    unfold returnGap
    omega
  · simpa only [continuant_term_eq] using hh

lemma adjacent_height_bound (a b C : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k) (j : ℕ) (hbound : returnCoefficient a b r j ≤ C) :
    3^(k j) ≤ C ∨ 3^(k (j+1)) ≤ C := by
  have hstate := (hs.2 j).1
  have hgap := scheduled_gap_ge_three a b r k hs j
  have hh := A117339Continuant.return_height_le_continuant
    (term a b (r j)) (k j) (k (j+1)) (returnGap r j)
    hstate.1 hstate.2.2.2 (by omega)
    (by simpa only [continuant_term_eq] using scheduled_return a b r k hs j)
  have hb := hbound
  unfold returnCoefficient at hb
  rw [(hs.2 j).2] at hb
  have hpow : 3^min (k j) (k (j+1)) ≤ C := hh.trans hb
  by_cases hle : k j ≤ k (j+1)
  · exact Or.inl (by simpa only [min_eq_left hle] using hpow)
  · exact Or.inr (by simpa only [min_eq_right (by omega : k (j+1) ≤ k j)] using hpow)

/-- It suffices that a bounded return continuant recurs arbitrarily late.
All the intervening return lengths and divisors may be unrestricted. -/
theorem recurrent_bounded_coefficients_periodic (a b C : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k)
    (hbound : ∀ N, ∃ j > N, returnCoefficient a b r j ≤ C) :
    EventuallyPeriodic a b := by
  have hheight : ∀ N, ∃ j > N, 3^(k j) ≤ C := by
    intro N
    obtain ⟨j,hj,hC⟩ := hbound N
    rcases adjacent_height_bound a b C r k hs j hC with hh|hh
    · exact ⟨j,hj,hh⟩
    · exact ⟨j+1,by omega,hh⟩
  obtain ⟨f,hf,hsmall⟩ := Nat.exists_strictMono_subsequence hheight
  apply bounded_visits_periodic a b C (r ∘ f) (hs.1.comp hf)
  intro n
  have hstate := (hs.2 (f n)).1
  have hvalue := (hs.2 (f n)).2
  have hc := hsmall n
  constructor
  · have hb := hstate.2.2.1
    change term a b (r (f n)) < 3*C
    omega
  · change term a b (r (f n)+1) ≤ C
    omega

/-- A uniform bound is a convenient special case; no scalar reset monotonicity
is used or inferred. -/
theorem bounded_return_coefficients_periodic (a b C : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k) (hbound : ∀ j, returnCoefficient a b r j ≤ C) :
    EventuallyPeriodic a b := by
  apply recurrent_bounded_coefficients_periodic a b C r k hs
  intro N
  exact ⟨N+1,by omega,hbound (N+1)⟩

#print axioms bounded_visits_periodic
#print axioms scheduled_gap_ge_three
#print axioms adjacent_height_bound
#print axioms bounded_return_coefficients_periodic

lemma return_word_coefficient_bound (a b L Q : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k) (j : ℕ)
    (hgap : returnGap r j ≤ L)
    (hdiv : ∀ i, 1 ≤ i → i+2 ≤ returnGap r j → signature a b (r j+i) ≤ Q) :
    returnCoefficient a b r j ≤ (Q+1)^L := by
  have hG := scheduled_gap_ge_three a b r k hs j
  have hlocal : ∀ i, 1 ≤ i → i ≤ returnGap r j-2 →
      A117339Continuant.signature (term a b (r j)) (term a b (r j+1)) i ≤ Q := by
    intro i hi hiG
    rw [continuant_signature_eq,signature_shift]
    exact hdiv i hi (by omega)
  have hc := A117339Continuant.continuant_bound
    (A117339Continuant.signature (term a b (r j)) (term a b (r j+1))) Q
    (returnGap r j-2) hlocal
  have hidx : returnGap r j-2+2=returnGap r j := by omega
  rw [hidx] at hc
  apply hc.trans
  apply Nat.pow_le_pow_right (by omega : 0 < Q+1)
  omega

/-- Uniform finite bounds on return lengths and INTERNAL divisors are enough.
The first and last divisors of each word are unrestricted. Bounds L,Q are
arbitrary parameters, not fixed small constants. -/
theorem bounded_return_words_periodic (a b L Q : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k)
    (hgap : ∀ j, returnGap r j ≤ L)
    (hdiv : ∀ j i, 1 ≤ i → i+2 ≤ returnGap r j → signature a b (r j+i) ≤ Q) :
    EventuallyPeriodic a b := by
  apply bounded_return_coefficients_periodic a b ((Q+1)^L) r k hs
  intro j
  exact return_word_coefficient_bound a b L Q r k hs j (hgap j) (hdiv j)

/-- Only cofinally many words need satisfy the same pair of complexity bounds;
all other excursions are unrestricted. -/
theorem recurrent_bounded_words_periodic (a b L Q : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k)
    (hwords : ∀ N, ∃ j > N, returnGap r j ≤ L ∧
      ∀ i, 1 ≤ i → i+2 ≤ returnGap r j → signature a b (r j+i) ≤ Q) :
    EventuallyPeriodic a b := by
  apply recurrent_bounded_coefficients_periodic a b ((Q+1)^L) r k hs
  intro N
  obtain ⟨j,hj,hgap,hdiv⟩ := hwords N
  exact ⟨j,hj,return_word_coefficient_bound a b L Q r k hs j hgap hdiv⟩

/-- Repetition of ONE INTERNAL divisor word at arbitrarily late scheduled
returns already forces periodicity. The first and last divisors may vary. -/
theorem recurrent_internal_word_periodic (a b L : ℕ) (r k q : ℕ→ℕ)
    (hs : ResetSchedule a b r k)
    (hword : ∀ N, ∃ j > N, returnGap r j=L ∧
      ∀ i, 1 ≤ i → i+2 ≤ L → signature a b (r j+i)=q i) :
    EventuallyPeriodic a b := by
  apply recurrent_bounded_coefficients_periodic a b
    (A117339Continuant.continuant q L) r k hs
  intro N
  obtain ⟨j,hj,hgap,hdiv⟩ := hword N
  refine ⟨j,hj,?_⟩
  unfold returnCoefficient
  rw [hgap]
  have heq : A117339Continuant.continuant
      (A117339Continuant.signature (term a b (r j)) (term a b (r j+1))) L =
      A117339Continuant.continuant q L := by
    apply A117339Continuant.continuant_congr_internal
    intro i hi hiL
    rw [continuant_signature_eq,signature_shift]
    exact hdiv i hi hiL
  exact heq.le

/-- Precise remaining obstruction: if a primitive reset schedule belongs to
a nonperiodic orbit, no uniform bound on its actual return continuants exists. -/
theorem nonperiodic_coefficients_unbounded (a b : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k) (hn : ¬ EventuallyPeriodic a b) :
    ∀ C, ∃ j, C < returnCoefficient a b r j := by
  intro C
  by_contra hh
  push Not at hh
  exact hn (bounded_return_coefficients_periodic a b C r k hs hh)

/-- A nonperiodic orbit with such an infinite schedule must violate every
pair of uniform gap and internal-divisor bounds. This does not prove either
bound, or the existence of a reset schedule for every initial orbit. -/
theorem nonperiodic_return_words_unbounded (a b : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k) (hn : ¬ EventuallyPeriodic a b) :
    ∀ L Q, (∃ j, L < returnGap r j) ∨
      ∃ j i, 1 ≤ i ∧ i+2 ≤ returnGap r j ∧ Q < signature a b (r j+i) := by
  intro L Q
  by_contra hh
  push Not at hh
  apply hn
  apply bounded_return_words_periodic a b L Q r k hs hh.1
  intro j i hi hiG
  exact hh.2 j i hi hiG

#print axioms bounded_return_words_periodic
#print axioms nonperiodic_coefficients_unbounded
#print axioms nonperiodic_return_words_unbounded


/-- On a nonperiodic scheduled orbit the return coefficients must tend to
infinity, not merely be unbounded. -/
theorem nonperiodic_coefficients_tend_to_infinity (a b : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k) (hn : ¬ EventuallyPeriodic a b) :
    ∀ C, ∃ N, ∀ j ≥ N, C < returnCoefficient a b r j := by
  intro C
  by_contra hh
  push Not at hh
  apply hn
  apply recurrent_bounded_coefficients_periodic a b C r k hs
  intro N
  obtain ⟨j,hj,hC⟩ := hh (N+1)
  exact ⟨j,by omega,hC⟩

/-- Every sufficiently late return in a nonperiodic scheduled orbit must
have either a long gap or an internal divisor above the chosen threshold. -/
theorem nonperiodic_return_complexity_escapes (a b : ℕ) (r k : ℕ→ℕ)
    (hs : ResetSchedule a b r k) (hn : ¬ EventuallyPeriodic a b) :
    ∀ L Q, ∃ N, ∀ j ≥ N, L < returnGap r j ∨
      ∃ i, 1 ≤ i ∧ i+2 ≤ returnGap r j ∧ Q < signature a b (r j+i) := by
  intro L Q
  obtain ⟨N,hN⟩ := nonperiodic_coefficients_tend_to_infinity a b r k hs hn ((Q+1)^L)
  refine ⟨N,?_⟩
  intro j hj
  by_contra hh
  push Not at hh
  have hb := return_word_coefficient_bound a b L Q r k hs j hh.1 hh.2
  have hc := hN j hj
  omega

#print axioms recurrent_bounded_coefficients_periodic
#print axioms recurrent_bounded_words_periodic
#print axioms recurrent_internal_word_periodic
#print axioms nonperiodic_coefficients_tend_to_infinity
#print axioms nonperiodic_return_complexity_escapes

end A117339Complexity
