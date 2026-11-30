import Mathlib

/-!
# Structural restrictions for OEIS A117339

Source: https://oeis.org/A117339 . The definitions below are copied exactly from
`statements/oeis-a117339.lean`, in a separate namespace to avoid importing the
open conjecture. The reduction-factor lemma follows the checked argument of
@ehsanmok and @vailKAKO in the R1 entry proof and entry-bound research file.
The largest-prime-factor recurrence is different from Conway's smallest-factor
recurrence studied by Guy, Khovanova and Salazar, arXiv:1207.5099.
-/

namespace A117339Research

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

#print axioms reduce_parity
#print axioms parity_period_three
#print axioms coprime_terms
#print axioms prime_growth_obstruction
#print axioms three_dvd_period
#print axioms three_cycle_fixed

end A117339Research
