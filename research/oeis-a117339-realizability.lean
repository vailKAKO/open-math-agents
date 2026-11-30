import Mathlib

/-!
# Actual-signature constraints for long A117339 returns

Source: https://oeis.org/A117339 . Exact recurrence definitions and foundational
lemmas are copied from frozen ../ReturnMap.lean, SHA-256
f2569e8bd2c4aaed210b2cf00a8a9812799c13b5835e413ca16426b65c0d501b.
The transfer foundation is copied from independently checked Continuant.lean,
SHA-256 96c476b5b9606928b006c27e337c983289a12ed8e35752a34ffb6e26f78d4558.
Neither frozen file is modified or imported. Reduction-factor credit is retained
to @ehsanmok and @vailKAKO. See the parent's RESEARCH.txt for the source audit and
antecedents in signature methods. Guy, Khovanova and Salazar (arXiv:1207.5099)
study a different, smallest-prime-factor recurrence. No novelty claim is made.

All gaps here are arbitrary unless an explicit finite witness or bound is given.
Exact powers of three are expressed by divisibility, without a valuation API.
-/

namespace A117339Realizability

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

lemma signature_equation (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    term a b (n+2) * signature a b n = term a b n + term a b (n+1) := by
  exact divisor_mul _ (by have := positive a b ha hb n; have := positive a b ha hb (n+1); omega)

def ResetState (b k : ℕ) : Prop :=
  0 < b ∧ 0 < k ∧ b < 3 * 3 ^ k ∧ b.Coprime (3 ^ k)

def continuant (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => continuant q (n + 1) + q n * continuant q n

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

def stepMatrix (q : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, (q : ℤ); 1, 1]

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

theorem power_return_dvd_continuant (b k l L : ℕ) (hb : 0 < b)
    (hcop : b.Coprime (3 ^ k))
    (hreturn : term b (3 ^ k) (L + 1) = 3 ^ l) :
    3 ^ min k l ∣ continuant (signature b (3 ^ k)) L := by
  apply common_divisor_dvd_continuant (term b (3 ^ k)) (signature b (3 ^ k))
    (fun n => signature_equation b (3 ^ k) n hb (by positivity)) hcop L
  · exact pow_dvd_pow 3 (min_le_left k l)
  · rw [hreturn]
    exact pow_dvd_pow 3 (min_le_right k l)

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

/-- Exact divisibility by the r-th power of three. -/
def ExactThree (r x : ℕ) : Prop := 3 ^ r ∣ x ∧ ¬ 3 ^ (r + 1) ∣ x

lemma three_pow_coprime (u r : ℕ) (hu : ¬ 3 ∣ u) : (3 ^ r).Coprime u :=
  ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hu).pow_left r

lemma exactThree_mul_unit (r x u : ℕ) (hu : ¬ 3 ∣ u) :
    ExactThree r (x * u) ↔ ExactThree r x := by
  constructor
  · intro h
    exact ⟨(three_pow_coprime u r hu).dvd_of_dvd_mul_right h.1,
      fun hd => h.2 (dvd_mul_of_dvd_left hd u)⟩
  · intro h
    exact ⟨dvd_mul_of_dvd_left h.1 u,
      fun hd => h.2 ((three_pow_coprime u (r + 1) hu).dvd_of_dvd_mul_right hd)⟩

lemma exactThree_pow (r : ℕ) : ExactThree r (3 ^ r) := by
  refine ⟨dvd_refl _, ?_⟩
  intro h
  have he := Nat.le_of_dvd (by positivity : 0 < 3 ^ r) h
  have hl : 3 ^ r < 3 ^ (r + 1) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr (by omega)
  omega

lemma exactThree_mul_pow (r l x : ℕ) (hx : ExactThree r x) :
    ExactThree (r + l) (x * 3 ^ l) := by
  constructor
  · rw [pow_add]
    exact mul_dvd_mul hx.1 (dvd_refl _)
  · intro hd
    have hh : 3 ^ (r + 1) * 3 ^ l ∣ x * 3 ^ l := by
      rw [← pow_add]
      convert hd using 1
      congr 1
      omega
    exact hx.2 ((Nat.mul_dvd_mul_iff_right (by positivity : 0 < 3 ^ l)).mp hh)

lemma exactThree_remove_high (r x y : ℕ) (h : ExactThree r (x + y))
    (hy : 3 ^ (r + 1) ∣ y) : ExactThree r x := by
  have hy' : 3 ^ r ∣ y := (pow_dvd_pow 3 (by omega : r ≤ r + 1)).trans hy
  exact ⟨(Nat.dvd_add_iff_left hy').mpr h.1, fun hd => h.2 (dvd_add hd hy)⟩

lemma exactThree_from_high_sum (r x y : ℕ) (hx : ExactThree r x)
    (hxy : 3 ^ (r + 1) ∣ x + y) : ExactThree r y := by
  have hxy' : 3 ^ r ∣ x + y := (pow_dvd_pow 3 (by omega : r ≤ r + 1)).trans hxy
  refine ⟨(Nat.dvd_add_iff_right hx.1).mpr hxy', ?_⟩
  intro hy
  exact hx.2 ((Nat.dvd_add_iff_left hy).mpr hxy)

def upperA (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => q n * continuant q n

def upperC (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => q n * companion q n

lemma transfer_upper_left (q : ℕ → ℕ) (L : ℕ) :
    transfer q L 0 0 = (upperA q L : ℤ) := by
  cases L with
  | zero => simp [transfer, upperA]
  | succ n => rw [transfer_entries]; rfl

lemma transfer_upper_right (q : ℕ → ℕ) (L : ℕ) :
    transfer q L 0 1 = (upperC q L : ℤ) := by
  cases L with
  | zero => simp [transfer, upperC]
  | succ n => rw [transfer_entries]; rfl

theorem first_coordinate_identity (b c L : ℕ) (hb : 0 < b) (hc : 0 < c) :
    denominator (signature b c) L * term b c L =
      upperA (signature b c) L * b + upperC (signature b c) L * c := by
  cases L with
  | zero => simp [denominator, upperA, upperC, term]
  | succ n =>
    have h := orbit_transfer_identity b c n hb hc
    change (denominator (signature b c) n * signature b c n) * term b c (n + 1) = _
    calc
      _ = signature b c n * (denominator (signature b c) n * term b c (n + 1)) := by ring
      _ = _ := by rw [h]; simp only [upperA, upperC]; ring

theorem transfer_determinant (q : ℕ → ℕ) (L : ℕ) :
    (transfer q L).det = (-1 : ℤ) ^ L * (denominator q L : ℤ) := by
  induction L with
  | zero => simp [transfer, denominator]
  | succ n ih =>
    rw [transfer, Matrix.det_mul, ih]
    have hN : (stepMatrix (q n)).det = -(q n : ℤ) := by
      simp [stepMatrix, Matrix.det_fin_two]
    rw [hN, denominator, Nat.cast_mul, pow_succ]
    ring

lemma scalar_determinant (q : ℕ → ℕ) (L : ℕ) :
    (upperA q L : ℤ) * (companion q L : ℤ) -
      (continuant q L : ℤ) * (upperC q L : ℤ) =
      (-1 : ℤ) ^ L * (denominator q L : ℤ) := by
  have h := transfer_determinant q L
  rw [Matrix.det_fin_two, transfer_upper_left, transfer_upper_right,
    transfer_lower_left, transfer_lower_right] at h
  simpa only [mul_comm] using h

lemma dvd_of_determinant (A B C D P L m : ℕ)
    (hdet : (A : ℤ) * D - (B : ℤ) * C = (-1 : ℤ) ^ L * P)
    (hAD : m ∣ A * D) (hBC : m ∣ B * C) : m ∣ P := by
  have hd : (m : ℤ) ∣ (A : ℤ) * D - (B : ℤ) * C :=
    dvd_sub (by exact_mod_cast hAD) (by exact_mod_cast hBC)
  rw [hdet] at hd
  exact Int.natCast_dvd_natCast.mp (((isUnit_neg_one : IsUnit (-1 : ℤ)).pow L).dvd_mul_left.mp hd)

/-- The exact-order conclusion is arithmetic, with both coordinate equations
and the signed determinant retained as explicit hypotheses. -/
theorem exact_matrix_return (A B C D P b e k l r L : ℕ)
    (hb : ¬ 3 ∣ b) (he : ¬ 3 ∣ e) (hrk : r < k) (hP : ExactThree r P)
    (hB : 3 ^ (r + 1) ∣ B)
    (hfirst : P * e = A * b + C * 3 ^ k)
    (hsecond : P * 3 ^ l = B * b + D * 3 ^ k)
    (hdet : (A : ℤ) * D - (B : ℤ) * C = (-1 : ℤ) ^ L * P) :
    ExactThree r A ∧ ¬ 3 ∣ D ∧
      (k ≠ l + r → ExactThree (min k (l + r)) B) := by
  have hpe : ExactThree r (P * e) := (exactThree_mul_unit r P e he).mpr hP
  rw [hfirst] at hpe
  have hC : 3 ^ (r + 1) ∣ C * 3 ^ k :=
    dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : r + 1 ≤ k)) C
  have hA : ExactThree r A := (exactThree_mul_unit r A b hb).mp
    (exactThree_remove_high r (A * b) (C * 3 ^ k) hpe hC)
  have hD : ¬ 3 ∣ D := by
    intro hd
    apply hP.2
    apply dvd_of_determinant A B C D P L (3 ^ (r + 1)) hdet
    · rw [pow_succ]
      exact mul_dvd_mul hA.1 hd
    · exact dvd_mul_of_dvd_left hB C
  refine ⟨hA, hD, ?_⟩
  intro hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left (by omega : k ≤ l + r)]
    have hlow : ExactThree k (D * 3 ^ k) := by
      rw [mul_comm]
      exact (exactThree_mul_unit k (3 ^ k) D hD).mpr (exactThree_pow k)
    have hhigh : 3 ^ (k + 1) ∣ B * b + D * 3 ^ k := by
      rw [← hsecond]
      have hh := (exactThree_mul_pow r l P hP).1
      exact (pow_dvd_pow 3 (by omega : k + 1 ≤ r + l)).trans hh
    have hsum : 3 ^ (k + 1) ∣ D * 3 ^ k + B * b := by simpa only [add_comm] using hhigh
    exact (exactThree_mul_unit k B b hb).mp
      (exactThree_from_high_sum k (D * 3 ^ k) (B * b) hlow hsum)
  · rw [min_eq_right (by omega : l + r ≤ k)]
    have hlow : ExactThree (l + r) (B * b + D * 3 ^ k) := by
      rw [← hsecond, add_comm l r]
      exact exactThree_mul_pow r l P hP
    have hhigh : 3 ^ (l + r + 1) ∣ D * 3 ^ k :=
      dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : l + r + 1 ≤ k)) D
    exact (exactThree_mul_unit (l + r) B b hb).mp
      (exactThree_remove_high (l + r) (B * b) (D * 3 ^ k) hlow hhigh)

lemma coprime_power_three_unit (b k : ℕ) (hk : 0 < k)
    (hcop : b.Coprime (3 ^ k)) : ¬ 3 ∣ b := by
  have h3 : 3 ∣ 3 ^ k := by
    simpa only [pow_one] using pow_dvd_pow (3 : ℕ) (show 1 ≤ k by omega)
  exact (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_right h3 hcop).symm

/-- Actual A117339 returns satisfy the proposed exact-order claim, with the
unequal-order decreasing case included. No window or first-return assumption
is needed. -/
theorem actual_return_exact_orders (b k l L r : ℕ) (hb : 0 < b)
    (hcop : b.Coprime (3 ^ k)) (hl : 0 < l) (hrk : r < k)
    (hreturn : term b (3 ^ k) (L + 1) = 3 ^ l)
    (hP : ExactThree r (denominator (signature b (3 ^ k)) L)) :
    ExactThree r (upperA (signature b (3 ^ k)) L) ∧
    ¬ 3 ∣ companion (signature b (3 ^ k)) L ∧
    (k ≠ l + r → ExactThree (min k (l + r)) (continuant (signature b (3 ^ k)) L)) := by
  have hbunit := coprime_power_three_unit b k (by omega) hcop
  have hecop := coprime_terms b (3 ^ k) hb (by positivity) hcop L
  rw [hreturn] at hecop
  have heunit := coprime_power_three_unit (term b (3 ^ k) L) l hl hecop
  have hB0 := power_return_denominator_dvd_continuant b k l L r hb hcop hreturn hP.1
  have hB : 3 ^ (r + 1) ∣ continuant (signature b (3 ^ k)) L :=
    (pow_dvd_pow 3 (by omega : r + 1 ≤ min k (l + r))).trans hB0
  apply exact_matrix_return _ _ _ _ _ b (term b (3 ^ k) L) k l r L
    hbunit heunit hrk hP hB
  · exact first_coordinate_identity b (3 ^ k) L hb (by positivity)
  · simpa only [hreturn] using orbit_transfer_identity b (3 ^ k) L hb (by positivity)
  · exact scalar_determinant _ L

/-- A nondecreasing primitive return with 0<r<k has EXACT order k in B_L. -/
theorem nondecreasing_return_exact_continuant (b k l L r : ℕ) (hb : 0 < b)
    (hcop : b.Coprime (3 ^ k)) (hr : 0 < r) (hrk : r < k) (hkl : k ≤ l)
    (hreturn : term b (3 ^ k) (L + 1) = 3 ^ l)
    (hP : ExactThree r (denominator (signature b (3 ^ k)) L)) :
    ExactThree k (continuant (signature b (3 ^ k)) L) := by
  have h := (actual_return_exact_orders b k l L r hb hcop (by omega) hrk hreturn hP).2.2
    (by omega)
  simpa only [min_eq_left (by omega : k ≤ l + r)] using h

lemma divisor_one_or_prime (s : ℕ) (hs : 2 ≤ s) :
    divisor s = 1 ∨ (divisor s).Prime := by
  by_cases hp : s.Prime
  · left; simp [divisor, hp]
  · right
    have hne : s.primeFactorsList ≠ [] := by
      simpa [Nat.primeFactorsList_eq_nil] using (show s ≠ 0 ∧ s ≠ 1 by omega)
    simpa [divisor, hp, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne] using
      Nat.prime_of_mem_primeFactorsList (List.getLast_mem hne)

lemma signature_one_or_prime (b c n : ℕ) (hb : 0 < b) (hc : 0 < c) :
    signature b c n = 1 ∨ (signature b c n).Prime :=
  divisor_one_or_prime _ (by
    have := positive b c hb hc n
    have := positive b c hb hc (n + 1)
    omega)

def threeCount (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => threeCount q n + if q n = 3 then 1 else 0

/-- Every factor 3 in the actual denominator counts exactly one divisor-three
update, because every signature entry is either one or a prime. -/
theorem denominator_exact_threeCount (b c L : ℕ) (hb : 0 < b) (hc : 0 < c) :
    ExactThree (threeCount (signature b c) L) (denominator (signature b c) L) := by
  induction L with
  | zero => exact exactThree_pow 0
  | succ n ih =>
    by_cases hq : signature b c n = 3
    · simp only [threeCount, denominator, hq, if_true]
      simpa only [pow_one] using exactThree_mul_pow (threeCount (signature b c) n) 1 _ ih
    · have hunit : ¬ 3 ∣ signature b c n := by
        rcases signature_one_or_prime b c n hb hc with hone | hp
        · simp only [hone]; norm_num
        · intro hd
          exact hq ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp hd).symm
      simp only [threeCount, denominator, hq, if_false, add_zero]
      exact (exactThree_mul_unit _ _ _ hunit).mpr ih

/-- A word-filter version requiring no externally supplied valuation certificate:
count the actual divisor-three updates, and compare that count with k. -/
theorem nondecreasing_return_exact_by_count (b k l n : ℕ) (hb : 0 < b)
    (hcop : b.Coprime (3 ^ k)) (hkl : k ≤ l)
    (hreturn : term b (3 ^ k) (n + 2) = 3 ^ l)
    (hlast : signature b (3 ^ k) n = 3)
    (hcount : threeCount (signature b (3 ^ k)) (n + 1) < k) :
    ExactThree k (continuant (signature b (3 ^ k)) (n + 1)) := by
  apply nondecreasing_return_exact_continuant b k l (n + 1)
    (threeCount (signature b (3 ^ k)) (n + 1)) hb hcop
  · simp only [threeCount, hlast, if_true]
    omega
  · exact hcount
  · exact hkl
  · exact hreturn
  · exact denominator_exact_threeCount b (3 ^ k) (n + 1) hb (by positivity)

/-- Odd divisor-three output at update index i (the output is term(i+2)). -/
def OddReset (b c i : ℕ) : Prop :=
  signature b c i = 3 ∧ term b c (i + 2) % 2 = 1

def FirstOddReturn (b c L : ℕ) : Prop :=
  0 < L ∧ OddReset b c (L - 1) ∧ ∀ i < L - 1, ¬ OddReset b c i

lemma firstOddReturn_unique (a b L M : ℕ) (hL : FirstOddReturn a b L)
    (hM : FirstOddReturn a b M) : L = M := by
  have hLp := hL.1
  have hMp := hM.1
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact hM.2.2 (L - 1) (by omega) hL.2.1
  · exact hL.2.2 (M - 1) (by omega) hM.2.1

def evenThreeCount (b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => evenThreeCount b c n +
      if signature b c n = 3 ∧ term b c (n + 2) % 2 = 0 then 1 else 0

lemma first_odd_earlier_three_even (b c L i : ℕ) (hfirst : FirstOddReturn b c L)
    (hi : i < L - 1) (hq : signature b c i = 3) : term b c (i + 2) % 2 = 0 := by
  have hm := Nat.mod_lt (term b c (i + 2)) (by decide : 0 < 2)
  have hn := hfirst.2.2 i hi
  unfold OddReset at hn
  omega

lemma only_two_three_factors (s : ℕ) (hs : 0 < s)
    (hf : ∀ p, p.Prime → p ∣ s → p = 2 ∨ p = 3) :
    ∃ a h, s = 2 ^ a * 3 ^ h := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hone : s = 1
    · exact ⟨0, 0, by simp [hone]⟩
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hone
    have hmpos : 0 < s / p := Nat.div_pos (Nat.le_of_dvd hs hd) hp.pos
    have hmlt : s / p < s := Nat.div_lt_self hs hp.one_lt
    obtain ⟨a, h, hm⟩ := ih (s / p) hmlt hmpos
      (fun q hq hqd => hf q hq (hqd.trans (Nat.div_dvd_of_dvd hd)))
    have he : s / p * p = s := Nat.div_mul_cancel hd
    rcases hf p hp hd with rfl | rfl
    · refine ⟨a + 1, h, ?_⟩
      rw [← he, hm, pow_succ]
      ring
    · refine ⟨a, h + 1, ?_⟩
      rw [← he, hm, pow_succ]
      ring

/-- Actual even three-divisions have exactly the advertised smooth form,
with a positive power of two. -/
theorem even_three_output_smooth (a b n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hq : signature a b n = 3) (heven : term a b (n + 2) % 2 = 0) :
    ∃ u v, 0 < u ∧ term a b (n + 2) = 2 ^ u * 3 ^ v := by
  have hs : 2 ≤ term a b n + term a b (n + 1) := by
    have := positive a b ha hb n
    have := positive a b ha hb (n + 1)
    omega
  have hnp : ¬ (term a b n + term a b (n + 1)).Prime := by
    intro hp
    simp [signature, divisor, hp] at hq
  have hf : ∀ p, p.Prime → p ∣ term a b (n + 2) → p = 2 ∨ p = 3 := by
    intro p hp hd
    have hd' : p ∣ term a b n + term a b (n + 1) := hd.trans (reduce_dvd _ hs)
    have hle := factor_le_divisor _ hs hnp p hp hd'
    change p ≤ signature a b n at hle
    rw [hq] at hle
    have := hp.two_le
    omega
  obtain ⟨u, v, huv⟩ := only_two_three_factors _ (positive a b ha hb (n + 2)) hf
  refine ⟨u, v, ?_, huv⟩
  by_contra hu
  have hu0 : u = 0 := by omega
  rw [huv, hu0] at heven
  simp [Nat.pow_mod] at heven

lemma even_positions_same_phase (a b i j : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hbodd : b % 2 = 1) (hi : term a b i % 2 = 0) (hj : term a b j % 2 = 0) :
    i % 3 = j % 3 := by
  have hi' := parity_mod_three a b ha hb i
  have hj' := parity_mod_three a b ha hb j
  have hstep := parity_step a b 0 ha hb
  have hib := Nat.mod_lt i (by decide : 0 < 3)
  have hjb := Nat.mod_lt j (by decide : 0 < 3)
  interval_cases him : i % 3 <;> interval_cases hjm : j % 3 <;>
    simp only [term] at hi' hj' hstep <;> omega

/-- All intermediate three-divisions before a first odd reset occupy the same
parity phase; their index differences are multiples of three. -/
theorem first_odd_even_three_spacing (b k L i j : ℕ) (hb : 0 < b)
    (hfirst : FirstOddReturn b (3 ^ k) L) (hi : i < L - 1) (hj : j < L - 1)
    (hqi : signature b (3 ^ k) i = 3) (hqj : signature b (3 ^ k) j = 3) :
    i % 3 = j % 3 := by
  have hei := first_odd_earlier_three_even b (3 ^ k) L i hfirst hi hqi
  have hej := first_odd_earlier_three_even b (3 ^ k) L j hfirst hj hqj
  have hphase := even_positions_same_phase b (3 ^ k) (i + 2) (j + 2)
    hb (by positivity) (by simp [Nat.pow_mod]) hei hej
  omega

lemma threeCount_eq_even_of_no_odd (b c n : ℕ)
    (h : ∀ i < n, signature b c i = 3 → term b c (i + 2) % 2 = 0) :
    threeCount (signature b c) n = evenThreeCount b c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [threeCount, evenThreeCount, ih (fun i hi => h i (by omega))]
    by_cases hq : signature b c n = 3
    · simp only [hq, h n (by omega) hq, and_self, if_true]
    · simp only [hq, false_and, if_false]

theorem first_odd_count_decomposition (b c L : ℕ) (h : FirstOddReturn b c L) :
    threeCount (signature b c) L = evenThreeCount b c L + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := h.1; omega : L ≠ 0)
  have hlast : OddReset b c n := by simpa only [Nat.succ_sub_one] using h.2.1
  have hprefix : threeCount (signature b c) n = evenThreeCount b c n :=
    threeCount_eq_even_of_no_odd b c n (fun i hi hq =>
      first_odd_earlier_three_even b c (n + 1) i h (by omega) hq)
  simp only [threeCount, evenThreeCount, hlast.1, hlast.2, hprefix,
    one_ne_zero, and_false, if_false, if_true, add_zero]

/-- In the complementary regime there are at least k-1 actual even events;
this is a count identity, not an upper bound on their number. -/
theorem many_divisors_mean_many_even_events (b c L k : ℕ)
    (hfirst : FirstOddReturn b c L) (hcount : k ≤ threeCount (signature b c) L) :
    k ≤ evenThreeCount b c L + 1 := by
  rwa [first_odd_count_decomposition b c L hfirst] at hcount

lemma term_shift (a b n m : ℕ) :
    term (term a b n) (term a b (n + 1)) m = term a b (n + m) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [term]
  | one => rfl
  | more m ih₀ ih₁ =>
    change reduceSum (term (term a b n) (term a b (n + 1)) m +
      term (term a b n) (term a b (n + 1)) (m + 1)) =
      reduceSum (term a b (n + m) + term a b (n + m + 1))
    rw [ih₀, ih₁, Nat.add_assoc]

lemma oddReset_shift (a b n m : ℕ) :
    OddReset (term a b n) (term a b (n + 1)) m ↔ OddReset a b (n + m) := by
  simp only [OddReset, signature, term_shift, Nat.add_assoc]

lemma firstOddReturn_shift (a b n L : ℕ) (hn : n < L)
    (hfirst : FirstOddReturn a b L) :
    FirstOddReturn (term a b n) (term a b (n + 1)) (L - n) := by
  refine ⟨by omega, ?_, ?_⟩
  · apply (oddReset_shift a b n (L - n - 1)).mpr
    simpa only [show n + (L - n - 1) = L - 1 by omega] using hfirst.2.1
  · intro i hi ho
    exact hfirst.2.2 (n + i) (by omega) ((oddReset_shift a b n i).mp ho)

lemma term_period_of_pair (a b p : ℕ) (h₀ : term a b p = a)
    (h₁ : term a b (p + 1) = b) (n : ℕ) : term a b (n + p) = term a b n := by
  have h := term_shift a b p n
  rw [h₀, h₁] at h
  simpa only [add_comm] using h.symm

lemma periodic_nat_mod (f : ℕ → ℕ) (p : ℕ) (hp : 0 < p)
    (hper : ∀ n, f (n + p) = f n) (n : ℕ) : f n = f (n % p) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p
    · rw [Nat.mod_eq_of_lt hn]
    have he : n = (n - p) + p := by omega
    calc
      f n = f (n - p) := by conv_lhs => rw [he]; exact hper (n - p)
      _ = f ((n - p) % p) := ih (n - p) (by omega)
      _ = f (n % p) := by conv_rhs => rw [he]; simp

lemma seven_four_cycle_pair : term 7 4 6 = 7 ∧ term 7 4 7 = 4 := by
  decide +kernel

/-- The known six-cycle has no odd divisor-three reset at any future time. -/
theorem seven_four_no_odd_reset (n : ℕ) : ¬ OddReset 7 4 n := by
  have hper (i : ℕ) : term 7 4 (i + 6) = term 7 4 i :=
    term_period_of_pair 7 4 6 seven_four_cycle_pair.1 seven_four_cycle_pair.2 i
  have hmod (i : ℕ) := periodic_nat_mod (term 7 4) 6 (by decide) hper i
  have hsmall : ∀ i < 6, ¬ OddReset 7 4 i := by
    intro i hi
    interval_cases i <;> unfold OddReset <;> decide +kernel
  intro hn
  apply hsmall (n % 6) (Nat.mod_lt _ (by decide))
  unfold OddReset signature at hn ⊢
  rw [hmod n, hmod (n + 1), hmod (n + 2)] at hn
  rw [hmod (n % 6), hmod (n % 6 + 1), hmod (n % 6 + 2)]
  simpa only [Nat.add_mod, Nat.mod_mod] using hn

/-- There is no unconditional upper bound on the number of even events before
an odd reset: this actual cycle has arbitrarily late even events and no odd
reset. A finite first-return existence hypothesis is therefore essential. -/
theorem arbitrarily_late_even_three_events (M : ℕ) :
    ∃ n, M < n ∧ signature 7 4 n = 3 ∧ term 7 4 (n + 2) = 4 := by
  have hper (i : ℕ) : term 7 4 (i + 6) = term 7 4 i :=
    term_period_of_pair 7 4 6 seven_four_cycle_pair.1 seven_four_cycle_pair.2 i
  have hmod (i : ℕ) := periodic_nat_mod (term 7 4) 6 (by decide) hper i
  refine ⟨6 * M + 5, by omega, ?_, ?_⟩
  · unfold signature
    rw [hmod (6 * M + 5), hmod (6 * M + 5 + 1)]
    norm_num [Nat.add_mod, Nat.mul_mod]
    decide +kernel
  · rw [hmod (6 * M + 5 + 2)]
    norm_num [Nat.add_mod, Nat.mul_mod]
    decide +kernel

/-- Reaching this cycle state is incompatible with any specified later odd
reset. This theorem applies at any position in an orbit. -/
theorem future_odd_reset_avoids_seven_four (a b n m : ℕ) (hm : n ≤ m)
    (hodd : OddReset a b m) : ¬ (term a b n = 7 ∧ term a b (n + 1) = 4) := by
  intro hpair
  have ho : OddReset (term a b n) (term a b (n + 1)) (m - n) := by
    apply (oddReset_shift a b n (m - n)).mpr
    simpa only [Nat.add_sub_of_le hm] using hodd
  rw [hpair.1, hpair.2] at ho
  exact seven_four_no_odd_reset (m - n) ho

/-- Even an admissible odd reset state may never have another odd reset.
This example enters the known six-cycle, so existence cannot be assumed. -/
theorem reset_state_without_future_odd : ResetState 1 1 ∧ ∀ n, ¬ OddReset 1 3 n := by
  refine ⟨?_, ?_⟩
  · unfold ResetState
    decide +kernel
  · intro n hn
    by_cases hsmall : n < 4
    · have hno : ¬ OddReset 1 3 n := by
        interval_cases n <;> unfold OddReset <;> decide +kernel
      exact hno hn
    · have hpair : term 1 3 4 = 7 ∧ term 1 3 5 = 4 := by decide +kernel
      exact future_odd_reset_avoids_seven_four 1 3 4 n (by omega) hn hpair

lemma coprime_not_both_dvd (x y p : ℕ) (hcop : x.Coprime y) (hp : 1 < p)
    (hx : p ∣ x) (hy : p ∣ y) : False := by
  have h := Nat.dvd_gcd hx hy
  rw [hcop.gcd_eq_one] at h
  have := Nat.le_of_dvd (by decide : 0 < 1) h
  omega

/-- A primitive even divisor-three event supplies all the small-tail
hypotheses automatically; the neighbor is odd and a unit modulo three. -/
theorem even_three_neighbor_constraints (a b n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (hq : signature a b n = 3)
    (heven : term a b (n + 2) % 2 = 0) :
    0 < term a b (n + 1) ∧ term a b (n + 1) < 3 * term a b (n + 2) ∧
    term a b (n + 1) % 2 = 1 ∧ ¬ 3 ∣ term a b (n + 1) := by
  have hpos := positive a b ha hb n
  have hpos' := positive a b ha hb (n + 1)
  have he := signature_equation a b n ha hb
  rw [hq] at he
  have hcop₀ := coprime_terms a b ha hb hcop n
  have hcop₁ := coprime_terms a b ha hb hcop (n + 1)
  refine ⟨hpos', by omega, ?_, ?_⟩
  · have hmod := Nat.mod_lt (term a b (n + 1)) (by decide : 0 < 2)
    by_contra hh
    have h₂ : 2 ∣ term a b (n + 1) := Nat.dvd_of_mod_eq_zero (by omega)
    exact coprime_not_both_dvd _ _ 2 hcop₁ (by decide) h₂ (Nat.dvd_of_mod_eq_zero heven)
  · intro hd
    have hsum : 3 ∣ term a b n + term a b (n + 1) := by
      rw [← he]; exact dvd_mul_left 3 _
    have hd₀ := (Nat.dvd_add_iff_left hd).mpr hsum
    exact coprime_not_both_dvd _ _ 3 hcop₀ (by decide) hd₀ hd

lemma small_even_tail_cases (b c : ℕ) (hc : c = 2 ∨ c = 4)
    (hb : 0 < b) (hbound : b < 3 * c) (hodd : b % 2 = 1) (hunit : ¬ 3 ∣ b) :
    (b = 7 ∧ c = 4) ∨ ∃ d, 0 < d ∧ d ≤ 4 ∧
      FirstOddReturn b c d ∧ term b c (d + 1) = 3 := by
  have hmod : b % 3 ≠ 0 := fun h => hunit (Nat.dvd_of_mod_eq_zero h)
  have hcases : (b = 1 ∧ c = 2) ∨ (b = 5 ∧ c = 2) ∨ (b = 1 ∧ c = 4) ∨
      (b = 5 ∧ c = 4) ∨ (b = 7 ∧ c = 4) ∨ (b = 11 ∧ c = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨1, by decide, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    | exact Or.inr ⟨2, by decide, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    | exact Or.inr ⟨4, by decide, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩

/-- A first odd return from a primitive even reset of size 2 or 4 must occur
within four updates. The alternative six-cycle is excluded by existence of
that return, rather than silently assuming every orbit has an odd reset. -/
theorem small_even_first_odd_gap_le_four (b c L : ℕ) (hc : c = 2 ∨ c = 4)
    (hb : 0 < b) (hbound : b < 3 * c) (hodd : b % 2 = 1) (hunit : ¬ 3 ∣ b)
    (hfirst : FirstOddReturn b c L) : L ≤ 4 := by
  rcases small_even_tail_cases b c hc hb hbound hodd hunit with htrap | ⟨d, hd, hd4, ho, _hv⟩
  · rcases htrap with ⟨rfl, rfl⟩
    exact False.elim (seven_four_no_odd_reset _ hfirst.2.1)
  · by_contra hn
    exact hfirst.2.2 (d - 1) (by omega) ho.2.1

theorem small_even_first_odd_value_three (b c L : ℕ) (hc : c = 2 ∨ c = 4)
    (hb : 0 < b) (hbound : b < 3 * c) (hodd : b % 2 = 1) (hunit : ¬ 3 ∣ b)
    (hfirst : FirstOddReturn b c L) : term b c (L + 1) = 3 := by
  rcases small_even_tail_cases b c hc hb hbound hodd hunit with
      htrap | ⟨d, _hd, _hd4, ho, hv⟩
  · rcases htrap with ⟨rfl, rfl⟩
    exact False.elim (seven_four_no_odd_reset _ hfirst.2.1)
  · rw [firstOddReturn_unique b c L d hfirst ho]
    exact hv

/-- A small even divisor-three event anywhere before a first odd return leaves
at most four further updates. This is an actual arbitrary-excursion theorem. -/
theorem small_even_event_forces_odd_tail (a b n L : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (hfirst : FirstOddReturn a b L) (hn : n < L - 1)
    (hq : signature a b n = 3) (hsmall : term a b (n + 2) = 2 ∨ term a b (n + 2) = 4) :
    L ≤ n + 5 := by
  have heven : term a b (n + 2) % 2 = 0 := by rcases hsmall with h | h <;> simp [h]
  obtain ⟨hpos, hbound, hodd, hunit⟩ := even_three_neighbor_constraints a b n ha hb hcop hq heven
  rcases small_even_tail_cases (term a b (n + 1)) (term a b (n + 2))
      hsmall hpos hbound hodd hunit with htrap | ⟨d, hd, hd4, ho, _hv⟩
  · have hbad := future_odd_reset_avoids_seven_four a b (n + 1) (L - 1) (by omega) hfirst.2.1
    exact False.elim (hbad htrap)
  · have ho' := (oddReset_shift a b (n + 1) (d - 1)).mp ho.2.1
    by_contra hfail
    exact hfirst.2.2 (n + 1 + (d - 1)) (by omega) ho'

/-- Small even events force exponent loss: at any position before a finite
first odd return, an even divisor-three output 2 or 4 forces final value 3. -/
theorem small_even_event_forces_value_three (a b n L : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (hfirst : FirstOddReturn a b L) (hn : n < L - 1)
    (hq : signature a b n = 3) (hsmall : term a b (n + 2) = 2 ∨ term a b (n + 2) = 4) :
    term a b (L + 1) = 3 := by
  have heven : term a b (n + 2) % 2 = 0 := by rcases hsmall with h | h <;> simp [h]
  obtain ⟨hpos, hbound, hodd, hunit⟩ := even_three_neighbor_constraints a b n ha hb hcop hq heven
  have hpost := firstOddReturn_shift a b (n + 1) L (by omega) hfirst
  have hval := small_even_first_odd_value_three (term a b (n + 1)) (term a b (n + 2))
    (L - (n + 1)) hsmall hpos hbound hodd hunit hpost
  rw [term_shift] at hval
  simpa only [show n + 1 + (L - (n + 1) + 1) = L + 1 by omega] using hval

theorem small_even_event_forces_exponent_one (a b n L l : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (hfirst : FirstOddReturn a b L) (hn : n < L - 1) (hq : signature a b n = 3)
    (hsmall : term a b (n + 2) = 2 ∨ term a b (n + 2) = 4)
    (hreturn : term a b (L + 1) = 3 ^ l) : l = 1 := by
  have h := small_even_event_forces_value_three a b n L ha hb hcop hfirst hn hq hsmall
  rw [hreturn] at h
  apply Nat.pow_right_injective (by decide : 2 ≤ 3)
  simpa only [pow_one] using h

/-- Therefore a nondecreasing first return from height at least 9 has only
large (at least 6) even divisor-three outputs before its final odd reset. -/
theorem nondecreasing_first_return_even_outputs_ge_six (b k l L : ℕ)
    (hb : 0 < b) (hk : 2 ≤ k) (hcop : b.Coprime (3 ^ k)) (hkl : k ≤ l)
    (hfirst : FirstOddReturn b (3 ^ k) L)
    (hreturn : term b (3 ^ k) (L + 1) = 3 ^ l) :
    ∀ n < L - 1, signature b (3 ^ k) n = 3 → 6 ≤ term b (3 ^ k) (n + 2) := by
  intro n hn hq
  have heven := first_odd_earlier_three_even b (3 ^ k) L n hfirst hn hq
  have hpos := positive b (3 ^ k) hb (by positivity) (n + 2)
  by_contra hh
  have hsmall : term b (3 ^ k) (n + 2) = 2 ∨ term b (3 ^ k) (n + 2) = 4 := by omega
  have hl := small_even_event_forces_exponent_one b (3 ^ k) n L l hb (by positivity)
    hcop hfirst hn hq hsmall hreturn
  omega

/-- A finite, kernel-checked certificate for primitive post-even states of
size at most eight. The cycle alternative includes its odd-reset-free prefix. -/
lemma small_even_eight_certificate (b c : ℕ) (hc : c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8)
    (hb : 0 < b) (hbound : b < 3 * c) (hodd : b % 2 = 1) (hunit : ¬ 3 ∣ b) :
    (∃ d, d ≤ 17 ∧ FirstOddReturn b c d ∧ term b c (d + 1) ≤ 9) ∨
    (∃ p, (term b c p = 7 ∧ term b c (p + 1) = 4) ∧ ∀ i < p, ¬ OddReset b c i) := by
  have hmod : b % 3 ≠ 0 := fun h => hunit (Nat.dvd_of_mod_eq_zero h)
  rcases hc with rfl | rfl | rfl | rfl
  · have hcases : b = 1 ∨ b = 5 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl ⟨4, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inl ⟨2, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
  · have hcases : b = 1 ∨ b = 5 ∨ b = 7 ∨ b = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨2, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inl ⟨1, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inr ⟨0, by decide +kernel,
        by unfold OddReset; decide +kernel⟩
    · exact Or.inl ⟨4, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
  · have hcases : b = 1 ∨ b = 5 ∨ b = 7 ∨ b = 11 ∨ b = 13 ∨ b = 17 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨18, by decide +kernel,
        by unfold OddReset; decide +kernel⟩
    · exact Or.inl ⟨7, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inr ⟨18, by decide +kernel,
        by unfold OddReset; decide +kernel⟩
    · exact Or.inr ⟨9, by decide +kernel,
        by unfold OddReset; decide +kernel⟩
    · exact Or.inl ⟨14, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inl ⟨7, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
  · have hcases : b = 1 ∨ b = 5 ∨ b = 7 ∨ b = 11 ∨ b = 13 ∨ b = 17 ∨ b = 19 ∨ b = 23 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨1, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inl ⟨11, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inl ⟨14, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inl ⟨2, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inl ⟨14, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inl ⟨17, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inl ⟨1, by decide,
        by unfold FirstOddReturn OddReset; decide +kernel, by decide +kernel⟩
    · exact Or.inr ⟨6, by decide +kernel,
        by unfold OddReset; decide +kernel⟩

lemma no_odd_reset_before_trap (b c p : ℕ)
    (hpair : term b c p = 7 ∧ term b c (p + 1) = 4)
    (hprefix : ∀ i < p, ¬ OddReset b c i) : ∀ i, ¬ OddReset b c i := by
  intro i ho
  by_cases hi : i < p
  · exact hprefix i hi ho
  · exact future_odd_reset_avoids_seven_four b c p i (by omega) ho hpair

lemma small_even_first_tail_eight (b c L : ℕ) (hc : c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8)
    (hb : 0 < b) (hbound : b < 3 * c) (hodd : b % 2 = 1) (hunit : ¬ 3 ∣ b)
    (hfirst : FirstOddReturn b c L) : L ≤ 17 ∧ term b c (L + 1) ≤ 9 := by
  rcases small_even_eight_certificate b c hc hb hbound hodd hunit with
      ⟨d, hd, hdfirst, hval⟩ | ⟨p, hpair, hprefix⟩
  · rw [firstOddReturn_unique b c L d hfirst hdfirst]
    exact ⟨hd, hval⟩
  · exact False.elim (no_odd_reset_before_trap b c p hpair hprefix _ hfirst.2.1)

/-- At arbitrary excursion positions, an even three-output at most eight
forces the first odd reset to have value at most nine and to be within
seventeen further updates. -/
theorem even_event_le_eight_forces_small_return (a b n L : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (hfirst : FirstOddReturn a b L) (hn : n < L - 1)
    (hq : signature a b n = 3) (hsmall : term a b (n + 2) ≤ 8) :
    L ≤ n + 18 ∧ term a b (L + 1) ≤ 9 := by
  have heven := first_odd_earlier_three_even a b L n hfirst hn hq
  have hposc := positive a b ha hb (n + 2)
  have hc : term a b (n + 2) = 2 ∨ term a b (n + 2) = 4 ∨
      term a b (n + 2) = 6 ∨ term a b (n + 2) = 8 := by omega
  obtain ⟨hpos, hbound, hodd, hunit⟩ := even_three_neighbor_constraints a b n ha hb hcop hq heven
  have hpost := firstOddReturn_shift a b (n + 1) L (by omega) hfirst
  have ht := small_even_first_tail_eight (term a b (n + 1)) (term a b (n + 2))
    (L - (n + 1)) hc hpos hbound hodd hunit hpost
  have hgap := ht.1
  have hval := ht.2
  rw [term_shift] at hval
  refine ⟨by omega, ?_⟩
  simpa only [show n + 1 + (L - (n + 1) + 1) = L + 1 by omega] using hval

theorem even_event_le_eight_forces_exponent_le_two (a b n L l : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (hfirst : FirstOddReturn a b L) (hn : n < L - 1) (hq : signature a b n = 3)
    (hsmall : term a b (n + 2) ≤ 8) (hreturn : term a b (L + 1) = 3 ^ l) : l ≤ 2 := by
  have hval := (even_event_le_eight_forces_small_return a b n L ha hb hcop hfirst hn hq hsmall).2
  rw [hreturn] at hval
  by_contra hh
  have hp := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ l by omega)
  norm_num at hp
  omega

/-- The remaining high-return regime is confined to even smooth outputs at
least twelve. In particular the checked 8->6->8 detour cannot occur in a
nondecreasing FIRST return from a power of three at least 27. -/
theorem nondecreasing_first_return_even_outputs_ge_twelve (b k l L : ℕ)
    (hb : 0 < b) (hk : 3 ≤ k) (hcop : b.Coprime (3 ^ k)) (hkl : k ≤ l)
    (hfirst : FirstOddReturn b (3 ^ k) L)
    (hreturn : term b (3 ^ k) (L + 1) = 3 ^ l) :
    ∀ n < L - 1, signature b (3 ^ k) n = 3 → 12 ≤ term b (3 ^ k) (n + 2) := by
  intro n hn hq
  have heven := first_odd_earlier_three_even b (3 ^ k) L n hfirst hn hq
  obtain ⟨u, v, _hu, huv⟩ := even_three_output_smooth b (3 ^ k) n hb (by positivity) hq heven
  have hnotten : term b (3 ^ k) (n + 2) ≠ 10 := by
    intro ht
    have hd : 5 ∣ 2 ^ u * 3 ^ v := by rw [← huv, ht]; norm_num
    rcases (by norm_num : Nat.Prime 5).dvd_mul.mp hd with h | h
    · have := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h
      norm_num at this
    · have := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h
      norm_num at this
  by_contra hh
  have hsmall : term b (3 ^ k) (n + 2) ≤ 8 := by omega
  have hl := even_event_le_eight_forces_exponent_le_two b (3 ^ k) n L l hb (by positivity)
    hcop hfirst hn hq hsmall hreturn
  omega

/-- Actual even outputs can return to the same value before an odd reset.
This rules out strict descent depending only on the even smooth output. -/
theorem even_output_loop_before_odd :
    ResetState 28 4 ∧ FirstOddReturn 28 81 22 ∧
    signature 28 81 4 = 3 ∧ signature 28 81 7 = 3 ∧ signature 28 81 10 = 3 ∧
    term 28 81 6 = 8 ∧ term 28 81 9 = 6 ∧ term 28 81 12 = 8 := by
  unfold ResetState FirstOddReturn OddReset
  decide +kernel

/-- The complementary count regime is realized by a nondecreasing first
return: k=l=2 and r=2, with an intermediate even output 8. -/
theorem nondecreasing_return_count_ge_height_example :
    ResetState 1 2 ∧ FirstOddReturn 1 9 18 ∧ term 1 9 19 = 9 ∧
    threeCount (signature 1 9) 18 = 2 ∧ evenThreeCount 1 9 18 = 1 ∧
    signature 1 9 3 = 3 ∧ term 1 9 5 = 8 := by
  unfold ResetState FirstOddReturn OddReset
  decide +kernel

/-- A local primitive even-reset segment can increase both its size and its
three-exponent: 48=2^4*3 becomes 54=2*3^3, with divisors 1,41,3. -/
theorem even_three_exponent_gain :
    (35 : ℕ).Coprime 109 ∧ signature 35 109 0 = 3 ∧
    term 35 109 2 = 48 ∧ signature 35 109 1 = 1 ∧
    signature 35 109 2 = 41 ∧ signature 35 109 3 = 3 ∧ term 35 109 5 = 54 := by
  decide +kernel

#print axioms first_coordinate_identity
#print axioms transfer_determinant
#print axioms exact_matrix_return
#print axioms actual_return_exact_orders
#print axioms nondecreasing_return_exact_continuant
#print axioms denominator_exact_threeCount
#print axioms nondecreasing_return_exact_by_count
#print axioms first_odd_count_decomposition
#print axioms even_three_output_smooth
#print axioms first_odd_even_three_spacing
#print axioms seven_four_no_odd_reset
#print axioms arbitrarily_late_even_three_events
#print axioms future_odd_reset_avoids_seven_four
#print axioms reset_state_without_future_odd
#print axioms even_three_neighbor_constraints
#print axioms small_even_first_odd_gap_le_four
#print axioms small_even_event_forces_odd_tail
#print axioms small_even_event_forces_value_three
#print axioms small_even_event_forces_exponent_one
#print axioms nondecreasing_first_return_even_outputs_ge_six
#print axioms even_event_le_eight_forces_small_return
#print axioms even_event_le_eight_forces_exponent_le_two
#print axioms nondecreasing_first_return_even_outputs_ge_twelve
#print axioms even_output_loop_before_odd
#print axioms even_three_exponent_gain
#print axioms nondecreasing_return_count_ge_height_example

end A117339Realizability
