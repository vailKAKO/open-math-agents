import Mathlib

/-!
# Exact divisor signatures of primitive six-cycles for A117339

Source: https://oeis.org/A117339 . The definitions reduceSum and term are
copied exactly from the parent ReturnMap.lean / statements/oeis-a117339.lean,
inside a separate namespace. Supporting reduction lemmas are reused from
ReturnMap.lean and the frozen auxiliary GapFive.lean; reduction-factor
machinery retains @ehsanmok / @vailKAKO attribution. No open target is imported.

This is the LARGEST-prime-factor recurrence, unlike the smallest-factor
recurrence studied by Guy, Khovanova and Salazar, arXiv:1207.5099. The parent
source audit is ../RESEARCH.txt and the 2026-11-30 parent audit brief.
No novelty or global boundedness/eventual-periodicity claim is made.

The frozen GapFive.lean and RESULT.txt are unchanged. The thirteen-update
3 -> 9 reset-growth example remains a veto against scalar reset monotonicity.
-/

namespace A117339CycleSix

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

lemma positive (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) : 0 < term a b n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more n h₀ h₁ =>
    exact lt_of_lt_of_le (by decide : 0 < 2) (reduce_ge_two _ (by omega))

lemma later_ge_two (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    2 ≤ term a b (n + 2) :=
  reduce_ge_two _ (by have := positive a b ha hb n; have := positive a b ha hb (n+1); omega)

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

lemma divisor_prime (s : ℕ) (hs : 2 ≤ s) (hn : ¬ s.Prime) :
    (divisor s).Prime := by
  rcases divisor_cases s hs with h | h
  · exact False.elim (hn h.2)
  · exact h

def signatureSum (p q r s t u : ℕ) : ℕ :=
  p+q+r+s+t+u + p*r+p*s+p*t+q*s+q*t+q*u+r*t+r*u+s*u + p*r*t+q*s*u

lemma six_signature_identity_int (A B C D E F p q r s t u : ℤ)
    (hA : A≠0) (hp : p≠0) (hq : q≠0) (hr : r≠0)
    (hs : s≠0) (ht : t≠0) (hu : u≠0)
    (h₀ : C*p=A+B) (h₁ : D*q=B+C) (h₂ : E*r=C+D)
    (h₃ : F*s=D+E) (h₄ : A*t=E+F) (h₅ : B*u=F+A) :
    p*q*r*s*t*u =
      p+q+r+s+t+u + p*r+p*s+p*t+q*s+q*t+q*u+r*t+r*u+s*u + p*r*t+q*s*u := by
  let P := p*q*r*s*t*u
  let U := u*(1+q+r+s+q*s)
  let V := u*(1+p+q+r+p*r+s+p*s+q*s)
  let W := 1+q+r+s+q*s+t+q*t+r*t
  let Z := 1+p+q+r+p*r+s+p*s+q*s+t+p*t+q*t+r*t+p*r*t
  have hD : p*q*D=A+(p+1)*B := by
    linear_combination p*h₁+h₀
  have hE : p*q*r*E=(q+1)*A+(p+q+1)*B := by
    linear_combination p*q*h₂+q*h₀+hD
  have hF : p*q*r*s*F=(q+r+1)*A+(p*r+p+q+r+1)*B := by
    linear_combination p*q*r*h₃+r*hD+hE
  have hA₅ : p*q*r*s*t*A=(1+q+r+s+q*s)*A+
      (1+p+q+r+p*r+s+p*s+q*s)*B := by
    linear_combination p*q*r*s*h₄+s*hE+hF
  have hA₆ : P*A=U*A+V*B := by
    dsimp only [P, U, V]
    linear_combination u*hA₅
  have hB₆ : P*B=W*A+Z*B := by
    dsimp only [P, W, Z]
    linear_combination p*q*r*s*t*h₅+t*hF+hA₅
  have hdet : U*Z-V*W=P := by dsimp only [U, V, W, Z, P]; ring
  have hzero : P*(P+1-(U+Z))*A=0 := by
    linear_combination (P-Z)*hA₆+V*hB₆-A*hdet
  have hP : P≠0 := by exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hp hq) hr) hs) ht) hu
  have htrace : P+1=U+Z := by
    have hh := (mul_eq_zero.mp hzero).resolve_right hA
    have hz := (mul_eq_zero.mp hh).resolve_left hP
    linarith
  dsimp only [P, U, Z] at htrace
  linarith only [htrace]

/-- Exact unbounded signature identity; the six equations alone are enough. -/
theorem six_signature_equation (A B C D E F p q r s t u : ℕ)
    (hA : 0<A) (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hs : 0<s) (ht : 0<t) (hu : 0<u)
    (h₀ : C*p=A+B) (h₁ : D*q=B+C) (h₂ : E*r=C+D)
    (h₃ : F*s=D+E) (h₄ : A*t=E+F) (h₅ : B*u=F+A) :
    p*q*r*s*t*u = signatureSum p q r s t u := by
  have hh := six_signature_identity_int A B C D E F p q r s t u
    (by exact_mod_cast hA.ne') (by exact_mod_cast hp.ne') (by exact_mod_cast hq.ne')
    (by exact_mod_cast hr.ne') (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne')
    (by exact_mod_cast hu.ne') (by exact_mod_cast h₀) (by exact_mod_cast h₁)
    (by exact_mod_cast h₂) (by exact_mod_cast h₃) (by exact_mod_cast h₄) (by exact_mod_cast h₅)
  unfold signatureSum
  exact_mod_cast hh

lemma signature_pos (a b n : ℕ) (ha : 0<a) (hb : 0<b) : 0<signature a b n := by
  have hsum := divisor_mul (term a b n + term a b (n+1))
    (by have := positive a b ha hb n; have := positive a b ha hb (n+1); omega)
  change term a b (n+2)*signature a b n = _ at hsum
  have hp := positive a b ha hb n
  by_contra hn
  have hz : signature a b n=0 := by omega
  rw [hz, mul_zero] at hsum
  omega

theorem six_cycle_signature_equation (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (h₆ : term a b 6=a) (h₇ : term a b 7=b) :
    (signature a b 0)*(signature a b 1)*(signature a b 2)*
      (signature a b 3)*(signature a b 4)*(signature a b 5) =
    signatureSum (signature a b 0) (signature a b 1) (signature a b 2)
      (signature a b 3) (signature a b 4) (signature a b 5) := by
  have he (n : ℕ) : term a b (n+2)*signature a b n = term a b n+term a b (n+1) :=
    divisor_mul _ (by have := positive a b ha hb n; have := positive a b ha hb (n+1); omega)
  apply six_signature_equation a b (term a b 2) (term a b 3) (term a b 4) (term a b 5)
    _ _ _ _ _ _ ha (signature_pos a b 0 ha hb) (signature_pos a b 1 ha hb)
    (signature_pos a b 2 ha hb) (signature_pos a b 3 ha hb)
    (signature_pos a b 4 ha hb) (signature_pos a b 5 ha hb)
  · exact he 0
  · exact he 1
  · exact he 2
  · exact he 3
  · simpa only [Nat.reduceAdd, h₆] using he 4
  · simpa only [Nat.reduceAdd, h₆, h₇] using he 5


set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false

/-! Finite signature classification. The next four proofs use exact
sorted-variable bounds, then solve the last divisor linearly. -/

def canonicalOne : List (List ℕ) :=
  [[1, 3, 6, 1, 35, 1],
   [1, 3, 7, 1, 19, 1],
   [1, 3, 9, 1, 11, 1],
   [1, 3, 13, 1, 7, 1],
   [1, 3, 21, 1, 5, 1],
   [1, 3, 37, 1, 4, 1],
   [1, 4, 5, 1, 9, 1],
   [1, 4, 9, 1, 4, 1],
   [1, 4, 13, 1, 3, 1],
   [1, 4, 33, 1, 2, 1],
   [1, 5, 3, 1, 17, 1],
   [1, 5, 5, 1, 5, 1],
   [1, 5, 13, 1, 2, 1],
   [1, 6, 9, 1, 2, 1],
   [1, 7, 3, 1, 7, 1],
   [1, 7, 5, 1, 3, 1],
   [1, 9, 3, 1, 5, 1],
   [1, 11, 5, 1, 2, 1],
   [1, 19, 3, 1, 3, 1]]


lemma canonicalOne_complete (q r t : ℕ) (hq : 2 ≤ q) (hr : 3 ≤ r) (ht : 2 ≤ t)
    (hsig : 1*q*r*1*t*1=signatureSum 1 q r 1 t 1) :
    [1, q, r, 1, t, 1] ∈ canonicalOne := by
  rcases le_total r q with horder1 | horder1
  ·
    rcases le_total t r with horder2 | horder2
    ·
      have htlo : 2 ≤ t := by omega
      have hthi : t ≤ 5 := by
        by_contra hn
        have htlb : 6 ≤ t := by omega
        have hrlb : 6 ≤ r := by omega
        have hqlb : 6 ≤ q := by omega
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
        simp only [signatureSum] at hsig
        ring_nf at hsig <;> omega
      interval_cases t
      ·
        have hrlo : 3 ≤ r := by omega
        have hrhi : r ≤ 7 := by
          by_contra hn
          have hrlb : 8 ≤ r := by omega
          have hqlb : 8 ≤ q := by omega
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases r
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
      ·
        have hrlo : 3 ≤ r := by omega
        have hrhi : r ≤ 5 := by
          by_contra hn
          have hrlb : 6 ≤ r := by omega
          have hqlb : 6 ≤ q := by omega
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases r
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
      ·
        have hrlo : 4 ≤ r := by omega
        have hrhi : r ≤ 5 := by
          by_contra hn
          have hrlb : 6 ≤ r := by omega
          have hqlb : 6 ≤ q := by omega
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases r
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
      ·
        have hrlo : 5 ≤ r := by omega
        have hrhi : r ≤ 5 := by
          by_contra hn
          have hrlb : 6 ≤ r := by omega
          have hqlb : 6 ≤ q := by omega
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases r
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
    ·
      rcases le_total t q with horder3 | horder3
      ·
        have hrlo : 3 ≤ r := by omega
        have hrhi : r ≤ 5 := by
          by_contra hn
          have hrlb : 6 ≤ r := by omega
          have htlb : 6 ≤ t := by omega
          have hqlb : 6 ≤ q := by omega
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases r
        ·
          have htlo : 3 ≤ t := by omega
          have hthi : t ≤ 7 := by
            by_contra hn
            have htlb : 8 ≤ t := by omega
            have hqlb : 8 ≤ q := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          have htlo : 4 ≤ t := by omega
          have hthi : t ≤ 5 := by
            by_contra hn
            have htlb : 6 ≤ t := by omega
            have hqlb : 6 ≤ q := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          have htlo : 5 ≤ t := by omega
          have hthi : t ≤ 5 := by
            by_contra hn
            have htlb : 6 ≤ t := by omega
            have hqlb : 6 ≤ q := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
      ·
        have hrlo : 3 ≤ r := by omega
        have hrhi : r ≤ 5 := by
          by_contra hn
          have hrlb : 6 ≤ r := by omega
          have hqlb : 6 ≤ q := by omega
          have htlb : 6 ≤ t := by omega
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases r
        ·
          have hqlo : 3 ≤ q := by omega
          have hqhi : q ≤ 7 := by
            by_contra hn
            have hqlb : 8 ≤ q := by omega
            have htlb : 8 ≤ t := by omega
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases q
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          have hqlo : 4 ≤ q := by omega
          have hqhi : q ≤ 5 := by
            by_contra hn
            have hqlb : 6 ≤ q := by omega
            have htlb : 6 ≤ t := by omega
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases q
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          have hqlo : 5 ≤ q := by omega
          have hqhi : q ≤ 5 := by
            by_contra hn
            have hqlb : 6 ≤ q := by omega
            have htlb : 6 ≤ t := by omega
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases q
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
  ·
    rcases le_total t q with horder4 | horder4
    ·
      have htlo : 2 ≤ t := by omega
      have hthi : t ≤ 5 := by
        by_contra hn
        have htlb : 6 ≤ t := by omega
        have hqlb : 6 ≤ q := by omega
        have hrlb : 6 ≤ r := by omega
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
        simp only [signatureSum] at hsig
        ring_nf at hsig <;> omega
      interval_cases t
      ·
        have hqlo : 2 ≤ q := by omega
        have hqhi : q ≤ 7 := by
          by_contra hn
          have hqlb : 8 ≤ q := by omega
          have hrlb : 8 ≤ r := by omega
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases q
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
      ·
        have hqlo : 3 ≤ q := by omega
        have hqhi : q ≤ 5 := by
          by_contra hn
          have hqlb : 6 ≤ q := by omega
          have hrlb : 6 ≤ r := by omega
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases q
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
      ·
        have hqlo : 4 ≤ q := by omega
        have hqhi : q ≤ 5 := by
          by_contra hn
          have hqlb : 6 ≤ q := by omega
          have hrlb : 6 ≤ r := by omega
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases q
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
      ·
        have hqlo : 5 ≤ q := by omega
        have hqhi : q ≤ 5 := by
          by_contra hn
          have hqlb : 6 ≤ q := by omega
          have hrlb : 6 ≤ r := by omega
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases q
        ·
          norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
    ·
      rcases le_total t r with horder5 | horder5
      ·
        have hqlo : 2 ≤ q := by omega
        have hqhi : q ≤ 5 := by
          by_contra hn
          have hqlb : 6 ≤ q := by omega
          have htlb : 6 ≤ t := by omega
          have hrlb : 6 ≤ r := by omega
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases q
        ·
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        ·
          have htlo : 3 ≤ t := by omega
          have hthi : t ≤ 9 := by
            by_contra hn
            have htlb : 10 ≤ t := by omega
            have hrlb : 10 ≤ r := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          have htlo : 4 ≤ t := by omega
          have hthi : t ≤ 6 := by
            by_contra hn
            have htlb : 7 ≤ t := by omega
            have hrlb : 7 ≤ r := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          have htlo : 5 ≤ t := by omega
          have hthi : t ≤ 5 := by
            by_contra hn
            have htlb : 6 ≤ t := by omega
            have hrlb : 6 ≤ r := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
      ·
        have hqlo : 2 ≤ q := by omega
        have hqhi : q ≤ 5 := by
          by_contra hn
          have hqlb : 6 ≤ q := by omega
          have hrlb : 6 ≤ r := by omega
          have htlb : 6 ≤ t := by omega
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases q
        ·
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        ·
          have hrlo : 3 ≤ r := by omega
          have hrhi : r ≤ 9 := by
            by_contra hn
            have hrlb : 10 ≤ r := by omega
            have htlb : 10 ≤ t := by omega
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases r
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          have hrlo : 4 ≤ r := by omega
          have hrhi : r ≤ 6 := by
            by_contra hn
            have hrlb : 7 ≤ r := by omega
            have htlb : 7 ≤ t := by omega
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases r
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega
        ·
          have hrlo : 5 ≤ r := by omega
          have hrhi : r ≤ 5 := by
            by_contra hn
            have hrlb : 6 ≤ r := by omega
            have htlb : 6 ≤ t := by omega
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases r
          ·
            norm_num [signatureSum, canonicalOne] at hsig ⊢ <;> omega


def canonicalTwoA : List (List ℕ) :=
  [[3, 2, 35, 1, 3, 1],
   [3, 3, 7, 1, 2, 1],
   [4, 2, 6, 1, 5, 1],
   [5, 2, 9, 1, 3, 1],
   [5, 2, 37, 1, 2, 1],
   [6, 2, 4, 1, 5, 1],
   [7, 2, 15, 1, 2, 1],
   [7, 3, 3, 1, 2, 1],
   [9, 2, 5, 1, 3, 1],
   [15, 2, 7, 1, 2, 1],
   [35, 2, 3, 1, 3, 1],
   [37, 2, 5, 1, 2, 1]]


lemma canonicalTwoA_complete (p q r t : ℕ) (hp : 3 ≤ p) (hq : 2 ≤ q) (hr : 3 ≤ r) (ht : 2 ≤ t)
    (hsig : p*q*r*1*t*1=signatureSum p q r 1 t 1) :
    [p, q, r, 1, t, 1] ∈ canonicalTwoA := by
  rcases le_total q p with horder1 | horder1
  ·
    rcases le_total r q with horder2 | horder2
    ·
      rcases le_total t r with horder3 | horder3
      ·
        have htlo : 2 ≤ t := by omega
        have hthi : t ≤ 3 := by
          by_contra hn
          have htlb : 4 ≤ t := by omega
          have hrlb : 4 ≤ r := by omega
          have hqlb : 4 ≤ q := by omega
          have hplb : 4 ≤ p := by omega
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases t
        ·
          have hrlo : 3 ≤ r := by omega
          have hrhi : r ≤ 3 := by
            by_contra hn
            have hrlb : 4 ≤ r := by omega
            have hqlb : 4 ≤ q := by omega
            have hplb : 4 ≤ p := by omega
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases r
          ·
            have hqlo : 3 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
        ·
          have hrlo : 3 ≤ r := by omega
          have hrhi : r ≤ 3 := by
            by_contra hn
            have hrlb : 4 ≤ r := by omega
            have hqlb : 4 ≤ q := by omega
            have hplb : 4 ≤ p := by omega
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases r
          ·
            have hqlo : 3 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
      ·
        rcases le_total t q with horder4 | horder4
        ·
          have hrlo : 3 ≤ r := by omega
          have hrhi : r ≤ 3 := by
            by_contra hn
            have hrlb : 4 ≤ r := by omega
            have htlb : 4 ≤ t := by omega
            have hqlb : 4 ≤ q := by omega
            have hplb : 4 ≤ p := by omega
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases r
          ·
            have htlo : 3 ≤ t := by omega
            have hthi : t ≤ 3 := by
              by_contra hn
              have htlb : 4 ≤ t := by omega
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases t
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
        ·
          rcases le_total t p with horder5 | horder5
          ·
            have hrlo : 3 ≤ r := by omega
            have hrhi : r ≤ 3 := by
              by_contra hn
              have hrlb : 4 ≤ r := by omega
              have hqlb : 4 ≤ q := by omega
              have htlb : 4 ≤ t := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases r
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have htlb : 4 ≤ t := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have htlo : 3 ≤ t := by omega
                have hthi : t ≤ 3 := by
                  by_contra hn
                  have htlb : 4 ≤ t := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases t
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
          ·
            have hrlo : 3 ≤ r := by omega
            have hrhi : r ≤ 3 := by
              by_contra hn
              have hrlb : 4 ≤ r := by omega
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              have htlb : 4 ≤ t := by omega
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases r
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hplb : 4 ≤ p := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
    ·
      rcases le_total r p with horder6 | horder6
      ·
        rcases le_total t q with horder7 | horder7
        ·
          have htlo : 2 ≤ t := by omega
          have hthi : t ≤ 3 := by
            by_contra hn
            have htlb : 4 ≤ t := by omega
            have hqlb : 4 ≤ q := by omega
            have hrlb : 4 ≤ r := by omega
            have hplb : 4 ≤ p := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            have hqlo : 2 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hrlb : 4 ≤ r := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have hrlo : 3 ≤ r := by omega
              have hrhi : r ≤ 9 := by
                by_contra hn
                have hrlb : 10 ≤ r := by omega
                have hplb : 10 ≤ p := by omega
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases r
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
            ·
              have hrlo : 3 ≤ r := by omega
              have hrhi : r ≤ 4 := by
                by_contra hn
                have hrlb : 5 ≤ r := by omega
                have hplb : 5 ≤ p := by omega
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases r
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
          ·
            have hqlo : 3 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hrlb : 4 ≤ r := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have hrlo : 3 ≤ r := by omega
              have hrhi : r ≤ 3 := by
                by_contra hn
                have hrlb : 4 ≤ r := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases r
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
        ·
          rcases le_total t r with horder8 | horder8
          ·
            have hqlo : 2 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have htlb : 4 ≤ t := by omega
              have hrlb : 4 ≤ r := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have htlo : 2 ≤ t := by omega
              have hthi : t ≤ 4 := by
                by_contra hn
                have htlb : 5 ≤ t := by omega
                have hrlb : 5 ≤ r := by omega
                have hplb : 5 ≤ p := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hrlo : 3 ≤ r := by omega
                have hrhi : r ≤ 9 := by
                  by_contra hn
                  have hrlb : 10 ≤ r := by omega
                  have hplb : 10 ≤ p := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                have hrlo : 3 ≤ r := by omega
                have hrhi : r ≤ 6 := by
                  by_contra hn
                  have hrlb : 7 ≤ r := by omega
                  have hplb : 7 ≤ p := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                have hrlo : 4 ≤ r := by omega
                have hrhi : r ≤ 5 := by
                  by_contra hn
                  have hrlb : 6 ≤ r := by omega
                  have hplb : 6 ≤ p := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
            ·
              have htlo : 3 ≤ t := by omega
              have hthi : t ≤ 3 := by
                by_contra hn
                have htlb : 4 ≤ t := by omega
                have hrlb : 4 ≤ r := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hrlo : 3 ≤ r := by omega
                have hrhi : r ≤ 3 := by
                  by_contra hn
                  have hrlb : 4 ≤ r := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
          ·
            rcases le_total t p with horder9 | horder9
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hrlb : 4 ≤ r := by omega
                have htlb : 4 ≤ t := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hrlo : 3 ≤ r := by omega
                have hrhi : r ≤ 4 := by
                  by_contra hn
                  have hrlb : 5 ≤ r := by omega
                  have htlb : 5 ≤ t := by omega
                  have hplb : 5 ≤ p := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 6 := by
                    by_contra hn
                    have htlb : 7 ≤ t := by omega
                    have hplb : 7 ≤ p := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  have htlo : 4 ≤ t := by omega
                  have hthi : t ≤ 5 := by
                    by_contra hn
                    have htlb : 6 ≤ t := by omega
                    have hplb : 6 ≤ p := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                have hrlo : 3 ≤ r := by omega
                have hrhi : r ≤ 3 := by
                  by_contra hn
                  have hrlb : 4 ≤ r := by omega
                  have htlb : 4 ≤ t := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hplb : 4 ≤ p := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hrlb : 4 ≤ r := by omega
                have hplb : 4 ≤ p := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hrlo : 3 ≤ r := by omega
                have hrhi : r ≤ 4 := by
                  by_contra hn
                  have hrlb : 5 ≤ r := by omega
                  have hplb : 5 ≤ p := by omega
                  have htlb : 5 ≤ t := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  have hplo : 3 ≤ p := by omega
                  have hphi : p ≤ 6 := by
                    by_contra hn
                    have hplb : 7 ≤ p := by omega
                    have htlb : 7 ≤ t := by omega
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases p
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  have hplo : 4 ≤ p := by omega
                  have hphi : p ≤ 5 := by
                    by_contra hn
                    have hplb : 6 ≤ p := by omega
                    have htlb : 6 ≤ t := by omega
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases p
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                have hrlo : 3 ≤ r := by omega
                have hrhi : r ≤ 3 := by
                  by_contra hn
                  have hrlb : 4 ≤ r := by omega
                  have hplb : 4 ≤ p := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  have hplo : 3 ≤ p := by omega
                  have hphi : p ≤ 3 := by
                    by_contra hn
                    have hplb : 4 ≤ p := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases p
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
      ·
        rcases le_total t q with horder10 | horder10
        ·
          have htlo : 2 ≤ t := by omega
          have hthi : t ≤ 3 := by
            by_contra hn
            have htlb : 4 ≤ t := by omega
            have hqlb : 4 ≤ q := by omega
            have hplb : 4 ≤ p := by omega
            have hrlb : 4 ≤ r := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            have hqlo : 2 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              have hrlb : 4 ≤ r := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 9 := by
                by_contra hn
                have hplb : 10 ≤ p := by omega
                have hrlb : 10 ≤ r := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 4 := by
                by_contra hn
                have hplb : 5 ≤ p := by omega
                have hrlb : 5 ≤ r := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
          ·
            have hqlo : 3 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              have hrlb : 4 ≤ r := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hrlb : 4 ≤ r := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
        ·
          rcases le_total t p with horder11 | horder11
          ·
            have hqlo : 2 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have htlb : 4 ≤ t := by omega
              have hplb : 4 ≤ p := by omega
              have hrlb : 4 ≤ r := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have htlo : 2 ≤ t := by omega
              have hthi : t ≤ 4 := by
                by_contra hn
                have htlb : 5 ≤ t := by omega
                have hplb : 5 ≤ p := by omega
                have hrlb : 5 ≤ r := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 9 := by
                  by_contra hn
                  have hplb : 10 ≤ p := by omega
                  have hrlb : 10 ≤ r := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 6 := by
                  by_contra hn
                  have hplb : 7 ≤ p := by omega
                  have hrlb : 7 ≤ r := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                have hplo : 4 ≤ p := by omega
                have hphi : p ≤ 5 := by
                  by_contra hn
                  have hplb : 6 ≤ p := by omega
                  have hrlb : 6 ≤ r := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
            ·
              have htlo : 3 ≤ t := by omega
              have hthi : t ≤ 3 := by
                by_contra hn
                have htlb : 4 ≤ t := by omega
                have hplb : 4 ≤ p := by omega
                have hrlb : 4 ≤ r := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have hrlb : 4 ≤ r := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
          ·
            rcases le_total t r with horder12 | horder12
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hplb : 4 ≤ p := by omega
                have htlb : 4 ≤ t := by omega
                have hrlb : 4 ≤ r := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 4 := by
                  by_contra hn
                  have hplb : 5 ≤ p := by omega
                  have htlb : 5 ≤ t := by omega
                  have hrlb : 5 ≤ r := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 6 := by
                    by_contra hn
                    have htlb : 7 ≤ t := by omega
                    have hrlb : 7 ≤ r := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  have htlo : 4 ≤ t := by omega
                  have hthi : t ≤ 5 := by
                    by_contra hn
                    have htlb : 6 ≤ t := by omega
                    have hrlb : 6 ≤ r := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have htlb : 4 ≤ t := by omega
                  have hrlb : 4 ≤ r := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hrlb : 4 ≤ r := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hplb : 4 ≤ p := by omega
                have hrlb : 4 ≤ r := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 4 := by
                  by_contra hn
                  have hplb : 5 ≤ p := by omega
                  have hrlb : 5 ≤ r := by omega
                  have htlb : 5 ≤ t := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  have hrlo : 3 ≤ r := by omega
                  have hrhi : r ≤ 6 := by
                    by_contra hn
                    have hrlb : 7 ≤ r := by omega
                    have htlb : 7 ≤ t := by omega
                    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases r
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                ·
                  have hrlo : 4 ≤ r := by omega
                  have hrhi : r ≤ 5 := by
                    by_contra hn
                    have hrlb : 6 ≤ r := by omega
                    have htlb : 6 ≤ t := by omega
                    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases r
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have hrlb : 4 ≤ r := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  have hrlo : 3 ≤ r := by omega
                  have hrhi : r ≤ 3 := by
                    by_contra hn
                    have hrlb : 4 ≤ r := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases r
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
  ·
    rcases le_total r p with horder13 | horder13
    ·
      rcases le_total t r with horder14 | horder14
      ·
        have htlo : 2 ≤ t := by omega
        have hthi : t ≤ 3 := by
          by_contra hn
          have htlb : 4 ≤ t := by omega
          have hrlb : 4 ≤ r := by omega
          have hplb : 4 ≤ p := by omega
          have hqlb : 4 ≤ q := by omega
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases t
        ·
          have hrlo : 3 ≤ r := by omega
          have hrhi : r ≤ 3 := by
            by_contra hn
            have hrlb : 4 ≤ r := by omega
            have hplb : 4 ≤ p := by omega
            have hqlb : 4 ≤ q := by omega
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases r
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
        ·
          have hrlo : 3 ≤ r := by omega
          have hrhi : r ≤ 3 := by
            by_contra hn
            have hrlb : 4 ≤ r := by omega
            have hplb : 4 ≤ p := by omega
            have hqlb : 4 ≤ q := by omega
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases r
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
      ·
        rcases le_total t p with horder15 | horder15
        ·
          have hrlo : 3 ≤ r := by omega
          have hrhi : r ≤ 3 := by
            by_contra hn
            have hrlb : 4 ≤ r := by omega
            have htlb : 4 ≤ t := by omega
            have hplb : 4 ≤ p := by omega
            have hqlb : 4 ≤ q := by omega
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases r
          ·
            have htlo : 3 ≤ t := by omega
            have hthi : t ≤ 3 := by
              by_contra hn
              have htlb : 4 ≤ t := by omega
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases t
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
        ·
          rcases le_total t q with horder16 | horder16
          ·
            have hrlo : 3 ≤ r := by omega
            have hrhi : r ≤ 3 := by
              by_contra hn
              have hrlb : 4 ≤ r := by omega
              have hplb : 4 ≤ p := by omega
              have htlb : 4 ≤ t := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases r
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have htlb : 4 ≤ t := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have htlo : 3 ≤ t := by omega
                have hthi : t ≤ 3 := by
                  by_contra hn
                  have htlb : 4 ≤ t := by omega
                  have hqlb : 4 ≤ q := by omega
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases t
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
          ·
            have hrlo : 3 ≤ r := by omega
            have hrhi : r ≤ 3 := by
              by_contra hn
              have hrlb : 4 ≤ r := by omega
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              have htlb : 4 ≤ t := by omega
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases r
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hqlb : 4 ≤ q := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hqlo : 3 ≤ q := by omega
                have hqhi : q ≤ 3 := by
                  by_contra hn
                  have hqlb : 4 ≤ q := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases q
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
    ·
      rcases le_total r q with horder17 | horder17
      ·
        rcases le_total t p with horder18 | horder18
        ·
          have htlo : 2 ≤ t := by omega
          have hthi : t ≤ 3 := by
            by_contra hn
            have htlb : 4 ≤ t := by omega
            have hplb : 4 ≤ p := by omega
            have hrlb : 4 ≤ r := by omega
            have hqlb : 4 ≤ q := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hrlb : 4 ≤ r := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have hrlo : 3 ≤ r := by omega
              have hrhi : r ≤ 3 := by
                by_contra hn
                have hrlb : 4 ≤ r := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases r
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hrlb : 4 ≤ r := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have hrlo : 3 ≤ r := by omega
              have hrhi : r ≤ 3 := by
                by_contra hn
                have hrlb : 4 ≤ r := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases r
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
        ·
          rcases le_total t r with horder19 | horder19
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have htlb : 4 ≤ t := by omega
              have hrlb : 4 ≤ r := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have htlo : 3 ≤ t := by omega
              have hthi : t ≤ 3 := by
                by_contra hn
                have htlb : 4 ≤ t := by omega
                have hrlb : 4 ≤ r := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hrlo : 3 ≤ r := by omega
                have hrhi : r ≤ 3 := by
                  by_contra hn
                  have hrlb : 4 ≤ r := by omega
                  have hqlb : 4 ≤ q := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
          ·
            rcases le_total t q with horder20 | horder20
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hrlb : 4 ≤ r := by omega
                have htlb : 4 ≤ t := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hrlo : 3 ≤ r := by omega
                have hrhi : r ≤ 3 := by
                  by_contra hn
                  have hrlb : 4 ≤ r := by omega
                  have htlb : 4 ≤ t := by omega
                  have hqlb : 4 ≤ q := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hqlb : 4 ≤ q := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hrlb : 4 ≤ r := by omega
                have hqlb : 4 ≤ q := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hrlo : 3 ≤ r := by omega
                have hrhi : r ≤ 3 := by
                  by_contra hn
                  have hrlb : 4 ≤ r := by omega
                  have hqlb : 4 ≤ q := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases r
                ·
                  have hqlo : 3 ≤ q := by omega
                  have hqhi : q ≤ 3 := by
                    by_contra hn
                    have hqlb : 4 ≤ q := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases q
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
      ·
        rcases le_total t p with horder21 | horder21
        ·
          have htlo : 2 ≤ t := by omega
          have hthi : t ≤ 3 := by
            by_contra hn
            have htlb : 4 ≤ t := by omega
            have hplb : 4 ≤ p := by omega
            have hqlb : 4 ≤ q := by omega
            have hrlb : 4 ≤ r := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              have hrlb : 4 ≤ r := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hrlb : 4 ≤ r := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              have hrlb : 4 ≤ r := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hrlb : 4 ≤ r := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
        ·
          rcases le_total t q with horder22 | horder22
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have htlb : 4 ≤ t := by omega
              have hqlb : 4 ≤ q := by omega
              have hrlb : 4 ≤ r := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have htlo : 3 ≤ t := by omega
              have hthi : t ≤ 3 := by
                by_contra hn
                have htlb : 4 ≤ t := by omega
                have hqlb : 4 ≤ q := by omega
                have hrlb : 4 ≤ r := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hqlo : 3 ≤ q := by omega
                have hqhi : q ≤ 3 := by
                  by_contra hn
                  have hqlb : 4 ≤ q := by omega
                  have hrlb : 4 ≤ r := by omega
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases q
                ·
                  norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
          ·
            rcases le_total t r with horder23 | horder23
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hqlb : 4 ≤ q := by omega
                have htlb : 4 ≤ t := by omega
                have hrlb : 4 ≤ r := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hqlo : 3 ≤ q := by omega
                have hqhi : q ≤ 3 := by
                  by_contra hn
                  have hqlb : 4 ≤ q := by omega
                  have htlb : 4 ≤ t := by omega
                  have hrlb : 4 ≤ r := by omega
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases q
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hrlb : 4 ≤ r := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hqlb : 4 ≤ q := by omega
                have hrlb : 4 ≤ r := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hqlo : 3 ≤ q := by omega
                have hqhi : q ≤ 3 := by
                  by_contra hn
                  have hqlb : 4 ≤ q := by omega
                  have hrlb : 4 ≤ r := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases q
                ·
                  have hrlo : 3 ≤ r := by omega
                  have hrhi : r ≤ 3 := by
                    by_contra hn
                    have hrlb : 4 ≤ r := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hrlb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases r
                  ·
                    norm_num [signatureSum, canonicalTwoA] at hsig ⊢ <;> omega


def canonicalTwoB : List (List ℕ) :=
  [[3, 2, 1, 3, 5, 1],
   [3, 2, 1, 11, 2, 1],
   [3, 3, 1, 3, 3, 1],
   [3, 5, 1, 3, 2, 1],
   [5, 2, 1, 5, 2, 1],
   [11, 2, 1, 3, 2, 1]]


lemma canonicalTwoB_complete (p q s t : ℕ) (hp : 3 ≤ p) (hq : 2 ≤ q) (hs : 3 ≤ s) (ht : 2 ≤ t)
    (hsig : p*q*1*s*t*1=signatureSum p q 1 s t 1) :
    [p, q, 1, s, t, 1] ∈ canonicalTwoB := by
  rcases le_total q p with horder1 | horder1
  ·
    rcases le_total s q with horder2 | horder2
    ·
      rcases le_total t s with horder3 | horder3
      ·
        have htlo : 2 ≤ t := by omega
        have hthi : t ≤ 3 := by
          by_contra hn
          have htlb : 4 ≤ t := by omega
          have hslb : 4 ≤ s := by omega
          have hqlb : 4 ≤ q := by omega
          have hplb : 4 ≤ p := by omega
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
          obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases t
        ·
          have hslo : 3 ≤ s := by omega
          have hshi : s ≤ 3 := by
            by_contra hn
            have hslb : 4 ≤ s := by omega
            have hqlb : 4 ≤ q := by omega
            have hplb : 4 ≤ p := by omega
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases s
          ·
            have hqlo : 3 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
        ·
          have hslo : 3 ≤ s := by omega
          have hshi : s ≤ 3 := by
            by_contra hn
            have hslb : 4 ≤ s := by omega
            have hqlb : 4 ≤ q := by omega
            have hplb : 4 ≤ p := by omega
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases s
          ·
            have hqlo : 3 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
      ·
        rcases le_total t q with horder4 | horder4
        ·
          have hslo : 3 ≤ s := by omega
          have hshi : s ≤ 3 := by
            by_contra hn
            have hslb : 4 ≤ s := by omega
            have htlb : 4 ≤ t := by omega
            have hqlb : 4 ≤ q := by omega
            have hplb : 4 ≤ p := by omega
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases s
          ·
            have htlo : 3 ≤ t := by omega
            have hthi : t ≤ 3 := by
              by_contra hn
              have htlb : 4 ≤ t := by omega
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases t
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
        ·
          rcases le_total t p with horder5 | horder5
          ·
            have hslo : 3 ≤ s := by omega
            have hshi : s ≤ 3 := by
              by_contra hn
              have hslb : 4 ≤ s := by omega
              have hqlb : 4 ≤ q := by omega
              have htlb : 4 ≤ t := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases s
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have htlb : 4 ≤ t := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have htlo : 3 ≤ t := by omega
                have hthi : t ≤ 3 := by
                  by_contra hn
                  have htlb : 4 ≤ t := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases t
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
          ·
            have hslo : 3 ≤ s := by omega
            have hshi : s ≤ 3 := by
              by_contra hn
              have hslb : 4 ≤ s := by omega
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              have htlb : 4 ≤ t := by omega
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases s
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hplb : 4 ≤ p := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
    ·
      rcases le_total s p with horder6 | horder6
      ·
        rcases le_total t q with horder7 | horder7
        ·
          have htlo : 2 ≤ t := by omega
          have hthi : t ≤ 3 := by
            by_contra hn
            have htlb : 4 ≤ t := by omega
            have hqlb : 4 ≤ q := by omega
            have hslb : 4 ≤ s := by omega
            have hplb : 4 ≤ p := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            have hqlo : 2 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hslb : 4 ≤ s := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have hslo : 3 ≤ s := by omega
              have hshi : s ≤ 5 := by
                by_contra hn
                have hslb : 6 ≤ s := by omega
                have hplb : 6 ≤ p := by omega
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases s
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
            ·
              have hslo : 3 ≤ s := by omega
              have hshi : s ≤ 3 := by
                by_contra hn
                have hslb : 4 ≤ s := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases s
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
          ·
            have hqlo : 3 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hslb : 4 ≤ s := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have hslo : 3 ≤ s := by omega
              have hshi : s ≤ 3 := by
                by_contra hn
                have hslb : 4 ≤ s := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases s
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
        ·
          rcases le_total t s with horder8 | horder8
          ·
            have hqlo : 2 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have htlb : 4 ≤ t := by omega
              have hslb : 4 ≤ s := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have htlo : 2 ≤ t := by omega
              have hthi : t ≤ 3 := by
                by_contra hn
                have htlb : 4 ≤ t := by omega
                have hslb : 4 ≤ s := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hslo : 3 ≤ s := by omega
                have hshi : s ≤ 5 := by
                  by_contra hn
                  have hslb : 6 ≤ s := by omega
                  have hplb : 6 ≤ p := by omega
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases s
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
              ·
                have hslo : 3 ≤ s := by omega
                have hshi : s ≤ 3 := by
                  by_contra hn
                  have hslb : 4 ≤ s := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases s
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
            ·
              have htlo : 3 ≤ t := by omega
              have hthi : t ≤ 3 := by
                by_contra hn
                have htlb : 4 ≤ t := by omega
                have hslb : 4 ≤ s := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hslo : 3 ≤ s := by omega
                have hshi : s ≤ 3 := by
                  by_contra hn
                  have hslb : 4 ≤ s := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases s
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
          ·
            rcases le_total t p with horder9 | horder9
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hslb : 4 ≤ s := by omega
                have htlb : 4 ≤ t := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hslo : 3 ≤ s := by omega
                have hshi : s ≤ 3 := by
                  by_contra hn
                  have hslb : 4 ≤ s := by omega
                  have htlb : 4 ≤ t := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases s
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hplb : 4 ≤ p := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
              ·
                have hslo : 3 ≤ s := by omega
                have hshi : s ≤ 3 := by
                  by_contra hn
                  have hslb : 4 ≤ s := by omega
                  have htlb : 4 ≤ t := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases s
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hplb : 4 ≤ p := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hslb : 4 ≤ s := by omega
                have hplb : 4 ≤ p := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hslo : 3 ≤ s := by omega
                have hshi : s ≤ 3 := by
                  by_contra hn
                  have hslb : 4 ≤ s := by omega
                  have hplb : 4 ≤ p := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases s
                ·
                  have hplo : 3 ≤ p := by omega
                  have hphi : p ≤ 3 := by
                    by_contra hn
                    have hplb : 4 ≤ p := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases p
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
              ·
                have hslo : 3 ≤ s := by omega
                have hshi : s ≤ 3 := by
                  by_contra hn
                  have hslb : 4 ≤ s := by omega
                  have hplb : 4 ≤ p := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases s
                ·
                  have hplo : 3 ≤ p := by omega
                  have hphi : p ≤ 3 := by
                    by_contra hn
                    have hplb : 4 ≤ p := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases p
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
      ·
        rcases le_total t q with horder10 | horder10
        ·
          have htlo : 2 ≤ t := by omega
          have hthi : t ≤ 3 := by
            by_contra hn
            have htlb : 4 ≤ t := by omega
            have hqlb : 4 ≤ q := by omega
            have hplb : 4 ≤ p := by omega
            have hslb : 4 ≤ s := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            have hqlo : 2 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              have hslb : 4 ≤ s := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 5 := by
                by_contra hn
                have hplb : 6 ≤ p := by omega
                have hslb : 6 ≤ s := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hslb : 4 ≤ s := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
          ·
            have hqlo : 3 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              have hslb : 4 ≤ s := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hslb : 4 ≤ s := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
        ·
          rcases le_total t p with horder11 | horder11
          ·
            have hqlo : 2 ≤ q := by omega
            have hqhi : q ≤ 3 := by
              by_contra hn
              have hqlb : 4 ≤ q := by omega
              have htlb : 4 ≤ t := by omega
              have hplb : 4 ≤ p := by omega
              have hslb : 4 ≤ s := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have htlo : 2 ≤ t := by omega
              have hthi : t ≤ 3 := by
                by_contra hn
                have htlb : 4 ≤ t := by omega
                have hplb : 4 ≤ p := by omega
                have hslb : 4 ≤ s := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 5 := by
                  by_contra hn
                  have hplb : 6 ≤ p := by omega
                  have hslb : 6 ≤ s := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have hslb : 4 ≤ s := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
            ·
              have htlo : 3 ≤ t := by omega
              have hthi : t ≤ 3 := by
                by_contra hn
                have htlb : 4 ≤ t := by omega
                have hplb : 4 ≤ p := by omega
                have hslb : 4 ≤ s := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have hslb : 4 ≤ s := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
          ·
            rcases le_total t s with horder12 | horder12
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hplb : 4 ≤ p := by omega
                have htlb : 4 ≤ t := by omega
                have hslb : 4 ≤ s := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have htlb : 4 ≤ t := by omega
                  have hslb : 4 ≤ s := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hslb : 4 ≤ s := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have htlb : 4 ≤ t := by omega
                  have hslb : 4 ≤ s := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hslb : 4 ≤ s := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hplb : 4 ≤ p := by omega
                have hslb : 4 ≤ s := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have hslb : 4 ≤ s := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  have hslo : 3 ≤ s := by omega
                  have hshi : s ≤ 3 := by
                    by_contra hn
                    have hslb : 4 ≤ s := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases s
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have hslb : 4 ≤ s := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  have hslo : 3 ≤ s := by omega
                  have hshi : s ≤ 3 := by
                    by_contra hn
                    have hslb : 4 ≤ s := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases s
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
  ·
    rcases le_total s p with horder13 | horder13
    ·
      rcases le_total t s with horder14 | horder14
      ·
        have htlo : 2 ≤ t := by omega
        have hthi : t ≤ 3 := by
          by_contra hn
          have htlb : 4 ≤ t := by omega
          have hslb : 4 ≤ s := by omega
          have hplb : 4 ≤ p := by omega
          have hqlb : 4 ≤ q := by omega
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
          obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        interval_cases t
        ·
          have hslo : 3 ≤ s := by omega
          have hshi : s ≤ 3 := by
            by_contra hn
            have hslb : 4 ≤ s := by omega
            have hplb : 4 ≤ p := by omega
            have hqlb : 4 ≤ q := by omega
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases s
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
        ·
          have hslo : 3 ≤ s := by omega
          have hshi : s ≤ 3 := by
            by_contra hn
            have hslb : 4 ≤ s := by omega
            have hplb : 4 ≤ p := by omega
            have hqlb : 4 ≤ q := by omega
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases s
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
      ·
        rcases le_total t p with horder15 | horder15
        ·
          have hslo : 3 ≤ s := by omega
          have hshi : s ≤ 3 := by
            by_contra hn
            have hslb : 4 ≤ s := by omega
            have htlb : 4 ≤ t := by omega
            have hplb : 4 ≤ p := by omega
            have hqlb : 4 ≤ q := by omega
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases s
          ·
            have htlo : 3 ≤ t := by omega
            have hthi : t ≤ 3 := by
              by_contra hn
              have htlb : 4 ≤ t := by omega
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases t
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
        ·
          rcases le_total t q with horder16 | horder16
          ·
            have hslo : 3 ≤ s := by omega
            have hshi : s ≤ 3 := by
              by_contra hn
              have hslb : 4 ≤ s := by omega
              have hplb : 4 ≤ p := by omega
              have htlb : 4 ≤ t := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases s
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have htlb : 4 ≤ t := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have htlo : 3 ≤ t := by omega
                have hthi : t ≤ 3 := by
                  by_contra hn
                  have htlb : 4 ≤ t := by omega
                  have hqlb : 4 ≤ q := by omega
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases t
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
          ·
            have hslo : 3 ≤ s := by omega
            have hshi : s ≤ 3 := by
              by_contra hn
              have hslb : 4 ≤ s := by omega
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              have htlb : 4 ≤ t := by omega
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases s
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hqlb : 4 ≤ q := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hqlo : 3 ≤ q := by omega
                have hqhi : q ≤ 3 := by
                  by_contra hn
                  have hqlb : 4 ≤ q := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases q
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
    ·
      rcases le_total s q with horder17 | horder17
      ·
        rcases le_total t p with horder18 | horder18
        ·
          have htlo : 2 ≤ t := by omega
          have hthi : t ≤ 3 := by
            by_contra hn
            have htlb : 4 ≤ t := by omega
            have hplb : 4 ≤ p := by omega
            have hslb : 4 ≤ s := by omega
            have hqlb : 4 ≤ q := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hslb : 4 ≤ s := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have hslo : 3 ≤ s := by omega
              have hshi : s ≤ 3 := by
                by_contra hn
                have hslb : 4 ≤ s := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases s
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hslb : 4 ≤ s := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have hslo : 3 ≤ s := by omega
              have hshi : s ≤ 3 := by
                by_contra hn
                have hslb : 4 ≤ s := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases s
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
        ·
          rcases le_total t s with horder19 | horder19
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have htlb : 4 ≤ t := by omega
              have hslb : 4 ≤ s := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have htlo : 3 ≤ t := by omega
              have hthi : t ≤ 3 := by
                by_contra hn
                have htlb : 4 ≤ t := by omega
                have hslb : 4 ≤ s := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hslo : 3 ≤ s := by omega
                have hshi : s ≤ 3 := by
                  by_contra hn
                  have hslb : 4 ≤ s := by omega
                  have hqlb : 4 ≤ q := by omega
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases s
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
          ·
            rcases le_total t q with horder20 | horder20
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hslb : 4 ≤ s := by omega
                have htlb : 4 ≤ t := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hslo : 3 ≤ s := by omega
                have hshi : s ≤ 3 := by
                  by_contra hn
                  have hslb : 4 ≤ s := by omega
                  have htlb : 4 ≤ t := by omega
                  have hqlb : 4 ≤ q := by omega
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases s
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hqlb : 4 ≤ q := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hslb : 4 ≤ s := by omega
                have hqlb : 4 ≤ q := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hslo : 3 ≤ s := by omega
                have hshi : s ≤ 3 := by
                  by_contra hn
                  have hslb : 4 ≤ s := by omega
                  have hqlb : 4 ≤ q := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases s
                ·
                  have hqlo : 3 ≤ q := by omega
                  have hqhi : q ≤ 3 := by
                    by_contra hn
                    have hqlb : 4 ≤ q := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases q
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
      ·
        rcases le_total t p with horder21 | horder21
        ·
          have htlo : 2 ≤ t := by omega
          have hthi : t ≤ 3 := by
            by_contra hn
            have htlb : 4 ≤ t := by omega
            have hplb : 4 ≤ p := by omega
            have hqlb : 4 ≤ q := by omega
            have hslb : 4 ≤ s := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              have hslb : 4 ≤ s := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hslb : 4 ≤ s := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              have hslb : 4 ≤ s := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hslb : 4 ≤ s := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
        ·
          rcases le_total t q with horder22 | horder22
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 3 := by
              by_contra hn
              have hplb : 4 ≤ p := by omega
              have htlb : 4 ≤ t := by omega
              have hqlb : 4 ≤ q := by omega
              have hslb : 4 ≤ s := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases p
            ·
              have htlo : 3 ≤ t := by omega
              have hthi : t ≤ 3 := by
                by_contra hn
                have htlb : 4 ≤ t := by omega
                have hqlb : 4 ≤ q := by omega
                have hslb : 4 ≤ s := by omega
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases t
              ·
                have hqlo : 3 ≤ q := by omega
                have hqhi : q ≤ 3 := by
                  by_contra hn
                  have hqlb : 4 ≤ q := by omega
                  have hslb : 4 ≤ s := by omega
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases q
                ·
                  norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
          ·
            rcases le_total t s with horder23 | horder23
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hqlb : 4 ≤ q := by omega
                have htlb : 4 ≤ t := by omega
                have hslb : 4 ≤ s := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hqlo : 3 ≤ q := by omega
                have hqhi : q ≤ 3 := by
                  by_contra hn
                  have hqlb : 4 ≤ q := by omega
                  have htlb : 4 ≤ t := by omega
                  have hslb : 4 ≤ s := by omega
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases q
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hslb : 4 ≤ s := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hqlb : 4 ≤ q := by omega
                have hslb : 4 ≤ s := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hqlo : 3 ≤ q := by omega
                have hqhi : q ≤ 3 := by
                  by_contra hn
                  have hqlb : 4 ≤ q := by omega
                  have hslb : 4 ≤ s := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases q
                ·
                  have hslo : 3 ≤ s := by omega
                  have hshi : s ≤ 3 := by
                    by_contra hn
                    have hslb : 4 ≤ s := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hslb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases s
                  ·
                    norm_num [signatureSum, canonicalTwoB] at hsig ⊢ <;> omega


def canonicalTwoC : List (List ℕ) :=
  [[3, 2, 1, 1, 2, 7],
   [7, 2, 1, 1, 2, 3]]


lemma canonicalTwoC_complete (p q t u : ℕ) (hp : 3 ≤ p) (hq : 2 ≤ q) (ht : 2 ≤ t) (hu : 3 ≤ u)
    (hsig : p*q*1*1*t*u=signatureSum p q 1 1 t u) :
    [p, q, 1, 1, t, u] ∈ canonicalTwoC := by
  rcases le_total q p with horder1 | horder1
  ·
    rcases le_total t q with horder2 | horder2
    ·
      rcases le_total u t with horder3 | horder3
      ·
        have hulo : 3 ≤ u := by omega
        have huhi : u ≤ 2 := by
          by_contra hn
          have hulb : 3 ≤ u := by omega
          have htlb : 3 ≤ t := by omega
          have hqlb : 3 ≤ q := by omega
          have hplb : 3 ≤ p := by omega
          obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        omega
      ·
        rcases le_total u q with horder4 | horder4
        ·
          have htlo : 2 ≤ t := by omega
          have hthi : t ≤ 2 := by
            by_contra hn
            have htlb : 3 ≤ t := by omega
            have hulb : 3 ≤ u := by omega
            have hqlb : 3 ≤ q := by omega
            have hplb : 3 ≤ p := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            have hulo : 3 ≤ u := by omega
            have huhi : u ≤ 3 := by
              by_contra hn
              have hulb : 4 ≤ u := by omega
              have hqlb : 4 ≤ q := by omega
              have hplb : 4 ≤ p := by omega
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases u
            ·
              have hqlo : 3 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
        ·
          rcases le_total u p with horder5 | horder5
          ·
            have htlo : 2 ≤ t := by omega
            have hthi : t ≤ 2 := by
              by_contra hn
              have htlb : 3 ≤ t := by omega
              have hqlb : 3 ≤ q := by omega
              have hulb : 3 ≤ u := by omega
              have hplb : 3 ≤ p := by omega
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases t
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hulb : 4 ≤ u := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hulo : 3 ≤ u := by omega
                have huhi : u ≤ 4 := by
                  by_contra hn
                  have hulb : 5 ≤ u := by omega
                  have hplb : 5 ≤ p := by omega
                  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases u
                ·
                  norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
              ·
                have hulo : 3 ≤ u := by omega
                have huhi : u ≤ 3 := by
                  by_contra hn
                  have hulb : 4 ≤ u := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases u
                ·
                  norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
          ·
            have htlo : 2 ≤ t := by omega
            have hthi : t ≤ 2 := by
              by_contra hn
              have htlb : 3 ≤ t := by omega
              have hqlb : 3 ≤ q := by omega
              have hplb : 3 ≤ p := by omega
              have hulb : 3 ≤ u := by omega
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases t
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 3 := by
                by_contra hn
                have hqlb : 4 ≤ q := by omega
                have hplb : 4 ≤ p := by omega
                have hulb : 4 ≤ u := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 4 := by
                  by_contra hn
                  have hplb : 5 ≤ p := by omega
                  have hulb : 5 ≤ u := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
                ·
                  norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have hulb : 4 ≤ u := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
    ·
      rcases le_total t p with horder6 | horder6
      ·
        rcases le_total u q with horder7 | horder7
        ·
          have hulo : 3 ≤ u := by omega
          have huhi : u ≤ 2 := by
            by_contra hn
            have hulb : 3 ≤ u := by omega
            have hqlb : 3 ≤ q := by omega
            have htlb : 3 ≤ t := by omega
            have hplb : 3 ≤ p := by omega
            obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          omega
        ·
          rcases le_total u t with horder8 | horder8
          ·
            have hqlo : 2 ≤ q := by omega
            have hqhi : q ≤ 2 := by
              by_contra hn
              have hqlb : 3 ≤ q := by omega
              have hulb : 3 ≤ u := by omega
              have htlb : 3 ≤ t := by omega
              have hplb : 3 ≤ p := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have hulo : 3 ≤ u := by omega
              have huhi : u ≤ 3 := by
                by_contra hn
                have hulb : 4 ≤ u := by omega
                have htlb : 4 ≤ t := by omega
                have hplb : 4 ≤ p := by omega
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases u
              ·
                have htlo : 3 ≤ t := by omega
                have hthi : t ≤ 3 := by
                  by_contra hn
                  have htlb : 4 ≤ t := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases t
                ·
                  norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
          ·
            rcases le_total u p with horder9 | horder9
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 2 := by
                by_contra hn
                have hqlb : 3 ≤ q := by omega
                have htlb : 3 ≤ t := by omega
                have hulb : 3 ≤ u := by omega
                have hplb : 3 ≤ p := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have htlo : 2 ≤ t := by omega
                have hthi : t ≤ 3 := by
                  by_contra hn
                  have htlb : 4 ≤ t := by omega
                  have hulb : 4 ≤ u := by omega
                  have hplb : 4 ≤ p := by omega
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases t
                ·
                  have hulo : 3 ≤ u := by omega
                  have huhi : u ≤ 4 := by
                    by_contra hn
                    have hulb : 5 ≤ u := by omega
                    have hplb : 5 ≤ p := by omega
                    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases u
                  ·
                    norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
                ·
                  have hulo : 3 ≤ u := by omega
                  have huhi : u ≤ 3 := by
                    by_contra hn
                    have hulb : 4 ≤ u := by omega
                    have hplb : 4 ≤ p := by omega
                    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases u
                  ·
                    norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 2 := by
                by_contra hn
                have hqlb : 3 ≤ q := by omega
                have htlb : 3 ≤ t := by omega
                have hplb : 3 ≤ p := by omega
                have hulb : 3 ≤ u := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have htlo : 2 ≤ t := by omega
                have hthi : t ≤ 3 := by
                  by_contra hn
                  have htlb : 4 ≤ t := by omega
                  have hplb : 4 ≤ p := by omega
                  have hulb : 4 ≤ u := by omega
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases t
                ·
                  have hplo : 3 ≤ p := by omega
                  have hphi : p ≤ 4 := by
                    by_contra hn
                    have hplb : 5 ≤ p := by omega
                    have hulb : 5 ≤ u := by omega
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases p
                  ·
                    norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
                  ·
                    norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
                ·
                  have hplo : 3 ≤ p := by omega
                  have hphi : p ≤ 3 := by
                    by_contra hn
                    have hplb : 4 ≤ p := by omega
                    have hulb : 4 ≤ u := by omega
                    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases p
                  ·
                    norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
      ·
        rcases le_total u q with horder10 | horder10
        ·
          have hulo : 3 ≤ u := by omega
          have huhi : u ≤ 2 := by
            by_contra hn
            have hulb : 3 ≤ u := by omega
            have hqlb : 3 ≤ q := by omega
            have hplb : 3 ≤ p := by omega
            have htlb : 3 ≤ t := by omega
            obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          omega
        ·
          rcases le_total u p with horder11 | horder11
          ·
            have hqlo : 2 ≤ q := by omega
            have hqhi : q ≤ 2 := by
              by_contra hn
              have hqlb : 3 ≤ q := by omega
              have hulb : 3 ≤ u := by omega
              have hplb : 3 ≤ p := by omega
              have htlb : 3 ≤ t := by omega
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases q
            ·
              have hulo : 3 ≤ u := by omega
              have huhi : u ≤ 3 := by
                by_contra hn
                have hulb : 4 ≤ u := by omega
                have hplb : 4 ≤ p := by omega
                have htlb : 4 ≤ t := by omega
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases u
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
          ·
            rcases le_total u t with horder12 | horder12
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 2 := by
                by_contra hn
                have hqlb : 3 ≤ q := by omega
                have hplb : 3 ≤ p := by omega
                have hulb : 3 ≤ u := by omega
                have htlb : 3 ≤ t := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have hulb : 4 ≤ u := by omega
                  have htlb : 4 ≤ t := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  have hulo : 3 ≤ u := by omega
                  have huhi : u ≤ 3 := by
                    by_contra hn
                    have hulb : 4 ≤ u := by omega
                    have htlb : 4 ≤ t := by omega
                    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases u
                  ·
                    norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
            ·
              have hqlo : 2 ≤ q := by omega
              have hqhi : q ≤ 2 := by
                by_contra hn
                have hqlb : 3 ≤ q := by omega
                have hplb : 3 ≤ p := by omega
                have htlb : 3 ≤ t := by omega
                have hulb : 3 ≤ u := by omega
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases q
              ·
                have hplo : 3 ≤ p := by omega
                have hphi : p ≤ 3 := by
                  by_contra hn
                  have hplb : 4 ≤ p := by omega
                  have htlb : 4 ≤ t := by omega
                  have hulb : 4 ≤ u := by omega
                  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases p
                ·
                  have htlo : 3 ≤ t := by omega
                  have hthi : t ≤ 3 := by
                    by_contra hn
                    have htlb : 4 ≤ t := by omega
                    have hulb : 4 ≤ u := by omega
                    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                    simp only [signatureSum] at hsig
                    ring_nf at hsig <;> omega
                  interval_cases t
                  ·
                    norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
  ·
    rcases le_total t p with horder13 | horder13
    ·
      rcases le_total u t with horder14 | horder14
      ·
        have hulo : 3 ≤ u := by omega
        have huhi : u ≤ 2 := by
          by_contra hn
          have hulb : 3 ≤ u := by omega
          have htlb : 3 ≤ t := by omega
          have hplb : 3 ≤ p := by omega
          have hqlb : 3 ≤ q := by omega
          obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        omega
      ·
        rcases le_total u p with horder15 | horder15
        ·
          have htlo : 2 ≤ t := by omega
          have hthi : t ≤ 2 := by
            by_contra hn
            have htlb : 3 ≤ t := by omega
            have hulb : 3 ≤ u := by omega
            have hplb : 3 ≤ p := by omega
            have hqlb : 3 ≤ q := by omega
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          interval_cases t
          ·
            have hulo : 3 ≤ u := by omega
            have huhi : u ≤ 3 := by
              by_contra hn
              have hulb : 4 ≤ u := by omega
              have hplb : 4 ≤ p := by omega
              have hqlb : 4 ≤ q := by omega
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases u
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
        ·
          rcases le_total u q with horder16 | horder16
          ·
            have htlo : 2 ≤ t := by omega
            have hthi : t ≤ 2 := by
              by_contra hn
              have htlb : 3 ≤ t := by omega
              have hplb : 3 ≤ p := by omega
              have hulb : 3 ≤ u := by omega
              have hqlb : 3 ≤ q := by omega
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases t
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hulb : 4 ≤ u := by omega
                have hqlb : 4 ≤ q := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hulo : 3 ≤ u := by omega
                have huhi : u ≤ 3 := by
                  by_contra hn
                  have hulb : 4 ≤ u := by omega
                  have hqlb : 4 ≤ q := by omega
                  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases u
                ·
                  norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
          ·
            have htlo : 2 ≤ t := by omega
            have hthi : t ≤ 2 := by
              by_contra hn
              have htlb : 3 ≤ t := by omega
              have hplb : 3 ≤ p := by omega
              have hqlb : 3 ≤ q := by omega
              have hulb : 3 ≤ u := by omega
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            interval_cases t
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 3 := by
                by_contra hn
                have hplb : 4 ≤ p := by omega
                have hqlb : 4 ≤ q := by omega
                have hulb : 4 ≤ u := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              interval_cases p
              ·
                have hqlo : 3 ≤ q := by omega
                have hqhi : q ≤ 3 := by
                  by_contra hn
                  have hqlb : 4 ≤ q := by omega
                  have hulb : 4 ≤ u := by omega
                  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                  simp only [signatureSum] at hsig
                  ring_nf at hsig <;> omega
                interval_cases q
                ·
                  norm_num [signatureSum, canonicalTwoC] at hsig ⊢ <;> omega
    ·
      rcases le_total t q with horder17 | horder17
      ·
        rcases le_total u p with horder18 | horder18
        ·
          have hulo : 3 ≤ u := by omega
          have huhi : u ≤ 2 := by
            by_contra hn
            have hulb : 3 ≤ u := by omega
            have hplb : 3 ≤ p := by omega
            have htlb : 3 ≤ t := by omega
            have hqlb : 3 ≤ q := by omega
            obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          omega
        ·
          rcases le_total u t with horder19 | horder19
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 2 := by
              by_contra hn
              have hplb : 3 ≤ p := by omega
              have hulb : 3 ≤ u := by omega
              have htlb : 3 ≤ t := by omega
              have hqlb : 3 ≤ q := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            omega
          ·
            rcases le_total u q with horder20 | horder20
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 2 := by
                by_contra hn
                have hplb : 3 ≤ p := by omega
                have htlb : 3 ≤ t := by omega
                have hulb : 3 ≤ u := by omega
                have hqlb : 3 ≤ q := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              omega
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 2 := by
                by_contra hn
                have hplb : 3 ≤ p := by omega
                have htlb : 3 ≤ t := by omega
                have hqlb : 3 ≤ q := by omega
                have hulb : 3 ≤ u := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              omega
      ·
        rcases le_total u p with horder21 | horder21
        ·
          have hulo : 3 ≤ u := by omega
          have huhi : u ≤ 2 := by
            by_contra hn
            have hulb : 3 ≤ u := by omega
            have hplb : 3 ≤ p := by omega
            have hqlb : 3 ≤ q := by omega
            have htlb : 3 ≤ t := by omega
            obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
            obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
            obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
            simp only [signatureSum] at hsig
            ring_nf at hsig <;> omega
          omega
        ·
          rcases le_total u q with horder22 | horder22
          ·
            have hplo : 3 ≤ p := by omega
            have hphi : p ≤ 2 := by
              by_contra hn
              have hplb : 3 ≤ p := by omega
              have hulb : 3 ≤ u := by omega
              have hqlb : 3 ≤ q := by omega
              have htlb : 3 ≤ t := by omega
              obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
              obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
              obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
              obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
              simp only [signatureSum] at hsig
              ring_nf at hsig <;> omega
            omega
          ·
            rcases le_total u t with horder23 | horder23
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 2 := by
                by_contra hn
                have hplb : 3 ≤ p := by omega
                have hqlb : 3 ≤ q := by omega
                have hulb : 3 ≤ u := by omega
                have htlb : 3 ≤ t := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              omega
            ·
              have hplo : 3 ≤ p := by omega
              have hphi : p ≤ 2 := by
                by_contra hn
                have hplb : 3 ≤ p := by omega
                have hqlb : 3 ≤ q := by omega
                have htlb : 3 ≤ t := by omega
                have hulb : 3 ≤ u := by omega
                obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hplb
                obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hqlb
                obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le htlb
                obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hulb
                simp only [signatureSum] at hsig
                ring_nf at hsig <;> omega
              omega


def allowedSignatures : List (List ℕ) :=
  [[1, 2, 1, 1, 5, 13],
   [1, 2, 1, 1, 11, 5],
   [1, 2, 1, 3, 3, 7],
   [1, 2, 1, 5, 2, 37],
   [1, 2, 1, 5, 11, 1],
   [1, 2, 1, 7, 3, 3],
   [1, 2, 1, 13, 5, 1],
   [1, 2, 1, 37, 2, 5],
   [1, 2, 3, 1, 2, 11],
   [1, 2, 3, 1, 5, 3],
   [1, 2, 3, 7, 2, 1],
   [1, 2, 5, 1, 2, 5],
   [1, 2, 7, 3, 2, 1],
   [1, 2, 11, 1, 2, 3],
   [1, 3, 1, 1, 7, 5],
   [1, 3, 1, 1, 19, 3],
   [1, 3, 1, 3, 19, 1],
   [1, 3, 1, 5, 7, 1],
   [1, 3, 3, 1, 3, 3],
   [1, 3, 7, 1, 19, 1],
   [1, 3, 13, 1, 7, 1],
   [1, 5, 1, 1, 5, 5],
   [1, 5, 1, 5, 5, 1],
   [1, 5, 3, 1, 2, 3],
   [1, 5, 3, 1, 17, 1],
   [1, 5, 5, 1, 5, 1],
   [1, 5, 13, 1, 2, 1],
   [1, 7, 1, 1, 3, 13],
   [1, 7, 1, 1, 7, 3],
   [1, 7, 1, 3, 7, 1],
   [1, 7, 1, 13, 3, 1],
   [1, 7, 3, 1, 7, 1],
   [1, 7, 5, 1, 3, 1],
   [1, 11, 5, 1, 2, 1],
   [1, 17, 1, 1, 5, 3],
   [1, 17, 1, 3, 5, 1],
   [1, 19, 1, 1, 3, 7],
   [1, 19, 1, 7, 3, 1],
   [1, 19, 3, 1, 3, 1],
   [3, 2, 1, 1, 2, 7],
   [3, 2, 1, 3, 5, 1],
   [3, 2, 1, 11, 2, 1],
   [3, 3, 1, 3, 3, 1],
   [3, 3, 7, 1, 2, 1],
   [3, 5, 1, 1, 17, 1],
   [3, 5, 1, 3, 2, 1],
   [3, 7, 1, 1, 7, 1],
   [3, 19, 1, 1, 3, 1],
   [5, 2, 1, 5, 2, 1],
   [5, 2, 37, 1, 2, 1],
   [5, 5, 1, 1, 5, 1],
   [5, 7, 1, 1, 3, 1],
   [5, 11, 1, 1, 2, 1],
   [7, 2, 1, 1, 2, 3],
   [7, 3, 1, 1, 19, 1],
   [7, 3, 3, 1, 2, 1],
   [11, 2, 1, 3, 2, 1],
   [13, 3, 1, 1, 7, 1],
   [13, 5, 1, 1, 2, 1],
   [37, 2, 5, 1, 2, 1]]



theorem signature_candidates (p q r s t u : ℕ)
    (hp : p=1 ∨ (p.Prime ∧ 3 ≤ p)) (hqp : q.Prime)
    (hr : r=1 ∨ (r.Prime ∧ 3 ≤ r))
    (hs : s=1 ∨ (s.Prime ∧ 3 ≤ s)) (htp : t.Prime)
    (hu : u=1 ∨ (u.Prime ∧ 3 ≤ u))
    (hsig : p*q*r*s*t*u=signatureSum p q r s t u) :
    [p,q,r,s,t,u] ∈ allowedSignatures := by
  have hq : 2 ≤ q := hqp.two_le
  have ht : 2 ≤ t := htp.two_le
  rcases hp with rfl | ⟨hpp, hp⟩
  ·
    rcases hr with rfl | ⟨hrp, hr⟩
    ·
      rcases hs with rfl | ⟨hsp, hs⟩
      ·
        rcases hu with rfl | ⟨hup, hu⟩
        ·
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        ·
          have heq : 1*t*u*1*q*1=signatureSum 1 t u 1 q 1 := by
            simp only [signatureSum] at hsig ⊢
            ring_nf at hsig ⊢
            exact hsig
          have hm := canonicalOne_complete t u q (by omega) (by omega) (by omega) heq
          simp only [canonicalOne, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=35 := by omega
            subst q
            have htv : t=3 := by omega
            subst t
            have huv : u=6 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=19 := by omega
            subst q
            have htv : t=3 := by omega
            subst t
            have huv : u=7 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=11 := by omega
            subst q
            have htv : t=3 := by omega
            subst t
            have huv : u=9 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=7 := by omega
            subst q
            have htv : t=3 := by omega
            subst t
            have huv : u=13 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have htv : t=3 := by omega
            subst t
            have huv : u=21 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=4 := by omega
            subst q
            have htv : t=3 := by omega
            subst t
            have huv : u=37 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=9 := by omega
            subst q
            have htv : t=4 := by omega
            subst t
            have huv : u=5 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=4 := by omega
            subst q
            have htv : t=4 := by omega
            subst t
            have huv : u=9 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have htv : t=4 := by omega
            subst t
            have huv : u=13 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have htv : t=4 := by omega
            subst t
            have huv : u=33 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=17 := by omega
            subst q
            have htv : t=5 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have htv : t=5 := by omega
            subst t
            have huv : u=5 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have htv : t=5 := by omega
            subst t
            have huv : u=13 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have htv : t=6 := by omega
            subst t
            have huv : u=9 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=7 := by omega
            subst q
            have htv : t=7 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have htv : t=7 := by omega
            subst t
            have huv : u=5 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have htv : t=9 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have htv : t=11 := by omega
            subst t
            have huv : u=5 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have htv : t=19 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
      ·
        rcases hu with rfl | ⟨hup, hu⟩
        ·
          have heq : 1*t*s*1*q*1=signatureSum 1 t s 1 q 1 := by
            simp only [signatureSum] at hsig ⊢
            ring_nf at hsig ⊢
            exact hsig
          have hm := canonicalOne_complete t s q (by omega) (by omega) (by omega) heq
          simp only [canonicalOne, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=35 := by omega
            subst q
            have hsv : s=6 := by omega
            subst s
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=19 := by omega
            subst q
            have hsv : s=7 := by omega
            subst s
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=11 := by omega
            subst q
            have hsv : s=9 := by omega
            subst s
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=7 := by omega
            subst q
            have hsv : s=13 := by omega
            subst s
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have hsv : s=21 := by omega
            subst s
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=4 := by omega
            subst q
            have hsv : s=37 := by omega
            subst s
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=9 := by omega
            subst q
            have hsv : s=5 := by omega
            subst s
            have htv : t=4 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=4 := by omega
            subst q
            have hsv : s=9 := by omega
            subst s
            have htv : t=4 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hsv : s=13 := by omega
            subst s
            have htv : t=4 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hsv : s=33 := by omega
            subst s
            have htv : t=4 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=17 := by omega
            subst q
            have hsv : s=3 := by omega
            subst s
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have hsv : s=5 := by omega
            subst s
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hsv : s=13 := by omega
            subst s
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hsv : s=9 := by omega
            subst s
            have htv : t=6 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=7 := by omega
            subst q
            have hsv : s=3 := by omega
            subst s
            have htv : t=7 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hsv : s=5 := by omega
            subst s
            have htv : t=7 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have hsv : s=3 := by omega
            subst s
            have htv : t=9 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hsv : s=5 := by omega
            subst s
            have htv : t=11 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hsv : s=3 := by omega
            subst s
            have htv : t=19 := by omega
            subst t
            norm_num [allowedSignatures] at *
        ·
          have heq : s*t*u*1*q*1=signatureSum s t u 1 q 1 := by
            simp only [signatureSum] at hsig ⊢
            ring_nf at hsig ⊢
            exact hsig
          have hm := canonicalTwoA_complete s t u q (by omega) (by omega) (by omega) (by omega) heq
          simp only [canonicalTwoA, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hsv : s=3 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            have huv : u=35 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hsv : s=3 := by omega
            subst s
            have htv : t=3 := by omega
            subst t
            have huv : u=7 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have hsv : s=4 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            have huv : u=6 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hsv : s=5 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            have huv : u=9 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hsv : s=5 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            have huv : u=37 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have hsv : s=6 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            have huv : u=4 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hsv : s=7 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            have huv : u=15 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hsv : s=7 := by omega
            subst s
            have htv : t=3 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hsv : s=9 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            have huv : u=5 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hsv : s=15 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            have huv : u=7 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hsv : s=35 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hsv : s=37 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            have huv : u=5 := by omega
            subst u
            norm_num [allowedSignatures] at *
    ·
      rcases hs with rfl | ⟨hsp, hs⟩
      ·
        rcases hu with rfl | ⟨hup, hu⟩
        ·
          have heq : 1*q*r*1*t*1=signatureSum 1 q r 1 t 1 := by
            simp only [signatureSum] at hsig ⊢
            ring_nf at hsig ⊢
            exact hsig
          have hm := canonicalOne_complete q r t (by omega) (by omega) (by omega) heq
          simp only [canonicalOne, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hrv : r=6 := by omega
            subst r
            have htv : t=35 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hrv : r=7 := by omega
            subst r
            have htv : t=19 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hrv : r=9 := by omega
            subst r
            have htv : t=11 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hrv : r=13 := by omega
            subst r
            have htv : t=7 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hrv : r=21 := by omega
            subst r
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hrv : r=37 := by omega
            subst r
            have htv : t=4 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=4 := by omega
            subst q
            have hrv : r=5 := by omega
            subst r
            have htv : t=9 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=4 := by omega
            subst q
            have hrv : r=9 := by omega
            subst r
            have htv : t=4 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=4 := by omega
            subst q
            have hrv : r=13 := by omega
            subst r
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=4 := by omega
            subst q
            have hrv : r=33 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have htv : t=17 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have hrv : r=5 := by omega
            subst r
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have hrv : r=13 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=6 := by omega
            subst q
            have hrv : r=9 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=7 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have htv : t=7 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=7 := by omega
            subst q
            have hrv : r=5 := by omega
            subst r
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=9 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=11 := by omega
            subst q
            have hrv : r=5 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=19 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
        ·
          have heq : r*q*1*u*t*1=signatureSum r q 1 u t 1 := by
            simp only [signatureSum] at hsig ⊢
            ring_nf at hsig ⊢
            exact hsig
          have hm := canonicalTwoB_complete r q u t (by omega) (by omega) (by omega) (by omega) heq
          simp only [canonicalTwoB, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm | hm | hm
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have htv : t=5 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            have huv : u=11 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=3 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have htv : t=3 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=5 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hrv : r=5 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            have huv : u=5 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hrv : r=11 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
      ·
        rcases hu with rfl | ⟨hup, hu⟩
        ·
          have heq : s*t*1*1*q*r=signatureSum s t 1 1 q r := by
            simp only [signatureSum] at hsig ⊢
            ring_nf at hsig ⊢
            exact hsig
          have hm := canonicalTwoC_complete s t q r (by omega) (by omega) (by omega) (by omega) heq
          simp only [canonicalTwoC, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hrv : r=7 := by omega
            subst r
            have hsv : s=3 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hqv : q=2 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have hsv : s=7 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
        ·
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hq
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
          obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hs
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ht
          obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hu
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
  ·
    rcases hr with rfl | ⟨hrp, hr⟩
    ·
      rcases hs with rfl | ⟨hsp, hs⟩
      ·
        rcases hu with rfl | ⟨hup, hu⟩
        ·
          have heq : 1*q*p*1*t*1=signatureSum 1 q p 1 t 1 := by
            simp only [signatureSum] at hsig ⊢
            ring_nf at hsig ⊢
            exact hsig
          have hm := canonicalOne_complete q p t (by omega) (by omega) (by omega) heq
          simp only [canonicalOne, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=6 := by omega
            subst p
            have hqv : q=3 := by omega
            subst q
            have htv : t=35 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=7 := by omega
            subst p
            have hqv : q=3 := by omega
            subst q
            have htv : t=19 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=9 := by omega
            subst p
            have hqv : q=3 := by omega
            subst q
            have htv : t=11 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=13 := by omega
            subst p
            have hqv : q=3 := by omega
            subst q
            have htv : t=7 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=21 := by omega
            subst p
            have hqv : q=3 := by omega
            subst q
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=37 := by omega
            subst p
            have hqv : q=3 := by omega
            subst q
            have htv : t=4 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=5 := by omega
            subst p
            have hqv : q=4 := by omega
            subst q
            have htv : t=9 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=9 := by omega
            subst p
            have hqv : q=4 := by omega
            subst q
            have htv : t=4 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=13 := by omega
            subst p
            have hqv : q=4 := by omega
            subst q
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=33 := by omega
            subst p
            have hqv : q=4 := by omega
            subst q
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=5 := by omega
            subst q
            have htv : t=17 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=5 := by omega
            subst p
            have hqv : q=5 := by omega
            subst q
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=13 := by omega
            subst p
            have hqv : q=5 := by omega
            subst q
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=9 := by omega
            subst p
            have hqv : q=6 := by omega
            subst q
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=7 := by omega
            subst q
            have htv : t=7 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=5 := by omega
            subst p
            have hqv : q=7 := by omega
            subst q
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=9 := by omega
            subst q
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=5 := by omega
            subst p
            have hqv : q=11 := by omega
            subst q
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=19 := by omega
            subst q
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
        ·
          have heq : p*q*1*1*t*u=signatureSum p q 1 1 t u := by
            simp only [signatureSum] at hsig ⊢
            ring_nf at hsig ⊢
            exact hsig
          have hm := canonicalTwoC_complete p q t u (by omega) (by omega) (by omega) (by omega) heq
          simp only [canonicalTwoC, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have htv : t=2 := by omega
            subst t
            have huv : u=7 := by omega
            subst u
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=7 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have htv : t=2 := by omega
            subst t
            have huv : u=3 := by omega
            subst u
            norm_num [allowedSignatures] at *
      ·
        rcases hu with rfl | ⟨hup, hu⟩
        ·
          have heq : p*q*1*s*t*1=signatureSum p q 1 s t 1 := by
            simp only [signatureSum] at hsig ⊢
            ring_nf at hsig ⊢
            exact hsig
          have hm := canonicalTwoB_complete p q s t (by omega) (by omega) (by omega) (by omega) heq
          simp only [canonicalTwoB, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm | hm | hm
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hsv : s=3 := by omega
            subst s
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hsv : s=11 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=3 := by omega
            subst q
            have hsv : s=3 := by omega
            subst s
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=5 := by omega
            subst q
            have hsv : s=3 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=5 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hsv : s=5 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=11 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hsv : s=3 := by omega
            subst s
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
        ·
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hp
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hq
          obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hs
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ht
          obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hu
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
    ·
      rcases hs with rfl | ⟨hsp, hs⟩
      ·
        rcases hu with rfl | ⟨hup, hu⟩
        ·
          have heq : p*q*r*1*t*1=signatureSum p q r 1 t 1 := by
            simp only [signatureSum] at hsig ⊢
            ring_nf at hsig ⊢
            exact hsig
          have hm := canonicalTwoA_complete p q r t (by omega) (by omega) (by omega) (by omega) heq
          simp only [canonicalTwoA, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hrv : r=35 := by omega
            subst r
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=3 := by omega
            subst p
            have hqv : q=3 := by omega
            subst q
            have hrv : r=7 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=4 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hrv : r=6 := by omega
            subst r
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=5 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hrv : r=9 := by omega
            subst r
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=5 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hrv : r=37 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=6 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hrv : r=4 := by omega
            subst r
            have htv : t=5 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=7 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hrv : r=15 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=7 := by omega
            subst p
            have hqv : q=3 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=9 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hrv : r=5 := by omega
            subst r
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=15 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hrv : r=7 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=35 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hrv : r=3 := by omega
            subst r
            have htv : t=3 := by omega
            subst t
            norm_num [allowedSignatures] at *
          ·
            simp only [List.cons.injEq] at hm
            have hpv : p=37 := by omega
            subst p
            have hqv : q=2 := by omega
            subst q
            have hrv : r=5 := by omega
            subst r
            have htv : t=2 := by omega
            subst t
            norm_num [allowedSignatures] at *
        ·
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hp
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hq
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ht
          obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hu
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
      ·
        rcases hu with rfl | ⟨hup, hu⟩
        ·
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hp
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hq
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
          obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hs
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ht
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega
        ·
          obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hp
          obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hq
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
          obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hs
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ht
          obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hu
          simp only [signatureSum] at hsig
          ring_nf at hsig <;> omega

/-! Realizability and unbounded primitive cycle classification. -/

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

structure SixTrace (a b c d e f : ℕ) : Prop where
  h₀ : reduceSum (a+b)=c
  h₁ : reduceSum (b+c)=d
  h₂ : reduceSum (c+d)=e
  h₃ : reduceSum (d+e)=f
  h₄ : reduceSum (e+f)=a
  h₅ : reduceSum (f+a)=b

lemma trace_sizes {a b c d e f : ℕ} (H : SixTrace a b c d e f)
    (ha : 0<a) (hb : 0<b) :
    2≤a ∧ 2≤b ∧ 2≤c ∧ 2≤d ∧ 2≤e ∧ 2≤f := by
  have hc := H.h₀ ▸ reduce_ge_two (a+b) (by omega)
  have hd := H.h₁ ▸ reduce_ge_two (b+c) (by omega)
  have he := H.h₂ ▸ reduce_ge_two (c+d) (by omega)
  have hf := H.h₃ ▸ reduce_ge_two (d+e) (by omega)
  have ha' := H.h₄ ▸ reduce_ge_two (e+f) (by omega)
  have hb' := H.h₅ ▸ reduce_ge_two (f+a) (by omega)
  omega

lemma divisor_pos (s : ℕ) (hs : 2 ≤ s) : 0<divisor s := by
  rcases divisor_cases s hs with hh | hh
  · omega
  · exact hh.pos

lemma odd_factor_cases (s : ℕ) (hs : 2 ≤ s) (ho : s%2=1) :
    divisor s=1 ∨ ((divisor s).Prime ∧ 3≤divisor s) := by
  rcases divisor_cases s hs with hh | hh
  · exact Or.inl hh.1
  · right
    refine ⟨hh, ?_⟩
    have hprod := divisor_mul s hs
    have hp2 := hh.two_le
    rcases hh.eq_two_or_odd with hp | hp
    · rw [hp] at hprod
      omega
    · omega

lemma even_factor_prime (s : ℕ) (hs : 2<s) (ho : s%2=0) : (divisor s).Prime := by
  apply divisor_prime s (by omega)
  intro hp
  rcases hp.eq_two_or_odd with hp | hp <;> omega

def KnownEvenTrace (a b c d e f : ℕ) : Prop :=
  [a,b,c,d,e,f] ∈ [[2,3,5,4,3,7], [4,3,7,2,3,5],
    [2,5,7,4,11,3], [4,11,3,2,5,7]]

lemma coprime_proportional (a b x y : ℕ) (hab : a.Coprime b) (hxy : x.Coprime y)
    (hx : 0<x) (heq : a*y=b*x) : a=x ∧ b=y := by
  have hax : a ∣ x := hab.dvd_of_dvd_mul_right ⟨y, by nlinarith [heq]⟩
  have hxa : x ∣ a := hxy.dvd_of_dvd_mul_right ⟨b, by nlinarith [heq]⟩
  have ha := Nat.dvd_antisymm hax hxa
  exact ⟨ha, by nlinarith [heq]⟩

lemma even_trace_parities {a b c d e f : ℕ} (H : SixTrace a b c d e f)
    (ha : 0<a) (hb : 0<b) (hea : a%2=0) (hob : b%2=1) :
    c%2=1 ∧ d%2=0 ∧ e%2=1 ∧ f%2=1 := by
  obtain ⟨_, _, hc, hd, he, _⟩ := trace_sizes H ha hb
  have hpc := reduce_parity (a+b) (by omega)
  have hpd := reduce_parity (b+c) (by omega)
  have hpe := reduce_parity (c+d) (by omega)
  have hpf := reduce_parity (d+e) (by omega)
  rw [H.h₀, Nat.add_mod] at hpc
  rw [H.h₁, Nat.add_mod] at hpd
  rw [H.h₂, Nat.add_mod] at hpe
  rw [H.h₃, Nat.add_mod] at hpf
  omega

lemma trace_equations {a b c d e f : ℕ} (H : SixTrace a b c d e f)
    (ha : 0<a) (hb : 0<b) :
    c*divisor (a+b)=a+b ∧ d*divisor (b+c)=b+c ∧ e*divisor (c+d)=c+d ∧
    f*divisor (d+e)=d+e ∧ a*divisor (e+f)=e+f ∧ b*divisor (f+a)=f+a := by
  obtain ⟨_, _, hc, hd, he, hf⟩ := trace_sizes H ha hb
  exact ⟨by simpa only [H.h₀] using divisor_mul (a+b) (by omega),
    by simpa only [H.h₁] using divisor_mul (b+c) (by omega),
    by simpa only [H.h₂] using divisor_mul (c+d) (by omega),
    by simpa only [H.h₃] using divisor_mul (d+e) (by omega),
    by simpa only [H.h₄] using divisor_mul (e+f) (by omega),
    by simpa only [H.h₅] using divisor_mul (f+a) (by omega)⟩

theorem even_trace_signature_candidates {a b c d e f : ℕ} (H : SixTrace a b c d e f)
    (ha : 0<a) (hb : 0<b) (hea : a%2=0) (hob : b%2=1) :
    [divisor (a+b),divisor (b+c),divisor (c+d),divisor (d+e),divisor (e+f),divisor (f+a)]
      ∈ allowedSignatures := by
  obtain ⟨ha2, hb2, hc2, hd2, he2, hf2⟩ := trace_sizes H ha hb
  obtain ⟨hcodd, hdeven, heodd, hfodd⟩ := even_trace_parities H ha hb hea hob
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := trace_equations H ha hb
  apply signature_candidates
  · apply odd_factor_cases (a+b) (by omega); omega
  · apply even_factor_prime (b+c) (by omega); omega
  · apply odd_factor_cases (c+d) (by omega); omega
  · apply odd_factor_cases (d+e) (by omega); omega
  · apply even_factor_prime (e+f) (by omega); omega
  · apply odd_factor_cases (f+a) (by omega); omega
  · exact six_signature_equation a b c d e f _ _ _ _ _ _ ha
      (divisor_pos _ (by omega)) (divisor_pos _ (by omega))
      (divisor_pos _ (by omega)) (divisor_pos _ (by omega))
      (divisor_pos _ (by omega)) (divisor_pos _ (by omega)) h₀ h₁ h₂ h₃ h₄ h₅



/-- Coprimality fixes the scale of each exact signature solution. The actual
largest-factor update eliminates every candidate except four even rotations. -/
theorem candidate_realizability (a b c d e f p q r s t u : ℕ)
    (H : SixTrace a b c d e f) (hcop : a.Coprime b)
    (hword : [p,q,r,s,t,u] ∈ allowedSignatures)
    (h₀ : c*p=a+b) (h₁ : d*q=b+c) (h₂ : e*r=c+d)
    (h₃ : f*s=d+e) (h₄ : a*t=e+f) (h₅ : b*u=f+a) :
    KnownEvenTrace a b c d e f := by
  simp only [allowedSignatures, List.mem_cons, List.not_mem_nil, or_false] at hword
  rcases hword with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=5 := by omega
    subst t
    have huv : u=13 := by omega
    subst u
    have hab : a=10 ∧ b=3 := coprime_proportional a b 10 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=13 := by omega
    subst c
    have hdv : d=8 := by omega
    subst d
    have hev : e=21 := by omega
    subst e
    have hfv : f=29 := by omega
    subst f
    have hbad : reduceSum (13+8)≠21 := by decide +kernel
    exact False.elim (hbad H.h₂)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=11 := by omega
    subst t
    have huv : u=5 := by omega
    subst u
    have hab : a=2 ∧ b=3 := coprime_proportional a b 2 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=5 := by omega
    subst c
    have hdv : d=4 := by omega
    subst d
    have hev : e=9 := by omega
    subst e
    have hfv : f=13 := by omega
    subst f
    have hbad : reduceSum (5+4)≠9 := by decide +kernel
    exact False.elim (hbad H.h₂)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=3 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=7 := by omega
    subst u
    have hab : a=18 ∧ b=5 := coprime_proportional a b 18 5
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=23 := by omega
    subst c
    have hdv : d=14 := by omega
    subst d
    have hev : e=37 := by omega
    subst e
    have hfv : f=17 := by omega
    subst f
    have hbad : reduceSum (5+23)≠14 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=5 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=37 := by omega
    subst u
    have hab : a=26 ∧ b=1 := coprime_proportional a b 26 1
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=27 := by omega
    subst c
    have hdv : d=14 := by omega
    subst d
    have hev : e=41 := by omega
    subst e
    have hfv : f=11 := by omega
    subst f
    have hbad : reduceSum (26+1)≠27 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=5 := by omega
    subst s
    have htv : t=11 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=2 ∧ b=7 := coprime_proportional a b 2 7
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=9 := by omega
    subst c
    have hdv : d=8 := by omega
    subst d
    have hev : e=17 := by omega
    subst e
    have hfv : f=5 := by omega
    subst f
    have hbad : reduceSum (2+7)≠9 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=7 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=3 := by omega
    subst u
    have hab : a=2 ∧ b=1 := coprime_proportional a b 2 1
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=3 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=5 := by omega
    subst e
    have hfv : f=1 := by omega
    subst f
    have hbad : reduceSum (2+5)≠1 := by decide +kernel
    exact False.elim (hbad H.h₃)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=13 := by omega
    subst s
    have htv : t=5 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=2 ∧ b=3 := coprime_proportional a b 2 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=5 := by omega
    subst c
    have hdv : d=4 := by omega
    subst d
    have hev : e=9 := by omega
    subst e
    have hfv : f=1 := by omega
    subst f
    have hbad : reduceSum (5+4)≠9 := by decide +kernel
    exact False.elim (hbad H.h₂)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=37 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=5 := by omega
    subst u
    have hab : a=14 ∧ b=3 := coprime_proportional a b 14 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=17 := by omega
    subst c
    have hdv : d=10 := by omega
    subst d
    have hev : e=27 := by omega
    subst e
    have hfv : f=1 := by omega
    subst f
    have hbad : reduceSum (3+17)≠10 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=3 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=11 := by omega
    subst u
    have hab : a=14 ∧ b=3 := coprime_proportional a b 14 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=17 := by omega
    subst c
    have hdv : d=10 := by omega
    subst d
    have hev : e=9 := by omega
    subst e
    have hfv : f=19 := by omega
    subst f
    have hbad : reduceSum (3+17)≠10 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=3 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=5 := by omega
    subst t
    have huv : u=3 := by omega
    subst u
    have hab : a=2 ∧ b=3 := coprime_proportional a b 2 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=5 := by omega
    subst c
    have hdv : d=4 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=7 := by omega
    subst f
    norm_num [KnownEvenTrace]
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=3 := by omega
    subst r
    have hsv : s=7 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=2 ∧ b=3 := coprime_proportional a b 2 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=5 := by omega
    subst c
    have hdv : d=4 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=1 := by omega
    subst f
    have hbad : reduceSum (4+3)≠1 := by decide +kernel
    exact False.elim (hbad H.h₃)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=5 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=5 := by omega
    subst u
    have hab : a=2 ∧ b=1 := coprime_proportional a b 2 1
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=3 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=1 := by omega
    subst e
    have hfv : f=3 := by omega
    subst f
    have hbad : reduceSum (3+2)≠1 := by decide +kernel
    exact False.elim (hbad H.h₂)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=7 := by omega
    subst r
    have hsv : s=3 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=6 ∧ b=13 := coprime_proportional a b 6 13
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=19 := by omega
    subst c
    have hdv : d=16 := by omega
    subst d
    have hev : e=5 := by omega
    subst e
    have hfv : f=7 := by omega
    subst f
    have hbad : reduceSum (16+5)≠7 := by decide +kernel
    exact False.elim (hbad H.h₃)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=11 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=3 := by omega
    subst u
    have hab : a=10 ∧ b=9 := coprime_proportional a b 10 9
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=19 := by omega
    subst c
    have hdv : d=14 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=17 := by omega
    subst f
    have hbad : reduceSum (9+19)≠14 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=7 := by omega
    subst t
    have huv : u=5 := by omega
    subst u
    have hab : a=1 ∧ b=1 := coprime_proportional a b 1 1
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=2 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=4 := by omega
    subst f
    have hbad : reduceSum (1+2)≠1 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=19 := by omega
    subst t
    have huv : u=3 := by omega
    subst u
    have hab : a=1 ∧ b=4 := coprime_proportional a b 1 4
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=5 := by omega
    subst c
    have hdv : d=3 := by omega
    subst d
    have hev : e=8 := by omega
    subst e
    have hfv : f=11 := by omega
    subst f
    have hbad : reduceSum (5+3)≠8 := by decide +kernel
    exact False.elim (hbad H.h₂)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=3 := by omega
    subst s
    have htv : t=19 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=7 := coprime_proportional a b 1 7
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=8 := by omega
    subst c
    have hdv : d=5 := by omega
    subst d
    have hev : e=13 := by omega
    subst e
    have hfv : f=6 := by omega
    subst f
    have hbad : reduceSum (1+7)≠8 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=5 := by omega
    subst s
    have htv : t=7 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=2 ∧ b=5 := coprime_proportional a b 2 5
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=7 := by omega
    subst c
    have hdv : d=4 := by omega
    subst d
    have hev : e=11 := by omega
    subst e
    have hfv : f=3 := by omega
    subst f
    norm_num [KnownEvenTrace]
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=3 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=3 := by omega
    subst u
    have hab : a=1 ∧ b=1 := coprime_proportional a b 1 1
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=2 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=1 := by omega
    subst e
    have hfv : f=2 := by omega
    subst f
    have hbad : reduceSum (1+2)≠1 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=7 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=19 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=16 := coprime_proportional a b 1 16
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=17 := by omega
    subst c
    have hdv : d=11 := by omega
    subst d
    have hev : e=4 := by omega
    subst e
    have hfv : f=15 := by omega
    subst f
    have hbad : reduceSum (16+17)≠11 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=13 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=7 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=7 := coprime_proportional a b 1 7
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=8 := by omega
    subst c
    have hdv : d=5 := by omega
    subst d
    have hev : e=1 := by omega
    subst e
    have hfv : f=6 := by omega
    subst f
    have hbad : reduceSum (1+7)≠8 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=5 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=5 := by omega
    subst t
    have huv : u=5 := by omega
    subst u
    have hab : a=4 ∧ b=3 := coprime_proportional a b 4 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=7 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=9 := by omega
    subst e
    have hfv : f=11 := by omega
    subst f
    have hbad : reduceSum (7+2)≠9 := by decide +kernel
    exact False.elim (hbad H.h₂)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=5 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=5 := by omega
    subst s
    have htv : t=5 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=2 := coprime_proportional a b 1 2
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=3 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=4 := by omega
    subst e
    have hfv : f=1 := by omega
    subst f
    have hbad : reduceSum (2+3)≠1 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=5 := by omega
    subst q
    have hrv : r=3 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=3 := by omega
    subst u
    have hab : a=4 ∧ b=3 := coprime_proportional a b 4 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=7 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=5 := by omega
    subst f
    norm_num [KnownEvenTrace]
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=5 := by omega
    subst q
    have hrv : r=3 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=17 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=12 := coprime_proportional a b 1 12
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=13 := by omega
    subst c
    have hdv : d=5 := by omega
    subst d
    have hev : e=6 := by omega
    subst e
    have hfv : f=11 := by omega
    subst f
    have hbad : reduceSum (6+11)≠1 := by decide +kernel
    exact False.elim (hbad H.h₄)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=5 := by omega
    subst q
    have hrv : r=5 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=5 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=2 ∧ b=9 := coprime_proportional a b 2 9
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=11 := by omega
    subst c
    have hdv : d=4 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=7 := by omega
    subst f
    have hbad : reduceSum (7+2)≠9 := by decide +kernel
    exact False.elim (hbad H.h₅)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=5 := by omega
    subst q
    have hrv : r=13 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=8 ∧ b=21 := coprime_proportional a b 8 21
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=29 := by omega
    subst c
    have hdv : d=10 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=13 := by omega
    subst f
    have hbad : reduceSum (13+8)≠21 := by decide +kernel
    exact False.elim (hbad H.h₅)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=7 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=13 := by omega
    subst u
    have hab : a=5 ∧ b=1 := coprime_proportional a b 5 1
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=6 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=7 := by omega
    subst e
    have hfv : f=8 := by omega
    subst f
    have hbad : reduceSum (5+1)≠6 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=7 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=7 := by omega
    subst t
    have huv : u=3 := by omega
    subst u
    have hab : a=5 ∧ b=8 := coprime_proportional a b 5 8
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=13 := by omega
    subst c
    have hdv : d=3 := by omega
    subst d
    have hev : e=16 := by omega
    subst e
    have hfv : f=19 := by omega
    subst f
    have hbad : reduceSum (13+3)≠16 := by decide +kernel
    exact False.elim (hbad H.h₂)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=7 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=3 := by omega
    subst s
    have htv : t=7 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=3 := coprime_proportional a b 1 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=4 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=5 := by omega
    subst e
    have hfv : f=2 := by omega
    subst f
    have hbad : reduceSum (1+3)≠4 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=7 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=13 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=4 ∧ b=5 := coprime_proportional a b 4 5
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=9 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=11 := by omega
    subst e
    have hfv : f=1 := by omega
    subst f
    have hbad : reduceSum (4+5)≠9 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=7 := by omega
    subst q
    have hrv : r=3 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=7 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=3 ∧ b=16 := coprime_proportional a b 3 16
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=19 := by omega
    subst c
    have hdv : d=5 := by omega
    subst d
    have hev : e=8 := by omega
    subst e
    have hfv : f=13 := by omega
    subst f
    have hbad : reduceSum (13+3)≠16 := by decide +kernel
    exact False.elim (hbad H.h₅)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=7 := by omega
    subst q
    have hrv : r=5 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=3 := coprime_proportional a b 1 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=4 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=1 := by omega
    subst e
    have hfv : f=2 := by omega
    subst f
    have hbad : reduceSum (1+3)≠4 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=11 := by omega
    subst q
    have hrv : r=5 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=4 ∧ b=9 := coprime_proportional a b 4 9
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=13 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=5 := by omega
    subst f
    have hbad : reduceSum (5+4)≠9 := by decide +kernel
    exact False.elim (hbad H.h₅)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=17 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=5 := by omega
    subst t
    have huv : u=3 := by omega
    subst u
    have hab : a=5 ∧ b=6 := coprime_proportional a b 5 6
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=11 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=12 := by omega
    subst e
    have hfv : f=13 := by omega
    subst f
    have hbad : reduceSum (6+11)≠1 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=17 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=3 := by omega
    subst s
    have htv : t=5 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=3 ∧ b=7 := coprime_proportional a b 3 7
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=10 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=11 := by omega
    subst e
    have hfv : f=4 := by omega
    subst f
    have hbad : reduceSum (3+7)≠10 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=19 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=7 := by omega
    subst u
    have hab : a=11 ∧ b=4 := coprime_proportional a b 11 4
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=15 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=16 := by omega
    subst e
    have hfv : f=17 := by omega
    subst f
    have hbad : reduceSum (11+4)≠15 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=19 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=7 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=5 ∧ b=7 := coprime_proportional a b 5 7
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=12 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=13 := by omega
    subst e
    have hfv : f=2 := by omega
    subst f
    have hbad : reduceSum (5+7)≠12 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=1 := by omega
    subst p
    have hqv : q=19 := by omega
    subst q
    have hrv : r=3 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=3 ∧ b=8 := coprime_proportional a b 3 8
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=11 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=4 := by omega
    subst e
    have hfv : f=5 := by omega
    subst f
    have hbad : reduceSum (8+11)≠1 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=3 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=7 := by omega
    subst u
    have hab : a=16 ∧ b=5 := coprime_proportional a b 16 5
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=7 := by omega
    subst c
    have hdv : d=6 := by omega
    subst d
    have hev : e=13 := by omega
    subst e
    have hfv : f=19 := by omega
    subst f
    have hbad : reduceSum (16+5)≠7 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=3 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=3 := by omega
    subst s
    have htv : t=5 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=4 ∧ b=11 := coprime_proportional a b 4 11
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=5 := by omega
    subst c
    have hdv : d=8 := by omega
    subst d
    have hev : e=13 := by omega
    subst e
    have hfv : f=7 := by omega
    subst f
    have hbad : reduceSum (4+11)≠5 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=3 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=11 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=4 ∧ b=5 := coprime_proportional a b 4 5
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=3 := by omega
    subst c
    have hdv : d=4 := by omega
    subst d
    have hev : e=7 := by omega
    subst e
    have hfv : f=1 := by omega
    subst f
    have hbad : reduceSum (4+7)≠1 := by decide +kernel
    exact False.elim (hbad H.h₃)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=3 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=3 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=2 := coprime_proportional a b 1 2
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=1 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=2 := by omega
    subst e
    have hfv : f=1 := by omega
    subst f
    have hbad : reduceSum (1+2)≠1 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=3 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=7 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=14 ∧ b=37 := coprime_proportional a b 14 37
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=17 := by omega
    subst c
    have hdv : d=18 := by omega
    subst d
    have hev : e=5 := by omega
    subst e
    have hfv : f=23 := by omega
    subst f
    have hbad : reduceSum (14+37)≠17 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=3 := by omega
    subst p
    have hqv : q=5 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=17 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=11 := coprime_proportional a b 1 11
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=4 := by omega
    subst c
    have hdv : d=3 := by omega
    subst d
    have hev : e=7 := by omega
    subst e
    have hfv : f=10 := by omega
    subst f
    have hbad : reduceSum (3+7)≠10 := by decide +kernel
    exact False.elim (hbad H.h₃)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=3 := by omega
    subst p
    have hqv : q=5 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=3 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=8 ∧ b=13 := coprime_proportional a b 8 13
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=7 := by omega
    subst c
    have hdv : d=4 := by omega
    subst d
    have hev : e=11 := by omega
    subst e
    have hfv : f=5 := by omega
    subst f
    have hbad : reduceSum (8+13)≠7 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=3 := by omega
    subst p
    have hqv : q=7 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=7 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=5 := coprime_proportional a b 1 5
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=2 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=4 := by omega
    subst f
    have hbad : reduceSum (5+2)≠1 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=3 := by omega
    subst p
    have hqv : q=19 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=5 ∧ b=13 := coprime_proportional a b 5 13
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=6 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=7 := by omega
    subst e
    have hfv : f=8 := by omega
    subst f
    have hbad : reduceSum (13+6)≠1 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=5 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=5 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=2 ∧ b=3 := coprime_proportional a b 2 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=1 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=1 := by omega
    subst f
    have hbad : reduceSum (2+3)≠1 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=5 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=37 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=14 ∧ b=41 := coprime_proportional a b 14 41
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=11 := by omega
    subst c
    have hdv : d=26 := by omega
    subst d
    have hev : e=1 := by omega
    subst e
    have hfv : f=27 := by omega
    subst f
    have hbad : reduceSum (14+41)≠11 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=5 := by omega
    subst p
    have hqv : q=5 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=5 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=4 := coprime_proportional a b 1 4
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=1 := by omega
    subst c
    have hdv : d=1 := by omega
    subst d
    have hev : e=2 := by omega
    subst e
    have hfv : f=3 := by omega
    subst f
    have hbad : reduceSum (1+4)≠1 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=5 := by omega
    subst p
    have hqv : q=7 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=3 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=4 ∧ b=11 := coprime_proportional a b 4 11
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=3 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=5 := by omega
    subst e
    have hfv : f=7 := by omega
    subst f
    norm_num [KnownEvenTrace]
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=5 := by omega
    subst p
    have hqv : q=11 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=8 ∧ b=17 := coprime_proportional a b 8 17
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=5 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=7 := by omega
    subst e
    have hfv : f=9 := by omega
    subst f
    have hbad : reduceSum (2+7)≠9 := by decide +kernel
    exact False.elim (hbad H.h₃)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=7 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=3 := by omega
    subst u
    have hab : a=4 ∧ b=3 := coprime_proportional a b 4 3
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=1 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=5 := by omega
    subst f
    have hbad : reduceSum (4+3)≠1 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=7 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=19 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=1 ∧ b=13 := coprime_proportional a b 1 13
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=2 := by omega
    subst c
    have hdv : d=5 := by omega
    subst d
    have hev : e=7 := by omega
    subst e
    have hfv : f=12 := by omega
    subst f
    have hbad : reduceSum (13+2)≠5 := by decide +kernel
    exact False.elim (hbad H.h₁)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=7 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=3 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=2 ∧ b=5 := coprime_proportional a b 2 5
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=1 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=1 := by omega
    subst e
    have hfv : f=3 := by omega
    subst f
    have hbad : reduceSum (2+5)≠1 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=11 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=3 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=4 ∧ b=7 := coprime_proportional a b 4 7
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=1 := by omega
    subst c
    have hdv : d=4 := by omega
    subst d
    have hev : e=5 := by omega
    subst e
    have hfv : f=3 := by omega
    subst f
    have hbad : reduceSum (4+7)≠1 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=13 := by omega
    subst p
    have hqv : q=3 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=7 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=2 ∧ b=11 := coprime_proportional a b 2 11
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=1 := by omega
    subst c
    have hdv : d=4 := by omega
    subst d
    have hev : e=5 := by omega
    subst e
    have hfv : f=9 := by omega
    subst f
    have hbad : reduceSum (2+11)≠1 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=13 := by omega
    subst p
    have hqv : q=5 := by omega
    subst q
    have hrv : r=1 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=4 ∧ b=9 := coprime_proportional a b 4 9
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=1 := by omega
    subst c
    have hdv : d=2 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=5 := by omega
    subst f
    have hbad : reduceSum (4+9)≠1 := by decide +kernel
    exact False.elim (hbad H.h₀)
  ·
    simp only [List.cons.injEq] at hw
    have hpv : p=37 := by omega
    subst p
    have hqv : q=2 := by omega
    subst q
    have hrv : r=5 := by omega
    subst r
    have hsv : s=1 := by omega
    subst s
    have htv : t=2 := by omega
    subst t
    have huv : u=1 := by omega
    subst u
    have hab : a=10 ∧ b=27 := coprime_proportional a b 10 27
      hcop (by decide) (by decide) (by omega)
    obtain ⟨rfl, rfl⟩ := hab
    have hcv : c=1 := by omega
    subst c
    have hdv : d=14 := by omega
    subst d
    have hev : e=3 := by omega
    subst e
    have hfv : f=17 := by omega
    subst f
    have hbad : reduceSum (10+27)≠1 := by decide +kernel
    exact False.elim (hbad H.h₀)

theorem even_trace_classification {a b c d e f : ℕ} (H : SixTrace a b c d e f)
    (ha : 0<a) (hb : 0<b) (hcop : a.Coprime b) (hea : a%2=0) (hob : b%2=1) :
    KnownEvenTrace a b c d e f := by
  have hw := even_trace_signature_candidates H ha hb hea hob
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := trace_equations H ha hb
  exact candidate_realizability a b c d e f _ _ _ _ _ _ H hcop hw h₀ h₁ h₂ h₃ h₄ h₅

def knownSeeds : List (ℕ × ℕ) :=
  [(2,3),(3,5),(5,4),(4,3),(3,7),(7,2),
   (2,5),(5,7),(7,4),(4,11),(11,3),(3,2)]

theorem primitive_six_trace_known {a b c d e f : ℕ} (H : SixTrace a b c d e f)
    (ha : 0<a) (hb : 0<b) (hcop : a.Coprime b)
    (hodd : a%2≠0 ∨ b%2≠0) : (a,b) ∈ knownSeeds := by
  obtain ⟨ha2, hb2, hc2, hd2, he2, hf2⟩ := trace_sizes H ha hb
  have hpc := reduce_parity (a+b) (by omega)
  have hpd := reduce_parity (b+c) (by omega)
  rw [H.h₀, Nat.add_mod] at hpc
  rw [H.h₁, Nat.add_mod] at hpd
  have hbc : b.Coprime c := by simpa only [H.h₀] using coprime_step a b ha hb hcop
  have hcd : c.Coprime d := by simpa only [H.h₁] using coprime_step b c hb (by omega) hbc
  by_cases hea : a%2=0
  · have hob : b%2=1 := by omega
    have hh := even_trace_classification H ha hb hcop hea hob
    simp only [KnownEvenTrace, List.mem_cons, List.not_mem_nil, List.cons.injEq, or_false] at hh
    rcases hh with ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ |
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ <;> decide
  · by_cases heb : b%2=0
    · have hcodd : c%2=1 := by omega
      have Hrot : SixTrace b c d e f a := ⟨H.h₁,H.h₂,H.h₃,H.h₄,H.h₅,H.h₀⟩
      have hh := even_trace_classification Hrot hb (by omega) hbc heb hcodd
      simp only [KnownEvenTrace, List.mem_cons, List.not_mem_nil, List.cons.injEq, or_false] at hh
      rcases hh with ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ |
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ <;> decide
    · have hceven : c%2=0 := by omega
      have hdodd : d%2=1 := by omega
      have Hrot : SixTrace c d e f a b := ⟨H.h₂,H.h₃,H.h₄,H.h₅,H.h₀,H.h₁⟩
      have hh := even_trace_classification Hrot (by omega) (by omega) hcd hceven hdodd
      simp only [KnownEvenTrace, List.mem_cons, List.not_mem_nil, List.cons.injEq, or_false] at hh
      rcases hh with ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ |
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,_⟩ <;> decide

/-- Unbounded classification: every positive primitive pair returning after
six updates is an adjacent pair in one of the two known cycles, and conversely.
No least-period or numerical seed bound is assumed. -/
theorem primitive_six_cycle_iff (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hcop : a.Coprime b) (hodd : a%2≠0 ∨ b%2≠0) :
    (term a b 6=a ∧ term a b 7=b) ↔ (a,b) ∈ knownSeeds := by
  constructor
  · rintro ⟨h₆,h₇⟩
    have H : SixTrace a b (term a b 2) (term a b 3) (term a b 4) (term a b 5) := by
      refine ⟨rfl,rfl,rfl,rfl,h₆,?_⟩
      change reduceSum (term a b 5+term a b 6)=b at h₇
      simpa only [h₆] using h₇
    exact primitive_six_trace_known H ha hb hcop hodd
  · intro hh
    simp only [knownSeeds, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hh
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

def knownRotations : List (List ℕ) :=
  [[2,3,5,4,3,7],[3,5,4,3,7,2],[5,4,3,7,2,3],
   [4,3,7,2,3,5],[3,7,2,3,5,4],[7,2,3,5,4,3],
   [2,5,7,4,11,3],[5,7,4,11,3,2],[7,4,11,3,2,5],
   [4,11,3,2,5,7],[11,3,2,5,7,4],[3,2,5,7,4,11]]

theorem primitive_six_cycle_rotations (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hcop : a.Coprime b) (hodd : a%2≠0 ∨ b%2≠0)
    (h₆ : term a b 6=a) (h₇ : term a b 7=b) :
    (List.range 6).map (term a b) ∈ knownRotations := by
  have hh := (primitive_six_cycle_iff a b ha hb hcop hodd).mp ⟨h₆,h₇⟩
  simp only [knownSeeds, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hh
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem primitive_six_cycle_minimal (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hcop : a.Coprime b) (hodd : a%2≠0 ∨ b%2≠0)
    (h₆ : term a b 6=a) (h₇ : term a b 7=b) :
    ∀ j<6, 0<j → ¬ (term a b j=a ∧ term a b (j+1)=b) := by
  have hh := (primitive_six_cycle_iff a b ha hb hcop hodd).mp ⟨h₆,h₇⟩
  simp only [knownSeeds, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at hh
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem known_cycle_checks :
    term 2 3 6=2 ∧ term 2 3 7=3 ∧
    (List.range 6).map (signature 2 3)=[1,2,3,1,5,3] ∧
    term 2 5 6=2 ∧ term 2 5 7=5 ∧
    (List.range 6).map (signature 2 5)=[1,3,1,5,7,1] := by
  decide +kernel

/-- Positive primitive integer solutions of the signature equation need not
be genuine recurrence cycles. This candidate fails at R(13+8)=7, not 21. -/
theorem signature_equation_not_sufficient :
    [1,2,1,1,5,13] ∈ allowedSignatures ∧
    Nat.Coprime 10 3 ∧ 1*2*1*1*5*13=signatureSum 1 2 1 1 5 13 ∧
    13*1=10+3 ∧ 8*2=3+13 ∧ 21*1=13+8 ∧
    29*1=8+21 ∧ 10*5=21+29 ∧ 3*13=29+10 ∧
    ¬ SixTrace 10 3 13 8 21 29 := by
  refine ⟨by decide +kernel, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  intro H
  have hbad : reduceSum (13+8)≠21 := by decide +kernel
  exact hbad H.h₂

/-- The retained thirteen-update reset-growth veto is independent of this
six-cycle classification; global reset monotonicity remains false. -/
theorem unrestricted_thirteen_step_growth :
    Nat.Coprime 1 8 ∧ signature 1 8 0=3 ∧ signature 1 8 13=3 ∧
    term 1 8 2=3 ∧ term 1 8 15=9 := by
  decide +kernel

#print axioms six_cycle_signature_equation
#print axioms canonicalOne_complete
#print axioms canonicalTwoA_complete
#print axioms canonicalTwoB_complete
#print axioms canonicalTwoC_complete
#print axioms signature_candidates
#print axioms even_trace_signature_candidates
#print axioms candidate_realizability
#print axioms even_trace_classification
#print axioms primitive_six_cycle_iff
#print axioms primitive_six_cycle_rotations
#print axioms primitive_six_cycle_minimal
#print axioms known_cycle_checks
#print axioms signature_equation_not_sufficient
#print axioms unrestricted_thirteen_step_growth

end A117339CycleSix
