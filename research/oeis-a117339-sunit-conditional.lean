import Mathlib

/-!
# Elementary even-phase identities for the A117339 largest-factor recurrence

Definitions copied exactly from the frozen ../Gap4.lean and ../../ReturnMap.lean.
Source: https://oeis.org/A117339 . Reduction machinery follows @ehsanmok and
@vailKAKO; parity and coprimality follow the independently checked parent work.
This is the largest-prime-factor rule, not Conway's smallest-factor rule.
The S-unit application is a separate, explicitly conditional development.
No novelty or unconditional global-periodicity claim is made.
-/

namespace A117339SUnit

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


lemma signature_equation (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    term a b (n+2) * signature a b n = term a b n + term a b (n+1) := by
  exact divisor_mul _ (by have := positive a b ha hb n; have := positive a b ha hb (n+1); omega)


lemma reduce_le (s : ℕ) : reduceSum s ≤ s := by
  unfold reduceSum
  split_ifs
  · exact le_rfl
  · exact Nat.div_le_self _ _




lemma divisor_pos (s : ℕ) (hs : 2 ≤ s) : 0 < divisor s := by
  have hh := divisor_mul s hs
  by_contra hn
  have hz : divisor s = 0 := by omega
  rw [hz, mul_zero] at hh
  omega

/-- Smooth means positive, with every prime divisor at most P (inclusive). -/
def Smooth (P n : ℕ) : Prop :=
  0 < n ∧ ∀ p, p.Prime → p ∣ n → p ≤ P

/-- The two identities hold for the actual three-update block, without parity
or primitivity assumptions beyond the displayed equations. -/
theorem block_identities (p e u v f r s q : ℕ)
    (hr : r*u = p+e) (hs : s*v = e+u) (hq : q*f = u+v) :
    (s+1)*v = q*f+e ∧ r*s*q*f = (s+1)*p+(r+s+1)*e := by
  constructor
  · nlinarith only [hs, hq]
  · have h₁ := congrArg (fun x => s*x) hr
    have h₂ := congrArg (fun x => r*x) hs
    have h₃ := congrArg (fun x => r*s*x) hq
    nlinarith only [hr, h₁, h₂, h₃]

/-- Eliminating the intervening odd coordinate produces a positive three-term
relation between the three even coordinates. -/
theorem two_block_identity (e v f g s q r' s' q' : ℕ)
    (h₀ : (s+1)*v = q*f+e)
    (h₁ : r'*s'*q'*g = (s'+1)*v+(r'+s'+1)*f) :
    (s+1)*r'*s'*q'*g =
      (s'+1)*e + ((s'+1)*q+(s+1)*(r'+s'+1))*f := by
  have h₂ := congrArg (fun x => (s'+1)*x) h₀
  have h₃ := congrArg (fun x => (s+1)*x) h₁
  nlinarith only [h₂, h₃]

/-- Primitivity bounds the gcd of successive same-phase (even) coordinates. -/
theorem block_gcd_dvd (p e f r s q : ℕ) (hcop : p.Coprime e)
    (h : r*s*q*f = (s+1)*p+(r+s+1)*e) : Nat.gcd e f ∣ s+1 := by
  let d := Nat.gcd e f
  have hde : d ∣ e := Nat.gcd_dvd_left e f
  have hdf : d ∣ f := Nat.gcd_dvd_right e f
  have hdp : d.Coprime p := Nat.Coprime.of_dvd_left hde hcop.symm
  have hdsum : d ∣ (s+1)*p+(r+s+1)*e := by
    rw [← h]
    exact dvd_mul_of_dvd_right hdf _
  have hdterm : d ∣ (r+s+1)*e := dvd_mul_of_dvd_right hde _
  have hdprod : d ∣ (s+1)*p := (Nat.dvd_add_iff_left hdterm).mpr hdsum
  exact hdp.dvd_of_dvd_mul_right hdprod

/-- Prime sum 2 is explicitly excluded by s>2. Every later even output satisfies
this condition; the initial update from seeds (1,1) needs this exclusion. -/
theorem even_output_smooth (P s : ℕ) (hs : 2 < s)
    (heven : reduceSum s % 2 = 0) (hdiv : divisor s ≤ P) :
    Smooth P (reduceSum s) := by
  have hpar := reduce_parity s (by omega)
  have hnp : ¬ s.Prime := by
    intro hp
    rcases hp.eq_two_or_odd with hh | hh <;> omega
  refine ⟨by have := reduce_ge_two s (by omega); omega, ?_⟩
  intro p hp hd
  exact (factor_le_divisor s (by omega) hnp p hp
    (hd.trans (reduce_dvd s (by omega)))).trans hdiv

lemma actual_block_identities (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (signature a b (n+1)+1)*term a b (n+3) =
      signature a b (n+2)*term a b (n+4)+term a b (n+1) ∧
    signature a b n * signature a b (n+1) * signature a b (n+2) *
      term a b (n+4) =
      (signature a b (n+1)+1)*term a b n +
        (signature a b n+signature a b (n+1)+1)*term a b (n+1) := by
  have h₀ := signature_equation a b n ha hb
  have h₁ := signature_equation a b (n+1) ha hb
  have h₂ := signature_equation a b (n+2) ha hb
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₀ h₁ h₂
  exact block_identities _ _ _ _ _ _ _ _
    (by nlinarith only [h₀]) (by nlinarith only [h₁]) (by nlinarith only [h₂])

lemma actual_block_gcd_bound (a b n Q : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (hdiv : signature a b (n+1) ≤ Q) :
    Nat.gcd (term a b (n+1)) (term a b (n+4)) ≤ Q+1 := by
  have hd := block_gcd_dvd _ _ _ _ _ _ (coprime_terms a b ha hb hcop n)
    (actual_block_identities a b n ha hb).2
  exact (Nat.le_of_dvd (by omega) hd).trans (by omega)

lemma later_even_smooth (a b Q n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hn : 3 ≤ n) (heven : term a b n % 2 = 0)
    (hdiv : ∀ i, signature a b i ≤ Q) : Smooth Q (term a b n) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i+3 := ⟨n-3, by omega⟩
  have h₁ := positive a b ha hb (i+1)
  have h₂ := later_ge_two a b i ha hb
  apply even_output_smooth Q (term a b (i+1)+term a b (i+2)) (by omega)
  · exact heven
  · exact hdiv (i+1)



/-- Positive rational S-units for the finite set of rational primes <= P.
The numerator and denominator need not be in lowest terms. -/
def PositiveSUnit (P : ℕ) (x : ℚ) : Prop :=
  ∃ m n : ℕ, Smooth P m ∧ Smooth P n ∧ x = (m : ℚ) / n

/-- EXPLICIT EXTERNAL PREMISE: the positive-rational restriction of classical
S-unit equation finiteness for fixed nonzero coefficients. This is a proposition,
not an axiom and not a theorem asserted by this file. The conditional results
below take a proof of it as an argument. See Evertse--Gyory--Stewart--Tijdeman,
Invent. Math. 92 (1988), 461--477, introduction, and Evertse--Gyory,
arXiv:1107.5756. No matching finiteness theorem was found in the pinned Mathlib. -/
def RationalSUnitFiniteness : Prop :=
  ∀ (P A B C : ℕ), 0 < A → 0 < B → 0 < C →
    Set.Finite {z : ℚ × ℚ | PositiveSUnit P z.1 ∧ PositiveSUnit P z.2 ∧
      (A : ℚ)*z.1 + (B : ℚ)*z.2 = C}

/-- A fixed positive rational ratio and bounded gcd allow only finitely many
positive integer pairs. This elementary part needs no S-unit theorem. -/
lemma ratio_fiber_finite (x : ℚ) (D : ℕ) :
    Set.Finite {z : ℕ × ℕ | 0 < z.1 ∧ 0 < z.2 ∧
      (z.1 : ℚ) / z.2 = x ∧ Nat.gcd z.1 z.2 ≤ D} := by
  classical
  by_cases hne : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a : ℚ)/b = x
  · obtain ⟨a, b, ha, hb, hab⟩ := hne
    apply ((Set.finite_Iic (a*D)).prod (Set.finite_Iic (b*D))).subset
    rintro ⟨e, f⟩ ⟨he, hf, hef, hD⟩
    have hratio : (e : ℚ)/f = (a : ℚ)/b := hef.trans hab.symm
    have hcross : e*b = a*f := by
      have hf0 : (f : ℚ) ≠ 0 := by positivity
      have hb0 : (b : ℚ) ≠ 0 := by positivity
      exact_mod_cast (div_eq_div_iff hf0 hb0).mp hratio
    have hge : e * Nat.gcd a b = a * Nat.gcd e f := by
      calc
        e * Nat.gcd a b = Nat.gcd (e*a) (e*b) := (Nat.gcd_mul_left e a b).symm
        _ = Nat.gcd (a*e) (a*f) := by rw [hcross, Nat.mul_comm e a]
        _ = a * Nat.gcd e f := Nat.gcd_mul_left a e f
    have hgf : f * Nat.gcd a b = b * Nat.gcd e f := by
      calc
        f * Nat.gcd a b = Nat.gcd (f*a) (f*b) := (Nat.gcd_mul_left f a b).symm
        _ = Nat.gcd (b*e) (b*f) := by congr 1 <;> nlinarith only [hcross]
        _ = b * Nat.gcd e f := Nat.gcd_mul_left b e f
    have hgpos := Nat.gcd_pos_of_pos_left b ha
    constructor
    · change e ≤ a*D
      nlinarith only [hge, hgpos, Nat.mul_le_mul_left a hD]
    · change f ≤ b*D
      nlinarith only [hgf, hgpos, Nat.mul_le_mul_left b hD]
  · have hempty : {z : ℕ × ℕ | 0 < z.1 ∧ 0 < z.2 ∧
        (z.1 : ℚ) / z.2 = x ∧ Nat.gcd z.1 z.2 ≤ D} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      exact hne ⟨z.1, z.2, hz.1, hz.2.1, hz.2.2.1⟩
    rw [hempty]
    exact Set.finite_empty

/-- Positive smooth pairs admitting a third positive smooth term in a fixed
three-term homogeneous equation, with their common scale bounded by gcd. -/
def SmoothPairs (P A B C D : ℕ) : Set (ℕ × ℕ) :=
  {z | 0 < A ∧ 0 < B ∧ 0 < C ∧ Smooth P z.1 ∧ Smooth P z.2 ∧
    Nat.gcd z.1 z.2 ≤ D ∧ ∃ g, Smooth P g ∧ A*z.1+B*z.2 = C*g}

/-- Conditional conversion from the standard rational S-unit premise to the
bounded-gcd integer-pair finiteness used by the recurrence. -/
theorem smooth_pairs_finite_conditional (hSU : RationalSUnitFiniteness)
    (P A B C D : ℕ) : (SmoothPairs P A B C D).Finite := by
  classical
  by_cases hpos : 0 < A ∧ 0 < B ∧ 0 < C
  · let U : Set (ℚ × ℚ) := {z | PositiveSUnit P z.1 ∧ PositiveSUnit P z.2 ∧
        (A : ℚ)*z.1 + (B : ℚ)*z.2 = C}
    have hU : U.Finite := hSU P A B C hpos.1 hpos.2.1 hpos.2.2
    let ratios : Set ℚ := (fun z : ℚ × ℚ => z.1/z.2) '' U
    have hratios : ratios.Finite := hU.image _
    have hfinite := hratios.biUnion (fun x _ => ratio_fiber_finite x D)
    apply hfinite.subset
    rintro ⟨e, f⟩ ⟨_, _, _, he, hf, hD, g, hg, heq⟩
    apply Set.mem_iUnion.mpr
    refine ⟨(e : ℚ)/f, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg.1)
      have hf0 : (f : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf.1)
      refine ⟨((e : ℚ)/g, (f : ℚ)/g), ?_, ?_⟩
      · refine ⟨⟨e, g, he, hg, rfl⟩, ⟨f, g, hf, hg, rfl⟩, ?_⟩
        have hcast : (A : ℚ)*e + (B : ℚ)*f = (C : ℚ)*g := by exact_mod_cast heq
        dsimp only
        field_simp
        simpa only [mul_comm] using hcast
      · dsimp only
        field_simp
    · exact ⟨he.1, hf.1, rfl, hD⟩
  · have hempty : SmoothPairs P A B C D = ∅ := by
      ext z
      simp only [SmoothPairs, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      exact hpos ⟨hz.1, hz.2.1, hz.2.2.1⟩
    rw [hempty]
    exact Set.finite_empty

def BlockPairs (Q : ℕ) : Set (ℕ × ℕ) :=
  ⋃ s : Fin (Q+1), ⋃ q : Fin (Q+1), ⋃ r' : Fin (Q+1),
    ⋃ s' : Fin (Q+1), ⋃ q' : Fin (Q+1),
      SmoothPairs Q (s'.val+1)
        ((s'.val+1)*q.val+(s.val+1)*(r'.val+s'.val+1))
        ((s.val+1)*r'.val*s'.val*q'.val) (Q+1)

lemma block_pairs_finite_conditional (hSU : RationalSUnitFiniteness) (Q : ℕ) :
    (BlockPairs Q).Finite := by
  exact Set.finite_iUnion fun s => Set.finite_iUnion fun q =>
    Set.finite_iUnion fun r' => Set.finite_iUnion fun s' =>
      Set.finite_iUnion fun q' => smooth_pairs_finite_conditional hSU Q _ _ _ (Q+1)

lemma signature_pos (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    0 < signature a b n := by
  apply divisor_pos
  have h₀ := positive a b ha hb n
  have h₁ := positive a b ha hb (n+1)
  omega

/-- Every parity phase is handled after the initial seeds: some t in [2,4]
has an even output at t+1. This does not require an odd-divisor3 reset. -/
lemma exists_even_phase (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ t, 2 ≤ t ∧ t ≤ 4 ∧ term a b (t+1) % 2 = 0 := by
  by_cases h₃ : term a b 3 % 2 = 0
  · exact ⟨2, by omega, by omega, h₃⟩
  by_cases h₄ : term a b 4 % 2 = 0
  · exact ⟨3, by omega, by omega, h₄⟩
  refine ⟨4, by omega, by omega, ?_⟩
  have hh := parity_step a b 3 ha hb
  norm_num only [Nat.reduceAdd] at hh ⊢
  rw [Nat.add_mod] at hh
  omega

lemma phase_even (a b t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ht : term a b (t+1) % 2 = 0) (j : ℕ) :
    term a b (t+3*j+1) % 2 = 0 := by
  induction j with
  | zero => simpa using ht
  | succ j ih =>
    have heq : t+3*(j+1)+1 = (t+3*j+1)+3 := by omega
    rw [heq, parity_period_three a b ha hb (t+3*j+1)]
    exact ih

lemma block_pair_mem (Q e f g s q r' s' q' : ℕ)
    (hs : s ≤ Q) (hq : q ≤ Q) (hr' : r' ≤ Q) (hs' : s' ≤ Q) (hq' : q' ≤ Q)
    (hrpos : 0 < r') (hspos : 0 < s') (hqpos : 0 < q')
    (he : Smooth Q e) (hf : Smooth Q f) (hg : Smooth Q g)
    (hgcd : Nat.gcd e f ≤ Q+1)
    (heq : (s'+1)*e+((s'+1)*q+(s+1)*(r'+s'+1))*f = (s+1)*r'*s'*q'*g) :
    (e,f) ∈ BlockPairs Q := by
  apply Set.mem_iUnion.mpr
  refine ⟨⟨s, Nat.lt_succ_of_le hs⟩, Set.mem_iUnion.mpr ⟨⟨q, Nat.lt_succ_of_le hq⟩,
    Set.mem_iUnion.mpr ⟨⟨r', Nat.lt_succ_of_le hr'⟩,
    Set.mem_iUnion.mpr ⟨⟨s', Nat.lt_succ_of_le hs'⟩,
    Set.mem_iUnion.mpr ⟨⟨q', Nat.lt_succ_of_le hq'⟩, ?_⟩⟩⟩⟩⟩
  change (e,f) ∈ SmoothPairs Q (s'+1)
    ((s'+1)*q+(s+1)*(r'+s'+1)) ((s+1)*r'*s'*q') (Q+1)
  have hsecond : 0 < (s+1)*(r'+s'+1) :=
    Nat.mul_pos (Nat.succ_pos s) (Nat.succ_pos (r'+s'))
  have hB : 0 < (s'+1)*q+(s+1)*(r'+s'+1) :=
    lt_of_lt_of_le hsecond (Nat.le_add_left _ _)
  have hC : 0 < (s+1)*r'*s'*q' :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos s) hrpos) hspos) hqpos
  exact ⟨Nat.succ_pos s', hB, hC, he, hf, hgcd, g, hg, heq⟩

/-- Actual adjacent even coordinates satisfy one of the finitely indexed
positive three-term equations. All five divisor coefficients range in Fin(Q+1). -/
lemma phase_pair_mem (a b t j Q : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (ht2 : 2 ≤ t) (ht : term a b (t+1) % 2 = 0)
    (hdiv : ∀ n, signature a b n ≤ Q) :
    (term a b (t+3*j+1), term a b (t+3*j+4)) ∈ BlockPairs Q := by
  let n := t+3*j
  have h₀ := (actual_block_identities a b n ha hb).1
  have h₁ := (actual_block_identities a b (n+3) ha hb).2
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₁
  have heq := two_block_identity (term a b (n+1)) (term a b (n+3))
    (term a b (n+4)) (term a b (n+7)) (signature a b (n+1))
    (signature a b (n+2)) (signature a b (n+3))
    (signature a b (n+4)) (signature a b (n+5)) h₀
    (by simpa only [Nat.add_assoc] using h₁)
  have he : Smooth Q (term a b (n+1)) := later_even_smooth a b Q (n+1) ha hb
    (by dsimp [n]; omega) (phase_even a b t ha hb ht j) hdiv
  have hf : Smooth Q (term a b (n+4)) := by
    apply later_even_smooth a b Q (n+4) ha hb (by dsimp [n]; omega) _ hdiv
    simpa only [n, show t+3*(j+1)+1 = t+3*j+4 by omega] using
      phase_even a b t ha hb ht (j+1)
  have hg : Smooth Q (term a b (n+7)) := by
    apply later_even_smooth a b Q (n+7) ha hb (by dsimp [n]; omega) _ hdiv
    simpa only [n, show t+3*(j+2)+1 = t+3*j+7 by omega] using
      phase_even a b t ha hb ht (j+2)
  exact block_pair_mem Q (term a b (n+1)) (term a b (n+4)) (term a b (n+7))
    (signature a b (n+1)) (signature a b (n+2)) (signature a b (n+3))
    (signature a b (n+4)) (signature a b (n+5))
    (hdiv (n+1)) (hdiv (n+2)) (hdiv (n+3)) (hdiv (n+4)) (hdiv (n+5))
    (signature_pos a b (n+3) ha hb) (signature_pos a b (n+4) ha hb)
    (signature_pos a b (n+5) ha hb) he hf hg
    (actual_block_gcd_bound a b n Q ha hb hcop (hdiv (n+1))) heq.symm

/-- Conditional boundedness of all sampled full states, reconstructed from the
two consecutive even coordinates. No occurrence of odd resets is assumed. -/
theorem sampled_states_bounded_conditional (hSU : RationalSUnitFiniteness)
    (a b t Q : ℕ) (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (ht2 : 2 ≤ t) (ht : term a b (t+1) % 2 = 0)
    (hdiv : ∀ n, signature a b n ≤ Q) :
    ∃ M, ∀ j, term a b (t+3*j+3) ≤ M ∧ term a b (t+3*j+4) ≤ M := by
  have hfinite := (block_pairs_finite_conditional hSU Q).image
    (fun z : ℕ × ℕ => max z.1 z.2)
  obtain ⟨M, hM⟩ := hfinite.bddAbove
  refine ⟨Q*M+M, ?_⟩
  intro j
  have hmem := phase_pair_mem a b t j Q ha hb hcop ht2 ht hdiv
  have hmax : max (term a b (t+3*j+1)) (term a b (t+3*j+4)) ≤ M :=
    hM ⟨_, hmem, rfl⟩
  have he := le_trans (Nat.le_max_left _ _) hmax
  have hf := le_trans (Nat.le_max_right _ _) hmax
  have heq := (actual_block_identities a b (t+3*j) ha hb).1
  have hq := hdiv (t+3*j+2)
  have hmul := Nat.mul_le_mul hq hf
  have hv : term a b (t+3*j+3) ≤
      signature a b (t+3*j+2)*term a b (t+3*j+4)+term a b (t+3*j+1) := by
    nlinarith only [heq, Nat.zero_le
      (signature a b (t+3*j+1)*term a b (t+3*j+3))]
  constructor <;> omega

lemma equal_pair_propagates (a b i j : ℕ)
    (h₀ : term a b i = term a b j) (h₁ : term a b (i+1) = term a b (j+1)) :
    ∀ k, term a b (i+k) = term a b (j+k) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simpa using h₀
  | one => exact h₁
  | more k ih₀ ih₁ =>
    have hnext : term a b (i+k+1) = term a b (j+k+1) := by
      simpa only [Nat.add_assoc] using ih₁
    change reduceSum (term a b (i+k)+term a b (i+k+1)) =
      reduceSum (term a b (j+k)+term a b (j+k+1))
    rw [ih₀, hnext]

lemma equal_pair_periodic (a b i j : ℕ) (hij : i < j)
    (h₀ : term a b i = term a b j) (h₁ : term a b (i+1) = term a b (j+1)) :
    ∃ start period, 0 < period ∧ ∀ n ≥ start, term a b (n+period) = term a b n := by
  refine ⟨i, j-i, by omega, ?_⟩
  intro n hn
  have hh := equal_pair_propagates a b i j h₀ h₁ (n-i)
  have hleft : i+(n-i) = n := by omega
  have hright : j+(n-i) = n+(j-i) := by omega
  rw [hleft, hright] at hh
  exact hh.symm

lemma bounded_samples_periodic (a b t M : ℕ)
    (hbound : ∀ j, term a b (t+3*j+3) ≤ M ∧ term a b (t+3*j+4) ≤ M) :
    ∃ start period, 0 < period ∧ ∀ n ≥ start, term a b (n+period) = term a b n := by
  let f : ℕ → ℕ × ℕ := fun j => (term a b (t+3*j+3), term a b (t+3*j+4))
  have hmaps : Set.MapsTo f Set.univ (Set.Iic M ×ˢ Set.Iic M) := by
    intro j _
    exact hbound j
  obtain ⟨i, _, j, _, hne, heq⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo hmaps
    ((Set.finite_Iic M).prod (Set.finite_Iic M))
  have h₀ := congrArg Prod.fst heq
  have h₁ := congrArg Prod.snd heq
  change term a b (t+3*i+3) = term a b (t+3*j+3) at h₀
  change term a b (t+3*i+4) = term a b (t+3*j+4) at h₁
  rcases lt_or_gt_of_ne hne with hij | hij
  · exact equal_pair_periodic a b (t+3*i+3) (t+3*j+3) (by omega) h₀
      (by simpa only [Nat.add_assoc, Nat.reduceAdd] using h₁)
  · exact equal_pair_periodic a b (t+3*j+3) (t+3*i+3) (by omega) h₀.symm
      (by simpa only [Nat.add_assoc, Nat.reduceAdd] using h₁.symm)

/-- CONDITIONAL GLOBAL REDUCTION. The S-unit finiteness theorem is an explicit
argument. Uniformly bounded actual divisors and positive coprime seeds suffice;
neither odd-divisor-three resets nor a return-gap hypothesis occurs. -/
theorem bounded_divisors_periodic_conditional (hSU : RationalSUnitFiniteness)
    (a b Q : ℕ) (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (hdiv : ∀ n, signature a b n ≤ Q) :
    ∃ start period, 0 < period ∧ ∀ n ≥ start, term a b (n+period) = term a b n := by
  obtain ⟨t, ht2, _, ht⟩ := exists_even_phase a b ha hb
  obtain ⟨M, hM⟩ := sampled_states_bounded_conditional hSU a b t Q ha hb hcop ht2 ht hdiv
  exact bounded_samples_periodic a b t M hM

lemma term_tail (a b t n : ℕ) :
    term (term a b t) (term a b (t+1)) n = term a b (t+n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [term, Nat.add_zero]
  | one => rfl
  | more n ih₀ ih₁ =>
    change reduceSum (term (term a b t) (term a b (t+1)) n +
      term (term a b t) (term a b (t+1)) (n+1)) =
      reduceSum (term a b (t+n) + term a b (t+n+1))
    rw [ih₀, ih₁]
    simp only [Nat.add_assoc]

/-- The same explicit S-unit premise suffices when the actual-divisor bound
holds only on a tail. The finite prefix is absorbed by a justified phase shift. -/
theorem eventually_bounded_divisors_periodic_conditional
    (hSU : RationalSUnitFiniteness) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (hbound : ∃ N Q, ∀ n ≥ N, signature a b n ≤ Q) :
    ∃ start period, 0 < period ∧ ∀ n ≥ start, term a b (n+period) = term a b n := by
  obtain ⟨N, Q, hQ⟩ := hbound
  have hdiv : ∀ n, signature (term a b N) (term a b (N+1)) n ≤ Q := by
    intro n
    unfold signature
    rw [term_tail, term_tail]
    simpa only [signature, Nat.add_assoc] using hQ (N+n) (by omega)
  obtain ⟨s, d, hd, hper⟩ := bounded_divisors_periodic_conditional hSU
    (term a b N) (term a b (N+1)) Q (positive a b ha hb N)
    (positive a b ha hb (N+1)) (coprime_terms a b ha hb hcop N) hdiv
  refine ⟨N+s, d, hd, ?_⟩
  intro n hn
  have hh := hper (n-N) (by omega)
  rw [term_tail, term_tail] at hh
  have hleft : N+(n-N+d) = n+d := by omega
  have hright : N+(n-N) = n := by omega
  simpa only [hleft, hright] using hh

/-- Conditional contrapositive isolating the remaining recurrence obstruction:
a nonperiodic primitive orbit must have unbounded actual divisors on every tail. -/
theorem nonperiodic_divisors_unbounded_conditional
    (hSU : RationalSUnitFiniteness) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (hnot : ¬ ∃ start period, 0 < period ∧
      ∀ n ≥ start, term a b (n+period) = term a b n) :
    ∀ N Q, ∃ n, N ≤ n ∧ Q < signature a b n := by
  intro N Q
  by_contra hn
  push Not at hn
  exact hnot (eventually_bounded_divisors_periodic_conditional hSU a b ha hb hcop
    ⟨N, Q, hn⟩)

#print axioms ratio_fiber_finite
#print axioms smooth_pairs_finite_conditional
#print axioms phase_pair_mem
#print axioms sampled_states_bounded_conditional
#print axioms bounded_divisors_periodic_conditional
#print axioms eventually_bounded_divisors_periodic_conditional
#print axioms nonperiodic_divisors_unbounded_conditional
end A117339SUnit
