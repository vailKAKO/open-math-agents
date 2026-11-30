import FormalConjectures.ErdosProblems.«961»
import Mathlib

/-! The native smooth-block predicate and binomial obstruction used in Erdős's 1955 proof. -/

open Finset Filter

namespace Erdos961Gap

/-- The positive interval to the right of its excluded endpoint. -/
def HasLargeFactor (k u t : ℕ) : Prop :=
  ∃ n ∈ Finset.Ioc u (u + t), ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n

theorem native_iff (k t : ℕ) : Erdos961.Erdos961Prop k t ↔
    ∀ u ≥ k, HasLargeFactor k u t := by
  have unSmooth {n : ℕ} :
      ¬ n ∈ Nat.smoothNumbers (k + 1) ↔ ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n := by
    rw [Nat.mem_smoothNumbers']
    push Not
    constructor
    · rintro ⟨p, hp, hd, hpk⟩
      exact ⟨p, hp, by omega, hd⟩
    · rintro ⟨p, hp, hpk, hd⟩
      exact ⟨p, hp, hd, by omega⟩
  constructor
  · intro h u hku
    obtain ⟨n, hn, hs⟩ := h (u + 1) (Nat.succ_le_succ hku)
    refine ⟨n, mem_Ioc.mpr ⟨by have := hn.1; omega, by have := hn.2; omega⟩, ?_⟩
    exact unSmooth.mp hs
  · intro h m hkm
    obtain ⟨n, hn, hp⟩ := h (m - 1) (by omega)
    have h := mem_Ioc.mp hn
    exact ⟨n, ⟨by omega, by omega⟩, unSmooth.mpr hp⟩

theorem hasLargeFactor_of_multiple {k u t d p : ℕ} (hp : p.Prime) (hkp : k < p)
    (hl : u < d * p) (hr : d * p ≤ u + t) : HasLargeFactor k u t :=
  ⟨d * p, mem_Ioc.mpr ⟨hl, hr⟩, p, hp, hkp, dvd_mul_left p d⟩

private lemma descFactorial_eq_prod_Ioc (u t : ℕ) :
    (u + t).descFactorial t = ∏ n ∈ Finset.Ioc u (u + t), n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show u + t.succ = (u + t).succ by omega, Nat.succ_descFactorial_succ, ih]
    rw [show Finset.Ioc u (u + t).succ = insert (u + t).succ (Finset.Ioc u (u + t)) by
      ext n
      simp only [mem_Ioc, mem_insert]
      omega, prod_insert (by simp [mem_Ioc])]

theorem primeFactor_choose_hits_block {u t p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ (u + t).choose t) :
    ∃ n ∈ Finset.Ioc u (u + t), p ∣ n := by
  have hdesc : (u + t).choose t ∣ (u + t).descFactorial t := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_left _ _
  have hd := hdiv.trans hdesc
  rw [descFactorial_eq_prod_Ioc] at hd
  exact (hp.prime.dvd_finsetProd_iff _).mp hd

theorem choose_le_pow_card_primeFactors {u t : ℕ} (h : 0 < u + t) :
    (u + t).choose t ≤ (u + t) ^ ((u + t).choose t).primeFactors.card := by
  have ht : t ≤ u + t := by omega
  calc
    (u + t).choose t = ∏ p ∈ ((u + t).choose t).primeFactors,
        p ^ (((u + t).choose t).factorization p) :=
      Nat.prod_primeFactors_pow_factorization (Nat.choose_ne_zero ht)
    _ ≤ ∏ _p ∈ ((u + t).choose t).primeFactors, (u + t) :=
      prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (p := p) (k := t) h
    _ = _ := by simp

theorem div_pow_le_choose {u t : ℕ} (ht : 0 < t) :
    ((u : ℝ) / t) ^ t ≤ ((u + t).choose t : ℝ) := by
  have hfac : (t.factorial : ℝ) ≤ (t : ℝ) ^ t := by
    exact_mod_cast Nat.factorial_le_pow t
  have hr : ((u : ℝ) / t) ^ t = (u : ℝ) ^ t / (t : ℝ) ^ t := div_pow _ _ _
  rw [hr]
  calc
    _ ≤ (u : ℝ) ^ t / (t.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr t.factorial_pos) hfac
    _ ≤ ((u + t + 1 - t : ℕ) : ℝ) ^ t / (t.factorial : ℝ) := by
      gcongr
      exact_mod_cast (show u ≤ u + t + 1 - t by omega)
    _ ≤ _ := Nat.pow_le_choose t (u + t)

theorem primeFactors_subset_of_no_large_factor {k u t : ℕ} (hn : ¬ HasLargeFactor k u t) :
    ((u + t).choose t).primeFactors ⊆ Nat.primesLE k := by
  intro p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primesLE.mpr ⟨?_, hpr⟩
  by_contra! hk
  obtain ⟨n, hi, hd⟩ := primeFactor_choose_hits_block hpr hd
  exact hn ⟨n, hi, p, hpr, hk, hd⟩

theorem choose_logs_le {u t : ℕ} (hu : 0 < u) (ht : 0 < t) :
    (t : ℝ) * (Real.log u - Real.log t) ≤
      (#((u + t).choose t).primeFactors : ℝ) * Real.log ((u : ℝ) + t) := by
  have hup := choose_le_pow_card_primeFactors (u := u) (t := t) (by omega)
  have h := (div_pow_le_choose (u := u) ht).trans
    (show (((u + t).choose t : ℕ) : ℝ) ≤ ((u : ℝ) + t) ^ _ by exact_mod_cast hup)
  have hlog := Real.log_le_log (show 0 < ((u : ℝ) / t) ^ t by positivity) h
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) (by positivity)] at hlog
  exact hlog

/-- The large-endpoint argument needs only the relative sizes of the two log bounds. -/
theorem hasLargeFactor_of_binomial_logs {k u t : ℕ} (hu : 0 < u) (ht : 0 < t)
    (hsize : ((Nat.primesLE k).card : ℝ) * Real.log ((u : ℝ) + t) <
      (t : ℝ) * (Real.log u - Real.log t)) :
    HasLargeFactor k u t := by
  by_contra hnone
  have hct := card_le_card (primeFactors_subset_of_no_large_factor hnone)
  have hup : (u + t).choose t ≤ (u + t) ^ (Nat.primesLE k).card :=
    (choose_le_pow_card_primeFactors (by omega)).trans
      (Nat.pow_le_pow_right (by omega) hct)
  have h := (div_pow_le_choose (u := u) ht).trans
    (show (((u + t).choose t : ℕ) : ℝ) ≤ ((u : ℝ) + t) ^ (Nat.primesLE k).card by
      exact_mod_cast hup)
  have hlog := Real.log_le_log (show 0 < ((u : ℝ) / t) ^ t by positivity) h
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) (by positivity)] at hlog
  linarith

#print axioms native_iff
#print axioms hasLargeFactor_of_multiple
#print axioms primeFactor_choose_hits_block
#print axioms choose_le_pow_card_primeFactors
#print axioms div_pow_le_choose
#print axioms choose_logs_le
#print axioms hasLargeFactor_of_binomial_logs

end Erdos961Gap
