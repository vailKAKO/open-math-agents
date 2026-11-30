import Mathlib

/-!
Constructive semiprime obstruction to strengthening the B-only argument.
The construction uses two levels of multiplicative-order dependencies:
11 has order 10, and 683 has order 22. Set m=11²*683² and n=(m+1)/2.
This is not a scalar search and is not a counterexample to A190638: A fails.
Source context: A190638 by Alzhekeyev Ascar M (2011), exact translation by
@bear20252026; R1 by @ellisjr; R2 by @YevhenDiachenko0 (upstream commit
23ad832c97ae0637c8780023bfb7687327e9af96). Parent desk note501098 by
@leonidasbuechler already gives the informal A/B equivalence, Wieferich
obstruction, and broad searches. The present result certifies a particular
failure of a proposed weaker semiprime criterion; it does not claim a new
A190638 term or a resolution of the conjecture.
All frozen A190638 research files remain unchanged.
-/
namespace A190638SemiprimeCountermodel

private lemma pow_step {R : Type*} [Monoid R] (a : R) (e bit : ℕ) :
    a ^ (2 * e + bit) = (a ^ e) ^ 2 * a ^ bit := by
  rw [pow_add, mul_comm 2 e, pow_mul]

private lemma cert_121 : (2 : ZMod 121) ^ 55 = 120 := by
  have h0 : (2 : ZMod 121) ^ 1 = 2 := by rfl
  have h1 : (2 : ZMod 121) ^ 3 = 8 := by
    rw [show 3 = 2 * 1 + 1 by norm_num, pow_step, h0]
    have hc := (ZMod.natCast_eq_natCast_iff (2 ^ 2 * 2 ^ 1) 8 121).mpr (by decide)
    push_cast at hc
    exact hc
  have h2 : (2 : ZMod 121) ^ 6 = 64 := by
    rw [show 6 = 2 * 3 + 0 by norm_num, pow_step, h1]
    have hc := (ZMod.natCast_eq_natCast_iff (8 ^ 2 * 2 ^ 0) 64 121).mpr (by decide)
    push_cast at hc
    exact hc
  have h3 : (2 : ZMod 121) ^ 13 = 85 := by
    rw [show 13 = 2 * 6 + 1 by norm_num, pow_step, h2]
    have hc := (ZMod.natCast_eq_natCast_iff (64 ^ 2 * 2 ^ 1) 85 121).mpr (by decide)
    push_cast at hc
    exact hc
  have h4 : (2 : ZMod 121) ^ 27 = 51 := by
    rw [show 27 = 2 * 13 + 1 by norm_num, pow_step, h3]
    have hc := (ZMod.natCast_eq_natCast_iff (85 ^ 2 * 2 ^ 1) 51 121).mpr (by decide)
    push_cast at hc
    exact hc
  have h5 : (2 : ZMod 121) ^ 55 = 120 := by
    rw [show 55 = 2 * 27 + 1 by norm_num, pow_step, h4]
    have hc := (ZMod.natCast_eq_natCast_iff (51 ^ 2 * 2 ^ 1) 120 121).mpr (by decide)
    push_cast at hc
    exact hc
  exact h5
private lemma cert_466489 : (2 : ZMod 466489) ^ 7513 = 466488 := by
  have h0 : (2 : ZMod 466489) ^ 1 = 2 := by rfl
  have h1 : (2 : ZMod 466489) ^ 3 = 8 := by
    rw [show 3 = 2 * 1 + 1 by norm_num, pow_step, h0]
    have hc := (ZMod.natCast_eq_natCast_iff (2 ^ 2 * 2 ^ 1) 8 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h2 : (2 : ZMod 466489) ^ 7 = 128 := by
    rw [show 7 = 2 * 3 + 1 by norm_num, pow_step, h1]
    have hc := (ZMod.natCast_eq_natCast_iff (8 ^ 2 * 2 ^ 1) 128 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h3 : (2 : ZMod 466489) ^ 14 = 16384 := by
    rw [show 14 = 2 * 7 + 0 by norm_num, pow_step, h2]
    have hc := (ZMod.natCast_eq_natCast_iff (128 ^ 2 * 2 ^ 0) 16384 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h4 : (2 : ZMod 466489) ^ 29 = 408562 := by
    rw [show 29 = 2 * 14 + 1 by norm_num, pow_step, h3]
    have hc := (ZMod.natCast_eq_natCast_iff (16384 ^ 2 * 2 ^ 1) 408562 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h5 : (2 : ZMod 466489) ^ 58 = 81952 := by
    rw [show 58 = 2 * 29 + 0 by norm_num, pow_step, h4]
    have hc := (ZMod.natCast_eq_natCast_iff (408562 ^ 2 * 2 ^ 0) 81952 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h6 : (2 : ZMod 466489) ^ 117 = 176342 := by
    rw [show 117 = 2 * 58 + 1 by norm_num, pow_step, h5]
    have hc := (ZMod.natCast_eq_natCast_iff (81952 ^ 2 * 2 ^ 1) 176342 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h7 : (2 : ZMod 466489) ^ 234 = 344224 := by
    rw [show 234 = 2 * 117 + 0 by norm_num, pow_step, h6]
    have hc := (ZMod.natCast_eq_natCast_iff (176342 ^ 2 * 2 ^ 0) 344224 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h8 : (2 : ZMod 466489) ^ 469 = 180440 := by
    rw [show 469 = 2 * 234 + 1 by norm_num, pow_step, h7]
    have hc := (ZMod.natCast_eq_natCast_iff (344224 ^ 2 * 2 ^ 1) 180440 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h9 : (2 : ZMod 466489) ^ 939 = 454179 := by
    rw [show 939 = 2 * 469 + 1 by norm_num, pow_step, h8]
    have hc := (ZMod.natCast_eq_natCast_iff (180440 ^ 2 * 2 ^ 1) 454179 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h10 : (2 : ZMod 466489) ^ 1878 = 393664 := by
    rw [show 1878 = 2 * 939 + 0 by norm_num, pow_step, h9]
    have hc := (ZMod.natCast_eq_natCast_iff (454179 ^ 2 * 2 ^ 0) 393664 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h11 : (2 : ZMod 466489) ^ 3756 = 433673 := by
    rw [show 3756 = 2 * 1878 + 0 by norm_num, pow_step, h10]
    have hc := (ZMod.natCast_eq_natCast_iff (393664 ^ 2 * 2 ^ 0) 433673 466489).mpr (by decide)
    push_cast at hc
    exact hc
  have h12 : (2 : ZMod 466489) ^ 7513 = 466488 := by
    rw [show 7513 = 2 * 3756 + 1 by norm_num, pow_step, h11]
    have hc := (ZMod.natCast_eq_natCast_iff (433673 ^ 2 * 2 ^ 1) 466488 466489).mpr (by decide)
    push_cast at hc
    exact hc
  exact h12
private lemma cert_44 : (2 : ZMod 5644517) ^ 44 = 4578271 := by
  have h0 : (2 : ZMod 5644517) ^ 1 = 2 := by rfl
  have h1 : (2 : ZMod 5644517) ^ 2 = 4 := by norm_num
  have h2 : (2 : ZMod 5644517) ^ 5 = 32 := by
    rw [show 5 = 2 * 2 + 1 by norm_num, pow_step, h1]
    have hc := (ZMod.natCast_eq_natCast_iff (4 ^ 2 * 2 ^ 1) 32 5644517).mpr (by decide)
    push_cast at hc
    exact hc
  have h3 : (2 : ZMod 5644517) ^ 11 = 2048 := by
    rw [show 11 = 2 * 5 + 1 by norm_num, pow_step, h2]
    have hc := (ZMod.natCast_eq_natCast_iff (32 ^ 2 * 2 ^ 1) 2048 5644517).mpr (by decide)
    push_cast at hc
    exact hc
  have h4 : (2 : ZMod 5644517) ^ 22 = 4194304 := by
    rw [show 22 = 2 * 11 + 0 by norm_num, pow_step, h3]
    have hc := (ZMod.natCast_eq_natCast_iff (2048 ^ 2 * 2 ^ 0) 4194304 5644517).mpr (by decide)
    push_cast at hc
    exact hc
  have h5 : (2 : ZMod 5644517) ^ 44 = 4578271 := by
    rw [show 44 = 2 * 22 + 0 by norm_num, pow_step, h4]
    have hc := (ZMod.natCast_eq_natCast_iff (4194304 ^ 2 * 2 ^ 0) 4578271 5644517).mpr (by decide)
    push_cast at hc
    exact hc
  exact h5
private lemma crt_pow_neg_one {a b e : ℕ} (h : a.Coprime b)
    (ha : (2 : ZMod a) ^ e = -1) (hb : (2 : ZMod b) ^ e = -1) :
    (2 : ZMod (a * b)) ^ e = -1 := by
  apply (ZMod.chineseRemainder h).injective
  simp only [map_pow, map_ofNat, map_neg, map_one]
  exact Prod.ext ha hb

private lemma crt_pow_one {a b e : ℕ} (h : a.Coprime b)
    (ha : (2 : ZMod a) ^ e = 1) (hb : (2 : ZMod b) ^ e = 1) :
    (2 : ZMod (a * b)) ^ e = 1 := by
  apply (ZMod.chineseRemainder h).injective
  simp only [map_pow, map_ofNat, map_one]
  exact Prod.ext ha hb

private lemma big_prime : Nat.Prime 5644517 := by norm_num

private lemma half_121 : (2 : ZMod 121) ^ 55 = -1 := by
  rw [cert_121]
  have hh : (121 : ZMod 121) = 0 := ZMod.natCast_self _
  linear_combination hh

private lemma half_466489 : (2 : ZMod 466489) ^ 7513 = -1 := by
  rw [cert_466489]
  have hh : (466489 : ZMod 466489) = 0 := ZMod.natCast_self _
  linear_combination hh

private lemma complementary_power :
    (2 : ZMod 56445169) ^ (28222585 * 56445169) = -1 := by
  have hp121 : (2 : ZMod 121) ^ 110 = 1 := by
    rw [show 110 = 55 * 2 by norm_num, pow_mul, half_121]
    norm_num
  have hp466489 : (2 : ZMod 466489) ^ 15026 = 1 := by
    rw [show 15026 = 7513 * 2 by norm_num, pow_mul, half_466489]
    norm_num
  have he121 : 28222585 * 56445169 ≡ 55 [MOD 110] := by decide
  have he466489 : 28222585 * 56445169 ≡ 7513 [MOD 15026] := by decide
  have h121 : (2 : ZMod 121) ^ (28222585 * 56445169) = -1 := by
    rw [pow_eq_pow_of_modEq he121 hp121, half_121]
  have h466489 : (2 : ZMod 466489) ^ (28222585 * 56445169) = -1 := by
    rw [pow_eq_pow_of_modEq he466489 hp466489, half_466489]
  exact crt_pow_neg_one (a := 121) (b := 466489) (e := 28222585 * 56445169) (by decide : Nat.Coprime 121 466489) h121 h466489

private lemma period_n : (2 : ZMod 28222585) ^ 5644516 = 1 := by
  let : Fact (Nat.Prime 5644517) := ⟨big_prime⟩
  have h2 : (2 : ZMod 5644517) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 2 5644517).not.mpr (by decide)
  have hq : (2 : ZMod 5644517) ^ 5644516 = 1 := ZMod.pow_card_sub_one_eq_one h2
  have h5 : (2 : ZMod 5) ^ 5644516 = 1 := by
    have hh : (2 : ZMod 5) ^ 4 = 1 := by decide
    have hp := congrArg (fun a : ZMod 5 => a ^ 1411129) hh
    simpa only [← pow_mul, one_pow] using hp
  exact crt_pow_one (a := 5) (b := 5644517) (e := 5644516) (by decide : Nat.Coprime 5 5644517) h5 hq

private lemma first_power_fails :
    (2 : ZMod 28222585) ^ (28222585 * 56445169 - 1) ≠ 1 := by
  intro ha
  let : Fact (Nat.Prime 5644517) := ⟨big_prime⟩
  have h2 : (2 : ZMod 5644517) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff 2 5644517).not.mpr (by decide)
  have hf := ZMod.pow_card_sub_one_eq_one h2
  have hh := congrArg (ZMod.castHom (by norm_num : 5644517 ∣ 28222585) (ZMod 5644517)) ha
  simp only [map_pow, map_ofNat, map_one] at hh
  have he : 28222585 * 56445169 - 1 ≡ 44 [MOD 5644516] := by decide
  rw [pow_eq_pow_of_modEq he hf, cert_44] at hh
  have hh' := (ZMod.natCast_eq_natCast_iff 4578271 1 5644517).mp hh
  norm_num [Nat.ModEq] at hh'

/-- Both congruences cannot be replaced by B, squarefreeness, and order support,
even in the unbalanced semiprime case. -/
theorem semiprime_countermodel :
    28222585 = 5 * 5644517 ∧ Nat.Prime 5644517 ∧
    2 * 28222585 - 1 = 11 ^ 2 * 683 ^ 2 ∧
    28222585 % 12 = 1 ∧ Squarefree (28222585 : ℕ) ∧
    (2 : ZMod (2 * 28222585 - 1)) ^ (28222585 * (2 * 28222585 - 1)) = -1 ∧
    (orderOf (2 : ZMod 28222585)).Coprime (28222585 * (2 * 28222585 - 1)) ∧
    (2 : ZMod 28222585) ^ (28222585 * (2 * 28222585 - 1) - 1) ≠ 1 := by
  refine ⟨by norm_num, big_prime, by norm_num, by decide, ?_, complementary_power, ?_, first_power_fails⟩
  · rw [show 28222585 = 5 * 5644517 by norm_num]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 5 5644517)).mpr
      ⟨Irreducible.squarefree (by norm_num : Nat.Prime 5), Irreducible.squarefree big_prime⟩
  · exact Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one period_n) (by decide)

#print axioms semiprime_countermodel

end A190638SemiprimeCountermodel
