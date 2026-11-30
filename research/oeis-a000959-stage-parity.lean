import Mathlib

/-!
Unbounded structural facts about the exact lucky-number sieve used in
`statements/oeis-a000959.lean`. This file does not claim the Gilbreath conjecture.
Original encoding credit: @Dugongue. Independent structural proof: @vailKAKO.
Prior work: @uwe-schwarz's 2026-11-29 research handoff already contains
finite-stage nonvanishing results and the same monotone-pivot witness
(originally a Python certificate). This file is an independent formalization,
not a new counterexample or a solution of the all-stage problem.
Archive: https://gist.github.com/uwe-schwarz/c3d8d005badd6d46f43c60599d98c33c
-/
namespace LuckyStageResearch

/-- Exact source definition, copied so this file has no conjectural imports. -/
def s : ℕ → ℕ → ℕ
  | 0, i => 2 * i + 1
  | k + 1, i => s k (i + i / (s k (k + 1) - 1))

def period : ℕ → ℕ
  | 0 => 1
  | k + 1 => period k * (s k (k + 1) - 1)

def rise : ℕ → ℕ
  | 0 => 1
  | k + 1 => rise k * s k (k + 1)

lemma stage_lower (k i : ℕ) : 2 * i + 1 ≤ s k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [s]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right i _)) 1).trans
      (ih _)

lemma stage_odd (k i : ℕ) : s k i % 2 = 1 := by
  induction k generalizing i with
  | zero => simp [s]
  | succ k ih => exact ih _

lemma pivot_pos (k : ℕ) : 0 < s k (k + 1) - 1 := by
  have := stage_lower k (k + 1)
  omega

/-- Exact affine period, including arbitrary positive and zero multiples. -/
theorem stage_translate (k i n : ℕ) :
    s k (i + n * period k) = s k i + 2 * n * rise k := by
  induction k generalizing i n with
  | zero => simp [s, period, rise]; omega
  | succ k ih =>
    let L := s k (k + 1)
    let D := L - 1
    have hp : 0 < D := pivot_pos k
    have hL : D + 1 = L := by dsimp [D, L]; have := stage_lower k (k + 1); omega
    have div : (i + n * (period k * D)) / D = i / D + n * period k := by
      rw [← Nat.mul_assoc]
      exact Nat.add_mul_div_right _ _ hp
    change s k ((i + n * (period k * D)) +
      (i + n * (period k * D)) / D) =
        s k (i + i / D) + 2 * n * (rise k * L)
    rw [div]
    have idx : i + n * (period k * D) + (i / D + n * period k) =
        (i + i / D) + (n * L) * period k := by
      rw [← hL]
      ring
    rw [idx, ih]
    ring

lemma rise_odd (k : ℕ) : rise k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [rise, Nat.mul_mod, ih, stage_odd]

lemma period_pos (k : ℕ) : 0 < period k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (pivot_pos k)

lemma two_pow_dvd_period (k : ℕ) : 2 ^ k ∣ period k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 2 ∣ s k (k + 1) - 1 := by
      have := stage_odd k (k + 1)
      exact Nat.dvd_of_mod_eq_zero (by omega)
    rw [pow_succ, period]
    exact Nat.mul_dvd_mul ih hp

/-- In half-value coordinates, the exact period is an anti-period modulo two. -/
theorem stage_half_antiperiod (k i : ℕ) :
    (((s k (i + period k) - 1) / 2 : ℕ) : ZMod 2) =
      (((s k i - 1) / 2 : ℕ) : ZMod 2) + 1 := by
  have tr := stage_translate k i 1
  simp only [one_mul, mul_one] at tr
  have low := stage_lower k i
  have odd := stage_odd k i
  have oddrise := rise_odd k
  have half : (s k (i + period k) - 1) / 2 = (s k i - 1) / 2 + rise k := by omega
  rw [half, Nat.cast_add]
  have hr : (rise k : ZMod 2) = 1 := by
    change (rise k : ZMod 2) = ((1 : ℕ) : ZMod 2)
    rw [ZMod.natCast_eq_natCast_iff]
    exact oddrise
  rw [hr]

/-- The parity of the original odd-number index. -/
def halfParity (k i : ℕ) : ZMod 2 := ((s k i - 1) / 2 : ℕ)

/-- No dyadic period dividing the guaranteed two-part of the stage period
can annihilate the stage's half-value parity word. -/
theorem not_small_dyadic_period (k r : ℕ) (hr : r ≤ k) :
    ¬ Function.Periodic (halfParity k) (2 ^ r) := by
  intro hp
  have hd : 2 ^ r ∣ period k := (pow_dvd_pow 2 hr).trans (two_pow_dvd_period k)
  obtain ⟨q, hq⟩ := hd
  have same : halfParity k (period k) = halfParity k 0 := by
    rw [hq, Nat.mul_comm]
    exact hp.nat_mul_eq q
  have flip := stage_half_antiperiod k 0
  change halfParity k (0 + period k) = halfParity k 0 + 1 at flip
  simp only [Nat.zero_add, same] at flip
  have : (0 : ZMod 2) = 1 := add_left_cancel (calc
    halfParity k 0 + 0 = halfParity k 0 := add_zero _
    _ = halfParity k 0 + 1 := flip)
  exact zero_ne_one this

/-- The linearized difference process, equivalent to absolute difference mod two. -/
def binaryDiff (f : ℕ → ZMod 2) : ℕ → ℕ → ZMod 2
  | 0, i => f i
  | t + 1, i => binaryDiff f t (i + 1) + binaryDiff f t i

lemma binaryDiff_add (f g : ℕ → ZMod 2) (t i : ℕ) :
    binaryDiff (fun j => f j + g j) t i = binaryDiff f t i + binaryDiff g t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [binaryDiff, ih]; ring

lemma binaryDiff_shift (f : ℕ → ZMod 2) (t i a : ℕ) :
    binaryDiff (fun j => f (j + a)) t i = binaryDiff f t (i + a) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [binaryDiff, ih]; congr 2; omega

lemma binaryDiff_comp (f : ℕ → ZMod 2) (t u i : ℕ) :
    binaryDiff f (t + u) i = binaryDiff (binaryDiff f t) u i := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    change binaryDiff f (t + u) (i + 1) + binaryDiff f (t + u) i = _
    rw [ih, ih]
    rfl

/-- The exact Frobenius identity; this eliminates intermediate rows. -/
theorem binaryDiff_dyadic (f : ℕ → ZMod 2) (r i : ℕ) :
    binaryDiff f (2 ^ r) i = f (i + 2 ^ r) + f i := by
  induction r generalizing i with
  | zero => simp [binaryDiff]
  | succ r ih =>
    rw [pow_succ, Nat.mul_two, binaryDiff_comp]
    have eq : binaryDiff f (2 ^ r) = fun j => f (j + 2 ^ r) + f j := funext ih
    rw [eq, binaryDiff_add, binaryDiff_shift, ih, ih]
    have z (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x
    simp only [← Nat.add_assoc]
    linear_combination z (f (i + 2 ^ r))

/-- An unbounded, lucky-sieve-specific obstruction to parity extinction.
The witness column is not asserted to lie in a stabilized lucky prefix. -/
theorem stage_dyadic_difference_nonzero (k r : ℕ) (hr : r ≤ k) :
    ∃ i, binaryDiff (halfParity k) (2 ^ r) i ≠ 0 := by
  by_contra! h
  apply not_small_dyadic_period k r hr
  intro i
  have hi := h i
  rw [binaryDiff_dyadic] at hi
  have z : halfParity k i + halfParity k i = 0 := CharTwo.add_self_eq_zero _
  exact add_right_cancel (hi.trans z.symm)

/-- The obstruction already occurs before the explicit stage period. -/
theorem stage_dyadic_difference_nonzero_bounded (k r : ℕ) (hr : r ≤ k) :
    ∃ i < period k, binaryDiff (halfParity k) (2 ^ r) i ≠ 0 := by
  by_contra! h
  have step (i : ℕ) (hi : i < period k) :
      halfParity k (i + 2 ^ r) = halfParity k i := by
    have z := h i hi
    rw [binaryDiff_dyadic] at z
    exact CharTwo.add_eq_zero.mp z
  have path (q : ℕ) (hq : q * 2 ^ r ≤ period k) :
      halfParity k (q * 2 ^ r) = halfParity k 0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hp := Nat.two_pow_pos r
      rw [Nat.succ_mul] at hq ⊢
      exact (step _ (by omega)).trans (ih (by omega))
  obtain ⟨q, hq⟩ := (pow_dvd_pow 2 hr).trans (two_pow_dvd_period k)
  have same : halfParity k (period k) = halfParity k 0 := by
    rw [hq, Nat.mul_comm]
    exact path q (by simp only [hq, Nat.mul_comm]; exact le_rfl)
  have flip := stage_half_antiperiod k 0
  change halfParity k (0 + period k) = halfParity k 0 + 1 at flip
  simp only [Nat.zero_add, same] at flip
  have : (0 : ZMod 2) = 1 := add_left_cancel (calc
    halfParity k 0 + 0 = halfParity k 0 := add_zero _
    _ = halfParity k 0 + 1 := flip)
  exact zero_ne_one this

def absDiff (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => f i
  | t + 1, i => |absDiff f t (i + 1) - absDiff f t i|

lemma cast_abs_two (x : ℤ) : ((|x| : ℤ) : ZMod 2) = (x : ZMod 2) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Int.cast_neg, CharTwo.neg_eq]

/-- Parity linearization for the actual absolute-difference process. -/
theorem absDiff_parity (f : ℕ → ℤ) (t i : ℕ) :
    (absDiff f t i : ZMod 2) = binaryDiff (fun j => (f j : ZMod 2)) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [absDiff, binaryDiff, cast_abs_two, Int.cast_sub, CharTwo.sub_eq_add, ih]

/-- The corresponding normalized absolute-difference row has an odd entry.
This quantifies a property of every finite stage; it is not a lower bound on
the right edge of the stabilized infinite lucky sequence. -/
theorem stage_absolute_dyadic_odd (k r : ℕ) (hr : r ≤ k) :
    ∃ i < period k,
      (absDiff (fun j => ((s k j - 1) / 2 : ℕ)) (2 ^ r) i : ZMod 2) ≠ 0 := by
  obtain ⟨i, hi, hz⟩ := stage_dyadic_difference_nonzero_bounded k r hr
  refine ⟨i, hi, ?_⟩
  rw [absDiff_parity]
  change binaryDiff (fun j => (((s k j - 1) / 2 : ℕ) : ZMod 2)) (2 ^ r) i ≠ 0 at hz
  simpa only [Int.cast_natCast] using hz

#print axioms stage_translate
#print axioms stage_half_antiperiod
#print axioms not_small_dyadic_period
#print axioms binaryDiff_dyadic
#print axioms stage_dyadic_difference_nonzero
#print axioms stage_dyadic_difference_nonzero_bounded
#print axioms absDiff_parity
#print axioms stage_absolute_dyadic_odd
end LuckyStageResearch
