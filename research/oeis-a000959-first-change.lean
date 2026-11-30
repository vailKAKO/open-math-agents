import Mathlib

/-!
The first affected gap of a positional sieve step. This is a finite-prefix
preservation/obstruction lemma, not a proof of A000959.
The Gilbreath encoding is copied from @Dugongue's source statement; the
right-edge budget is that of @synthrosai's R2 reduction. The first-change
argument was checked independently after reading @uwe-schwarz's merge notes.
-/
namespace LuckyFirstChange

/-- Exact absolute-difference recurrence from the source statement. -/
def gilbreath (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => x i
  | t + 1, i => |gilbreath x t (i + 1) - gilbreath x t i|

/-- A deletion pivot is `d+1`; `d` is its surviving block length. -/
def sieveStep (d : ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ := x (i + i / d)

def rightSum (x : ℕ → ℤ) (t i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, gilbreath x (t + j) (i - j)

def H2At (x : ℕ → ℤ) (i : ℕ) : Prop :=
  gilbreath x 1 (i + 1) ≤ 2 + rightSum x 1 i

lemma row_nonnegative (x : ℕ → ℤ) (t i : ℕ) (ht : 1 ≤ t) :
    0 ≤ gilbreath x t i := by
  cases t with
  | zero => omega
  | succ t => exact abs_nonneg _

lemma rightSum_nonnegative (x : ℕ → ℤ) (t i : ℕ) (ht : 1 ≤ t) :
    0 ≤ rightSum x t i := by
  apply Finset.sum_nonneg
  intro j _
  exact row_nonnegative x (t + j) (i - j) (by omega)

lemma rightSum_split (x : ℕ → ℤ) (t i : ℕ) :
    rightSum x t (i + 1) = gilbreath x t (i + 1) + rightSum x (t + 1) i := by
  unfold rightSum
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show t + (j + 1) = t + 1 + j by omega,
    show i + 1 - (j + 1) = i - j by omega]

/-- Every triangle wholly preceding the first deleted position is unchanged. -/
theorem stable_triangle (d : ℕ) (x : ℕ → ℤ) (t i : ℕ) (h : i + t < d) :
    gilbreath (sieveStep d x) t i = gilbreath x t i := by
  induction t generalizing i with
  | zero => simp [gilbreath, sieveStep, Nat.div_eq_of_lt (by omega : i < d)]
  | succ t ih =>
    simp only [gilbreath]
    rw [ih (i + 1) (by omega), ih i (by omega)]

/-- In particular, the entire right-edge budget survives one position farther
than the next input gap does. -/
theorem stable_budget (d : ℕ) (x : ℕ → ℤ) (i : ℕ) (h : i + 1 < d) :
    rightSum (sieveStep d x) 1 i = rightSum x 1 i := by
  unfold rightSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact stable_triangle d x (1 + j) (i - j) (by omega)

theorem H2_before_first_change (d : ℕ) (x : ℕ → ℤ) (i : ℕ) (h : i + 2 < d) :
    H2At (sieveStep d x) i ↔ H2At x i := by
  unfold H2At
  rw [stable_triangle d x 1 (i + 1) (by omega), stable_budget d x i (by omega)]

lemma first_gap (d : ℕ) (x : ℕ → ℤ) (hd : 2 ≤ d)
    (hl : x (d - 1) ≤ x d) (hr : x d ≤ x (d + 1)) :
    gilbreath (sieveStep d x) 1 (d - 1) =
      gilbreath x 1 (d - 1) + gilbreath x 1 d := by
  have eq : d - 1 + 1 = d := by omega
  simp only [gilbreath, sieveStep, eq,
    Nat.div_self (by omega : 0 < d), Nat.div_eq_of_lt (by omega : d - 1 < d), Nat.add_zero]
  rw [abs_of_nonneg (sub_nonneg.mpr (hl.trans hr)),
    abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonneg (sub_nonneg.mpr hr)]
  ring

/-- A complete necessary and sufficient certificate for H2 at the first newly
changed gap. The only new cost is the second old gap that gets merged in. -/
theorem H2_first_change_iff (d : ℕ) (x : ℕ → ℤ) (hd : 2 ≤ d)
    (hl : x (d - 1) ≤ x d) (hr : x d ≤ x (d + 1)) :
    H2At (sieveStep d x) (d - 2) ↔
      gilbreath x 1 (d - 1) + gilbreath x 1 d ≤ 2 + rightSum x 1 (d - 2) := by
  unfold H2At
  rw [show d - 2 + 1 = d - 1 by omega,
    first_gap d x hd hl hr, stable_budget d x (d - 2) (by omega)]

/-- If the new entry exceeds the sum of the old right edge, no absolute value
folds along the descent. The final value is exactly the remaining surplus. -/
theorem overflow_exact (x : ℕ → ℤ) (t i : ℕ) (ht : 1 ≤ t)
    (h : rightSum x t i ≤ gilbreath x t (i + 1)) :
    gilbreath x (t + i) 1 = gilbreath x t (i + 1) - rightSum x t i := by
  induction i generalizing t with
  | zero => simp [rightSum]
  | succ i ih =>
    rw [rightSum_split] at h ⊢
    have nn := rightSum_nonnegative x (t + 1) i (by omega)
    have next : gilbreath x (t + 1) (i + 1) =
        gilbreath x t (i + 1 + 1) - gilbreath x t (i + 1) := by
      change |gilbreath x t (i + 1 + 1) - gilbreath x t (i + 1)| = _
      exact abs_of_nonneg (by omega)
    have tail := ih (t + 1) (by omega) (by rw [next]; omega)
    rw [show t + (i + 1) = t + 1 + i by omega, tail, next]
    ring

/-- An overflow at the first changed gap has an exact effect on the first
changed head, provided that the old preceding head was one. -/
theorem first_changed_head (d : ℕ) (x : ℕ → ℤ) (hd : 2 ≤ d)
    (hl : x (d - 1) ≤ x d) (hr : x d ≤ x (d + 1))
    (old : gilbreath x (d - 1) 0 = 1)
    (overflow : rightSum x 1 (d - 2) + 1 ≤
      gilbreath x 1 (d - 1) + gilbreath x 1 d) :
    gilbreath (sieveStep d x) d 0 =
      gilbreath x 1 (d - 1) + gilbreath x 1 d - rightSum x 1 (d - 2) - 1 := by
  have gap := first_gap d x hd hl hr
  have budget := stable_budget d x (d - 2) (by omega)
  have descent := overflow_exact (sieveStep d x) 1 (d - 2) (by omega)
    (by rw [budget, show d - 2 + 1 = d - 1 by omega, gap]; omega)
  rw [show 1 + (d - 2) = d - 1 by omega,
    show d - 2 + 1 = d - 1 by omega, gap, budget] at descent
  have head : gilbreath (sieveStep d x) (d - 1) 0 = 1 := by
    rw [stable_triangle d x (d - 1) 0 (by omega), old]
  conv_lhs => arg 2; rw [show d = (d - 1) + 1 by omega]
  rw [gilbreath]
  simp only [Nat.zero_add]
  rw [descent, head]
  exact abs_of_nonneg (by omega)

/-- Failure of the first-change budget certifies failure of the first new head. -/
theorem first_change_obstruction (d : ℕ) (x : ℕ → ℤ) (hd : 2 ≤ d)
    (hl : x (d - 1) ≤ x d) (hr : x d ≤ x (d + 1))
    (old : gilbreath x (d - 1) 0 = 1)
    (fail : 2 + rightSum x 1 (d - 2) <
      gilbreath x 1 (d - 1) + gilbreath x 1 d) :
    1 < gilbreath (sieveStep d x) d 0 := by
  rw [first_changed_head d x hd hl hr old (by omega)]
  omega

#print axioms stable_triangle
#print axioms H2_before_first_change
#print axioms H2_first_change_iff
#print axioms overflow_exact
#print axioms first_changed_head
#print axioms first_change_obstruction
end LuckyFirstChange
