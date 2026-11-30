import Mathlib

/-! Assembly of independently checked local lemmas for the first changed gap
after generalized lucky-sieve pivots [3,p,q]. This is not full H2. -/


-- Source component: FirstChange.lean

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

-- Source component: ThirdPivotBudget.lean

/-!
Finite-window facts for the integer Gilbreath recurrence. The input function is
unrestricted outside the explicit window in each theorem.

This replaces the abandoned ANF target. It contains no sieve arithmetic.
-/

namespace LuckyPairPulse

/-- The exact integer absolute-difference recurrence. -/
def G (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => f i
  | t + 1, i => |G f t (i + 1) - G f t i|

/-- A zero window remains zero throughout its difference triangle. -/
lemma zero_window (f : ℕ → ℤ) (t a : ℕ)
    (hz : ∀ j, j ≤ t → f (a + j) = 0) : G f t a = 0 := by
  induction t generalizing a with
  | zero => simpa [G] using hz 0 (by omega)
  | succ t ih =>
    rw [G, ih (a + 1), ih a]
    · simp
    · intro j hj
      exact hz j (by omega)
    · intro j hj
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hz (j + 1) (by omega)

/-- A leading one followed by a finite zero window stays one at the head. -/
lemma single_pulse (f : ℕ → ℤ) (t a : ℕ)
    (hfirst : f a = 1)
    (hz : ∀ j, 1 ≤ j → j ≤ t → f (a + j) = 0) : G f t a = 1 := by
  induction t generalizing a with
  | zero => exact hfirst
  | succ t ih =>
    have htail : G f t (a + 1) = 0 := by
      apply zero_window
      intro j hj
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hz (j + 1) (by omega) (by omega)
    rw [G, htail, ih a hfirst (fun j hj hjt => hz j hj (by omega))]
    norm_num

/-- The head of a finite `[1, 1, 0, ...]` window alternates with the depth. -/
lemma pair_pulse_at_depth (f : ℕ → ℤ) (t a : ℕ)
    (hfirst : f a = 1) (hsecond : f (a + 1) = 1)
    (hz : ∀ j, 2 ≤ j → j ≤ t → f (a + j) = 0) :
    G f t a = if Even t then 1 else 0 := by
  induction t with
  | zero => simpa [G] using hfirst
  | succ t ih =>
    have htail : G f t (a + 1) = 1 := by
      apply single_pulse f t (a + 1) hsecond
      intro j hj hjt
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hz (j + 1) (by omega) (by omega)
    rw [G, htail, ih (fun j hj hjt => hz j hj (by omega))]
    by_cases ht : Even t <;> simp [Nat.even_add_one, ht]

/-- Two adjacent orders have value one on their common right diagonal.
Only the input interval `a .. a + 2*r` is constrained. -/
theorem pair_pulse (f : ℕ → ℤ) (r a : ℕ) (hr : 1 ≤ r)
    (hfirst : f a = 1) (hsecond : f (a + 1) = 1)
    (hz : ∀ j, 2 ≤ j → j ≤ 2 * r → f (a + j) = 0) :
    G f (2 * r) a = 1 ∧ G f (2 * r - 1) (a + 1) = 1 := by
  constructor
  · simpa using pair_pulse_at_depth f (2 * r) a hfirst hsecond hz
  · apply single_pulse f (2 * r - 1) (a + 1) hsecond
    intro j hj hjr
    simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hz (j + 1) (by omega) (by omega)

/-- Every positive-depth Gilbreath entry is nonnegative, without any input assumption. -/
lemma G_nonneg_of_pos (f : ℕ → ℤ) (t i : ℕ) (ht : 0 < t) : 0 ≤ G f t i := by
  cases t with
  | zero => omega
  | succ t => exact abs_nonneg _

/-- Any two distinct cells contribute their sum to the full right diagonal.
Only its depth-zero input needs a nonnegativity assumption. -/
theorem two_cells_le_right_diagonal (f : ℕ → ℤ) (n p q : ℕ)
    (hp : p ≤ n) (hq : q ≤ n) (hpq : p ≠ q) (hbase : 0 ≤ f n) :
    G f p (n - p) + G f q (n - q) ≤
      ∑ t ∈ Finset.range (n + 1), G f t (n - t) := by
  classical
  calc
    _ = ∑ t ∈ ({p, q} : Finset ℕ), G f t (n - t) := by simp [hpq]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
      · intro t _ _
        cases t with
        | zero => simpa [G] using hbase
        | succ t => exact G_nonneg_of_pos f (t + 1) (n - (t + 1)) (by omega)

/-- The two local pulse cells force a contribution of at least two on their
common right diagonal, even if the rest of the input takes arbitrary integers. -/
theorem pair_pulse_right_diagonal (f : ℕ → ℤ) (r a : ℕ) (hr : 1 ≤ r)
    (hfirst : f a = 1) (hsecond : f (a + 1) = 1)
    (hz : ∀ j, 2 ≤ j → j ≤ 2 * r → f (a + j) = 0) :
    2 ≤ ∑ t ∈ Finset.range (a + 2 * r + 1), G f t (a + 2 * r - t) := by
  obtain ⟨heven, hodd⟩ := pair_pulse f r a hr hfirst hsecond hz
  have hbase : 0 ≤ f (a + 2 * r) := by rw [hz (2 * r) (by omega) (by omega)]
  have hsum := two_cells_le_right_diagonal f (a + 2 * r) (2 * r) (2 * r - 1)
    (by omega) (by omega) (by omega) hbase
  have he : a + 2 * r - 2 * r = a := by omega
  have ho : a + 2 * r - (2 * r - 1) = a + 1 := by omega
  simpa only [he, ho, heven, hodd, one_add_one_eq_two] using hsum

#print axioms zero_window
#print axioms single_pulse
#print axioms pair_pulse_at_depth
#print axioms pair_pulse
#print axioms two_cells_le_right_diagonal
#print axioms pair_pulse_right_diagonal

end LuckyPairPulse

namespace LuckyThirdPivot

open LuckyPairPulse

def mass (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ t ∈ Finset.range n, G g t (n - 1 - t)

lemma G_comp (g : ℕ → ℤ) (s t i : ℕ) :
    G (G g s) t i = G g (s + t) i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [G, ih, ih, show s + (t + 1) = (s + t) + 1 by omega, G]

lemma mass_split (g : ℕ → ℤ) (n : ℕ) :
    mass g (n + 1) = g n + mass (G g 1) n := by
  unfold mass
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero]
  change (∑ t ∈ Finset.range n, G g (t + 1) (n - (t + 1))) + g n =
    g n + ∑ t ∈ Finset.range n, G (G g 1) t (n - 1 - t)
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [G_comp]
  congr 1 <;> omega

lemma second_difference_pulse (g : ℕ → ℤ) (d a : ℕ) (hd : 4 ≤ d)
    (hzero : g a = 2) (hone : g (a + 1) = 3)
    (htail : ∀ j, 2 ≤ j → j ≤ d → g (a + j) = 1 + (j % 2 : ℕ)) :
    G g 2 a = 1 ∧ G g 2 (a + 1) = 1 ∧
      ∀ j, 2 ≤ j → j ≤ d - 2 → G g 2 (a + j) = 0 := by
  have htwo := htail 2 (by omega) (by omega)
  have hthree := htail 3 (by omega) (by omega)
  constructor
  · simp only [G]
    rw [show a + 1 + 1 = a + 2 by omega, htwo, hone, hzero]
    norm_num
  constructor
  · simp only [G]
    rw [show a + 1 + 1 + 1 = a + 3 by omega,
      show a + 1 + 1 = a + 2 by omega, hthree, htwo, hone]
    norm_num
  · intro j hj hjd
    have hj0 := htail j hj (by omega)
    have hj1 := htail (j + 1) (by omega) (by omega)
    have hj2 := htail (j + 2) (by omega) (by omega)
    simp only [G]
    rw [show a + j + 1 + 1 = a + (j + 2) by omega,
      show a + j + 1 = a + (j + 1) by omega, hj0, hj1, hj2]
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h | h
    · rw [show (j + 1) % 2 = 1 by omega, show (j + 2) % 2 = 0 by omega, h]
      norm_num
    · rw [show (j + 1) % 2 = 0 by omega, show (j + 2) % 2 = 1 by omega, h]
      norm_num

/-- The pair of ones needed to pay for the first merged half-gap of size five
is at bounded, explicit orders. -/
theorem alternating_window_two_cells (g : ℕ → ℤ) (m a : ℕ) (hm : 3 ≤ m)
    (hzero : g a = 2) (hone : g (a + 1) = 3)
    (htail : ∀ j, 2 ≤ j → j ≤ 2 * m → g (a + j) = 1 + (j % 2 : ℕ)) :
    G g (2 * m) a = 1 ∧ G g (2 * m - 1) (a + 1) = 1 := by
  obtain ⟨h0, h1, hz⟩ := second_difference_pulse g (2 * m) a (by omega) hzero hone htail
  have hh := pair_pulse (G g 2) (m - 1) a (by omega) h0 h1
    (by intro j hj hju; exact hz j hj (by omega))
  simpa only [G_comp, show 2 + 2 * (m - 1) = 2 * m by omega,
    show 2 + (2 * (m - 1) - 1) = 2 * m - 1 by omega] using hh

/-- Four explicit cells suffice: the last two low rows and the two cells
produced by a preceding `[2,3,1,2,1,...]` gap window. -/
theorem alternating_window_budget (g : ℕ → ℤ) (m a n : ℕ) (hm : 3 ≤ m)
    (hendpoint : a + 2 * m = n - 1) (hn : 2 * m < n)
    (hlast : g (n - 1) = 1) (hdiff : G g 1 (n - 2) = 1)
    (hzero : g a = 2) (hone : g (a + 1) = 3)
    (htail : ∀ j, 2 ≤ j → j ≤ 2 * m → g (a + j) = 1 + (j % 2 : ℕ)) :
    4 ≤ mass g n := by
  obtain ⟨heven, hodd⟩ := alternating_window_two_cells g m a hm hzero hone htail
  classical
  let S : Finset ℕ := {0, 1, 2 * m - 1, 2 * m}
  have hsub : S ⊆ Finset.range n := by
    intro t ht
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  have hsum : (∑ t ∈ S, G g t (n - 1 - t)) ≤ mass g n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro t _ _
    cases t with
    | zero => simpa only [Nat.sub_zero, G, hlast] using (by norm_num : (0 : ℤ) ≤ 1)
    | succ t => exact G_nonneg_of_pos g (t + 1) _ (by omega)
  have hidx0 : n - 1 - 1 = n - 2 := by omega
  have hidx1 : n - 1 - (2 * m - 1) = a + 1 := by omega
  have hidx2 : n - 1 - 2 * m = a := by omega
  have hval : (∑ t ∈ S, G g t (n - 1 - t)) = 4 := by
    simp [S, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 * m - 1 by omega,
      show (0 : ℕ) ≠ 2 * m by omega, show (1 : ℕ) ≠ 2 * m - 1 by omega,
      show (1 : ℕ) ≠ 2 * m by omega, show 2 * m - 1 ≠ 2 * m by omega,
      hidx0, hidx1, hidx2, heven, hodd, hdiff,
      show G g 0 (n - 1) = 1 from hlast]
  omega

lemma normalized_row (x g : ℕ → ℤ)
    (hgap : ∀ i, G x 1 (i + 1) = 2 * g i) (t i : ℕ) :
    G x (t + 1) (i + 1) = 2 * G g t i := by
  induction t generalizing i with
  | zero => exact hgap i
  | succ t ih =>
    rw [G, show i + 1 + 1 = (i + 1) + 1 by omega, ih (i + 1), ih i, G]
    rw [← mul_sub, abs_mul]
    norm_num

lemma normalized_budget (x g : ℕ → ℤ)
    (hgap : ∀ i, G x 1 (i + 1) = 2 * g i) (n : ℕ) :
    (∑ j ∈ Finset.range n, G x (1 + j) (n - j)) = 2 * mass g n := by
  unfold mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show 1 + j = j + 1 by omega,
    show n - j = (n - 1 - j) + 1 by omega, normalized_row x g hgap]

lemma normalized_first_change (x g : ℕ → ℤ)
    (hgap : ∀ i, G x 1 (i + 1) = 2 * g i) (n : ℕ) :
    G x 1 (n + 1) + G x 1 (n + 2) ≤
      2 + ∑ j ∈ Finset.range n, G x (1 + j) (n - j) ↔
    g n + g (n + 1) ≤ 1 + mass g n := by
  rw [hgap n, show n + 2 = (n + 1) + 1 by omega, hgap (n + 1),
    normalized_budget x g hgap]
  omega

#print axioms alternating_window_two_cells
#print axioms alternating_window_budget
#print axioms normalized_first_change

end LuckyThirdPivot

-- Source component: gap_word/GapWord.lean

namespace LuckyTwoGap

def survivor (d i : Nat) : Nat :=
  let j := i + i / d
  j + j / 2

def gap (d i : Nat) : Int :=
  (survivor d (i + 1) : Int) - (survivor d i : Int)

private theorem half_step_one (n : Nat) :
    ((n + 1 + (n + 1) / 2 : Nat) : Int) - ((n + n / 2 : Nat) : Int) =
      ((1 + n % 2 : Nat) : Int) := by
  omega

private theorem half_step_two (n : Nat) :
    ((n + 2 + (n + 2) / 2 : Nat) : Int) - ((n + n / 2 : Nat) : Int) = 3 := by
  omega

/-- The exact normalized gap formula, valid for every divisor. -/
theorem gap_eq (d i : Nat) :
    gap d i =
      if (i + 1) % d = 0 then 3 else ((1 + (i + i / d) % 2 : Nat) : Int) := by
  have hdiv := Nat.succ_div (a := i) (b := d)
  by_cases h : (i + 1) % d = 0
  · have hdvd : d ∣ i + 1 := Nat.dvd_of_mod_eq_zero h
    simp only [hdvd, if_true] at hdiv
    have hmap : i + 1 + (i + 1) / d = (i + i / d) + 2 := by omega
    simp only [h, if_true, gap, survivor]
    rw [hmap]
    exact half_step_two _
  · have hdvd : ¬ d ∣ i + 1 := by
      intro hdvd
      exact h (Nat.mod_eq_zero_of_dvd hdvd)
    simp only [hdvd, if_false, Nat.add_zero] at hdiv
    have hmap : i + 1 + (i + 1) / d = (i + i / d) + 1 := by omega
    simp only [h, if_false, gap, survivor]
    rw [hmap]
    exact half_step_one _

/-- Main formula in the requested `d = 2*m`, `m >= 3` parametrization. -/
theorem gap_formula (m i : Nat) (_hm : 3 ≤ m) :
    gap (2 * m) i =
      if (i + 1) % (2 * m) = 0 then 3
      else ((1 + (i + i / (2 * m)) % 2 : Nat) : Int) :=
  gap_eq _ _

/-- Away from a block boundary, only the offset and block parity matter. -/
theorem gap_in_block (m t r : Nat) (hr : r + 1 < 2 * m) :
    gap (2 * m) ((2 * m) * t + r) = ((1 + (r + t) % 2 : Nat) : Int) := by
  have hd : 0 < 2 * m := by omega
  have hr0 : r < 2 * m := by omega
  have hdiv : ((2 * m) * t + r) / (2 * m) = t := by
    simpa [Nat.add_comm, Nat.div_eq_of_lt hr0] using Nat.add_mul_div_left r t hd
  have hmod : ((2 * m) * t + r + 1) % (2 * m) = r + 1 := by
    rw [Nat.add_assoc, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hr]
  rw [gap_eq, hmod, if_neg (by omega), hdiv]
  simp [Nat.add_mod, Nat.mul_mod]

/-- The gap immediately before every positive block boundary is three. -/
theorem gap_at_boundary (d t : Nat) (hd : 0 < d) (ht : 1 ≤ t) :
    gap d (d * t - 1) = 3 := by
  have hdt : 1 ≤ d * t := by nlinarith
  rw [gap_eq, Nat.sub_add_cancel hdt]
  simp

/-- Exact window with the raw gap indices exposed, before introducing `a`. -/
theorem gap_window_raw (m k : Nat) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    gap (2 * m) (2 * k * (2 * m) - 2) = 2 ∧
    gap (2 * m) (2 * k * (2 * m) - 1) = 3 ∧
    ∀ j : Nat, 2 ≤ j → j ≤ 2 * m →
      gap (2 * m) (2 * k * (2 * m) + j - 2) = ((1 + j % 2 : Nat) : Int) := by
  have hd : 0 < 2 * m := by omega
  have ht : 1 ≤ 2 * k := by omega
  constructor
  · have hindex : 2 * k * (2 * m) - 2 =
        (2 * m) * (2 * k - 1) + (2 * m - 2) := by
      have hmul : (2 * m) * (2 * k - 1) = (2 * m) * (2 * k) - 2 * m := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hB : 2 * m ≤ 2 * k * (2 * m) := by nlinarith
      rw [hmul, Nat.mul_comm (2 * m) (2 * k)]
      omega
    rw [hindex, gap_in_block m (2 * k - 1) (2 * m - 2) (by omega)]
    have hparity : (2 * m - 2 + (2 * k - 1)) % 2 = 1 := by omega
    simp [hparity]
  constructor
  · simpa [Nat.mul_comm] using gap_at_boundary (2 * m) (2 * k) hd ht
  · intro j hj hjd
    have hindex : 2 * k * (2 * m) + j - 2 = (2 * m) * (2 * k) + (j - 2) := by
      rw [Nat.mul_comm (2 * k) (2 * m)]
      omega
    rw [hindex, gap_in_block m (2 * k) (j - 2) (by omega)]
    have hparity : (j - 2 + 2 * k) % 2 = j % 2 := by omega
    rw [hparity]

/-- The requested local word `[2,3,1,2,1,...]` for the shifted old half-gaps. -/
theorem gap_window (m k : Nat) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    let d := 2 * m
    let B := 2 * k * d
    let a := B - 3
    gap d (a + 1) = 2 ∧ gap d (a + 2) = 3 ∧
      ∀ j : Nat, 2 ≤ j → j ≤ d →
        gap d (a + j + 1) = ((1 + j % 2 : Nat) : Int) := by
  dsimp only
  have hB : 3 ≤ 2 * k * (2 * m) := by nlinarith
  obtain ⟨hfirst, hsecond, htail⟩ := gap_window_raw m k hm hk
  constructor
  · convert hfirst using 1
    congr 1
    omega
  constructor
  · convert hsecond using 1
    congr 1
    omega
  · intro j hj hjd
    convert htail j hj hjd using 1
    congr 1
    omega

/-- The first merged gap at an odd pivot, including its exact boundary case. -/
theorem first_merge (m q : Nat) (hm : 3 ≤ m) (hq : 2 * m + 1 < q)
    (hqOdd : Odd q) :
    gap (2 * m) (q - 2) + gap (2 * m) (q - 1) =
      if (q - 1) % (2 * m) = 0 then
        ((4 + ((q - 1) / (2 * m)) % 2 : Nat) : Int)
      else 3 := by
  have hodd : q % 2 = 1 := Nat.odd_iff.mp hqOdd
  have hqm : q % (2 * m) ≠ 0 := by
    intro hzero
    obtain ⟨t, heq⟩ := Nat.dvd_of_mod_eq_zero hzero
    have hzero2 : q % 2 = 0 := by
      rw [heq]
      simp [Nat.mul_mod]
    omega
  have h12 : q - 2 + 1 = q - 1 := by omega
  have h1 : q - 1 + 1 = q := by omega
  rw [gap_eq, gap_eq, h12, h1]
  by_cases h : (q - 1) % (2 * m) = 0
  · simp only [h, hqm, if_true, if_false]
    omega
  · have hndvd : ¬ (2 * m) ∣ q - 1 := by
      intro hdvd
      exact h (Nat.mod_eq_zero_of_dvd hdvd)
    have hdiv : (q - 1) / (2 * m) = (q - 2) / (2 * m) := by
      have hsucc := Nat.succ_div (a := q - 2) (b := 2 * m)
      rw [h12] at hsucc
      simpa [hndvd] using hsucc
    simp only [h, hqm, if_false, hdiv]
    omega

/-- Kernel-checked audit of the raw indices requested in the brief. -/
theorem sample_raw_gaps :
    (List.range' 10 7).map (gap 6) = [2, 3, 1, 2, 1, 2, 1] := by
  decide

/-- At an even raw index, the gap is determined by the quotient parity. -/
theorem gap_even (m N : Nat) (_hm : 3 ≤ m) (hN : Even N) :
    gap (2 * m) N = ((1 + (N / (2 * m)) % 2 : Nat) : Int) := by
  have hNmod : N % 2 = 0 := Nat.even_iff.mp hN
  have hnot : (N + 1) % (2 * m) ≠ 0 := by
    intro hzero
    obtain ⟨t, heq⟩ := Nat.dvd_of_mod_eq_zero hzero
    have hzero2 : (N + 1) % 2 = 0 := by
      rw [heq]
      simp [Nat.mul_mod]
    omega
  rw [gap_eq, if_neg hnot]
  simp [Nat.add_mod, hNmod]

/-- An even-index gap together with its preceding absolute difference is at least two. -/
theorem gap_even_add_abs_sub_prev_ge_two (m N : Nat) (hm : 3 ≤ m)
    (hNge : 2 ≤ N) (hN : Even N) :
    2 ≤ gap (2 * m) N + |gap (2 * m) N - gap (2 * m) (N - 1)| := by
  have hNmod : N % 2 = 0 := Nat.even_iff.mp hN
  have hpred : N - 1 + 1 = N := by omega
  have hcurrent := gap_even m N hm hN
  by_cases hboundary : N % (2 * m) = 0
  · have hprev : gap (2 * m) (N - 1) = 3 := by
      rw [gap_eq, hpred, if_pos hboundary]
    rw [hcurrent, hprev]
    rcases Nat.mod_two_eq_zero_or_one (N / (2 * m)) with hpar | hpar <;>
      norm_num [hpar]
  · have hndvd : ¬ (2 * m) ∣ N := by
      intro hdvd
      exact hboundary (Nat.mod_eq_zero_of_dvd hdvd)
    have hdiv : (N - 1) / (2 * m) = N / (2 * m) := by
      have hsucc := Nat.succ_div (a := N - 1) (b := 2 * m)
      rw [hpred] at hsucc
      simpa [hndvd] using hsucc.symm
    have hprev : gap (2 * m) (N - 1) =
        ((1 + (1 + N / (2 * m)) % 2 : Nat) : Int) := by
      rw [gap_eq, hpred, if_neg hboundary, hdiv]
      have hparity : (N - 1 + N / (2 * m)) % 2 =
          (1 + N / (2 * m)) % 2 := by omega
      rw [hparity]
    rw [hcurrent, hprev]
    rcases Nat.mod_two_eq_zero_or_one (N / (2 * m)) with hpar | hpar <;>
      norm_num [Nat.add_mod, hpar]

/-- The second gap before a positive boundary; `t = 1` is included. -/
theorem gap_two_before_boundary (m t : Nat) (hm : 3 ≤ m) (ht : 1 ≤ t) :
    gap (2 * m) ((2 * m) * t - 2) = 2 - ((t % 2 : Nat) : Int) := by
  have hB : 2 * m ≤ (2 * m) * t := by nlinarith
  have hmul : (2 * m) * (t - 1) = (2 * m) * t - 2 * m := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hindex : (2 * m) * t - 2 = (2 * m) * (t - 1) + (2 * m - 2) := by
    rw [hmul]
    omega
  rw [hindex, gap_in_block m (t - 1) (2 * m - 2) (by omega)]
  omega

/-- The third gap before a positive boundary; `t = 1` is included. -/
theorem gap_three_before_boundary (m t : Nat) (hm : 3 ≤ m) (ht : 1 ≤ t) :
    gap (2 * m) ((2 * m) * t - 3) = ((1 + t % 2 : Nat) : Int) := by
  have hB : 2 * m ≤ (2 * m) * t := by nlinarith
  have hmul : (2 * m) * (t - 1) = (2 * m) * t - 2 * m := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hindex : (2 * m) * t - 3 = (2 * m) * (t - 1) + (2 * m - 3) := by
    rw [hmul]
    omega
  rw [hindex, gap_in_block m (t - 1) (2 * m - 3) (by omega)]
  omega

/-- The two gaps preceding a boundary, as one conjunction for direct use. -/
theorem gap_before_boundary_pair (m t : Nat) (hm : 3 ≤ m) (ht : 1 ≤ t) :
    let d := 2 * m
    gap d (d * t - 2) = 2 - ((t % 2 : Nat) : Int) ∧
      gap d (d * t - 3) = ((1 + t % 2 : Nat) : Int) :=
  ⟨gap_two_before_boundary m t hm ht, gap_three_before_boundary m t hm ht⟩

/-- The two gaps preceding a boundary differ in absolute value by exactly one. -/
theorem gap_before_boundary_abs_sub (m t : Nat) (hm : 3 ≤ m) (ht : 1 ≤ t) :
    |gap (2 * m) ((2 * m) * t - 2) - gap (2 * m) ((2 * m) * t - 3)| = 1 := by
  rw [gap_two_before_boundary m t hm ht, gap_three_before_boundary m t hm ht]
  rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar <;> norm_num [hpar]

#print axioms gap_formula
#print axioms gap_window
#print axioms first_merge
#print axioms sample_raw_gaps
#print axioms gap_even
#print axioms gap_even_add_abs_sub_prev_ge_two
#print axioms gap_two_before_boundary
#print axioms gap_three_before_boundary
#print axioms gap_before_boundary_pair
#print axioms gap_before_boundary_abs_sub

end LuckyTwoGap

namespace LuckyThirdPivotSource
open LuckyPairPulse LuckyThirdPivot LuckyTwoGap

def oldInput (d i : ℕ) : ℤ :=
  if i = 0 then 2 else if i = 2 then 5 else 2 * (survivor d i : ℤ) + 1

def halfGap (d i : ℕ) : ℤ :=
  if i = 0 then 1 else if i = 1 then 2 else gap d (i + 1)

lemma survivor_mono (d : ℕ) : Monotone (survivor d) := by
  intro i j hij
  dsimp only [survivor]
  have hdiv := Nat.div_le_div_right hij (c := d)
  have hsum : i + i / d ≤ j + j / d := by omega
  have hhalf := Nat.div_le_div_right hsum (c := 2)
  omega

lemma gap_nonnegative (d i : ℕ) : 0 ≤ gap d i := by
  unfold gap
  have hmono := survivor_mono d (show i ≤ i + 1 by omega)
  exact sub_nonneg.mpr (by exact_mod_cast hmono)

lemma halfGap_nonnegative (d i : ℕ) : 0 ≤ halfGap d i := by
  unfold halfGap
  split_ifs <;> try norm_num
  exact gap_nonnegative _ _

lemma halfGap_eq (d i : ℕ) (hi : 2 ≤ i) : halfGap d i = gap d (i + 1) := by
  simp [halfGap, show i ≠ 0 by omega, show i ≠ 1 by omega]

lemma oldInput_normalized (d : ℕ) (hd : 6 ≤ d) (i : ℕ) :
    G (oldInput d) 1 (i + 1) = 2 * halfGap d i := by
  by_cases hi0 : i = 0
  · subst i
    norm_num [G, oldInput, halfGap, survivor, Nat.div_eq_of_lt (by omega : 1 < d)]
  by_cases hi1 : i = 1
  · subst i
    norm_num [G, oldInput, halfGap, survivor, Nat.div_eq_of_lt (by omega : 3 < d)]
  have hi : 2 ≤ i := by omega
  have hdifference : oldInput d (i + 2) - oldInput d (i + 1) = 2 * halfGap d i := by
    simp only [oldInput, show i + 2 ≠ 0 by omega, show i + 2 ≠ 2 by omega,
      show i + 1 ≠ 0 by omega, show i + 1 ≠ 2 by omega, if_false, halfGap_eq d i hi, gap]
    ring
  change |oldInput d (i + 1 + 1) - oldInput d (i + 1)| = _
  rw [show i + 1 + 1 = i + 2 by omega, hdifference]
  exact abs_of_nonneg (mul_nonneg (by norm_num) (halfGap_nonnegative _ _))

lemma oldInput_mono_large (d a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) :
    oldInput d a ≤ oldInput d b := by
  have hb : 3 ≤ b := by omega
  simp only [oldInput, show a ≠ 0 by omega, show a ≠ 2 by omega,
    show b ≠ 0 by omega, show b ≠ 2 by omega, if_false]
  have hmono : (survivor d a : ℤ) ≤ survivor d b := by exact_mod_cast survivor_mono d hab
  omega

lemma mass_nonnegative (g : ℕ → ℤ) (n : ℕ) (h : ∀ i, 0 ≤ g i) :
    0 ≤ mass g n := by
  apply Finset.sum_nonneg
  intro t _
  cases t with
  | zero => exact h _
  | succ t => exact G_nonneg_of_pos g _ _ (by omega)

lemma first_two_le_mass (g : ℕ → ℤ) (n : ℕ) (hn : 2 ≤ n) :
    g (n - 1) + G g 1 (n - 2) ≤ mass g n := by
  have e1 := mass_split g (n - 1)
  have e2 := mass_split (G g 1) (n - 2)
  rw [show n - 1 + 1 = n by omega] at e1
  rw [show n - 2 + 1 = n - 1 by omega] at e2
  rw [e1, e2]
  have hz := mass_nonnegative (G (G g 1) 1) (n - 2)
    (by intro i; exact G_nonneg_of_pos _ _ _ (by omega))
  omega

lemma G_eq_gilbreath (x : ℕ → ℤ) (t i : ℕ) :
    G x t i = LuckyFirstChange.gilbreath x t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp only [G, LuckyFirstChange.gilbreath, ih]

/-- The maximal first merge has two explicitly located higher-row witnesses.
Their positions lie in the unchanged old prefix. -/
theorem five_merge_budget (m k : ℕ) (hm : 3 ≤ m) (hk : 1 ≤ k) :
    4 ≤ mass (halfGap (2 * m)) ((2 * k + 1) * (2 * m) - 2) := by
  let a := 2 * k * (2 * m) - 3
  let n := (2 * k + 1) * (2 * m) - 2
  have hB : 12 ≤ 2 * k * (2 * m) := by
    have h := Nat.mul_le_mul (show 2 ≤ 2 * k by omega) (show 6 ≤ 2 * m by omega)
    norm_num at h
    exact h
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hp : (2 * k + 1) * (2 * m) = 2 * k * (2 * m) + 2 * m := by ring
  have hen : a + 2 * m = n - 1 := by dsimp [a, n]; rw [hp]; omega
  have hn : 2 * m < n := by dsimp [n]; rw [hp]; omega
  obtain ⟨h0, h1, ht⟩ := gap_window m k hm hk
  change gap (2 * m) (a + 1) = 2 at h0
  change gap (2 * m) (a + 2) = 3 at h1
  have hzero : halfGap (2 * m) a = 2 := by rw [halfGap_eq _ _ ha]; exact h0
  have hone : halfGap (2 * m) (a + 1) = 3 := by
    rw [halfGap_eq _ _ (by omega), show a + 1 + 1 = a + 2 by omega]
    exact h1
  have htail : ∀ j, 2 ≤ j → j ≤ 2 * m →
      halfGap (2 * m) (a + j) = 1 + (j % 2 : ℕ) := by
    intro j hj hjm
    rw [halfGap_eq _ _ (by omega)]
    simpa only [Nat.cast_add, Nat.cast_one] using ht j hj hjm
  have hlast : halfGap (2 * m) (n - 1) = 1 := by
    have h := htail (2 * m) (by omega) (by omega)
    simpa only [hen, Nat.mul_mod_right, Nat.cast_zero, add_zero] using h
  have hprev : halfGap (2 * m) (n - 2) = 2 := by
    have h := htail (2 * m - 1) (by omega) (by omega)
    have hind : a + (2 * m - 1) = n - 2 := by omega
    simpa only [hind, show (2 * m - 1) % 2 = 1 by omega, Nat.cast_one,
      one_add_one_eq_two] using h
  have hdiff : G (halfGap (2 * m)) 1 (n - 2) = 1 := by
    simp only [G]
    rw [show n - 2 + 1 = n - 1 by omega, hlast, hprev]
    norm_num
  exact alternating_window_budget (halfGap (2 * m)) m a n hm hen hn
    hlast hdiff hzero hone htail

lemma source_first_change (m q : ℕ) (hm : 3 ≤ m) (hq : 2 * m + 1 < q)
    (hbudget : halfGap (2 * m) (q - 3) + halfGap (2 * m) (q - 2) ≤
      1 + mass (halfGap (2 * m)) (q - 3)) :
    LuckyFirstChange.H2At
      (LuckyFirstChange.sieveStep (q - 1) (oldInput (2 * m))) (q - 3) := by
  have hl := oldInput_mono_large (2 * m) (q - 1 - 1) (q - 1) (by omega) (by omega)
  have hr := oldInput_mono_large (2 * m) (q - 1) (q - 1 + 1) (by omega) (by omega)
  have hn : q - 3 = q - 1 - 2 := by omega
  rw [hn]
  apply (LuckyFirstChange.H2_first_change_iff (q - 1) (oldInput (2 * m))
    (by omega) hl hr).2
  have h := (normalized_first_change (oldInput (2 * m)) (halfGap (2 * m))
    (oldInput_normalized (2 * m) (by omega)) (q - 3)).2
      (by simpa only [show q - 3 + 1 = q - 2 by omega] using hbudget)
  simp_rw [G_eq_gilbreath] at h
  simpa only [hn, show q - 1 - 2 + 1 = q - 1 - 1 by omega,
    show q - 1 - 2 + 2 = q - 1 by omega, LuckyFirstChange.rightSum] using h

theorem normalized_budget_all_third_pivots (m q : ℕ) (hm : 3 ≤ m)
    (hq : 2 * m + 1 < q) (hodd : Odd q) :
    halfGap (2 * m) (q - 3) + halfGap (2 * m) (q - 2) ≤
      1 + mass (halfGap (2 * m)) (q - 3) := by
  have hodd' : q % 2 = 1 := Nat.odd_iff.mp hodd
  let n := q - 3
  have hn : 6 ≤ n := by dsimp [n]; omega
  have hneven : Even n := Nat.even_iff.mpr (by dsimp [n]; omega)
  rw [show q - 2 = n + 1 by dsimp [n]; omega]
  change halfGap (2 * m) n + halfGap (2 * m) (n + 1) ≤
    1 + mass (halfGap (2 * m)) n
  have hsum : halfGap (2 * m) n + halfGap (2 * m) (n + 1) =
      if (q - 1) % (2 * m) = 0 then ((4 + ((q - 1) / (2 * m)) % 2 : ℕ) : ℤ)
      else 3 := by
    rw [halfGap_eq _ _ (by omega), halfGap_eq _ _ (by omega)]
    simpa only [show n + 1 = q - 2 by dsimp [n]; omega,
      show q - 2 + 1 = q - 1 by omega] using first_merge m q hm hq hodd
  have hlast_eq : halfGap (2 * m) (n - 1) = gap (2 * m) n := by
    rw [halfGap_eq _ _ (by omega), show n - 1 + 1 = n by omega]
  have hdiff_eq : G (halfGap (2 * m)) 1 (n - 2) =
      |gap (2 * m) n - gap (2 * m) (n - 1)| := by
    simp only [G]
    rw [show n - 2 + 1 = n - 1 by omega, hlast_eq,
      halfGap_eq _ _ (by omega), show n - 2 + 1 = n - 1 by omega]
  have hfirst := first_two_le_mass (halfGap (2 * m)) n (by omega)
  rw [hlast_eq, hdiff_eq] at hfirst
  have hsmall : 2 ≤ mass (halfGap (2 * m)) n :=
    (gap_even_add_abs_sub_prev_ge_two m n hm (by omega) hneven).trans hfirst
  by_cases hboundary : (q - 1) % (2 * m) = 0
  · generalize htdef : (q - 1) / (2 * m) = t at *
    have hprod : (2 * m) * t = q - 1 := by
      have h := Nat.mod_add_div (q - 1) (2 * m)
      rw [htdef] at h
      simpa only [hboundary, zero_add] using h
    have ht : 2 ≤ t := by
      by_contra h
      have hc : t = 0 ∨ t = 1 := by omega
      rcases hc with he | he
      · rw [he, Nat.mul_zero] at hprod
        omega
      · rw [he, Nat.mul_one] at hprod
        omega
    have hnindex : n = (2 * m) * t - 2 := by dsimp [n]; rw [hprod]; omega
    have hnprev : n - 1 = (2 * m) * t - 3 := by rw [hnindex]; omega
    rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
    · have hlast : gap (2 * m) n = 2 := by
        rw [hnindex, gap_two_before_boundary m t hm (by omega), hpar]
        norm_num
      have hdiff : |gap (2 * m) n - gap (2 * m) (n - 1)| = 1 := by
        rw [hnprev, hnindex]
        exact gap_before_boundary_abs_sub m t hm (by omega)
      rw [hdiff, hlast] at hfirst
      rw [hsum, if_pos hboundary]
      change ((4 + t % 2 : ℕ) : ℤ) ≤ _
      rw [hpar]
      norm_num only [Nat.add_zero, Nat.cast_ofNat]
      omega
    · have htdecomp : t = 2 * (t / 2) + 1 := by omega
      have hk : 1 ≤ t / 2 := by omega
      have hnodd : n = (2 * (t / 2) + 1) * (2 * m) - 2 := by
        rw [hnindex, ← htdecomp, Nat.mul_comm]
      have hlarge := five_merge_budget m (t / 2) hm hk
      rw [← hnodd] at hlarge
      rw [hsum, if_pos hboundary]
      change ((4 + t % 2 : ℕ) : ℤ) ≤ _
      rw [hpar]
      norm_num only [Nat.cast_add, Nat.cast_ofNat]
      omega
  · rw [hsum, if_neg hboundary]
    omega

/-- For any odd second pivot at least seven and any larger odd third pivot,
H2 holds at the first newly changed gap. This is not a statement about later
gaps or about arbitrary numbers of sieve stages. -/
theorem first_changed_H2_all_third_pivots (m q : ℕ) (hm : 3 ≤ m)
    (hq : 2 * m + 1 < q) (hodd : Odd q) :
    LuckyFirstChange.H2At
      (LuckyFirstChange.sieveStep (q - 1) (oldInput (2 * m))) (q - 3) :=
  source_first_change m q hm hq (normalized_budget_all_third_pivots m q hm hq hodd)

#print axioms oldInput_normalized
#print axioms first_two_le_mass
#print axioms five_merge_budget
#print axioms source_first_change
#print axioms normalized_budget_all_third_pivots
#print axioms first_changed_H2_all_third_pivots

end LuckyThirdPivotSource

namespace LuckyThirdPivotPrefix
open LuckyPairPulse LuckyThirdPivot LuckyTwoGap LuckyThirdPivotSource

lemma gap_positive (d i : ℕ) : 1 ≤ gap d i := by
  rw [gap_eq]
  split_ifs <;> omega

lemma halfGap_positive (d i : ℕ) : 1 ≤ halfGap d i := by
  unfold halfGap
  split_ifs <;> try norm_num
  exact gap_positive _ _

lemma last_le_mass (g : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) :
    g (n - 1) ≤ mass g n := by
  have h := mass_split g (n - 1)
  rw [show n - 1 + 1 = n by omega] at h
  rw [h]
  have hz := mass_nonnegative (G g 1) (n - 1)
    (by intro i; exact G_nonneg_of_pos _ _ _ (by omega))
  omega

/-- The two-stage bound is included only to state the unchanged-prefix
corollary; global two-stage head correctness was already known in the archive. -/
theorem two_stage_normalized_H2 (m i : ℕ) (hm : 3 ≤ m) :
    halfGap (2 * m) i ≤ 1 + mass (halfGap (2 * m)) i := by
  by_cases hi : i < 4
  · interval_cases i <;>
      norm_num [halfGap, gap, survivor, mass, G, Finset.sum_range_succ,
        Nat.div_eq_of_lt (show 1 < 2 * m by omega),
        Nat.div_eq_of_lt (show 2 < 2 * m by omega),
        Nat.div_eq_of_lt (show 3 < 2 * m by omega),
        Nat.div_eq_of_lt (show 4 < 2 * m by omega),
        Nat.div_eq_of_lt (show 5 < 2 * m by omega)]
  have hi4 : 4 ≤ i := by omega
  have hlast := last_le_mass (halfGap (2 * m)) i (by omega)
  have hsmall : 1 ≤ mass (halfGap (2 * m)) i :=
    (halfGap_positive _ _).trans hlast
  rw [halfGap_eq _ _ (by omega), gap_eq]
  by_cases hboundary : (i + 2) % (2 * m) = 0
  · have heven : Even i := by
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hboundary
      have hmod : (i + 2) % 2 = 0 := by rw [ht]; simp [Nat.mul_mod]
      exact Nat.even_iff.mpr (by omega)
    have hfirst := first_two_le_mass (halfGap (2 * m)) i (by omega)
    have hlast_eq : halfGap (2 * m) (i - 1) = gap (2 * m) i := by
      rw [halfGap_eq _ _ (by omega), show i - 1 + 1 = i by omega]
    have hdiff_eq : G (halfGap (2 * m)) 1 (i - 2) =
        |gap (2 * m) i - gap (2 * m) (i - 1)| := by
      simp only [G]
      rw [show i - 2 + 1 = i - 1 by omega, hlast_eq,
        halfGap_eq _ _ (by omega), show i - 2 + 1 = i - 1 by omega]
    rw [hlast_eq, hdiff_eq] at hfirst
    have hb := (gap_even_add_abs_sub_prev_ge_two m i hm (by omega) heven).trans hfirst
    rw [show i + 1 + 1 = i + 2 by omega, if_pos hboundary]
    omega
  · rw [show i + 1 + 1 = i + 2 by omega, if_neg hboundary]
    omega

theorem two_stage_H2 (m i : ℕ) (hm : 3 ≤ m) :
    LuckyFirstChange.H2At (oldInput (2 * m)) i := by
  have h := two_stage_normalized_H2 m i hm
  have hb := normalized_budget (oldInput (2 * m)) (halfGap (2 * m))
    (oldInput_normalized (2 * m) (by omega)) i
  have hg := oldInput_normalized (2 * m) (show 6 ≤ 2 * m by omega) i
  unfold LuckyFirstChange.H2At LuckyFirstChange.rightSum
  simp_rw [← G_eq_gilbreath]
  rw [hg, hb]
  omega

/-- H2 is preserved through the first changed gap, for every odd third pivot.
The bound on i is explicit and grows with the freely chosen pivot q. -/
theorem H2_through_first_change (m q i : ℕ) (hm : 3 ≤ m)
    (hq : 2 * m + 1 < q) (hodd : Odd q) (hi : i ≤ q - 3) :
    LuckyFirstChange.H2At
      (LuckyFirstChange.sieveStep (q - 1) (oldInput (2 * m))) i := by
  by_cases heq : i = q - 3
  · rw [heq]
    exact first_changed_H2_all_third_pivots m q hm hq hodd
  · apply (LuckyFirstChange.H2_before_first_change (q - 1)
      (oldInput (2 * m)) i (by omega)).2
    exact two_stage_H2 m i hm

def oddBase (i : ℕ) : ℤ := 2 * (i : ℤ) + 1

def modify (x : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 0 then 2 else if i = 2 then 5 else x i

def threeStageInput (d e : ℕ) : ℕ → ℤ :=
  modify (LuckyFirstChange.sieveStep e
    (LuckyFirstChange.sieveStep d (LuckyFirstChange.sieveStep 2 oddBase)))

lemma oldInput_exact_stages (d : ℕ) :
    oldInput d = modify (LuckyFirstChange.sieveStep d (LuckyFirstChange.sieveStep 2 oddBase)) := by
  funext i
  simp [oldInput, modify, LuckyFirstChange.sieveStep, oddBase, survivor, Nat.cast_add]

lemma modification_commutes (d : ℕ) (hd : 3 ≤ d) (x : ℕ → ℤ) :
    LuckyFirstChange.sieveStep d (modify x) = modify (LuckyFirstChange.sieveStep d x) := by
  funext i
  by_cases h0 : i = 0
  · subst i
    simp [LuckyFirstChange.sieveStep, modify]
  by_cases h1 : i = 1
  · subst i
    simp [LuckyFirstChange.sieveStep, modify, Nat.div_eq_of_lt (show 1 < d by omega)]
  by_cases h2 : i = 2
  · subst i
    simp [LuckyFirstChange.sieveStep, modify, Nat.div_eq_of_lt (show 2 < d by omega)]
  have hi : 3 ≤ i := by omega
  have hmap : 3 ≤ i + i / d := hi.trans (Nat.le_add_right _ _)
  simp [LuckyFirstChange.sieveStep, modify, h0, h2,
    show i + i / d ≠ 2 by omega]

/-- Directly in the original repeated positional-deletion presentation,
with the source modifications applied after the three stages. -/
theorem H2_original_three_stage_prefix (m q i : ℕ) (hm : 3 ≤ m)
    (hq : 2 * m + 1 < q) (hodd : Odd q) (hi : i ≤ q - 3) :
    LuckyFirstChange.H2At (threeStageInput (2 * m) (q - 1)) i := by
  have h := H2_through_first_change m q i hm hq hodd hi
  rw [oldInput_exact_stages, modification_commutes (q - 1) (by omega)] at h
  exact h

#print axioms two_stage_normalized_H2
#print axioms H2_through_first_change
#print axioms oldInput_exact_stages
#print axioms modification_commutes
#print axioms H2_original_three_stage_prefix

end LuckyThirdPivotPrefix
