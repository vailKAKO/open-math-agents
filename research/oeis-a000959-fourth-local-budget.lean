import Mathlib

/-! An unbounded current-survivor counterfamily to a local fourth-stage H2
budget: the last thirteen gaps do not pay for every merge in
[3,9,13,15+22464*t]. The exact source gap is ten and that partial edge sum is
six. Full H2 still holds at the base witness. This standalone artifact
includes the checked three-stage theorem and exact positional-deletion
bridges; it does not refute full H2 or the genuine lucky diagonal. -/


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

-- Source component: gap_word/LaterGapWord.lean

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

/-- The merged pair at an even endpoint, with its exact boundary value. -/
theorem first_merge_even (m R : Nat) (hm : 3 ≤ m) (hR : 2 * m + 1 < R)
    (hREven : Even R) :
    gap (2 * m) (R - 2) + gap (2 * m) (R - 1) =
      if R % (2 * m) = 0 then 5 - (((R / (2 * m)) % 2 : Nat) : Int)
      else 3 := by
  have heven : R % 2 = 0 := Nat.even_iff.mp hREven
  have h12 : R - 2 + 1 = R - 1 := by omega
  have h1 : R - 1 + 1 = R := by omega
  have hprev : (R - 1) % (2 * m) ≠ 0 := by
    intro hzero
    obtain ⟨t, heq⟩ := Nat.dvd_of_mod_eq_zero hzero
    have hzero2 : (R - 1) % 2 = 0 := by
      rw [heq]
      simp [Nat.mul_mod]
    omega
  have hndvd : ¬ (2 * m) ∣ R - 1 := by
    intro hdvd
    exact hprev (Nat.mod_eq_zero_of_dvd hdvd)
  have hdiv : (R - 1) / (2 * m) = (R - 2) / (2 * m) := by
    have hsucc := Nat.succ_div (a := R - 2) (b := 2 * m)
    rw [h12] at hsucc
    simpa [hndvd] using hsucc
  rw [gap_eq, gap_eq, h12, h1, if_neg hprev]
  by_cases hboundary : R % (2 * m) = 0
  · have hdvd : (2 * m) ∣ R := Nat.dvd_of_mod_eq_zero hboundary
    have hsucc := Nat.succ_div (a := R - 1) (b := 2 * m)
    rw [h1] at hsucc
    simp only [hdvd, if_true, hdiv] at hsucc
    simp only [hboundary, if_true]
    omega
  · simp only [hboundary, if_false, hdiv]
    omega

/-- The fourth raw gap before a positive boundary. -/
theorem gap_four_before_boundary (m t : Nat) (hm : 3 ≤ m) (ht : 1 ≤ t) :
    gap (2 * m) ((2 * m) * t - 4) = 2 - ((t % 2 : Nat) : Int) := by
  have hB : 2 * m ≤ (2 * m) * t := by nlinarith
  have hmul : (2 * m) * (t - 1) = (2 * m) * t - 2 * m := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hindex : (2 * m) * t - 4 = (2 * m) * (t - 1) + (2 * m - 4) := by
    rw [hmul]
    omega
  rw [hindex, gap_in_block m (t - 1) (2 * m - 4) (by omega)]
  omega

/-- A noninitial exact multiple has quotient at least two. -/
theorem boundary_quotient_ge_two (d n : Nat) (hdn : d < n)
    (hmod : n % d = 0) : 2 ≤ n / d := by
  have hdecomp := Nat.mod_add_div n d
  rw [hmod, Nat.zero_add] at hdecomp
  by_contra h
  have hsmall : n / d ≤ 1 := by omega
  have hmul := Nat.mul_le_mul_left d hsmall
  nlinarith

/-- The RIGHT word, starting two raw positions before an even-numbered boundary. -/
theorem right_raw_window (m b : Nat) (hm : 3 ≤ m) (hb : 1 ≤ b)
    (heven : Even b) :
    let d := 2 * m
    let A := d * b - 2
    gap d A = 2 ∧ gap d (A + 1) = 3 ∧
      ∀ j : Nat, 2 ≤ j → j ≤ d →
        gap d (A + j) = ((1 + j % 2 : Nat) : Int) := by
  dsimp only
  have hpar : b % 2 = 0 := Nat.even_iff.mp heven
  have hB : 2 * m ≤ (2 * m) * b := by nlinarith
  constructor
  · simpa [hpar] using gap_two_before_boundary m b hm hb
  constructor
  · have hindex : (2 * m) * b - 2 + 1 = (2 * m) * b - 1 := by omega
    rw [hindex]
    exact gap_at_boundary (2 * m) b (by omega) hb
  · intro j hj hjd
    have hindex : (2 * m) * b - 2 + j = (2 * m) * b + (j - 2) := by omega
    rw [hindex, gap_in_block m b (j - 2) (by omega)]
    have hparity : (j - 2 + b) % 2 = j % 2 := by omega
    rw [hparity]

/-- The LEFT word, starting three raw positions before an odd-numbered boundary. -/
theorem left_raw_window (m b : Nat) (hm : 3 ≤ m) (hb : 1 ≤ b)
    (hodd : Odd b) :
    let d := 2 * m
    let A := d * b - 3
    gap d A = 2 ∧ gap d (A + 1) = 1 ∧ gap d (A + 2) = 3 ∧
      ∀ j : Nat, 3 ≤ j → j ≤ d →
        gap d (A + j) = ((1 + j % 2 : Nat) : Int) := by
  dsimp only
  have hpar : b % 2 = 1 := Nat.odd_iff.mp hodd
  have hB : 2 * m ≤ (2 * m) * b := by nlinarith
  constructor
  · simpa [hpar] using gap_three_before_boundary m b hm hb
  constructor
  · have hindex : (2 * m) * b - 3 + 1 = (2 * m) * b - 2 := by omega
    rw [hindex]
    simpa [hpar] using gap_two_before_boundary m b hm hb
  constructor
  · have hindex : (2 * m) * b - 3 + 2 = (2 * m) * b - 1 := by omega
    rw [hindex]
    exact gap_at_boundary (2 * m) b (by omega) hb
  · intro j hj hjd
    have hindex : (2 * m) * b - 3 + j = (2 * m) * b + (j - 3) := by omega
    rw [hindex, gap_in_block m b (j - 3) (by omega)]
    have hparity : (j - 3 + b) % 2 = j % 2 := by omega
    rw [hparity]

/-- Complete raw-endpoint classification, including both orientations of the high window. -/
theorem high_merge_classification (m R : Nat) (hm : 3 ≤ m) (hR : 2 * m + 1 < R) :
    let d := 2 * m
    let S := gap d (R - 2) + gap d (R - 1)
    let A := R - d - 3
    S ≤ 5 ∧
      (S ≤ 3 ∨
        (S = 4 ∧ gap d (R - 3) = 2 ∧ gap d (R - 4) = 1) ∨
        (S = 5 ∧
          ((gap d A = 2 ∧ gap d (A + 1) = 3 ∧
              ∀ j : Nat, 2 ≤ j → j ≤ d →
                gap d (A + j) = ((1 + j % 2 : Nat) : Int)) ∨
            (gap d A = 2 ∧ gap d (A + 1) = 1 ∧ gap d (A + 2) = 3 ∧
              ∀ j : Nat, 3 ≤ j → j ≤ d →
                gap d (A + j) = ((1 + j % 2 : Nat) : Int))))) := by
  dsimp only
  rcases Nat.mod_two_eq_zero_or_one R with hREven | hROdd
  · have hmerge := first_merge_even m R hm hR (Nat.even_iff.mpr hREven)
    by_cases hboundary : R % (2 * m) = 0
    · rw [if_pos hboundary] at hmerge
      let t := R / (2 * m)
      change _ = 5 - ((t % 2 : Nat) : Int) at hmerge
      have hdecomp : (2 * m) * t = R := by
        have h := Nat.mod_add_div R (2 * m)
        simpa only [hboundary, Nat.zero_add] using h
      have ht2 : 2 ≤ t := boundary_quotient_ge_two (2 * m) R (by omega) hboundary
      have ht : 1 ≤ t := by omega
      rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
      · have hfive : gap (2 * m) (R - 2) + gap (2 * m) (R - 1) = 5 := by
          simpa [hpar] using hmerge
        refine ⟨by omega, Or.inr (Or.inr ⟨hfive, Or.inr ?_⟩)⟩
        have hblock : Odd (t - 1) := Nat.odd_iff.mpr (by omega)
        have hwindow := left_raw_window m (t - 1) hm (by omega) hblock
        have hA : R - 2 * m - 3 = (2 * m) * (t - 1) - 3 := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, hdecomp]
        rw [hA]
        exact hwindow
      · have hfour : gap (2 * m) (R - 2) + gap (2 * m) (R - 1) = 4 := by
          simpa [hpar] using hmerge
        refine ⟨by omega, Or.inr (Or.inl ⟨hfour, ?_, ?_⟩)⟩
        · simpa [hdecomp, hpar] using gap_three_before_boundary m t hm ht
        · simpa [hdecomp, hpar] using gap_four_before_boundary m t hm ht
    · rw [if_neg hboundary] at hmerge
      exact ⟨by omega, Or.inl (by omega)⟩
  · have hmerge := first_merge m R hm hR (Nat.odd_iff.mpr hROdd)
    by_cases hboundary : (R - 1) % (2 * m) = 0
    · rw [if_pos hboundary] at hmerge
      let t := (R - 1) / (2 * m)
      change _ = ((4 + t % 2 : Nat) : Int) at hmerge
      have hdecomp : (2 * m) * t = R - 1 := by
        have h := Nat.mod_add_div (R - 1) (2 * m)
        simpa only [hboundary, Nat.zero_add] using h
      have ht2 : 2 ≤ t :=
        boundary_quotient_ge_two (2 * m) (R - 1) (by omega) hboundary
      have ht : 1 ≤ t := by omega
      rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
      · have hfour : gap (2 * m) (R - 2) + gap (2 * m) (R - 1) = 4 := by
          simpa [hpar] using hmerge
        refine ⟨by omega, Or.inr (Or.inl ⟨hfour, ?_, ?_⟩)⟩
        · have hindex : (2 * m) * t - 2 = R - 3 := by rw [hdecomp]; omega
          simpa [hindex, hpar] using gap_two_before_boundary m t hm ht
        · have hindex : (2 * m) * t - 3 = R - 4 := by rw [hdecomp]; omega
          simpa [hindex, hpar] using gap_three_before_boundary m t hm ht
      · have hfive : gap (2 * m) (R - 2) + gap (2 * m) (R - 1) = 5 := by
          simpa [hpar] using hmerge
        refine ⟨by omega, Or.inr (Or.inr ⟨hfive, Or.inl ?_⟩)⟩
        have hblock : Even (t - 1) := Nat.even_iff.mpr (by omega)
        have hwindow := right_raw_window m (t - 1) hm (by omega) hblock
        have hA : R - 2 * m - 3 = (2 * m) * (t - 1) - 2 := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one, hdecomp]
          omega
        rw [hA]
        exact hwindow
    · rw [if_neg hboundary] at hmerge
      exact ⟨by omega, Or.inl (by omega)⟩

/-- A high merged pair cannot occur before the second sieve block. -/
theorem high_merge_endpoint_ge_two_mul (m R : Nat) (hm : 3 ≤ m)
    (hR : 2 * m + 1 < R)
    (hhigh : 3 < gap (2 * m) (R - 2) + gap (2 * m) (R - 1)) :
    2 * (2 * m) ≤ R := by
  rcases Nat.mod_two_eq_zero_or_one R with hREven | hROdd
  · have hmerge := first_merge_even m R hm hR (Nat.even_iff.mpr hREven)
    have hboundary : R % (2 * m) = 0 := by
      by_contra h
      rw [if_neg h] at hmerge
      omega
    have ht := boundary_quotient_ge_two (2 * m) R (by omega) hboundary
    have hdecomp := Nat.mod_add_div R (2 * m)
    rw [hboundary, Nat.zero_add] at hdecomp
    have hmul := Nat.mul_le_mul_left (2 * m) ht
    rw [hdecomp] at hmul
    omega
  · have hmerge := first_merge m R hm hR (Nat.odd_iff.mpr hROdd)
    have hboundary : (R - 1) % (2 * m) = 0 := by
      by_contra h
      rw [if_neg h] at hmerge
      omega
    have ht := boundary_quotient_ge_two (2 * m) (R - 1) (by omega) hboundary
    have hdecomp := Nat.mod_add_div (R - 1) (2 * m)
    rw [hboundary, Nat.zero_add] at hdecomp
    have hmul := Nat.mul_le_mul_left (2 * m) ht
    rw [hdecomp] at hmul
    omega

/-- Exact alignment and lower bounds of the raw and shifted-normalized windows. -/
theorem high_merge_window_indices (m R : Nat) (hm : 3 ≤ m)
    (hR : 2 * m + 1 < R)
    (hhigh : 3 < gap (2 * m) (R - 2) + gap (2 * m) (R - 1)) :
    let d := 2 * m
    let r := R - 3
    let A := R - d - 3
    3 ≤ A ∧ A + d = r ∧ 2 ≤ r - d - 1 ∧ (r - d - 1) + 1 = A := by
  have hbound := high_merge_endpoint_ge_two_mul m R hm hR hhigh
  dsimp only
  omega

/-- Every raw gap is at least one, even without restrictions on the divisor. -/
theorem gap_ge_one (d i : Nat) : 1 ≤ gap d i := by
  rw [gap_eq]
  split_ifs <;> omega

theorem gap_pos (d i : Nat) : 0 < gap d i := by
  have h := gap_ge_one d i
  omega

/-- Two adjacent raw gaps have sum at least three for every divisor. -/
theorem adjacent_gap_sum_ge_three (d i : Nat) : 3 ≤ gap d i + gap d (i + 1) := by
  have hfirst := gap_ge_one d i
  have hsecond := gap_ge_one d (i + 1)
  by_cases hboundary : (i + 1) % d = 0
  · have hgap : gap d i = 3 := by rw [gap_eq, if_pos hboundary]
    omega
  by_cases hnext : (i + 1 + 1) % d = 0
  · have hgap : gap d (i + 1) = 3 := by rw [gap_eq, if_pos hnext]
    omega
  have hndvd : ¬ d ∣ i + 1 := by
    intro hdvd
    exact hboundary (Nat.mod_eq_zero_of_dvd hdvd)
  have hdiv : (i + 1) / d = i / d := by
    simpa [hndvd] using (Nat.succ_div (a := i) (b := d))
  rw [gap_eq, gap_eq, if_neg hboundary, if_neg hnext, hdiv]
  omega

/-- Kernel-checked LEFT orientation at `d=6`, `R=12`, `A=3`. -/
theorem sample_left_raw_gaps :
    (List.range' 3 7).map (gap 6) = [2, 1, 3, 2, 1, 2, 1] := by
  decide

#print axioms first_merge_even
#print axioms right_raw_window
#print axioms left_raw_window
#print axioms high_merge_classification
#print axioms high_merge_window_indices
#print axioms gap_pos
#print axioms adjacent_gap_sum_ge_three
#print axioms sample_raw_gaps
#print axioms sample_left_raw_gaps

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


/-!
Pure facts about the specified adjacent-pair compression. No source-sequence or
Gilbreath bridge is assumed or proved here.
-/

namespace LuckyCompression

def compress (e : ℕ) (g : ℕ → ℤ) (i : ℕ) : ℤ :=
  let r := i + (i + 1) / e
  if (i + 2) % e = 0 then g r + g (r + 1) else g r

theorem compress_positive (e : ℕ) (g : ℕ → ℤ)
    (hg : ∀ i, 1 ≤ g i) (i : ℕ) : 1 ≤ compress e g i := by
  dsimp only [compress]
  split_ifs
  · have := hg (i + (i + 1) / e)
    have := hg (i + (i + 1) / e + 1)
    omega
  · exact hg _

/-- Positive old entries with adjacent sum at least three retain that bound. -/
theorem compress_adjacent_sum (e : ℕ) (g : ℕ → ℤ) (_he : 2 ≤ e)
    (hg : ∀ i, 1 ≤ g i) (hadj : ∀ i, 3 ≤ g i + g (i + 1)) (i : ℕ) :
    3 ≤ compress e g i + compress e g (i + 1) := by
  by_cases hi : (i + 2) % e = 0
  · rw [compress, if_pos hi]
    have := hg (i + (i + 1) / e)
    have := hg (i + (i + 1) / e + 1)
    have := compress_positive e g hg (i + 1)
    omega
  · rw [compress, if_neg hi]
    by_cases hj : (i + 1 + 2) % e = 0
    · rw [compress, if_pos hj]
      have := hg (i + (i + 1) / e)
      have := hg (i + 1 + (i + 1 + 1) / e)
      have := hg (i + 1 + (i + 1 + 1) / e + 1)
      omega
    · rw [compress, if_neg hj]
      have hndvd : ¬ e ∣ i + 1 + 1 := by
        intro h
        apply hi
        simpa only [Nat.add_assoc] using Nat.mod_eq_zero_of_dvd h
      have hdiv : (i + 1 + 1) / e = (i + 1) / e := by
        rw [Nat.succ_div, if_neg hndvd, Nat.add_zero]
      rw [hdiv]
      have hidx : i + 1 + (i + 1) / e = i + (i + 1) / e + 1 := by omega
      rw [hidx]
      exact hadj _

/-- A closed lower bound and strict upper bound locate an unchanged block. -/
theorem compress_in_block (e : ℕ) (g : ℕ → ℤ) (t j : ℕ) (_he : 2 ≤ e)
    (hlo : e * t ≤ j + 1) (hhi : j + 2 < e * (t + 1)) :
    compress e g j = g (j + t) := by
  have hq : (j + 1) / e = t := by
    apply Nat.div_eq_of_lt_le
    · simpa only [Nat.mul_comm] using hlo
    · simpa only [Nat.mul_comm] using (show j + 1 < e * (t + 1) by omega)
  have hq' : (j + 2) / e = t := by
    apply Nat.div_eq_of_lt_le
    · simpa only [Nat.mul_comm] using (show e * t ≤ j + 2 by omega)
    · simpa only [Nat.mul_comm] using hhi
  have hnonboundary : (j + 2) % e ≠ 0 := by
    intro hz
    have h := Nat.mod_add_div (j + 2) e
    rw [hz, hq'] at h
    omega
  simp only [compress, hnonboundary, if_false, hq]

/-- The entry just before an `e*l` boundary merges the exact two old indices. -/
theorem compress_boundary (e : ℕ) (g : ℕ → ℤ) (l : ℕ)
    (he : 2 ≤ e) (hl : 1 ≤ l) :
    compress e g (e * l - 2) = g (l * (e + 1) - 3) + g (l * (e + 1) - 2) := by
  have hel : 2 ≤ e * l := by
    have := Nat.mul_le_mul_left e hl
    omega
  have hblock : (l - 1) * e + e = e * l := by
    calc
      _ = e * ((l - 1) + 1) := by ring
      _ = e * l := by congr 1; omega
  have hq : (e * l - 2 + 1) / e = l - 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · have hnext : (l - 1 + 1) * e = e * l := by
        rw [Nat.sub_add_cancel hl, Nat.mul_comm]
      rw [hnext]
      omega
  have hb : (e * l - 2 + 2) % e = 0 := by
    rw [Nat.sub_add_cancel hel]
    simp
  have hexpand : l * (e + 1) = e * l + l := by ring
  have hr : e * l - 2 + (l - 1) = l * (e + 1) - 3 := by omega
  have hrnext : e * l - 2 + (l - 1) + 1 = l * (e + 1) - 2 := by omega
  simp only [compress, hb, if_true, hq]
  rw [hrnext, hr]

/-- Every entry in the window immediately preceding a merge comes from one
consecutive old window, if its length is at most `e - 1`. -/
theorem compress_preceding_window (e d l : ℕ) (g : ℕ → ℤ)
    (he : d + 2 ≤ e) (hl : 2 ≤ l) :
    let n := e * l - 2
    let a := n - d - 1
    ∀ j, j ≤ d → compress e g (a + j) = g (a + j + l - 1) := by
  dsimp only
  intro j hj
  have hlarge : d + 3 ≤ e * l := by
    have := Nat.mul_le_mul_left e hl
    omega
  have hblock : e * (l - 1) + e = e * l := by
    calc
      _ = e * ((l - 1) + 1) := by ring
      _ = e * l := by congr 1; omega
  have hnext : e * (l - 1 + 1) = e * l := by
    rw [Nat.sub_add_cancel (show 1 ≤ l by omega)]
  have hlocal := compress_in_block e g (l - 1) (e * l - 2 - d - 1 + j)
    (by omega) (by omega) (by rw [hnext]; omega)
  have hidx : e * l - 2 - d - 1 + j + (l - 1) =
      e * l - 2 - d - 1 + j + l - 1 := by omega
  simpa only [hidx] using hlocal

#print axioms compress_positive
#print axioms compress_adjacent_sum
#print axioms compress_in_block
#print axioms compress_boundary
#print axioms compress_preceding_window

end LuckyCompression


namespace LuckyThirdPivotFull
open LuckyPairPulse LuckyThirdPivot LuckyTwoGap LuckyThirdPivotSource LuckyThirdPivotPrefix LuckyCompression

lemma oldInput_difference (d : ℕ) (hd : 6 ≤ d) (i : ℕ) :
    oldInput d (i + 2) - oldInput d (i + 1) = 2 * halfGap d i := by
  by_cases hi0 : i = 0
  · subst i
    norm_num [oldInput, halfGap, survivor, Nat.div_eq_of_lt (by omega : 1 < d)]
  by_cases hi1 : i = 1
  · subst i
    norm_num [oldInput, halfGap, survivor, Nat.div_eq_of_lt (by omega : 3 < d)]
  have hi : 2 ≤ i := by omega
  simp only [oldInput, show i + 2 ≠ 0 by omega, show i + 2 ≠ 2 by omega,
    show i + 1 ≠ 0 by omega, show i + 1 ≠ 2 by omega, if_false, halfGap_eq d i hi, gap]
  ring

/-- The pair-merge operator is exactly the normalized first difference of
one more positional deletion, including all later deletion bands. -/
theorem compression_source_bridge (x g : ℕ → ℤ) (e : ℕ)
    (hdiff : ∀ i, x (i + 2) - x (i + 1) = 2 * g i)
    (hpos : ∀ i, 0 ≤ g i) (i : ℕ) :
    G (LuckyFirstChange.sieveStep e x) 1 (i + 1) = 2 * compress e g i := by
  let r := i + (i + 1) / e
  have hmap : i + 1 + (i + 1) / e = r + 1 := by dsimp [r]; omega
  have hdiv := Nat.succ_div (a := i + 1) (b := e)
  rw [show i + 1 + 1 = i + 2 by omega] at hdiv
  change |x (i + 1 + 1 + (i + 1 + 1) / e) - x (i + 1 + (i + 1) / e)| = _
  rw [show i + 1 + 1 = i + 2 by omega, hmap]
  by_cases hb : (i + 2) % e = 0
  · have hdvd : e ∣ i + 2 := Nat.dvd_of_mod_eq_zero hb
    simp only [hdvd, if_true] at hdiv
    have hnext : i + 2 + (i + 2) / e = r + 3 := by dsimp [r]; omega
    rw [hnext]
    have hval : x (r + 3) - x (r + 1) = 2 * (g r + g (r + 1)) := by
      have h0 := hdiff r
      have h1 := hdiff (r + 1)
      rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega] at h1
      omega
    rw [hval, abs_of_nonneg (mul_nonneg (by norm_num) (add_nonneg (hpos r) (hpos (r + 1))))]
    simp only [compress, hb, if_true]
    rfl
  · have hdvd : ¬ e ∣ i + 2 := by
      intro h
      exact hb (Nat.mod_eq_zero_of_dvd h)
    simp only [hdvd, if_false, Nat.add_zero] at hdiv
    have hnext : i + 2 + (i + 2) / e = r + 2 := by dsimp [r]; omega
    rw [hnext, hdiff r, abs_of_nonneg (mul_nonneg (by norm_num) (hpos r))]
    simp only [compress, hb, if_false]
    rfl

lemma gap_adjacent_sum (d i : ℕ) : 3 ≤ gap d i + gap d (i + 1) := by
  have hdiv := Nat.div_le_div_right (show i ≤ i + 2 by omega) (c := d)
  have hstep : i + i / d + 2 ≤ i + 2 + (i + 2) / d := by omega
  have hhalf := Nat.div_le_div_right hstep (c := 2)
  have htotal : i + i / d + (i + i / d) / 2 + 3 ≤
      i + 2 + (i + 2) / d + (i + 2 + (i + 2) / d) / 2 := by omega
  have hs : survivor d i + 3 ≤ survivor d (i + 2) := htotal
  have hsi : (survivor d i : ℤ) + 3 ≤ survivor d (i + 2) := by exact_mod_cast hs
  simp only [gap, show i + 1 + 1 = i + 2 by omega]
  omega

lemma halfGap_adjacent_sum (m i : ℕ) (hm : 3 ≤ m) :
    3 ≤ halfGap (2 * m) i + halfGap (2 * m) (i + 1) := by
  by_cases hi0 : i = 0
  · subst i
    norm_num [halfGap]
  by_cases hi1 : i = 1
  · subst i
    norm_num [halfGap, gap, survivor,
      Nat.div_eq_of_lt (show 3 < 2 * m by omega),
      Nat.div_eq_of_lt (show 4 < 2 * m by omega)]
  rw [halfGap_eq _ _ (by omega), halfGap_eq _ _ (by omega)]
  exact gap_adjacent_sum _ _

lemma halfGap_le_three (d i : ℕ) : halfGap d i ≤ 3 := by
  unfold halfGap
  split_ifs <;> try norm_num
  rw [gap_eq]
  split_ifs <;> omega

lemma small_value_H2 (g : ℕ → ℤ) (n : ℕ) (hn : 2 ≤ n)
    (hpos : ∀ i, 1 ≤ g i) (hadj : ∀ i, 3 ≤ g i + g (i + 1)) (hsmall : g n ≤ 3) :
    g n ≤ 1 + mass g n := by
  have hp := hpos (n - 1)
  have hq := hpos (n - 2)
  have ha := hadj (n - 2)
  rw [show n - 2 + 1 = n - 1 by omega] at ha
  have hf := first_two_le_mass g n hn
  simp only [G] at hf
  rw [show n - 2 + 1 = n - 1 by omega] at hf
  have habs := le_abs_self (g (n - 1) - g (n - 2))
  have hnabs := neg_le_abs (g (n - 1) - g (n - 2))
  omega

lemma second_difference_left_pulse (g : ℕ → ℤ) (d a : ℕ) (hd : 6 ≤ d)
    (hzero : g a = 2) (hone : g (a + 1) = 1) (htwo : g (a + 2) = 3)
    (htail : ∀ j, 3 ≤ j → j ≤ d → g (a + j) = 1 + (j % 2 : ℕ)) :
    G g 2 a = 1 ∧ G g 2 (a + 1) = 1 ∧
      ∀ j, 2 ≤ j → j ≤ d - 2 → G g 2 (a + j) = 0 := by
  have hthree := htail 3 (by omega) (by omega)
  have hfour := htail 4 (by omega) (by omega)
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
    by_cases heq : j = 2
    · subst j
      simp only [G]
      rw [show a + 2 + 1 + 1 = a + 4 by omega,
        show a + 2 + 1 = a + 3 by omega, hfour, hthree, htwo]
      norm_num
    have hj0 := htail j (by omega) (by omega)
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

lemma second_row_pulse_two_cells (g : ℕ → ℤ) (m a : ℕ) (hm : 3 ≤ m)
    (h0 : G g 2 a = 1) (h1 : G g 2 (a + 1) = 1)
    (hz : ∀ j, 2 ≤ j → j ≤ 2 * m - 2 → G g 2 (a + j) = 0) :
    G g (2 * m) a = 1 ∧ G g (2 * m - 1) (a + 1) = 1 := by
  have hh := pair_pulse (G g 2) (m - 1) a (by omega) h0 h1
    (by intro j hj hju; exact hz j hj (by omega))
  simpa only [G_comp, show 2 + 2 * (m - 1) = 2 * m by omega,
    show 2 + (2 * (m - 1) - 1) = 2 * m - 1 by omega] using hh

lemma four_unit_cells (g : ℕ → ℤ) (m a n : ℕ) (hm : 3 ≤ m)
    (hendpoint : a + 2 * m = n - 1) (hn : 2 * m < n)
    (hlast : g (n - 1) = 1) (hdiff : G g 1 (n - 2) = 1)
    (heven : G g (2 * m) a = 1) (hodd : G g (2 * m - 1) (a + 1) = 1) :
    4 ≤ mass g n := by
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
  have hval : (∑ t ∈ S, G g t (n - 1 - t)) = 4 := by
    simp [S, show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 * m - 1 by omega,
      show (0 : ℕ) ≠ 2 * m by omega, show (1 : ℕ) ≠ 2 * m - 1 by omega,
      show (1 : ℕ) ≠ 2 * m by omega, show 2 * m - 1 ≠ 2 * m by omega,
      show n - 1 - 1 = n - 2 by omega,
      show n - 1 - (2 * m - 1) = a + 1 by omega,
      show n - 1 - 2 * m = a by omega, heven, hodd, hdiff,
      show G g 0 (n - 1) = 1 from hlast]
  omega

lemma pulse_and_tail_budget (g : ℕ → ℤ) (m a n : ℕ) (hm : 3 ≤ m)
    (hendpoint : a + 2 * m = n - 1) (hn : 2 * m < n)
    (h0 : G g 2 a = 1) (h1 : G g 2 (a + 1) = 1)
    (hz : ∀ j, 2 ≤ j → j ≤ 2 * m - 2 → G g 2 (a + j) = 0)
    (htail : ∀ j, 3 ≤ j → j ≤ 2 * m → g (a + j) = 1 + (j % 2 : ℕ)) :
    4 ≤ mass g n := by
  obtain ⟨heven, hodd⟩ := second_row_pulse_two_cells g m a hm h0 h1 hz
  have hlast : g (n - 1) = 1 := by
    have h := htail (2 * m) (by omega) (by omega)
    simpa only [hendpoint, Nat.mul_mod_right, Nat.cast_zero, add_zero] using h
  have hprev : g (n - 2) = 2 := by
    have h := htail (2 * m - 1) (by omega) (by omega)
    have hind : a + (2 * m - 1) = n - 2 := by omega
    simpa only [hind, show (2 * m - 1) % 2 = 1 by omega, Nat.cast_one,
      one_add_one_eq_two] using h
  have hdiff : G g 1 (n - 2) = 1 := by
    simp only [G]
    rw [show n - 2 + 1 = n - 1 by omega, hlast, hprev]
    norm_num
  exact four_unit_cells g m a n hm hendpoint hn hlast hdiff heven hodd

lemma normalized_H2_iff (x g : ℕ → ℤ)
    (hgap : ∀ i, G x 1 (i + 1) = 2 * g i) (i : ℕ) :
    LuckyFirstChange.H2At x i ↔ g i ≤ 1 + mass g i := by
  unfold LuckyFirstChange.H2At LuckyFirstChange.rightSum
  simp_rw [← G_eq_gilbreath]
  rw [hgap i, normalized_budget x g hgap i]
  omega

/-- Pull every preceding new half-gap back to the exact old raw window. -/
lemma old_raw_window_preserved (m e l : ℕ) (hm : 3 ≤ m)
    (he : 2 * m + 2 ≤ e) (hl : 2 ≤ l) :
    let n := e * l - 2
    let a := n - 2 * m - 1
    let R := l * (e + 1)
    let A := R - 2 * m - 3
    ∀ j, j ≤ 2 * m →
      compress e (halfGap (2 * m)) (a + j) = gap (2 * m) (A + j) := by
  dsimp only
  intro j hj
  have hmul : 2 * e ≤ e * l := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left e hl
  have hexpand : l * (e + 1) = e * l + l := by ring
  have ha : 2 ≤ e * l - 2 - 2 * m - 1 := by omega
  have h := compress_preceding_window e (2 * m) l (halfGap (2 * m)) he hl j hj
  rw [h, halfGap_eq _ _ (by omega)]
  congr 1
  omega

lemma merged_gap_is_raw_pair (m e l : ℕ) (hm : 3 ≤ m)
    (he : 2 * m + 2 ≤ e) (hl : 2 ≤ l) :
    compress e (halfGap (2 * m)) (e * l - 2) =
      gap (2 * m) (l * (e + 1) - 2) + gap (2 * m) (l * (e + 1) - 1) := by
  have hmul : 2 * e ≤ e * l := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left e hl
  have hexpand : l * (e + 1) = e * l + l := by ring
  rw [compress_boundary e (halfGap (2 * m)) l (by omega) (by omega),
    halfGap_eq _ _ (by omega), halfGap_eq _ _ (by omega)]
  congr 1 <;> congr 1 <;> omega

/-- Every later deletion boundary has enough unchanged local old gaps to
pay for its new merged gap, uniformly in the boundary number. -/
theorem later_boundary_H2 (m e l : ℕ) (hm : 3 ≤ m)
    (he : 2 * m + 2 ≤ e) (hl : 2 ≤ l) :
    compress e (halfGap (2 * m)) (e * l - 2) ≤
      1 + mass (compress e (halfGap (2 * m))) (e * l - 2) := by
  let c := compress e (halfGap (2 * m))
  let n := e * l - 2
  let a := n - 2 * m - 1
  let R := l * (e + 1)
  let A := R - 2 * m - 3
  change c n ≤ 1 + mass c n
  have hmul : 2 * e ≤ e * l := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left e hl
  have hexpand : R = e * l + l := by dsimp [R]; ring
  have hn : 2 * m < n := by dsimp [n]; omega
  have hn2 : 2 ≤ n := by omega
  have hen : a + 2 * m = n - 1 := by dsimp [a, n]; omega
  have hRge : 2 * (2 * m) + 6 ≤ R := by rw [hexpand]; omega
  have hR : 2 * m + 1 < R := by omega
  have hAend : A + 2 * m = R - 3 := by dsimp [A]; omega
  have hAprev : A + (2 * m - 1) = R - 4 := by dsimp [A]; omega
  have hapos : a + (2 * m - 1) = n - 2 := by omega
  have hpos : ∀ i, 1 ≤ c i := compress_positive e _ (halfGap_positive (2 * m))
  have hadj : ∀ i, 3 ≤ c i + c (i + 1) :=
    compress_adjacent_sum e _ (by omega) (halfGap_positive (2 * m))
      (halfGap_adjacent_sum m · hm)
  have hsum : c n = gap (2 * m) (R - 2) + gap (2 * m) (R - 1) :=
    merged_gap_is_raw_pair m e l hm he hl
  have hwin : ∀ j, j ≤ 2 * m → c (a + j) = gap (2 * m) (A + j) :=
    old_raw_window_preserved m e l hm he hl
  obtain ⟨_, hc⟩ := high_merge_classification m R hm hR
  rcases hc with hsmall | hfour | hfive
  · apply small_value_H2 c n hn2 hpos hadj
    rw [hsum]
    exact hsmall
  · obtain ⟨hfour, hlraw, hpraw⟩ := hfour
    have hcn : c n = 4 := hsum.trans hfour
    have hlast : c (n - 1) = 2 := by
      have h := hwin (2 * m) (by omega)
      rw [hen, hAend, hlraw] at h
      exact h
    have hprev : c (n - 2) = 1 := by
      have h := hwin (2 * m - 1) (by omega)
      rw [hapos, hAprev, hpraw] at h
      exact h
    have hdiff : G c 1 (n - 2) = 1 := by
      simp only [G]
      rw [show n - 2 + 1 = n - 1 by omega, hlast, hprev]
      norm_num
    have hb := first_two_le_mass c n hn2
    rw [hlast, hdiff] at hb
    omega
  · obtain ⟨hfive, hright | hleft⟩ := hfive
    · obtain ⟨h0, h1, ht⟩ := hright
      have hc0 : c a = 2 :=
        (show c a = gap (2 * m) A by simpa only [Nat.add_zero] using hwin 0 (by omega)).trans h0
      have hc1 : c (a + 1) = 3 := (hwin 1 (by omega)).trans h1
      have htail : ∀ j, 2 ≤ j → j ≤ 2 * m → c (a + j) = 1 + (j % 2 : ℕ) := by
        intro j hj hjm
        rw [hwin j hjm]
        simpa only [Nat.cast_add, Nat.cast_one] using ht j hj hjm
      obtain ⟨hp0, hp1, hpz⟩ := second_difference_pulse c (2 * m) a (by omega) hc0 hc1 htail
      have hb := pulse_and_tail_budget c m a n hm hen hn hp0 hp1 hpz
        (by intro j hj hjm; exact htail j (by omega) hjm)
      rw [hsum, hfive]
      omega
    · obtain ⟨h0, h1, h2, ht⟩ := hleft
      have hc0 : c a = 2 :=
        (show c a = gap (2 * m) A by simpa only [Nat.add_zero] using hwin 0 (by omega)).trans h0
      have hc1 : c (a + 1) = 1 := (hwin 1 (by omega)).trans h1
      have hc2 : c (a + 2) = 3 := (hwin 2 (by omega)).trans h2
      have htail : ∀ j, 3 ≤ j → j ≤ 2 * m → c (a + j) = 1 + (j % 2 : ℕ) := by
        intro j hj hjm
        rw [hwin j hjm]
        simpa only [Nat.cast_add, Nat.cast_one] using ht j hj hjm
      obtain ⟨hp0, hp1, hpz⟩ := second_difference_left_pulse c (2 * m) a (by omega) hc0 hc1 hc2 htail
      have hb := pulse_and_tail_budget c m a n hm hen hn hp0 hp1 hpz htail
      rw [hsum, hfive]
      omega

theorem all_third_stage_H2 (m q i : ℕ) (hm : 3 ≤ m)
    (hq : 2 * m + 1 < q) (hodd : Odd q) :
    LuckyFirstChange.H2At (LuckyFirstChange.sieveStep (q - 1) (oldInput (2 * m))) i := by
  by_cases hi : i ≤ q - 3
  · exact H2_through_first_change m q i hm hq hodd hi
  have hodd' : q % 2 = 1 := Nat.odd_iff.mp hodd
  have he : 2 * m + 2 ≤ q - 1 := by omega
  let c := compress (q - 1) (halfGap (2 * m))
  have hnorm : ∀ j, G (LuckyFirstChange.sieveStep (q - 1) (oldInput (2 * m))) 1 (j + 1) =
      2 * c j :=
    compression_source_bridge (oldInput (2 * m)) (halfGap (2 * m)) (q - 1)
      (oldInput_difference (2 * m) (by omega)) (halfGap_nonnegative (2 * m))
  apply (normalized_H2_iff _ c hnorm i).2
  have hpos : ∀ j, 1 ≤ c j := compress_positive _ _ (halfGap_positive (2 * m))
  have hadj : ∀ j, 3 ≤ c j + c (j + 1) :=
    compress_adjacent_sum _ _ (by omega) (halfGap_positive (2 * m))
      (halfGap_adjacent_sum m · hm)
  by_cases hb : (i + 2) % (q - 1) = 0
  · obtain ⟨l, hlprod⟩ := Nat.dvd_of_mod_eq_zero hb
    have hl : 2 ≤ l := by
      by_contra h
      have hc : l = 0 ∨ l = 1 := by omega
      rcases hc with h0 | h1
      · rw [h0, Nat.mul_zero] at hlprod
        omega
      · rw [h1, Nat.mul_one] at hlprod
        omega
    have hind : i = (q - 1) * l - 2 := by omega
    rw [hind]
    exact later_boundary_H2 m (q - 1) l hm he hl
  · apply small_value_H2 c i (by omega) hpos hadj
    dsimp only [c, compress]
    rw [if_neg hb]
    exact halfGap_le_three _ _

/-- Full right-edge inequality, at every index, for the generalized three-stage
family with odd deletion pivots `[3,p,q]`, `7 ≤ p < q`. -/
theorem H2_original_three_stage_all (m q i : ℕ) (hm : 3 ≤ m)
    (hq : 2 * m + 1 < q) (hodd : Odd q) :
    LuckyFirstChange.H2At (threeStageInput (2 * m) (q - 1)) i := by
  have h := all_third_stage_H2 m q i hm hq hodd
  rw [oldInput_exact_stages, modification_commutes (q - 1) (by omega)] at h
  exact h

/-- The same all-index theorem stated directly using the deletion pivots. -/
theorem H2_all_odd_three_pivot_sieves (p q i : ℕ) (hp : 7 ≤ p) (hpodd : Odd p)
    (hpq : p < q) (hqodd : Odd q) :
    LuckyFirstChange.H2At (threeStageInput (p - 1) (q - 1)) i := by
  obtain ⟨m, hpm⟩ := hpodd
  have hdp : p - 1 = 2 * m := by omega
  rw [hdp]
  exact H2_original_three_stage_all m q i (by omega) (by omega) hqodd

#print axioms compression_source_bridge
#print axioms halfGap_adjacent_sum
#print axioms small_value_H2
#print axioms second_difference_left_pulse
#print axioms four_unit_cells
#print axioms pulse_and_tail_budget
#print axioms old_raw_window_preserved
#print axioms merged_gap_is_raw_pair
#print axioms later_boundary_H2
#print axioms all_third_stage_H2
#print axioms H2_original_three_stage_all
#print axioms H2_all_odd_three_pivot_sieves

end LuckyThirdPivotFull

-- Current unit: exact source period and current-survivor witnesses.

/-!
Exact source-rank periods and current-survivor certificates for the stages
3, 9, 13. The fourth pivot is `15 + 22464 * t`.

This file proves only rank periodicity and source certificates. It makes no
claim about a fourth-stage gap, a local budget criterion, or full H2.
-/

namespace LuckyFourthPeriod

def rank1 (i : Nat) : Nat := i + i / 2

def rank2 (i : Nat) : Nat := rank1 (i + i / 8)

def rank3 (i : Nat) : Nat := rank2 (i + i / 12)

def survivor3 (i : Nat) : Nat := 2 * rank3 i + 1

def rawGap (i : Nat) : Int := (rank3 (i + 1) : Int) - (rank3 i : Int)

def pivot (t : Nat) : Nat := 15 + 22464 * t

theorem floor12_shift (i : Nat) :
    (i + 192) + (i + 192) / 12 = (i + i / 12) + 208 := by
  omega

theorem floor8_shift (i : Nat) :
    (i + 208) + (i + 208) / 8 = (i + i / 8) + 234 := by
  omega

theorem rank1_add_234 (i : Nat) : rank1 (i + 234) = rank1 i + 351 := by
  unfold rank1
  omega

theorem rank2_add_208 (i : Nat) : rank2 (i + 208) = rank2 i + 351 := by
  unfold rank2
  rw [floor8_shift, rank1_add_234]

theorem rank3_add_192 (i : Nat) : rank3 (i + 192) = rank3 i + 351 := by
  unfold rank3
  rw [floor12_shift, rank2_add_208]

theorem rank3_add_192_mul (i k : Nat) :
    rank3 (i + 192 * k) = rank3 i + 351 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      rank3 (i + 192 * (k + 1)) = rank3 ((i + 192 * k) + 192) := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      _ = rank3 (i + 192 * k) + 351 := rank3_add_192 _
      _ = rank3 i + 351 * (k + 1) := by rw [ih]; omega

theorem rawGap_add_192_mul (i k : Nat) :
    rawGap (i + 192 * k) = rawGap i := by
  unfold rawGap
  have hi : i + 192 * k + 1 = (i + 1) + 192 * k := by omega
  rw [hi, rank3_add_192_mul, rank3_add_192_mul]
  simp only [Nat.cast_add]
  omega

theorem rawGap_moving_window (t j : Nat) :
    rawGap (67392 * t + j) = rawGap j := by
  have hi : 67392 * t + j = j + 192 * (351 * t) := by omega
  rw [hi, rawGap_add_192_mul]

theorem rank1_three : rank1 3 = 4 := by
  norm_num [rank1]

theorem rank2_four : rank2 4 = 6 := by
  norm_num [rank2, rank1]

theorem rank3_five : rank3 5 = 7 := by
  norm_num [rank3, rank2, rank1]

theorem pivot_source_rank (t : Nat) :
    rank3 (5 + 6144 * t) = 7 + 11232 * t := by
  simpa [← Nat.mul_assoc, rank3_five] using rank3_add_192_mul 5 (32 * t)

theorem survivor3_pivot (t : Nat) :
    survivor3 (5 + 6144 * t) = pivot t := by
  unfold survivor3 pivot
  rw [pivot_source_rank]
  omega

theorem nine_source : 2 * rank1 3 + 1 = 9 := by
  norm_num [rank1_three]

theorem thirteen_source : 2 * rank2 4 + 1 = 13 := by
  norm_num [rank2_four]

theorem source_lower_values :
    2 * rank1 2 + 1 = 7 ∧ 2 * rank2 3 + 1 = 9 ∧ survivor3 4 = 13 := by
  norm_num [survivor3, rank3, rank2, rank1]

theorem pivot_ge_fifteen (t : Nat) : 15 ≤ pivot t := by
  unfold pivot
  omega

theorem chosen_pivots_exceed_lower_values (t : Nat) :
    2 * rank1 2 + 1 < 9 ∧ 2 * rank2 3 + 1 < 13 ∧ survivor3 4 < pivot t := by
  have h := source_lower_values
  have hp := pivot_ge_fifteen t
  omega

theorem current_survivor_certificates (t : Nat) :
    (∃ i : Nat, 2 * rank1 i + 1 = 9) ∧
    (∃ i : Nat, 2 * rank2 i + 1 = 13) ∧
    (∃ i : Nat, survivor3 i = pivot t) := by
  exact ⟨⟨3, nine_source⟩, ⟨4, thirteen_source⟩,
    ⟨5 + 6144 * t, survivor3_pivot t⟩⟩

#print axioms rank3_add_192
#print axioms rank3_add_192_mul
#print axioms rawGap_add_192_mul
#print axioms rawGap_moving_window
#print axioms rank1_three
#print axioms rank2_four
#print axioms pivot_source_rank
#print axioms survivor3_pivot
#print axioms nine_source
#print axioms thirteen_source
#print axioms source_lower_values
#print axioms pivot_ge_fifteen
#print axioms chosen_pivots_exceed_lower_values
#print axioms current_survivor_certificates

end LuckyFourthPeriod

namespace LuckyFourthLocalBudget
open LuckyPairPulse LuckyThirdPivot LuckyThirdPivotSource LuckyThirdPivotPrefix LuckyThirdPivotFull LuckyCompression LuckyFourthPeriod

def oldRaw (i : ℕ) : ℤ := 2 * (rank3 i : ℤ) + 1

def baseInput : ℕ → ℤ := modify oldRaw

def baseHalf (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i = 1 then 2 else rawGap (i + 1)

def source (t : ℕ) : ℕ → ℤ :=
  modify (LuckyFirstChange.sieveStep (pivot t - 1) oldRaw)

def compressedGap (t : ℕ) : ℕ → ℤ := compress (pivot t - 1) baseHalf

def endpoint (t : ℕ) : ℕ := 40 + 67392 * t

def localMass (t width : ℕ) : ℤ :=
  ∑ j ∈ Finset.range width, G (compressedGap t) j (endpoint t - 1 - j)

def reference (i : ℕ) : ℤ := rawGap (30 + i)

lemma oldRaw_exact_stages : oldRaw =
    LuckyFirstChange.sieveStep 12
      (LuckyFirstChange.sieveStep 8 (LuckyFirstChange.sieveStep 2 oddBase)) := by
  funext i
  simp [oldRaw, rank3, rank2, rank1, LuckyFirstChange.sieveStep, oddBase, Nat.cast_add]

lemma baseInput_exact_stages : baseInput = threeStageInput 8 12 := by
  unfold baseInput threeStageInput
  rw [oldRaw_exact_stages]

/-- The old sequence has all-index H2 by the frozen three-stage theorem. -/
theorem base_all_H2 (i : ℕ) : LuckyFirstChange.H2At baseInput i := by
  rw [baseInput_exact_stages]
  exact H2_all_odd_three_pivot_sieves 9 13 i (by decide) (by decide) (by decide) (by decide)

lemma source_exact_four_stages (t : ℕ) : source t =
    modify (LuckyFirstChange.sieveStep (pivot t - 1)
      (LuckyFirstChange.sieveStep 12
        (LuckyFirstChange.sieveStep 8 (LuckyFirstChange.sieveStep 2 oddBase)))) := by
  unfold source
  rw [oldRaw_exact_stages]

lemma source_as_step (t : ℕ) :
    source t = LuckyFirstChange.sieveStep (pivot t - 1) baseInput := by
  have hp := pivot_ge_fifteen t
  exact (modification_commutes (pivot t - 1) (by omega) oldRaw).symm

lemma rank3_monotone : Monotone rank3 := by
  have hmap (d : ℕ) : Monotone (fun i : ℕ => i + i / d) := by
    intro i j hij
    exact Nat.add_le_add hij (Nat.div_le_div_right hij)
  exact (hmap 2).comp ((hmap 8).comp (hmap 12))

lemma rawGap_nonnegative (i : ℕ) : 0 ≤ rawGap i := by
  unfold rawGap
  have h := rank3_monotone (show i ≤ i + 1 by omega)
  exact sub_nonneg.mpr (by exact_mod_cast h)

lemma baseHalf_nonnegative (i : ℕ) : 0 ≤ baseHalf i := by
  unfold baseHalf
  split_ifs <;> try norm_num
  exact rawGap_nonnegative _

lemma baseHalf_eq (i : ℕ) (hi : 2 ≤ i) : baseHalf i = rawGap (i + 1) := by
  simp [baseHalf, show i ≠ 0 by omega, show i ≠ 1 by omega]

lemma base_difference (i : ℕ) :
    baseInput (i + 2) - baseInput (i + 1) = 2 * baseHalf i := by
  by_cases h0 : i = 0
  · subst i
    norm_num [baseInput, LuckyThirdPivotPrefix.modify, oldRaw, baseHalf, rank3, rank2, rank1]
  by_cases h1 : i = 1
  · subst i
    norm_num [baseInput, LuckyThirdPivotPrefix.modify, oldRaw, baseHalf, rank3, rank2, rank1]
  simp only [baseInput, LuckyThirdPivotPrefix.modify, oldRaw, show i + 2 ≠ 0 by omega,
    show i + 2 ≠ 2 by omega, show i + 1 ≠ 0 by omega,
    show i + 1 ≠ 2 by omega, if_false, baseHalf_eq i (by omega), rawGap]
  ring

lemma source_normalized (t i : ℕ) :
    G (source t) 1 (i + 1) = 2 * compressedGap t i := by
  rw [source_as_step]
  exact compression_source_bridge baseInput baseHalf (pivot t - 1)
    base_difference baseHalf_nonnegative i

lemma compressedGap_nonnegative (t i : ℕ) : 0 ≤ compressedGap t i := by
  dsimp only [compressedGap, compress]
  split_ifs
  · exact add_nonneg (baseHalf_nonnegative _) (baseHalf_nonnegative _)
  · exact baseHalf_nonnegative _

lemma endpoint_identity (t : ℕ) : endpoint t = (pivot t - 1) * 3 - 2 := by
  unfold endpoint pivot
  omega

lemma moving_window (t j : ℕ) (hj : j ≤ 12) :
    compressedGap t (endpoint t - 13 + j) = reference j := by
  have hp := pivot_ge_fifteen t
  have he := endpoint_identity t
  have h := compress_preceding_window (pivot t - 1) 12 3 baseHalf (by omega) (by omega) j hj
  have hidx : (pivot t - 1) * 3 - 2 - 12 - 1 + j = endpoint t - 13 + j := by omega
  rw [hidx] at h
  change compressedGap t (endpoint t - 13 + j) =
    baseHalf (endpoint t - 13 + j + 3 - 1) at h
  rw [h, baseHalf_eq _ (by unfold endpoint; omega)]
  have hraw : endpoint t - 13 + j + 3 - 1 + 1 = 67392 * t + (30 + j) := by
    unfold endpoint
    omega
  rw [hraw, rawGap_moving_window]
  rfl

theorem fixed_next_pair : rawGap 43 + rawGap 44 = 5 := by decide

lemma moving_gap (t : ℕ) : compressedGap t (endpoint t) = 5 := by
  have hp := pivot_ge_fifteen t
  unfold compressedGap
  rw [endpoint_identity, compress_boundary (pivot t - 1) baseHalf 3 (by omega) (by omega)]
  rw [baseHalf_eq _ (by unfold pivot; omega), baseHalf_eq _ (by unfold pivot; omega)]
  have h0 : 3 * (pivot t - 1 + 1) - 3 + 1 = 67392 * t + 43 := by unfold pivot; omega
  have h1 : 3 * (pivot t - 1 + 1) - 2 + 1 = 67392 * t + 44 := by unfold pivot; omega
  rw [h0, h1, rawGap_moving_window, rawGap_moving_window]
  exact fixed_next_pair

lemma triangle_window_translate (f h : ℕ → ℤ) (a r : ℕ)
    (hw : ∀ j, j ≤ r → f (a + j) = h j) (t i : ℕ) (hi : i + t ≤ r) :
    G f t (a + i) = G h t i := by
  induction t generalizing i with
  | zero => exact hw i (by omega)
  | succ t ih =>
    simp only [G]
    rw [show a + i + 1 = a + (i + 1) by omega, ih (i + 1) (by omega), ih i (by omega)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem fixed_reference_mass :
    (∑ j ∈ Finset.range 13, G reference j (12 - j)) = 3 := by decide

lemma moving_mass (t : ℕ) : localMass t 13 = 3 := by
  unfold localMass
  calc
    _ = ∑ j ∈ Finset.range 13, G reference j (12 - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hidx : endpoint t - 1 - j = (endpoint t - 13) + (12 - j) := by
        unfold endpoint
        omega
      rw [hidx]
      exact triangle_window_translate (compressedGap t) reference (endpoint t - 13) 12
        (moving_window t) j (12 - j) (by omega)
    _ = 3 := fixed_reference_mass

lemma normalized_partial_budget (t width : ℕ) (hw : width ≤ endpoint t) :
    (∑ j ∈ Finset.range width, G (source t) (1 + j) (endpoint t - j)) =
      2 * localMass t width := by
  unfold localMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show 1 + j = j + 1 by omega,
    show endpoint t - j = (endpoint t - 1 - j) + 1 by omega,
    normalized_row (source t) (compressedGap t) (source_normalized t)]

/-- Exact original integer cells: the new gap is ten and the truncated
right-edge sum is six, uniformly in the moving current-survivor pivot. -/
theorem source_gap_and_short_sum (t : ℕ) :
    LuckyFirstChange.gilbreath (source t) 1 (endpoint t + 1) = 10 ∧
      (∑ j ∈ Finset.range 13,
        LuckyFirstChange.gilbreath (source t) (1 + j) (endpoint t - j)) = 6 := by
  simp_rw [← G_eq_gilbreath]
  constructor
  · rw [source_normalized, moving_gap]
    norm_num
  · rw [normalized_partial_budget t 13 (by unfold endpoint; omega), moving_mass]
    norm_num

/-- This refutes the last-thirteen-gaps sufficient-budget criterion for an
unbounded family. It does not assert a failure of the full H2 sum. -/
theorem truncated_source_budget_failure (t : ℕ) :
    2 + (∑ j ∈ Finset.range 13,
      LuckyFirstChange.gilbreath (source t) (1 + j) (endpoint t - j)) <
      LuckyFirstChange.gilbreath (source t) 1 (endpoint t + 1) := by
  obtain ⟨hg, hs⟩ := source_gap_and_short_sum t
  omega

theorem pivots_unbounded : StrictMono pivot := by
  intro a b hab
  unfold pivot
  omega

theorem endpoints_unbounded : StrictMono endpoint := by
  intro a b hab
  unfold endpoint
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem base_extra_edge_cell : G (compressedGap 0) 13 26 = 1 := by decide

lemma base_mass_fourteen : localMass 0 14 = 4 := by
  have h := moving_mass 0
  unfold localMass at h ⊢
  rw [Finset.sum_range_succ]
  rw [h]
  change 3 + G (compressedGap 0) 13 26 = 4
  rw [base_extra_edge_cell]
  norm_num

/-- The base witness satisfies the FULL original H2 inequality. The missing
unit comes from the previous merge, just beyond the maximal clean interval. -/
theorem base_full_H2_holds : LuckyFirstChange.H2At (source 0) 40 := by
  apply (normalized_H2_iff (source 0) (compressedGap 0) (source_normalized 0) 40).2
  have hg := moving_gap 0
  change compressedGap 0 40 = 5 at hg
  rw [hg]
  have h14 := base_mass_fourteen
  have hle : localMass 0 14 ≤ mass (compressedGap 0) 40 := by
    unfold localMass mass
    change (∑ j ∈ Finset.range 14, G (compressedGap 0) j (39 - j)) ≤
      ∑ j ∈ Finset.range 40, G (compressedGap 0) j (39 - j)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro j _ _
    cases j with
    | zero => exact compressedGap_nonnegative 0 _
    | succ j => exact G_nonneg_of_pos _ _ _ (by omega)
  omega

theorem base_clean_interval :
    endpoint 0 = 40 ∧
    (pivot 0 - 1) * 2 - 2 = 26 ∧
    endpoint 0 - 13 = 27 ∧
    (∀ j ∈ Finset.Icc 27 39, (j + 2) % (pivot 0 - 1) ≠ 0) := by decide

theorem pivot_in_old_raw (t : ℕ) : oldRaw (5 + 6144 * t) = (pivot t : ℤ) := by
  have h := survivor3_pivot t
  unfold survivor3 at h
  unfold oldRaw
  exact_mod_cast h

/-- All structural premises are stated alongside the violated local bound. -/
theorem current_survivor_counterfamily (t : ℕ) :
    (∀ i, LuckyFirstChange.H2At baseInput i) ∧
    survivor3 (5 + 6144 * t) = pivot t ∧
    13 < pivot t ∧ Odd (pivot t) ∧
    2 + (∑ j ∈ Finset.range 13,
      LuckyFirstChange.gilbreath (source t) (1 + j) (endpoint t - j)) <
      LuckyFirstChange.gilbreath (source t) 1 (endpoint t + 1) := by
  refine ⟨base_all_H2, survivor3_pivot t, ?_, ?_, truncated_source_budget_failure t⟩
  · have h := pivot_ge_fifteen t
    omega
  · apply Nat.odd_iff.mpr
    unfold pivot
    omega

#print axioms base_all_H2
#print axioms source_exact_four_stages
#print axioms source_normalized
#print axioms fixed_next_pair
#print axioms moving_window
#print axioms moving_gap
#print axioms fixed_reference_mass
#print axioms moving_mass
#print axioms source_gap_and_short_sum
#print axioms truncated_source_budget_failure
#print axioms pivots_unbounded
#print axioms endpoints_unbounded
#print axioms base_extra_edge_cell
#print axioms base_full_H2_holds
#print axioms base_clean_interval
#print axioms pivot_in_old_raw
#print axioms current_survivor_counterfamily

end LuckyFourthLocalBudget
