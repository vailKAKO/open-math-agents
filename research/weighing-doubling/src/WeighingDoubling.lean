import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1

/-!
# Weighing matrices at orders `2 ^ r` and `24 * 2 ^ r`

Geramita, Pullman and Wallis, *Families of weighing matrices* (1974),
Corollaries 2–3, proved ordinary weighing-matrix existence at powers of two.
Geramita and Seberry Wallis, *Orthogonal designs II* (1975), Theorem 3(c),
proved the skew and ordinary results at orders `24 * 2 ^ r`. Their proof uses
order-twelve seeds, doubling, and separate order-twenty-four weights 14 and 15.
Seberry Wallis, *Orthogonal Designs V* (1976), pp. 265, 267 and 274, records
the skew-design equivalence, the doubling result and the order-twenty-four base.

Here explicit integer matrices are checked in Lean. Skew block doubling gives
every weight below each stated order. Adding the identity gives the top weight.
-/

/- # Binary doubling of skew weighing matrices -/

namespace WeighingDoubling

/-- A skew weighing matrix of order `n` and weight `w` gives skew weighing matrices of
order `n+n` and weights `w+w` and `w+w+1`. -/
theorem double_skew {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : WeighingMatrix.IsWeighingMatrix w A) (hskew : A.transpose = -A)
    (bit : ℕ) (hbit : bit ≤ 1) :
    ∃ B : Matrix (Fin (n+n)) (Fin (n+n)) ℤ,
      WeighingMatrix.IsWeighingMatrix (w+w+bit) B ∧ B.transpose = -B := by
  have hcases : bit = 0 ∨ bit = 1 := by omega
  have hdiag (i : Fin n) : A i i = 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) hskew
    change A i i = -A i i at h
    omega
  let D : Matrix (Fin n) (Fin n) ℤ := (bit : ℤ) • 1
  let M := Matrix.fromBlocks A (A + D) (A - D) (-A)
  have hentries (i j : Fin n ⊕ Fin n) : M i j = -1 ∨ M i j = 0 ∨ M i j = 1 := by
    rcases i with i | i <;> rcases j with j | j
    case inl.inl => exact hA.1 i j
    case inr.inr => exact hA.neg.1 i j
    case inl.inr | inr.inl =>
      by_cases hij : i = j
      · subst j
        rcases hcases with h | h <;> simp [M, D, h, hdiag]
      · simpa [M, D, Matrix.natCast_apply, hij] using hA.1 i j
  have hMskew : M.transpose = -M := by
    simp [M, D, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hskew, sub_eq_add_neg,
      add_comm]
  have hsq : A * A = -((w : ℤ) • 1) := by
    apply neg_eq_iff_eq_neg.mp
    simpa only [hskew, mul_neg] using hA.2
  have hgram : M * M.transpose = ((w+w+bit : ℕ) : ℤ) • 1 := by
    rw [hMskew, mul_neg]
    dsimp only [M]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    conv_rhs =>
      rw [← Matrix.fromBlocks_one (l := Fin n) (m := Fin n), Matrix.fromBlocks_smul]
    rcases hcases with rfl | rfl <;>
      simp only [D, Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_smul, one_smul,
        add_smul, smul_zero, Matrix.fromBlocks_inj, add_zero, sub_zero, mul_add,
        mul_sub, add_mul, sub_mul, neg_mul, mul_neg, mul_one, one_mul, hsq] <;>
      repeat' first | constructor | abel
  let e : Fin (n+n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  refine ⟨M.submatrix e e, ⟨fun i j => hentries (e i) (e j), ?_⟩, ?_⟩
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hgram]
    simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.submatrix_one_equiv]
  · rw [Matrix.transpose_submatrix, hMskew]
    rfl

end WeighingDoubling

#print axioms WeighingDoubling.double_skew

namespace WeighingDoubling

open Matrix WeighingMatrix

private theorem add_identity_of_skew {n w : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsWeighingMatrix w A) (hskew : A.transpose = -A) :
    IsWeighingMatrix (w + 1) (A + 1) := by
  refine ⟨?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) hskew
      change A i i = - A i i at h
      have hzero : A i i = 0 := by omega
      simp [Matrix.add_apply, hzero]
    · simpa [Matrix.add_apply, Matrix.one_apply, hij] using hA.1 i j
  · have hcancel : A + A.transpose = 0 := by rw [hskew, add_neg_cancel]
    calc
      (A + 1) * (A + 1).transpose = A * A.transpose + (A + A.transpose) + 1 := by
        simp only [transpose_add, transpose_one, add_mul, mul_add, mul_one, one_mul]
        abel
      _ = ((w + 1 : ℕ) : ℤ) • 1 := by rw [hA.2, hcancel]; simp [Nat.cast_add, add_smul]

/-- Each binary suffix of length `r` gives a skew weighing matrix at the doubled order. -/
theorem lift_skew {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsWeighingMatrix w A) (hskew : A.transpose = -A) (r : ℕ)
    {b : ℕ} (hb : b < 2 ^ r) :
    ∃ B : Matrix (Fin (n * 2 ^ r)) (Fin (n * 2 ^ r)) ℤ,
      IsWeighingMatrix (w * 2 ^ r + b) B ∧ B.transpose = -B := by
  induction r generalizing b with
  | zero =>
      have hzero : b = 0 := by simpa using hb
      subst b
      have hn : n * 2 ^ 0 = n := by simp
      have hw : w * 2 ^ 0 + 0 = w := by simp
      rw [hn, hw]
      exact ⟨A, hA, hskew⟩
  | succ r ih =>
      have hquot : b / 2 < 2 ^ r :=
        (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [pow_succ] using hb)
      obtain ⟨B, hB, hskewB⟩ := ih hquot
      obtain ⟨C, hC, hskewC⟩ := double_skew B hB hskewB (b % 2)
        (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
      have double_mul (a : ℕ) : a * 2 ^ (r + 1) = a * 2 ^ r + a * 2 ^ r := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
      have hweight : w * 2 ^ (r + 1) + b =
          (w * 2 ^ r + b / 2) + (w * 2 ^ r + b / 2) + b % 2 := by
        rw [double_mul]
        have := Nat.mod_add_div b 2
        omega
      rw [double_mul n, hweight]
      exact ⟨C, hC, hskewC⟩

/-- A skew seed of order `n` and weight `w` gives the entire interval of weights
`w * 2 ^ r` through `(w + 1) * 2 ^ r` at order `n * 2 ^ r`. -/
theorem lift_interval {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsWeighingMatrix w A) (hskew : A.transpose = -A) (r : ℕ)
    {b : ℕ} (hb : b ≤ 2 ^ r) :
    ∃ B : Matrix (Fin (n * 2 ^ r)) (Fin (n * 2 ^ r)) ℤ,
      IsWeighingMatrix (w * 2 ^ r + b) B := by
  by_cases hlt : b < 2 ^ r
  · obtain ⟨B, hB, _⟩ := lift_skew A hA hskew r hlt
    exact ⟨B, hB⟩
  · have hp : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hprev : b - 1 < 2 ^ r := by omega
    obtain ⟨B, hB, hskewB⟩ := lift_skew A hA hskew r hprev
    have hweight : w * 2 ^ r + (b - 1) + 1 = w * 2 ^ r + b := by omega
    exact ⟨B + 1, hweight ▸ add_identity_of_skew hB hskewB⟩

/-- The skew matrices at each power-of-two order realize all weights below that order. -/
theorem skew_of_pow_two (r w : ℕ) (hw : w < 2 ^ r) :
    ∃ W : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℤ,
      IsWeighingMatrix w W ∧ W.transpose = -W := by
  have h := lift_skew (0 : Matrix (Fin 1) (Fin 1) ℤ) (isWeighingMatrix_zero 1) (by simp) r hw
  rw [one_mul] at h
  simpa only [zero_mul, zero_add] using h

/-- The power-of-two case of the weighing matrix conjecture, including the top weight.
See Geramita, Pullman and Wallis (1974), Corollaries 2 and 3. -/
theorem weighing_of_pow_two (r w : ℕ) (hw : w ≤ 2 ^ r) :
    ∃ W, IsWeighingMatrix (n := 2 ^ r) w W := by
  have h := lift_interval (0 : Matrix (Fin 1) (Fin 1) ℤ) (isWeighingMatrix_zero 1) (by simp) r hw
  rw [one_mul] at h
  simpa only [zero_mul, zero_add] using h

/-- The dyadic restriction of the actual H2, with every native hypothesis retained. -/
theorem dyadic_dense_odd (m w : ℕ) (_hm : m % 2 = 0) (_hw : w % 2 = 1)
    (_hd : 4 * (m / 2) < w) (hbound : w ≤ 4 * m) (hdyadic : ∃ r : ℕ, 4 * m = 2 ^ r) :
    ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  obtain ⟨r, hr⟩ := hdyadic
  rw [hr]
  exact weighing_of_pow_two r w (hr ▸ hbound)

#print axioms lift_skew
#print axioms lift_interval
#print axioms skew_of_pow_two
#print axioms weighing_of_pow_two
#print axioms dyadic_dense_odd

end WeighingDoubling

namespace WeighingDoubling

open Matrix WeighingMatrix

/- The four first rows specify Goethals–Seidel arrays of order twelve. The row
at weight seven is unused. The elementary integer search is in `seed_probe.py`.
Every matrix used below is checked in Lean. -/
private def seedRows : Fin 12 → Fin 4 → Fin 3 → ℤ := ![
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![1, 0, 0]],
  ![![0, 0, 0], ![1, 0, 0], ![1, 0, 0], ![1, 0, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![1, 0, -1], ![1, 1, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![1, 1, -1], ![1, 1, 0]],
  ![![0, 0, 0], ![1, 0, 0], ![1, 1, -1], ![1, 1, 0]],
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]],
  ![![0, 1, -1], ![1, 0, -1], ![1, 1, 0], ![1, 1, 0]],
  ![![0, 1, -1], ![1, 0, -1], ![1, 0, -1], ![1, 1, 1]],
  ![![0, 1, -1], ![1, 0, -1], ![1, 1, -1], ![1, 1, 1]],
  ![![0, 1, -1], ![1, 1, -1], ![1, 1, -1], ![1, 1, 1]]]

private def seedTwelve (w : Fin 12) : Matrix (Fin 12) (Fin 12) ℤ := fun i j =>
  let x := i.val % 3
  let y := j.val % 3
  let row p q := seedRows w p ⟨q % 3, Nat.mod_lt _ (by decide)⟩
  let rev p := row p (5 - y - x)
  let revTranspose p := row p (1 + x + y)
  match i.val / 3, j.val / 3 with
  | 0, 1 => rev 1
  | 0, 2 => rev 2
  | 0, 3 => rev 3
  | 1, 0 => -rev 1
  | 2, 0 => -rev 2
  | 3, 0 => -rev 3
  | 1, 2 => -revTranspose 3
  | 2, 1 => revTranspose 3
  | 1, 3 => revTranspose 2
  | 3, 1 => -revTranspose 2
  | 2, 3 => -revTranspose 1
  | 3, 2 => revTranspose 1
  | _, _ => row 0 (3 + y - x)

private def checkSkewMatrix {n : ℕ} (w : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide ((A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
      (A * A.transpose) i j = ((w : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) i j ∧
      A.transpose i j = (-A) i j)

private theorem checkSkewMatrix_sound {n w : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : checkSkewMatrix w A = true) : IsWeighingMatrix w A ∧ A.transpose = -A := by
  unfold checkSkewMatrix at h
  have row (i : Fin n) := List.all_eq_true.mp h i (List.mem_finRange i)
  have cell (i j : Fin n) :=
    of_decide_eq_true (List.all_eq_true.mp (row i) j (List.mem_finRange j))
  exact ⟨⟨fun i j => (cell i j).1, Matrix.ext fun i j => (cell i j).2.1⟩,
    Matrix.ext fun i j => (cell i j).2.2⟩

set_option maxRecDepth 12000 in
private theorem checkSeedTwelve_all (w : Fin 12) (hw : w ≠ 7) :
    checkSkewMatrix w.val (seedTwelve w) = true := by
  fin_cases w <;> first | exact (hw rfl).elim | decide

/-- Order twelve has skew weighing matrices of every weight up to eleven except seven. -/
theorem skew_of_order_twelve (w : ℕ) (hw : w < 12) (hne : w ≠ 7) :
    ∃ W : Matrix (Fin 12) (Fin 12) ℤ, IsWeighingMatrix w W ∧ W.transpose = -W := by
  let k : Fin 12 := ⟨w, hw⟩
  have hk : k ≠ 7 := fun h => hne (congrArg Fin.val h)
  exact ⟨seedTwelve k, checkSkewMatrix_sound (checkSeedTwelve_all k hk)⟩

#print axioms checkSkewMatrix_sound
#print axioms skew_of_order_twelve

end WeighingDoubling

/-
# Two skew weighing matrices of order 24

Rows and columns are indexed in eight blocks of size three. Their block difference
in the binary vector space of dimension three selects a sign mask and a ternary block.
The Gram entries are verified by summing over the 24 columns.

For the order-24 existence result, see Jennifer Seberry Wallis,
[*Orthogonal Designs V: Orders Divisible by Eight*, §4](https://documents.uow.edu.au/~jennie/WEBPDF/048_1976.pdf).
-/

namespace WeighingDoubling

private def signMask : ℕ → ℕ
  | 1 => 1
  | 2 => 3
  | 3 => 6
  | 4 => 7
  | 5 => 4
  | 6 => 5
  | 7 => 2
  | _ => 0

private def oddParity : ℕ → Bool
  | 1 | 2 | 4 | 7 => true
  | _ => false

private def exceptionalMatrix (w : ℕ) : Matrix (Fin 24) (Fin 24) ℤ := fun i j =>
  let u := i.val / 3
  let t := u ^^^ (j.val / 3)
  let block : ℤ :=
    if t = 0 then 0
    else if t ≤ 3 then (if i.val % 3 = j.val % 3 then 1 else -1)
    else if t = 4 then 1
    else if t ≤ w - 8 ∧ i.val % 3 = j.val % 3 then 1
    else 0
  if oddParity (signMask t &&& u) then -block else block

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
/-- There are skew weighing matrices of order 24 and weights 14 and 15. -/
theorem exceptional_skew_seed (w : ℕ) (hw : w = 14 ∨ w = 15) :
    ∃ W : Matrix (Fin 24) (Fin 24) ℤ,
      WeighingMatrix.IsWeighingMatrix w W ∧ W.transpose = -W := by
  refine ⟨exceptionalMatrix w, checkSkewMatrix_sound ?_⟩
  rcases hw with rfl | rfl <;> decide +kernel

end WeighingDoubling

#print axioms WeighingDoubling.exceptional_skew_seed

namespace WeighingDoubling

open Matrix WeighingMatrix

/-- The complete skew weighing family at order twenty-four, with the weights
fourteen and fifteen supplied by their separate finite certificates. -/
theorem skew_of_order_twentyFour (w : ℕ) (hw : w < 24) :
    ∃ W : Matrix (Fin 24) (Fin 24) ℤ, IsWeighingMatrix w W ∧ W.transpose = -W := by
  by_cases hexception : w = 14 ∨ w = 15
  · exact exceptional_skew_seed w hexception
  have hne : w / 2 ≠ 7 := by
    push Not at hexception
    omega
  obtain ⟨A, hA, ha⟩ := skew_of_order_twelve (w / 2) (by omega) hne
  obtain ⟨B, hB, hb⟩ := double_skew A hA ha (w % 2) (by omega)
  have h := Nat.mod_add_div w 2
  have hweight : w / 2 + w / 2 + w % 2 = w := by omega
  exact ⟨B, hweight ▸ hB, hb⟩

/-- Extending the order-24 family by binary doubling supplies every weight
below the new order with a skew witness. -/
theorem skew_of_twentyFour_times_pow_two (r w : ℕ) (hw : w < 24 * 2 ^ r) :
    ∃ W : Matrix (Fin (24 * 2 ^ r)) (Fin (24 * 2 ^ r)) ℤ,
      IsWeighingMatrix w W ∧ W.transpose = -W := by
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hq : w / 2 ^ r < 24 := (Nat.div_lt_iff_lt_mul hpos).2 hw
  obtain ⟨A, ha, hskew⟩ := skew_of_order_twentyFour (w / 2 ^ r) hq
  obtain ⟨B, hb, hB⟩ := lift_skew A ha hskew r (Nat.mod_lt w hpos)
  have hweight : (w / 2 ^ r) * 2 ^ r + w % 2 ^ r = w := by
    rw [Nat.add_comm, Nat.mul_comm (w / 2 ^ r)]
    exact Nat.mod_add_div w (2 ^ r)
  exact ⟨B, hweight ▸ hb, hB⟩

/-- The weighing matrix conjecture holds in every order `24 * 2 ^ r`.
See Seberry Wallis (1976), *Orthogonal Designs V*, §4 for the known order-24
existence theorem. The witnesses here use finite seeds and skew doubling. -/
theorem weighing_of_twentyFour_times_pow_two (r w : ℕ) (hw : w ≤ 24 * 2 ^ r) :
    ∃ W, IsWeighingMatrix (n := 24 * 2 ^ r) w W := by
  by_cases hlt : w < 24 * 2 ^ r
  · obtain ⟨W, hW, _⟩ := skew_of_twentyFour_times_pow_two r w hlt
    exact ⟨W, hW⟩
  · have hpos : 0 < 24 * 2 ^ r := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have hlt' : w - 1 < 24 * 2 ^ r := by omega
    obtain ⟨W, hW, hs⟩ := skew_of_twentyFour_times_pow_two r (w - 1) hlt'
    exact ⟨W + 1, (show w - 1 + 1 = w by omega) ▸ add_identity_of_skew hW hs⟩

/-- The exact R1.H2 on either family of orders obtained from the verified seeds. -/
theorem dense_odd_of_proved_order (m w : ℕ) (hm : m % 2 = 0) (ho : w % 2 = 1)
    (hd : 4 * (m / 2) < w) (hb : w ≤ 4 * m)
    (horder : (∃ r : ℕ, 4 * m = 2 ^ r) ∨ ∃ r : ℕ, 4 * m = 24 * 2 ^ r) :
    ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  rcases horder with h | ⟨r, hr⟩
  · exact dyadic_dense_odd m w hm ho hd hb h
  · rw [hr]
    exact weighing_of_twentyFour_times_pow_two r w (hr ▸ hb)

/-- Only orders outside the two proved families are needed for the actual R1.H2. -/
theorem dense_odd_iff_remaining_orders : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1.H2 ↔
    ∀ m w : ℕ, m % 2 = 0 → w % 2 = 1 → 4 * (m / 2) < w → w ≤ 4 * m →
      (∀ r : ℕ, 4 * m ≠ 2 ^ r) → (∀ r : ℕ, 4 * m ≠ 24 * 2 ^ r) →
      ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  constructor
  · intro h m w hm ho hd hb _ _
    exact h m w hm ho hd hb
  · intro remaining m w hm ho hd hb
    by_cases h : (∃ r : ℕ, 4 * m = 2 ^ r) ∨ ∃ r : ℕ, 4 * m = 24 * 2 ^ r
    · exact dense_odd_of_proved_order m w hm ho hd hb h
    · exact remaining m w hm ho hd hb
        (fun r hr => h (Or.inl ⟨r, hr⟩)) (fun r hr => h (Or.inr ⟨r, hr⟩))

#print axioms skew_of_order_twentyFour
#print axioms skew_of_twentyFour_times_pow_two
#print axioms weighing_of_twentyFour_times_pow_two
#print axioms dense_odd_of_proved_order
#print axioms dense_odd_iff_remaining_orders

end WeighingDoubling
