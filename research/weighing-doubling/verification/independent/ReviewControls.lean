import WeighingDoubling

/-! Independent checks of strict skewness, native weights, malformed matrices, and the consumer. -/

namespace WeighingReview
open Matrix WeighingMatrix WeighingDoubling Lean
open scoped BigOperators

/-- Every skew witness of positive order necessarily misses the top weight. -/
theorem skew_weight_lt_order {n w : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsWeighingMatrix w A) (hs : A.transpose = -A) : w < n := by
  let i : Fin n := ⟨0, hn⟩
  have hd := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) hs
  change A i i = -A i i at hd
  have hz : A i i = 0 := by omega
  have hrow := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) hA.2
  have norm : (∑ j : Fin n, A i j * A i j) = (w : ℤ) := by
    simpa [Matrix.mul_apply] using hrow
  have strict : (∑ j : Fin n, A i j * A i j) < ∑ _j : Fin n, (1 : ℤ) := by
    apply Finset.sum_lt_sum
    · intro j _
      rcases hA.1 i j with h | h | h <;> simp [h]
    · exact ⟨i, Finset.mem_univ _, by simp [hz]⟩
  rw [norm] at strict
  have h : (w : ℤ) < n := by simpa using strict
  exact_mod_cast h

theorem zero_and_top :
    (∃ A : Matrix (Fin 1) (Fin 1) ℤ, IsWeighingMatrix 0 A ∧ A.transpose = -A) ∧
    (∃ A : Matrix (Fin 1) (Fin 1) ℤ, IsWeighingMatrix 1 A) ∧
    (∃ A : Matrix (Fin 24) (Fin 24) ℤ, IsWeighingMatrix 23 A ∧ A.transpose = -A) ∧
    (∃ A : Matrix (Fin 48) (Fin 48) ℤ, IsWeighingMatrix 48 A) ∧
    ¬ ∃ A : Matrix (Fin 48) (Fin 48) ℤ, IsWeighingMatrix 48 A ∧ A.transpose = -A := by
  refine ⟨skew_of_pow_two 0 0 (by decide), weighing_of_pow_two 0 1 (by decide),
    skew_of_order_twentyFour 23 (by decide), weighing_of_twentyFour_times_pow_two 1 48 (by decide), ?_⟩
  rintro ⟨A,hA,hs⟩
  exact (Nat.lt_irrefl 48) (skew_weight_lt_order (by decide) A hA hs)

/-- In the native definition the positive-order restriction above is necessary. -/
theorem empty_has_arbitrary_weight (w : ℕ) : IsWeighingMatrix (n := 0) w 0 := by
  exact ⟨fun i => Fin.elim0 i, Matrix.ext fun i => Fin.elim0 i⟩

private def sameSigns : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
private def oversized : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -2, 0]

/-- Incorrect signs can give the right Gram matrix without skewness. -/
theorem same_signs_control : IsWeighingMatrix 1 sameSigns ∧ sameSigns.transpose ≠ -sameSigns := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    have bad := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
    norm_num [sameSigns, Matrix.transpose_apply] at bad

/-- Skewness and the specified Gram matrix alone still admit nonternary matrices. -/
theorem entry_range_control : oversized.transpose = -oversized ∧
    oversized * oversized.transpose = (4 : ℤ) • 1 ∧ ¬ IsWeighingMatrix 4 oversized := by
  refine ⟨?_, ?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    have bad := h.1 0 1
    norm_num [oversized] at bad

/-- A native dense odd case outside both completed order families. -/
theorem remaining_input : (10 : ℕ) % 2 = 0 ∧ (21 : ℕ) % 2 = 1 ∧
    4 * ((10 : ℕ) / 2) < 21 ∧ (21 : ℕ) ≤ 4 * 10 ∧
    (∀ r : ℕ, 4 * 10 ≠ 2 ^ r) ∧ (∀ r : ℕ, 4 * 10 ≠ 24 * 2 ^ r) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro r h
    have d : 5 ∣ 2 ^ r := h ▸ (by decide : 5 ∣ (4 : ℕ) * 10)
    exact (by decide : ¬ 5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow d)
  · intro r h
    have d : 24 ∣ (4 : ℕ) * 10 := ⟨2 ^ r, h⟩
    exact (by decide : ¬ 24 ∣ (4 : ℕ) * 10) d

/-- Both uncovered inputs to the actual registered reducer remain explicit. -/
theorem conditional_original (hOdd : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1.H1)
    (rest : ∀ m w : ℕ, m % 2 = 0 → w % 2 = 1 → 4 * (m / 2) < w → w ≤ 4 * m →
      (∀ r : ℕ, 4 * m ≠ 2 ^ r) → (∀ r : ℕ, 4 * m ≠ 24 * 2 ^ r) →
      ∃ W, IsWeighingMatrix (n := 4 * m) w W) : type_of% @WeighingMatrix.weighing_matrix_conjecture :=
  OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1.main hOdd (dense_odd_iff_remaining_orders.mpr rest)

#print axioms skew_weight_lt_order
#print axioms zero_and_top
#print axioms empty_has_arbitrary_weight
#print axioms same_signs_control
#print axioms entry_range_control
#print axioms remaining_input
#print axioms conditional_original

private def origin (env : Environment) (n : Name) : Name :=
  (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous

private def project (n : Name) : Bool :=
  [`FormalConjectures.Wikipedia.WeighingMatrix, `OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1,
   `WeighingDoubling].contains n

private partial def walk (env : Environment) (queue : List Name) (seen : NameSet := {}) : NameSet :=
  match queue with
  | [] => seen
  | k :: rest =>
    if seen.contains k then walk env rest seen
    else if project (origin env k) then
      match env.checked.get.find? k with
      | some ci => walk env (ci.getUsedConstantsAsSet.toList ++ rest) (seen.insert k)
      | none => panic! "Missing checked project declaration"
    else walk env rest (seen.insert k)

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let goals := [ `WeighingDoubling.weighing_of_pow_two, `WeighingDoubling.weighing_of_twentyFour_times_pow_two,
    `WeighingDoubling.dense_odd_iff_remaining_orders ]
  for root in goals do
    let visited := walk env [root]
    let expected := if root == goals[0]! then [`WeighingDoubling.lift_interval,`WeighingMatrix.isWeighingMatrix_zero] else
      [`WeighingDoubling.skew_of_order_twentyFour,`WeighingDoubling.skew_of_order_twelve,`WeighingDoubling.exceptional_skew_seed]
    for k in expected ++ [`WeighingDoubling.double_skew,`WeighingDoubling.lift_skew,`WeighingMatrix.IsWeighingMatrix] do
      unless visited.contains k do throwError "{root} missing {k}"
    if root == goals[2]! then
      unless visited.contains (`OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1.H2) do throwError "Missing actual H2"
    for k in visited do
      if (`WeighingMatrix.weighing_matrix_conjecture).isPrefixOf k || k == `sorryAx || k == `Lean.ofReduceBool then
        throwError "{root} unexpectedly uses {k}"
      if project (origin env k) then
        if let some (.axiomInfo _) := env.checked.get.find? k then throwError "Unproved project declaration {k}"
        logInfo m!"WEIGH_DEP {root} {origin env k} {k}"

end WeighingReview
