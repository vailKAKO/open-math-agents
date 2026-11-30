import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1

/-! Control from the nine-element construction with maximum 161. -/

namespace Max160Positive
open Finset

def witness : Finset ℕ := {77,117,137,148,154,157,159,160,161}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem subset_sums_distinct :
    witness.card = 9 ∧ witness.max' (by decide) = 161 ∧
    (witness.powerset.image (fun S => S.sum id)).card = 512 := by
  decide +kernel

#print axioms subset_sums_distinct
end Max160Positive
