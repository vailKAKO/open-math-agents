import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1

/-! Literal controls for the two order-statistic cutoffs and the original existential witness. -/

namespace Max160Controls
open Finset

def lowThird : Finset ℕ := {100,101,102,103,104,105,128,156,160}
def lowFourth : Finset ℕ := {98,99,100,101,102,116,129,156,160}
def bothEqual : Finset ℕ := {98,99,100,101,102,117,129,156,160}
def twoWitnesses : Finset ℕ := {100,101,102,103,104,105,156,159,160}

def numericInput (A : Finset ℕ) : Prop :=
  A ⊆ Icc 1 160 ∧ 160 ∈ A ∧ A.card = 9 ∧
  87381 ≤ (∑ a ∈ A, a ^ 2) ∧ 511 ≤ A.sum id ∧ 2 ≤ (A.filter (96 ≤ ·)).card

theorem lower_boundary :
    numericInput lowThird ∧ 156 ∈ lowThird.erase 160 ∧
    (((lowThird.erase 160).erase 156).filter (129 ≤ ·)).card = 0 ∧
    (((lowThird.erase 160).erase 156).filter (117 ≤ ·)).card = 1 := by
  unfold numericInput lowThird
  decide +kernel

theorem fourth_boundary :
    numericInput lowFourth ∧
    (((lowFourth.erase 160).erase 156).filter (129 ≤ ·)).card = 1 ∧
    (((lowFourth.erase 160).erase 156).filter (117 ≤ ·)).card = 1 := by
  unfold numericInput lowFourth
  decide +kernel

theorem both_cutoffs_met :
    numericInput bothEqual ∧
    (((bothEqual.erase 160).erase 156).filter (129 ≤ ·)).card = 1 ∧
    (((bothEqual.erase 160).erase 156).filter (117 ≤ ·)).card = 2 ∧
    ({98,101} : Finset ℕ).sum id = ({99,100} : Finset ℕ).sum id := by
  unfold numericInput bothEqual
  decide +kernel

theorem existential_witness_is_not_unique :
    numericInput twoWitnesses ∧ 156 ∈ twoWitnesses.erase 160 ∧ 159 ∈ twoWitnesses.erase 160 ∧
    159 ∈ (twoWitnesses.erase 160).erase 156 ∧
    ({100,103} : Finset ℕ) ⊆ twoWitnesses ∧ ({101,102} : Finset ℕ) ⊆ twoWitnesses ∧
    ({100,103} : Finset ℕ) ≠ {101,102} ∧
    ({100,103} : Finset ℕ).sum id = ({101,102} : Finset ℕ).sum id := by
  unfold numericInput twoWitnesses
  decide +kernel

#print axioms lower_boundary
#print axioms fourth_boundary
#print axioms both_cutoffs_met
#print axioms existential_witness_is_not_unique

end Max160Controls
