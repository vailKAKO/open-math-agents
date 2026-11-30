import Erdos207Pasch

/-! Reopen the compiled research file and compare its public methods to the source consumer. -/

#print axioms E207Pasch.binaryLines
#print axioms E207Pasch.line_mem
#print axioms E207Pasch.binary_design
#print axioms E207Pasch.spreadsToThree
#print axioms E207Pasch.pasch_of_lines
#print axioms E207Pasch.binary_order
#print axioms E207Pasch.pasch_every_dimension
#print axioms E207Pasch.cofinal_countermodels
#print axioms E207Pasch.SpreadsAt
#print axioms E207Pasch.universal_spreading_iff
#print axioms E207Pasch.not_H2

example : OMA.R_Erdos207_erdos_207_R1.H2 ↔
    ∀ g : ℕ, 2 ≤ g → E207Pasch.SpreadsAt g := Iff.rfl

example : OMA.R_Erdos207_erdos_207_R1.H1 → OMA.R_Erdos207_erdos_207_R1.H2 →
    type_of% @Erdos207.erdos_207 := OMA.R_Erdos207_erdos_207_R1.main

example : ¬ OMA.R_Erdos207_erdos_207_R1.H2 := E207Pasch.not_H2

example : E207Pasch.SpreadsAt 3 := (E207Pasch.universal_spreading_iff 3).2 (by decide)

example : ¬ E207Pasch.SpreadsAt 4 := fun h => by
  have impossible := (E207Pasch.universal_spreading_iff 4).mp h
  omega

example : ∃ E ⊆ E207Pasch.binaryLines 7, E.card = 4 ∧ (E.biUnion id).card = 6 :=
  E207Pasch.pasch_every_dimension 3 (by decide)
