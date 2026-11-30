import Erdos207Pasch

/-! Exact registered statement, actual consumer, and independent finite controls. -/

open Finset

namespace IndependentE207

theorem exactH2Body : OMA.R_Erdos207_erdos_207_R1.H2 =
    (∀ g : ℕ, 2 ≤ g → E207Pasch.SpreadsAt g) := rfl

theorem actualConsumer (availability : OMA.R_Erdos207_erdos_207_R1.H1)
    (spreading : OMA.R_Erdos207_erdos_207_R1.H2) :
    type_of% @Erdos207.erdos_207 :=
  OMA.R_Erdos207_erdos_207_R1.main availability spreading

theorem exactNegation : ¬ OMA.R_Erdos207_erdos_207_R1.H2 := E207Pasch.not_H2

private def tightPair : Finset (Finset (Fin 7)) := {{0, 1, 2}, {0, 3, 4}}

private def tightTriple : Finset (Finset (Fin 7)) := {{0, 1, 2}, {0, 3, 4}, {1, 4, 6}}

theorem exactSmallBounds :
    tightPair ⊆ E207Pasch.binaryLines 7 ∧ tightPair.card = 2 ∧
    (tightPair.biUnion id).card = 5 ∧ tightTriple ⊆ E207Pasch.binaryLines 7 ∧
    tightTriple.card = 3 ∧ (tightTriple.biUnion id).card = 6 := by
  decide +kernel

-- Truncating the labels can remove the unique third point. The pair of labels
-- 3 and 4 has XOR 7, outside the six-label range.
theorem sixLabelsFail : ¬ (E207Pasch.binaryLines 6).IsBlockDesign 2 3 := by
  intro design
  let pair : Finset (Fin 6) := {2, 3}
  obtain ⟨e, he, _⟩ := design.2 pair (by decide +kernel)
  have he' : e ∈ (E207Pasch.binaryLines 6).filter (pair ⊆ ·) := mem_filter.mpr he
  have hzero : (E207Pasch.binaryLines 6).filter (pair ⊆ ·) = ∅ := by decide +kernel
  rw [hzero] at he'
  exact (notMem_empty e) he'

theorem dimensionTwoHasOneBlock : (E207Pasch.binaryLines 3).card = 1 := by
  decide +kernel

theorem residueThreeExample :
    15 % 6 = 3 ∧ ∃ E ⊆ E207Pasch.binaryLines 15, E.card = 4 ∧ (E.biUnion id).card = 6 :=
  ⟨by decide, E207Pasch.pasch_every_dimension 4 (by decide)⟩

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
#print axioms exactH2Body
#print axioms actualConsumer
#print axioms exactNegation
#print axioms exactSmallBounds
#print axioms sixLabelsFail
#print axioms dimensionTwoHasOneBlock
#print axioms residueThreeExample

end IndependentE207
