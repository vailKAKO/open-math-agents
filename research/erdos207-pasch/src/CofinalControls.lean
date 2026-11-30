import Erdos207Pasch

/-! Check strict thresholds and the first failing parameter on the same design. -/

namespace E207ThresholdAudit

/-- The binary design of a specified order is a countermodel strictly past the threshold. -/
theorem fixedDesignBeyond (T : ℕ) :
    let n := 2 ^ (2 * T + 3) - 1
    T < n ∧ n % 6 = 1 ∧ (E207Pasch.binaryLines n).IsBlockDesign 2 3 ∧
      ∃ E ⊆ E207Pasch.binaryLines n, E.card = 4 ∧ (E.biUnion id).card = 6 := by
  dsimp only
  obtain ⟨m, hm, hlarge⟩ := E207Pasch.binary_order T
  exact ⟨by omega, by omega, E207Pasch.binary_design _,
    E207Pasch.pasch_every_dimension _ (by omega)⟩

/-- One and the same design obeys the full bound through three and violates it at four. -/
theorem sameDesignAtThreeAndFour (T : ℕ) :
    ∃ n : ℕ, T < n ∧ n % 6 = 1 ∧ ∃ H : Finset (Finset (Fin n)),
      H.IsBlockDesign 2 3 ∧
      (∀ F ⊆ H, 2 ≤ F.card → F.card ≤ 3 → F.card + 3 ≤ (F.biUnion id).card) ∧
      ∃ E ⊆ H, E.card = 4 ∧ (E.biUnion id).card < E.card + 3 := by
  obtain ⟨n, hn, hmod, H, hH, E, hE, four, six⟩ := E207Pasch.cofinal_countermodels (T + 1)
  refine ⟨n, by omega, hmod, H, hH, ?_, E, hE, four, by omega⟩
  exact fun F hF lo hi => E207Pasch.spreadsToThree H hH F hF lo hi

/-- The characterization includes the two parameters excluded by the registered `2 ≤ g`. -/
theorem vacuousParameters : E207Pasch.SpreadsAt 0 ∧ E207Pasch.SpreadsAt 1 :=
  ⟨(E207Pasch.universal_spreading_iff 0).2 (by decide),
   (E207Pasch.universal_spreading_iff 1).2 (by decide)⟩

#print axioms E207ThresholdAudit.fixedDesignBeyond
#print axioms E207ThresholdAudit.sameDesignAtThreeAndFour
#print axioms E207ThresholdAudit.vacuousParameters

end E207ThresholdAudit
