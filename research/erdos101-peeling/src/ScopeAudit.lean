import PeelingCounterexample

/-! Audit the exact counterexample, its consumer and the missing no-five hypothesis. -/

namespace Erdos101Peeling

open EuclideanGeometry Finset
open scoped Classical

/-- Scope control for the parent call, which imposes a separate no-five premise. -/
theorem witness_has_five_collinear :
    ¬ NonCollinearFor 5 ((Finset.univ.biUnion parts : Finset ℝ²) : Set ℝ²) := by
  intro hNC
  let T := (Finset.range 5).image (fun k => natPoint 0 (400000 + 100 * k))
  have hTcard : T.card = 5 := by
    have hinj : Function.Injective (fun k : ℕ => natPoint 0 (400000 + 100 * k)) := by
      intro k l h
      have hy := congrArg (fun p : ℝ² => p 1) h
      simp only [natPoint, point_one] at hy
      exact_mod_cast (show 400000 + 100 * k = 400000 + 100 * l → k = l by omega)
        ((Nat.cast_inj (R := ℝ)).mp hy)
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : T ⊆ (Finset.univ.biUnion parts : Finset ℝ²) := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨4, Finset.mem_univ _, ?_⟩⟩
    rw [bandPoints, if_neg (by decide : (4 : Fin 5).val ≠ (0 : Fin 4).val)]
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (by decide)), ?_⟩
    norm_num [track]
  apply hNC T (Finset.coe_subset.mpr hsub) T.finite_toSet (by simpa using hTcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨point 0 0, point 0 1, ?_⟩
  intro p hp
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  refine ⟨(400000 + 100 * k : ℕ), ?_⟩
  ext i
  fin_cases i <;> simp [natPoint, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply]

end Erdos101Peeling

#print axioms Erdos101Peeling.parts_ordered
#print axioms Erdos101Peeling.witness_has_five_collinear
#print axioms Erdos101Peeling.exact_counterexample

#print axioms Erdos101Peeling.mergedConsumer
#print axioms Erdos101Peeling.contradiction_of_private_points
