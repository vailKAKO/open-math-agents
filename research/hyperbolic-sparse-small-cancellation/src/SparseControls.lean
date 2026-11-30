import SparseSmallCancellation

/-! Controls for the native sparsity assumption and for a permitted single shared tag. -/

namespace SparseControls

open SparsePresentation SparseSmallCancellation

private def sameTags (_ : Bool) (j : Fin 32) := j

private def differentAtStart (r : Bool) (j : Fin 32) : Multiplicative (ZMod 3) :=
  if r && decide (j = 0) then Multiplicative.ofAdd 2 else Multiplicative.ofAdd 1

theorem duplicated_tags_without_meet :
    (∀ r, Function.Injective (sameTags r)) ∧ (∀ r j, differentAtStart r j ≠ 1) ∧
    ¬ ∃ (Q : Type) (_ : Group Q) (_ : Group.IsHyperbolic Q)
      (e : Fin 32 → Multiplicative (ZMod 3) →* Q),
      (∀ v, Function.Injective (e v)) ∧ (⨆ v, (e v).range) = ⊤ ∧
        ∀ r, (List.ofFn fun j => e (sameTags r j) (differentAtStart r j)).prod = 1 := by
  refine ⟨fun _ _ _ h => h, ?_, ?_⟩
  · intro r j
    unfold differentAtStart
    split <;> decide
  · rintro ⟨Q, hQ, _, e, hE, _, hRel⟩
    let _ : Group Q := hQ
    have hbad := repeated_tail_forces_collision sameTags differentAtStart false true rfl
      (by decide) (fun _ => rfl) (fun j => by simp [differentAtStart, Fin.succ_ne_zero])
    exact hbad (canonical_injective_of_relations sameTags differentAtStart e hE hRel _)

private def oneCommonTag (r : Bool) (j : Fin 32) : Fin 63 :=
  if r && decide (j ≠ 0) then ⟨31 + j.val, by omega⟩ else ⟨j.val, by omega⟩

private theorem oneCommonTag_injective (r : Bool) : Function.Injective (oneCommonTag r) := by
  intro j k h
  cases r
  · apply Fin.ext
    simpa [oneCommonTag] using congrArg (fun z : Fin 63 => z.val) h
  · by_cases hj : j = 0 <;> by_cases hk : k = 0
    · rw [hj, hk]
    · have hh : (0 : ℕ) = 31 + k.val := by
        simpa [oneCommonTag, hj, hk] using congrArg Fin.val h
      omega
    · have hh : 31 + j.val = (0 : ℕ) := by
        simpa [oneCommonTag, hj, hk] using congrArg Fin.val h
      omega
    · have hh : 31 + j.val = 31 + k.val := by
        simpa [oneCommonTag, hj, hk] using congrArg Fin.val h
      exact Fin.ext (Nat.add_left_cancel hh)

private theorem oneCommonTag_across {j k : Fin 32}
    (h : oneCommonTag false j = oneCommonTag true k) : j = 0 ∧ k = 0 := by
  by_cases hk : k = 0
  · subst k
    refine ⟨Fin.ext ?_, rfl⟩
    simpa [oneCommonTag] using congrArg (fun z : Fin 63 => z.val) h
  · have hh : j.val = 31 + k.val := by simpa [oneCommonTag, hk] using congrArg Fin.val h
    omega

theorem one_common_tag_satisfies_criterion :
    oneCommonTag false 0 = oneCommonTag true 0 ∧
    SatisfiesCPrimeOneSixth (relator oneCommonTag (fun _ _ => (Multiplicative.ofAdd (1 : ZMod 3)))) := by
  refine ⟨rfl, sparse_relators_satisfy_CPrimeOneSixth _ _ oneCommonTag_injective (fun _ _ => by decide) ?_⟩
  intro r s j k u v hjk h₁ h₂
  cases r <;> cases s
  · rfl
  · exact (hjk ((oneCommonTag_across h₁).1.trans (oneCommonTag_across h₂).1.symm)).elim
  · exact (hjk ((oneCommonTag_across h₁.symm).2.trans (oneCommonTag_across h₂.symm).2.symm)).elim
  · rfl

end SparseControls

#print axioms SparseControls.duplicated_tags_without_meet
#print axioms SparseControls.one_common_tag_satisfies_criterion
