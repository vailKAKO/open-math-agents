import WilfLargeEmbedding
import Lean

/-! Independent review of the frozen Wilf proof. -/

namespace EndpointAudit

open Lean Elab Command WilfLargeEmbedding WilfNumericalSemigroupConjecture


example (S : AddSubmonoid ℕ) : multiplicity S = sInf {x : ℕ | 0 < x ∧ x ∈ S} := rfl

example : ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ 2 * S.embeddingDim →
    S.conductor ≤ S.embeddingDim * sporadicCount S :=
  @wilf_of_multiplicity_le_twice_embeddingDim

example : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.H2 ↔ ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    S.conductor ≤ S.embeddingDim * sporadicCount S := Iff.rfl

example : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.H2 ↔ ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    2 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    S.conductor ≤ S.embeddingDim * sporadicCount S :=
  large_multiplicity_leaf_iff_complement

example : (∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    2 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    S.conductor ≤ S.embeddingDim * sporadicCount S) → OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.H2 :=
  large_multiplicity_leaf_from_complement

#print axioms WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture
#print axioms WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three
#print axioms OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.main
#print axioms OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.H2
#print axioms wilf_of_multiplicity_le_twice_embeddingDim
#print axioms large_multiplicity_leaf_from_complement
#print axioms large_multiplicity_leaf_iff_complement

private partial def closure (env : Environment) (todo : List Name) (seen : NameSet) :
    Except Name NameSet := do
  match todo with
  | [] => return seen
  | n :: tail =>
    if seen.contains n then return ← closure env tail seen
    let some ci := env.find? n | throw n
    return ← closure env (ci.getUsedConstantsAsSet.toList ++ tail) (seen.insert n)

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless !env.header.moduleNames.contains `AcceptedDonor do throwError "unexpected donor import"
  let written := #[(false, `WilfLargeEmbedding.multiplicity),
    (false, `WilfLargeEmbedding.decomposable),
    (false, `WilfLargeEmbedding.apery),
    (false, `WilfLargeEmbedding.positiveApery),
    (false, `WilfLargeEmbedding.decomposableApery),
    (false, `WilfLargeEmbedding.multiplicity_spec),
    (false, `WilfLargeEmbedding.multiplicity_le),
    (false, `WilfLargeEmbedding.mem_apery_iff),
    (false, `WilfLargeEmbedding.apery_lt),
    (false, `WilfLargeEmbedding.mem_positiveApery_iff),
    (false, `WilfLargeEmbedding.apery_le_of_same_residue),
    (false, `WilfLargeEmbedding.residue_inj),
    (false, `WilfLargeEmbedding.exists_apery_of_residue),
    (false, `WilfLargeEmbedding.apery_card),
    (false, `WilfLargeEmbedding.zero_mem_apery),
    (false, `WilfLargeEmbedding.positiveApery_card),
    (false, `WilfLargeEmbedding.multiplicity_indecomposable),
    (false, `WilfLargeEmbedding.embeddingDim_eq_apery_atoms),
    (false, `WilfLargeEmbedding.decomposable_card),
    (false, `WilfLargeEmbedding.apery_of_add_mem_apery),
    (false, `WilfLargeEmbedding.decomposable_apery_witness),
    (false, `WilfLargeEmbedding.sporadics),
    (false, `WilfLargeEmbedding.mem_sporadics),
    (false, `WilfLargeEmbedding.card_sporadics),
    (false, `WilfLargeEmbedding.columnBefore),
    (false, `WilfLargeEmbedding.columnBefore_remainder),
    (false, `WilfLargeEmbedding.columnBefore_quotient_lt),
    (false, `WilfLargeEmbedding.columnBefore_mem_submonoid),
    (false, `WilfLargeEmbedding.card_columnBefore),
    (false, `WilfLargeEmbedding.columnBefore_disjoint),
    (true, `WilfLargeEmbedding.card_columnBefore_triple),
    (false, `WilfLargeEmbedding.threeColumns),
    (false, `WilfLargeEmbedding.card_threeColumns),
    (false, `WilfLargeEmbedding.mem_threeColumns_remainders),
    (false, `WilfLargeEmbedding.mem_threeColumns_tail),
    (true, `WilfLargeEmbedding.columnBefore_subset_whole_blocks),
    (true, `WilfLargeEmbedding.columnBefore_subset_last_block),
    (false, `WilfLargeEmbedding.threeColumns_subset_sporadics),
    (false, `WilfLargeEmbedding.extendedColumns),
    (false, `WilfLargeEmbedding.card_extendedColumns),
    (false, `WilfLargeEmbedding.extendedColumns_subset_sporadics),
    (false, `WilfLargeEmbedding.extendedColumns_count_le_sporadicCount),
    (true, `WilfLargeEmbedding.PeakCounting.peak),
    (true, `WilfLargeEmbedding.PeakCounting.count_peaks),
    (false, `WilfLargeEmbedding.peak),
    (false, `WilfLargeEmbedding.wilf_of_few_decomposables),
    (true, `WilfLargeEmbedding.quotient_bound),
    (true, `WilfLargeEmbedding.quotient_sum_bound),
    (true, `WilfLargeEmbedding.remainder_sum_lt_of_quotient_sum_eq),
    (true, `WilfLargeEmbedding.bound_from_two_full_counts),
    (true, `WilfLargeEmbedding.bound_from_two_counts_and_tail),
    (true, `WilfLargeEmbedding.pred_conductor_not_mem),
    (true, `WilfLargeEmbedding.wilf_with_many_decomposables),
    (false, `WilfLargeEmbedding.wilf_of_multiplicity_le_twice_embeddingDim),
    (false, `WilfLargeEmbedding.large_multiplicity_leaf_from_complement),
    (false, `WilfLargeEmbedding.large_multiplicity_leaf_iff_complement)]
  for (isPrivate, userName) in written do
    let name := if isPrivate then mkPrivateNameCore `WilfLargeEmbedding userName else userName
    unless (env.find? name).isSome do throwError "missing declaration {name}"
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do throwError "{name} uses {axioms}"
    logInfo m!"DECL_AXIOMS {name} {axioms}"
  let forbidden := #[`sorryAx, `WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture,
    `WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three,
    `OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.H1,
    `OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.main]
  for finalName in #[`WilfLargeEmbedding.wilf_of_multiplicity_le_twice_embeddingDim,
      `WilfLargeEmbedding.large_multiplicity_leaf_from_complement,
      `WilfLargeEmbedding.large_multiplicity_leaf_iff_complement] do
    let .ok deps := closure env [finalName] {} | throwError "Incomplete closure"
    for name in forbidden do
      if deps.contains name then throwError "{finalName} reaches {name}"
    let axioms ← collectAxioms finalName
    unless axioms.size == 3 && allowed.all axioms.contains do throwError "Unexpected axiom set"
    let names := (deps.toArray.map (·.toString)).qsort (· < ·)
    liftIO <| IO.FS.writeFile ("audits/" ++ finalName.toString ++ ".txt") (String.intercalate "\n" names.toList)
    logInfo m!"ENDPOINT {finalName} reachable={names.size} axioms={axioms}"

end EndpointAudit
