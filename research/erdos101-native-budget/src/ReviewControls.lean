import Erdos101NativeRepair.ExactConsumer

/-! Independent tests of the explicit hypotheses, trace size and the conditional final consumer. -/

namespace E101NativeAudit
open EuclideanGeometry Finset Lean
open scoped Classical

/-- At zero the all-empty configuration has total budget zero but the strict target reads 0 < 0. -/
theorem zeroOrderStrictBoundary :
    let B : Fin 4 → Finset ℝ² := fun _ => ∅
    let sec := fun i j : Fin 4 => Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B i) (B j)
    (0 : ℝ) < 1 ∧ (Finset.univ.biUnion B).card = 0 ∧
      ¬ (((sec 0 1 ∩ sec 2 3).card : ℝ) < (1 ^ 5 / 512 : ℝ) * (0 : ℝ) ^ 2) := by
  simp
  ext p
  simp

/-- Disjoint four singleton parts meet four separate size-one caps and have union size four. -/
theorem perPartBudgetDoesNotBoundUnion :
    let B := fun i : Fin 4 => ({i} : Finset (Fin 4))
    (∀ i, (B i).card ≤ 1) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (Finset.univ.biUnion B).card = 4 := by decide +kernel

/-- A bound on all separately capped strips can be restricted to the actual sum-budget input. -/
theorem fullSecantBoundRestricts (full : OMA.R_Erdos101_erdos_101_R37_H2_R2.H2) :
    Erdos101NativeRepair.BudgetedSecantBound := by
  intro ρ hp M
  obtain ⟨N, bound⟩ := full ρ hp M
  exact ⟨N, fun n hn B sizes _ order cap hered => bound n hn B sizes order cap hered⟩

/-- Disjoint singleton traces identify four *distinct* representatives and every trace point. -/
theorem fourTracePoints (B : Fin 4 → Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (trace : ∀ i, ((B i).filter (fun p => p ∈ L)).card = 1) :
    ∃ f : Fin 4 ↪ ℝ², (∀ i, f i ∈ B i ∧ f i ∈ L) ∧
      (Finset.univ.biUnion B).filter (fun p => p ∈ L) = Finset.univ.map f := by
  classical
  choose f hf using fun i => Finset.card_eq_one.mp (trace i)
  have hit (i : Fin 4) : f i ∈ B i ∧ f i ∈ L := by
    apply Finset.mem_filter.mp
    rw [hf i]
    exact Finset.mem_singleton_self _
  have injective : Function.Injective f := by
    intro i j heq
    by_contra ne
    exact Finset.disjoint_left.mp (disj i j ne) (hit i).1 (heq ▸ (hit j).1)
  let e : Fin 4 ↪ ℝ² := ⟨f, injective⟩
  refine ⟨e, hit, ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨hB, hL⟩ := Finset.mem_filter.mp hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hB
    have one : p ∈ (B i).filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hi, hL⟩
    rw [hf i] at one
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, (Finset.mem_singleton.mp one).symm⟩
  · intro hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hit i).1⟩, (hit i).2⟩

/-- Positive density and positive order prevent the peeling conclusion from using an empty line family. -/
theorem retainedPositiveTraces (c : ℝ) (n : ℕ) (B : Fin 4 → Finset ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²)) (hc : 0 < c) (hn : 1 ≤ n)
    (budget : (Finset.univ.biUnion B).card ≤ n)
    (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (rain : ∀ L ∈ A, L ∈ linesWithPointsFor 4 ((Finset.univ.biUnion B : Finset ℝ²) : Set ℝ²) ∧
      ∀ i, ((B i).filter (fun p => p ∈ L)).card = 1)
    (many : c * (n : ℝ) ^ 2 ≤ (A.card : ℝ)) :
    ∃ (U : Fin 4 → Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)), F.Nonempty ∧ F ⊆ A ∧
      (∀ i, U i ⊆ B i) ∧ ∀ L ∈ F, ∃ f : Fin 4 ↪ ℝ², (∀ i, f i ∈ U i ∧ f i ∈ L) ∧
        (Finset.univ.biUnion U).filter (fun p => p ∈ L) = Finset.univ.map f := by
  classical
  obtain ⟨U,F,hUB,hFA,hFrain,hmass,_,_⟩ := Erdos101NativeRepair.native_peeling c n B A hc hn budget disj rain many
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have positive : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hmass
  refine ⟨U, F, Finset.card_pos.mp (by exact_mod_cast positive), hFA, hUB, ?_⟩
  intro L hL
  apply fourTracePoints U L _ (hFrain L hL).2
  exact fun i j ne => (disj i j ne).mono (hUB i) (hUB j)

/-- The remaining premise has no total-budget hypothesis. Its endpoint is a strict upper bound. -/
theorem literalResidual : OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H2 ↔
    ∀ ρ : ℝ, 0 < ρ → ρ ^ 5 ≤ 512 → ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (U : Fin 4 → Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)),
        (∀ i, (U i).card ≤ n) → (∀ i, (ρ ^ 5 / 2048) * n ≤ ((U i).card : ℝ)) →
        (∀ i j, i < j → ∀ p ∈ U i, ∀ q ∈ U j, p 0 < q 0) →
        NonCollinearFor 5 ((Finset.univ.biUnion U : Finset ℝ²) : Set ℝ²) →
        (∀ C : Finset ℝ², C ⊆ Finset.univ.biUnion U → M ≤ C.card →
          ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) ≤ (9 * ρ / 8) * (C.card : ℝ)^2) →
        (∀ L ∈ F, L ∈ linesWithPointsFor 4 ((Finset.univ.biUnion U : Finset ℝ²) : Set ℝ²) ∧
          ∀ i, ((U i).filter (fun p => p ∈ L)).card = 1) →
        (∀ i, ∀ p ∈ U i, (ρ ^ 5 / 2048) * n ≤ ((F.filter (fun L => p ∈ L)).card : ℝ)) →
        (F.card : ℝ) < (ρ ^ 5 / 2048) * (n : ℝ)^2 := Iff.rfl

theorem exactConditionalEndpoint :
    OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H2 → (type_of% @Erdos101.erdos_101) :=
  Erdos101NativeRepair.erdos101_of_remaining_sparsity

theorem originalCounterexampleWouldRefuteSparsity (h : ¬ (type_of% @Erdos101.erdos_101)) :
    ¬ OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H2 := fun sparse => h (exactConditionalEndpoint sparse)

#print axioms Erdos101NativeRepair.acceptedRobustCore
#print axioms Erdos101NativeRepair.acceptedOrderedCut
#print axioms Erdos101NativeRepair.exists_induced_min_degree
#print axioms Erdos101NativeRepair.native_peeling
#print axioms Erdos101NativeRepair.BudgetedSecantBound
#print axioms Erdos101NativeRepair.r37_H2_of_budgeted_bound
#print axioms Erdos101NativeRepair.budgeted_bound_of_sparsity
#print axioms Erdos101NativeRepair.r37_H2_of_sparsity
#print axioms Erdos101NativeRepair.erdos101_of_remaining_sparsity
#print axioms E101NativeAudit.perPartBudgetDoesNotBoundUnion
#print axioms E101NativeAudit.fullSecantBoundRestricts
#print axioms E101NativeAudit.zeroOrderStrictBoundary
#print axioms E101NativeAudit.fourTracePoints
#print axioms E101NativeAudit.retainedPositiveTraces
#print axioms E101NativeAudit.literalResidual
#print axioms E101NativeAudit.exactConditionalEndpoint
#print axioms E101NativeAudit.originalCounterexampleWouldRefuteSparsity

private def moduleName (env : Environment) (k : Name) : Name :=
  (env.getModuleIdxFor? k).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous

private def tracked (m : Name) : Bool :=
  (`Erdos101NativeRepair).isPrefixOf m || (`OMAReductions).isPrefixOf m || (`FormalConjectures.ErdosProblems).isPrefixOf m

private partial def localClosure (env : Environment) (queue : List Name) (seen : NameSet := {}) : NameSet :=
  match queue with
  | [] => seen
  | k :: ks =>
    if seen.contains k then localClosure env ks seen
    else if tracked (moduleName env k) then
      match env.checked.get.find? k with
      | none => panic! "missing checked constant"
      | some ci => localClosure env (ci.getUsedConstantsAsSet.toList ++ ks) (seen.insert k)
    else localClosure env ks (seen.insert k)

run_cmd
  let env := (← getEnv).setExporting false
  let root := `Erdos101NativeRepair.erdos101_of_remaining_sparsity
  let graph := localClosure env [root]
  for k in [`Erdos101NativeRepair.acceptedRobustCore, `Erdos101NativeRepair.acceptedOrderedCut,
      `Erdos101NativeRepair.r37_H2_of_sparsity, `Erdos101NativeRepair.native_peeling,
      `Erdos101NativeRepair.exists_induced_min_degree, `Erdos101NativeRepair.r37_H2_of_budgeted_bound,
      `Erdos101NativeRepair.budgeted_bound_of_sparsity, `OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H2,
      `OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.secant_inter_rainbow,
      `OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.blocks_pairwise_disjoint, `OMA.R_Erdos101_erdos_101_R37.main] do
    unless graph.contains k do throwError "Missing expected checked proof dependency {k}"
  let permitted := [`FormalConjectures.ErdosProblems.«101», `OMAReductions.R_Erdos101_erdos_101_R37,
    `OMAReductions.R_Erdos101_erdos_101_R37_H2_R2, `OMAReductions.R_Erdos101_erdos_101_R37_H2_R2_H2_R1,
    `Erdos101NativeRepair.AcceptedRobustCore, `Erdos101NativeRepair.AcceptedOrderedCut, `Erdos101NativeRepair.NativePeeling,
    `Erdos101NativeRepair.OrderedCutConsumer, `Erdos101NativeRepair.ExactConsumer]
  for k in graph do
    if [`sorryAx, `Erdos101.erdos_101, `OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H1,
        `OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.main, `OMA.R_Erdos101_erdos_101_R37_H2_R2.main].contains k then
      throwError "Reached forbidden proof dependency {k}"
    let m := moduleName env k
    if tracked m then
      unless permitted.contains m do throwError "Reached unapproved repository module {m} at {k}"
      if let some (.axiomInfo _) := env.checked.get.find? k then throwError "Reached local axiom {k}"
      logInfo m!"ROOT_REACH {m} {k}"

end E101NativeAudit
