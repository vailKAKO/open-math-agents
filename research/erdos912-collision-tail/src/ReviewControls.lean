import Audit

/-! Independent end-point, uniformity and project proof-graph checks. -/

namespace E912CollisionReview
open Filter Finset Erdos912WindowMoments Erdos912PrimeCollisionTail Lean
open scoped Topology

/-- The actual prime witnesses map onto the occupied tail at every cutoff. -/
theorem primeImage (a : ℝ) (n : ℕ) :
    tailOccupied a n = (tailPrimes a n).image (fun p => n / p) := by
  classical
  let P := (range (n+1)).filter (fun p => p.Prime ∧ n < p*p)
  let ok := fun j : ℕ => a * scale n < (j : ℝ)
  change (P.image (fun p => n/p)).filter ok = (P.filter (fun p => ok (n/p))).image (fun p => n/p)
  ext j
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hcut⟩
    exact ⟨p, ⟨hp,hcut⟩, rfl⟩
  · rintro ⟨p, ⟨hp,hcut⟩, rfl⟩
    exact ⟨⟨p,hp,rfl⟩,hcut⟩

/-- Past the native upper support all bins, occupied quotients and collisions are empty. -/
theorem beyondSupport (a : ℝ) (n : ℕ) (h : (n:ℝ) ≤ a*scale n) :
    tailBins a n = ∅ ∧ tailOccupied a n = ∅ ∧ tailCollision a n = 0 := by
  classical
  have e : tailBins a n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have m := Finset.mem_filter.mp hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp m.1)
    exact (not_lt_of_ge ((Nat.cast_le.mpr hjn).trans h)) m.2
  refine ⟨e, ?_, ?_⟩
  · rw [tailOccupied_eq,e]; simp
  · simp [tailCollision,e,binomialMoment]

/-- The closed prime endpoint 13 gives two witnesses for quotient 3, plus the isolated quotient 5. -/
theorem nativeThirtyNine :
    tailPrimes (2 / scale 39) 39 = {7,11,13} ∧
    tailOccupied (2 / scale 39) 39 = {3,5} ∧ primeFibre 39 3 = {11,13} ∧
      primeFibre 39 5 = {7} ∧ 7 ∈ primeFibre 48 6 ∧ 7 ∉ primeFibre 49 7 := by
  classical
  have hy := scale_pos_of_one_lt (by decide : 1 < 39)
  have P : tailPrimes (2 / scale 39) 39 = {7,11,13} := by
    rw [tailPrimes_eq 39 (by positivity)]
    have hE : Erdos912PrimeFirstMoment.reciprocalCut (2 / scale 39) 39 = 13 := by
      rw [Erdos912PrimeFirstMoment.reciprocalCut, div_mul_cancel₀ _ hy.ne']
      norm_num
    have hs : Nat.sqrt 39 = 6 := le_antisymm
      (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide : 39 < 7 * 7)))
      (Nat.le_sqrt.mpr (by decide : 6 * 6 ≤ 39))
    rw [hE,← Nat.cast_ofNat (R := ℝ) (n := 13), Nat.floor_natCast, hs]
    decide +kernel
  refine ⟨P, ?_, by decide +kernel⟩
  rw [primeImage,P]
  decide +kernel

/-- The same threshold works for every sequence value above a fixed a₀. -/
theorem uniformDiagonals : ∃ C : ℝ, 0 < C ∧ ∀ a₀ : ℝ, 0 < a₀ → ∃ N : ℕ,
    ∀ n ≥ N, ∀ A : ℕ → ℝ, a₀ ≤ A n → tailCollision (A n) n ≤ C / A n ^ 3 := by
  obtain ⟨C,hC,h⟩ := uniform_tail_collision_bound
  refine ⟨C,hC,?_⟩
  intro a₀ ha₀
  obtain ⟨N,bound⟩ := Filter.eventually_atTop.mp (h a₀ ha₀)
  exact ⟨N,fun n hn A ha => bound n hn (A n) ha⟩

theorem unitWindowsEmpty (n : ℕ) : window false 1 n = ∅ ∧ window true 1 n = ∅ := by
  classical
  constructor <;> apply Finset.eq_empty_iff_forall_notMem.mpr <;> intro j hj
  · have h := (Finset.mem_filter.mp hj).2
    have hw : scale n < (j:ℝ) ∧ (j:ℝ) ≤ scale n := by simpa [inWindow] using h
    exact (not_lt_of_ge hw.2) hw.1
  · have h := (Finset.mem_filter.mp hj).2
    have hw : scale n < (j:ℝ) ∧ (j:ℝ) ≤ scale n := by simpa [inWindow] using h
    exact (not_lt_of_ge hw.2) hw.1

/-- Fixed-window convergence reaches the actual parent only with both native hypotheses. -/
theorem registeredConsumer : OMA.R_Erdos912_erdos_912_R2_H2_R1.H1 →
    OMA.R_Erdos912_erdos_912_R2_H2_R1.H2 → OMA.R_Erdos912_erdos_912_R2.H2 :=
  OMA.R_Erdos912_erdos_912_R2_H2_R1.main

#print axioms E912CollisionReview.primeImage
#print axioms E912CollisionReview.beyondSupport
#print axioms E912CollisionReview.nativeThirtyNine
#print axioms E912CollisionReview.uniformDiagonals
#print axioms E912CollisionReview.unitWindowsEmpty
#print axioms E912CollisionReview.registeredConsumer

private def moduleName (env : Environment) (n : Name) : Name :=
  (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous

private def tracked (m : Name) : Bool :=
  [`FrozenWindowMoments, `FirstMoments, `PrimeNumberTheoremDonor, `PrimePairSieveDonor,
    `PairCounts, `CollisionBound, `TailAsymptotic].contains m ||
    (`OMAReductions).isPrefixOf m || (`FormalConjectures.ErdosProblems).isPrefixOf m

private partial def projectClosure (env : Environment) (queue : List Name) (seen : NameSet := {}) : NameSet :=
  match queue with
  | [] => seen
  | k :: ks =>
    if seen.contains k then projectClosure env ks seen
    else if tracked (moduleName env k) then
      match env.checked.get.find? k with
      | some ci => projectClosure env (ci.getUsedConstantsAsSet.toList ++ ks) (seen.insert k)
      | none => panic! "missing proof constant"
    else projectClosure env ks (seen.insert k)

set_option maxHeartbeats 0 in
run_cmd
  let env := (← getEnv).setExporting false
  let collision := `Erdos912PrimeCollisionTail.uniform_tail_collision_bound
  let occupied := `Erdos912PrimeCollisionTail.tendsto_tail_occupied
  let sieve := `Erdos884.prime_pairs_bound
  let pnt := `OMAPNT.tendsto_primeCounting_div
  for root in [collision, occupied] do
    let visited := projectClosure env [root]
    let necessary := [sieve, `Erdos912PrimeCollisionTail.second_moment_eq_pairs]
    let extra := if root == occupied then
      [collision,pnt, `Erdos912PrimeCollisionTail.first_tail_moment_eq_primes,
       `Erdos912PrimeCollisionTail.abs_tail_occupancy_deficit,
       `Erdos912PrimeCollisionTail.tendsto_tail_primes, `Erdos912WindowMoments.scaled_occupied_remainder] else []
    for k in necessary ++ extra do
      unless visited.contains k do throwError "{root} missed {k}"
    if root == collision && visited.contains pnt then throwError "unexpected PNT in collision estimate"
    for k in visited do
      let m := moduleName env k
      if k == `sorryAx || (`Erdos912.erdos_912).isPrefixOf k || (`OMAReductions).isPrefixOf m then
        throwError "{root} uses placeholder or catalogue proof {k}"
      if tracked m then
        if let some (.axiomInfo _) := env.checked.get.find? k then throwError "Unexpected local axiom {k}"
        logInfo m!"TAIL_ROOT {root} {m} {k}"

end E912CollisionReview
