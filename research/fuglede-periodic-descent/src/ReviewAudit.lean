import Audit
import IndependentChecks
import NativeControls
import Lean.Util.CollectAxioms

/-! Independent native witness, signed phase, and proof-dependency checks for cyclic descent. -/

namespace PeriodicReview

open Finset FugledePeriodic FugledeCyclicFibers FugledePrimePower

example : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 =
    (∀ N : ℕ, NeZero N → CommonAt N) := rfl

example : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 =
    (∀ N : ℕ, NeZero N → IndividualAt N) := rfl

theorem signed_slice_phase {M d : ℕ} [NeZero M] [NeZero d]
    (x y : ZMod M) (r : ZMod d) (ξ : ZMod (M * d)) :
    literalPhase (point x r) (point y r) ξ = literalPhase x y (quotient M d ξ) := by
  rw [literalPhase_eq_stdAddChar, literalPhase_eq_stdAddChar, slice_phase]

theorem fixed_before_families {M d : ℕ} [NeZero M] [NeZero d]
    (hM : CommonAt M) (L : Finset (ZMod M)) :
    ∃ C : Finset (ZMod M), ∀ K : Finset (ZMod (M * d)),
      (∀ ξ, ξ ∈ K ↔ quotient M d ξ ∈ L) →
      ∀ (m : ℕ), 0 < m → K.card = m →
      ∀ family : Finset (Finset (ZMod (M * d))),
        (∀ W ∈ family, W.card = m ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b →
          ∑ w ∈ W, Complex.exp (2 * Real.pi * Complex.I *
            (((a.val : ℝ) - (b.val : ℝ)) * (w.val : ℝ) / ((M * d : ℕ) : ℝ))) = 0) →
        ∀ W ∈ family, ∀ z : ZMod (M * d),
          ∃! pair : {w // w ∈ W} × {c // c ∈ liftComplement (d := d) C},
            pair.1.1 + pair.2.1 = z := by
  obtain ⟨C, hC⟩ := common_periodic_complement (d := d) hM L
  refine ⟨C, ?_⟩
  intro K hfull m hm hK family hfamily W hW
  have h : K = periodicSpectrum (d := d) L := ext fun ξ =>
    (hfull ξ).trans (mem_periodicSpectrum L ξ).symm
  subst K
  obtain ⟨hsize, horth⟩ := hfamily W hW
  exact hC W (hsize.symm ▸ hm) (hK.trans hsize.symm) horth

#print axioms signed_slice_phase
#print axioms fixed_before_families

open Lean

private def origin (env : Environment) (n : Name) : Name :=
  (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous

private def newModules := [`CyclicFibers, `PeriodicFuglede, `PeriodicConsumer,
  `PeriodicControls, `NativeControls, `Audit, `IndependentChecks]

private def reviewModules := newModules ++ [`FugledePrimePower, `SaturatedFuglede, `SaturatedConsumer]

/- This walk records declaration edges inside the new proof and the interfaces it calls.
   Lean.collectAxioms separately covers the transitive library closure. -/
private partial def walk (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then walk env rest seen
    else
      let next := if reviewModules.contains (origin env n) then
        ((env.checked.get.find? n).map fun c => c.getUsedConstantsAsSet.toList).getD []
      else []
      walk env (next ++ rest) (seen.insert n)

private def checkRoute (env : Environment) (root : Name) (needed : List Name)
    (specialized : Bool := false) : Elab.Command.CommandElabM Unit := do
  let reachable := walk env [root]
  let normalized := reachable.toList.map privateToUserName
  for n in needed do
    unless normalized.contains n do throwError "{root} is missing {n}"
  let prior := `FugledeSaturationConsumer.commonAt_primePow_mul_prime
  unless (normalized.contains prior) == specialized do throwError "wrong smaller-modulus route for {root}"
  for n in reachable do
    if (`Fuglede).isPrefixOf n || (`OMA).isPrefixOf n || n == `sorryAx then
      throwError "unexpected catalogue/placeholder dependency {n} in {root}"
  for n in needed do logInfo m!"ROUTE {root} {n}"
  logInfo m!"REACH {root} {reachable.size} {specialized}"

run_cmd
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let control ← collectAxioms `Fuglede.FugledeConjecture.variants.dim_1
  unless control.contains `sorryAx do throwError "catalogue positive control lost its placeholder"
  logInfo m!"CATALOGUE_CONTROL Fuglede.FugledeConjecture.variants.dim_1 {control}"
  let mut count : Nat := 0
  for modName in newModules do
    let some idx := env.getModuleIdx? modName | throwError "missing module {modName}"
    let data := env.header.moduleData[idx.toNat]!
    logInfo m!"MODULE_DECLARATIONS {modName} {data.constNames.size}"
    for n in data.constNames do
      let some ci := env.checked.get.find? n | throwError "missing kernel declaration {n}"
      unless origin env n == modName do throwError "wrong source module for {n}"
      if ci.isUnsafe then throwError "unsafe declaration {n}"
      if let .axiomInfo _ := ci then throwError "local axiom {n}"
      let deps ← collectAxioms n
      unless deps.all allowed.contains do throwError "axioms outside the allowlist in {n}: {deps}"
      logInfo m!"AX {modName} {n} {deps}"
      count := count + 1
  logInfo m!"CHECKED_DECLARATIONS {count}"
  let phase := `FugledePeriodic.slice_phase
  let fiber := `FugledePeriodic.common_fiber_spectra
  let complement := `FugledePeriodic.common_periodic_complement
  let smallH2 := `FugledePeriodicConsumer.periodic_H2_of_small
  let smallH1 := `FugledePeriodicConsumer.periodic_H1_of_small
  let old := `FugledeSaturationConsumer.commonAt_primePow_mul_prime
  checkRoute env phase [`FugledePeriodic.scaled_char, `ZMod.stdAddChar_coe, `FugledePeriodic.quotient]
  checkRoute env fiber [phase, `FugledePeriodic.reverse_fiber_orthogonality,
    `FugledeSaturation.swap_orthogonal, `FugledeAudit.spectral_pair_swap,
    `FugledePrimePower.literalPhase_eq_stdAddChar, `FugledePrimePower.card_le_of_character_orthogonality,
    `FugledePeriodic.card_periodicSpectrum, `FugledeCyclicFibers.card_eq_sum_fibers,
    `Finset.sum_eq_sum_iff_of_le]
  checkRoute env complement [fiber, `FugledePeriodic.complement_for_spectrum,
    `FugledeCyclicFibers.lift_fiber_tilings, `FugledeCyclicFibers.point_add_zero,
    `FugledeCyclicFibers.point_eq_iff]
  checkRoute env smallH2 [complement, `FugledePeriodic.mem_periodicSpectrum]
  checkRoute env smallH1 [complement, `FugledePeriodic.mem_periodicSpectrum]
  checkRoute env `FugledePeriodicConsumer.native_H2_periodic_primePow_mul_prime [smallH2, old] true
  checkRoute env `FugledePeriodicConsumer.native_H1_periodic_primePow_mul_prime [smallH1, old] true

end PeriodicReview
