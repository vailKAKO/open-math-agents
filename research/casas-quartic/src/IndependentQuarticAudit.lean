import ReviewedQuartic
import PublishedDoublePrimePower
import Batteries.Tactic.OpenPrivate
import Lean

/-! Exact Casas–Alvero consumers and checked residue-characteristic boundaries. -/

open Polynomial

namespace IndependentQuartic

theorem originalWithRemainingDegrees
    (small : OMA.R_CasasAlvero_casas_alvero_conjecture_R2.H1)
    (remaining : ∀ {K : Type} [Field K] [CharZero K] (P : K[X]),
      P.Monic → 4 ≤ P.natDegree → ¬ CasasAlveroGoodPrime.GoodQuarticDegree P.natDegree →
      CasasAlvero.HasCasasAlveroProp P → ∃ a : K, P = (X - C a) ^ P.natDegree) :
    type_of% @CasasAlvero.casas_alvero_conjecture :=
  OMA.R_CasasAlvero_casas_alvero_conjecture_R2.main small
    (CasasAlveroGoodPrime.large_degree_from_complement remaining)

theorem fortyFour {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (hm : P.Monic) (hd : P.natDegree = 44)
    (hca : CasasAlvero.HasCasasAlveroProp P) :
    ∃ a : K, P = (X - C a) ^ P.natDegree :=
  CasasAlveroGoodPrime.four_mul_prime_power 11 1 (by decide) (by decide) (by decide)
    (by decide) P hm hd hca

theorem exponentZero : CasasAlveroGoodPrime.GoodQuarticDegree 4 :=
  ⟨2, 0, by decide, by decide, by decide, by decide, by decide⟩

private def NormalizedQuartic (F : Type*) [Field F] : Prop :=
  ∃ P : F[X], P.Monic ∧ P.natDegree = 4 ∧ P.IsRoot 0 ∧ P.IsRoot 1 ∧
    CasasAlvero.HasCasasAlveroPropᵣ P

private noncomputable def quartic {F : Type*} [Field F] (A B : F) : F[X] :=
  monomial 4 1 + (monomial 2 A + monomial 1 B)

private theorem quarticDegree {F : Type*} [Field F] (A B : F) :
    (quartic A B).natDegree = 4 := by
  unfold quartic
  have h₄ : (monomial 4 (1 : F)).natDegree = 4 := natDegree_monomial_eq _ one_ne_zero
  rw [natDegree_add_eq_left_of_natDegree_lt, h₄]
  rw [h₄]
  have h₂ : (monomial 2 A + monomial 1 B).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (natDegree_monomial_le _) (by
      exact (natDegree_monomial_le _).trans (by decide : 1 ≤ 2)))
  exact h₂.trans_lt (by decide)

private theorem fromRootTable {F : Type*} [Field F] (A B r s : F)
    (hone : 1 + A + B = 0)
    (hr : r^4 + A*r^2 + B*r = 0) (hr₁ : 4*r^3 + 2*A*r + B = 0)
    (hs : s^4 + A*s^2 + B*s = 0) (hs₂ : 6*s^2 + A = 0) :
    NormalizedQuartic F := by
  refine ⟨quartic A B, ?_, quarticDegree A B, ?_, ?_, ?_⟩
  · rw [Monic, leadingCoeff, quarticDegree]
    simp [quartic, coeff_monomial]
  · simp [IsRoot.def, quartic]
  · simpa [IsRoot.def, quartic, add_assoc] using hone
  · intro i hi
    have hi₄ : i < 4 := by simpa [quarticDegree] using Finset.mem_range.mp hi
    interval_cases i
    · exact ⟨0, by simp [IsRoot.def, quartic], by simp [IsRoot.def, quartic]⟩
    · refine ⟨r, ?_, ?_⟩
      · simpa [IsRoot.def, quartic, add_assoc] using hr
      · simp only [IsRoot.def, quartic, map_add, hasseDeriv_monomial, eval_add, eval_monomial]
        norm_num [Nat.choose]
        linear_combination hr₁
    · refine ⟨s, ?_, ?_⟩
      · simpa [IsRoot.def, quartic, add_assoc] using hs
      · simp only [IsRoot.def, quartic, map_add, hasseDeriv_monomial, eval_add, eval_monomial]
        norm_num [Nat.choose]
        linear_combination hs₂
    · exact ⟨0, by simp [IsRoot.def, quartic],
        by norm_num [IsRoot.def, quartic, map_add, hasseDeriv_monomial, Nat.choose]⟩

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem badThree : NormalizedQuartic (ZMod 3) :=
  fromRootTable 0 2 1 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem badFive : NormalizedQuartic (ZMod 5) :=
  fromRootTable 4 0 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem badSeven : NormalizedQuartic (ZMod 7) :=
  fromRootTable 1 5 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem goodTwo : ¬ NormalizedQuartic (ZMod 2) := by
  rintro ⟨P, hm, hd, h₀, h₁, hca⟩
  exact CasasAlveroQuartic.no_normalized_quartic (by decide +kernel) (by decide +kernel)
    (by decide +kernel) P hm hd h₀ h₁ hca

#print axioms CasasAlveroGoodPrime.contract_normalized
#print axioms CasasAlveroGoodPrime.lift_good_degree
#print axioms CasasAlveroGoodPrime.four_mul_prime_power
#print axioms CasasAlveroGoodPrime.large_degree_from_complement
#print axioms originalWithRemainingDegrees
#print axioms fortyFour
#print axioms exponentZero
#print axioms badThree
#print axioms badFive
#print axioms badSeven
#print axioms goodTwo

open Lean Elab Command

open private CasasAlveroDoublePrimePower.exists_reduction_mod_p from ReviewedQuartic

private def localTo (env : Environment) (moduleName name : Name) : Bool :=
  (env.getModuleIdxFor? name).any (fun i => env.header.moduleNames[i.toNat]! == moduleName)

private partial def localClosure
    (env : Environment) (moduleName : Name) (pending : List Name) (seen : NameSet) :
    NameSet :=
  match pending with
  | [] => seen
  | name :: rest =>
    if seen.contains name then localClosure env moduleName rest seen
    else
      let uses := (env.find? name).map (fun c => c.getUsedConstantsAsSet.toArray.toList)
      let locals := (uses.getD []).filter (localTo env moduleName)
      localClosure env moduleName (locals ++ rest) (seen.insert name)

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let canonical (name : Name) :=
    name.replacePrefix `_private.ReviewedQuartic `_private.PublishedDoublePrimePower
  let newRoot := ``CasasAlveroDoublePrimePower.exists_reduction_mod_p
  let oldRoot := canonical newRoot
  let newNames := (localClosure env `ReviewedQuartic [newRoot] {}).toArray
  let oldNames := (localClosure env `PublishedDoublePrimePower [oldRoot] {}).toArray
  unless newNames.size >= 6 && (newNames.map canonical).qsort Name.lt == oldNames.qsort Name.lt do
    throwError "Retained closure mismatch {newNames} versus {oldNames}"
  for name in newNames do
    let some fresh := env.find? name | throwError "Missing candidate declaration {name}"
    let some prior := env.find? (canonical name) | throwError "Missing donor declaration {canonical name}"
    let newUses := (fresh.getUsedConstantsAsSet.toArray.map canonical).qsort Name.lt
    let oldUses := prior.getUsedConstantsAsSet.toArray.qsort Name.lt
    unless newUses == oldUses do
      throwError "Used constants differ at {name}"
  logInfo m!"Matched {newNames.size} reachable donor declarations and their direct dependencies, after renaming the private module prefix"
  logInfo m!"Matched donor declarations {oldNames.qsort Name.lt}"

end IndependentQuartic
