import Mathlib

/-!
A counterexample only to a proposed *generalized* sieve invariant:
strictly increasing odd sieve pivots do not suffice for the right-edge inequality.
This is not a counterexample to the exact lucky-number conjecture.
The witness was found by exhaustive search and rechecked by a separate direct diagonal.
Prior work: @uwe-schwarz's 2026-11-29 research handoff already contains
finite-stage nonvanishing results and the same monotone-pivot witness
(originally a Python certificate). This file is an independent formalization,
not a new counterexample or a solution of the all-stage problem.
Archive: https://gist.github.com/uwe-schwarz/c3d8d005badd6d46f43c60599d98c33c
-/
namespace LuckyStageResearch.Counterexample

def indexMap : List ℕ → ℕ → ℕ
  | [], i => i
  | p :: ps, i => let j := indexMap ps i; j + j / (p - 1)

def pivots : List ℕ := [3, 5, 7, 9, 11, 15, 19, 23, 27]

def input (i : ℕ) : ℤ :=
  if i = 0 then 2 else if i = 2 then 5 else 2 * indexMap pivots i + 1

def inputPrefix : List ℤ := (List.range 27).map input

def rowStep (row : List ℤ) : List ℤ :=
  row.zipWith (fun x y => |y - x|) row.tail

def edgeSum : ℕ → List ℤ → ℤ
  | 0, _ => 0
  | n + 1, row => let next := rowStep row; next.getLastD 0 + edgeSum n next

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- These are distinct increasing odd pivots. -/
theorem pivots_valid : pivots.Pairwise (· < ·) ∧ ∀ p ∈ pivots, p % 2 = 1 := by
  decide

/-- An independently readable certificate of the generated values. -/
theorem prefix_exact : inputPrefix =
    [2,3,5,9,15,19,25,31,37,39,51,55,61,63,79,81,85,91,105,109,115,121,129,135,139,141,165] := by
  decide

/-- The right edge preceding the gap 141 → 165 sums to only 20. -/
theorem edge_exact : edgeSum 24 ((inputPrefix.drop 1).take 25) = 20 := by
  decide

theorem monotone_odd_pivots_do_not_suffice :
    2 + edgeSum 24 ((inputPrefix.drop 1).take 25) < |input 26 - input 25| := by
  decide

#print axioms prefix_exact
#print axioms edge_exact
#print axioms monotone_odd_pivots_do_not_suffice
end LuckyStageResearch.Counterexample
