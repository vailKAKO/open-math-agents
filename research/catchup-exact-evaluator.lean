/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Exact source definitions copied from FormalConjectures/Paper/CatchUpConjecture.lean.
Copyright 2025 The Formal Conjectures Authors. Apache License, Version 2.0.
Original mathematical source: A. Isaksen, M. Ismail, S. J. Brams, A. Nealen,
Catch-Up: A Game in Which the Lead Alternates, Game & Puzzle Design 1(2), 38–49 (2015).
Research-only namespace. No import of the open target theorem.
-/
import Mathlib

namespace CatchUpResearch

/--
An arbitrary two elements type indexing the players in the Catch-Up game.
-/
inductive Player
  | p1
  | p2
deriving DecidableEq, Repr

/-- Returns the other player. -/
def Player.other : Player → Player
  | p1 => p2
  | p2 => p1

/-- The possible outcomes of a Catch-Up game. -/
inductive Outcome
  | win
  | loss
  | draw
deriving DecidableEq, Repr

/-- Negates an outcome, swapping win and loss. Used when switching player perspectives. -/
def Outcome.neg : Outcome → Outcome
  | win => loss
  | loss => win
  | draw => draw

/--
Computes the best outcome for the current player from a list of possible outcomes.
Win > Draw > Loss.
-/
def Outcome.best (os : List Outcome) : Outcome :=
  os.foldl (fun
    | .win,  _     => .win
    | _,     .win  => .win
    | .draw, _     => .draw
    | _,     .draw => .draw
    | _,     _     => .loss) .loss


/-
Define the recursive game value functions.
-/

/--
`value remaining s_me s_opp isFirstMove` evaluates the position where:

* `remaining` is the set `S'` of numbers not yet taken.
* `s_me` is the current score of the player who is about to act (the “current player”).
* `s_opp` is the opponent’s current score.
* `isFirstMove` indicates whether we are in the special very first move of the whole game,
  where the rules force exactly one pick and then the turn passes.

The result is the game-theoretic value from the current player’s point of view:
`.win` / `.loss` / `.draw`, assuming optimal play from both sides.

We model a single *turn* (which may consist of several picks `$x_1,...,x_k$`) by recursion:
the current player chooses one number `x`; if they are still strictly behind after taking it, they must
continue the same turn (so the recursive call keeps the same “current player”);
once they catch up (score ≥ opponent), the turn ends and we swap players.
-/
noncomputable def valueAux (remaining : Finset ℕ) (s_me s_opp : ℕ) (isFirstMove : Bool) : Outcome :=
  -- If no numbers remain, the game is over. Compare final scores.
  if remaining = ∅ then
    if s_me > s_opp then
      -- Current player ends with strictly larger score.
      .win
    else if s_opp > s_me then
      -- Opponent ends with strictly larger score.
      .loss
    else
      -- Scores are equal.
      .draw
  else
    -- Terminal rule / pruning:
    -- If even taking *all* remaining numbers would still leave the current player behind,
    -- then there is no legal catch-up sequence (in the TeX: no `$x_1,...,x_k$` with final sum ≥ gap).
    -- By the rules, the current player takes everything and the game ends immediately,
    -- but under this inequality they must still lose.
    if s_me + remaining.sum (fun x => x) < s_opp then
      .loss
    else
      -- Otherwise, the current player can pick some `$x \in$ remaining`.
      -- We evaluate every possible next pick under optimal play, then take the best outcome.
      let moves := remaining.attach.toList
      let outcomes := moves.map (fun ⟨x, _⟩ =>
        -- Take `x`: update current player's score and remove `x` from the set.
        let s_me' := s_me + x
        let remaining' := remaining.erase x

        if isFirstMove then
          -- First move rule (TeX item (1)):
          -- On the first move, `p1` must take exactly one element and then the turn passes.
          -- We therefore swap roles, evaluate from the opponent’s perspective, and negate
          -- to convert back to the current player's perspective.
          (valueAux remaining' s_opp s_me' false).neg
        else
          -- Subsequent move rule (TeX item (2)):
          -- On a turn, the current player must keep taking numbers while strictly behind,
          -- and stops as soon as they reach or exceed the opponent.
          if s_me' ≥ s_opp then
            -- We have caught up (or overtaken) on this pick: the turn ends and the opponent moves next.
            -- Swap players and negate to return to the current player's perspective.
            (valueAux remaining' s_opp s_me' false).neg
          else
            -- Still strictly behind after taking `x`: rules force us to continue the same turn,
            -- so the same player remains “current” in the recursive call.
            valueAux remaining' s_me' s_opp false
      )
      -- Optimal play: choose the best outcome among all legal next picks.
      .best outcomes
termination_by remaining.card
decreasing_by
  all_goals
    simpa [remaining'] using Finset.card_erase_lt_of_mem ‹_›

/-- Public API: The game-theoretic value of Catch-Up on the set `S`, assuming optimal play.
Returns `.win` if player 1 wins, `.loss` if player 2 wins, `.draw` if the game is tied. -/
noncomputable def value (S : Finset ℕ) : Outcome :=
  valueAux S 0 0 true


/-! The following lemmas and computable gap evaluator are local research additions. -/

theorem best_eq_win_iff (os : List Outcome) :
    Outcome.best os = .win ↔ .win ∈ os := by
  have h : ∀ acc : Outcome,
      os.foldl (fun
        | .win, _ => .win
        | _, .win => .win
        | .draw, _ => .draw
        | _, .draw => .draw
        | _, _ => .loss) acc = .win ↔ acc = .win ∨ .win ∈ os := by
    induction os with
    | nil => intro acc; simp
    | cons o os ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      cases acc <;> cases o <;> simp
  simpa [Outcome.best] using h .loss

theorem best_eq_loss_iff (os : List Outcome) :
    Outcome.best os = .loss ↔ ∀ o ∈ os, o = .loss := by
  have h : ∀ acc : Outcome,
      os.foldl (fun
        | .win, _ => .win
        | _, .win => .win
        | .draw, _ => .draw
        | _, .draw => .draw
        | _, _ => .loss) acc = .loss ↔ acc = .loss ∧ ∀ o ∈ os, o = .loss := by
    induction os with
    | nil => intro acc; simp
    | cons o os ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
      cases acc <;> cases o <;> simp
  simpa [Outcome.best] using h .loss

theorem best_congr_mem {xs ys : List Outcome}
    (h : ∀ o, o ∈ xs ↔ o ∈ ys) : Outcome.best xs = Outcome.best ys := by
  have hw : Outcome.best xs = .win ↔ Outcome.best ys = .win := by
    simp only [best_eq_win_iff, h]
  have hl : Outcome.best xs = .loss ↔ Outcome.best ys = .loss := by
    simp only [best_eq_loss_iff, h]
  cases hx : Outcome.best xs <;> cases hy : Outcome.best ys <;> simp_all

/-- Computable exact evaluator for positions where the acting player is behind by `d`.
The sorted move list only fixes an enumeration order; `Outcome.best` ignores order. -/
def gapValue (S : Finset ℕ) (d : ℕ) : Outcome :=
  if S = ∅ then
    if d = 0 then .draw else .loss
  else if S.sum id < d then .loss
  else
    .best ((S.sort (· ≤ ·)).attach.map fun x =>
      if d ≤ x.1 then (gapValue (S.erase x.1) (x.1 - d)).neg
      else gapValue (S.erase x.1) (d - x.1))
termination_by S.card
decreasing_by
  all_goals
    apply Finset.card_erase_lt_of_mem
    exact (Finset.mem_sort (· ≤ ·)).mp x.property

theorem valueAux_eq_gapValue (S : Finset ℕ) (a b : ℕ) (hab : a ≤ b) :
    valueAux S a b false = gapValue S (b - a) := by
  induction S using Finset.strongInductionOn generalizing a b
  rename_i S ih
  rw [valueAux, gapValue]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hS : S = ∅
  · simp only [hS, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  · simp only [hS, ↓reduceIte]
    have hprune : a + S.sum (fun x => x) < b ↔ S.sum id < b - a := by
      change a + S.sum id < b ↔ S.sum id < b - a
      omega
    simp only [hprune]
    by_cases hp : S.sum id < b - a
    · simp only [hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
      apply best_congr_mem
      intro o
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        refine ⟨⟨x, (Finset.mem_sort (· ≤ ·)).mpr hx⟩, List.mem_attach _ _, ?_⟩
        dsimp
        have hi := ih (S.erase x) (Finset.erase_ssubset hx)
        by_cases hcross : b ≤ a + x
        · have hxgap : b - a ≤ x := by omega
          simp only [hcross, hxgap, ↓reduceIte]
          rw [hi b (a + x) hcross]
          congr 2
          omega
        · have hxgap : ¬ b - a ≤ x := by omega
          simp only [hcross, hxgap, ↓reduceIte]
          rw [hi (a + x) b (by omega)]
          congr 1
          omega
      · rintro ⟨⟨x, hx⟩, _, rfl⟩
        have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mp hx
        refine ⟨⟨x, hxS⟩, ?_⟩
        dsimp
        have hi := ih (S.erase x) (Finset.erase_ssubset hxS)
        by_cases hcross : b ≤ a + x
        · have hxgap : b - a ≤ x := by omega
          simp only [hcross, hxgap, ↓reduceIte]
          rw [hi b (a + x) hcross]
          congr 2
          omega
        · have hxgap : ¬ b - a ≤ x := by omega
          simp only [hcross, hxgap, ↓reduceIte]
          rw [hi (a + x) b (by omega)]
          congr 1
          omega

/-- A list implementation with structural fuel, intended for kernel-checked examples. -/
def listGap : ℕ → List ℕ → ℕ → Outcome
  | 0, _, d => if d = 0 then .draw else .loss
  | n + 1, xs, d =>
    if xs = [] then if d = 0 then .draw else .loss
    else if xs.sum < d then .loss
    else .best (xs.map fun x =>
      if d ≤ x then (listGap n (xs.erase x) (x - d)).neg
      else listGap n (xs.erase x) (d - x))

theorem gapValue_eq_listGap (n : ℕ) (xs : List ℕ) (d : ℕ)
    (hxs : xs.Nodup) (hn : xs.length ≤ n) :
    gapValue xs.toFinset d = listGap n xs d := by
  induction n generalizing xs d with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hx, listGap]
    simp [gapValue]
  | succ n ih =>
    rw [gapValue, listGap]
    have hempty : xs.toFinset = ∅ ↔ xs = [] := by simp
    have hsum : xs.toFinset.sum id = xs.sum := by
      simpa using List.sum_toFinset (id : ℕ → ℕ) hxs
    simp only [hempty, hsum]
    by_cases hx : xs = []
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      by_cases hp : xs.sum < d
      · simp only [hp, ↓reduceIte]
      · simp only [hp, ↓reduceIte]
        apply best_congr_mem
        intro o
        simp only [List.mem_map]
        have hm (x : ℕ) (hxmem : x ∈ xs) :
            (if d ≤ x then (gapValue (xs.toFinset.erase x) (x - d)).neg
              else gapValue (xs.toFinset.erase x) (d - x)) =
            (if d ≤ x then (listGap n (xs.erase x) (x - d)).neg
              else listGap n (xs.erase x) (d - x)) := by
          have hc : (xs.erase x).length ≤ n := by
            have := List.length_erase_of_mem hxmem
            have : 0 < xs.length := List.length_pos_of_mem hxmem
            omega
          have he : (xs.erase x).toFinset = xs.toFinset.erase x := by
            ext y
            simp [hxs.mem_erase_iff, eq_comm]
          rw [← he]
          split_ifs <;> rw [ih _ _ (hxs.erase _) hc]
        constructor
        · rintro ⟨⟨x, hxsort⟩, _, ho⟩
          have hxmem : x ∈ xs := by simpa using (Finset.mem_sort (· ≤ ·)).mp hxsort
          exact ⟨x, hxmem, (hm x hxmem).symm.trans ho⟩
        · rintro ⟨x, hxmem, ho⟩
          have hxsort : x ∈ xs.toFinset.sort (· ≤ ·) := by simp [hxmem]
          refine ⟨⟨x, hxsort⟩, List.mem_attach _ _, ?_⟩
          exact (hm x hxmem).trans ho

/-- The R1 experimental prose claimed every opening draws; opening 4 at N=4 refutes that. -/
theorem opening_four_wins_for_second : valueAux {1, 2, 3} 0 4 false = .win := by
  rw [valueAux_eq_gapValue _ _ _ (by omega)]
  change gapValue ([1, 2, 3] : List ℕ).toFinset 4 = .win
  rw [gapValue_eq_listGap 3 _ _ (by decide) (by decide)]
  decide +kernel

/-- A balanced set of distinct integers need not be an optimal-play draw. -/
theorem balanced_partition_not_sufficient : valueAux {5, 6, 8, 9} 0 2 false = .loss := by
  rw [valueAux_eq_gapValue _ _ _ (by omega)]
  change gapValue ([5, 6, 8, 9] : List ℕ).toFinset 2 = .loss
  rw [gapValue_eq_listGap 4 _ _ (by decide) (by decide)]
  decide +kernel

/-- Replacing adjacent pairs by arbitrary equal-gap pairs is false already for 3 pairs. -/
theorem equal_gap_pairs_counterexample : valueAux {3, 4, 5, 6, 9, 11} 0 2 false = .win := by
  rw [valueAux_eq_gapValue _ _ _ (by omega)]
  change gapValue ([3, 4, 5, 6, 9, 11] : List ℕ).toFinset 2 = .win
  rw [gapValue_eq_listGap 6 _ _ (by decide) (by decide)]
  decide +kernel

#print axioms gapValue_eq_listGap
#print axioms valueAux_eq_gapValue
#print axioms opening_four_wins_for_second
#print axioms balanced_partition_not_sufficient
#print axioms equal_gap_pairs_counterexample

end CatchUpResearch
