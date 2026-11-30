/-
Copyright 2026 Kako no Nikomi.
Licensed under the Apache License, Version 2.0.

This file extends, and credits, the strategy library from Bo Cowgill's Catch-Up
research campaign, pinned at b0853b4e71d240ed539855cbaf91da7855a4685f.
In particular, PairEntranceShadow.loss_after_subsum and the completed-turn
recurrences are reused. DeficitCrossing proved the corresponding nonloss bound;
the first theorem below strengthens its conclusion to a win.
No assertion here proves the initial-interval conjecture.
-/
import CatchUp.PairEntranceShadow

open Finset
namespace CatchUpResearch.Reflection
open CatchUp

/-- A legal midpoint turn from a lower deficit actually wins against a losing
higher deficit on the same support. -/
theorem win_of_loss_and_midpoint_turn (S Y : Finset ℕ) (d e final : ℕ)
    (hhigh : (⟨S, d⟩ : Position).value = .loss)
    (turn : TurnSet ⟨⟨S, e⟩, .p1⟩ Y final)
    (hbelow : Y.sum (fun x ↦ x) < d)
    (hmid : d + e = 2 * Y.sum (fun x ↦ x)) :
    (⟨S, e⟩ : Position).value = .win := by
  have hremaining : S ≠ ∅ :=
    Finset.ne_empty_of_mem (turn.chosen_subset turn.final_mem)
  have hcatch : ¬ S.sum (fun x ↦ x) < e := by
    have hsum := Finset.sum_le_sum_of_subset (f := fun x : ℕ ↦ x) turn.chosen_subset
    change Y.sum (fun x ↦ x) ≤ S.sum (fun x ↦ x) at hsum
    have he := turn.catches
    change e ≤ Y.sum (fun x ↦ x) at he
    omega
  have hp := PairEntranceShadow.loss_after_subsum S Y d turn.chosen_subset hbelow hhigh
  have hdef : d - Y.sum (fun x ↦ x) = Y.sum (fun x ↦ x) - e := by omega
  rw [hdef] at hp
  by_contra hnot
  have hn := (Position.value_ne_win_iff_forall_turn_sets ⟨S,e⟩ hremaining hcatch).mp hnot
    Y final turn
  exact hn hp

/-- A terminal deficit is never a winning position. -/
private theorem sum_ge_of_win (S : Finset ℕ) (d : ℕ)
    (hw : (⟨S,d⟩ : Position).value = .win) : d ≤ S.sum (fun x ↦ x) := by
  by_contra h
  have hlt : S.sum (fun x ↦ x) < d := by omega
  rw [Position.value.eq_def] at hw
  by_cases he : S = ∅
  · simp only [he, ↓reduceIte] at hw
    split_ifs at hw
  · simp [he, hlt] at hw

private theorem win_of_pick (S : Finset ℕ) (d x : ℕ) (hx : x ∈ S)
    (hc : d ≤ S.sum (fun y ↦ y))
    (hm : (⟨S,d⟩ : Position).moveOutcome x = .win) :
    (⟨S,d⟩ : Position).value = .win := by
  by_contra hn
  rw [Position.value_eq_best_move_outcome _ (Finset.ne_empty_of_mem hx)
    (by change ¬ S.sum (fun y ↦ y) < d; omega)] at hn
  exact (Outcome.best_ne_win_iff _).mp hn _
    (List.mem_map.mpr ⟨⟨x,hx⟩,by simp,rfl⟩) hm

/-- Reflection in an available counter converts a loss into a win. The excluded
case d=e=x is precisely where the same pick ties in both positions. -/
theorem win_at_reflection (S : Finset ℕ) (d e x : ℕ)
    (hx : x ∈ S) (hmid : d + e = 2*x) (hne : d ≠ e)
    (hloss : (⟨S,d⟩ : Position).value = .loss) :
    (⟨S,e⟩ : Position).value = .win := by
  by_cases hde : e < d
  · apply win_of_loss_and_midpoint_turn S {x} d e x hloss
    · exact ⟨by simp, singleton_subset_iff.mpr hx, by simp; omega, Or.inl rfl⟩
    · simpa using (show x < d by omega)
    · simpa using hmid
  · have hdx : d < x := by omega
    have hxe : x < e := by omega
    have ht : TurnSet ⟨⟨S,d⟩,.p1⟩ {x} x :=
      ⟨by simp, singleton_subset_iff.mpr hx, by simp; omega, Or.inl rfl⟩
    have hw := PairEntranceShadow.turn_endpoint_win_of_loss ⟨S,d⟩ {x} x ht hloss
    have heq : x-d = e-x := by omega
    have hw' : (⟨S.erase x,e-x⟩ : Position).value = .win := by
      simpa only [completedTurnEndpoint, sum_singleton, sdiff_singleton_eq_erase, heq] using hw
    have hc := sum_ge_of_win (S.erase x) (e-x) hw'
    have hs := Finset.sum_erase_add S (fun y : ℕ ↦ y) hx
    apply win_of_pick S e x hx (by omega)
    simpa [Position.moveOutcome, Position.afterPick, hxe] using hw'

/-- Two different losing deficits cannot have an available arithmetic midpoint. -/
theorem midpoint_missing_of_two_losses (S : Finset ℕ) (d e x : ℕ)
    (hd : (⟨S,d⟩ : Position).value = .loss)
    (he : (⟨S,e⟩ : Position).value = .loss)
    (hmid : d+e=2*x) (hne : d ≠ e) : x ∉ S := by
  intro hx
  have hw := win_at_reflection S d e x hx hmid hne hd
  rw [he] at hw
  cases hw

/-- The support in the inspected eight-shadow criterion. -/
def eightShadow (N : ℕ) : Finset ℕ := Icc 2 N \ {5,6,8}

/-- The actual two-anchor core, with its full consecutive tail retained. -/
def eightCore (N : ℕ) : Finset ℕ := {4,7} ∪ Icc 9 N

/-- The original high losing shadow forces a loss at deficit three on the core. -/
theorem core_three_loss_of_eight_shadow (N : ℕ) (hN : 9 ≤ N)
    (hshadow : (⟨eightShadow N,8⟩ : Position).value = .loss) :
    (⟨eightCore N,3⟩ : Position).value = .loss := by
  have hsub : ({2,3} : Finset ℕ) ⊆ eightShadow N := by
    simp [eightShadow, insert_subset_iff, singleton_subset_iff]
    omega
  have hp := PairEntranceShadow.loss_after_subsum (eightShadow N) {2,3} 8 hsub
    (by norm_num) hshadow
  have hset : eightShadow N \ {2,3} = eightCore N := by
    ext x
    simp only [eightShadow,eightCore,mem_sdiff,mem_Icc,mem_insert,mem_singleton,mem_union]
    omega
  simpa [hset] using hp

/-- If the genuine eight-shadow loses and the core also loses at deficit one,
then every odd deficit through 2N-1, except 1,3,9, is winning on that same core.
This is a necessary signature of the unresolved obstruction, not its exclusion. -/
theorem core_odd_win_except_three (N d : ℕ) (hN : 9 ≤ N) (hodd : Odd d)
    (hd : d ≤ 2*N-1) (h1 : d ≠ 1) (h3 : d ≠ 3) (h9 : d ≠ 9)
    (hshadow : (⟨eightShadow N,8⟩ : Position).value = .loss)
    (hcore : (⟨eightCore N,1⟩ : Position).value = .loss) :
    (⟨eightCore N,d⟩ : Position).value = .win := by
  obtain ⟨k,rfl⟩ := hodd
  by_cases hx : k+1 ∈ eightCore N
  · exact win_at_reflection (eightCore N) 1 (2*k+1) (k+1) hx (by omega)
      (by omega) hcore
  · have hy : k+2 ∈ eightCore N := by
      simp only [eightCore,mem_union,mem_insert,mem_singleton,mem_Icc] at hx ⊢
      omega
    exact win_at_reflection (eightCore N) 3 (2*k+1) (k+2) hy (by omega)
      (by omega) (core_three_loss_of_eight_shadow N hN hshadow)

/-- Any nonwinning odd-deficit witness outside {1,3,9} excludes the core-one
loss, provided the original eight-shadow hypothesis is retained. -/
theorem core_one_nonloss_of_nonwinning_witness (N d : ℕ) (hN : 9 ≤ N)
    (hodd : Odd d) (hd : d ≤ 2*N-1) (h1 : d ≠ 1) (h3 : d ≠ 3) (h9 : d ≠ 9)
    (hshadow : (⟨eightShadow N,8⟩ : Position).value = .loss)
    (hwitness : (⟨eightCore N,d⟩ : Position).value ≠ .win) :
    (⟨eightCore N,1⟩ : Position).value ≠ .loss := by
  intro hcore
  exact hwitness (core_odd_win_except_three N d hN hodd hd h1 h3 h9 hshadow hcore)


#print axioms win_of_loss_and_midpoint_turn
#print axioms win_at_reflection
#print axioms midpoint_missing_of_two_losses
#print axioms core_three_loss_of_eight_shadow
#print axioms core_odd_win_except_three
#print axioms core_one_nonloss_of_nonwinning_witness

end CatchUpResearch.Reflection
