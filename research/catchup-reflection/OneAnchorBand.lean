/-
Copyright 2026 Kako no Nikomi. Apache License, Version 2.0.
This research uses exact source definitions through the pinned Catch-Up Research
library b0853b4e71d240ed539855cbaf91da7855a4685f (Catch-Up Research Authors,
Bo Cowgill campaign). Original game: Isaksen--Ismail--Brams--Nealen (2015).
The near-maximum lemma is credited prior work; the reserve-eight argument extends
the all-turn reserve method in ConsecutiveGuardDescent to the single anchor four.
The full interval conjecture is not asserted.
-/
import NearMaximumPort

open Finset
namespace CatchUpResearch.OneAnchor
open CatchUp

/-- Exact support reached by the fixed catch-up turn 2,3,7 at the eight-shadow. -/
def support (N : ℕ) : Finset ℕ := insert 4 (Icc 9 N)

/-- The fixed turn is legal with its prefixes; an eight-shadow loss forces this endpoint to win. -/
theorem eight_shadow_loss_forces_anchor_win (N : ℕ) (hN : 9 ≤ N)
    (hh : (⟨Icc 2 N \ {5,6,8},8⟩ : Position).value = .loss) :
    (⟨support N,4⟩ : Position).value = .win := by
  have ht : TurnSet ⟨⟨Icc 2 N \ {5,6,8},8⟩,.p1⟩ {2,3,7} 7 := by
    refine ⟨by simp, ?_, by norm_num, Or.inr ?_⟩
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      simp only [mem_sdiff,mem_Icc,mem_insert,mem_singleton]
      omega
    · change (({2,3,7} : Finset ℕ).erase 7).sum (fun x ↦ x)<8
      decide +kernel
  have hw := PairEntranceShadow.turn_endpoint_win_of_loss _ _ _ ht hh
  have he : (Icc 2 N \ {5,6,8}) \ {2,3,7} = support N := by
    ext x
    simp only [support,mem_sdiff,mem_Icc,mem_insert,mem_singleton]
    omega
  simpa [completedTurnEndpoint,he] using hw

/-- The one-anchor nonwinning obligation is sufficient to exclude the eight-shadow loss. -/
theorem eight_shadow_nonloss_of_anchor_nonwin (N : ℕ) (hN : 9 ≤ N)
    (ha : (⟨support N,4⟩ : Position).value ≠ .win) :
    (⟨Icc 2 N \ {5,6,8},8⟩ : Position).value ≠ .loss := by
  exact fun hh ↦ ha (eight_shadow_loss_forces_anchor_win N hN hh)

private theorem turn_at_eight (S Y : Finset ℕ) (final : ℕ)
    (hshape : ∀ x ∈ S, x=4 ∨ 9≤x)
    (turn : TurnSet ⟨⟨S,8⟩,.p1⟩ Y final) :
    Y={final} ∨ (Y={4,final} ∧ final≠4) := by
  rcases turn.preparation_below with hs | hp
  · exact Or.inl hs
  · have heach : ∀ x ∈ Y.erase final, x=4 := by
      intro x hx
      have hh := hshape x (turn.chosen_subset (mem_of_mem_erase hx))
      have hb := single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) hx
      change x ≤ (Y.erase final).sum (fun x ↦ x) at hb
      change (Y.erase final).sum (fun x ↦ x)<8 at hp
      omega
    by_cases h4 : 4∈Y.erase final
    · have he : Y.erase final={4} := eq_singleton_iff_unique_mem.mpr ⟨h4,heach⟩
      refine Or.inr ⟨?_, Ne.symm (mem_erase.mp h4).1⟩
      simpa only [insert_erase turn.final_mem,Finset.pair_comm]
        using congrArg (insert final) he
    · refine Or.inl (eq_singleton_iff_unique_mem.mpr ⟨turn.final_mem,?_⟩)
      intro x hx
      by_contra hn
      exact h4 ((heach x (mem_erase.mpr ⟨hn,hx⟩)) ▸ mem_erase.mpr ⟨hn,hx⟩)

/-- A reserve at deficit eight is defended even when the opponent first takes four.
The two complementary blocks cover both reserve-taking turn shapes. -/
theorem reserve_eight_nonwin (C : Finset ℕ) (b : ℕ) (hb : 19 ≤ b)
    (hshape : ∀ x ∈ C, x=4 ∨ 9≤x)
    (h4 : 4∈C) (h9 : 9∈C) (hbm4 : b-4∈C) (hbm9 : b-9∈C)
    (hbC : b∉C) (hbp4 : b+4∉C) (hbp8 : b+8∉C)
    (hh : (⟨C,b+8⟩ : Position).value=.loss) :
    (⟨insert b C,8⟩ : Position).value≠.win := by
  have hsingle : (⟨C,b-8⟩ : Position).value≠.loss := by
    apply DeficitCrossing.nonloss_of_loss_and_midpoint_turn C {4,b-4}
      (b+8) (b-8) (b-4) hh
    · refine ⟨by simp, by simpa only [insert_subset_iff,singleton_subset_iff]
        using (And.intro h4 hbm4), ?_, Or.inr ?_⟩
      all_goals norm_num [show 4≠b-4 by omega,erase_insert_of_ne,erase_singleton]
      all_goals omega
    all_goals norm_num [show 4≠b-4 by omega]; omega
  have hpair : (⟨C \ {4},b-4⟩ : Position).value≠.loss := by
    have hhigh := PairEntranceShadow.loss_after_subsum C {4} (b+8)
      (singleton_subset_iff.mpr h4) (by simp) hh
    have hhigh' : (⟨C \ {4},b+4⟩ : Position).value=.loss := by simpa using hhigh
    apply DeficitCrossing.nonloss_of_loss_and_midpoint_turn (C \ {4}) {9,b-9}
      (b+4) (b-4) (b-9) hhigh'
    · refine ⟨by simp, ?_, ?_, Or.inr ?_⟩
      · simp [insert_subset_iff,singleton_subset_iff,h9,hbm9,show b-9≠4 by omega]
      all_goals norm_num [show 9≠b-9 by omega,erase_insert_of_ne,erase_singleton]
      all_goals omega
    all_goals norm_num [show 9≠b-9 by omega]; omega
  have hs := single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _)
    (show b∈insert b C by simp)
  apply (Position.value_ne_win_iff_forall_turn_sets ⟨insert b C,8⟩ (by simp)
    (by change ¬(insert b C).sum (fun x ↦ x)<8; omega)).mpr
  intro Y final turn
  have hsi : ∀ x∈insert b C, x=4 ∨ 9≤x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · exact hshape x hx
  have ht := turn_at_eight (insert b C) Y final hsi turn
  by_cases hbY : b∈Y
  · rcases ht with rfl | ⟨rfl,hn⟩
    · have he : final=b := (mem_singleton.mp hbY).symm
      simpa [completedTurnEndpoint,he,sdiff_singleton_eq_erase,hbC] using hsingle
    · have he : final=b := by
        simp only [mem_insert,mem_singleton] at hbY
        omega
      have hr : insert b C \ {4,b}=C \ {4} := by
        ext x
        by_cases hx : x=b <;> simp [hx,hbC,and_comm]
      simpa [completedTurnEndpoint,he,hr,show 4≠b by omega,
        show 4+b-8=b-4 by omega] using hpair
  · have htotal : Y.sum (fun x ↦ x)≠b+8 := by
      intro he
      have hf : final∈C := (mem_insert.mp (turn.chosen_subset turn.final_mem)).resolve_left
        (fun heq ↦ hbY (heq ▸ turn.final_mem))
      rcases ht with hs | ⟨hs,hn⟩
      · simp only [hs,sum_singleton] at he
        exact hbp8 (he ▸ hf)
      · have he' : 4+final=b+8 := by simpa [hs,Ne.symm hn] using he
        exact hbp4 ((show final=b+4 by omega) ▸ hf)
    have hw := PairEntranceShadow.endpoint_win_of_total_ne C Y b 8 final hbC hh turn hbY htotal
    change (completedTurnEndpoint ⟨⟨insert b C,8⟩,.p1⟩ Y).toPosition.value≠.loss
    rw [PairEntranceShadow.reserve_endpoint_eq C Y b 8 hbY,hw]
    decide

/-- A winning tail pick must leave at least seven larger labels.
The reentry is on a smaller support; this statement does not assert infinite descent. -/
theorem winning_pick_bound (N q : ℕ) (hq : 23≤q) (hqN : q≤N)
    (hwin : (⟨support N,4⟩ : Position).moveOutcome q=.win) : q+7≤N := by
  by_contra hbound
  have hl : (⟨(support N).erase q,q-4⟩ : Position).value=.loss := by
    simp only [Position.moveOutcome,Position.afterPick,show ¬q<4 by omega,if_false] at hwin
    cases hv : (⟨(support N).erase q,q-4⟩ : Position).value <;> simp_all [Outcome.neg]
  have hmin : ∀ x∈(support N).erase q, 4≤x := by
    intro x hx
    simp only [support,mem_erase,mem_insert,mem_Icc] at hx
    omega
  have h4 : 4∈(support N).erase q := by simp [support]; omega
  have hcomp : q-4-4∈(support N).erase q := by simp [support]; omega
  have hdef : q-4∈(support N).erase q := by simp [support]; omega
  obtain ⟨w,hw,hh,hgt⟩ := NearMaximumPort.exists_winning_opening_gt_bound
    ((support N).erase q) 4 (q-4) (by omega) hmin h4 hcomp hdef (by omega) hl
  have hqw : q<w := by omega
  have hwN : w≤N := by
    simp only [support,mem_sdiff,mem_erase,mem_insert,mem_singleton,mem_Icc] at hw
    omega
  let C := ((support N).erase q \ {q-4}).erase w
  have hC (x : ℕ) : x∈C ↔
      x≠w ∧ (x≠q ∧ (x=4 ∨ 9≤x ∧ x≤N)) ∧ x≠q-4 := by
    simp [C,support]
  have hhigh : (⟨C,w⟩ : Position).value=.loss := by simpa [C,afterOpening] using hh
  have hset : insert (q-4) C=((support N).erase q).erase w := by
    ext x
    simp only [mem_insert,hC,support,mem_erase,mem_Icc]
    omega
  have hne : w≠q+4 := by
    intro heq
    have hn : (⟨insert (q-4) C,8⟩ : Position).value≠.win := by
      apply reserve_eight_nonwin C (q-4) (by omega)
      · intro x hx
        rw [hC] at hx
        omega
      · simp [hC]; omega
      · simp [hC]; omega
      · simp [hC]; omega
      · simp [hC]; omega
      · simp [hC]
      · simp [hC]; omega
      · simp [hC]; omega
      · simpa only [show q-4+8=w by omega] using hhigh
    have ht : TurnSet ⟨⟨(support N).erase q,q-4⟩,.p1⟩ {w} w :=
      ⟨by simp,singleton_subset_iff.mpr (mem_sdiff.mp hw).1,by simp; omega,Or.inl rfl⟩
    have hwe := PairEntranceShadow.turn_endpoint_win_of_loss _ _ _ ht hl
    change (⟨((support N).erase q) \ {w},w-(q-4)⟩ : Position).value=.win at hwe
    rw [sdiff_singleton_eq_erase,←hset,show w-(q-4)=8 by omega] at hwe
    exact hn hwe
  have h4C : 4∈C := by simp [hC]; omega
  have hd := PairEntranceShadow.loss_after_subsum C {4} w
    (singleton_subset_iff.mpr h4C) (by simp; omega) hhigh
  have hd' : (⟨C \ {4},w-4⟩ : Position).value=.loss := by simpa using hd
  have hn : (⟨C \ {4},w-4⟩ : Position).value≠.loss := by
    apply NearMaximumPort.value_ne_loss (C \ {4}) 9 (w-4) (by omega)
    · intro x hx
      simp only [mem_sdiff,hC,mem_singleton] at hx
      omega
    · simp [hC]; omega
    · simp [hC]; omega
    · simp [hC]; omega
    · omega
    · intro x hx
      simp only [mem_sdiff,hC,mem_singleton] at hx
      omega
  exact hn hd'

/-- Every available tail counter within six of the maximum is nonwinning, without parity assumptions. -/
theorem top_seven_pick_nonwin (N q : ℕ) (hq : 23≤q) (hqN : q≤N) (htop : N<q+7) :
    (⟨support N,4⟩ : Position).moveOutcome q≠.win := by
  exact fun hw ↦ (Nat.not_le_of_gt htop) (winning_pick_bound N q hq hqN hw)

/-- The upper-band result in the exact original score-evaluator vocabulary. -/
theorem source_top_seven_reply_nonloss (N q : ℕ) (hq : 23≤q) (hqN : q≤N)
    (htop : N<q+7) :
    valueAux ((insert 4 (Icc 9 N)).erase q) 0 (q-4) false≠.loss := by
  rw [←Position.value_eq_value_aux _ 0 (q-4) (by omega),Nat.sub_zero]
  simpa [Position.moveOutcome,Position.afterPick,not_lt.mpr (show 4≤q by omega),support]
    using top_seven_pick_nonwin N q hq hqN htop

/-- Exact remaining obligations after the top-seven exclusion: the tied tail,
the fourteen fixed labels 9..22, and the genuine middle band 23..N-7.
This conditional theorem does not discharge any of those obligations. -/
theorem nonwin_of_remaining_obligations (N : ℕ)
    (htied : (⟨Icc 9 N,0⟩ : Position).value≠.loss)
    (hsmall : ∀ q∈Icc 9 (min N 22),
      (⟨(support N).erase q,q-4⟩ : Position).value≠.loss)
    (hmiddle : ∀ q∈Icc 23 (N-7),
      (⟨(support N).erase q,q-4⟩ : Position).value≠.loss) :
    (⟨support N,4⟩ : Position).value≠.win := by
  have h4 : 4∈support N := by simp [support]
  have hc : ¬(support N).sum (fun x ↦ x)<4 :=
    not_lt.mpr (single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) h4)
  rw [Position.value_eq_best_move_outcome _ (ne_empty_of_mem h4) hc,
    Outcome.best_ne_win_iff]
  rintro _ hm
  rcases List.mem_map.mp hm with ⟨⟨q,hq⟩,_,rfl⟩
  by_cases hq4 : q=4
  · subst q
    have he : (support N).erase 4=Icc 9 N := by simp [support]
    simpa [Position.moveOutcome,Position.afterPick,he] using htied
  · have hq9 : 9≤q ∧ q≤N := by simpa [support,hq4] using hq
    by_cases hq23 : q<23
    · have hs := hsmall q (by simp; omega)
      simpa [Position.moveOutcome,Position.afterPick,not_lt.mpr (show 4≤q by omega)] using hs
    · by_cases hband : q+7≤N
      · have hs := hmiddle q (by simp; omega)
        simpa [Position.moveOutcome,Position.afterPick,not_lt.mpr (show 4≤q by omega)] using hs
      · exact top_seven_pick_nonwin N q (by omega) hq9.2 (by omega)

/-- Concrete consumer of the remaining one-anchor obligations. The original
losing shadow is excluded only when all three displayed premises are proved. -/
theorem eight_shadow_nonloss_of_remaining_obligations (N : ℕ) (hN : 9≤N)
    (htied : (⟨Icc 9 N,0⟩ : Position).value≠.loss)
    (hsmall : ∀ q∈Icc 9 (min N 22),
      (⟨(support N).erase q,q-4⟩ : Position).value≠.loss)
    (hmiddle : ∀ q∈Icc 23 (N-7),
      (⟨(support N).erase q,q-4⟩ : Position).value≠.loss) :
    (⟨Icc 2 N \ {5,6,8},8⟩ : Position).value≠.loss := by
  exact eight_shadow_nonloss_of_anchor_nonwin N hN
    (nonwin_of_remaining_obligations N htied hsmall hmiddle)

#print axioms eight_shadow_loss_forces_anchor_win
#print axioms eight_shadow_nonloss_of_anchor_nonwin
#print axioms reserve_eight_nonwin
#print axioms winning_pick_bound
#print axioms top_seven_pick_nonwin
#print axioms source_top_seven_reply_nonloss
#print axioms nonwin_of_remaining_obligations
#print axioms eight_shadow_nonloss_of_remaining_obligations
end CatchUpResearch.OneAnchor
