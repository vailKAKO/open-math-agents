import FormalConjectures.ErdosProblems.«912»
import OMAReductions.R_Erdos912_erdos_912_R2_H2_R1
import TailAsymptotic

/-! Consumer, statement, boundary and transitive axiom checks. -/

open Filter Finset Erdos912WindowMoments Erdos912PrimeCollisionTail
open scoped Topology

namespace Erdos912CollisionAudit

-- The tail is a filter on the very same prime-image finset as the registered windows.
example (n : ℕ) (a : ℝ) :
    tailOccupied a n =
      (by
        classical
        exact
          ((((range (n + 1)).filter (fun p => p.Prime ∧ n < p * p)).image (fun p => n / p)).filter
            (fun j : ℕ => a * Real.sqrt ((n : ℝ) / Real.log n) < (j : ℝ)) : Finset ℕ)) := rfl

example (hlower : OMA.R_Erdos912_erdos_912_R2_H2_R1.H1)
    (hupper : OMA.R_Erdos912_erdos_912_R2_H2_R1.H2) :
    OMA.R_Erdos912_erdos_912_R2.H2 :=
  OMA.R_Erdos912_erdos_912_R2_H2_R1.main hlower hupper

example (hlower : WindowMomentLimits false) (hupper : WindowMomentLimits true) :
    OMA.R_Erdos912_erdos_912_R2.H2 :=
  parent_of_moments hlower hupper

example :
    ∃ C : ℝ, 0 < C ∧ ∀ a₀ : ℝ, 0 < a₀ →
      ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, a₀ ≤ a →
        (∑ j ∈ tailBins a n, ((primeMultiplicity n j).choose 2 : ℝ)) / scale n
          ≤ C / a ^ 3 :=
  uniform_tail_collision_bound

example {A : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    (hsmall : Tendsto (fun n => A n / Real.sqrt (Real.log n)) atTop (𝓝 0)) :
    Tendsto (fun n => A n * ((tailOccupied (A n) n).card : ℝ) / scale n) atTop (𝓝 2) :=
  tendsto_tail_occupied hA hsmall

theorem native_fibre_controls :
    primeFibre 14 2 = {5, 7} ∧ 5 ∉ primeFibre 25 5 := by decide

theorem strict_cut_control : 2 ∉ tailBins (2 / scale 14) 14 := by
  have hy := scale_pos_of_one_lt (by decide : 1 < 14)
  intro h
  have hc := (mem_filter.mp h).2
  rw [div_mul_cancel₀ _ hy.ne'] at hc
  norm_num at hc

theorem closed_prime_endpoint_control :
    tailPrimes (1 / scale 14) 14 = {5, 7} := by
  have hy := scale_pos_of_one_lt (by decide : 1 < 14)
  rw [tailPrimes_eq 14 (by positivity)]
  have hE : Erdos912PrimeFirstMoment.reciprocalCut (1 / scale 14) 14 = 7 := by
    rw [Erdos912PrimeFirstMoment.reciprocalCut, div_mul_cancel₀ _ hy.ne']
    norm_num
  have hs : Nat.sqrt 14 = 3 := le_antisymm
    (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide : 14 < 4 * 4)))
    (Nat.le_sqrt.mpr (by decide : 3 * 3 ≤ 14))
  rw [hE, ← Nat.cast_ofNat (R := ℝ) (n := 7), Nat.floor_natCast, hs]
  decide

private def momentData (xs : List ℕ) : ℕ × ℕ × ℕ :=
  (xs.sum, (xs.map fun d => d.choose 2).sum, (xs.filter fun d => 0 < d).length)

theorem equal_first_two_moments_different_occupancy :
    momentData [3, 1, 1, 1] = (6, 3, 4) ∧ momentData [2, 2, 2, 0] = (6, 3, 3) := by decide

noncomputable def fourthRootLog (n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.log n))

theorem tendsto_fourthRootLog_tail :
    Tendsto (fun n => fourthRootLog n * ((tailOccupied (fourthRootLog n) n).card : ℝ) / scale n)
      atTop (𝓝 2) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hA : Tendsto fourthRootLog atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hlog)
  apply tendsto_tail_occupied hA
  refine (hA.const_div_atTop 1).congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with n hn
  have hpos : 0 < fourthRootLog n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn)
  have hs : fourthRootLog n ^ 2 = Real.sqrt (Real.log n) := Real.sq_sqrt (Real.sqrt_nonneg _)
  change 1 / fourthRootLog n = fourthRootLog n / Real.sqrt (Real.log n)
  rw [← hs]
  field_simp [hpos.ne']

end Erdos912CollisionAudit

#check @Erdos912.erdos_912
#check @OMA.R_Erdos912_erdos_912_R2_H2_R1.main
#print axioms OMA.R_Erdos912_erdos_912_R2_H2_R1.main
#print axioms Erdos912WindowMoments.window_of_moments
#print axioms Erdos884.prime_pairs_bound
#print axioms OMAPNT.tendsto_primeCounting_div
#print axioms Erdos912PrimeCollisionTail.mem_primeFibre_iff
#print axioms Erdos912PrimeCollisionTail.second_moment_eq_pairs
#print axioms Erdos912PrimeCollisionTail.tailOccupied_eq
#print axioms Erdos912PrimeCollisionTail.first_tail_moment_eq_primes
#print axioms Erdos912PrimeCollisionTail.abs_tail_occupancy_deficit
#print axioms Erdos912PrimeCollisionTail.scale_pos_of_one_lt
#print axioms Erdos912PrimeCollisionTail.scale_sq_mul_log
#print axioms Erdos912PrimeCollisionTail.tailCollision_eq_zero_of_short_gap
#print axioms Erdos912PrimeCollisionTail.uniform_tail_collision_bound
#print axioms Erdos912PrimeCollisionTail.window_second_moment_bound
#print axioms Erdos912PrimeCollisionTail.uniform_tail_occupancy_deficit
#print axioms Erdos912PrimeCollisionTail.tailPrimes_eq
#print axioms Erdos912PrimeCollisionTail.tendsto_tail_primes
#print axioms Erdos912PrimeCollisionTail.tendsto_tail_occupied
#print axioms Erdos912CollisionAudit.native_fibre_controls
#print axioms Erdos912CollisionAudit.strict_cut_control
#print axioms Erdos912CollisionAudit.closed_prime_endpoint_control
#print axioms Erdos912CollisionAudit.equal_first_two_moments_different_occupancy
#print axioms Erdos912CollisionAudit.tendsto_fourthRootLog_tail
