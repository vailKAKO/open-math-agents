import CyclicFibers

/-! Consumer, boundary cases and axiom audits for finite cyclic fibers. -/

open FugledeCyclicFibers FugledePrimePower

variable {M d : ℕ} [NeZero M] [NeZero d]

example (x : ZMod M) (r : ZMod d) : (pointEquiv M d).symm (point x r) = (x, r) :=
  (pointEquiv M d).symm_apply_apply (x, r)

example (W : Finset (ZMod (M * d))) (C : Finset (ZMod M))
    (h : ∀ r : ZMod d, ∀ y : ZMod M, ∃! p : (fiber W r) × C, p.1.val + p.2.val = y) :
    ∀ z : ZMod (M * d), ∃! p : W × (liftComplement (d := d) C), p.1.val + p.2.val = z :=
  lift_fiber_tilings W C h

example : (pointEquiv 1 4).symm (3 : ZMod (1 * 4)) = (0, 3) := by decide
example : (pointEquiv 4 1).symm (3 : ZMod (4 * 1)) = (3, 0) := by decide

example : point (17 : ZMod 18) (1 : ZMod 2) + point (2 : ZMod 18) (0 : ZMod 2) =
    point (1 : ZMod 18) (1 : ZMod 2) := by decide

example : point (0 : ZMod 18) (1 : ZMod 2) + point (0 : ZMod 18) (1 : ZMod 2) ≠
    point (0 + 0 : ZMod 18) (1 + 1 : ZMod 2) := by decide

example : fiber (M := 18) (d := 2) {0, 3, 12, 15, 24, 27} 0 = {0, 6, 12} := by decide
example : fiber (M := 18) (d := 2) {0, 3, 12, 15, 24, 27} 1 = {1, 7, 13} := by decide
example : liftComplement (d := 2) ({0, 1, 2, 3, 4, 5} : Finset (ZMod 18)) =
    {0, 2, 4, 6, 8, 10} := by decide

#print axioms FugledeCyclicFibers.point
#print axioms FugledeCyclicFibers.point_val
#print axioms FugledeCyclicFibers.pointEquiv
#print axioms FugledeCyclicFibers.pointEquiv_apply
#print axioms FugledeCyclicFibers.point_eq_iff
#print axioms FugledeCyclicFibers.point_add_zero
#print axioms FugledeCyclicFibers.fiber
#print axioms FugledeCyclicFibers.mem_fiber
#print axioms FugledeCyclicFibers.card_eq_sum_fibers
#print axioms FugledeCyclicFibers.liftComplement
#print axioms FugledeCyclicFibers.lift_fiber_tilings
