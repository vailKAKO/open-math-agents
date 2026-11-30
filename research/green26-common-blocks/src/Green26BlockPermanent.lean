import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permanent

open scoped BigOperators

namespace Green26BlockPermanent

/-- The permanent of a block upper triangular matrix is the product of the permanents
of its diagonal blocks, including empty blocks. -/
theorem permanent_blockTriangular {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [LinearOrder α] [CommSemiring R] {M : Matrix ι ι R} {b : ι → α}
    (h : M.BlockTriangular b) :
    M.permanent = ∏ a : α, (M.toSquareBlock b a).permanent := by
  classical
  let glue := fun e : ∀ a, Equiv.Perm {i // b i = a} => Equiv.ofFiberEquiv (f := b) (g := b) e
  have glue_apply (e : ∀ a, Equiv.Perm {i // b i = a}) (a) (i : {i // b i = a}) :
      glue e i = (e a i : ι) := by
    rcases i with ⟨i, rfl⟩
    rfl
  simp only [Matrix.permanent, Fintype.prod_sum]
  symm
  apply Fintype.sum_of_injective glue
  · intro e e' he
    funext a
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact (glue_apply e a i).symm.trans ((Equiv.congr_fun he i).trans (glue_apply e' a i))
  · intro σ hout
    by_contra hprod
    have hle (i : ι) : b (σ i) ≤ b i := by
      by_contra! hgt
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (h hgt))
    have heq (i : ι) : b (σ i) = b i := by
      apply le_antisymm (hle i)
      simpa using Equiv.Perm.perm_symm_on_of_perm_on_finite (f := σ)
        (p := fun j => b j ≤ b (σ i)) (fun j hj => (hle j).trans hj) (x := σ i) (le_refl _)
    apply hout
    refine ⟨fun a => Equiv.Perm.subtypePerm σ (p := fun i => b i = a)
      (fun i => by rw [heq i]), ?_⟩
    ext i
    rfl
  · intro e
    rw [← Fintype.prod_fiberwise b (fun i => M (glue e i) i)]
    apply Finset.prod_congr rfl
    intro a _
    apply Finset.prod_congr rfl
    intro i _
    change M (e a i) i = M (glue e i) i
    rw [glue_apply e a i]

end Green26BlockPermanent

#print axioms Green26BlockPermanent.permanent_blockTriangular
