import SparseControls

/-! Actual registered consumers and independent empty-family and dependent-factor controls. -/

namespace HyperbolicSparseReview

open Monoid.CoprodI SparsePresentation SparseSmallCancellation WeakPrefix

theorem native_step (h : GeometricInput) :
    OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2.H2 :=
  registered_from_geometric_input h

theorem native_parent
    (h1 : OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2.H1)
    (h : GeometricInput) : type_of% @HyperbolicGroupsResiduallyFinite.hyperbolic_exists_finiteIndex_ne_top :=
  OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2.main h1 (native_step h)

theorem empty_sites_force_empty_relations {R : Type*} (tag : R → Fin 32 → Empty) : IsEmpty R :=
  ⟨fun r => (tag r 0).elim⟩

theorem empty_relations_criterion {V A : Type*} [Group A] [DecidableEq V] [DecidableEq A]
    (tag : Empty → Fin 32 → V) (letter : Empty → Fin 32 → A) :
    SatisfiesCPrimeOneSixth (relator tag letter) :=
  sparse_relators_satisfy_CPrimeOneSixth tag letter (fun r => r.elim) (fun r => r.elim)
    (fun r => r.elim)

theorem empty_relations_injective {V A : Type*} [Group A]
    (tag : Empty → Fin 32 → V) (letter : Empty → Fin 32 → A) :
    ∀ v, Function.Injective (factorMap tag letter v) :=
  canonical_injective_of_relations tag letter (fun _ => MonoidHom.id A)
    (fun _ => fun _ _ h => h) (fun r => r.elim)

private abbrev Family (i : Bool) := Multiplicative (ZMod (if i then 3 else 2))

private def orderTwo : NeWord Family false false :=
  .singleton (Multiplicative.ofAdd (1 : ZMod 2)) (by decide)

private def orderThree : NeWord Family true true :=
  .singleton (Multiplicative.ofAdd (1 : ZMod 3)) (by decide)

theorem dependent_seams :
    WeaklyReduced orderTwo.toWord orderThree.toWord ∧
      WeaklyReduced orderThree.toWord orderThree.toWord ∧
      ¬ WeaklyReduced orderTwo.toWord orderTwo.toWord := by
  simp only [weaklyReduced_neWord_iff]
  decide

theorem single_involution_cyclically_reduced : WeaklyCyclicallyReduced orderTwo.toWord := by
  left
  decide

end HyperbolicSparseReview
