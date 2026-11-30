import FormalConjectures.ErdosProblems.«633»
import Erdos633SquareCriterion

/-! The isolated proof checks against the exact declaration imported from the
pinned Formal Conjectures file. -/
namespace Kako.Geometry.Unit06

theorem same_cuttable_definition :
    Original633.IsCuttable = Erdos633.IsCuttable := rfl

theorem exact_imported_criterion :
    type_of% @Erdos633.isCuttable_iff_isSquare_of_linearIndependent :=
  @Original633.isCuttable_iff_isSquare_of_linearIndependent

#print axioms same_cuttable_definition
#print axioms exact_imported_criterion

end Kako.Geometry.Unit06
