import OMAReductions.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2
import Mathlib

/-!
# Relative presentation for the sparse-relator hypothesis

The registration by yuka30240 uses the criterion in Martin and Steenbock,
*A combination theorem for cubulation in small cancellation theory over free products*,
Ann. Inst. Fourier 67 (2017), §2.1, doi:10.5802/aif.3118.
-/

namespace SparsePresentation

open Monoid.CoprodI
open scoped QuotientGroup

variable {A V R : Type*} [Group A]

/-- Indexed free product of the native copies of `A`. -/
abbrev FreeProduct (V A : Type*) [Group A] := Monoid.CoprodI (fun _ : V => A)

def relator (tag : R → Fin 32 → V) (letter : R → Fin 32 → A) (r : R) : FreeProduct V A :=
  (List.ofFn fun j => of (i := tag r j) (letter r j)).prod

def relationSubgroup (tag : R → Fin 32 → V) (letter : R → Fin 32 → A) :
    Subgroup (FreeProduct V A) :=
  Subgroup.normalClosure (Set.range (relator tag letter))

instance (tag : R → Fin 32 → V) (letter : R → Fin 32 → A) :
    (relationSubgroup tag letter).Normal := Subgroup.normalClosure_normal

abbrev Presented (tag : R → Fin 32 → V) (letter : R → Fin 32 → A) :=
  FreeProduct V A ⧸ relationSubgroup tag letter

def factorMap (tag : R → Fin 32 → V) (letter : R → Fin 32 → A) (v : V) :
    A →* Presented tag letter :=
  (QuotientGroup.mk' (relationSubgroup tag letter)).comp (of (M := fun _ : V => A) (i := v))

theorem factorMaps_generate (tag : R → Fin 32 → V) (letter : R → Fin 32 → A) :
    (⨆ v, (factorMap tag letter v).range) = ⊤ := by
  rw [← range_eq_iSup (fun _ : V => A) (factorMap tag letter)]
  have hp : lift (factorMap tag letter) = QuotientGroup.mk' (relationSubgroup tag letter) := by
    apply ext_hom
    intro v
    rw [lift_comp_of]
    rfl
  rw [hp, MonoidHom.range_eq_top]
  exact QuotientGroup.mk'_surjective _

theorem factorMaps_relations (tag : R → Fin 32 → V) (letter : R → Fin 32 → A) (r : R) :
    (List.ofFn fun j => factorMap tag letter (tag r j) (letter r j)).prod = 1 := by
  have h := (QuotientGroup.eq_one_iff (relator tag letter r)).mpr
    (Subgroup.subset_normalClosure (s := Set.range (relator tag letter)) ⟨r, rfl⟩)
  change QuotientGroup.mk' (relationSubgroup tag letter) (relator tag letter r) = 1 at h
  simpa [relator, factorMap, map_list_prod, List.map_ofFn, Function.comp_def] using h

/-- Any family satisfying the registered relations factors uniquely through the same quotient. -/
theorem factorMaps_universal (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    {Q : Type*} [Group Q] (e : V → A →* Q)
    (hreln : ∀ r, (List.ofFn fun j => e (tag r j) (letter r j)).prod = 1) :
    ∃! f : Presented tag letter →* Q, ∀ v, f.comp (factorMap tag letter v) = e v := by
  have hk : relationSubgroup tag letter ≤ (lift e).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r, rfl⟩
    simpa [relator, map_list_prod, List.map_ofFn, Function.comp_def, MonoidHom.mem_ker] using hreln r
  let f := QuotientGroup.lift (relationSubgroup tag letter) (lift e) hk
  have hf (v : V) : f.comp (factorMap tag letter v) = e v := by
    ext a
    change QuotientGroup.lift (relationSubgroup tag letter) _ hk
      ((of (M := fun _ : V => A) (i := v) a : FreeProduct V A) : Presented tag letter) = e v a
    rw [QuotientGroup.lift_mk', lift_of]
  refine ⟨f, hf, fun g hg => ?_⟩
  apply QuotientGroup.monoidHom_ext
  apply ext_hom
  intro v
  simpa only [factorMap, MonoidHom.comp_assoc] using (hg v).trans (hf v).symm

theorem canonical_injective_of_relations (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    {Q : Type*} [Group Q] (e : V → A →* Q)
    (he : ∀ v, Function.Injective (e v))
    (hreln : ∀ r, (List.ofFn fun j => e (tag r j) (letter r j)).prod = 1) :
    ∀ v, Function.Injective (factorMap tag letter v) := by
  obtain ⟨f, hf, _⟩ := factorMaps_universal tag letter e hreln
  intro v a b hab
  apply he v
  simpa only [← hf v, MonoidHom.comp_apply] using congrArg f hab

/-- If two relations have the same tail and different leading letters in one
factor, the canonical quotient identifies those letters. -/
theorem repeated_tail_forces_collision (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r s : R) (hlead : tag r 0 = tag s 0) (hne : letter r 0 ≠ letter s 0)
    (htag : ∀ j : Fin 31, tag r j.succ = tag s j.succ)
    (hletter : ∀ j : Fin 31, letter r j.succ = letter s j.succ) :
    ¬ Function.Injective (factorMap tag letter (tag s 0)) := by
  intro hinj
  apply hne
  apply hinj
  have htail :
      (List.ofFn fun j : Fin 31 => factorMap tag letter (tag r j.succ) (letter r j.succ)).prod =
        (List.ofFn fun j : Fin 31 => factorMap tag letter (tag s j.succ) (letter s j.succ)).prod := by
    congr 2
    funext j
    rw [htag, hletter]
  have hr := factorMaps_relations tag letter r
  have hs := factorMaps_relations tag letter s
  rw [List.ofFn_succ, List.prod_cons] at hr hs
  rw [hlead, htail] at hr
  exact mul_right_cancel (hr.trans hs.symm)

section Registered

open OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2 (H2)

/-- The injectivity of the canonical factor maps is necessary for the actual imported H2. -/
theorem registered_implies_canonical_injectivity (h : H2)
    (A : Type) [Group A] [Group.IsHyperbolic A]
    (V R : Type) [Finite V] [Finite R] (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r))
    (hmeet : ∀ r s j k u v, j ≠ k → tag r j = tag s u → tag r k = tag s v → r = s)
    (hnonunit : ∀ r j, letter r j ≠ 1) : ∀ v, Function.Injective (factorMap tag letter v) := by
  obtain ⟨Q, hQ, _, e, he, _, hreln⟩ := h A V R tag letter hinj hmeet hnonunit
  let _ : Group Q := hQ
  exact canonical_injective_of_relations tag letter e he hreln

/-- The canonical quotient gives the registered witness once its two remaining
properties have been proved uniformly over the native data. -/
theorem registered_from_canonical
    (h : ∀ (A : Type) [Group A] [Group.IsHyperbolic A]
      (V R : Type) [Finite V] [Finite R] (tag : R → Fin 32 → V) (letter : R → Fin 32 → A),
      (∀ r, Function.Injective (tag r)) →
      (∀ r s j k u v, j ≠ k → tag r j = tag s u → tag r k = tag s v → r = s) →
      (∀ r j, letter r j ≠ 1) →
      Group.IsHyperbolic (Presented tag letter) ∧ ∀ v, Function.Injective (factorMap tag letter v)) :
    H2 := by
  intro A _ _ V R _ _ tag letter hinj hmeet hnonunit
  obtain ⟨hhyperbolic, hembed⟩ := h A V R tag letter hinj hmeet hnonunit
  exact ⟨Presented tag letter, inferInstance, hhyperbolic, factorMap tag letter,
    hembed, factorMaps_generate tag letter, factorMaps_relations tag letter⟩

end Registered

end SparsePresentation

#print axioms SparsePresentation.factorMaps_generate
#print axioms SparsePresentation.factorMaps_relations
#print axioms SparsePresentation.factorMaps_universal
#print axioms SparsePresentation.canonical_injective_of_relations
#print axioms SparsePresentation.repeated_tail_forces_collision
#print axioms SparsePresentation.registered_implies_canonical_injectivity
#print axioms SparsePresentation.registered_from_canonical
