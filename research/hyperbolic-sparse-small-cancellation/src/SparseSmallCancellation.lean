import SplitRelators
import CyclicConjugacy

/-!
# Small cancellation for the native sparse relators

Uses the weak-product and symmetrization definitions of Martin–Steenbock, §2.1.
The two geometric conclusions of Theorems 2.1–2.2 are explicit input to the final consumer.
-/

namespace SparseSmallCancellation

open Monoid.CoprodI SparsePresentation SplitRelators WeakPrefix
open scoped QuotientGroup

variable {A V R : Type*} [Group A] [DecidableEq V] [DecidableEq A]

def symmetrized (ρ : R → FreeProduct V A) : Set (FreeProduct V A) :=
  {g | WeaklyCyclicallyReduced (Word.equiv g) ∧ ∃ r, IsConj (ρ r) g ∨ IsConj (ρ r)⁻¹ g}

def IsPiece (S : Set (FreeProduct V A)) (p : Word (fun _ : V => A)) : Prop :=
  ∃ u v : Word (fun _ : V => A), p.prod * u.prod ∈ S ∧ p.prod * v.prod ∈ S ∧
    p.prod * u.prod ≠ p.prod * v.prod ∧ WeaklyReduced p u ∧ WeaklyReduced p v

def SatisfiesCPrimeOneSixth (ρ : R → FreeProduct V A) : Prop :=
  (∀ r, WeaklyCyclicallyReduced (Word.equiv (ρ r))) ∧
  (∀ g ∈ symmetrized ρ, 6 < (Word.equiv g).toList.length) ∧
  ∀ (p u : Word (fun _ : V => A)), IsPiece (symmetrized ρ) p →
    WeaklyReduced p u → p.prod * u.prod ∈ symmetrized ρ →
    6 * p.toList.length < (Word.equiv (p.prod * u.prod)).toList.length

private theorem equiv_prod (w : Word (fun _ : V => A)) : Word.equiv w.prod = w :=
  Word.equiv.apply_symm_apply w

omit [DecidableEq V] [DecidableEq A] in
private theorem inv_toList_length {i j : V} (w : NeWord (fun _ : V => A) i j) :
    w.inv.toList.length = w.toList.length := by
  induction w <;> simp [NeWord.inv, NeWord.toList, Nat.add_comm, *]

theorem weaklyCyclicallyReduced_inv (g : FreeProduct V A) :
    WeaklyCyclicallyReduced (Word.equiv g⁻¹) ↔ WeaklyCyclicallyReduced (Word.equiv g) := by
  by_cases h : g = 1
  · simp [h]
  obtain ⟨i, j, w, hw⟩ := NeWord.of_word (Word.equiv g) (by
    intro he
    apply h
    exact (Word.equiv.symm_apply_apply g).symm.trans (congrArg Word.prod he |>.trans Word.prod_empty))
  have hval : w.prod = g := by
    rw [NeWord.prod, hw]
    exact Word.equiv.symm_apply_apply _
  have hi : Word.equiv g⁻¹ = w.inv.toWord := by
    rw [← hval, ← NeWord.inv_prod]
    exact equiv_prod _
  rw [hi, ← hw, weaklyCyclicallyReduced_neWord_iff, weaklyCyclicallyReduced_neWord_iff,
    inv_toList_length, NeWord.inv_head, NeWord.inv_last, inv_inv]
  exact or_congr Iff.rfl ne_comm

theorem symmetrized_inv_closed (ρ : R → FreeProduct V A) {g : FreeProduct V A}
    (hg : g ∈ symmetrized ρ) : g⁻¹ ∈ symmetrized ρ := by
  have inv_conj {x y : FreeProduct V A} (h : IsConj x y) : IsConj x⁻¹ y⁻¹ := by
    obtain ⟨c, hc⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨c, by simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hc⟩
  obtain ⟨hweak, r, hr | hr⟩ := hg
  · exact ⟨(weaklyCyclicallyReduced_inv g).mpr hweak, r, Or.inr (inv_conj hr)⟩
  · exact ⟨(weaklyCyclicallyReduced_inv g).mpr hweak, r, Or.inl (by simpa using inv_conj hr)⟩

theorem symmetrized_weak_conj_closed (ρ : R → FreeProduct V A) {g h : FreeProduct V A}
    (hg : g ∈ symmetrized ρ) (hconj : IsConj g h)
    (hweak : WeaklyCyclicallyReduced (Word.equiv h)) : h ∈ symmetrized ρ := by
  obtain ⟨_, r, hr | hr⟩ := hg
  · exact ⟨hweak, r, Or.inl (hr.trans hconj)⟩
  · exact ⟨hweak, r, Or.inr (hr.trans hconj)⟩

theorem symmetrized_eq_splitRelatorSet (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1) :
    symmetrized (relator tag letter) = splitRelatorSet tag letter hinj hnonunit := by
  let S := splitRelatorSet tag letter hinj hnonunit
  have hlen (g : FreeProduct V A) (hg : g ∈ S) : 2 ≤ (Word.equiv g).toList.length := by
    obtain ⟨r, d, j, a, ha, rfl⟩ := hg
    rw [equiv_prod]
    exact (by decide : 2 ≤ 32).trans (splitWord_length_ge tag letter hinj hnonunit r d j a ha)
  have hcontact (g : FreeProduct V A) (hg : g ∈ S) (v : V) (a : A)
      (hv : IsEndTag (Word.equiv g) v) : (of (i := v) a : FreeProduct V A) * g * (of (i := v) a)⁻¹ ∈ S :=
    conjugate_at_end_mem_splitRelatorSet tag letter hinj hnonunit hg v a hv
  have hweak_conj {g b : FreeProduct V A} (hb : b ∈ S) (h : IsConj b g)
      (hg : WeaklyCyclicallyReduced (Word.equiv g)) : g ∈ S := by
    obtain ⟨x, rfl⟩ := isConj_iff.mp h
    exact mem_of_weaklyCyclicallyReduced_conjugate S hlen hcontact hb x hg
  ext g
  constructor
  · rintro ⟨hweak, r, hc | hc⟩
    · exact hweak_conj (relator_mem_splitRelatorSet tag letter hinj hnonunit r) hc hweak
    · exact hweak_conj (inv_relator_mem_splitRelatorSet tag letter hinj hnonunit r) hc hweak
  · intro hg
    refine ⟨?_, splitRelatorSet_conjugate tag letter hinj hnonunit hg⟩
    obtain ⟨r, d, j, a, ha, rfl⟩ := hg
    rw [equiv_prod]
    exact Or.inr (splitWord_weakly_reduced_ends tag letter hinj hnonunit r d j a ha)

theorem symmetrized_length_ge_32 (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    {g : FreeProduct V A} (hg : g ∈ symmetrized (relator tag letter)) :
    32 ≤ (Word.equiv g).toList.length := by
  rw [symmetrized_eq_splitRelatorSet tag letter hinj hnonunit] at hg
  obtain ⟨r, d, j, a, ha, rfl⟩ := hg
  rw [equiv_prod]
  exact splitWord_length_ge tag letter hinj hnonunit r d j a ha

theorem piece_length_le_two (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (hmeet : ∀ r s j k u v, j ≠ k → tag r j = tag s u → tag r k = tag s v → r = s)
    {p : Word (fun _ : V => A)} (hp : IsPiece (symmetrized (relator tag letter)) p) :
    p.toList.length ≤ 2 := by
  obtain ⟨u, v, hru, hrv, hne, hu, hv⟩ := hp
  rw [symmetrized_eq_splitRelatorSet tag letter hinj hnonunit] at hru hrv
  obtain ⟨r, d, j, a, ha, hr⟩ := hru
  obtain ⟨s, e, k, b, hb, hs⟩ := hrv
  exact weak_prefix_length_le_two tag letter hinj hnonunit hmeet ha hb hu hv hr.symm hs.symm hne

theorem sparse_relators_satisfy_CPrimeOneSixth (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (hmeet : ∀ r s j k u v, j ≠ k → tag r j = tag s u → tag r k = tag s v → r = s) :
    SatisfiesCPrimeOneSixth (relator tag letter) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hbase := relator_mem_splitRelatorSet tag letter hinj hnonunit r
    rw [← symmetrized_eq_splitRelatorSet tag letter hinj hnonunit] at hbase
    exact hbase.1
  · intro g hg
    exact (by decide : 6 < 32).trans_le (symmetrized_length_ge_32 tag letter hinj hnonunit hg)
  · intro p u hp _ hg
    have hshort := piece_length_le_two tag letter hinj hnonunit hmeet hp
    have hlong := symmetrized_length_ge_32 tag letter hinj hnonunit hg
    omega

theorem symmetrized_normalClosure (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1) :
    Subgroup.normalClosure (symmetrized (relator tag letter)) = relationSubgroup tag letter := by
  rw [symmetrized_eq_splitRelatorSet tag letter hinj hnonunit, splitRelatorSet_normalClosure]

/-- Missing geometric input for the actual sparse quotient. The kernel of the quotient is
generated normally by the original finite family; the symmetrized set can be infinite. -/
def GeometricInput : Prop :=
  ∀ (A : Type) [Group A] [Group.IsHyperbolic A] (V R : Type) [Finite V] [Finite R]
    [DecidableEq V] [DecidableEq A] (ρ : R → FreeProduct V A), SatisfiesCPrimeOneSixth ρ →
    let N := Subgroup.normalClosure (Set.range ρ)
    Group.IsHyperbolic (FreeProduct V A ⧸ N) ∧
      ∀ v : V, Function.Injective ((QuotientGroup.mk' N).comp (of (M := fun _ : V => A) (i := v)))

open OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R2 (H2)

/-- The native H2 consumes the proved overlap criterion and the two stated geometric conclusions. -/
theorem registered_from_geometric_input (h : GeometricInput) : H2 := by
  apply registered_from_canonical
  intro A _ _ V R _ _ tag letter hinj hmeet hnonunit
  classical
  exact h A V R (relator tag letter) (sparse_relators_satisfy_CPrimeOneSixth tag letter hinj hnonunit hmeet)

end SparseSmallCancellation

#print axioms SparseSmallCancellation.symmetrized_eq_splitRelatorSet
#print axioms SparseSmallCancellation.weaklyCyclicallyReduced_inv
#print axioms SparseSmallCancellation.symmetrized_inv_closed
#print axioms SparseSmallCancellation.symmetrized_weak_conj_closed
#print axioms SparseSmallCancellation.symmetrized_length_ge_32
#print axioms SparseSmallCancellation.piece_length_le_two
#print axioms SparseSmallCancellation.sparse_relators_satisfy_CPrimeOneSixth
#print axioms SparseSmallCancellation.symmetrized_normalClosure
#print axioms SparseSmallCancellation.registered_from_geometric_input
