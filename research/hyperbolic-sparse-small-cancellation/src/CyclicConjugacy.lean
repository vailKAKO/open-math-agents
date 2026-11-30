import WeakPrefix

/-! Weakly cyclically reduced conjugates in an indexed free product.
The endpoint criterion is from Martin–Steenbock, Section 2.1, p. 1623. -/

namespace WeakPrefix

open Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- A word of length at most one, or a word whose two ends do not cancel cyclically. -/
def WeaklyCyclicallyReduced (w : Word G) : Prop :=
  w.toList.length ≤ 1 ∨ WeaklyReduced w w

/-- The factor indexed by `v` occurs at the beginning or at the end of the word. -/
def IsEndTag (w : Word G) (v : ι) : Prop :=
  w.toList.head?.map Sigma.fst = some v ∨ w.toList.getLast?.map Sigma.fst = some v

/-- On a nonempty normal form this is the paper's comparison of the first syllable with the
inverse of the last, including the length-one exception. -/
theorem weaklyCyclicallyReduced_neWord_iff {i j : ι} (w : NeWord G i j) :
    WeaklyCyclicallyReduced w.toWord ↔
      w.toList.length ≤ 1 ∨ (⟨i, w.head⟩ : Sigma G) ≠ ⟨j, w.last⁻¹⟩ := by
  rw [WeaklyCyclicallyReduced, weaklyReduced_neWord_iff]
  refine or_congr Iff.rfl (not_congr ?_)
  constructor <;> intro h <;>
    simpa using (congrArg (fun x : Sigma G => (⟨x.1, x.2⁻¹⟩ : Sigma G)) h).symm

theorem isEndTag_neWord_iff {i j : ι} (w : NeWord G i j) (v : ι) :
    IsEndTag w.toWord v ↔ i = v ∨ j = v := by
  simp [IsEndTag, NeWord.toWord]

private def removeLast (w : Word G) : Word G where
  toList := w.toList.dropLast
  ne_one := fun x hx => w.ne_one x (w.toList.dropLast_prefix.sublist.subset hx)
  chain_ne := w.chain_ne.prefix w.toList.dropLast_prefix

private theorem prod_removeLast {i j : ι} (w : NeWord G i j) :
    w.prod = (removeLast w.toWord).prod * of w.last := by
  have hlist := List.dropLast_append_getLast? (l := w.toList) ⟨j, w.last⟩
    (by simp : (⟨j, w.last⟩ : Sigma G) ∈ w.toList.getLast?)
  change (w.toList.map (fun x : Sigma G => of x.2)).prod =
    (w.toList.dropLast.map (fun x : Sigma G => of x.2)).prod * of w.last
  calc
    _ = ((w.toList.dropLast ++ [(⟨j, w.last⟩ : Sigma G)]).map
        (fun x : Sigma G => of x.2)).prod := by
      rw [hlist]
    _ = _ := by simp

variable [DecidableEq ι] [∀ i, DecidableEq (G i)]

private theorem normalForm_of_prod (w : Word G) : Word.equiv w.prod = w :=
  Word.equiv.apply_symm_apply w

private theorem prod_normalForm (g : Monoid.CoprodI G) : (Word.equiv g).prod = g :=
  Word.equiv.symm_apply_apply g

/-- The conjugating word and its inverse both survive when the innermost syllable's factor
differs from both endpoint factors. -/
theorem normalForm_wrap {i j k l : ι} (h : NeWord G i j) (s : NeWord G k l)
    (hleft : j ≠ k) (hright : l ≠ j) :
    Word.equiv (h.prod * s.prod * h.prod⁻¹) =
      (NeWord.append (NeWord.append h hleft s) hright h.inv).toWord := by
  let w := NeWord.append (NeWord.append h hleft s) hright h.inv
  change _ = w.toWord
  rw [← normalForm_of_prod w.toWord]
  congr 1
  change _ = w.prod
  simp [w]

/-- The two endpoints of the resulting normal form are a syllable and its inverse. -/
theorem not_weaklyCyclicallyReduced_wrap {i j k l : ι} (h : NeWord G i j) (s : NeWord G k l)
    (hleft : j ≠ k) (hright : l ≠ j) :
    ¬ WeaklyCyclicallyReduced (Word.equiv (h.prod * s.prod * h.prod⁻¹)) := by
  rw [normalForm_wrap h s hleft hright, weaklyCyclicallyReduced_neWord_iff]
  rintro (hlen | hseam)
  · have hh := List.length_pos_iff.mpr h.toList_ne_nil
    have hs := List.length_pos_iff.mpr s.toList_ne_nil
    simp only [NeWord.toList, List.length_append] at hlen
    omega
  · exact hseam (by simp)

/-- Closure under conjugation by syllables from endpoint factors suffices for closure under all
weakly cyclically reduced conjugates of members of a set of words of length at least two. -/
theorem mem_of_weaklyCyclicallyReduced_conjugate (S : Set (Monoid.CoprodI G))
    (hlen : ∀ s ∈ S, 2 ≤ (Word.equiv s).toList.length)
    (hclosure : ∀ s ∈ S, ∀ (v : ι) (x : G v), IsEndTag (Word.equiv s) v →
      of x * s * (of x)⁻¹ ∈ S)
    {s : Monoid.CoprodI G} (hs : s ∈ S) (h : Monoid.CoprodI G)
    (hc : WeaklyCyclicallyReduced (Word.equiv (h * s * h⁻¹))) : h * s * h⁻¹ ∈ S := by
  suffices aux : ∀ (n : ℕ) (a : Monoid.CoprodI G), (Word.equiv a).toList.length = n →
      ∀ t ∈ S, WeaklyCyclicallyReduced (Word.equiv (a * t * a⁻¹)) → a * t * a⁻¹ ∈ S from
    aux _ h rfl s hs hc
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a hn t ht hcyc
    by_cases ha : a = 1
    · simpa [ha] using ht
    obtain ⟨i, j, w, hw⟩ := NeWord.of_word (Word.equiv a) (by
      intro e
      apply ha
      rw [← prod_normalForm a, e, Word.prod_empty])
    have hwprod : w.prod = a := by
      rw [NeWord.prod, hw, prod_normalForm]
    obtain ⟨k, l, q, hq⟩ := NeWord.of_word (Word.equiv t) (by
      intro e
      have htlen := hlen t ht
      simp [e] at htlen)
    have hqprod : q.prod = t := by
      rw [NeWord.prod, hq, prod_normalForm]
    by_cases hend : IsEndTag (Word.equiv t) j
    · let a' := (removeLast w.toWord).prod
      let x := (of w.last : Monoid.CoprodI G)
      have ha' : a = a' * x := hwprod.symm.trans (prod_removeLast w)
      have hn' : (Word.equiv a').toList.length < n := by
        rw [← hn, ← hw]
        change (Word.equiv (removeLast w.toWord).prod).toList.length < w.toList.length
        rw [normalForm_of_prod]
        change w.toList.dropLast.length < w.toList.length
        have hwlen := List.length_pos_iff.mpr w.toList_ne_nil
        rw [List.length_dropLast]
        omega
      have heq : a * t * a⁻¹ = a' * (x * t * x⁻¹) * a'⁻¹ := by simp [ha', mul_assoc]
      rw [heq] at hcyc ⊢
      exact ih _ hn' a' rfl _ (hclosure t ht j w.last hend) hcyc
    · rw [← hq, isEndTag_neWord_iff, not_or] at hend
      have hncyc := not_weaklyCyclicallyReduced_wrap w q (Ne.symm hend.1) hend.2
      rw [hwprod, hqprod] at hncyc
      exact (hncyc hcyc).elim

end WeakPrefix

#print axioms WeakPrefix.weaklyCyclicallyReduced_neWord_iff
#print axioms WeakPrefix.isEndTag_neWord_iff
#print axioms WeakPrefix.normalForm_wrap
#print axioms WeakPrefix.not_weaklyCyclicallyReduced_wrap
#print axioms WeakPrefix.mem_of_weaklyCyclicallyReduced_conjugate
