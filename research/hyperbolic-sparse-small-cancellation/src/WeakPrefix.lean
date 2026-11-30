import Mathlib.GroupTheory.CoprodI

/-!
# Weakly reduced products in an indexed free product

The seam condition is the definition in [Martin–Steenbock, Section 2.1, p. 1623]
(https://www.numdam.org/article/AIF_2017__67_4_1613_0.pdf).
The factors at the seam may coincide. Two noninverse syllables in the same
factor combine into one, so the prefix guaranteed to survive ends immediately
before the final syllable of the left word.
-/

namespace WeakPrefix

open Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- The last syllable on the left and the inverse of the first on the right differ
as tagged group elements whenever both words are nonempty. -/
def WeaklyReduced (p u : Word G) : Prop :=
  ∀ x ∈ p.toList.getLast?, ∀ y ∈ u.toList.head?, x ≠ ⟨y.1, y.2⁻¹⟩

theorem weaklyReduced_neWord_iff {i j k l : ι} (p : NeWord G i j) (u : NeWord G k l) :
    WeaklyReduced p.toWord u.toWord ↔ (⟨j, p.last⟩ : Sigma G) ≠ ⟨k, u.head⁻¹⟩ := by
  simp [WeaklyReduced, NeWord.toWord]

/-- When the factors agree, the seam is weakly reduced exactly when the merged syllable survives. -/
theorem weaklyReduced_same_factor_iff {i j l : ι} (p : NeWord G i j) (u : NeWord G j l) :
    WeaklyReduced p.toWord u.toWord ↔ p.last * u.head ≠ 1 := by
  simp [weaklyReduced_neWord_iff, mul_eq_one_iff_eq_inv]

private theorem join_nonempty {i j k l : ι} (p : NeWord G i j) (u : NeWord G k l)
    (h : (⟨j, p.last⟩ : Sigma G) ≠ ⟨k, u.head⁻¹⟩) :
    ∃ w : NeWord G i l, w.prod = p.prod * u.prod ∧ p.toList.dropLast <+: w.toList := by
  induction p with
  | @singleton i x hx =>
    by_cases hik : i = k
    · subst k
      have hmul : x * u.head ≠ 1 :=
        fun e => h (congrArg (Sigma.mk i) (eq_inv_of_mul_eq_one_left e))
      exact ⟨u.mulHead x hmul, by simp, by simp⟩
    · exact ⟨NeWord.append (.singleton x hx) hik u, by simp, by simp⟩
  | append a hdiff b _ ih =>
    obtain ⟨w, hprod, hprefix⟩ := ih h
    refine ⟨NeWord.append a hdiff w, by simp [hprod, mul_assoc], ?_⟩
    simpa only [NeWord.toList, List.dropLast_append_of_ne_nil b.toList_ne_nil,
      List.prefix_append_right_inj] using hprefix

variable [DecidableEq ι] [∀ i, DecidableEq (G i)]

/-- Test the two actual endpoints, accepting an empty side. -/
def weaklyReduced? (p u : Word G) : Bool :=
  match p.toList.getLast?, u.toList.head? with
  | some x, some y => decide (x ≠ ⟨y.1, y.2⁻¹⟩)
  | _, _ => true

theorem weaklyReduced?_eq_true (p u : Word G) : weaklyReduced? p u = true ↔ WeaklyReduced p u := by
  unfold weaklyReduced? WeaklyReduced
  cases p.toList.getLast? <;> cases u.toList.head? <;> simp

private theorem equiv_prod (p : Word G) : Word.equiv p.prod = p :=
  Word.equiv.apply_symm_apply p

/-- All but the last syllable of `p` form an unchanged prefix of the normal form of `p * u`. -/
theorem dropLast_isPrefix_mul (p u : Word G) (h : WeaklyReduced p u) :
    p.toList.dropLast <+: (Word.equiv (p.prod * u.prod)).toList := by
  by_cases hp : p = Word.empty
  · subst p
    simp
  by_cases hu : u = Word.empty
  · subst u
    simpa [equiv_prod] using p.toList.dropLast_prefix
  obtain ⟨i, j, p, rfl⟩ := NeWord.of_word p hp
  obtain ⟨k, l, u, rfl⟩ := NeWord.of_word u hu
  have hseam := (weaklyReduced_neWord_iff p u).mp h
  obtain ⟨w, hw, hprefix⟩ := join_nonempty p u hseam
  change p.toList.dropLast <+: (Word.equiv (p.prod * u.prod)).toList
  rw [← hw, NeWord.prod, equiv_prod]
  exact hprefix

/-- A weakly reduced product retains every initial segment strictly shorter than the left word. -/
theorem take_mul_of_weaklyReduced (p u : Word G) (h : WeaklyReduced p u)
    (n : ℕ) (hn : n < p.toList.length) :
    (Word.equiv (p.prod * u.prod)).toList.take n = p.toList.take n := by
  have take_eq {a b : List (Sigma G)} (hab : a <+: b) (hlen : n ≤ a.length) :
      b.take n = a.take n := by
    obtain ⟨tail, rfl⟩ := hab
    exact List.take_append_of_le_length hlen
  have hlen : n ≤ p.toList.dropLast.length := by rw [List.length_dropLast]; omega
  exact (take_eq (dropLast_isPrefix_mul p u h) hlen).trans
    (take_eq p.toList.dropLast_prefix hlen).symm

/-- The first two full syllables determine the first two syllables of the product if
the weak prefix has length at least three. -/
theorem take_two_mul_of_weaklyReduced (p u : Word G) (h : WeaklyReduced p u)
    (hlen : 3 ≤ p.toList.length) :
    (Word.equiv (p.prod * u.prod)).toList.take 2 = p.toList.take 2 :=
  take_mul_of_weaklyReduced p u h 2 hlen

end WeakPrefix

namespace WeakPrefix.Controls

open Monoid.CoprodI

private abbrev G (_ : Bool) := Multiplicative ℤ

private def step (i : Bool) : NeWord G i i :=
  .singleton (Multiplicative.ofAdd (1 : ℤ)) (by change (1 : ℤ) ≠ 0; decide)

private def triple : NeWord G false false :=
  .append (.append (step false) (by decide) (step true)) (by decide) (step false)

#guard weaklyReduced? triple.toWord (step false).toWord
#guard weaklyReduced? triple.toWord (step true).toWord
#guard !(weaklyReduced? triple.toWord triple.inv.toWord)

example : (Word.equiv (triple.prod * (step false).prod)).toList =
    [(⟨false, Multiplicative.ofAdd 1⟩ : Sigma G), ⟨true, Multiplicative.ofAdd 1⟩,
      ⟨false, Multiplicative.ofAdd 2⟩] := by decide

example : (Word.equiv (triple.prod * triple.inv.prod)).toList = [] := by
  rw [NeWord.inv_prod, mul_inv_cancel, ← Word.prod_empty (M := G), equiv_prod]
  rfl

end WeakPrefix.Controls

#print axioms WeakPrefix.weaklyReduced_neWord_iff
#print axioms WeakPrefix.weaklyReduced_same_factor_iff
#print axioms WeakPrefix.weaklyReduced?_eq_true
#print axioms WeakPrefix.dropLast_isPrefix_mul
#print axioms WeakPrefix.take_mul_of_weaklyReduced
#print axioms WeakPrefix.take_two_mul_of_weaklyReduced
