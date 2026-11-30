import Mathlib
import WeakPrefix
import SparsePresentation

/-!
The weak-prefix condition is from Martin–Steenbock §2.1 (2017), pp. 1623–1624.
The allowed change at an end comes from splitting a syllable at the cyclic cut.
-/

namespace SplitRelators

open Monoid.CoprodI

variable {A V R : Type*} [Group A]

/-- The two orientations of a cyclic interval, with addition modulo the relator length. -/
def position (backward : Bool) (start offset : Fin 32) : Fin 32 :=
  if backward then start - offset else start + offset

private def step (backward : Bool) : Fin 32 := if backward then -1 else 1

@[simp] theorem position_zero (backward : Bool) (start : Fin 32) :
    position backward start 0 = start := by cases backward <;> simp [position]

theorem position_injective (backward : Bool) (start : Fin 32) :
    Function.Injective (position backward start) := by
  intro i j hij
  cases backward <;> simpa [position, sub_eq_add_neg] using hij

private theorem position_succ (backward : Bool) (start i : Fin 32) :
    position backward start (i + 1) = position backward start i + step backward := by
  cases backward <;> simp [position, step, sub_eq_add_neg, add_assoc]
  exact add_comm _ _

private theorem step_injective : Function.Injective step := by
  intro d e h
  cases d <;> cases e
  · rfl
  · exact ((by decide : (1 : Fin 32) ≠ -1) h).elim
  · exact ((by decide : (-1 : Fin 32) ≠ 1) h).elim
  · rfl

/-- Two consecutive tags determine the relation, orientation and cyclic start. -/
theorem consecutive_tags_rigid (tag : R → Fin 32 → V)
    (hinj : ∀ r, Function.Injective (tag r))
    (hmeet : ∀ r s j k u v, j ≠ k → tag r j = tag s u → tag r k = tag s v → r = s)
    {r s : R} {d e : Bool} {j k i : Fin 32}
    (h₀ : tag r (position d j i) = tag s (position e k i))
    (h₁ : tag r (position d j (i + 1)) = tag s (position e k (i + 1))) :
    r = s ∧ d = e ∧ j = k := by
  have hne : i ≠ i + 1 := by
    intro h
    have h01 : (0 : Fin 32) = 1 := add_left_cancel (show i + 0 = i + 1 by rwa [add_zero])
    exact (by decide : (0 : Fin 32) ≠ 1) h01
  have hrs := hmeet r s _ _ _ _ ((position_injective d j).ne hne) h₀ h₁
  subst s
  have hp := hinj r h₀
  have hq := hinj r h₁
  rw [position_succ, position_succ, hp] at hq
  have hde := step_injective (add_left_cancel hq)
  subst e
  exact ⟨rfl, rfl, by cases d <;> simpa [position, sub_eq_add_neg] using hp⟩

private def signed (letter : R → Fin 32 → A) (r : R) (backward : Bool) (j : Fin 32) : A :=
  if backward then (letter r j)⁻¹ else letter r j

private theorem signed_ne_one (letter : R → Fin 32 → A) (h : ∀ r j, letter r j ≠ 1)
    (r : R) (backward : Bool) (j : Fin 32) : signed letter r backward j ≠ 1 := by
  cases backward <;> simpa [signed] using h r j

private abbrev Syllable (V A : Type*) := Σ _ : V, A

private theorem equiv_prod [DecidableEq V] [DecidableEq A] (w : Word (fun _ : V => A)) :
    Word.equiv w.prod = w := Word.equiv.apply_symm_apply w

private theorem last_tag_ne_first (tag : R → Fin 32 → V) (hinj : ∀ r, Function.Injective (tag r))
    (r : R) (d : Bool) (j : Fin 32) : tag r (position d j 31) ≠ tag r j := by
  intro h
  have hh : tag r (position d j 31) = tag r (position d j 0) := by simpa only [position_zero] using h
  exact (by decide : (31 : Fin 32) ≠ 0) (position_injective d j (hinj r hh))

private def core (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) (backward : Bool) (j : Fin 32) (first : A) : List (Syllable V A) :=
  List.ofFn fun i =>
    let k := position backward j i
    ⟨tag r k, if i = 0 then first else signed letter r backward k⟩

private noncomputable def endpoint (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) (backward : Bool) (j : Fin 32) (first : A) : List (Syllable V A) := by
  classical
  exact if signed letter r backward j * first⁻¹ = 1 then []
    else [⟨tag r j, signed letter r backward j * first⁻¹⟩]

private theorem getElem_core (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) (backward : Bool) (j : Fin 32) (first : A) (i : ℕ)
    (hi : i < (core tag letter r backward j first).length) :
    (core tag letter r backward j first)[i] =
      ⟨tag r (position backward j ⟨i, by simpa [core] using hi⟩),
        if i = 0 then first else signed letter r backward
          (position backward j ⟨i, by simpa [core] using hi⟩)⟩ := by
  simp only [core, List.getElem_ofFn, Fin.ext_iff, Fin.val_zero]

/-- The reduced word for a cyclic rotation, possibly with its leading syllable
split between the first and last positions. The leading part is nonidentity.
The trailing part may be empty. -/
noncomputable def splitWord (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (backward : Bool) (j : Fin 32) (first : A) (hfirst : first ≠ 1) :
    Word (fun _ : V => A) := by
  classical
  refine ⟨core tag letter r backward j first ++ endpoint tag letter r backward j first, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      dsimp
      split
      · exact hfirst
      · exact signed_ne_one letter hnonunit r backward (position backward j i)
    · unfold endpoint at hx
      split at hx
      · simp at hx
      · obtain rfl := List.mem_singleton.mp hx
        assumption
  · have hc : (core tag letter r backward j first).IsChain
        (fun x y => x.1 ≠ y.1) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [getElem_core, getElem_core]
      exact ((hinj r).comp (position_injective backward j)).ne (by
        intro he
        have hval : i = i + 1 := congrArg Fin.val he
        omega)
    unfold endpoint
    split
    · simpa using hc
    · apply hc.append (List.isChain_singleton _)
      intro x hx y hy
      have hlen : 31 < (core tag letter r backward j first).length := by simp [core]
      have hx' : x = (core tag letter r backward j first)[31] := by
        simpa [List.getLast?_eq_getElem?, core] using hx.symm
      obtain rfl : y = ⟨tag r j, signed letter r backward j * first⁻¹⟩ := by simpa using hy.symm
      rw [hx', getElem_core]
      exact last_tag_ne_first tag hinj r backward j

theorem splitWord_length (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (backward : Bool) (j : Fin 32) (first : A) (hfirst : first ≠ 1) [DecidableEq A] :
    (splitWord tag letter hinj hnonunit r backward j first hfirst).toList.length =
      if first = signed letter r backward j then 32 else 33 := by
  classical
  change (core tag letter r backward j first ++ endpoint tag letter r backward j first).length = _
  by_cases heq : first = signed letter r backward j
  · simp [core, endpoint, heq]
  · have hmul : signed letter r backward j * first⁻¹ ≠ 1 := fun h => heq (mul_inv_eq_one.mp h).symm
    simp [core, endpoint, heq, hmul]

theorem splitWord_length_ge (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (backward : Bool) (j : Fin 32) (first : A) (hfirst : first ≠ 1) :
    32 ≤ (splitWord tag letter hinj hnonunit r backward j first hfirst).toList.length := by
  classical
  rw [splitWord_length]
  split <;> decide

private theorem splitWord_take_two (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (backward : Bool) (j : Fin 32) (first : A) (hfirst : first ≠ 1) :
    (splitWord tag letter hinj hnonunit r backward j first hfirst).toList.take 2 =
      [⟨tag r j, first⟩,
       ⟨tag r (position backward j 1), signed letter r backward (position backward j 1)⟩] := by
  change (core tag letter r backward j first ++ endpoint tag letter r backward j first).take 2 = _
  rw [List.take_append_of_le_length (by simp [core]), core, List.ofFn_succ, List.ofFn_succ]
  simp only [position_zero, ↓reduceIte, List.take_succ_cons, List.take_zero, Fin.succ_ne_zero]
  rfl

/-- The first two full syllables determine the entire oriented word, including its split. -/
theorem splitWord_eq_of_take_two (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (hmeet : ∀ r s j k u v, j ≠ k → tag r j = tag s u → tag r k = tag s v → r = s)
    {r s : R} {d e : Bool} {j k : Fin 32} {a b : A} (ha : a ≠ 1) (hb : b ≠ 1)
    (h : (splitWord tag letter hinj hnonunit r d j a ha).toList.take 2 =
       (splitWord tag letter hinj hnonunit s e k b hb).toList.take 2) :
    splitWord tag letter hinj hnonunit r d j a ha =
      splitWord tag letter hinj hnonunit s e k b hb := by
  rw [splitWord_take_two, splitWord_take_two] at h
  obtain ⟨hhead, htail⟩ := List.cons.inj h
  have htag₀ : tag r (position d j 0) = tag s (position e k 0) := by
    simpa only [position_zero] using congrArg Sigma.fst hhead
  have htag₁ : tag r (position d j (0 + 1)) = tag s (position e k (0 + 1)) := by
    simpa only [zero_add] using congrArg Sigma.fst (List.cons.inj htail).1
  obtain ⟨rfl, rfl, rfl⟩ := consecutive_tags_rigid tag hinj hmeet htag₀ htag₁
  have hab : a = b := congrArg (fun x : Syllable V A => x.snd) hhead
  subst b
  rfl

set_option maxHeartbeats 1000000 in
/-- A weakly reduced common prefix of distinct split relators has at most two syllables. -/
theorem weak_prefix_length_le_two (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (hmeet : ∀ r s j k u v, j ≠ k → tag r j = tag s u → tag r k = tag s v → r = s)
    {r s : R} {d e : Bool} {j k : Fin 32} {a b : A} (ha : a ≠ 1) (hb : b ≠ 1)
    {p u v : Word (fun _ : V => A)} (hu : WeakPrefix.WeaklyReduced p u)
    (hv : WeakPrefix.WeaklyReduced p v)
    (hleft : p.prod * u.prod = (splitWord tag letter hinj hnonunit r d j a ha).prod)
    (hright : p.prod * v.prod = (splitWord tag letter hinj hnonunit s e k b hb).prod)
    (hne : p.prod * u.prod ≠ p.prod * v.prod) : p.toList.length ≤ 2 := by
  classical
  by_contra! hlong
  have hl := WeakPrefix.take_two_mul_of_weaklyReduced p u hu hlong
  have hr := WeakPrefix.take_two_mul_of_weaklyReduced p v hv hlong
  rw [hleft, equiv_prod] at hl
  rw [hright, equiv_prod] at hr
  have heq := splitWord_eq_of_take_two tag letter hinj hnonunit hmeet
    (r := r) (s := s) (d := d) (e := e) (j := j) (k := k) ha hb (hl.trans hr.symm)
  exact hne (hleft.trans ((congrArg (fun w : Word (fun _ : V => A) => w.prod) heq).trans hright.symm))

private theorem position_position (d : Bool) (j i k : Fin 32) :
    position d (position d j i) k = position d j (i + k) := by
  cases d <;> simp [position, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

open SparsePresentation (FreeProduct relator)

private def liftLetter (v : V) (a : A) : FreeProduct V A :=
  of (M := fun _ : V => A) (i := v) a

private def oriented (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) (d : Bool) (j : Fin 32) (i : Fin 32) : FreeProduct V A :=
  let k := position d j i
  liftLetter (tag r k) (signed letter r d k)

private def orderedLetters (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) (d : Bool) (j : Fin 32) : List (FreeProduct V A) :=
  List.ofFn (oriented tag letter r d j)

private def tailProd (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) (d : Bool) (j : Fin 32) : FreeProduct V A :=
  (List.ofFn fun i : Fin 31 => oriented tag letter r d j i.succ).prod

private theorem orderedLetters_cons (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) (d : Bool) (j : Fin 32) :
    orderedLetters tag letter r d j =
      liftLetter (tag r j) (signed letter r d j) ::
        List.ofFn (fun i : Fin 31 => oriented tag letter r d j i.succ) := by
  rw [orderedLetters, List.ofFn_succ]
  simp only [oriented, position_zero]

private theorem orderedLetters_shift (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) (d : Bool) (j offset : Fin 32) :
    orderedLetters tag letter r d (position d j offset) =
      (orderedLetters tag letter r d j).rotate offset.val := by
  apply List.ext_getElem (by simp [orderedLetters])
  intro i hi hj
  simp only [orderedLetters, List.getElem_rotate, List.length_ofFn, List.getElem_ofFn,
    oriented, position_position]
  have hfin : offset + (⟨i, by simpa [orderedLetters] using hi⟩ : Fin 32) =
      (⟨(i + offset.val) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) := by
    apply Fin.ext
    simp [Fin.add_def, Nat.add_comm]
  rw [hfin]

private theorem orderedLetters_next_prod (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) (d : Bool) (j : Fin 32) :
    (orderedLetters tag letter r d (position d j 1)).prod =
      tailProd tag letter r d j * liftLetter (tag r j) (signed letter r d j) := by
  rw [orderedLetters_shift, orderedLetters_cons]
  rw [show (1 : Fin 32).val = 0 + 1 by decide, List.rotate_cons_succ, List.rotate_zero,
    List.prod_append, List.prod_singleton]
  rfl

private theorem orderedLetters_forward (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) : (orderedLetters tag letter r false 0).prod = relator tag letter r := by
  simp [orderedLetters, oriented, position, signed, liftLetter, relator]

private theorem orderedLetters_inverse (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (r : R) : (orderedLetters tag letter r true 31).prod = (relator tag letter r)⁻¹ := by
  rw [← orderedLetters_forward, List.prod_inv_reverse]
  congr 1

private theorem splitWord_prod (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (d : Bool) (j : Fin 32) (a : A) (ha : a ≠ 1) :
    (splitWord tag letter hinj hnonunit r d j a ha).prod =
      liftLetter (tag r j) a * tailProd tag letter r d j *
        liftLetter (tag r j) (signed letter r d j * a⁻¹) := by
  classical
  have hend : ((endpoint tag letter r d j a).map (fun x => liftLetter x.1 x.2)).prod =
      liftLetter (tag r j) (signed letter r d j * a⁻¹) := by
    unfold endpoint
    split
    · simp [liftLetter, *]
    · simp
  have hcore : ((core tag letter r d j a).map (fun x => liftLetter x.1 x.2)).prod =
      liftLetter (tag r j) a * tailProd tag letter r d j := by
    rw [core, List.ofFn_succ]
    simp [position_zero, tailProd, oriented]
  change ((core tag letter r d j a ++ endpoint tag letter r d j a).map
    (fun x => liftLetter x.1 x.2)).prod = _
  rw [List.map_append, List.prod_append, hcore, hend]

private theorem splitWord_prod_unsplit (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (d : Bool) (j : Fin 32) :
    (splitWord tag letter hinj hnonunit r d j (signed letter r d j)
      (signed_ne_one letter hnonunit r d j)).prod = (orderedLetters tag letter r d j).prod := by
  rw [splitWord_prod, orderedLetters_cons, List.prod_cons]
  simp [tailProd, liftLetter]

private theorem splitWord_head (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (d : Bool) (j : Fin 32) (a : A) (ha : a ≠ 1) :
    (splitWord tag letter hinj hnonunit r d j a ha).toList.head? = some ⟨tag r j, a⟩ := by
  change (core tag letter r d j a ++ endpoint tag letter r d j a).head? = _
  rw [core, List.ofFn_succ]
  simp [position_zero]

private theorem splitWord_last (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (d : Bool) (j : Fin 32) (a : A) (ha : a ≠ 1) [DecidableEq A] :
    (splitWord tag letter hinj hnonunit r d j a ha).toList.getLast? =
      if a = signed letter r d j then
        some ⟨tag r (position d j 31), signed letter r d (position d j 31)⟩
      else some ⟨tag r j, signed letter r d j * a⁻¹⟩ := by
  classical
  change (core tag letter r d j a ++ endpoint tag letter r d j a).getLast? = _
  by_cases heq : a = signed letter r d j
  · simp [endpoint, heq, List.getLast?_eq_getElem?, core]
  · have hmul : signed letter r d j * a⁻¹ ≠ 1 := fun h => heq (mul_inv_eq_one.mp h).symm
    simp [endpoint, hmul, heq]

theorem splitWord_weakly_reduced_ends (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (d : Bool) (j : Fin 32) (a : A) (ha : a ≠ 1) :
    WeakPrefix.WeaklyReduced (splitWord tag letter hinj hnonunit r d j a ha)
      (splitWord tag letter hinj hnonunit r d j a ha) := by
  classical
  unfold WeakPrefix.WeaklyReduced
  rw [splitWord_head, splitWord_last]
  by_cases heq : a = signed letter r d j
  · simp only [heq, ↓reduceIte, Option.mem_some_iff]
    intro x hx y hy hxy
    subst x
    subst y
    have h := congrArg Sigma.fst hxy
    exact last_tag_ne_first tag hinj r d j h
  · simp only [heq, ↓reduceIte, Option.mem_some_iff]
    intro x hx y hy hxy
    subst x
    subst y
    have h := congrArg (fun z : Syllable V A => z.snd) hxy
    exact signed_ne_one letter hnonunit r d j (mul_right_cancel (h.trans (one_mul _).symm))

/-- Products of the displayed oriented relators with a possible end split. -/
def splitRelatorSet (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1) :
    Set (FreeProduct V A) :=
  {g | ∃ (r : R) (d : Bool) (j : Fin 32) (a : A) (ha : a ≠ 1),
    (splitWord tag letter hinj hnonunit r d j a ha).prod = g}

theorem relator_mem_splitRelatorSet (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1) (r : R) :
    relator tag letter r ∈ splitRelatorSet tag letter hinj hnonunit := by
  exact ⟨r, false, 0, signed letter r false 0, signed_ne_one letter hnonunit r false 0,
    (splitWord_prod_unsplit tag letter hinj hnonunit r false 0).trans (orderedLetters_forward tag letter r)⟩

theorem inv_relator_mem_splitRelatorSet (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1) (r : R) :
    (relator tag letter r)⁻¹ ∈ splitRelatorSet tag letter hinj hnonunit := by
  exact ⟨r, true, 31, signed letter r true 31, signed_ne_one letter hnonunit r true 31,
    (splitWord_prod_unsplit tag letter hinj hnonunit r true 31).trans (orderedLetters_inverse tag letter r)⟩

private theorem conjugate_splitWord_at_head (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (d : Bool) (j : Fin 32) (a : A) (ha : a ≠ 1) (x : A) :
    liftLetter (tag r j) x * (splitWord tag letter hinj hnonunit r d j a ha).prod *
      (liftLetter (tag r j) x)⁻¹ ∈ splitRelatorSet tag letter hinj hnonunit := by
  have hchange : liftLetter (tag r j) x * (splitWord tag letter hinj hnonunit r d j a ha).prod *
      (liftLetter (tag r j) x)⁻¹ = liftLetter (tag r j) (x * a) * tailProd tag letter r d j *
        liftLetter (tag r j) (signed letter r d j * (x * a)⁻¹) := by
    rw [splitWord_prod]
    simp only [liftLetter, map_mul, mul_inv_rev, map_inv]
    group
  rw [hchange]
  by_cases hxa : x * a = 1
  · let k := position d j 1
    refine ⟨r, d, k, signed letter r d k, signed_ne_one letter hnonunit r d k, ?_⟩
    rw [splitWord_prod_unsplit, orderedLetters_next_prod tag letter r d j]
    simp [hxa, liftLetter]
  · exact ⟨r, d, j, x * a, hxa, splitWord_prod tag letter hinj hnonunit r d j (x * a) hxa⟩

private theorem conjugate_unsplit_at_last (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (d : Bool) (j : Fin 32) (x : A) :
    liftLetter (tag r (position d j 31)) x * (orderedLetters tag letter r d j).prod *
      (liftLetter (tag r (position d j 31)) x)⁻¹ ∈ splitRelatorSet tag letter hinj hnonunit := by
  let k := position d j 31
  by_cases hx : x = 1
  · rw [hx]
    simp only [liftLetter, map_one, one_mul, inv_one, mul_one]
    exact ⟨r, d, j, signed letter r d j, signed_ne_one letter hnonunit r d j,
      splitWord_prod_unsplit tag letter hinj hnonunit r d j⟩
  · refine ⟨r, d, k, x, hx, ?_⟩
    have hk : position d k 1 = j := by
      change position d (position d j 31) 1 = j
      rw [position_position, show (31 : Fin 32) + 1 = 0 by decide, position_zero]
    have hr := orderedLetters_next_prod tag letter r d k
    rw [hk] at hr
    change (splitWord tag letter hinj hnonunit r d k x hx).prod =
      liftLetter (tag r k) x * (orderedLetters tag letter r d j).prod * (liftLetter (tag r k) x)⁻¹
    rw [splitWord_prod, hr]
    simp only [liftLetter, map_mul, map_inv]
    group

theorem conjugate_at_end_mem_splitRelatorSet (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    {g : FreeProduct V A} (hg : g ∈ splitRelatorSet tag letter hinj hnonunit)
    (v : V) (x : A) [DecidableEq V] [DecidableEq A]
    (hv : (Word.equiv g).toList.head?.map Sigma.fst = some v ∨
      (Word.equiv g).toList.getLast?.map Sigma.fst = some v) :
    of (M := fun _ : V => A) (i := v) x * g * (of (M := fun _ : V => A) (i := v) x)⁻¹ ∈
      splitRelatorSet tag letter hinj hnonunit := by
  obtain ⟨r, d, j, a, ha, rfl⟩ := hg
  rw [equiv_prod] at hv
  rcases hv with hhead | hlast
  · rw [splitWord_head] at hhead
    simp only [Option.map_some, Option.some.injEq] at hhead
    subst v
    exact conjugate_splitWord_at_head tag letter hinj hnonunit r d j a ha x
  · rw [splitWord_last] at hlast
    split at hlast
    · rename_i heq
      simp only [Option.map_some, Option.some.injEq] at hlast
      subst v
      subst a
      rw [splitWord_prod_unsplit]
      exact conjugate_unsplit_at_last tag letter hinj hnonunit r d j x
    · simp only [Option.map_some, Option.some.injEq] at hlast
      subst v
      exact conjugate_splitWord_at_head tag letter hinj hnonunit r d j a ha x

private theorem isConj_prod_rotate {G : Type*} [Group G] (l : List G) (n : ℕ) :
    IsConj l.prod (l.rotate n).prod := by
  rw [isConj_iff]
  let k := n % l.length
  let front := l.take k
  let back := l.drop k
  refine ⟨front.prod⁻¹, ?_⟩
  have hprod : l.prod = front.prod * back.prod := by
    rw [← List.prod_append]
    exact congrArg List.prod (List.take_append_drop k l).symm
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append]
  change front.prod⁻¹ * l.prod * (front.prod⁻¹)⁻¹ = back.prod * front.prod
  rw [hprod]
  group

private theorem isConj_to_splitWord (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    (r : R) (d : Bool) (j : Fin 32) (a : A) (ha : a ≠ 1) :
    IsConj (orderedLetters tag letter r d j).prod
      (splitWord tag letter hinj hnonunit r d j a ha).prod := by
  rw [isConj_iff]
  let b := signed letter r d j
  refine ⟨liftLetter (tag r j) (a * b⁻¹), ?_⟩
  rw [splitWord_prod, orderedLetters_cons, List.prod_cons]
  change liftLetter (tag r j) (a * b⁻¹) * (liftLetter (tag r j) b * tailProd tag letter r d j) *
    (liftLetter (tag r j) (a * b⁻¹))⁻¹ =
      liftLetter (tag r j) a * tailProd tag letter r d j * liftLetter (tag r j) (b * a⁻¹)
  simp only [liftLetter, map_mul, map_inv, mul_inv_rev]
  group

/-- Every listed split word belongs to the conjugacy class of its source word or its inverse. -/
theorem splitRelatorSet_conjugate (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1)
    {g : FreeProduct V A} (hg : g ∈ splitRelatorSet tag letter hinj hnonunit) :
    ∃ r, IsConj (relator tag letter r) g ∨ IsConj (relator tag letter r)⁻¹ g := by
  obtain ⟨r, d, j, a, ha, rfl⟩ := hg
  refine ⟨r, ?_⟩
  have hlast := isConj_to_splitWord tag letter hinj hnonunit r d j a ha
  cases d
  · left
    have hrot := isConj_prod_rotate (orderedLetters tag letter r false 0) j.val
    rw [← orderedLetters_shift tag letter r false 0 j,
      show position false 0 j = j by simp [position], orderedLetters_forward] at hrot
    exact hrot.trans hlast
  · right
    let offset := (31 : Fin 32) - j
    have hrot := isConj_prod_rotate (orderedLetters tag letter r true 31) offset.val
    rw [← orderedLetters_shift tag letter r true 31 offset,
      show position true 31 offset = j by simp [offset, position], orderedLetters_inverse] at hrot
    exact hrot.trans hlast

theorem splitRelatorSet_normalClosure (tag : R → Fin 32 → V) (letter : R → Fin 32 → A)
    (hinj : ∀ r, Function.Injective (tag r)) (hnonunit : ∀ r j, letter r j ≠ 1) :
    Subgroup.normalClosure (splitRelatorSet tag letter hinj hnonunit) =
      SparsePresentation.relationSubgroup tag letter := by
  let N := SparsePresentation.relationSubgroup tag letter
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro g hg
    obtain ⟨r, hr⟩ := splitRelatorSet_conjugate tag letter hinj hnonunit hg
    have hmem : relator tag letter r ∈ N :=
      Subgroup.subset_normalClosure (s := Set.range (relator tag letter)) ⟨r, rfl⟩
    have hnormal : N.Normal := inferInstanceAs (SparsePresentation.relationSubgroup tag letter).Normal
    rcases hr with hc | hc
    · obtain ⟨x, rfl⟩ := isConj_iff.mp hc
      exact hnormal.conj_mem _ hmem x
    · obtain ⟨x, rfl⟩ := isConj_iff.mp hc
      exact hnormal.conj_mem _ (N.inv_mem hmem) x
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r, rfl⟩
    exact Subgroup.subset_normalClosure (relator_mem_splitRelatorSet tag letter hinj hnonunit r)

end SplitRelators

#print axioms SplitRelators.consecutive_tags_rigid
#print axioms SplitRelators.splitWord
#print axioms SplitRelators.splitWord_length
#print axioms SplitRelators.splitWord_length_ge
#print axioms SplitRelators.splitWord_eq_of_take_two
#print axioms SplitRelators.weak_prefix_length_le_two
#print axioms SplitRelators.splitWord_weakly_reduced_ends
#print axioms SplitRelators.relator_mem_splitRelatorSet
#print axioms SplitRelators.inv_relator_mem_splitRelatorSet
#print axioms SplitRelators.conjugate_at_end_mem_splitRelatorSet
#print axioms SplitRelators.splitRelatorSet_conjugate
#print axioms SplitRelators.splitRelatorSet_normalClosure

namespace SplitRelators.Controls

private def tag (_ : Unit) (j : Fin 32) := j
private def letter (_ : Unit) (_ : Fin 32) : Multiplicative ℤ := Multiplicative.ofAdd 2
private theorem hinj (r : Unit) : Function.Injective (tag r) := fun _ _ h => h
private theorem hnonunit (r : Unit) (j : Fin 32) : letter r j ≠ 1 := by
  change Multiplicative.ofAdd (2 : ℤ) ≠ 1
  decide

example : position false 31 1 = 0 := by decide
example : position true 0 1 = 31 := by decide
example : position false 0 1 ≠ position true 0 1 := by decide

example : (splitWord tag letter hinj hnonunit () false 0 (Multiplicative.ofAdd 2)
    (by decide)).toList.length = 32 := by
  rw [splitWord_length]
  decide

example : (splitWord tag letter hinj hnonunit () false 0 (Multiplicative.ofAdd 1)
    (by decide)).toList.length = 33 := by
  rw [splitWord_length]
  decide

end SplitRelators.Controls
