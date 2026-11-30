import Mathlib

/-!
# A translation-invariant obstruction for MSE 4941096

Original problem: Archr, Math.StackExchange 4941096, July 3, 2024, CC BY-SA 4.0.
https://math.stackexchange.com/questions/4941096/is-there-a-digraph-with-these-3-properties

H2 research associated with reduction R2, credited to @DavidAGRG. The definitions
`second` and `exampleGraph` below are exact copies of the source definitions in a
separate research namespace. No original theorem or reduction module is imported.

This file concerns a restricted class (constant integer step sets), not full H2.
@MMexicann already gave an informal obstruction for this class on 2026-11-28;
the proof below is an independent formalization, not a new nonexistence result.
Related finite Cayley classification:
Guo, Kang, Zwaneveld, "Seymour-tight orientations", arXiv:2603.29626, Section 7.
-/

namespace DigraphH2Research

def second (out : ℤ → Finset ℤ) (v : ℤ) : Finset ℤ :=
  (out v).biUnion out \ out v

def exampleGraph (out : ℤ → Finset ℤ) : Prop :=
  (∀ v, v ∉ out v) ∧ (∀ v w, w ∈ out v → v ∉ out w) ∧
  (∀ v w, Relation.ReflTransGen (fun i j => j ∈ out i) v w) ∧
  (∃ W : ℕ, ∀ v w, w ∈ out v → v-(W : ℤ) ≤ w ∧ w ≤ v+(W : ℤ)) ∧
  (∀ v, (out v).card = (second out v).card)

open scoped Pointwise

/-- For a finite integer set containing zero, with no nonzero opposite pair,
having both signs forces a strict improvement over the basic sumset bound. -/
theorem strict_sumset_bound (B : Finset ℤ) (h0 : 0 ∈ B)
    (hop : ∀ a ∈ B, a ≠ 0 → -a ∉ B)
    (hneg : ∃ a ∈ B, a < 0) (hpos : ∃ a ∈ B, 0 < a) :
    2 * B.card ≤ (B + B).card := by
  classical
  have hB : B.Nonempty := ⟨0, h0⟩
  let m := B.min' hB
  let M := B.max' hB
  have hm : m ∈ B := Finset.min'_mem B hB
  have hM : M ∈ B := Finset.max'_mem B hB
  have hml : ∀ x ∈ B, m ≤ x := fun x hx => Finset.min'_le B x hx
  have hMu : ∀ x ∈ B, x ≤ M := fun x hx => Finset.le_max' B x hx
  have hm0 : m < 0 := by
    obtain ⟨a, ha, h⟩ := hneg
    exact lt_of_le_of_lt (hml a ha) h
  have hM0 : 0 < M := by
    obtain ⟨a, ha, h⟩ := hpos
    exact lt_of_lt_of_le h (hMu a ha)
  let L := B.image (fun x => m + x)
  let U := B.image (fun x => M + x)
  have hLc : L.card = B.card := Finset.card_image_of_injective B (fun _ _ h => by omega)
  have hUc : U.card = B.card := Finset.card_image_of_injective B (fun _ _ h => by omega)
  have hinter : L ∩ U = {m + M} := by
    ext x
    simp only [L, U, Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩
      have := hMu a ha
      have := hml b hb
      omega
    · intro hx
      exact ⟨⟨M, hM, hx.symm⟩, ⟨m, hm, by omega⟩⟩
  have hz : (0 : ℤ) ∉ L ∪ U := by
    intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hz
      have heq : a = -m := by omega
      exact hop m hm (by omega) (heq ▸ ha)
    · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hz
      have heq : a = -M := by omega
      exact hop M hM (by omega) (heq ▸ ha)
  have hsub : insert 0 (L ∪ U) ⊆ B + B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_add.mpr ⟨0, h0, 0, h0, by omega⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.add_mem_add hm ha
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.add_mem_add hM ha
  have hc := Finset.card_union_add_card_inter L U
  rw [hLc, hUc, hinter, Finset.card_singleton] at hc
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hz] at hle
  omega

def stepOut (A : Finset ℤ) (v : ℤ) : Finset ℤ := A.image (v + ·)

@[simp] theorem mem_stepOut (A : Finset ℤ) (v w : ℤ) :
    w ∈ stepOut A v ↔ w - v ∈ A := by
  simp only [stepOut, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hw
    exact ⟨w - v, hw, by omega⟩

@[simp] theorem stepOut_zero (A : Finset ℤ) : stepOut A 0 = A := by
  ext x
  simp

theorem second_stepOut_zero (A : Finset ℤ) :
    second (stepOut A) 0 = (A + A) \ A := by
  ext x
  simp only [second, Finset.mem_sdiff, Finset.mem_biUnion, stepOut_zero,
    mem_stepOut, Finset.mem_add]
  constructor
  · rintro ⟨⟨a, ha, hx⟩, hn⟩
    exact ⟨⟨a, ha, x - a, hx, by omega⟩, hn⟩
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hn⟩
    exact ⟨⟨a, ha, by simpa using hb⟩, hn⟩

/-- Mixed positive and negative steps force strictly more second neighbors. -/
theorem stepOut_strict_growth (A : Finset ℤ) (h0 : 0 ∉ A)
    (hop : ∀ a ∈ A, -a ∉ A)
    (hneg : ∃ a ∈ A, a < 0) (hpos : ∃ a ∈ A, 0 < a) :
    A.card < (second (stepOut A) 0).card := by
  classical
  let B := insert 0 A
  have hopB : ∀ a ∈ B, a ≠ 0 → -a ∉ B := by
    intro a ha hn hna
    simp only [B, Finset.mem_insert] at ha hna
    rcases ha with rfl | ha
    · exact hn rfl
    rcases hna with hn0 | hna
    · apply hn
      omega
    · exact hop a ha hna
  have hg := strict_sumset_bound B (Finset.mem_insert_self 0 A) hopB
    (by obtain ⟨a, ha, hn⟩ := hneg; exact ⟨a, Finset.mem_insert_of_mem ha, hn⟩)
    (by obtain ⟨a, ha, hp⟩ := hpos; exact ⟨a, Finset.mem_insert_of_mem ha, hp⟩)
  have hsum : B + B = insert 0 (A ∪ (A + A)) := by
    ext x
    simp only [B, Finset.mem_add, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by simpa using hb))
      · exact Or.inr (Or.inl (by simpa using ha))
      · exact Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)
    · rintro (rfl | hx | hx)
      · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, by omega⟩
      · exact ⟨0, Or.inl rfl, x, Or.inr hx, by omega⟩
      · obtain ⟨a, ha, b, hb, h⟩ := hx
        exact ⟨a, Or.inr ha, b, Or.inr hb, h⟩
  have hz : (0 : ℤ) ∉ A ∪ (A + A) := by
    intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact h0 hz
    · obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_add.mp hz
      exact hop a ha ((show b = -a by omega) ▸ hb)
  have hc := Finset.card_sdiff_add_card (A + A) A
  rw [Finset.union_comm] at hc
  rw [hsum, Finset.card_insert_of_notMem hz] at hg
  have hBc : B.card = A.card + 1 := Finset.card_insert_of_notMem h0
  rw [hBc] at hg
  rw [second_stepOut_zero]
  omega

/-- Strong connectivity of an integer step graph requires steps of both signs. -/
theorem stepOut_both_signs (A : Finset ℤ)
    (hconn : ∀ v w, Relation.ReflTransGen (fun i j => j ∈ stepOut A i) v w) :
    (∃ a ∈ A, a < 0) ∧ (∃ a ∈ A, 0 < a) := by
  constructor
  · by_contra hn
    push Not at hn
    have hp := hconn 0 (-1)
    have monotone_path : ∀ {v w : ℤ},
        Relation.ReflTransGen (fun i j => j ∈ stepOut A i) v w → v ≤ w := by
      intro v w h
      induction h with
      | refl => exact le_rfl
      | tail _ hbc ih =>
        have := hn _ ((mem_stepOut A _ _).mp hbc)
        omega
    have := monotone_path hp
    omega
  · by_contra hn
    push Not at hn
    have hp := hconn 0 1
    have antitone_path : ∀ {v w : ℤ},
        Relation.ReflTransGen (fun i j => j ∈ stepOut A i) v w → w ≤ v := by
      intro v w h
      induction h with
      | refl => exact le_rfl
      | tail _ hbc ih =>
        have := hn _ ((mem_stepOut A _ _).mp hbc)
        omega
    have := antitone_path hp
    omega

/-- No finite constant step set gives an example in the original question. -/
theorem no_translation_invariant_example (A : Finset ℤ) :
    ¬ exampleGraph (stepOut A) := by
  intro ⟨hloop, hanti, hconn, _, htight⟩
  have h0 : 0 ∉ A := by simpa using hloop 0
  have hop : ∀ a ∈ A, -a ∉ A := by
    intro a ha hna
    exact hanti 0 a (by simpa using ha) (by simpa using hna)
  obtain ⟨hneg, hpos⟩ := stepOut_both_signs A hconn
  have hg := stepOut_strict_growth A h0 hop hneg hpos
  have he := htight 0
  rw [stepOut_zero] at he
  omega

#print axioms strict_sumset_bound
#print axioms stepOut_strict_growth
#print axioms stepOut_both_signs
#print axioms no_translation_invariant_example

end DigraphH2Research
