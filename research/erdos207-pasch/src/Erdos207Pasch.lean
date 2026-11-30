import OMAReductions.R_Erdos207_erdos_207_R1

/-!
# The universal spreading premise in the Erdős 207 reduction

Number the nonzero binary vectors in dimension `d` by `1, …, 2^d - 1`.
The zero-XOR triples form a Steiner triple system. Four specified lines use
six points, and orders `2^(2*k+3)-1` are cofinal and congruent to one modulo six.
Two or three blocks in any Steiner triple system satisfy the required bound.

The imported reduction comes from `reductions/Erdos207.erdos_207.R1.lean`,
upstream blob `00132fa3032208da3497696085c57b1dff6308e3` (credit @Andyi955).
Its H2 assumes the spreading condition for every design. The parent theorem of
Kwan, Sah, Sawhney and Simkin selects a design for each order and girth.
https://annals.math.princeton.edu/2024/200-3/p04

For prior Lean proofs of the positive bound through three blocks and a seven-point
Fano obstruction, see google-deepmind/formal-conjectures PR 6768, head
`1586fe8855ddcd90a73b8077a887d68650a688d0`.
-/

namespace E207Pasch

/-- The triples of labels in `1, …, n` whose bitwise XOR is zero. -/
def binaryLines (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard 3).filter fun e ↦ e.fold (fun x y : ℕ ↦ x ^^^ y) 0 (fun v ↦ v.val + 1) = 0

private theorem mem_triple_iff {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ({a, b, c} : Finset (Fin n)) ∈ binaryLines n ↔
      (a.val + 1) ^^^ (b.val + 1) = c.val + 1 := by
  simp [binaryLines, Finset.mem_powersetCard, hab, hac, hbc, ← Nat.xor_assoc]

/-- Distinct positive labels and their bitwise XOR form a line. -/
theorem line_mem {n : ℕ} (a b c : Fin n) (hab : a ≠ b)
    (heq : (a.val + 1) ^^^ (b.val + 1) = c.val + 1) :
    ({a, b, c} : Finset (Fin n)) ∈ binaryLines n := by
  have hac : a ≠ c := by
    rintro rfl
    simp at heq
  have hbc : b ≠ c := by
    rintro rfl
    simp at heq
  exact (mem_triple_iff hab hac hbc).2 heq

private theorem card_line {n : ℕ} {e : Finset (Fin n)} (he : e ∈ binaryLines n) :
    e.card = 3 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

private theorem third_on_line {n : ℕ} {a b : Fin n} {e : Finset (Fin n)} (hab : a ≠ b)
    (he : e ∈ binaryLines n) (hpair : ({a, b} : Finset (Fin n)) ⊆ e) :
    ∃ c : Fin n, e = {a, b, c} ∧ (a.val + 1) ^^^ (b.val + 1) = c.val + 1 := by
  have hrest : (e \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hpair, card_line he, Finset.card_pair hab]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hrest
  have hshape : e = {a, b, c} := by
    calc
      e = {a, b} ∪ (e \ {a, b}) := (Finset.union_sdiff_of_subset hpair).symm
      _ = {a, b, c} := by simp [hc]
  subst e
  obtain ⟨_, hac, hbc⟩ := Finset.card_triple_eq_three_iff.mp (card_line he)
  exact ⟨c, rfl, (mem_triple_iff hab hac hbc).1 he⟩

private theorem eq_line_of_pair {n : ℕ} {a b c : Fin n} {e : Finset (Fin n)} (hab : a ≠ b)
    (heq : (a.val + 1) ^^^ (b.val + 1) = c.val + 1) (he : e ∈ binaryLines n)
    (hpair : ({a, b} : Finset (Fin n)) ⊆ e) : e = {a, b, c} := by
  obtain ⟨z, hz, hzxor⟩ := third_on_line hab he hpair
  have hzc : z = c := Fin.ext (Nat.succ.inj (hzxor.symm.trans heq))
  simpa [hzc] using hz

/-- All nonzero binary vectors in dimension `d`, with their zero-XOR triples,
form a Steiner triple system. -/
theorem binary_design (d : ℕ) : (binaryLines (2 ^ d - 1)).IsBlockDesign 2 3 := by
  refine ⟨fun _ he ↦ card_line he, ?_⟩
  intro p hp
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp
  let z := (a.val + 1) ^^^ (b.val + 1)
  have hlt : z < 2 ^ d := Nat.xor_lt_two_pow
    (by have := a.isLt; omega) (by have := b.isLt; omega)
  have hne : z ≠ 0 := by
    intro hz
    have hv : a.val + 1 = b.val + 1 := xor_eq_zero_iff.mp hz
    exact hab (Fin.ext (Nat.succ.inj hv))
  let c : Fin (2 ^ d - 1) := ⟨z - 1, by omega⟩
  have heq : (a.val + 1) ^^^ (b.val + 1) = c.val + 1 := by
    change z = z - 1 + 1
    omega
  refine ⟨{a, b, c}, ⟨line_mem a b c hab heq, by simp⟩, ?_⟩
  rintro e ⟨he, hpair⟩
  exact eq_line_of_pair hab heq he hpair

private theorem blockInterCardLeOne {n : ℕ} {H : Finset (Finset (Fin n))}
    (hH : H.IsBlockDesign 2 3) {A B : Finset (Fin n)}
    (hA : A ∈ H) (hB : B ∈ H) (hAB : A ≠ B) : (A ∩ B).card ≤ 1 := by
  by_contra h
  obtain ⟨S, hS, hCard⟩ := Finset.exists_subset_card_eq (show 2 ≤ (A ∩ B).card by omega)
  obtain ⟨C, _, hUnique⟩ := hH.2 S hCard
  have hAC := hUnique A ⟨hA, hS.trans Finset.inter_subset_left⟩
  have hBC := hUnique B ⟨hB, hS.trans Finset.inter_subset_right⟩
  exact hAB (hAC.trans hBC.symm)

/-- In every Steiner triple system, two blocks span at least five points and three
blocks span at least six. -/
theorem spreadsToThree {n : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H.IsBlockDesign 2 3) (E : Finset (Finset (Fin n))) (hsub : E ⊆ H)
    (lo : 2 ≤ E.card) (hi : E.card ≤ 3) : E.card + 3 ≤ (E.biUnion id).card := by
  have pairUnionCard {A B : Finset (Fin n)} (hA : A ∈ H) (hB : B ∈ H) (hAB : A ≠ B) :
      5 ≤ (A ∪ B).card := by
    have hInter := blockInterCardLeOne hH hA hB hAB
    have hUnion := Finset.card_union_add_card_inter A B
    have hACard := hH.1 A hA
    have hBCard := hH.1 B hB
    omega
  rcases (show E.card = 2 ∨ E.card = 3 by omega) with hCard | hCard
  · obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hCard
    have hA : A ∈ H := hsub (by simp)
    have hB : B ∈ H := hsub (by simp)
    rw [hCard]
    simpa [Finset.biUnion_insert] using pairUnionCard hA hB hAB
  · obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp hCard
    have hA : A ∈ H := hsub (by simp)
    have hB : B ∈ H := hsub (by simp)
    have hC : C ∈ H := hsub (by simp)
    have hPair := pairUnionCard hA hB hAB
    have hACInter := blockInterCardLeOne hH hA hC hAC
    have hBCInter := blockInterCardLeOne hH hB hC hBC
    have hInter : ((A ∪ B) ∩ C).card ≤ 2 := by
      rw [Finset.union_inter_distrib_right]
      have hUnion := Finset.card_union_le (A ∩ C) (B ∩ C)
      omega
    have hCCard := hH.1 C hC
    have hUnion := Finset.card_union_add_card_inter (A ∪ B) C
    have hSix : 6 ≤ ((A ∪ B) ∪ C).card := by omega
    rw [hCard]
    simpa [Finset.biUnion_insert, Finset.union_assoc] using hSix

private def pattern : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}}

private theorem pattern_size : pattern.card = 4 := by decide
private theorem support_size : (pattern.biUnion id).card = 6 := by decide

/-- The same four lines remain a six-point configuration at every larger order. -/
theorem pasch_of_lines {n : ℕ} (hn : 6 ≤ n) (H : Finset (Finset (Fin n)))
    (closed : ∀ a b c : Fin n, a ≠ b → (a.val + 1) ^^^ (b.val + 1) = c.val + 1 →
      ({a, b, c} : Finset (Fin n)) ∈ H) :
    ∃ E ⊆ H, E.card = 4 ∧ (E.biUnion id).card = 6 := by
  let v := Fin.castLEEmb hn
  let f := (Finset.mapEmbedding v).toEmbedding
  refine ⟨pattern.map f, ?_, (Finset.card_map _).trans pattern_size, ?_⟩
  · intro B hB
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp hB
    change S.map v ∈ H
    have triple (i j k : Fin 6) (hij : i ≠ j)
        (s : (i.val + 1) ^^^ (j.val + 1) = k.val + 1) :
        ({i,j,k} : Finset (Fin 6)).map v ∈ H := by
      simpa only [Finset.map_insert, Finset.map_singleton] using
        closed (v i) (v j) (v k) (fun e => hij (v.injective e)) s
    simp only [pattern, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl <;> apply triple <;> decide
  · have maps : ((pattern.map f).biUnion id) = (pattern.biUnion id).map v := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_map, id_eq]
      constructor
      · rintro ⟨B, ⟨S, hS, rfl⟩, ht⟩
        obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
        exact ⟨s, ⟨S, hS, hs⟩, rfl⟩
      · rintro ⟨s, ⟨S, hS, hs⟩, rfl⟩
        exact ⟨S.map v, ⟨S, hS, rfl⟩, Finset.mem_map.mpr ⟨s, hs, rfl⟩⟩
    rw [maps, Finset.card_map, support_size]

/-- Orders giving residue one modulo six are already cofinal. -/
theorem binary_order (k : ℕ) : ∃ m, 2^(2*k+3) = 6*m+2 ∧ k+8 ≤ 2^(2*k+3) := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨m, hm, hl⟩ := ih
    refine ⟨4*m+1, ?_, ?_⟩ <;>
      rw [show 2*(k+1)+3=2*k+3+2 by omega, pow_add] <;> norm_num <;> omega

/-- Every binary projective triple system of dimension at least three contains this Pasch. -/
theorem pasch_every_dimension (d : ℕ) (hd : 3 ≤ d) :
    ∃ E ⊆ binaryLines (2 ^ d - 1), E.card = 4 ∧ (E.biUnion id).card = 6 := by
  have hp : (2 : ℕ) ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  have hn : 6 ≤ 2 ^ d - 1 := by norm_num at hp; omega
  exact pasch_of_lines hn _ line_mem

/-- Admissible orders carrying a four-block, six-point configuration exceed every bound. -/
theorem cofinal_countermodels (N : ℕ) : ∃ n, N ≤ n ∧ n % 6 = 1 ∧
    ∃ H : Finset (Finset (Fin n)), H.IsBlockDesign 2 3 ∧
      ∃ E ⊆ H, E.card = 4 ∧ (E.biUnion id).card = 6 := by
  obtain ⟨m, hm, hlarge⟩ := binary_order N
  exact ⟨2 ^ (2*N+3) - 1, by omega, by omega,
    binaryLines _, binary_design (2*N+3), pasch_every_dimension (2*N+3) (by omega)⟩

/-- The single-parameter body of the registered universal spreading statement H2. -/
def SpreadsAt (g : ℕ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, n % 6 = 1 ∨ n % 6 = 3 →
    ∀ H : Finset (Finset (Fin n)), H.IsBlockDesign 2 3 → ∀ E ⊆ H,
      2 ≤ E.card → E.card ≤ g → E.card + 3 ≤ (E.biUnion id).card

/-- Universal spreading holds exactly through three blocks. -/
theorem universal_spreading_iff (g : ℕ) : SpreadsAt g ↔ g ≤ 3 := by
  constructor
  · intro spreading
    by_contra! large
    obtain ⟨N, bound⟩ := Filter.eventually_atTop.1 spreading
    obtain ⟨n, hn, adm, H, design, E, sub, four, six⟩ := cofinal_countermodels N
    have impossible := bound n hn (Or.inl adm) H design E sub (by omega) (by omega)
    omega
  · intro hg
    exact Filter.Eventually.of_forall fun _ _ H design E sub lo hi =>
      spreadsToThree H design E sub lo (hi.trans hg)

/-- The second premise of the registered reduction is false. -/
theorem not_H2 : ¬ OMA.R_Erdos207_erdos_207_R1.H2 := by
  intro h
  have impossible : 4 ≤ 3 := (universal_spreading_iff 4).mp (h 4 (by decide))
  omega

end E207Pasch
