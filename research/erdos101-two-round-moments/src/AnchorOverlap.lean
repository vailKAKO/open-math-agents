import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1

/-! Anchor overlap bounds for a family of pairwise disjoint pairs of non-anchor contacts. -/

open EuclideanGeometry Finset
open scoped Classical

namespace Erdos101TwoRound

/-- A choice of the two native generating secants of an off-anchor point. -/
structure AnchorWitness (B : Finset ℝ²) (x : ℝ²) where
  a : B
  b : B
  c : B
  d : B
  first_ne : a ≠ b
  second_ne : c ≠ d
  lines_ne : line[ℝ, a.val, b.val] ≠ line[ℝ, c.val, d.val]
  first_mem : x ∈ line[ℝ, a.val, b.val]
  second_mem : x ∈ line[ℝ, c.val, d.val]

noncomputable def AnchorWitness.support {B : Finset ℝ²} {x : ℝ²}
    (w : AnchorWitness B x) : Finset B :=
  {w.a, w.b} ∪ {w.c, w.d}

private theorem AnchorWitness.support_card_le {B : Finset ℝ²} {x : ℝ²}
    (w : AnchorWitness B x) : w.support.card ≤ 4 := by
  refine (Finset.card_union_le _ _).trans ?_
  simp [w.first_ne, w.second_ne]

private theorem AnchorWitness.has_partner {B : Finset ℝ²} {x : ℝ²}
    (w : AnchorWitness B x) {a : B} (ha : a ∈ w.support) :
    ∃ b : B, a ≠ b ∧ x ∈ line[ℝ, a.val, b.val] := by
  simp only [AnchorWitness.support, mem_union, mem_insert, mem_singleton] at ha
  rcases ha with (rfl | rfl) | (rfl | rfl)
  · exact ⟨w.b, w.first_ne, w.first_mem⟩
  · exact ⟨w.a, w.first_ne.symm, by
      rw [AffineSubspace.affineSpan_pair_comm]
      exact w.first_mem⟩
  · exact ⟨w.d, w.second_ne, w.second_mem⟩
  · exact ⟨w.c, w.second_ne.symm, by
      rw [AffineSubspace.affineSpan_pair_comm]
      exact w.second_mem⟩

private theorem inter_pair_card_le_one {α : Type*} [DecidableEq α] (Q : Finset α)
    (a b : α) (h : ¬ (a ∈ Q ∧ b ∈ Q)) :
    (Q ∩ {a, b}).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  simp only [mem_inter, mem_insert, mem_singleton] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · rfl
  · exact (h ⟨hx.1, hy.1⟩).elim
  · exact (h ⟨hy.1, hx.1⟩).elim
  · rfl

private theorem AnchorWitness.has_pair_inside {B : Finset ℝ²} {x : ℝ²}
    (w : AnchorWitness B x) (Q : Finset B) (h : 3 ≤ (Q ∩ w.support).card) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ x ∈ line[ℝ, a.val, b.val] := by
  by_cases h1 : w.a ∈ Q ∧ w.b ∈ Q
  · exact ⟨w.a, h1.1, w.b, h1.2, w.first_ne, w.first_mem⟩
  by_cases h2 : w.c ∈ Q ∧ w.d ∈ Q
  · exact ⟨w.c, h2.1, w.d, h2.2, w.second_ne, w.second_mem⟩
  exfalso
  have hd : Q ∩ w.support = (Q ∩ {w.a, w.b}) ∪ (Q ∩ {w.c, w.d}) := by
    ext y
    simp only [AnchorWitness.support, mem_inter, mem_union, and_or_left]
  rw [hd] at h
  have hu := Finset.card_union_le (Q ∩ {w.a, w.b}) (Q ∩ {w.c, w.d})
  have c1 := inter_pair_card_le_one Q w.a w.b h1
  have c2 := inter_pair_card_le_one Q w.c w.d h2
  omega

-- The following geometric capacity argument is from mattdorman’s merged Erdős 101
-- R3.H2.R10 reducer, blob c87906f6bda06a043a367b752d19ebeebed0f002.
private theorem secant_nonanchor_le_two {T B : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (hBT : B ⊆ T) {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 := by
  let F : Finset ℝ² := (T \ B).filter (fun p => p ∈ line[ℝ, a, b])
  have ha_not : a ∉ F := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 ha
  have hb_not : b ∉ F := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hb
  let G : Finset ℝ² := insert a (insert b F)
  have hGsub : G ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hBT ha
    · rcases Finset.mem_insert.mp hx1 with rfl | hxF
      · exact hBT hb
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxF).1).1
  have hGcol : Collinear ℝ (G : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b - a, fun x hx => ?_⟩
    have hxL : x ∈ line[ℝ, a, b] := by
      rcases Finset.mem_insert.mp hx with hxa | hx1
      · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
      · rcases Finset.mem_insert.mp hx1 with hxb | hxF
        · rw [hxb]; exact right_mem_affineSpan_pair ℝ a b
        · exact (Finset.mem_filter.mp hxF).2
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
    exact ⟨t, by simpa [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub] using ht.symm⟩
  have hGcard : G.card = F.card + 2 := by
    dsimp only [G]
    rw [Finset.card_insert_of_notMem (by simp [hab, ha_not]),
      Finset.card_insert_of_notMem hb_not]
  have hGle4 : G.card ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ G.card := by omega
    obtain ⟨Z, hZG, hZ5⟩ := Finset.exists_subset_card_eq h5
    exact hnc (Z : Set ℝ²) (Finset.coe_subset.mpr (hZG.trans hGsub)) Z.finite_toSet
      (by simpa [Set.ncard_coe_finset] using hZ5) (hGcol.subset (Finset.coe_subset.mpr hZG))
  dsimp only [F] at hGcard
  omega

private noncomputable def secantContacts (T B : Finset ℝ²) (a b : B) : Finset ↥(T \ B) :=
  univ.filter fun x => a ≠ b ∧ x.val ∈ line[ℝ, a.val, b.val]

private theorem secantContacts_card_le {T B : Finset ℝ²} (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (hB : B ⊆ T) (a b : B) : (secantContacts T B a b).card ≤ 2 := by
  by_cases h : a = b
  · subst b
    simp [secantContacts]
  have hv : a.val ≠ b.val := fun hval => h (Subtype.ext hval)
  let e : ↥(T \ B) ↪ ℝ² := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : (secantContacts T B a b).map e ⊆ (T \ B).filter (fun x => x ∈ line[ℝ, a.val, b.val]) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_filter.mpr ⟨p.property, (Finset.mem_filter.mp hp).2.2⟩
  have hb := (Finset.card_le_card hs).trans (secant_nonanchor_le_two hnc hB a.property b.property hv)
  simpa only [Finset.card_map] using hb

private theorem cardinality_le_of_contacts {I X : Type*} [DecidableEq X]
    (C : I → Finset X) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (J : Finset I) (Q : Finset X) (h : ∀ j ∈ J, (C j ∩ Q).Nonempty) :
    J.card ≤ Q.card := by
  classical
  have hx (j : J) : ∃ x : Q, x.val ∈ C j.val := by
    obtain ⟨x, hx⟩ := h j.val j.property
    exact ⟨⟨x, (mem_inter.mp hx).2⟩, (mem_inter.mp hx).1⟩
  choose f hf using hx
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    by_contra hn
    have hsep := Finset.disjoint_left.mp (hdisj hn)
    apply hsep (hf a)
    simpa only [hab] using hf b
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

/-- The anchor set prescribed by both contacts of one carrier. -/
noncomputable def prescribedAnchors {T B : Finset ℝ²} {I : Type*}
    (W : (x : ↥(T \ B)) → AnchorWitness B x.val) (C : I → Finset ↥(T \ B)) (i : I) : Finset B :=
  (C i).biUnion fun x => (W x).support

theorem prescribedAnchors_card_le {T B : Finset ℝ²} {I : Type*}
    (W : (x : ↥(T \ B)) → AnchorWitness B x.val) (C : I → Finset ↥(T \ B))
    (hC : ∀ i, (C i).card = 2) (i : I) :
    (prescribedAnchors W C i).card ≤ 8 := by
  calc
    _ ≤ ∑ x ∈ C i, (W x).support.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ C i, 4 := Finset.sum_le_sum fun x _ => (W x).support_card_le
    _ = 8 := by simp [hC]

private theorem some_contact_has_three {T B : Finset ℝ²} {I : Type*}
    (W : (x : ↥(T \ B)) → AnchorWitness B x.val) (C : I → Finset ↥(T \ B))
    (hC : ∀ i, (C i).card = 2) (Q : Finset B) {j : I}
    (hj : 5 ≤ (Q ∩ prescribedAnchors W C j).card) :
    ∃ x ∈ C j, 3 ≤ (Q ∩ (W x).support).card := by
  by_contra! h
  have hsum : (Q ∩ prescribedAnchors W C j).card ≤ ∑ x ∈ C j, (Q ∩ (W x).support).card := by
    rw [prescribedAnchors, Finset.inter_biUnion]
    exact Finset.card_biUnion_le
  have hle : (∑ x ∈ C j, (Q ∩ (W x).support).card) ≤ 4 := by
    calc
      _ ≤ ∑ _ ∈ C j, 2 := Finset.sum_le_sum fun x hx => by have := h x hx; omega
      _ = 4 := by simp [hC]
  omega

/-- At most 16 times the number of anchors can overlap a given eight-anchor prescription. -/
theorem overlapping_carriers_card_le {T B : Finset ℝ²} {I : Type*} [Fintype I]
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hB : B ⊆ T)
    (W : (x : ↥(T \ B)) → AnchorWitness B x.val) (C : I → Finset ↥(T \ B))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) {Q : Finset B} (hQ : Q.card ≤ 8) :
    (univ.filter (fun j => (Q ∩ prescribedAnchors W C j).Nonempty)).card ≤ 16 * B.card := by
  classical
  let D := Q.biUnion fun a => (univ : Finset B).biUnion fun b => secantContacts T B a b
  have hD : D.card ≤ 16 * B.card := by
    calc
      _ ≤ ∑ a ∈ Q, ((univ : Finset B).biUnion fun b => secantContacts T B a b).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Q, (B.card * 2) := by
        apply Finset.sum_le_sum
        intro a _
        calc
          _ ≤ ∑ b : B, (secantContacts T B a b).card := Finset.card_biUnion_le
          _ ≤ ∑ _ : B, 2 := Finset.sum_le_sum fun b _ => secantContacts_card_le hnc hB a b
          _ = _ := by simp
      _ = Q.card * (B.card * 2) := by simp
      _ ≤ 8 * (B.card * 2) := Nat.mul_le_mul_right _ hQ
      _ = _ := by ring
  refine (cardinality_le_of_contacts C hdisj _ D ?_).trans hD
  intro j hj
  obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨haQ, haW⟩ := Finset.mem_inter.mp ha
  obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.mp haW
  obtain ⟨b, hne, hmem⟩ := (W x).has_partner hax
  refine ⟨x, Finset.mem_inter.mpr ⟨hx, ?_⟩⟩
  exact Finset.mem_biUnion.mpr ⟨a, haQ, Finset.mem_biUnion.mpr
    ⟨b, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hmem⟩⟩⟩

/-- At most 128 carriers share at least five anchors with an eight-anchor prescription. -/
theorem heavily_overlapping_carriers_card_le {T B : Finset ℝ²} {I : Type*} [Fintype I]
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hB : B ⊆ T)
    (W : (x : ↥(T \ B)) → AnchorWitness B x.val) (C : I → Finset ↥(T \ B))
    (hC : ∀ i, (C i).card = 2)
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) {Q : Finset B} (hQ : Q.card ≤ 8) :
    (univ.filter (fun j => 5 ≤ (Q ∩ prescribedAnchors W C j).card)).card ≤ 128 := by
  classical
  let D := (Q ×ˢ Q).biUnion fun ab => secantContacts T B ab.1 ab.2
  have hD : D.card ≤ 128 := by
    calc
      _ ≤ ∑ ab ∈ Q ×ˢ Q, (secantContacts T B ab.1 ab.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Q ×ˢ Q, 2 :=
        Finset.sum_le_sum fun ab _ => secantContacts_card_le hnc hB ab.1 ab.2
      _ = Q.card * Q.card * 2 := by simp
      _ ≤ 8 * 8 * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hQ hQ)
  refine (cardinality_le_of_contacts C hdisj _ D ?_).trans hD
  intro j hj
  obtain ⟨x, hx, hx3⟩ := some_contact_has_three W C hC Q (Finset.mem_filter.mp hj).2
  obtain ⟨a, ha, b, hb, hne, hmem⟩ := (W x).has_pair_inside Q hx3
  exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_biUnion.mpr ⟨(a,b),
    Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hmem⟩⟩⟩⟩

-- The following uniqueness proof is from scott-cmd11’s merged reducer in PR 72328.
private lemma line_eq_of_mem_mem {p q x y : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hpq : p ≠ q) (hL : line[ℝ, p, q] = L)
    (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) :
    line[ℝ, x, y] = L := by
  have hle : line[ℝ, x, y] ≤ L := affineSpan_le.mpr (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  have hdir_le : (line[ℝ, x, y]).direction ≤ L.direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  have hfin2 : Module.finrank ℝ L.direction = 1 := by
    rw [← hL, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (line[ℝ, x, y]).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)
  exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨x, left_mem_affineSpan_pair ℝ x y, hx⟩

/-- Off-anchor witnesses contain four distinct anchors. -/
theorem AnchorWitness.support_card {B : Finset ℝ²} {x : ℝ²}
    (w : AnchorWitness B x) (hx : x ∉ B) : w.support.card = 4 := by
  have hdisj : Disjoint ({w.a, w.b} : Finset B) {w.c, w.d} := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hxp : x ≠ p.val := fun e => hx (e.symm ▸ p.property)
    have hp1 : p.val ∈ line[ℝ, w.a.val, w.b.val] := by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact left_mem_affineSpan_pair ℝ _ _
      · exact right_mem_affineSpan_pair ℝ _ _
    have hp2 : p.val ∈ line[ℝ, w.c.val, w.d.val] := by
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact left_mem_affineSpan_pair ℝ _ _
      · exact right_mem_affineSpan_pair ℝ _ _
    have hne1 : w.a.val ≠ w.b.val := fun e => w.first_ne (Subtype.ext e)
    have hne2 : w.c.val ≠ w.d.val := fun e => w.second_ne (Subtype.ext e)
    have e1 := line_eq_of_mem_mem hne1 rfl hxp w.first_mem hp1
    have e2 := line_eq_of_mem_mem hne2 rfl hxp w.second_mem hp2
    exact w.lines_ne (e1.symm.trans e2)
  rw [AnchorWitness.support, Finset.card_union_of_disjoint hdisj]
  simp [w.first_ne, w.second_ne]

/-- The original carriers incident to a specified vertex. -/
noncomputable def carrierStar (A : Finset (AffineSubspace ℝ ℝ²)) (x : ℝ²) :
    Finset (AffineSubspace ℝ ℝ²) :=
  A.filter fun L => x ∈ L

/-- Select two other contacts per carrier, disjoint between distinct carriers at one vertex. -/
theorem choose_star_contacts (U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (x : U)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    ∃ C : carrierStar A x.val → Finset U,
      (∀ i, (C i).card = 2 ∧ ∀ y ∈ C i, y ≠ x ∧ y.val ∈ i.val) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) := by
  classical
  have hL (i : carrierStar A x.val) : i.val ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    hA _ (Finset.mem_filter.mp i.property).1
  have hxL (i : carrierStar A x.val) : x.val ∈ i.val := (Finset.mem_filter.mp i.property).2
  have select (i : carrierStar A x.val) :
      ∃ V : Finset U, V.card = 2 ∧ ∀ y ∈ V, y ≠ x ∧ y.val ∈ i.val := by
    let hit := (univ : Finset U).filter fun y => y.val ∈ i.val
    let e : U ↪ ℝ² := ⟨Subtype.val, Subtype.val_injective⟩
    have hEq : hit.map e = U.filter (fun y => y ∈ i.val) := by
      ext y
      constructor
      · intro hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
        exact mem_filter.mpr ⟨z.property, (mem_filter.mp hz).2⟩
      · intro hy
        have hy' := mem_filter.mp hy
        exact Finset.mem_map.mpr ⟨⟨y, hy'.1⟩, mem_filter.mpr ⟨mem_univ _, hy'.2⟩, rfl⟩
    have h4 : hit.card = 4 := by
      rw [← Finset.card_map e, hEq]
      exact OMA.R_Erdos101_erdos_101_R3_H2_R2.four_card (hL i)
    have hxHit : x ∈ hit := mem_filter.mpr ⟨mem_univ _, hxL i⟩
    have hcard : 1 < (hit.erase x).card := by rw [card_erase_of_mem hxHit, h4]; decide
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hcard
    refine ⟨{y, z}, by simp [hyz], ?_⟩
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨(mem_erase.mp hy).1, (mem_filter.mp (mem_erase.mp hy).2).2⟩
    · exact ⟨(mem_erase.mp hz).1, (mem_filter.mp (mem_erase.mp hz).2).2⟩
  choose C hC using select
  refine ⟨C, hC, ?_⟩
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  have hxy : x.val ≠ y.val := fun e => ((hC i).2 y hy).1 (Subtype.ext e.symm)
  obtain ⟨p, _, q, _, hpq, hpL⟩ := (hL i).1
  obtain ⟨r, _, s, _, hrs, hrL⟩ := (hL j).1
  have e1 := line_eq_of_mem_mem hpq hpL hxy (hxL i) ((hC i).2 y hy).2
  have e2 := line_eq_of_mem_mem hrs hrL hxy (hxL j) ((hC j).2 y hy').2
  exact hij (Subtype.ext (e1.symm.trans e2))

end Erdos101TwoRound
