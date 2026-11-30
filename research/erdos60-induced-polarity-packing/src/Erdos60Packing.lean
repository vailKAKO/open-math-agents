import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1

/-!
# Three-edge paths across missing edges in four-cycle-free graphs

For each missing edge a single family of internally vertex-disjoint paths survives arbitrary vertex deletions. In finite projective polarity graphs of order `q`, the resulting lower bound is `q−k−1` after `k` deletions and is attained in characteristic two.

He, Ma and Yang, *Some exact results on 4-cycles*, Lemma 2.8, give the undeleted polarity-graph count. The last section uses the merged H2 path-to-cycle argument. The eventual extremal assertion is derived only from the explicitly defined `Unit11.Residual`.
-/

namespace Unit11
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V W : Type*} {G : SimpleGraph V}

/-- Every pair at distance greater than one has a common neighbor. -/
def TwoSteps (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v⦄, u ≠ v → ¬ G.Adj u v → ∃ y, G.Adj u y ∧ G.Adj y v

/-- The ordered internal vertices of a three-edge walk with fixed endpoints. -/
def paths [Fintype V] (G : SimpleGraph V) (u v : V) : Finset (V × V) :=
  univ.filter fun p => G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v

/-- Two distinct vertices in a four-cycle-free graph have at most one common neighbor. -/
theorem common_unique (free : (cycleGraph 4).Free G) {u v x y : V} (hne : u ≠ v)
    (hux : G.Adj u x) (hvx : G.Adj v x) (huy : G.Adj u y) (hvy : G.Adj v y) : x = y := by
  by_contra hxy
  let points : Fin 4 → V := ![u, x, v, y]
  have hinj : Function.Injective points := by
    have := hux.ne
    have := hvx.ne
    have := huy.ne
    have := hvy.ne
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [points, eq_comm]
  apply free
  refine ⟨⟨⟨points, ?_⟩, hinj⟩⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | exact absurd h (by decide)
    | simp [points, hux, hvx, huy, hvy, hux.symm, hvx.symm, huy.symm, hvy.symm]

/-- The three fields on coordinates ensure that different paths have disjoint interiors. -/
structure Packing [Fintype V] (G : SimpleGraph V) (u v : V) where
  pairs : Finset (V × V)
  valid : pairs ⊆ paths G u v
  first_inj : Set.InjOn (fun p : V × V => p.1) (pairs : Set (V × V))
  second_inj : Set.InjOn (fun p : V × V => p.2) (pairs : Set (V × V))
  separate : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2

/-- Neighbors of `u` that are neither adjacent to `v` nor within two steps of `v`. -/
def distant [Fintype V] (G : SimpleGraph V) (u v : V) : Finset V :=
  (G.neighborFinset u).filter fun x => ¬ G.Adj v x ∧ ¬ ∃ y, G.Adj x y ∧ G.Adj y v

/-- Except for at most one common neighbor, the reachable neighbors of `u` index a packing. -/
theorem exists_packing [Fintype V] (free : (cycleGraph 4).Free G) {u v : V} (hne : u ≠ v)
    (hnon : ¬ G.Adj u v) :
    ∃ P : Packing G u v, G.degree u ≤ P.pairs.card + (distant G u v).card + 1 := by
  let N := G.neighborFinset u
  let shared := N.filter (G.Adj v)
  let starts := N.filter fun x => ¬ G.Adj v x
  let reach := fun x => ∃ y, G.Adj x y ∧ G.Adj y v
  let good := starts.filter reach
  have small : shared.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨haN, hva⟩ := mem_filter.mp ha
    obtain ⟨hbN, hvb⟩ := mem_filter.mp hb
    exact common_unique free hne ((G.mem_neighborFinset u a).mp haN) hva
      ((G.mem_neighborFinset u b).mp hbN) hvb
  have unreachable : starts.filter (fun x => ¬ reach x) = distant G u v := by
    ext x
    simp [starts, N, distant, reach, and_assoc]
  have splitN : shared.card + starts.card = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_filter_add_card_filter_not (G.Adj v)
  have splitStarts := card_filter_add_card_filter_not (s := starts) reach
  rw [unreachable] at splitStarts
  let choose (x : good) := Classical.choose (mem_filter.mp x.2).2
  have specs (x : good) : G.Adj x.1 (choose x) ∧ G.Adj (choose x) v :=
    Classical.choose_spec (mem_filter.mp x.2).2
  have startProps (x : good) : G.Adj u x.1 ∧ ¬ G.Adj v x.1 := by
    obtain ⟨hx, hn⟩ := mem_filter.mp (mem_filter.mp x.2).1
    exact ⟨(G.mem_neighborFinset u _).mp hx, hn⟩
  let pair : good ↪ V × V := ⟨fun x => (x.1, choose x), fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩
  let P : Packing G u v := {
    pairs := univ.map pair
    valid := by
      intro p hp
      obtain ⟨x, -, rfl⟩ := mem_map.mp hp
      exact (mem_filter_univ _).mpr ⟨(startProps x).1, (specs x).1, (specs x).2⟩
    first_inj := by
      rintro p hp q hq eq
      obtain ⟨x, -, rfl⟩ := mem_map.mp hp
      obtain ⟨y, -, rfl⟩ := mem_map.mp hq
      exact congrArg pair (Subtype.ext eq)
    second_inj := by
      rintro p hp q hq eq
      obtain ⟨x, -, rfl⟩ := mem_map.mp hp
      obtain ⟨y, -, rfl⟩ := mem_map.mp hq
      change choose x = choose y at eq
      have hne' : u ≠ choose x := fun h => hnon (h ▸ (specs x).2)
      apply congrArg pair
      apply Subtype.ext
      exact common_unique free hne' (startProps x).1 (specs x).1.symm
        (startProps y).1 (eq ▸ (specs y).1.symm)
    separate := by
      intro p hp q hq
      obtain ⟨x, -, rfl⟩ := mem_map.mp hp
      obtain ⟨y, -, rfl⟩ := mem_map.mp hq
      intro eq
      change x.val = choose y at eq
      exact (startProps x).2 (eq ▸ (specs y).2.symm) }
  refine ⟨P, ?_⟩
  have size : P.pairs.card = good.card := by simp [P]
  rw [size]
  change good.card + (distant G u v).card = starts.card at splitStarts
  omega

end
end Unit11

namespace Unit11
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- A path survives if both internal vertices belong to the retained set. -/
def retained (G : SimpleGraph V) (K : Finset V) (u v : V) : Finset (V × V) :=
  (paths G u v).filter fun p => p.1 ∈ K ∧ p.2 ∈ K

/-- Charge each lost path to a deleted internal vertex. -/
theorem packing_loss {u v : V} (P : Packing G u v) (K : Finset V) :
    P.pairs.card ≤ (P.pairs.filter fun p => p.1 ∈ K ∧ p.2 ∈ K).card + Kᶜ.card := by
  let ok := fun p : V × V => p.1 ∈ K ∧ p.2 ∈ K
  let lost := P.pairs.filter fun p => ¬ ok p
  let charge := fun p : V × V => if p.1 ∈ K then p.2 else p.1
  have lostLe : lost.card ≤ Kᶜ.card := by
    apply card_le_card_of_injOn charge
    · intro p hp
      obtain ⟨_, bad⟩ := mem_filter.mp hp
      change ¬ (p.1 ∈ K ∧ p.2 ∈ K) at bad
      apply mem_compl.mpr
      by_cases h : p.1 ∈ K
      · simpa [charge, h] using (fun hy => bad ⟨h, hy⟩ : p.2 ∉ K)
      · simp [charge, h]
    · intro p hp q hq eq
      have hp' := (mem_filter.mp hp).1
      have hq' := (mem_filter.mp hq).1
      by_cases a : p.1 ∈ K <;> by_cases b : q.1 ∈ K <;> simp only [charge, a, b, if_true, if_false] at eq
      · exact P.second_inj hp' hq' eq
      · exact (P.separate q hq' p hp' eq.symm).elim
      · exact (P.separate p hp' q hq' eq).elim
      · exact P.first_inj hp' hq' eq
  have total := card_filter_add_card_filter_not (s := P.pairs) ok
  change (P.pairs.filter ok).card + lost.card = P.pairs.card at total
  have eq : P.pairs.filter ok = P.pairs.filter (fun p => p.1 ∈ K ∧ p.2 ∈ K) := by
    ext p
    simp [ok]
  rw [← eq]
  omega

/-- A single packing works simultaneously against every retained vertex set. -/
theorem packing_for_all_deletions (free : (cycleGraph 4).Free G) {u v : V} (hne : u ≠ v)
    (hnon : ¬ G.Adj u v) : ∃ P : Packing G u v, ∀ K : Finset V,
      G.degree u ≤ (P.pairs.filter fun p => p.1 ∈ K ∧ p.2 ∈ K).card + Kᶜ.card +
        (distant G u v).card + 1 := by
  obtain ⟨P, size⟩ := exists_packing free hne hnon
  refine ⟨P, fun K => ?_⟩
  have := packing_loss P K
  omega

/-- The degree deficit counts vertices farther than two steps from `v`, and all deletions
cost at most one path each. The two endpoints may be fixed before the retained set. -/
theorem degree_le_retained (free : (cycleGraph 4).Free G) {u v : V} (hne : u ≠ v)
    (hnon : ¬ G.Adj u v) (K : Finset V) :
    G.degree u ≤ (retained G K u v).card + Kᶜ.card + (distant G u v).card + 1 := by
  obtain ⟨P, survives⟩ := packing_for_all_deletions free hne hnon
  have size := survives K
  let ok := fun p : V × V => p.1 ∈ K ∧ p.2 ∈ K
  have keptLe : (P.pairs.filter ok).card ≤ (retained G K u v).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hp, good⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨P.valid hp, good⟩
  change G.degree u ≤ (P.pairs.filter ok).card + #Kᶜ + #(distant G u v) + 1 at size
  omega

/-- In a diameter-two host every eligible neighbor is reachable. -/
theorem distant_eq_empty (two : TwoSteps G) {u v : V} (hnon : ¬ G.Adj u v) :
    distant G u v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx, nonadj, far⟩ := mem_filter.mp hx
  have hux := (G.mem_neighborFinset u x).mp hx
  have hxv : x ≠ v := fun eq => hnon (eq ▸ hux)
  exact far (two hxv (fun h => nonadj h.symm))

/-- A graph embedding reflects adjacency, so every surviving host path lifts to the source. -/
theorem retained_image (e : G ↪g H) (u v : V) :
    (paths G u v).card = (retained H (univ.map e.toEmbedding) (e u) (e v)).card := by
  refine card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨first, mid, last⟩ := (mem_filter_univ _).mp hp
    exact mem_filter.mpr ⟨(mem_filter_univ _).mpr
      ⟨e.map_adj_iff.mpr first, e.map_adj_iff.mpr mid, e.map_adj_iff.mpr last⟩,
      mem_map.mpr ⟨p.1, mem_univ _, rfl⟩, mem_map.mpr ⟨p.2, mem_univ _, rfl⟩⟩
  · intro p _ q _ eq
    exact Prod.ext (e.injective (congrArg Prod.fst eq)) (e.injective (congrArg Prod.snd eq))
  · intro p hp
    obtain ⟨hp, ha, hb⟩ := mem_filter.mp hp
    obtain ⟨a, -, ea⟩ := mem_map.mp ha
    obtain ⟨b, -, eb⟩ := mem_map.mp hb
    have eq : (e a, e b) = p := Prod.ext ea eb
    rw [← eq] at hp
    obtain ⟨first, mid, last⟩ := (mem_filter_univ _).mp hp
    exact ⟨(a, b), (mem_filter_univ _).mpr
      ⟨e.map_adj_iff.mp first, e.map_adj_iff.mp mid, e.map_adj_iff.mp last⟩, eq⟩

/-- A diameter-two four-cycle-free host supplies a quantitative path bound to each induced
subgraph. The number of missing vertices is the loss term. -/
theorem induced_path_bound (e : G ↪g H) (free : (cycleGraph 4).Free H) (two : TwoSteps H)
    {u v : V} (hne : u ≠ v) (hnon : ¬ G.Adj u v) :
    H.degree (e u) ≤ (paths G u v).card + (Fintype.card W - Fintype.card V) + 1 := by
  have notEdge : ¬ H.Adj (e u) (e v) := fun h => hnon (e.map_adj_iff.mp h)
  have bound := degree_le_retained free (e.injective.ne hne) notEdge (univ.map e.toEmbedding)
  rw [distant_eq_empty two notEdge, ← retained_image e u v, card_compl] at bound
  simpa using bound

end
end Unit11

namespace Unit11
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Uniqueness of a common neighbor makes projection to the first internal vertex injective. -/
theorem path_starts_inj (free : (cycleGraph 4).Free G) {u v : V} (hnon : ¬ G.Adj u v) :
    Set.InjOn (fun p : V × V => p.1) (paths G u v : Set (V × V)) := by
  rintro ⟨x, a⟩ ha ⟨y, b⟩ hb eq
  change x = y at eq
  subst y
  obtain ⟨hux, hxa, hav⟩ := (mem_filter_univ _).mp ha
  obtain ⟨_, hxb, hbv⟩ := (mem_filter_univ _).mp hb
  have hxv : x ≠ v := fun h => hnon (h ▸ hux)
  exact Prod.ext rfl (common_unique free hxv hxa hav.symm hxb hbv.symm)

/-- The first internal vertex uniquely determines a three-edge path across a nonedge. -/
theorem path_card_eq_reachable (free : (cycleGraph 4).Free G) {u v : V} (hnon : ¬ G.Adj u v) :
    (paths G u v).card = ((G.neighborFinset u).filter
      fun x => ∃ y, G.Adj x y ∧ G.Adj y v).card := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨a, b, c⟩ := (mem_filter_univ _).mp hp
    exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr a, p.2, b, c⟩
  · exact fun _ hp _ hq => path_starts_inj free hnon hp hq
  · intro x hx
    obtain ⟨hx, y, hy, hv⟩ := mem_filter.mp hx
    exact ⟨(x,y), (mem_filter_univ _).mpr ⟨(G.mem_neighborFinset _ _).mp hx, hy, hv⟩, rfl⟩

/-- With a common neighbor `z` of a missing edge, the only possible loss at diameter two
is `z` itself, exactly when the edge from `z` to `v` lies in no triangle. -/
theorem exact_at_two_steps (free : (cycleGraph 4).Free G) (two : TwoSteps G) {u v z : V}
    (hne : u ≠ v) (hnon : ¬ G.Adj u v) (huz : G.Adj u z) (hzv : G.Adj z v) :
    (paths G u v).card + (if ∃ y, G.Adj z y ∧ G.Adj y v then 0 else 1) = G.degree u := by
  let reach := fun x => ∃ y, G.Adj x y ∧ G.Adj y v
  let N := G.neighborFinset u
  have other {x : V} (hx : x ∈ N) (hxz : x ≠ z) : reach x := by
    have hux := (G.mem_neighborFinset u x).mp hx
    have hxv : x ≠ v := fun h => hnon (h ▸ hux)
    apply two hxv
    exact fun h => hxz (common_unique free hne hux h.symm huz hzv.symm)
  have partition := card_filter_add_card_filter_not (s := N) reach
  have size : N.card = G.degree u := G.card_neighborFinset_eq_degree u
  rw [path_card_eq_reachable free hnon]
  change (N.filter reach).card + (if reach z then 0 else 1) = G.degree u
  by_cases hz : reach z
  · have empty : N.filter (fun x => ¬ reach x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨inside, far⟩ := mem_filter.mp hx
      by_cases eq : x = z
      · exact far (eq ▸ hz)
      · exact far (other inside eq)
    rw [empty, card_empty] at partition
    simp [hz, ← size, ← partition]
  · have singleton : N.filter (fun x => ¬ reach x) = {z} := by
      ext x
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hx, far⟩
        by_contra neq
        exact far (other hx neq)
      · rintro rfl
        exact ⟨(G.mem_neighborFinset _ _).mpr huz, hz⟩
    rw [singleton, card_singleton] at partition
    simpa [hz, size] using partition

end
end Unit11

namespace Unit11
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- If the undeleted pair attains the degree-minus-one lower bound, that lower bound stays
sharp for each deletion size. The chosen set misses the two endpoints. -/
theorem sharp_deletion (free : (cycleGraph 4).Free G) (two : TwoSteps G) {u v : V}
    (hne : u ≠ v) (hnon : ¬ G.Adj u v) (tight : (paths G u v).card + 1 = G.degree u)
    (k : ℕ) (hk : k ≤ (paths G u v).card) :
    ∃ D : Finset V, D.card = k ∧ u ∉ D ∧ v ∉ D ∧
      (retained G Dᶜ u v).card + k = (paths G u v).card := by
  let R := (G.neighborFinset u).filter fun x => ∃ y, G.Adj x y ∧ G.Adj y v
  have size : (paths G u v).card = R.card := path_card_eq_reachable free hnon
  obtain ⟨D, sub, num⟩ := exists_subset_card_eq (hk.trans size.le)
  have inside {x} (hx : x ∈ D) : G.Adj u x := (G.mem_neighborFinset _ _).mp (mem_filter.mp (sub hx)).1
  refine ⟨D, num, fun h => G.irrefl (inside h), fun h => hnon (inside h), ?_⟩
  have lower := degree_le_retained free hne hnon Dᶜ
  rw [distant_eq_empty two hnon, compl_compl, num, card_empty] at lower
  have upper : (retained G Dᶜ u v).card ≤ (R \ D).card := by
    apply card_le_card_of_injOn (fun p : V × V => p.1)
    · intro p hp
      obtain ⟨hp, alive, _⟩ := mem_filter.mp hp
      obtain ⟨a, b, c⟩ := (mem_filter_univ _).mp hp
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr a, p.2, b, c⟩,
        mem_compl.mp alive⟩
    · exact (path_starts_inj free hnon).mono (Finset.filter_subset _ _)
  have diff := card_sdiff_add_card_eq_card sub
  omega

end
end Unit11

/-
# Projective polarity graphs

The use of four-point orthogonality and the comparison of the two plane cardinality
formulas follow the polarity section of the merged He–Ma–Yang proof by @fecheteluca.
https://github.com/lefttosolve2/open-math-agents/blob/e4deeb9337312c4d17a3235c4913c9d5a63c2e1f/proofs/Erdos60.erdos_60.variants.he_ma_yang.lean#L924-L1029
-/

namespace Unit11.Polarity

open Projectivization

abbrev Point (K : Type*) [Field K] := Projectivization K (Fin 3 → K)

/-- The projective polarity graph has an edge between distinct orthogonal points. -/
def P (K : Type*) [Field K] : SimpleGraph (Point K) where
  Adj x y := x ≠ y ∧ x.orthogonal y
  symm := ⟨fun _ _ h => ⟨h.1.symm, orthogonal_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem P_adj (K : Type*) [Field K] (x y : Point K) :
    (P K).Adj x y ↔ x ≠ y ∧ x.orthogonal y := Iff.rfl

/-- Two distinct projective points cannot have two distinct common orthogonal points. -/
theorem P_free (K : Type*) [Field K] : (SimpleGraph.cycleGraph 4).Free (P K) := by
  rintro ⟨f⟩
  have orthogonal_of_adj {i j : Fin 4} (h : (SimpleGraph.cycleGraph 4).Adj i j) :
      (f i).orthogonal (f j) := ((P_adj K _ _).mp (f.toHom.map_adj h)).2
  rcases Configuration.ofField.eq_or_eq_of_orthogonal
    (orthogonal_of_adj (i := 0) (j := 1) (by decide))
    (orthogonal_of_adj (i := 2) (j := 1) (by decide))
    (orthogonal_of_adj (i := 0) (j := 3) (by decide))
    (orthogonal_of_adj (i := 2) (j := 3) (by decide)) with h | h
  · exact (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
  · exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h)

/-- Distinct nonadjacent points have a common neighbor given by their cross product. -/
theorem exists_common_neighbor (K : Type*) [Field K] {x y : Point K}
    (hxy : x ≠ y) (hnonadj : ¬ (P K).Adj x y) :
    ∃ z, (P K).Adj x z ∧ (P K).Adj z y := by
  classical
  have hnot : ¬ x.orthogonal y := fun h => hnonadj ⟨hxy, h⟩
  let z := x.cross y
  have hx : x.orthogonal z := orthogonal_cross_left hxy
  have hy : z.orthogonal y := cross_orthogonal_right hxy
  exact ⟨z, ⟨fun h => hnot (h.symm ▸ hy), hx⟩, ⟨fun h => hnot (h ▸ hx), hy⟩⟩

/-- An edge has a common neighbor exactly when both endpoints lie off their polar lines. -/
theorem adjacent_common_neighbor_iff (K : Type*) [Field K] {x y : Point K}
    (hxy : (P K).Adj x y) :
    (∃ z, (P K).Adj x z ∧ (P K).Adj z y) ↔ ¬ x.orthogonal x ∧ ¬ y.orthogonal y := by
  constructor
  · rintro ⟨z, hxz, hzy⟩
    have hyx := orthogonal_comm.mp hxy.2
    have hyz := orthogonal_comm.mp hzy.2
    constructor
    · intro hxx
      exact (Configuration.ofField.eq_or_eq_of_orthogonal hxx hyx hxz.2 hyz).elim hxy.1 hxz.1
    · intro hyy
      exact (Configuration.ofField.eq_or_eq_of_orthogonal hxy.2 hyy hxz.2 hyz).elim hxy.1 hzy.1.symm
  · rintro ⟨hxx, hyy⟩
    classical
    let z := x.cross y
    have hx : x.orthogonal z := orthogonal_cross_left hxy.1
    have hy : z.orthogonal y := cross_orthogonal_right hxy.1
    exact ⟨z, ⟨fun h => hxx (h.symm ▸ hx), hx⟩, ⟨fun h => hyy (h ▸ hy), hy⟩⟩

private theorem polar_line_card (K : Type*) [Field K] [Finite K] (x : Point K) :
    ({y | y.orthogonal x} : Set (Point K)).ncard = Nat.card K + 1 := by
  classical
  let : Fintype (Point K) := Fintype.ofFinite _
  let order := Configuration.ProjectivePlane.order (Point K) (Point K)
  have hplane : Nat.card (Point K) = order ^ 2 + order + 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Configuration.ProjectivePlane.card_points (Point K) (Point K)
  have hfield : Nat.card (Point K) = Nat.card K ^ 2 + Nat.card K + 1 := by
    rw [Projectivization.card_of_finrank K (Fin 3 → K) (Module.finrank_fin_fun K)]
    simp [Finset.sum_range_succ]
    omega
  have hmono : StrictMono (fun n : ℕ => n ^ 2 + n + 1) := by
    intro a b hab
    have hp := Nat.pow_le_pow_left hab.le 2
    exact Nat.add_lt_add_right (Nat.add_lt_add_of_le_of_lt hp hab) 1
  have horder : order = Nat.card K := hmono.injective (hplane.symm.trans hfield)
  change Configuration.pointCount (Point K) x = Nat.card K + 1
  exact (Configuration.ProjectivePlane.pointCount_eq (Point K) x).trans (congrArg (· + 1) horder)

private theorem neighborSet_eq_polar_line_sdiff (K : Type*) [Field K] (x : Point K) :
    (P K).neighborSet x = {y : Point K | y.orthogonal x} \ {x} := by
  ext y
  change (x ≠ y ∧ x.orthogonal y) ↔ y.orthogonal x ∧ y ≠ x
  exact ⟨fun h => ⟨orthogonal_comm.mp h.2, h.1.symm⟩,
    fun h => ⟨h.2.symm, orthogonal_comm.mp h.1⟩⟩

/-- The polar line has `Nat.card K + 1` points, at most one of which is removed. -/
theorem neighbor_card_ge (K : Type*) [Field K] [Finite K] (x : Point K) :
    Nat.card K ≤ ((P K).neighborSet x).ncard := by
  have h := Set.pred_ncard_le_ncard_sdiff_singleton {y : Point K | y.orthogonal x} x
  rwa [polar_line_card K x, Nat.add_sub_cancel, ← neighborSet_eq_polar_line_sdiff K x] at h

theorem degree_ge (K : Type*) [Field K] [Finite K] (x : Point K)
    [Fintype ((P K).neighborSet x)] : Nat.card K ≤ (P K).degree x := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact neighbor_card_ge K x

/-- A point on its own polar line attains the degree lower bound. -/
theorem neighbor_card_of_self_orthogonal (K : Type*) [Field K] [Finite K] (x : Point K)
    (hx : x.orthogonal x) : ((P K).neighborSet x).ncard = Nat.card K := by
  rw [neighborSet_eq_polar_line_sdiff K x,
    Set.ncard_sdiff_singleton_of_mem (s := {y : Point K | y.orthogonal x}) hx,
    polar_line_card K x, Nat.add_sub_cancel]

/-- The diagonal removes one point exactly at a self-orthogonal point. -/
theorem degree_add_self_orthogonal (K : Type*) [Field K] [Finite K] (x : Point K)
    [Fintype ((P K).neighborSet x)] [Decidable (x.orthogonal x)] :
    (P K).degree x + (if x.orthogonal x then 1 else 0) = Nat.card K + 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  by_cases hx : x.orthogonal x
  · rw [if_pos hx, neighbor_card_of_self_orthogonal K x hx]
  · rw [if_neg hx, add_zero, neighborSet_eq_polar_line_sdiff K x,
      Set.sdiff_singleton_eq_self (s := {y : Point K | y.orthogonal x}) hx, polar_line_card K x]

end Unit11.Polarity

namespace Unit11.Polarity
open SimpleGraph Finset Projectivization
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [Finite K]
local instance pointsFintype : Fintype (Point K) := Fintype.ofFinite _

/-- The exact loss from `q + 1` across a nonedge is the sum of two indicators. -/
theorem exact_path_count {u v z : Point K} (hne : u ≠ v) (hnon : ¬ (P K).Adj u v)
    (huz : (P K).Adj u z) (hzv : (P K).Adj z v) :
    (paths (P K) u v).card + (if u.orthogonal u then 1 else 0) +
      (if z.orthogonal z ∨ v.orthogonal v then 1 else 0) = Nat.card K + 1 := by
  have two : TwoSteps (P K) := fun _ _ diff missing => exists_common_neighbor K diff missing
  have hp := exact_at_two_steps (P_free K) two hne hnon huz hzv
  have hd := degree_add_self_orthogonal K u
  simp only [adjacent_common_neighbor_iff K hzv] at hp
  by_cases a : u.orthogonal u <;> by_cases b : z.orthogonal z <;> by_cases c : v.orthogonal v <;>
    simp [a,b,c] at hp hd ⊢ <;> omega

/-- The lowest of the three possible counts occurs precisely at two absolute endpoints.
This is the path form of the polarity-graph count in He–Ma–Yang, Lemma 2.8. -/
theorem minimum_iff_absolute {u v : Point K} (hne : u ≠ v) (hnon : ¬ (P K).Adj u v) :
    (paths (P K) u v).card + 1 = Nat.card K ↔ u.orthogonal u ∧ v.orthogonal v := by
  obtain ⟨z, huz, hzv⟩ := exists_common_neighbor K hne hnon
  have noAdjacentAbsolutes : u.orthogonal u → ¬ z.orthogonal z := by
    intro hu hz
    rcases Configuration.ofField.eq_or_eq_of_orthogonal hu (orthogonal_comm.mp huz.2) huz.2 hz with eq | eq
    · exact huz.1 eq
    · exact huz.1 eq
  have count := exact_path_count K hne hnon huz hzv
  by_cases a : u.orthogonal u <;> by_cases b : z.orthogonal z <;> by_cases c : v.orthogonal v <;>
    simp [a,b,c] at count noAdjacentAbsolutes ⊢ <;> omega

private theorem card_points : Fintype.card (Point K) = Nat.card K ^ 2 + Nat.card K + 1 := by
  rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank K (Fin 3 → K) (Module.finrank_fin_fun K)]
  simp [Finset.sum_range_succ]
  omega

/-- Every induced subgraph of the finite polarity graph retains `q−k−1` paths across
any missing edge when `k` vertices have been removed. -/
theorem induced_polar_bound {V : Type*} [Fintype V] {F : SimpleGraph V} (e : F ↪g P K)
    {u v : V} (hne : u ≠ v) (hnon : ¬ F.Adj u v) :
    Nat.card K ≤ (paths F u v).card + (Nat.card K ^ 2 + Nat.card K + 1 - Fintype.card V) + 1 := by
  rw [← card_points K]
  exact (degree_ge K (e u)).trans <| induced_path_bound e (P_free K)
    (fun _ _ h missing => exists_common_neighbor K h missing) hne hnon

/-- If precisely one old point is removed, placing the induced graph in a larger graph
still leaves at least `q−2` paths between any distinct nonadjacent old vertices. -/
theorem old_pair_in_extension {V W : Type*} [Fintype V] [Fintype W]
    {F : SimpleGraph V} {H : SimpleGraph W} (old : F ↪g P K) (extend : F ↪g H)
    (one : Nat.card K ^ 2 + Nat.card K + 1 = Fintype.card V + 1)
    {u v : V} (hne : u ≠ v) (missing : ¬ H.Adj (extend u) (extend v)) :
    Nat.card K ≤ (paths H (extend u) (extend v)).card + 2 := by
  have h := induced_polar_bound K old hne (fun a => missing (extend.map_adj_iff.mpr a))
  have keep : (paths F u v).card ≤ (paths H (extend u) (extend v)).card := by
    rw [retained_image extend u v]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rw [one] at h
  omega

/-- The two explicit absolute points `[1:1:0]` and `[1:0:1]` attain `q−1` in characteristic two. -/
theorem char_two_equality [CharP K 2] :
    ∃ u v : Point K, u ≠ v ∧ ¬ (P K).Adj u v ∧
      (paths (P K) u v).card + 1 = Nat.card K ∧ (P K).degree u = Nat.card K := by
  let a : Fin 3 → K := ![1,1,0]
  let b : Fin 3 → K := ![1,0,1]
  have ha : a ≠ 0 := fun eq => one_ne_zero (congrFun eq 0)
  have hb : b ≠ 0 := fun eq => one_ne_zero (congrFun eq 0)
  let u := Projectivization.mk K a ha
  let v := Projectivization.mk K b hb
  have huu : u.orthogonal u := by
    change (Projectivization.mk K a ha).orthogonal _
    rw [orthogonal_mk]
    simp [a, dotProduct, Fin.sum_univ_three, CharTwo.add_self_eq_zero]
  have hvv : v.orthogonal v := by
    change (Projectivization.mk K b hb).orthogonal _
    rw [orthogonal_mk]
    simp [b, dotProduct, Fin.sum_univ_three, CharTwo.add_self_eq_zero]
  have huv : ¬ u.orthogonal v := by
    change ¬ (Projectivization.mk K a ha).orthogonal (Projectivization.mk K b hb)
    rw [orthogonal_mk]
    simp [a, b, dotProduct, Fin.sum_univ_three]
  have diff : u ≠ v := fun eq => huv (eq ▸ hvv)
  have missing : ¬ (P K).Adj u v := fun h => huv h.2
  obtain ⟨z, huz, hzv⟩ := exists_common_neighbor K diff missing
  have eq := exact_path_count K diff missing huz hzv
  simp only [huu, hvv, or_true, if_true] at eq
  have deg := degree_add_self_orthogonal K u
  simp only [huu, if_true] at deg
  exact ⟨u, v, diff, missing, by omega, by omega⟩

/-- One pair attains the lower bound after an adversarial deletion of any prescribed size
below `q`. Both endpoints survive, and the pair is fixed before the deletion size. -/
theorem char_two_sharp_deletions [CharP K 2] :
    ∃ u v : Point K, u ≠ v ∧ ¬ (P K).Adj u v ∧ ∀ k < Nat.card K,
      ∃ D : Finset (Point K), D.card = k ∧ u ∉ D ∧ v ∉ D ∧
        (retained (P K) Dᶜ u v).card + k + 1 = Nat.card K := by
  obtain ⟨u, v, diff, missing, size, deg⟩ := char_two_equality K
  refine ⟨u, v, diff, missing, ?_⟩
  intro k hk
  have two : TwoSteps (P K) := fun _ _ h nonedge => exists_common_neighbor K h nonedge
  obtain ⟨D, hD, hu, hv, equality⟩ := sharp_deletion (P_free K) two diff missing
    (size.trans deg.symm) k (by omega)
  exact ⟨D, hD, hu, hv, by omega⟩

end
end Unit11.Polarity

namespace Unit11
open SimpleGraph Finset Filter
open scoped Classical
noncomputable section

/-- Counts for the two endpoint orientations agree by swapping the internal vertices. -/
theorem path_count_symm {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    (paths G u v).card = (paths G v u).card := by
  refine card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    obtain ⟨a,b,c⟩ := (mem_filter_univ _).mp hp
    exact (mem_filter_univ _).mpr ⟨c.symm, b.symm, a.symm⟩
  · intro p _ q _ eq
    exact Prod.swap_injective eq
  · intro p hp
    obtain ⟨a,b,c⟩ := (mem_filter_univ _).mp hp
    exact ⟨p.swap, (mem_filter_univ _).mpr ⟨c.symm, b.symm, a.symm⟩, rfl⟩

/-- A vertex with too few three-step paths has many neighbors beyond two steps of the
opposite endpoint. This holds in both orientations of the missing edge. -/
theorem obstruction {V : Type*} [Fintype V] {G : SimpleGraph V} (free : (cycleGraph 4).Free G)
    {u v : V} (hne : u ≠ v) (hnon : ¬ G.Adj u v) (few : (paths G u v).card ≤ 1) :
    (G.neighborSet u).ncard ≤ (distant G u v).card + 2 ∧
      (G.neighborSet v).ncard ≤ (distant G v u).card + 2 := by
  have side {a b : V} (hab : a ≠ b) (missing : ¬ G.Adj a b) (small : (paths G a b).card ≤ 1) :
      G.degree a ≤ (distant G a b).card + 2 := by
    obtain ⟨P, enough⟩ := exists_packing free hab missing
    have := card_le_card P.valid
    omega
  have hu := side hne hnon few
  have hv := side hne.symm (fun h => hnon h.symm) ((path_count_symm G u v) ▸ few)
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hu hv
  exact ⟨hu, hv⟩

/-- A finite diameter-two host with enough neighbors at the specified endpoint to survive
all omitted vertices and still supply two paths. Finite ordinals fix a set of host types. -/
def HasHost {n : ℕ} (F : SimpleGraph (Fin n)) (u : Fin n) : Prop :=
  ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), ∃ e : F ↪g H,
    (cycleGraph 4).Free H ∧ TwoSteps H ∧ m - n + 3 ≤ (H.neighborSet (e u)).ncard

/-- An arbitrarily labelled finite host can be used in the registered `Fin n` formulation. -/
theorem hasHost_of_embedding {n : ℕ} {W : Type*} [Fintype W] {F : SimpleGraph (Fin n)}
    {H : SimpleGraph W} (e : F ↪g H) {u : Fin n} (free : (cycleGraph 4).Free H)
    (two : TwoSteps H) (large : Fintype.card W - n + 3 ≤ H.degree (e u)) : HasHost F u := by
  let t := Fintype.equivFin W
  let iso := SimpleGraph.Iso.map t H
  refine ⟨_, _, e.trans iso.toEmbedding, (free_congr_right iso).mp free, ?_, ?_⟩
  · intro x y hxy nonedge
    obtain ⟨a, rfl⟩ := iso.surjective x
    obtain ⟨b, rfl⟩ := iso.surjective y
    obtain ⟨w, hw, hw'⟩ := two (fun h => hxy (congrArg iso h)) (fun h => nonedge (iso.map_adj_iff.mpr h))
    exact ⟨iso w, iso.map_adj_iff.mpr hw, iso.map_adj_iff.mpr hw'⟩
  · change _ ≤ ((H.map t).neighborSet (iso (e u))).ncard
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
      iso.degree_eq]
    exact large

/-- Every missing edge covered at one endpoint satisfies the native two-path conclusion. -/
theorem two_paths_of_host {n : ℕ} {F : SimpleGraph (Fin n)} {u v : Fin n}
    (hne : u ≠ v) (hnon : ¬ F.Adj u v) (covered : HasHost F u) : 2 ≤ (paths F u v).card := by
  obtain ⟨m, H, e, free, two, enough⟩ := covered
  have bound := induced_path_bound e free two hne hnon
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Fintype.card_fin, Fintype.card_fin] at bound
  omega

/-- The remaining extremal cases have large two-step deficits at both endpoints. -/
def Residual : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    (cycleGraph 4).Free F → F.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
    ∀ u v : Fin n, u ≠ v → ¬ F.Adj u v → ¬ HasHost F u → ¬ HasHost F v →
      (F.neighborSet u).ncard ≤ (distant F u v).card + 2 →
      (F.neighborSet v).ncard ≤ (distant F v u).card + 2 →
      2 ≤ (paths F u v).card

/-- The sole additional hypothesis concerns the extremal graphs and pairs left by the
structural bound. This is the actual first hypothesis of the registered `main`. -/
theorem native_of_residual (residual : Residual) : OMA.R_Erdos60_erdos_60_variants_two_copies_R1.H1 := by
  filter_upwards [residual] with n hn
  intro F _ free extremal u v hne hnon
  refine le_trans ?_ (le_of_eq (show (paths F u v).card = _ from
    congrArg Finset.card (by ext p; simp [paths])))
  by_contra! small
  obtain ⟨hu, hv⟩ := obstruction free hne hnon (by omega : (paths F u v).card ≤ 1)
  have left : ¬ HasHost F u := fun cover => (not_le_of_gt small) (two_paths_of_host hne hnon cover)
  have right : ¬ HasHost F v := fun cover => (not_le_of_gt small) <|
    (path_count_symm F v u) ▸ (two_paths_of_host hne.symm (fun h => hnon h.symm) cover)
  exact (not_le_of_gt small) (hn F free extremal u v hne hnon left right hu hv)

end
end Unit11

/- The following path-to-cycle proof is from the merged sibling `Erdos60.erdos_60.variants.two_copies.R1.H2.lean`,
Git blob bd14bc70a5e83653f1d016a99ded9f2175d73eea. The exported theorem is renamed and the embedded module heading is an ordinary comment. -/

/-
Proof of `OMA.R_Erdos60_erdos_60_variants_two_copies_R1.H2`.
Each ordered pair `(p1, p2)` with `u - p1 - p2 - v` a path in `F` gives, together with the edge
`uv` of `G`, an injective map from the four-cycle `0 - 1 - 2 - 3 - 0` to `G` sending
`0, 1, 2, 3` to `u, p1, p2, v` (the four vertices are distinct because `uv` is not an edge of
`F`). The image subgraph is a copy of the four-cycle in `G`. Different pairs give different
subgraphs: in the image, the neighbour of `u` other than `v` is `p1` and the neighbour of `v`
other than `u` is `p2`. So the number of pairs is at most the number of copies.
-/

namespace OMAProof.Erdos60ClosePath

open SimpleGraph Finset

/-- The closed walk `u, p.1, p.2, v` as a map from the vertices of the four-cycle. -/
def cyc {n : ℕ} (u v : Fin n) (p : Fin n × Fin n) : Fin 4 → Fin n := ![u, p.1, p.2, v]

/-- The six distinctness facts of a path `u, p.1, p.2, v`. -/
structure Distinct {n : ℕ} (u v : Fin n) (p : Fin n × Fin n) : Prop where
  u1 : u ≠ p.1
  u2 : u ≠ p.2
  uv : u ≠ v
  p12 : p.1 ≠ p.2
  p1v : p.1 ≠ v
  p2v : p.2 ≠ v

theorem cyc_injective {n : ℕ} {u v : Fin n} {p : Fin n × Fin n} (h : Distinct u v p) :
    Function.Injective (cyc u v p) := by
  have := h.u1; have := h.u2; have := h.uv; have := h.p12; have := h.p1v; have := h.p2v
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [cyc] at hij ⊢ <;> simp_all

theorem cyc_adj {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} {p : Fin n × Fin n}
    (h1 : G.Adj u p.1) (h2 : G.Adj p.1 p.2) (h3 : G.Adj p.2 v) (h4 : G.Adj u v) :
    ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → G.Adj (cyc u v p i) (cyc u v p j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | simp only [cyc]; simp [h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]

/-- The four-cycle copy given by a path. -/
def cycCopy {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} {p : Fin n × Fin n}
    (h1 : G.Adj u p.1) (h2 : G.Adj p.1 p.2) (h3 : G.Adj p.2 v) (h4 : G.Adj u v)
    (hd : Distinct u v p) : Copy (cycleGraph 4) G :=
  ⟨⟨cyc u v p, cyc_adj G h1 h2 h3 h4⟩, cyc_injective hd⟩

theorem toSubgraph_adj_iff {n : ℕ} {G : SimpleGraph (Fin n)} (c : Copy (cycleGraph 4) G)
    (x y : Fin n) :
    c.toSubgraph.Adj x y ↔ ∃ a b, (cycleGraph 4).Adj a b ∧ c a = x ∧ c b = y := by
  simp [Copy.toSubgraph, Subgraph.map_adj, Relation.Map]

end OMAProof.Erdos60ClosePath

open OMAProof.Erdos60ClosePath SimpleGraph Finset in
theorem Unit11.merged_close_path : OMA.R_Erdos60_erdos_60_variants_two_copies_R1.H2 := by
  intro n F G _ hFG u v hnot huv
  classical
  have dist : ∀ p : Fin n × Fin n, F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v →
      Distinct u v p := by
    rintro p ⟨h1, h2, h3⟩
    refine ⟨h1.ne, ?_, huv.ne, h2.ne, ?_, h3.ne⟩
    · rintro e; rw [← e] at h3; exact hnot h3
    · rintro e; rw [e] at h1; exact hnot h1
  let φ : Fin n × Fin n → G.Subgraph := fun p =>
    if h : F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v then
      (cycCopy G (hFG h.1) (hFG h.2.1) (hFG h.2.2) huv (dist p h)).toSubgraph
    else ⊥
  unfold copyCount
  apply card_le_card_of_injOn φ
  · intro p hp
    have hp' := (mem_filter.mp hp).2
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, φ, dif_pos hp']
    exact ⟨Copy.isoToSubgraph _⟩
  · intro p hp q hq hpq
    have hp' := (mem_filter.mp (mem_coe.mp hp)).2
    have hq' := (mem_filter.mp (mem_coe.mp hq)).2
    simp only [φ, dif_pos hp', dif_pos hq'] at hpq
    have dp := dist p hp'
    have dq := dist q hq'
    have a1 : (cycCopy G (hFG hp'.1) (hFG hp'.2.1) (hFG hp'.2.2) huv dp).toSubgraph.Adj u p.1 :=
      (toSubgraph_adj_iff _ _ _).mpr ⟨0, 1, by decide, rfl, rfl⟩
    have a2 : (cycCopy G (hFG hp'.1) (hFG hp'.2.1) (hFG hp'.2.2) huv dp).toSubgraph.Adj p.2 v :=
      (toSubgraph_adj_iff _ _ _).mpr ⟨2, 3, by decide, rfl, rfl⟩
    rw [hpq, toSubgraph_adj_iff] at a1 a2
    have := dp.u1; have := dp.u2; have := dp.uv; have := dp.p12; have := dp.p1v; have := dp.p2v
    have := dq.u1; have := dq.u2; have := dq.p12; have := dq.p1v; have := dq.p2v
    obtain ⟨a, b, hab, ha, hb⟩ := a1
    obtain ⟨c, d, hcd, hc, hd⟩ := a2
    have e1 : q.1 = p.1 := by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | (simp [cycCopy, cyc] at ha hb; simp_all)
    have e2 : q.2 = p.2 := by
      fin_cases c <;> fin_cases d <;> first
        | exact absurd hcd (by decide)
        | (simp [cycCopy, cyc] at hc hd; simp_all)
    exact Prod.ext e1.symm e2.symm

/-- The original eventual two-copy assertion follows from the remaining structural case. -/
theorem Unit11.parent_of_residual (h : Unit11.Residual) :
    type_of% @Erdos60.erdos_60.variants.two_copies :=
  OMA.R_Erdos60_erdos_60_variants_two_copies_R1.main
    (Unit11.native_of_residual h) Unit11.merged_close_path

namespace Unit11.Polarity
open SimpleGraph Finset
open scoped Classical

/-- Adding a missing edge to an induced subgraph of the finite polarity graph gives at
least `q−k−1` actual unlabelled four-cycles, where `k` vertices are missing from the host. -/
theorem copies_after_adding (K : Type*) [Field K] [Finite K] {n : ℕ}
    (F G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : F ↪g P K) (hFG : F ≤ G)
    {u v : Fin n} (missing : ¬ F.Adj u v) (added : G.Adj u v) :
    Nat.card K ≤ {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard +
      (Nat.card K ^ 2 + Nat.card K + 1 - n) + 1 := by
  have lower := induced_polar_bound K e added.ne missing
  rw [Fintype.card_fin] at lower
  have close : (paths F u v).card ≤ G.copyCount (cycleGraph 4) :=
    merged_close_path n F G hFG u v missing added
  rw [OMA.R_Erdos60_erdos_60_variants_two_copies_R1.cycleCount]
  omega

end Unit11.Polarity
