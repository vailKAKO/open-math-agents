import Mathlib

/-!
# Three-edge paths after splitting an absolute point

In the standard orthogonal polarity on a projective plane in characteristic
two, split an absolute point into two adjacent vertices. The old neighbors
retained by the two new vertices are specified by finite sets S and T.
We count the ordered three-edge paths from the first split vertex to a
different absolute point, including the correction at the nucleus.

The construction is the r = 2 case of Howe, Huffman, Kohlmeyer and Kruer,
"Four-cycles one edge above the extremal threshold", Lemma 2.1
(https://hexagonmath.org/pdf/2611.00751v1), building on Section 10 of
He, Ma and Yang (https://arxiv.org/abs/1912.00986). In a balanced split,
both new vertices retain m+1 old neighbors, with two neighbors shared.
Deleting any edge of their four-cycle erases one shared neighbor on one
side. No value for the extremal number at q²+q+2 is assumed.
-/

namespace Erdos60PolaritySplit
open Finset
open scoped Classical
noncomputable section

abbrev Point (K : Type*) [Field K] := Projectivization K (Fin 3 → K)
variable {K : Type*} [Field K] [CharP K 2]
local notation "O" => Projectivization.orthogonal

omit [CharP K 2] in
private theorem ones_ne : (![1,1,1] : Fin 3 → K) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

def nucleus (K : Type*) [Field K] : Point K := Projectivization.mk K ![1,1,1] ones_ne

theorem absolute_iff (x : Point K) : O x x ↔ O x (nucleus K) := by
  induction x using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.orthogonal_mk hv hv]
    change _ ↔ O (Projectivization.mk K v hv) (Projectivization.mk K ![1,1,1] ones_ne)
    rw [Projectivization.orthogonal_mk hv ones_ne]
    simp [dotProduct, Fin.sum_univ_three]
    rw [← CharTwo.add_mul_self, ← CharTwo.add_mul_self, mul_self_eq_zero]

private theorem nucleus_not_absolute : ¬O (nucleus K) (nucleus K) := by
  unfold nucleus
  rw [Projectivization.orthogonal_mk ones_ne ones_ne]
  simp [dotProduct, Fin.sum_univ_three, CharTwo.add_self_eq_zero]

omit [CharP K 2] in
private theorem unique_polar (a b : Point K) (hne : a ≠ b) :
    ∃! w, O a w ∧ O b w :=
  Configuration.HasLines.existsUnique_line (Point K) (Point K) a b hne

private theorem tangent_meet {u x z : Point K} (hu : O u u) (hx : O x x) (hux : u ≠ x)
    (huz : O u z) (hxz : O x z) : z = nucleus K :=
  (unique_polar u x hux).unique ⟨huz,hxz⟩ ⟨(absolute_iff u).mp hu,(absolute_iff x).mp hx⟩

private theorem separate_absolutes {u x : Point K} (hu : O u u) (hx : O x x)
    (hne : u ≠ x) : ¬O u x := by
  intro h
  have he := tangent_meet hu hx hne h hx
  exact nucleus_not_absolute (he ▸ hx)

abbrev Remaining (u : Point K) := {z : Point K // z ≠ u}
abbrev Vertex (u : Point K) := Option (Option (Remaining u))

def low {u : Point K} : Vertex u := none
def high {u : Point K} : Vertex u := some none
def old {u : Point K} (z : Remaining u) : Vertex u := some (some z)

private def adjacent {u : Point K} (S T : Finset (Remaining u)) : Vertex u → Vertex u → Prop
  | none, some none | some none, none => True
  | none, some (some z) | some (some z), none => z ∈ S
  | some none, some (some z) | some (some z), some none => z ∈ T
  | some (some z), some (some w) => z ≠ w ∧ O z.val w.val
  | _, _ => False

def split {u : Point K} (S T : Finset (Remaining u)) : SimpleGraph (Vertex u) where
  Adj := adjacent S T
  symm := ⟨by
    rintro (_|(_|z)) (_|(_|w)) h <;> first | exact h | exact ⟨h.1.symm, Projectivization.orthogonal_comm.mp h.2⟩⟩
  loopless := ⟨by rintro (_|(_|z)) h <;> first | exact h | exact h.1 rfl⟩

def threePaths {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) : Finset (V × V) :=
  univ.filter fun p => G.Adj a p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 b

private def middle {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) : Finset V :=
  univ.filter fun w => G.Adj a w ∧ G.Adj w b

private theorem count_by_first {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) :
    (threePaths G a b).card = ∑ z ∈ G.neighborFinset a, (middle G z b).card := by
  simp only [threePaths, middle, card_filter, Fintype.sum_prod_type]
  rw [show G.neighborFinset a = univ.filter (G.Adj a) by ext z; simp, sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : G.Adj a z <;> simp [h]

variable {u : Point K} {S T : Finset (Remaining u)}
def oldNucleus (hu : O u u) : Remaining u :=
  ⟨nucleus K, fun h => nucleus_not_absolute (h.symm ▸ hu)⟩

private theorem old_incidences {x z : Remaining u} (hu : O u u) (hx : O x.val x.val)
    (hz : O u z.val) (hn : z ≠ oldNucleus hu) :
    ∃! w : Remaining u, (z ≠ w ∧ O z.val w.val) ∧ (w ≠ x ∧ O w.val x.val) := by
  have hux := separate_absolutes hu hx x.property.symm
  have hzx : z ≠ x := by rintro rfl; exact hux hz
  have hzz : ¬O z.val z.val := fun h => separate_absolutes hu h z.property.symm hz
  have hzx' : ¬O z.val x.val := by
    intro h
    exact hn (Subtype.ext (tangent_meet hu hx x.property.symm hz (Projectivization.orthogonal_comm.mp h)))
  obtain ⟨m,hm,huniq⟩ := unique_polar z.val x.val (fun h => hzx (Subtype.ext h))
  have hmu : m ≠ u := by rintro rfl; exact hux (Projectivization.orthogonal_comm.mp hm.2)
  refine ⟨⟨m,hmu⟩, ⟨⟨?_,hm.1⟩,⟨?_,Projectivization.orthogonal_comm.mp hm.2⟩⟩, ?_⟩
  · intro h; exact hzz ((congrArg Subtype.val h).symm ▸ hm.1)
  · intro h; exact hzx' (congrArg Subtype.val h ▸ hm.1)
  · intro w hw
    exact Subtype.ext (huniq w.val ⟨hw.1.2, Projectivization.orthogonal_comm.mp hw.2.2⟩)


variable [Fintype (Point K)]
omit [CharP K 2] in
private theorem low_neighbors (S T : Finset (Remaining u)) :
    (split S T).neighborFinset low = insert high (S.image old) := by
  ext v
  rw [SimpleGraph.mem_neighborFinset]
  rcases v with _|(_|v) <;> simp [split, low, high, old, adjacent]

/-- Fiber sizes for the first old vertex of a three-edge path. -/
private theorem old_fiber {x z : Remaining u} (hu : O u u) (hx : O x.val x.val)
    (hz : O u z.val) (hxS : x ∉ S) (hxT : x ∉ T) :
    (middle (split S T) (old z) (old x)).card = if z = oldNucleus hu then 0 else 1 := by
  have hm (v : Vertex u) : v ∈ middle (split S T) (old z) (old x) ↔
      adjacent S T (old z) v ∧ adjacent S T v (old x) := mem_filter_univ _
  split_ifs with hn
  · subst z
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hh := (hm v).mp hv
    rcases v with _|(_|w)
    · exact hxS hh.2
    · exact hxT hh.2
    · have hnx : (nucleus K) ≠ x.val := fun h => nucleus_not_absolute (h.symm ▸ hx)
      have hc := unique_polar (nucleus K) x.val hnx
      have hw : w.val = x.val := hc.unique ⟨hh.1.2,Projectivization.orthogonal_comm.mp hh.2.2⟩
        ⟨Projectivization.orthogonal_comm.mp ((absolute_iff _).mp hx),hx⟩
      exact hh.2.1 (Subtype.ext hw)
  · obtain ⟨w,hw,huniq⟩ := old_incidences hu hx hz hn
    apply card_eq_one_iff_existsUnique.mpr
    refine ⟨old w,(hm _).mpr hw,?_⟩
    intro v hv
    have h := (hm _).mp hv
    rcases v with _|(_|t)
    · exact (hxS h.2).elim
    · exact (hxT h.2).elim
    · exact congrArg old (huniq t h)

private theorem high_fiber {x : Remaining u} (hu : O u u) (hx : O x.val x.val)
    (hxS : x ∉ S) (hT : ∀ z ∈ T, O u z.val) :
    (middle (split S T) high (old x)).card = if oldNucleus hu ∈ T then 1 else 0 := by
  have hm (v : Vertex u) : v ∈ middle (split S T) high (old x) ↔
      adjacent S T high v ∧ adjacent S T v (old x) := mem_filter_univ _
  have only (v : Vertex u) (hv : v ∈ middle (split S T) high (old x)) :
      v = old (oldNucleus hu) ∧ oldNucleus hu ∈ T := by
    have hh := (hm _).mp hv
    rcases v with _|(_|z)
    · exact (hxS hh.2).elim
    · exact hh.1.elim
    · have he : z = oldNucleus hu := Subtype.ext (tangent_meet hu hx x.property.symm
          (hT z hh.1) (Projectivization.orthogonal_comm.mp hh.2.2))
      exact ⟨congrArg old he, he ▸ hh.1⟩
  split_ifs with hn
  · apply card_eq_one_iff_existsUnique.mpr
    refine ⟨old (oldNucleus hu), (hm _).mpr ⟨hn, ?_, Projectivization.orthogonal_comm.mp
      ((absolute_iff _).mp hx)⟩, fun v hv => (only v hv).1⟩
    intro h
    exact nucleus_not_absolute ((congrArg Subtype.val h).symm ▸ hx)
  · exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => hn (only v hv).2)

/-- Exact formula valid for every choice of neighborhoods in the polar line.
It accounts for the nucleus being retained on either, both, or neither side. -/
theorem path_count {x : Remaining u} (hu : O u u) (hx : O x.val x.val)
    (hS : ∀ z ∈ S, O u z.val) (hT : ∀ z ∈ T, O u z.val) :
    (threePaths (split S T) low (old x)).card =
      (S.erase (oldNucleus hu)).card + (if oldNucleus hu ∈ T then 1 else 0) := by
  have hxS : x ∉ S := fun h => separate_absolutes hu hx x.property.symm (hS x h)
  have hxT : x ∉ T := fun h => separate_absolutes hu hx x.property.symm (hT x h)
  rw [count_by_first, low_neighbors, sum_insert (by simp [old,high]), high_fiber hu hx hxS hT,
    sum_image (by intro a _ b _ h; simpa [old] using h), add_comm]
  congr 1
  calc
    _ = ∑ z ∈ S, (if z = oldNucleus hu then 0 else 1) :=
      sum_congr rfl fun z hz => old_fiber hu hx (hS z hz) hxS hxT
    _ = _ := by
      rw [show S.erase (oldNucleus hu) = S.filter (· ≠ oldNucleus hu) by ext; simp [and_comm], card_filter]
      apply sum_congr rfl
      intro z _
      by_cases hz : z = oldNucleus hu <;> simp [hz]

private theorem ite_irrel {p : Prop} (a b : Decidable p) : @ite ℕ p a = @ite ℕ p b := by
  rw [Subsingleton.elim a b]

private theorem erase_account {V : Type*} [DecidableEq V] (A : Finset V) (p : V) :
    (A.erase p).card + (if p ∈ A then 1 else 0) = A.card := by
  by_cases h : p ∈ A
  · simpa only [if_pos h] using card_erase_add_one h
  · simp [h]

omit [CharP K 2] in
private theorem split_degrees (S T : Finset (Remaining u)) :
    (split S T).degree low = S.card + 1 ∧ (split S T).degree high = T.card + 1 := by
  have hn : (split S T).neighborFinset high = insert low (T.image old) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    rcases v with _|(_|v) <;> simp [split, low, high, old, adjacent]
  have inj : Function.Injective (old (u := u)) := fun _ _ h => Option.some.inj (Option.some.inj h)
  simp only [← SimpleGraph.card_neighborFinset_eq_degree, low_neighbors, hn]
  simp [card_insert_of_notMem, low, high, old, card_image_of_injective _ inj]

omit [CharP K 2] in
private theorem polar_line_size (z : Point K) :
    (univ.filter fun w : Point K => O w z).card =
      Configuration.ProjectivePlane.order (Point K) (Point K) + 1 := by
  have h : Nat.card {w : Point K // O w z} = _ :=
    Configuration.ProjectivePlane.pointCount_eq (Point K) z
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h

omit [CharP K 2] in
private theorem old_degree (z : Remaining u)
    (hc : ∀ w : Remaining u, O u w.val ↔ w ∈ S ∨ w ∈ T) :
    (split S T).degree (old z) + (if O z.val z.val then 1 else 0) =
      Configuration.ProjectivePlane.order (Point K) (Point K) + 1 +
        (if z ∈ S ∧ z ∈ T then 1 else 0) := by
  let L := univ.filter fun w : Point K => O w z.val
  let R := univ.filter fun w : Remaining u => z ≠ w ∧ O z.val w.val
  have hR : R.image Subtype.val = (L.erase z.val).erase u := by
    ext w
    simp only [R, L, mem_image, mem_filter_univ, mem_erase]
    constructor
    · rintro ⟨v,⟨hzv,hov⟩,rfl⟩
      exact ⟨v.property,fun h => hzv (Subtype.ext h.symm),Projectivization.orthogonal_comm.mp hov⟩
    · rintro ⟨hu,hz,ho⟩
      exact ⟨⟨w,hu⟩,⟨fun h => hz (congrArg Subtype.val h).symm,
        Projectivization.orthogonal_comm.mp ho⟩,rfl⟩
  have hr := congrArg Finset.card hR
  rw [card_image_of_injective _ Subtype.val_injective] at hr
  have hl := polar_line_size z.val
  change L.card = _ at hl
  have e₁ := erase_account L z.val
  have e₂ := erase_account (L.erase z.val) u
  have hself : z.val ∈ L ↔ O z.val z.val := mem_filter_univ _
  have hold : u ∈ L.erase z.val ↔ O u z.val := by simp [L,z.property.symm]
  have deg : (split S T).degree (old z) =
      (if z ∈ S then 1 else 0) + (if z ∈ T then 1 else 0) + R.card := by
    have he : (split S T).neighborFinset (old z) =
        univ.filter (adjacent S T (old z)) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, mem_filter_univ]
      rfl
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_filter, Fintype.sum_option,
      Fintype.sum_option, show R = univ.filter (fun w : Remaining u => z ≠ w ∧ O z.val w.val) from rfl,
      card_filter]
    simp only [old, adjacent, Nat.add_assoc]
    congr! <;> exact ite_irrel _ _
  rw [deg]
  rw [if_congr hself rfl rfl] at e₁
  rw [if_congr hold rfl rfl, if_congr (hc z) rfl rfl] at e₂
  by_cases hs : z ∈ S <;> by_cases ht : z ∈ T <;> simp [hs,ht] at * <;> omega

omit [CharP K 2] in
/-- In the plane over a finite field the geometric order equals the field size. -/
theorem order_eq_card [Finite K] :
    Configuration.ProjectivePlane.order (Point K) (Point K) = Nat.card K := by
  have hp := Configuration.ProjectivePlane.card_points (Point K) (Point K)
  rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank K (Fin 3 → K)
    (Module.finrank_fin_fun K)] at hp
  simp [Finset.sum_range_succ] at hp
  rcases lt_trichotomy (Configuration.ProjectivePlane.order (Point K) (Point K)) (Nat.card K)
    with h | h | h
  · nlinarith [Nat.mul_le_mul h.le h.le]
  · exact h
  · nlinarith [Nat.mul_le_mul h.le h.le]

/-- Classify all strictly cheaper nonedges after deleting the edge from the
first split vertex to b. Degrees are those of the graph after deletion.
Here the field has 2m elements and the two old neighborhoods have sizes
m and m+1. The sets cover the whole original neighborhood. -/
theorem cheaper_iff [Finite K] {m : ℕ} (hm : 2 ≤ m) (hq : Nat.card K = 2*m)
    (hu : O u u) (hs : S.card = m) (ht : T.card = m+1)
    (hc : ∀ z : Remaining u, O u z.val ↔ z ∈ S ∨ z ∈ T)
    {b : Remaining u} (hbS : b ∉ S) (hbT : b ∈ T) (v w : Vertex u)
    (hne : v ≠ w) (hmiss : ¬(split S T).Adj v w) :
    (split S T).degree v + (split S T).degree w <
        (split S T).degree low + (split S T).degree (old b) ↔
      ∃ x : Remaining u, O x.val x.val ∧
        ((v = low ∧ w = old x) ∨ (w = low ∧ v = old x)) := by
  let d := (split S T).degree
  have hq' := (order_eq_card (K := K)).trans hq
  obtain ⟨hlo,hhi⟩ := split_degrees S T
  change d low = _ at hlo
  change d high = _ at hhi
  rw [hs] at hlo
  rw [ht] at hhi
  have hod (x : Remaining u) := old_degree x hc
  have hgen (x : Remaining u) : 2*m ≤ d (old x) := by
    have h := hod x
    rw [hq'] at h
    change d (old x) + _ = _ at h
    split_ifs at h <;> omega
  have hnabs (x : Remaining u) (h : ¬ O x.val x.val) : 2*m+1 ≤ d (old x) := by
    have t := hod x
    rw [hq',if_neg h] at t
    change d (old x) + 0 = _ at t
    omega
  have habs (x : Remaining u) (h : O x.val x.val) : d (old x) = 2*m := by
    have hz := separate_absolutes hu h x.property.symm
    have hnot : ¬(x ∈ S ∧ x ∈ T) := fun h' => hz ((hc x).mpr (.inl h'.1))
    have t := hod x
    rw [hq',if_pos h,if_neg hnot] at t
    change d (old x) + 1 = _ at t
    omega
  have hbnon : ¬ O b.val b.val := fun h => separate_absolutes hu h b.property.symm ((hc b).mpr (.inr hbT))
  have hbd := hod b
  rw [hq',if_neg hbnon,if_neg (fun h => hbS h.1)] at hbd
  change d (old b) + 0 = _ at hbd
  change d v + d w < d low + d (old b) ↔ _
  constructor
  · intro h
    have cheapOld (x : Remaining u) (he : d low + d (old x) < d low + d (old b)) : O x.val x.val := by
      by_contra hnot
      have := hnabs x hnot
      omega
    rcases v with _|(_|a) <;> rcases w with _|(_|b')
    · exact (hne rfl).elim
    · exact (hmiss trivial).elim
    · exact ⟨b', cheapOld b' h, .inl ⟨rfl,rfl⟩⟩
    · exact (hmiss trivial).elim
    · exact (hne rfl).elim
    · change d high + d (old b') < _ at h
      have := hgen b'
      omega
    · change d (old a) + d low < _ at h
      exact ⟨a,cheapOld a (by omega),.inr ⟨rfl,rfl⟩⟩
    · change d (old a) + d high < _ at h
      have := hgen a
      omega
    · change d (old a) + d (old b') < _ at h
      have := hgen a
      have := hgen b'
      omega
  · rintro ⟨x,hx,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> have := habs x hx <;> omega

private theorem reverse_count {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) :
    (threePaths G a b).card = (threePaths G b a).card := by
  apply card_bij (fun p _ => p.swap)
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := (mem_filter_univ _).mp hp
    exact (mem_filter_univ _).mpr ⟨G.adj_symm h₃,G.adj_symm h₂,G.adj_symm h₁⟩
  · intro p _ t _ h
    exact Prod.swap_injective h
  · intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := (mem_filter_univ _).mp hp
    exact ⟨p.swap,(mem_filter_univ _).mpr ⟨G.adj_symm h₃,G.adj_symm h₂,G.adj_symm h₁⟩,rfl⟩

/-- Every cheaper replacement has the same number of three-edge paths.
In particular that number is at least m-1, independently of the partition
of the old neighbors and of the deleted cycle edge. -/
theorem cheaper_paths [Finite K] {m : ℕ} (hm : 2 ≤ m) (hq : Nat.card K = 2*m)
    (hu : O u u) (hs : S.card = m) (ht : T.card = m+1)
    (hc : ∀ z : Remaining u, O u z.val ↔ z ∈ S ∨ z ∈ T)
    {b : Remaining u} (hbS : b ∉ S) (hbT : b ∈ T) (v w : Vertex u)
    (hne : v ≠ w) (hmiss : ¬(split S T).Adj v w)
    (hcheap : (split S T).degree v + (split S T).degree w <
        (split S T).degree low + (split S T).degree (old b)) :
    let c := (threePaths (split S T) v w).card
    c + (if oldNucleus hu ∈ S then 1 else 0) = m + (if oldNucleus hu ∈ T then 1 else 0) ∧
      m-1 ≤ c ∧ c ≤ m+1 := by
  have hs' (z : Remaining u) (hz : z ∈ S) := (hc z).mpr (.inl hz)
  have ht' (z : Remaining u) (hz : z ∈ T) := (hc z).mpr (.inr hz)
  obtain ⟨x,hx,hpos⟩ := (cheaper_iff hm hq hu hs ht hc hbS hbT v w hne hmiss).mp hcheap
  have hpath : (threePaths (split S T) v w).card =
      (S.erase (oldNucleus hu)).card + (if oldNucleus hu ∈ T then 1 else 0) := by
    rcases hpos with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact path_count hu hx hs' ht'
    · exact (reverse_count _ _ _).trans (path_count hu hx hs' ht')
  have hE := erase_account S (oldNucleus hu)
  rw [hs] at hE
  dsimp only
  rw [hpath]
  split_ifs at * <;> omega

/-- There are exactly q cheaper replacement edges. Each is represented once
by its endpoint distinct from the first split vertex. -/
theorem number_of_cheaper_targets [Finite K] {m : ℕ} (hm : 2 ≤ m) (hq : Nat.card K = 2*m)
    (hu : O u u) (hs : S.card = m) (ht : T.card = m+1)
    (hc : ∀ z : Remaining u, O u z.val ↔ z ∈ S ∨ z ∈ T)
    {b : Remaining u} (hbS : b ∉ S) (hbT : b ∈ T) :
    (univ.filter fun w : Vertex u => low ≠ w ∧ ¬(split S T).Adj low w ∧
      (split S T).degree low + (split S T).degree w <
        (split S T).degree low + (split S T).degree (old b)).card = Nat.card K := by
  let A := univ.filter fun x : Remaining u => O x.val x.val
  have targets : (univ.filter fun w : Vertex u => low ≠ w ∧ ¬(split S T).Adj low w ∧
      (split S T).degree low + (split S T).degree w <
        (split S T).degree low + (split S T).degree (old b)) = A.image old := by
    ext w
    rw [mem_filter_univ, mem_image]
    constructor
    · rintro ⟨hne,hn,hlt⟩
      obtain ⟨x,hx,hpos⟩ := (cheaper_iff hm hq hu hs ht hc hbS hbT low w hne hn).mp hlt
      rcases hpos with h | h
      · exact ⟨x,(mem_filter_univ _).mpr hx,h.2.symm⟩
      · exact (hne h.1.symm).elim
    · rintro ⟨x,hx,rfl⟩
      have ha : O x.val x.val := by simpa only [A,mem_filter_univ] using hx
      have hne : low ≠ old x := by simp [low,old]
      have hnon : ¬(split S T).Adj low (old x) :=
        fun h => separate_absolutes hu ha x.property.symm ((hc x).mpr (.inl h))
      exact ⟨hne,hnon,(cheaper_iff hm hq hu hs ht hc hbS hbT low (old x) hne hnon).mpr
        ⟨x,ha,.inl ⟨rfl,rfl⟩⟩⟩
  let L := univ.filter fun x : Point K => O x (nucleus K)
  have he : A.image Subtype.val = L.erase u := by
    ext w
    simp only [A,L,mem_image,mem_filter_univ,mem_erase]
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨x.property,(absolute_iff _).mp hx⟩
    · rintro ⟨hw,h⟩; exact ⟨⟨w,hw⟩,(absolute_iff _).mpr h,rfl⟩
  have hL : L.card = Nat.card K + 1 :=
    (polar_line_size (nucleus K)).trans (congrArg (· + 1) (order_eq_card (K := K)))
  have hd := card_erase_add_one (show u ∈ L from (mem_filter_univ _).mpr ((absolute_iff _).mp hu))
  rw [← he, card_image_of_injective _ Subtype.val_injective, hL] at hd
  have hinj : Function.Injective (old (u := u)) := fun _ _ h => Option.some.inj (Option.some.inj h)
  rw [targets, card_image_of_injective _ hinj]
  omega

omit [CharP K 2] in
/-- In the intact split, a missing edge to an old neighbor on the other
side closes one path through each shared neighbor. This describes the paths
themselves, including the common terminal edge which would destroy all of
them if deleted. -/
theorem paths_to_exclusive {x : Remaining u} (hu : O u u) (hx : x ∈ T) (hxn : x ∉ S)
    (hS : ∀ z ∈ S, O u z.val) (hT : ∀ z ∈ T, O u z.val) :
    threePaths (split S T) low (old x) = (S ∩ T).image (fun z => (old z,high)) := by
  have hux := hT x hx
  have independent {z : Remaining u} (hz : O u z.val) : ¬O z.val x.val := by
    intro h
    have he : x.val = u := (unique_polar u z.val z.property.symm).unique
      ⟨hux,h⟩ ⟨hu,Projectivization.orthogonal_comm.mp hz⟩
    exact x.property he
  have noOld {z w : Remaining u} (hz : z ∈ S) (hzw : O z.val w.val) (hwx : O w.val x.val) : False := by
    have hzx : z ≠ x := fun h => hxn (h ▸ hz)
    have he : w.val = u := (unique_polar z.val x.val (fun h => hzx (Subtype.ext h))).unique
      ⟨hzw,Projectivization.orthogonal_comm.mp hwx⟩
      ⟨Projectivization.orthogonal_comm.mp (hS z hz),Projectivization.orthogonal_comm.mp hux⟩
    exact w.property he
  ext p
  rcases p with ⟨a,b⟩
  rw [threePaths,mem_filter_univ,mem_image]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    rcases a with _|(_|z)
    · exact h₁.elim
    · rcases b with _|(_|w)
      · exact (hxn h₃).elim
      · exact h₂.elim
      · exact (independent (hT w h₂) h₃.2).elim
    · rcases b with _|(_|w)
      · exact (hxn h₃).elim
      · exact ⟨z,mem_inter.mpr ⟨h₁,h₂⟩,rfl⟩
      · exact (noOld h₁ h₂.2 h₃.2).elim
  · rintro ⟨z,hz,hp⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact ⟨(mem_inter.mp hz).1,(mem_inter.mp hz).2,hx⟩

omit [CharP K 2] [Fintype (Point K)] in
theorem delete_shared (S T : Finset (Remaining u)) (b : Remaining u) :
    (split S T).deleteEdges {s(low,old b)} = split (S.erase b) T := by
  ext v w
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  rcases v with _|(_|v) <;> rcases w with _|(_|w) <;>
    simp [split,adjacent,low,old,mem_erase,and_comm]

/-- Delete a shared edge from the balanced polarity split with q = 2m.
There are q cheaper replacements, all incident to the first split vertex.
When q ≥ 8 each of them closes at least three length-three paths. -/
theorem cycle_edge_exchange [Finite K] {m : ℕ} (hm : 4 ≤ m) (hq : Nat.card K = 2*m)
    (hu : O u u) (hs : S.card = m+1) (ht : T.card = m+1)
    (hc : ∀ z : Remaining u, O u z.val ↔ z ∈ S ∨ z ∈ T)
    {b : Remaining u} (hbS : b ∈ S) (hbT : b ∈ T) :
    let F := split (S.erase b) T
    (split S T).deleteEdges {s(low,old b)} = F ∧
    (univ.filter fun w : Vertex u => low ≠ w ∧ ¬F.Adj low w ∧
      F.degree low + F.degree w < F.degree low + F.degree (old b)).card = Nat.card K ∧
    ∀ v w : Vertex u, v ≠ w → ¬F.Adj v w →
      F.degree v + F.degree w < F.degree low + F.degree (old b) →
        3 ≤ (threePaths F v w).card := by
  have hs' := card_erase_add_one hbS
  rw [hs] at hs'
  have he : (S.erase b).card = m := by omega
  have hc' (z : Remaining u) : O u z.val ↔ z ∈ S.erase b ∨ z ∈ T := by
    rw [hc z,mem_erase]
    by_cases hz : z = b
    · subst z; simp [hbT]
    · simp [hz]
  have hm' : 2 ≤ m := by omega
  refine ⟨delete_shared S T b,number_of_cheaper_targets hm' hq hu he ht hc' (notMem_erase _ _) hbT,?_⟩
  intro v w hn hmiss hcheaper
  have h := (cheaper_paths hm' hq hu he ht hc' (notMem_erase _ _) hbT v w hn hmiss hcheaper).2.1
  omega

private def originalPoint : Vertex u → Point K
  | some (some z) => z.val
  | _ => u

omit [CharP K 2] [Fintype (Point K)] in
private theorem old_middle {z y : Remaining u} (hzy : z.val ≠ y.val)
    (hmiss : ¬O z.val y.val) (hu : ¬(O z.val u ∧ O y.val u)) :
    ∃ w : Remaining u, (split S T).Adj (old z) (old w) ∧ (split S T).Adj (old w) (old y) := by
  obtain ⟨v,hv,_⟩ := unique_polar z.val y.val hzy
  have hvu : v ≠ u := fun e => hu (e ▸ hv)
  refine ⟨⟨v,hvu⟩,⟨?_,hv.1⟩,⟨?_,Projectivization.orthogonal_comm.mp hv.2⟩⟩
  · intro e
    have he : z.val = v := congrArg Subtype.val e
    exact hmiss (he.symm ▸ Projectivization.orthogonal_comm.mp hv.2)
  · intro e
    have he : v = y.val := congrArg Subtype.val e
    exact hmiss (he ▸ hv.1)

private theorem erase_lower {I : Type*} [DecidableEq I] (B : Finset I) (z : I) :
    B.card ≤ (B.erase z).card + 1 := by
  have h := erase_account B z
  split at h <;> omega

omit [CharP K 2] in
/-- Every missing pair of old points has at least q−3 three-edge paths,
even when only paths through old points are used in the construction. -/
theorem old_pair_paths [Finite K] (S T : Finset (Remaining u)) (x y : Remaining u)
    (hne : x ≠ y) (hmiss : ¬(split S T).Adj (old x) (old y)) :
    Nat.card K ≤ (threePaths (split S T) (old x) (old y)).card + 3 := by
  have hxy : ¬O x.val y.val := fun h => hmiss ⟨hne,h⟩
  obtain ⟨c,_,hc⟩ := unique_polar x.val y.val (fun e => hne (Subtype.ext e))
  obtain ⟨j,_,hj⟩ := unique_polar x.val u x.property
  let L := univ.filter fun z : Point K => O z x.val
  let B := (((L.erase x.val).erase c).erase u).erase j
  have lower : B.card ≤ (threePaths (split S T) (old x) (old y)).card := by
    apply card_le_card_of_surjOn (fun p => originalPoint p.1)
    intro z hz
    obtain ⟨hzj,hzu,hzc,hzx,hL⟩ := (show z ≠ j ∧ z ≠ u ∧ z ≠ c ∧ z ≠ x.val ∧ O z x.val by
      simpa only [B,L,mem_coe,mem_erase,mem_filter_univ] using hz)
    have hxz := Projectivization.orthogonal_comm.mp hL
    have hzy : z ≠ y.val := fun e => hxy (e ▸ hxz)
    have hno : ¬O z y.val := fun h => hzc (hc z ⟨hxz,Projectivization.orthogonal_comm.mp h⟩)
    have hnu : ¬O z u := fun h => hzj (hj z ⟨hxz,Projectivization.orthogonal_comm.mp h⟩)
    let v : Remaining u := ⟨z,hzu⟩
    obtain ⟨w,hvw,hwy⟩ := old_middle (S := S) (T := T) (z := v) (y := y) hzy hno (fun h => hnu h.1)
    refine ⟨(old v,old w),(mem_filter_univ _).mpr ⟨⟨?_,hxz⟩,hvw,hwy⟩,rfl⟩
    exact fun e => hzx (congrArg Subtype.val e).symm
  have hL : L.card = Nat.card K + 1 := (polar_line_size x.val).trans (by rw [order_eq_card])
  have e₁ := erase_lower L x.val
  have e₂ := erase_lower (L.erase x.val) c
  have e₃ := erase_lower ((L.erase x.val).erase c) u
  have e₄ := erase_lower (((L.erase x.val).erase c).erase u) j
  dsimp only [B] at lower
  omega

omit [CharP K 2] in
/-- For a point outside the original neighborhood of u, all but at most
one first neighbor on the chosen side supply an old three-edge path. -/
theorem outside_paths (S T : Finset (Remaining u)) (x : Remaining u)
    (hout : ¬O u x.val) (hS : ∀ z ∈ S, O u z.val) :
    S.card ≤ (threePaths (split S T) low (old x)).card + 1 := by
  obtain ⟨c,_,hc⟩ := unique_polar u x.val x.property.symm
  let L := S.image Subtype.val
  have lower : (L.erase c).card ≤ (threePaths (split S T) low (old x)).card := by
    apply card_le_card_of_surjOn (fun p => originalPoint p.1)
    intro z hz
    obtain ⟨hzc,hzL⟩ := mem_erase.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hzL
    have huv := hS v hv
    have hvx : v.val ≠ x.val := fun e => hout (e ▸ huv)
    have hno : ¬O v.val x.val := fun h => hzc (hc v.val ⟨huv,Projectivization.orthogonal_comm.mp h⟩)
    obtain ⟨w,hvw,hwx⟩ := old_middle (S := S) (T := T) hvx hno
      (fun h => hout (Projectivization.orthogonal_comm.mp h.2))
    exact ⟨(old v,old w),(mem_filter_univ _).mpr ⟨hv,hvw,hwx⟩,rfl⟩
  have he := erase_lower L c
  have hL : L.card = S.card := card_image_of_injective _ Subtype.val_injective
  omega

open SimpleGraph

private def squareOfCommon {V : Type*} (G : SimpleGraph V) {a b r t : V}
    (hab : a ≠ b) (hrt : r ≠ t) (har : G.Adj a r) (hrb : G.Adj r b)
    (hat : G.Adj a t) (htb : G.Adj t b) : (cycleGraph 4).Copy G := by
  let f : Fin 4 → V := ![a,r,b,t]
  refine ⟨⟨f,?_⟩,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact har
      | exact hrb
      | exact hat
      | exact htb
      | exact har.symm
      | exact hrb.symm
      | exact hat.symm
      | exact htb.symm
      | exfalso; revert hij; decide
  · have h₁ := har.ne
    have h₂ := hrb.ne
    have h₃ := hat.ne
    have h₄ := htb.ne
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]

private theorem small_common {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.copyCount (cycleGraph 4) ≤ 1) {a b : V} (hab : a ≠ b) :
    (middle G a b).card ≤ 2 := by
  by_contra! h
  obtain ⟨r,t,z,hr,ht,hz,hrt,hrz,htz⟩ := two_lt_card_iff.mp h
  obtain ⟨har,hrb⟩ := (mem_filter_univ _).mp hr
  obtain ⟨hat,htb⟩ := (mem_filter_univ _).mp ht
  obtain ⟨haz,hzb⟩ := (mem_filter_univ _).mp hz
  let C := squareOfCommon G hab hrt har hrb hat htb
  let D := squareOfCommon G hab hrz har hrb haz hzb
  have hCD : C.toSubgraph ≠ D.toSubgraph := by
    intro he
    have htC : t ∈ C.toSubgraph.verts := ⟨3,trivial,rfl⟩
    rw [he] at htC
    obtain ⟨i,_,hi⟩ := htC
    have h₁ := hat.ne
    have h₂ := htb.ne
    fin_cases i <;> change _ = t at hi <;> simp_all [D,squareOfCommon]
  let := Fintype.ofFinite {f : cycleGraph 4 →g G // Function.Injective f}
  rw [copyCount_eq_card_image_copyToSubgraph] at hc
  have htwo := one_lt_card.mpr
    ⟨_,mem_image_of_mem _ (mem_univ C),_,mem_image_of_mem _ (mem_univ D),hCD⟩
  omega

private theorem mem_threePaths {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V} {p : V × V} :
    p ∈ threePaths G a b ↔ G.Adj a p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 b := mem_filter_univ _

private theorem uses_deleted {V : Type*} [Fintype V] (G : SimpleGraph V) {a b d e : V}
    (hz : (threePaths (G.deleteEdges {s(d,e)}) a b).card = 0)
    {z w : V} (h₁ : G.Adj a z) (h₂ : G.Adj z w) (h₃ : G.Adj w b) :
    s(a,z) = s(d,e) ∨ s(z,w) = s(d,e) ∨ s(w,b) = s(d,e) := by
  by_contra! hn
  have pos : (threePaths (G.deleteEdges {s(d,e)}) a b).Nonempty := by
    refine ⟨(z,w),?_⟩
    rw [mem_threePaths]
    simpa only [deleteEdges_adj,Set.mem_singleton_iff] using
      And.intro (And.intro h₁ hn.1) (And.intro (And.intro h₂ hn.2.1) (And.intro h₃ hn.2.2))
  exact (card_pos.mpr pos).ne' hz

private theorem cut_start {V : Type*} [Fintype V] (G : SimpleGraph V) {a b d : V}
    (hc : G.copyCount (cycleGraph 4) ≤ 1) (hab : a ≠ b) (hmiss : ¬G.Adj a b)
    (had : G.Adj a d) (hz : (threePaths (G.deleteEdges {s(a,d)}) a b).card = 0) :
    (threePaths G a b).card ≤ 2 := by
  have hdb : d ≠ b := fun e => hmiss (e ▸ had)
  have sub : threePaths G a b ⊆ (middle G d b).image (fun w => (d,w)) := by
    rintro ⟨z,w⟩ hp
    obtain ⟨h₁,h₂,h₃⟩ := (mem_filter_univ _).mp hp
    have hu := uses_deleted G hz h₁ h₂ h₃
    simp only [Sym2.eq_iff] at hu
    have hza := h₁.ne.symm
    have hwa : w ≠ a := fun e => hmiss (e ▸ h₃)
    have he : z = d := by grind
    subst z
    exact mem_image.mpr ⟨w,(mem_filter_univ _).mpr ⟨h₂,h₃⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (small_common G hc hdb))

/-- In a graph with at most one four-cycle, a missing pair with at least
three three-edge paths still has a path after any one edge is removed. -/
theorem survives_one_deletion {V : Type*} [Fintype V] (G : SimpleGraph V) {a b d e : V}
    (hc : G.copyCount (cycleGraph 4) ≤ 1) (hab : a ≠ b) (hmiss : ¬G.Adj a b)
    (hde : G.Adj d e) (hpaths : 3 ≤ (threePaths G a b).card) :
    (threePaths (G.deleteEdges {s(d,e)}) a b).Nonempty := by
  by_contra hn
  have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
  have hd : (threePaths G a b).card ≤ 2 := by
    by_cases had : a = d
    · subst d; exact cut_start G hc hab hmiss hde hz
    by_cases hae : a = e
    · subst e; rw [Sym2.eq_swap (a := d) (b := a)] at hz
      exact cut_start G hc hab hmiss hde.symm hz
    by_cases hbd : b = d
    · subst d; rw [reverse_count] at hz ⊢
      exact cut_start G hc hab.symm (fun h => hmiss h.symm) hde hz
    by_cases hbe : b = e
    · subst e; rw [Sym2.eq_swap (a := d) (b := b),reverse_count] at hz
      rw [reverse_count]
      exact cut_start G hc hab.symm (fun h => hmiss h.symm) hde.symm hz
    have sub : threePaths G a b ⊆ {(d,e),(e,d)} := by
      rintro ⟨z,w⟩ hp
      obtain ⟨h₁,h₂,h₃⟩ := (mem_filter_univ _).mp hp
      have hu := uses_deleted G hz h₁ h₂ h₃
      simp only [Sym2.eq_iff] at hu
      simp only [mem_insert,mem_singleton,Prod.mk.injEq]
      grind
    exact (card_le_card sub).trans card_le_two
  omega

private theorem degree_as_ncard {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = (G.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm

omit [CharP K 2] in
/-- With two or more shared neighbors, transferring a private neighbor can
avoid closing a new square only by removing its edge to the opposite
split vertex. Equal initial center degrees make this transfer more costly. -/
theorem private_transfer {x : Remaining u} (hu : O u u) (hx : x ∈ T) (hxn : x ∉ S)
    (hS : ∀ z ∈ S, O u z.val) (hT : ∀ z ∈ T, O u z.val)
    (hshared : 2 ≤ (S ∩ T).card) (hbal : S.card = T.card) (d e : Vertex u) :
    let G := split S T
    let F := G.deleteEdges {s(d,e)}
    ((threePaths F low (old x)).card = 0 ↔ s(d,e) = s(high,old x)) ∧
    ((threePaths F low (old x)).card = 0 →
      F.degree d + F.degree e + 1 = F.degree low + F.degree (old x)) := by
  dsimp only
  let G := split S T
  have force (hz : (threePaths (G.deleteEdges {s(d,e)}) low (old x)).card = 0) :
      s(d,e) = s(high,old x) := by
    obtain ⟨r,hr,t,ht,hrt⟩ := one_lt_card.mp hshared
    by_contra hn
    have side {z : Remaining u} (hz' : z ∈ S ∩ T) :
        s(low,old z) = s(d,e) ∨ s(old z,high) = s(d,e) := by
      have h := uses_deleted G hz (a := low) (b := old x) (z := old z) (w := high)
        (mem_inter.mp hz').1 (mem_inter.mp hz').2 hx
      exact h.elim Or.inl (fun h' => h'.elim Or.inr (fun h'' => (hn h''.symm).elim))
    have hr' := side hr
    have ht' := side ht
    simp only [Sym2.eq_iff,low,old,high] at hr' ht'
    grind
  refine ⟨⟨force,?_⟩,?_⟩
  · intro he
    rw [he,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨z,w⟩ hp
    rw [mem_threePaths] at hp
    have h₁ := deleteEdges_adj.mp hp.1
    have h₂ := deleteEdges_adj.mp hp.2.1
    have h₃ := deleteEdges_adj.mp hp.2.2
    have horig : (z,w) ∈ threePaths G low (old x) :=
      (mem_filter_univ _).mpr ⟨h₁.1,h₂.1,h₃.1⟩
    rw [show G = split S T from rfl,paths_to_exclusive hu hx hxn hS hT] at horig
    obtain ⟨v,_,hp⟩ := mem_image.mp horig
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact h₃.2 rfl
  · intro hz
    have he := force hz
    have del : (split S T).deleteEdges {s(high,old x)} = split S (T.erase x) := by
      ext v w
      rw [deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff]
      rcases v with _|(_|v) <;> rcases w with _|(_|w) <;>
        simp [split,adjacent,high,old,mem_erase,and_comm]
    rw [he,del]
    have ⟨hlo,hhi⟩ := split_degrees S (T.erase x)
    have hc := card_erase_add_one hx
    simp only [degree_as_ncard] at hlo hhi ⊢
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [hlo,hhi,hbal,← hc] <;> omega

omit [CharP K 2] in
/-- For an arbitrary deleted edge, an old nonedge between two old points
still has a path of length three. A missing edge from the first center
also still has a path if it is cheaper than restoring the deleted edge.
The first center may be chosen by ordering the two parts of the split. -/
theorem balanced_exchange [Finite K] {m : ℕ} (hm : 4 ≤ m) (hq : Nat.card K = 2*m)
    (hu : O u u) (hs : S.card = m+1) (ht : T.card = m+1)
    (hc : ∀ z : Remaining u, O u z.val ↔ z ∈ S ∨ z ∈ T)
    (hshared : 2 ≤ (S ∩ T).card) (hsquare : (split S T).copyCount (cycleGraph 4) ≤ 1)
    {d e : Vertex u} (hedge : (split S T).Adj d e) :
    let G := split S T
    let F := G.deleteEdges {s(d,e)}
    (∀ x y : Remaining u, x ≠ y → ¬G.Adj (old x) (old y) →
      (threePaths F (old x) (old y)).Nonempty) ∧
    (∀ x : Remaining u, ¬G.Adj low (old x) →
      F.degree low + F.degree (old x) < F.degree d + F.degree e →
      (threePaths F low (old x)).Nonempty) := by
  dsimp only
  constructor
  · intro x y hne hn
    have hp := old_pair_paths S T x y hne hn
    apply survives_one_deletion _ hsquare _ hn hedge (by omega)
    exact fun h => hne (Option.some.inj (Option.some.inj h))
  · intro x hn hcheap
    have hS : ∀ z ∈ S, O u z.val := fun z hz => (hc z).mpr (.inl hz)
    have hT : ∀ z ∈ T, O u z.val := fun z hz => (hc z).mpr (.inr hz)
    by_cases hx : O u x.val
    · have hxn : x ∉ S := hn
      have hxt := ((hc x).mp hx).resolve_left hxn
      have he := (private_transfer hu hxt hxn hS hT hshared (hs.trans ht.symm) d e).2
      by_contra hz
      have hzero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hz)
      have hcost := he hzero
      omega
    · have hp := outside_paths S T x hx hS
      exact survives_one_deletion _ hsquare (by simp [low,old]) hn hedge (by omega)

#print axioms absolute_iff
#print axioms path_count
#print axioms order_eq_card
#print axioms cheaper_iff
#print axioms cheaper_paths
#print axioms number_of_cheaper_targets
#print axioms paths_to_exclusive
#print axioms delete_shared
#print axioms cycle_edge_exchange
#print axioms old_pair_paths
#print axioms outside_paths
#print axioms survives_one_deletion
#print axioms private_transfer
#print axioms balanced_exchange
end
end Erdos60PolaritySplit
