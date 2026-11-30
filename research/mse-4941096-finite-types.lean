import Mathlib

/-!
# Finite-type consequences of exact neighborhood equality

Original problem: Archr, MSE 4941096 (2024), CC BY-SA 4.0.
https://math.stackexchange.com/questions/4941096/is-there-a-digraph-with-these-3-properties
R2 H2 context credited to @DavidAGRG.

The projection/cardinality idea is credited to @thehalvo's 2026-11-30 parent
note on lifts of regular tournaments. Here the counting statement is formulated
for any finite-outdegree tight base, with no regularity or tournament hypothesis.
The later potential calculation concerns complete connections between fibers.
None of these conditional structural results is claimed to solve H2.
-/

namespace DigraphFiniteTypes

variable {V : Type*} [DecidableEq V]

def baseSecond (out : V → Finset V) (v : V) : Finset V :=
  (out v).biUnion out \ out v

def firstEndpoints (out : V → Finset V) (label : V → V → ℤ) (v : V) : Finset (V × ℤ) :=
  (out v).image (fun w => (w, label v w))

def twoEndpoints (out : V → Finset V) (label : V → V → ℤ) (v : V) : Finset (V × ℤ) :=
  (out v).biUnion (fun w => (out w).image (fun u => (u, label v w + label w u)))

def endpoints (out : V → Finset V) (label : V → V → ℤ) (v : V) : Finset (V × ℤ) :=
  firstEndpoints out label v ∪ twoEndpoints out label v

def liftOut (out : V → Finset V) (label : V → V → ℤ) (x : V × ℤ) : Finset (V × ℤ) :=
  (out x.1).image (fun y => (y, x.2 + label x.1 y))

theorem liftOut_zero (out : V → Finset V) (label : V → V → ℤ) (v : V) :
    liftOut out label (v, 0) = firstEndpoints out label v := by
  simp [liftOut, firstEndpoints]

theorem liftOut_two_zero (out : V → Finset V) (label : V → V → ℤ) (v : V) :
    (liftOut out label (v, 0)).biUnion (liftOut out label) = twoEndpoints out label v := by
  ext x
  simp only [liftOut, twoEndpoints, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨⟨w, k⟩, ⟨y, hy, he⟩, u, hu, hx⟩
    have hyw : y = w := congrArg Prod.fst he
    have hyk : label v y = k := by simpa using congrArg Prod.snd he
    subst w
    subst k
    exact ⟨y, hy, u, hu, hx⟩
  · rintro ⟨w, hw, u, hu, hx⟩
    exact ⟨(w, label v w), ⟨w, hw, by simp⟩, u, hu, hx⟩

def RouteCoherent (out : V → Finset V) (label : V → V → ℤ) : Prop :=
  (∀ v w u, w ∈ out v → u ∈ out w → u ∈ out v →
    label v w + label w u = label v u) ∧
  (∀ v w w' u, w ∈ out v → u ∈ out w → w' ∈ out v → u ∈ out w' →
    label v w + label w u = label v w' + label w' u)

theorem firstEndpoints_card (out : V → Finset V) (label : V → V → ℤ) (v : V) :
    (firstEndpoints out label v).card = (out v).card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact congrArg Prod.fst h

theorem project_endpoints (out : V → Finset V) (label : V → V → ℤ) (v : V) :
    (endpoints out label v).image Prod.fst = out v ∪ (out v).biUnion out := by
  ext x
  simp only [endpoints, firstEndpoints, twoEndpoints, Finset.mem_image,
    Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨u, z⟩, hu | hu, rfl⟩
    · obtain ⟨w, hw, he⟩ := hu
      have : w = u := congrArg Prod.fst he
      exact Or.inl (this ▸ hw)
    · obtain ⟨w, hw, y, hy, he⟩ := hu
      have : y = u := congrArg Prod.fst he
      exact Or.inr ⟨w, hw, this ▸ hy⟩
  · rintro (hx | ⟨w, hw, hx⟩)
    · exact ⟨(x, label v x), Or.inl ⟨x, hx, rfl⟩, rfl⟩
    · exact ⟨(x, label v w + label w x), Or.inr ⟨w, hw, x, hx, rfl⟩, rfl⟩

/-- If both the base and its integer lift are tight at v, projecting all
one- and two-step endpoints is injective. The base need not be regular. -/
theorem projection_injective_of_tight (out : V → Finset V) (label : V → V → ℤ) (v : V)
    (hbase : (out v).card = (baseSecond out v).card)
    (hlift : (firstEndpoints out label v).card =
      (twoEndpoints out label v \ firstEndpoints out label v).card) :
    Set.InjOn Prod.fst (endpoints out label v : Set (V × ℤ)) := by
  have hfirst := firstEndpoints_card out label v
  have hcount := Finset.card_sdiff_add_card (twoEndpoints out label v) (firstEndpoints out label v)
  rw [Finset.union_comm] at hcount
  have hbaseCount := Finset.card_sdiff_add_card ((out v).biUnion out) (out v)
  rw [Finset.union_comm] at hbaseCount
  change (baseSecond out v).card + (out v).card =
    (out v ∪ (out v).biUnion out).card at hbaseCount
  have he : ((endpoints out label v).image Prod.fst).card = (endpoints out label v).card := by
    rw [project_endpoints]
    change (out v ∪ (out v).biUnion out).card =
      (firstEndpoints out label v ∪ twoEndpoints out label v).card
    omega
  exact Finset.card_image_iff.mp he

theorem direct_two_label_eq (out : V → Finset V) (label : V → V → ℤ)
    (v w u : V)
    (hbase : (out v).card = (baseSecond out v).card)
    (hlift : (firstEndpoints out label v).card =
      (twoEndpoints out label v \ firstEndpoints out label v).card)
    (hvw : w ∈ out v) (hwu : u ∈ out w) (hvu : u ∈ out v) :
    label v w + label w u = label v u := by
  have hinj := projection_injective_of_tight out label v hbase hlift
  have htwo : (u, label v w + label w u) ∈ endpoints out label v :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨w, hvw, Finset.mem_image.mpr ⟨u, hwu, rfl⟩⟩)
  have hfirst : (u, label v u) ∈ endpoints out label v :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hvu, rfl⟩)
  exact congrArg Prod.snd (hinj htwo hfirst rfl)

theorem two_two_label_eq (out : V → Finset V) (label : V → V → ℤ)
    (v w w' u : V)
    (hbase : (out v).card = (baseSecond out v).card)
    (hlift : (firstEndpoints out label v).card =
      (twoEndpoints out label v \ firstEndpoints out label v).card)
    (hvw : w ∈ out v) (hwu : u ∈ out w) (hvw' : w' ∈ out v) (hw'u : u ∈ out w') :
    label v w + label w u = label v w' + label w' u := by
  have hinj := projection_injective_of_tight out label v hbase hlift
  have htwo : (u, label v w + label w u) ∈ endpoints out label v :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨w, hvw, Finset.mem_image.mpr ⟨u, hwu, rfl⟩⟩)
  have htwo' : (u, label v w' + label w' u) ∈ endpoints out label v :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨w', hvw', Finset.mem_image.mpr ⟨u, hw'u, rfl⟩⟩)
  exact congrArg Prod.snd (hinj htwo htwo' rfl)

theorem projection_injective_of_coherent (out : V → Finset V) (label : V → V → ℤ)
    (hcoh : RouteCoherent out label) (v : V) :
    Set.InjOn Prod.fst (endpoints out label v : Set (V × ℤ)) := by
  intro x hx y hy he
  rcases Finset.mem_union.mp hx with hx | hx <;>
    rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    change a = b at he
    subst b
    rfl
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    change a = b at he
    subst b
    have hl := hcoh.1 v w a hw hb ha
    simp [hl]
  · obtain ⟨w, hw, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    change a = b at he
    subst b
    have hl := hcoh.1 v w a hw ha hb
    simp [hl]
  · obtain ⟨w, hw, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w', hw', hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    change a = b at he
    subst b
    have hl := hcoh.2 v w w' a hw ha hw' hb
    simp [hl]

/-- For a tight base, tightness of the integer lift is exactly a finite system
of homogeneous linear route identities. No regularity assumption is needed. -/
theorem tight_lift_iff_routeCoherent (out : V → Finset V) (label : V → V → ℤ)
    (hbase : ∀ v, (out v).card = (baseSecond out v).card) :
    (∀ v, (liftOut out label (v, 0)).card =
      ((liftOut out label (v, 0)).biUnion (liftOut out label) \
        liftOut out label (v, 0)).card) ↔ RouteCoherent out label := by
  simp only [liftOut_two_zero]
  simp only [liftOut_zero]
  constructor
  · intro h
    exact ⟨fun v w u => direct_two_label_eq out label v w u (hbase v) (h v),
      fun v w w' u => two_two_label_eq out label v w w' u (hbase v) (h v)⟩
  · intro h v
    have hi := Finset.card_image_of_injOn (projection_injective_of_coherent out label h v)
    rw [project_endpoints] at hi
    have hfirst := firstEndpoints_card out label v
    have hcount := Finset.card_sdiff_add_card (twoEndpoints out label v) (firstEndpoints out label v)
    rw [Finset.union_comm] at hcount
    have hbaseCount := Finset.card_sdiff_add_card ((out v).biUnion out) (out v)
    rw [Finset.union_comm] at hbaseCount
    change (baseSecond out v).card + (out v).card =
      (out v ∪ (out v).biUnion out).card at hbaseCount
    change (out v ∪ (out v).biUnion out).card =
      (firstEndpoints out label v ∪ twoEndpoints out label v).card at hi
    have ht := hbase v
    omega

private def shiftLevel (k : ℤ) (x : V × ℤ) : V × ℤ := (x.1, k + x.2)

omit [DecidableEq V] in
private theorem shiftLevel_injective (k : ℤ) : Function.Injective (shiftLevel (V := V) k) := by
  rintro ⟨v, a⟩ ⟨w, b⟩ h
  have hv := congrArg Prod.fst h
  have hab := congrArg Prod.snd h
  change v = w at hv
  change k + a = k + b at hab
  have : a = b := by omega
  simp [hv, this]

private theorem liftOut_level (out : V → Finset V) (label : V → V → ℤ) (v : V) (k : ℤ) :
    liftOut out label (v, k) = (firstEndpoints out label v).image (shiftLevel k) := by
  simp [liftOut, firstEndpoints, Finset.image_image, Function.comp_def, shiftLevel]

private theorem liftOut_two_level (out : V → Finset V) (label : V → V → ℤ) (v : V) (k : ℤ) :
    (liftOut out label (v, k)).biUnion (liftOut out label) =
      (twoEndpoints out label v).image (shiftLevel k) := by
  simp [liftOut, twoEndpoints, Finset.image_biUnion, Finset.biUnion_image,
    Finset.image_image, Function.comp_def, shiftLevel, add_assoc]

theorem tight_lift_all_levels_iff_routeCoherent (out : V → Finset V) (label : V → V → ℤ)
    (hbase : ∀ v, (out v).card = (baseSecond out v).card) :
    (∀ x : V × ℤ, (liftOut out label x).card =
      ((liftOut out label x).biUnion (liftOut out label) \ liftOut out label x).card) ↔
      RouteCoherent out label := by
  constructor
  · intro h
    exact (tight_lift_iff_routeCoherent out label hbase).mp (fun v => h (v, 0))
  · intro h x
    obtain ⟨v, k⟩ := x
    have hzero := (tight_lift_iff_routeCoherent out label hbase).mpr h v
    simp only [liftOut_two_zero] at hzero
    simp only [liftOut_zero] at hzero
    rw [liftOut_two_level, liftOut_level,
      ← Finset.image_sdiff _ _ (shiftLevel_injective k)]
    simpa only [Finset.card_image_of_injective _ (shiftLevel_injective k)] using hzero

omit [DecidableEq V] in
/-- Complete inter-fiber connections force all label variation inside a fiber
to be a potential difference. Only length-two route identities are used.
The base needs an incoming and an outgoing arc at each vertex. -/
theorem exists_fiber_potential {I : Type*} (fiber : V → I) (rep : I → V)
    (hrep : ∀ i, fiber (rep i) = i) (R : I → I → Prop) (E : V → V → Prop)
    (hin : ∀ i, ∃ j, R j i) (hout : ∀ i, ∃ j, R i j)
    (hcross : ∀ x y, R (fiber x) (fiber y) → E x y)
    (label : V → V → ℤ)
    (htwo : ∀ x y y' z, E x y → E y z → E x y' → E y' z →
      label x y + label y z = label x y' + label y' z)
    (hdirect : ∀ x y z, E x y → E y z → E x z →
      label x y + label y z = label x z) :
    ∃ p : V → ℤ,
      (∀ i, p (rep i) = 0) ∧
      (∀ x y, R (fiber x) (fiber y) →
        label x y = label (rep (fiber x)) (rep (fiber y)) - p x + p y) ∧
      (∀ x y, E x y → fiber x = fiber y → label x y = p y - p x) := by
  classical
  choose pred hpred using hin
  choose succ hsucc using hout
  let p := fun x => label (rep (pred (fiber x))) x -
    label (rep (pred (fiber x))) (rep (fiber x))
  have hcol : ∀ x y, R (fiber x) (fiber y) →
      label x y - label x (rep (fiber y)) = p y := by
    intro x y hxy
    let a := rep (pred (fiber y))
    let z := rep (succ (fiber y))
    have hyz : E y z := hcross _ _ (by simpa [z, hrep] using hsucc (fiber y))
    have hrepz : E (rep (fiber y)) z := hcross _ _
      (by simpa [z, hrep] using hsucc (fiber y))
    have h1 := htwo x y (rep (fiber y)) z (hcross x y hxy) hyz
      (hcross _ _ (by simpa [hrep] using hxy)) hrepz
    have h2 := htwo a y (rep (fiber y)) z
      (hcross _ _ (by simpa [a, hrep] using hpred (fiber y))) hyz
      (hcross _ _ (by simpa [a, hrep] using hpred (fiber y))) hrepz
    dsimp [p, a] at *
    omega
  have hrow : ∀ x y, R (fiber x) (fiber y) →
      label x y - label (rep (fiber x)) y = -p x := by
    intro x y hxy
    let a := rep (pred (fiber x))
    have h := htwo a x (rep (fiber x)) y
      (hcross _ _ (by simpa [a, hrep] using hpred (fiber x))) (hcross _ _ hxy)
      (hcross _ _ (by simpa [a, hrep] using hpred (fiber x)))
      (hcross _ _ (by simpa [hrep] using hxy))
    dsimp [p, a] at *
    omega
  have hnormal : ∀ x y, R (fiber x) (fiber y) →
      label x y = label (rep (fiber x)) (rep (fiber y)) - p x + p y := by
    intro x y hxy
    have hc := hcol (rep (fiber x)) y (by simpa [hrep] using hxy)
    have hr := hrow x y hxy
    omega
  refine ⟨p, ?_, hnormal, ?_⟩
  · intro i
    simp [p, hrep]
  · intro x y hxy hf
    let z := rep (succ (fiber x))
    have hxz : R (fiber x) (fiber z) := by simpa [z, hrep] using hsucc (fiber x)
    have hyz : R (fiber y) (fiber z) := by simpa [hf] using hxz
    have he := hdirect x y z hxy (hcross _ _ hyz) (hcross _ _ hxz)
    have h1 := hnormal x z hxz
    have h2 := hnormal y z hyz
    rw [hf] at h1
    omega

omit [DecidableEq V] in
/-- A monotone normalized integer height prevents strong connectivity of a
voltage lift, independently of the size of its fibers. -/
theorem not_strong_lift_of_potential {E : V → V → Prop} (label : V → V → ℤ)
    (p : V → ℤ) (hmono : ∀ x y, E x y → 0 ≤ label x y + p x - p y) (v : V) :
    ¬ ∀ a b : V × ℤ, Relation.ReflTransGen
      (fun a b => E a.1 b.1 ∧ b.2 = a.2 + label a.1 b.1) a b := by
  intro hconn
  have hpath := hconn (v, 0) (v, -1)
  have hheight : ∀ {a b : V × ℤ}, Relation.ReflTransGen
      (fun a b => E a.1 b.1 ∧ b.2 = a.2 + label a.1 b.1) a b →
      a.2 - p a.1 ≤ b.2 - p b.1 := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ hbc ih =>
      have hm := hmono _ _ hbc.1
      have he := hbc.2
      omega
  have := hheight hpath
  simp only at this
  omega

def RelationCoherent {α : Type*} (E : α → α → Prop) (label : α → α → ℤ) : Prop :=
  (∀ x y z, E x y → E y z → E x z → label x y + label y z = label x z) ∧
  (∀ x y y' z, E x y → E y z → E x y' → E y' z →
    label x y + label y z = label x y' + label y' z)

/-- Every coherent labeling has a nonconstant monotone height on its lift. -/
def OneSidedLabels {α : Type*} (E : α → α → Prop) : Prop :=
  ∀ label : α → α → ℤ, RelationCoherent E label →
    ∃ e : ℤ, e * e = 1 ∧ ∃ p : α → ℤ,
      ∀ x y, E x y → 0 ≤ e * label x y + p x - p y

omit [DecidableEq V] in
/-- A one-sided-label obstruction survives arbitrary complete fiber
substitution, including arbitrary internal graphs and unequal fiber sizes. -/
theorem oneSidedLabels_fiber_substitution {I : Type*}
    (fiber : V → I) (rep : I → V) (hrep : ∀ i, fiber (rep i) = i)
    (R : I → I → Prop) (E : V → V → Prop)
    (hin : ∀ i, ∃ j, R j i) (hout : ∀ i, ∃ j, R i j)
    (hcross : ∀ x y, R (fiber x) (fiber y) → E x y)
    (hproject : ∀ x y, E x y → fiber x = fiber y ∨ R (fiber x) (fiber y))
    (hbase : OneSidedLabels R) : OneSidedLabels E := by
  intro label hcoh
  obtain ⟨p, _, hnormal, hinternal⟩ := exists_fiber_potential fiber rep hrep R E hin hout
    hcross label hcoh.2 hcoh.1
  let baseLabel := fun i j => label (rep i) (rep j)
  have hbaseCoh : RelationCoherent R baseLabel := by
    constructor
    · intro i j k hij hjk hik
      exact hcoh.1 _ _ _
        (hcross _ _ (by simpa [hrep] using hij))
        (hcross _ _ (by simpa [hrep] using hjk))
        (hcross _ _ (by simpa [hrep] using hik))
    · intro i j j' k hij hjk hij' hj'k
      exact hcoh.2 _ _ _ _
        (hcross _ _ (by simpa [hrep] using hij))
        (hcross _ _ (by simpa [hrep] using hjk))
        (hcross _ _ (by simpa [hrep] using hij'))
        (hcross _ _ (by simpa [hrep] using hj'k))
  obtain ⟨e, he, q, hq⟩ := hbase baseLabel hbaseCoh
  refine ⟨e, he, fun x => e * p x + q (fiber x), ?_⟩
  intro x y hxy
  change 0 ≤ e * label x y + (e * p x + q (fiber x)) - (e * p y + q (fiber y))
  rcases hproject x y hxy with hf | hr
  · rw [hinternal x y hxy hf, hf]
    nlinarith
  · have h := hq (fiber x) (fiber y) hr
    dsimp [baseLabel] at h
    rw [hnormal x y hr]
    nlinarith

omit [DecidableEq V] in
theorem not_strong_lift_of_oneSidedLabels (E : V → V → Prop)
    (hE : OneSidedLabels E) (label : V → V → ℤ) (hcoh : RelationCoherent E label) (v : V) :
    ¬ ∀ a b : V × ℤ, Relation.ReflTransGen
      (fun a b => E a.1 b.1 ∧ b.2 = a.2 + label a.1 b.1) a b := by
  intro hconn
  obtain ⟨e, he, p, hp⟩ := hE label hcoh
  have hheight : ∀ {a b : V × ℤ}, Relation.ReflTransGen
      (fun a b => E a.1 b.1 ∧ b.2 = a.2 + label a.1 b.1) a b →
      e * a.2 - p a.1 ≤ e * b.2 - p b.1 := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | @tail b c _ hbc ih =>
      have hm := hp _ _ hbc.1
      have hstep : e * c.2 - p c.1 = (e * b.2 - p b.1) +
          (e * label b.1 c.1 + p b.1 - p c.1) := by
        rw [hbc.2]
        ring
      linarith
  have h := hheight (hconn (v, 0) (v, -e))
  dsimp at h
  nlinarith

/-- If a tight base has the structural one-sided-label property, every tight
integer lift of that base fails strong connectivity. -/
theorem tight_lift_not_strong_of_oneSidedLabels (out : V → Finset V)
    (hbase : ∀ v, (out v).card = (baseSecond out v).card)
    (hE : OneSidedLabels (fun x y => y ∈ out x))
    (label : V → V → ℤ)
    (htight : ∀ x : V × ℤ, (liftOut out label x).card =
      ((liftOut out label x).biUnion (liftOut out label) \ liftOut out label x).card)
    (v : V) :
    ¬ ∀ a b : V × ℤ, Relation.ReflTransGen (fun a b => b ∈ liftOut out label a) a b := by
  intro hconn
  have hcoh := (tight_lift_all_levels_iff_routeCoherent out label hbase).mp htight
  apply not_strong_lift_of_oneSidedLabels (fun x y => y ∈ out x) hE label hcoh v
  intro a b
  have h := hconn a b
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    apply Relation.ReflTransGen.tail ih
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hbc
    cases he
    exact ⟨hw, rfl⟩

#print axioms projection_injective_of_tight
#print axioms direct_two_label_eq
#print axioms two_two_label_eq
#print axioms tight_lift_iff_routeCoherent
#print axioms tight_lift_all_levels_iff_routeCoherent
#print axioms exists_fiber_potential
#print axioms not_strong_lift_of_potential
#print axioms oneSidedLabels_fiber_substitution
#print axioms not_strong_lift_of_oneSidedLabels
#print axioms tight_lift_not_strong_of_oneSidedLabels

end DigraphFiniteTypes
