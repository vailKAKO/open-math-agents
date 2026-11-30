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

/- Complete inter-fiber connections force all label variation inside a fiber
to be a potential difference. Only length-two route identities are used.
The base needs an incoming and an outgoing arc at each vertex. -/
omit [DecidableEq V] in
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

/- A monotone normalized integer height prevents strong connectivity of a
voltage lift, independently of the size of its fibers. -/
omit [DecidableEq V] in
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

#print axioms projection_injective_of_tight
#print axioms direct_two_label_eq
#print axioms two_two_label_eq
#print axioms exists_fiber_potential
#print axioms not_strong_lift_of_potential

end DigraphFiniteTypes
