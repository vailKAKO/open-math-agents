import Mathlib

/-!
# Noninvertible coherent actions of rooted tournaments

Original problem: Archr, MSE 4941096 (2024), CC BY-SA 4.0.
R2 context: @DavidAGRG. Integer-voltage tournament obstruction and the
projection idea: @thehalvo. This file studies arbitrary edge maps, without
inverses or additive labels. Parent finite-type work supplies the tight-cover
projection mechanism. The first part proves directed-path normalization from triangle/diamond
identities. The final part constructs those identities from actual tight local
covers and excludes strong infinite covers of finite regular tournaments.
This is a restricted obstruction, not the unrestricted R2.H2 statement.
-/

/- Copied read-only parent auxiliary AbsorbingMaps.lean, checked SHA-256
75f517db61073f466ac3c7a5029b97abeee6dc534bca3c12b12a6d57651cc097.
The parent proved the finite absorbing-map action lemma independently. -/
namespace DigraphAbsorbingMaps

variable {X I : Type*}

def Dominated (f g : X → X) : Prop :=
  f = g ∨ (f ∘ g = g ∧ g ∘ f = g)

theorem dominated_refl (f : X → X) : Dominated f f := Or.inl rfl

theorem dominated_trans {f g h : X → X}
    (hfg : Dominated f g) (hgh : Dominated g h) : Dominated f h := by
  rcases hfg with rfl | ⟨hfg, hgf⟩
  · exact hgh
  rcases hgh with rfl | ⟨hgh, hhg⟩
  · exact Or.inr ⟨hfg, hgf⟩
  right
  constructor
  · calc
      f ∘ h = f ∘ (g ∘ h) := congrArg (f ∘ ·) hgh.symm
      _ = (f ∘ g) ∘ h := (Function.comp_assoc f g h).symm
      _ = g ∘ h := congrArg (· ∘ h) hfg
      _ = h := hgh
  · calc
      h ∘ f = (h ∘ g) ∘ f := congrArg (· ∘ f) hhg.symm
      _ = h ∘ (g ∘ f) := Function.comp_assoc h g f
      _ = h ∘ g := congrArg (h ∘ ·) hgf
      _ = h := hhg

/-- A finite family totally comparable by absorption has a dominant member. -/
theorem exists_dominant [DecidableEq I] (S : Finset I) (step : I → X → X)
    (hS : S.Nonempty)
    (htotal : ∀ i ∈ S, ∀ j ∈ S,
      Dominated (step i) (step j) ∨ Dominated (step j) (step i)) :
    ∃ u ∈ S, ∀ i ∈ S, Dominated (step i) (step u) := by
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert a S ha ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨u, hu, hdom⟩ := ih hne
        (fun i hi j hj => htotal i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj))
      rcases htotal a (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu) with hau | hua
      · refine ⟨u, Finset.mem_insert_of_mem hu, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hau
        · exact hdom i hi
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact dominated_refl _
        · exact dominated_trans (hdom i hi) hua
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst S
      refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      intro i hi
      have : i = a := by simpa using hi
      subst i
      exact dominated_refl _

def GeneratorEdge (S : Finset I) (step : I → X → X) (x y : X) : Prop :=
  ∃ i ∈ S, y = step i x

/-- After one application of a dominant generator, every further generator
either fixes the point or applies the dominant generator once more. -/
theorem positive_iterate_of_path (S : Finset I) (step : I → X → X) (u : I)
    (hdom : ∀ i ∈ S, Dominated (step i) (step u)) (x : X) :
    ∀ {y}, Relation.ReflTransGen (GeneratorEdge S step) (step u x) y →
      ∃ n : ℕ, y = (step u)^[n + 1] x := by
  intro y h
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨i, hi, rfl⟩ := hyz
    rcases hdom i hi with he | ⟨he, _⟩
    · refine ⟨n + 1, ?_⟩
      rw [he, hn]
      exact (Function.iterate_succ_apply' (step u) (n + 1) x).symm
    · refine ⟨n, ?_⟩
      rw [hn, Function.iterate_succ_apply']
      exact congrFun he ((step u)^[n] x)

/-- A strongly connected action by a finite pairwise equal-or-absorbing family
has a finite underlying set. No injectivity of any map is assumed. -/
theorem finite_of_strong_absorbing [DecidableEq I]
    (S : Finset I) (step : I → X → X) (hS : S.Nonempty)
    (htotal : ∀ i ∈ S, ∀ j ∈ S,
      Dominated (step i) (step j) ∨ Dominated (step j) (step i))
    (hconn : ∀ x y, Relation.ReflTransGen (GeneratorEdge S step) x y)
    (x : X) : Finite X := by
  obtain ⟨u, _, hdom⟩ := exists_dominant S step hS htotal
  obtain ⟨m, hm⟩ := positive_iterate_of_path S step u hdom x (hconn (step u x) x)
  have hperiod : Function.IsPeriodicPt (step u) (m + 1) x := hm.symm
  apply Finite.of_surjective (fun i : Fin (m + 1) => (step u)^[i.val] x)
  intro y
  obtain ⟨n, hn⟩ := positive_iterate_of_path S step u hdom x (hconn (step u x) y)
  refine ⟨⟨(n + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩, ?_⟩
  exact (hperiod.iterate_mod_apply (n + 1)).trans hn.symm

theorem not_strong_absorbing [DecidableEq I] [Infinite X]
    (S : Finset I) (step : I → X → X) (hS : S.Nonempty)
    (htotal : ∀ i ∈ S, ∀ j ∈ S,
      Dominated (step i) (step j) ∨ Dominated (step j) (step i)) :
    ¬ ∀ x y, Relation.ReflTransGen (GeneratorEdge S step) x y := by
  intro hconn
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact Infinite.not_finite (finite_of_strong_absorbing S step hS htotal hconn x)

#print axioms dominated_trans
#print axioms exists_dominant
#print axioms positive_iterate_of_path
#print axioms finite_of_strong_absorbing
#print axioms not_strong_absorbing

end DigraphAbsorbingMaps

namespace DigraphTournamentAction

variable {V X : Type*} {E : V → V → Prop}

structure CoherentAction (E : V → V → Prop) (X : Type*) where
  color : X → V
  move : V → X → X
  color_move : ∀ x v, E (color x) v → color (move v x) = v
  triangle : ∀ x a b, E (color x) a → E a b → E (color x) b →
    move b (move a x) = move b x
  diamond : ∀ x a c b, E (color x) a → E a b → E (color x) c → E c b →
    move b (move a x) = move b (move c x)

namespace CoherentAction

variable (A : CoherentAction E X) (r : V)

abbrev Fiber := {x : X // A.color x = r}

def loopRaw (a b : V) (x : X) : X := A.move r (A.move b (A.move a x))

variable {r} {a b c d : V}

private theorem loop_same_left {x : X} (hx : A.color x = r)
    (hra : E r a) (hab : E a b) (hbr : E b r) (had : E a d) (hdr : E d r) :
    A.loopRaw r a b x = A.loopRaw r a d x := by
  exact A.diamond (A.move a x) b d r
    (by simpa only [A.color_move x a (by simpa only [hx] using hra)] using hab) hbr
    (by simpa only [A.color_move x a (by simpa only [hx] using hra)] using had) hdr

private theorem loop_same_right {x : X} (hx : A.color x = r)
    (hra : E r a) (hab : E a b) (hrc : E r c) (hcb : E c b) :
    A.loopRaw r a b x = A.loopRaw r c b x := by
  exact congrArg (A.move r) (A.diamond x a c b (by simpa only [hx] using hra) hab (by simpa only [hx] using hrc) hcb)

private theorem loop_absorb_start {x : X} (hx : A.color x = r)
    (hra : E r a) (hab : E a b) (hbr : E b r)
    (hrc : E r c) (hac : E a c) (hbc : E b c) :
    A.loopRaw r c d (A.loopRaw r a b x) = A.loopRaw r c d x := by
  have hxa : A.color (A.move a x) = a := A.color_move x a (by simpa only [hx] using hra)
  have hxb : A.color (A.move b (A.move a x)) = b :=
    A.color_move _ b (by simpa only [hxa] using hab)
  have h1 := A.triangle (A.move b (A.move a x)) r c (by simpa only [hxb] using hbr) hrc (by simpa only [hxb] using hbc)
  have h2 := A.triangle (A.move a x) b c (by simpa only [hxa] using hab) hbc (by simpa only [hxa] using hac)
  have h3 := A.triangle x a c (by simpa only [hx] using hra) hac (by simpa only [hx] using hrc)
  simp only [loopRaw]
  rw [h1, h2, h3]

private theorem loop_absorb_end {x : X} (hx : A.color x = r)
    (hra : E r a) (hab : E a b) (hbr : E b r)
    (hrc : E r c) (hcd : E c d) (hdr : E d r)
    (hbc : E b c) (hbd : E b d) :
    A.loopRaw r c d (A.loopRaw r a b x) = A.loopRaw r a b x := by
  have hxa : A.color (A.move a x) = a := A.color_move x a (by simpa only [hx] using hra)
  have hxb : A.color (A.move b (A.move a x)) = b :=
    A.color_move _ b (by simpa only [hxa] using hab)
  have h1 := A.triangle (A.move b (A.move a x)) r c (by simpa only [hxb] using hbr) hrc (by simpa only [hxb] using hbc)
  have h2 := A.triangle (A.move b (A.move a x)) c d (by simpa only [hxb] using hbc) hcd (by simpa only [hxb] using hbd)
  have h3 := A.triangle (A.move b (A.move a x)) d r (by simpa only [hxb] using hbd) hdr (by simpa only [hxb] using hbr)
  simp only [loopRaw]
  rw [h1, h2, h3]

variable [DecidableEq V] [DecidableRel E]
variable (hirr : ∀ v, ¬ E v v)
variable (hasym : ∀ u v, E u v → ¬ E v u)
variable (htotal : ∀ u v, u ≠ v → E u v ∨ E v u)
variable (mid : V → V)
variable (hmid₁ : ∀ b, E b r → E r (mid b))
variable (hmid₂ : ∀ b, E b r → E (mid b) b)

def canonical (mid : V → V) (r v : V) (x : A.Fiber r) : X :=
  if v = r then x.val else if E r v then A.move v x.val
  else A.move v (A.move (mid v) x.val)

@[simp] theorem section_root (x : A.Fiber r) : A.canonical mid r r x = x.val := by
  simp [canonical]

include hirr in
theorem section_out {v : V} (hv : E r v) (x : A.Fiber r) :
    A.canonical mid r v x = A.move v x.val := by
  have hne : v ≠ r := by intro he; subst v; exact hirr r hv
  simp [canonical, hne, hv]

include hirr hasym in
theorem section_in {v : V} (hv : E v r) (x : A.Fiber r) :
    A.canonical mid r v x = A.move v (A.move (mid v) x.val) := by
  have hne : v ≠ r := by intro he; subst v; exact hirr r hv
  simp [canonical, hne, hasym _ _ hv]

include hirr hasym htotal hmid₁ hmid₂ in
theorem color_section (v : V) (x : A.Fiber r) : A.color (A.canonical mid r v x) = v := by
  by_cases he : v = r
  · subst v
    simpa using x.property
  · rcases htotal r v (Ne.symm he) with hv | hv
    · rw [A.section_out hirr mid hv]
      exact A.color_move x.val v (by simpa only [x.property] using hv)
    · rw [A.section_in hirr hasym mid hv]
      apply A.color_move
      rw [A.color_move x.val (mid v) (by simpa only [x.property] using hmid₁ v hv)]
      exact hmid₂ v hv

include hirr hasym hmid₁ hmid₂ in
theorem section_in_alternative {v : V} (hv : E v r) {a : V}
    (hra : E r a) (hav : E a v) (x : A.Fiber r) :
    A.canonical mid r v x = A.move v (A.move a x.val) := by
  rw [A.section_in hirr hasym mid hv]
  exact A.diamond x.val (mid v) a v (by simpa only [x.property] using hmid₁ v hv) (hmid₂ v hv)
    (by simpa only [x.property] using hra) hav

abbrev Predecessor (r : V) := {b : V // E b r}

def rootLoop (b : Predecessor (E := E) r) (x : A.Fiber r) : A.Fiber r :=
  ⟨A.move r (A.canonical mid r b.val x), A.color_move _ r
    ((A.color_section hirr hasym htotal mid hmid₁ hmid₂ b.val x).symm ▸ b.property)⟩

theorem rootLoop_raw (b : Predecessor (E := E) r) (x : A.Fiber r) :
    (A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ b x).val = A.loopRaw r (mid b.val) b.val x.val := by
  simp only [rootLoop, A.section_in hirr hasym mid b.property, loopRaw]

/-- Distinct root triangle generators commute and one absorbs the other.
This uses only direct/two-step and two/two-step endpoint identities. -/
theorem rootLoop_absorbing (b d : Predecessor (E := E) r) :
    let f := A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ b
    let g := A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ d
    f = g ∨ (f ∘ g = f ∧ g ∘ f = f) ∨ (f ∘ g = g ∧ g ∘ f = g) := by
  let f := A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ b
  let g := A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ d
  change f = g ∨ (f ∘ g = f ∧ g ∘ f = f) ∨ (f ∘ g = g ∧ g ∘ f = g)
  have hbe : ∀ x : A.Fiber r, (f x).val = A.loopRaw r (mid b.val) b.val x.val :=
    A.rootLoop_raw hirr hasym htotal mid hmid₁ hmid₂ b
  have hde : ∀ x : A.Fiber r, (g x).val = A.loopRaw r (mid d.val) d.val x.val :=
    A.rootLoop_raw hirr hasym htotal mid hmid₁ hmid₂ d
  have same_left (h : mid b.val = mid d.val) : f = g := by
    funext x
    apply Subtype.ext
    rw [hbe, hde, h]
    exact A.loop_same_left x.property (hmid₁ d.val d.property)
      (h ▸ hmid₂ b.val b.property) b.property (hmid₂ d.val d.property) d.property
  have same_right (h : b.val = d.val) : f = g := by
    have hb : b = d := Subtype.ext h
    subst d
    rfl
  by_cases hbd : b.val = d.val
  · exact Or.inl (same_right hbd)
  by_cases hac : mid b.val = mid d.val
  · exact Or.inl (same_left hac)
  have forward : ∀ (b d : Predecessor (E := E) r),
      E (mid b.val) (mid d.val) →
      (A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ b =
        A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ d) ∨
      ((A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ b) ∘
          (A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ d) =
          A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ d ∧
        (A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ d) ∘
          (A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ b) =
          A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ d) := by
    intro b d hac
    let f := A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ b
    let g := A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ d
    change f = g ∨ (f ∘ g = g ∧ g ∘ f = g)
    have fb := A.rootLoop_raw hirr hasym htotal mid hmid₁ hmid₂ b
    have gd := A.rootLoop_raw hirr hasym htotal mid hmid₁ hmid₂ d
    by_cases hcb : E (mid d.val) b.val
    · left
      funext x
      apply Subtype.ext
      rw [fb, gd]
      exact (A.loop_same_right x.property (hmid₁ b.val b.property)
        (hmid₂ b.val b.property) (hmid₁ d.val d.property) hcb).trans
        (A.loop_same_left x.property (hmid₁ d.val d.property) hcb b.property
          (hmid₂ d.val d.property) d.property)
    by_cases had : E (mid b.val) d.val
    · left
      funext x
      apply Subtype.ext
      rw [fb, gd]
      exact (A.loop_same_left x.property (hmid₁ b.val b.property)
        (hmid₂ b.val b.property) b.property had d.property).trans
        (A.loop_same_right x.property (hmid₁ b.val b.property) had
          (hmid₁ d.val d.property) (hmid₂ d.val d.property))
    have hbc : E b.val (mid d.val) := by
      apply (htotal b.val (mid d.val) ?_).resolve_right hcb
      intro he
      have hb := b.property
      rw [he] at hb
      exact hasym _ _ hb (hmid₁ d.val d.property)
    have hda : E d.val (mid b.val) := by
      apply (htotal d.val (mid b.val) ?_).resolve_right had
      intro he
      have hd := d.property
      rw [he] at hd
      exact hasym _ _ hd (hmid₁ b.val b.property)
    have hgf : g ∘ f = g := by
      funext x
      apply Subtype.ext
      change (g (f x)).val = (g x).val
      rw [gd, fb, gd]
      exact A.loop_absorb_start x.property (hmid₁ b.val b.property)
        (hmid₂ b.val b.property) b.property (hmid₁ d.val d.property) hac hbc
    have hbdne : b.val ≠ d.val := by
      intro he
      apply hcb
      simpa [he] using hmid₂ d.val d.property
    rcases htotal b.val d.val hbdne with hbd | hdb
    · have hgf' : g ∘ f = f := by
        funext x
        apply Subtype.ext
        change (g (f x)).val = (f x).val
        rw [gd, fb]
        exact A.loop_absorb_end x.property (hmid₁ b.val b.property)
          (hmid₂ b.val b.property) b.property (hmid₁ d.val d.property)
          (hmid₂ d.val d.property) d.property hbc hbd
      exact Or.inl (hgf'.symm.trans hgf)
    · right
      refine ⟨?_, hgf⟩
      funext x
      apply Subtype.ext
      change (f (g x)).val = (g x).val
      rw [fb, gd]
      exact A.loop_absorb_end x.property (hmid₁ d.val d.property)
        (hmid₂ d.val d.property) d.property (hmid₁ b.val b.property)
        (hmid₂ b.val b.property) b.property hda hdb
  rcases htotal (mid b.val) (mid d.val) hac with hac | hca
  · rcases forward b d hac with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inr he)
  · rcases forward d b hca with he | he
    · exact Or.inl he.symm
    · exact Or.inr (Or.inl ⟨he.2, he.1⟩)

/-- Appending a base arc to a canonical path either leaves its root prefix
unchanged or appends one root triangle. No inverse map is used. -/
theorem move_canonical {v w : V} (hvw : E v w) (x : A.Fiber r) :
    A.move w (A.canonical mid r v x) = A.canonical mid r w x ∨
      ∃ b : Predecessor (E := E) r,
        A.move w (A.canonical mid r v x) =
          A.canonical mid r w (A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ b x) := by
  by_cases hvr : v = r
  · subst v
    left
    rw [A.section_root, A.section_out hirr mid hvw]
  by_cases hwr : w = r
  · subst w
    right
    refine ⟨⟨v, hvw⟩, ?_⟩
    rw [A.section_root]
    rfl
  have hxv := A.color_section hirr hasym htotal mid hmid₁ hmid₂ v x
  by_cases hrv : E r v
  · by_cases hrw : E r w
    · left
      rw [A.section_out hirr mid hrv, A.section_out hirr mid hrw]
      exact A.triangle x.val v w (by simpa only [x.property] using hrv) hvw
        (by simpa only [x.property] using hrw)
    · have hwr' := (htotal w r hwr).resolve_right hrw
      left
      rw [A.section_out hirr mid hrv]
      exact (A.section_in_alternative hirr hasym mid hmid₁ hmid₂ hwr' hrv hvw x).symm
  · have hvr' := (htotal v r hvr).resolve_right hrv
    by_cases hrw : E r w
    · right
      refine ⟨⟨v, hvr'⟩, ?_⟩
      rw [A.section_out hirr mid hrw]
      change A.move w (A.canonical mid r v x) =
        A.move w (A.move r (A.canonical mid r v x))
      exact (A.triangle (A.canonical mid r v x) r w
        (by simpa only [hxv] using hvr') hrw (by simpa only [hxv] using hvw)).symm
    · have hwr' := (htotal w r hwr).resolve_right hrw
      by_cases hmwv : E (mid w) v
      · left
        rw [A.section_in_alternative hirr hasym mid hmid₁ hmid₂ hvr' (hmid₁ w hwr') hmwv,
          A.section_in hirr hasym mid hwr']
        exact A.triangle (A.move (mid w) x.val) v w
          (by rw [A.color_move x.val (mid w) (by simpa only [x.property] using hmid₁ w hwr')]
              exact hmwv) hvw
          (by rw [A.color_move x.val (mid w) (by simpa only [x.property] using hmid₁ w hwr')]
              exact hmid₂ w hwr')
      · have hvmw : E v (mid w) := by
          apply (htotal v (mid w) ?_).resolve_right hmwv
          intro he
          have hv := hvr'
          rw [he] at hv
          exact hasym _ _ hv (hmid₁ w hwr')
        right
        refine ⟨⟨v, hvr'⟩, ?_⟩
        rw [A.section_in hirr hasym mid hwr']
        change A.move w (A.canonical mid r v x) =
          A.move w (A.move (mid w) (A.move r (A.canonical mid r v x)))
        have h1 := A.triangle (A.canonical mid r v x) r (mid w)
          (by simpa only [hxv] using hvr') (hmid₁ w hwr') (by simpa only [hxv] using hvmw)
        have h2 := A.triangle (A.canonical mid r v x) (mid w) w
          (by simpa only [hxv] using hvmw) (hmid₂ w hwr') (by simpa only [hxv] using hvw)
        rw [h1, h2]

def Edge (x y : X) : Prop :=
  E (A.color x) (A.color y) ∧ y = A.move (A.color y) x

def RootEdge (x y : A.Fiber r) : Prop :=
  ∃ b : Predecessor (E := E) r, y = A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ b x

/-- Every lifted path is a root-triangle path followed by the fixed canonical
path to its endpoint color. -/
theorem path_normalization (x : A.Fiber r) {y : X}
    (hpath : Relation.ReflTransGen A.Edge x.val y) :
    ∃ z : A.Fiber r,
      Relation.ReflTransGen (A.RootEdge hirr hasym htotal mid hmid₁ hmid₂) x z ∧
      y = A.canonical mid r (A.color y) z := by
  induction hpath with
  | refl =>
    refine ⟨x, .refl, ?_⟩
    rw [x.property, A.section_root]
  | @tail b c _ hbc ih =>
    obtain ⟨z, hz, hb⟩ := ih
    have hc : c = A.move (A.color c) (A.canonical mid r (A.color b) z) := by
      rw [← hb]
      exact hbc.2
    rcases A.move_canonical hirr hasym htotal mid hmid₁ hmid₂ hbc.1 z with he | ⟨d, he⟩
    · exact ⟨z, hz, hc.trans he⟩
    · exact ⟨A.rootLoop hirr hasym htotal mid hmid₁ hmid₂ d z,
        Relation.ReflTransGen.tail hz ⟨d, rfl⟩, hc.trans he⟩

/-- Strong connectivity of the whole action implies strong connectivity under
root-triangle generators on the root fiber. -/
theorem root_generators_strong
    (hconn : ∀ x y, Relation.ReflTransGen A.Edge x y) :
    ∀ x y : A.Fiber r,
      Relation.ReflTransGen (A.RootEdge hirr hasym htotal mid hmid₁ hmid₂) x y := by
  intro x y
  obtain ⟨z, hz, hy⟩ := A.path_normalization hirr hasym htotal mid hmid₁ hmid₂ x
    (hconn x.val y.val)
  have hyz : y = z := by
    apply Subtype.ext
    simpa only [y.property, A.section_root] using hy
  simpa only [hyz] using hz

include hirr hasym htotal hmid₁ hmid₂ in
/-- The whole action is the image of the finite base times its root fiber. -/
theorem canonical_surjective
    (hconn : ∀ x y, Relation.ReflTransGen A.Edge x y) (x : A.Fiber r) :
    Function.Surjective (fun p : V × A.Fiber r => A.canonical mid r p.1 p.2) := by
  intro y
  obtain ⟨z, _, hy⟩ := A.path_normalization hirr hasym htotal mid hmid₁ hmid₂ x
    (hconn x.val y)
  exact ⟨(A.color y, z), hy.symm⟩

include hirr hasym htotal hmid₁ hmid₂ in
/-- A coherent action over a finite tournament with a king root has finite
vertex set whenever it is strongly connected and the root has a predecessor. -/
theorem finite_of_strong_action [Finite V]
    (hpred : ∃ b, E b r)
    (hconn : ∀ x y, Relation.ReflTransGen A.Edge x y) (x : A.Fiber r) : Finite X := by
  classical
  let _ := Fintype.ofFinite V
  let step := A.rootLoop hirr hasym htotal mid hmid₁ hmid₂
  have hS : (Finset.univ : Finset (Predecessor (E := E) r)).Nonempty := by
    obtain ⟨b, hb⟩ := hpred
    exact ⟨⟨b, hb⟩, Finset.mem_univ _⟩
  have hdom : ∀ i ∈ (Finset.univ : Finset (Predecessor (E := E) r)), ∀ j ∈ Finset.univ,
      DigraphAbsorbingMaps.Dominated (step i) (step j) ∨
        DigraphAbsorbingMaps.Dominated (step j) (step i) := by
    intro i _ j _
    rcases A.rootLoop_absorbing hirr hasym htotal mid hmid₁ hmid₂ i j with he | he | he
    · exact Or.inl (Or.inl he)
    · exact Or.inr (Or.inr ⟨he.2, he.1⟩)
    · exact Or.inl (Or.inr he)
  have hconn' : ∀ u v : A.Fiber r, Relation.ReflTransGen
      (DigraphAbsorbingMaps.GeneratorEdge Finset.univ step) u v := by
    intro u v
    have h := A.root_generators_strong hirr hasym htotal mid hmid₁ hmid₂ hconn u v
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨b, hb⟩ := hstep
      exact Relation.ReflTransGen.tail ih ⟨b, Finset.mem_univ _, hb⟩
  have : Finite (A.Fiber r) :=
    DigraphAbsorbingMaps.finite_of_strong_absorbing Finset.univ step hS hdom hconn' x
  exact Finite.of_surjective _
    (A.canonical_surjective hirr hasym htotal mid hmid₁ hmid₂ hconn x)

#print axioms finite_of_strong_action

#print axioms rootLoop_absorbing
#print axioms move_canonical
#print axioms path_normalization
#print axioms root_generators_strong
#print axioms canonical_surjective


end CoherentAction
namespace Cover

/- Projection lemmas copied from the independently checked nonperiodic-cover
checkpoint 255736aa21695d628a1ae988c490fc3979fdcdde30fc259e5cec55b5a464908f. -/
variable {X V : Type*} [DecidableEq X] [DecidableEq V]

def second (out : X → Finset X) (x : X) : Finset X :=
  (out x).biUnion out \ out x

def Tight (out : X → Finset X) : Prop :=
  ∀ x, (out x).card = (second out x).card

/-- Each outgoing base arc has exactly one outgoing lift at each vertex. -/
def LocalCover (out : X → Finset X) (base : V → Finset V) (color : X → V) : Prop :=
  (∀ x, (out x).image color = base (color x)) ∧
  (∀ x, Set.InjOn color (out x : Set X))

/-- Equality on the base and cover forces injectivity on the entire union of
one- and two-step endpoints. No global periodicity or covering bijection is used. -/
theorem projection_injective (out : X → Finset X) (base : V → Finset V)
    (color : X → V) (hcover : LocalCover out base color)
    (hbase : Tight base) (hout : Tight out) (x : X) :
    Set.InjOn color (out x ∪ (out x).biUnion out : Finset X) := by
  have hfirst : (base (color x)).card = (out x).card := by
    rw [← hcover.1 x]
    exact Finset.card_image_of_injOn (hcover.2 x)
  have htwo : ((out x).biUnion out).image color = (base (color x)).biUnion base := by
    rw [Finset.biUnion_image]
    simp_rw [hcover.1]
    rw [← Finset.image_biUnion, hcover.1]
  have hproject : (out x ∪ (out x).biUnion out).image color =
      base (color x) ∪ (base (color x)).biUnion base := by
    rw [Finset.image_union, hcover.1, htwo]
  have hx := hout x
  have hv := hbase (color x)
  have hc := Finset.card_sdiff_add_card ((out x).biUnion out) (out x)
  have hb := Finset.card_sdiff_add_card ((base (color x)).biUnion base) (base (color x))
  rw [Finset.union_comm] at hc hb
  change (second out x).card + (out x).card =
    (out x ∪ (out x).biUnion out).card at hc
  change (second base (color x)).card + (base (color x)).card =
    (base (color x) ∪ (base (color x)).biUnion base).card at hb
  apply Finset.card_image_iff.mp
  rw [hproject]
  omega

/-- A direct endpoint and a two-step endpoint of the same type coincide. -/
theorem direct_two_endpoint_eq (out : X → Finset X) (base : V → Finset V)
    (color : X → V) (hcover : LocalCover out base color)
    (hbase : Tight base) (hout : Tight out)
    {x y z u : X} (hxy : y ∈ out x) (hyz : z ∈ out y)
    (hxu : u ∈ out x) (hcolor : color z = color u) : z = u := by
  exact projection_injective out base color hcover hbase hout x
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hxy, hyz⟩))
    (Finset.mem_union_left _ hxu) hcolor


theorem two_two_endpoint_eq (out : X → Finset X) (base : V → Finset V)
    (color : X → V) (hcover : LocalCover out base color)
    (hbase : Tight base) (hout : Tight out)
    {x a b c d : X} (hxa : a ∈ out x) (hab : b ∈ out a)
    (hxc : c ∈ out x) (hcd : d ∈ out c) (hcolor : color b = color d) : b = d := by
  exact projection_injective out base color hcover hbase hout x
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, hxa, hab⟩))
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, hxc, hcd⟩)) hcolor

/-- Exact actual-neighborhood hypotheses construct a coherent action;
all actual arcs are arcs of that action. -/
theorem exists_coherent_action (out : X → Finset X) (base : V → Finset V)
    (color : X → V) (hcover : LocalCover out base color)
    (hbase : Tight base) (hout : Tight out) :
    ∃ A : CoherentAction (fun v w => w ∈ base v) X,
      A.color = color ∧ ∀ x y, y ∈ out x → A.Edge x y := by
  classical
  have hex : ∀ v x, ∃ y, v ∈ base (color x) → y ∈ out x ∧ color y = v := by
    intro v x
    by_cases hv : v ∈ base (color x)
    · have hm : v ∈ (out x).image color := by rw [hcover.1]; exact hv
      obtain ⟨y, hy, hcy⟩ := Finset.mem_image.mp hm
      exact ⟨y, fun _ => ⟨hy, hcy⟩⟩
    · exact ⟨x, fun h => False.elim (hv h)⟩
  choose move hmove using hex
  let A : CoherentAction (fun v w => w ∈ base v) X := {
    color := color
    move := move
    color_move := fun x v hv => (hmove v x hv).2
    triangle := by
      intro x a b ha hab hb
      have hma := hmove a x ha
      have hmb := hmove b (move a x) (by simpa only [hma.2] using hab)
      have hdir := hmove b x hb
      exact direct_two_endpoint_eq out base color hcover hbase hout
        hma.1 hmb.1 hdir.1 (hmb.2.trans hdir.2.symm)
    diamond := by
      intro x a c b ha hab hc hcb
      have hma := hmove a x ha
      have hmc := hmove c x hc
      have hmb := hmove b (move a x) (by simpa only [hma.2] using hab)
      have hmb' := hmove b (move c x) (by simpa only [hmc.2] using hcb)
      exact two_two_endpoint_eq out base color hcover hbase hout
        hma.1 hmb.1 hmc.1 hmb'.1 (hmb.2.trans hmb'.2.symm)
  }
  refine ⟨A, rfl, ?_⟩
  intro x y hy
  have hcy : color y ∈ base (color x) := by
    rw [← hcover.1]
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  change color y ∈ base (color x) ∧ y = move (color y) x
  exact ⟨hcy, hcover.2 x hy (hmove (color y) x hcy).1 (hmove (color y) x hcy).2.symm⟩

/-- Every predecessor of a regular-tournament vertex is reached in two steps. -/
theorem regular_predecessor_reachable (base : V → Finset V) (d : ℕ)
    (hirr : ∀ v, v ∉ base v)
    (hasym : ∀ u v, v ∈ base u → u ∉ base v)
    (htotal : ∀ u v, u ≠ v → v ∈ base u ∨ u ∈ base v)
    (hregular : ∀ v, (base v).card = d)
    (r b : V) (hbr : r ∈ base b) :
    ∃ a, a ∈ base r ∧ b ∈ base a := by
  by_contra hno
  push Not at hno
  have hsub : insert r (base r) ⊆ base b := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hbr
    · have hbne : b ≠ v := by
        intro he
        subst v
        exact hasym b r hbr hv
      rcases htotal b v hbne with h | h
      · exact h
      · exact False.elim (hno v hv h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (hirr r), hregular, hregular] at hc
  omega

/-- The tightness calculation for a regular tournament on 2d+1 vertices is
proved from the explicit finsets; it is not imported from a literature claim. -/
theorem regular_tournament_tight [Fintype V] (base : V → Finset V) (d : ℕ)
    (hcard : Fintype.card V = 2 * d + 1)
    (hirr : ∀ v, v ∉ base v)
    (hasym : ∀ u v, v ∈ base u → u ∉ base v)
    (htotal : ∀ u v, u ≠ v → v ∈ base u ∨ u ∈ base v)
    (hregular : ∀ v, (base v).card = d) : Tight base := by
  intro v
  have hs : second base v = Finset.univ \ insert v (base v) := by
    ext w
    constructor
    · intro hw
      obtain ⟨hw2, hw1⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨a, ha, haw⟩ := Finset.mem_biUnion.mp hw2
      have hwv : w ≠ v := by intro he; subst w; exact hasym v a ha haw
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwv, hw1]⟩
    · intro hw
      have hn := (Finset.mem_sdiff.mp hw).2
      have hwv : w ≠ v := by intro he; subst w; exact hn (Finset.mem_insert_self _ _)
      have hw1 : w ∉ base v := fun h => hn (Finset.mem_insert_of_mem h)
      have hpred := (htotal v w hwv.symm).resolve_left hw1
      obtain ⟨a, ha, haw⟩ := regular_predecessor_reachable base d hirr hasym htotal hregular v w hpred
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, ha, haw⟩, hw1⟩
  rw [hs, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_insert_of_notMem (hirr v), Finset.card_univ, hcard, hregular]
  omega

/-- Arbitrary nonperiodic tight local covers of finite regular tournaments
cannot be strongly connected on an infinite vertex set. Edge maps need not be
translations, injective, or surjective. -/
theorem no_infinite_strong_regular_tournament_cover [Fintype V] [Infinite X]
    (out : X → Finset X) (base : V → Finset V) (color : X → V)
    (d : ℕ) (hd : 0 < d) (hcard : Fintype.card V = 2 * d + 1)
    (hirr : ∀ v, v ∉ base v)
    (hasym : ∀ u v, v ∈ base u → u ∉ base v)
    (htotal : ∀ u v, u ≠ v → v ∈ base u ∨ u ∈ base v)
    (hregular : ∀ v, (base v).card = d)
    (hcover : LocalCover out base color) (hout : Tight out) :
    ¬ ∀ x y, Relation.ReflTransGen (fun x y => y ∈ out x) x y := by
  classical
  intro hconn
  have hbase := regular_tournament_tight base d hcard hirr hasym htotal hregular
  obtain ⟨A, hcolor, harc⟩ := exists_coherent_action out base color hcover hbase hout
  have hconnA : ∀ x y, Relation.ReflTransGen A.Edge x y := by
    intro x y
    have h := hconn x y
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (harc _ _ hbc)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let r := A.color x
  have hmid : ∀ b, ∃ a, r ∈ base b → a ∈ base r ∧ b ∈ base a := by
    intro b
    by_cases hb : r ∈ base b
    · obtain ⟨a, ha, hab⟩ := regular_predecessor_reachable base d hirr hasym htotal hregular r b hb
      exact ⟨a, fun _ => ⟨ha, hab⟩⟩
    · exact ⟨r, fun h => False.elim (hb h)⟩
  choose mid hm using hmid
  have hpred : ∃ b, r ∈ base b := by
    have hnonempty : (base r).Nonempty := Finset.card_pos.mp (by rw [hregular]; exact hd)
    obtain ⟨a, ha⟩ := hnonempty
    obtain ⟨b, _, hb⟩ := regular_predecessor_reachable base d hirr hasym htotal hregular a r ha
    exact ⟨b, hb⟩
  exact Infinite.not_finite (A.finite_of_strong_action hirr hasym htotal mid
    (fun b hb => (hm b hb).1) (fun b hb => (hm b hb).2) hpred hconnA ⟨x, rfl⟩)

namespace Source

/- Exact definitions copied from statements/mse-4941096.lean; only the namespace differs. -/
def second (out : ℤ → Finset ℤ) (v : ℤ) : Finset ℤ :=
  (out v).biUnion out \ out v

def exampleGraph (out : ℤ → Finset ℤ) : Prop :=
  (∀ v, v ∉ out v) ∧ (∀ v w, w ∈ out v → v ∉ out w) ∧
  (∀ v w, Relation.ReflTransGen (fun i j => j ∈ out i) v w) ∧
  (∃ W : ℕ, ∀ v w, w ∈ out v → v-(W : ℤ) ≤ w ∧ w ≤ v+(W : ℤ)) ∧
  (∀ v, (out v).card = (second out v).card)

end Source

/-- Exact source-facing restricted obstruction for nonperiodic outgoing local
covers of finite regular tournaments. The existence of such a color map is an
explicit additional hypothesis, not a consequence proved from `exampleGraph`. -/
theorem source_exampleGraph_no_regular_tournament_cover [Fintype V]
    (out : ℤ → Finset ℤ) (base : V → Finset V) (color : ℤ → V)
    (d : ℕ) (hd : 0 < d) (hcard : Fintype.card V = 2 * d + 1)
    (hirr : ∀ v, v ∉ base v)
    (hasym : ∀ u v, v ∈ base u → u ∉ base v)
    (htotal : ∀ u v, u ≠ v → v ∈ base u ∨ u ∈ base v)
    (hregular : ∀ v, (base v).card = d)
    (hcover : LocalCover out base color) : ¬ Source.exampleGraph out := by
  intro hgraph
  have htight : Tight out := by
    intro x
    exact hgraph.2.2.2.2 x
  exact no_infinite_strong_regular_tournament_cover out base color d hd hcard hirr hasym
    htotal hregular hcover htight hgraph.2.2.1

#print axioms source_exampleGraph_no_regular_tournament_cover

#print axioms exists_coherent_action
#print axioms regular_tournament_tight
#print axioms no_infinite_strong_regular_tournament_cover

end Cover

end DigraphTournamentAction
