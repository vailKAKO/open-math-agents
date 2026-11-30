import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Prod

/-!
# Finite sets in product coordinates

A common exact tiling complement for all horizontal fibers gives an exact tiling
complement in the full group, supported on the horizontal subgroup.
-/

namespace FugledeFibers

variable {G P Q : Type*} [AddCommGroup G] [AddCommGroup P] [AddCommGroup Q]

/-- First coordinates of the elements of `W` with second coordinate `r`. -/
noncomputable def fiber (e : G ≃+ P × Q) (W : Finset G) (r : Q) : Finset P := by
  classical
  exact (W.filter fun w => (e w).2 = r).image fun w => (e w).1

theorem mem_fiber (e : G ≃+ P × Q) (W : Finset G) (r : Q) (x : P) :
    x ∈ fiber e W r ↔ e.symm (x, r) ∈ W := by
  classical
  unfold fiber
  constructor
  · intro hx
    obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp hx
    obtain ⟨hwW, hwr⟩ := Finset.mem_filter.mp hw
    have he : e w = (x, r) := Prod.ext hwx hwr
    rwa [← he, e.symm_apply_apply]
  · intro hw
    exact Finset.mem_image.mpr
      ⟨e.symm (x, r), Finset.mem_filter.mpr ⟨hw, by simp⟩, by simp⟩

theorem card_eq_sum_fibers [Fintype Q] (e : G ≃+ P × Q) (W : Finset G) :
    W.card = ∑ r : Q, (fiber e W r).card := by
  classical
  calc
    W.card = ∑ r : Q, (W.filter fun w => (e w).2 = r).card :=
      Finset.card_eq_sum_card_fiberwise (s := W) (t := Finset.univ) (f := fun w => (e w).2)
        (fun _ _ => Finset.mem_univ _)
    _ = ∑ r : Q, (fiber e W r).card := by
      apply Finset.sum_congr rfl
      intro r _
      symm
      apply Finset.card_image_of_injOn
      intro w hw z hz he
      apply e.injective
      exact Prod.ext he ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hz).2.symm)

/-- The image of `C × {0}` in the original group. -/
noncomputable def liftComplement (e : G ≃+ P × Q) (C : Finset P) : Finset G := by
  classical
  exact C.image fun c => e.symm (c, 0)

theorem mem_liftComplement (e : G ≃+ P × Q) (C : Finset P) (z : G) :
    z ∈ liftComplement e C ↔ (e z).1 ∈ C ∧ (e z).2 = 0 := by
  classical
  unfold liftComplement
  constructor
  · intro hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    simpa using hc
  · rintro ⟨hc, hz⟩
    refine Finset.mem_image.mpr ⟨(e z).1, hc, ?_⟩
    apply e.injective
    rw [e.apply_symm_apply]
    exact Prod.ext rfl hz.symm

/-- Unique tilings of each fiber by one `C` give a unique tiling of `G`. -/
theorem lift_fiber_tilings (e : G ≃+ P × Q) (W : Finset G) (C : Finset P)
    (h : ∀ (r : Q) (x : P), ∃! t : (fiber e W r) × C, t.1.val + t.2.val = x) :
    ∀ z : G, ∃! t : W × (liftComplement e C), t.1.val + t.2.val = z := by
  intro z
  obtain ⟨⟨u, c⟩, hsum, hunique⟩ := h (e z).2 (e z).1
  let w : W := ⟨e.symm (u.val, (e z).2), (mem_fiber e W (e z).2 u.val).mp u.property⟩
  let v : liftComplement e C := ⟨e.symm (c.val, 0), (mem_liftComplement e C _).mpr (by simp)⟩
  refine ⟨(w, v), ?_, ?_⟩
  · apply e.injective
    change e (e.symm (u.val, (e z).2) + e.symm (c.val, 0)) = e z
    rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
    exact Prod.ext hsum (add_zero _)
  · rintro ⟨w', v'⟩ hsv
    have hcoords : e w'.val + e v'.val = e z := by
      rw [← map_add, show w'.val + v'.val = z from hsv]
    have hx' : (e w'.val).1 + (e v'.val).1 = (e z).1 := congrArg Prod.fst hcoords
    obtain ⟨hc', hv'r⟩ := (mem_liftComplement e C _).mp v'.property
    have hw'r : (e w'.val).2 = (e z).2 := by
      simpa [hv'r] using congrArg Prod.snd hcoords
    let u' : fiber e W (e z).2 := ⟨(e w'.val).1, (mem_fiber e W (e z).2 _).mpr (by
      simp [← hw'r])⟩
    let c' : C := ⟨(e v'.val).1, hc'⟩
    have hpair : (u', c') = (u, c) := hunique (u', c') hx'
    have hu1 : (e w'.val).1 = u.val :=
      congrArg (fun t : fiber e W (e z).2 × C => t.1.val) hpair
    have hc1 : (e v'.val).1 = c.val :=
      congrArg (fun t : fiber e W (e z).2 × C => t.2.val) hpair
    apply Prod.ext
    · apply Subtype.ext
      apply e.injective
      change e w'.val = e (e.symm (u.val, (e z).2))
      rw [e.apply_symm_apply]
      exact Prod.ext hu1 hw'r
    · apply Subtype.ext
      apply e.injective
      change e v'.val = e (e.symm (c.val, 0))
      rw [e.apply_symm_apply]
      exact Prod.ext hc1 hv'r

#print axioms fiber
#print axioms mem_fiber
#print axioms card_eq_sum_fibers
#print axioms liftComplement
#print axioms mem_liftComplement
#print axioms lift_fiber_tilings

end FugledeFibers
