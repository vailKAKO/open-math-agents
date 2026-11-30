import RepeatedPrimeControls
import TwoPrimePowerAlgebra

/-! Boundary tests for a common spectrum throughout the admissible repeated-prime domain. -/

namespace FugledeTwoPrimeBoundary
open Finset FugledePrimePower RepeatedPrimeControls FugledeTwoPrimePower

private theorem forbidden_shift {W C : Finset (ZMod 36)} (ht : TilesWith W C)
    {d c : ZMod 36} (h0 : 0 ∈ W) (hd : d ∈ W) (hn : d ≠ 0) (hc : c ∈ C) :
    c + d ∉ C := by
  intro hcd
  let u : W × C := (⟨d, hd⟩, ⟨c, hc⟩)
  let v : W × C := (⟨0, h0⟩, ⟨c + d, hcd⟩)
  have hu : u.1.val + u.2.val = c + d := add_comm _ _
  have hv : v.1.val + v.2.val = c + d := zero_add _
  have he : u = v := (ht (c + d)).unique hu hv
  exact hn (congrArg (fun x : W × C => x.1.val) he)

private theorem shift_three {C : Finset (ZMod 36)} (ht : TilesWith spectrum C)
    (c : ZMod 36) (hc : c ∈ C) : c + 3 ∈ C := by
  have h1 : c + 1 ∉ C := forbidden_shift ht (by decide) (by decide) (by decide) hc
  have h2 : c + 2 ∉ C := forbidden_shift ht (by decide) (by decide) (by decide) hc
  obtain ⟨⟨⟨w, hw⟩, ⟨d, hd⟩⟩, hsum, _⟩ := ht (c + 3)
  change w + d = c + 3 at hsum
  simp only [RepeatedPrimeControls.spectrum, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · simp only [zero_add] at hsum
    simpa only [← hsum] using hd
  · have he : d = c + 2 := by linear_combination hsum
    exact (h2 (he ▸ hd)).elim
  · have he : d = c + 1 := by linear_combination hsum
    exact (h1 (he ▸ hd)).elim

private theorem reverse_spectrum : OrthogonalOn tile0 spectrum := by
  intro x hx y hy hxy
  have ho : addOrderOf (x - y) = 3 := by
    have hval : 36 / Nat.gcd 36 (x-y).val = 3 :=
      (show ∀ s t : ZMod 36, s ∈ tile0 → t ∈ tile0 → s ≠ t →
        36 / Nat.gcd 36 (s-t).val = 3 by decide) x y hx hy hxy
    simpa only [ZMod.natCast_zmod_val] using
      ((ZMod.addOrderOf_coe (x-y).val (n := 36) (by decide)).trans hval)
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (x-y)) 3 := ho ▸ primitive_stdAddChar_at (x-y)
  have hs : 1 + ZMod.stdAddChar (x-y) + ZMod.stdAddChar (x-y)^2 = 0 := by
    simpa only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] using hprim.geom_sum_eq_zero (by decide)
  have ht : ZMod.stdAddChar ((x-y)*2) = ZMod.stdAddChar (x-y)^2 := by
    rw [← AddChar.map_nsmul_eq_pow]
    congr 1
    rw [two_nsmul]
    ring
  simp (disch := decide) only [RepeatedPrimeControls.spectrum, sum_insert, sum_singleton, literalPhase_eq_stdAddChar,
    mul_zero, AddChar.map_zero_eq_one, mul_one, ht]
  linear_combination hs

/-- Within the positive admissible domain at N=36, the order of the witness and spectrum matters. -/
theorem common_size_cannot_precede_spectrum :
    tile0.card = 3 ∧ spectrum.card = 3 ∧ (¬(2 : ℕ) ∣ 3) ∧
      OrthogonalOn spectrum tile0 ∧ OrthogonalOn tile0 spectrum ∧
      ¬ ∃ C : Finset (ZMod 36), TilesWith tile0 C ∧ TilesWith spectrum C := by
  refine ⟨by decide, by decide, by decide, (family_hypotheses tile0 (by decide)).2, reverse_spectrum, ?_⟩
  rintro ⟨C, hG, hI⟩
  obtain ⟨u, _, _⟩ := hI 0
  let c := u.2.val
  have hc : c ∈ C := u.2.property
  have h3 := shift_three hI c hc
  have h6 := shift_three hI _ h3
  have h9 := shift_three hI _ h6
  have h12 := shift_three hI _ h9
  have hsum : c+3+3+3+3 = c+12 := by ring
  rw [hsum] at h12
  exact forbidden_shift hG (by decide) (show (12 : ZMod 36) ∈ tile0 by decide) (by decide) hc h12

/-- With zero retained exponent, an inhabited admissible spectrum must have exactly one point. -/
theorem pure_unused_order_only_singletons (p q b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (W K : Finset (ZMod (p^0 * q^b))) (hcard : K.card = W.card) (hpos : 0 < W.card)
    (hnd : ¬q ∣ W.card) (ho : OrthogonalOn K W) : W.card = 1 := by
  have inj := injective_spectrum_projection hp hq hpq W K hnd ho
  have hle := (K.image (reduceLeft (p^0) (q^b))).card_le_univ
  rw [card_image_of_injOn inj, hcard] at hle
  have h : Fintype.card (ZMod (p^0)) = 1 := by simp
  omega

/-- A positive nondividing size and a colliding frequency set are possible input to an empty family. -/
theorem colliding_spectrum_without_member :
    let K : Finset (ZMod 36) := {0,9,18,27,1}
    K.card = 5 ∧ (¬(2 : ℕ) ∣ 5) ∧ (¬(5 : ℕ) ∣ 36) ∧
      ¬Set.InjOn (reduceLeft (3^2) (2^2)) (K : Set (ZMod 36)) ∧
      ∀ W : Finset (ZMod 36), W.card = 5 → ¬ OrthogonalOn K W := by
  let K : Finset (ZMod 36) := {0,9,18,27,1}
  have hn : ¬Set.InjOn (reduceLeft (3^2) (2^2)) (K : Set (ZMod 36)) := by
    intro hi
    have he : reduceLeft (3^2) (2^2) 0 = reduceLeft (3^2) (2^2) 9 := by decide
    exact (show (0 : ZMod 36) ≠ 9 by decide) (hi (show (0 : ZMod 36) ∈ K by decide)
      (show (9 : ZMod 36) ∈ K by decide) he)
  refine ⟨by decide,by decide,by decide,hn,?_⟩
  intro W hw ho
  exact hn (injective_spectrum_projection (p:=3) (q:=2) (a:=2) (b:=2) (by decide) (by decide) (by decide)
    W K (hw ▸ show ¬ (2 : ℕ) ∣ 5 by decide) ho)

end FugledeTwoPrimeBoundary

#print axioms FugledeTwoPrimeBoundary.common_size_cannot_precede_spectrum
#print axioms FugledeTwoPrimeBoundary.pure_unused_order_only_singletons
#print axioms FugledeTwoPrimeBoundary.colliding_spectrum_without_member
