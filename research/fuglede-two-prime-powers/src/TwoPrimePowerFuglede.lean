import TwoPrimePowerAlgebra
import ModularFourier

/-!
# Common complements at two-prime-power moduli with one unused prime

Malikiosis, *On the structure of spectral and tiling subsets of cyclic groups*,
Theorem 6.1, proves the individual tiling result by reducing mask coefficients
modulo the unused prime. We select the digit positions from the common spectrum
and count through a faithful additive character in the residue characteristic.
-/

namespace FugledeTwoPrimePower

open Finset Polynomial FugledePrimePower

noncomputable section

private theorem prime_not_dvd_pow_of_distinct {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (a : ℕ) : ¬q ∣ p ^ a := by
  intro h
  exact hpq ((hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h)).resolve_left hq.ne_one).symm

private theorem divisor_of_position {p q a b j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (W K : Finset (ZMod (p ^ a * q ^ b))) (horth : OrthogonalOn K W)
    (hj : j ∈ positions p a (K.image (reduceLeft (p ^ a) (q ^ b)))) :
    cyclotomic (p ^ (j + 1)) (ZMod q) ∣ (mask W).map (Int.castRingHom (ZMod q)) := by
  let : NeZero (p ^ a * q ^ b) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)⟩
  let π := reduceLeft (p ^ a) (q ^ b)
  obtain ⟨_, x, hx, y, hy, hxy, horder⟩ := mem_positions_iff.mp hj
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  have huv : u ≠ v := fun h => hxy (congrArg π h)
  have hzero : characterSum W (u - v) = 0 := by
    simpa only [literalPhase_eq_stdAddChar, characterSum] using horth u hu v hv huv
  obtain ⟨i, _, hi⟩ := order_eq_left_mul_primePow hp hq hpq (u - v)
  have he : addOrderOf (u - v) = p ^ (j + 1) * q ^ i := by
    rw [hi, map_sub, horder]
  have hd := (cyclotomic_dvd_mask_iff W (u - v) _
    (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) he).mpr hzero
  exact cyclotomic_projection_divisor hp hq hpq (mask W) hd

private theorem card_le_positions {p a : ℕ} (hp : p.Prime) [NeZero (p ^ a)]
    (K : Finset (ZMod (p ^ a))) : K.card ≤ p ^ (positions p a K).card := by
  let S := positions p a K
  obtain ⟨E, hcard, hmask⟩ := exists_digit_mask p a hp S
    (fun _ hj => (mem_positions_iff.mp hj).1)
  rw [← hcard]
  apply card_le_of_character_orthogonality E K (card_pos.mp (hcard ▸ pow_pos hp.pos _))
  intro x hx y hy hxy
  obtain ⟨j, hj, horder⟩ := order_position hp (x - y) (sub_ne_zero.mpr hxy)
  have hmem : j ∈ S := mem_positions_iff.mpr ⟨hj, x, hx, y, hy, hxy, horder⟩
  apply (cyclotomic_dvd_mask_iff E (x - y) _ (pow_pos hp.pos _) horder).mp
  change _ ∣ (∑ z ∈ E, (X : ℤ[X]) ^ z.val)
  rw [hmask]
  exact dvd_prod_of_mem _ hmem

private theorem cast_mask_divisor {p q j N : ℕ} (W : Finset (ZMod N))
    (h : cyclotomic (p ^ (j + 1)) (ZMod q) ∣ (mask W).map (Int.castRingHom (ZMod q)))
    [Fact q.Prime] :
    cyclotomic (p ^ (j + 1)) (AlgebraicClosure (ZMod q)) ∣
      (mask W).map (Int.castRingHom (AlgebraicClosure (ZMod q))) := by
  simpa only [map_cyclotomic, Polynomial.map_map, RingHom.eq_intCast'] using
    Polynomial.map_dvd (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))) h

/-- At the p-power quotient the common digit complement produces a bijective
sum map on the subtype of original points. This keeps all preimages in the
count until the result proves uniqueness. -/
theorem common_quotient_bijection (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (K : Finset (ZMod (p ^ a * q ^ b))) :
    let π := reduceLeft (p ^ a) (q ^ b)
    let T := range a \ positions p a (K.image π)
    ∃ C : Finset (ZMod (p ^ a)), C.card = p ^ T.card ∧
      mask C = ∏ j ∈ T, cyclotomic (p ^ (j + 1)) ℤ ∧
      ∀ W : Finset (ZMod (p ^ a * q ^ b)), K.card = W.card → ¬q ∣ W.card →
        OrthogonalOn K W → Function.Bijective (fun t : W × C => π t.1.val + t.2.val) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ a * q ^ b) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)⟩
  let π := reduceLeft (p ^ a) (q ^ b)
  let S := positions p a (K.image π)
  let T := range a \ S
  have hS (j : ℕ) (hj : j ∈ S) : j < a := (mem_positions_iff.mp hj).1
  have hT (j : ℕ) (hj : j ∈ T) : j < a := mem_range.mp (mem_sdiff.mp hj).1
  have hsum : S.card + T.card = a := by
    rw [add_comm, card_sdiff_add_card_eq_card (fun j hj => mem_range.mpr (hS j hj)), card_range]
  obtain ⟨C, hcardC, hmaskC⟩ := exists_digit_mask p a hp T hT
  change mask C = ∏ j ∈ T, cyclotomic (p ^ (j + 1)) ℤ at hmaskC
  refine ⟨C, hcardC, hmaskC, ?_⟩
  intro W hcard hnd horth
  have hKi : Set.InjOn π (K : Set (ZMod (p ^ a * q ^ b))) :=
    injective_spectrum_projection hp hq hpq W K hnd horth
  have hmass : W.card * C.card ≤ p ^ a := by
    have hbound := card_le_positions hp (K.image π)
    rw [card_image_of_injOn hKi, hcard] at hbound
    calc
      W.card * C.card ≤ p ^ S.card * C.card := Nat.mul_le_mul_right _ hbound
      _ = p ^ a := by rw [hcardC, ← pow_add, hsum]
  have hndC : ¬q ∣ C.card := hcardC ▸ prime_not_dvd_pow_of_distinct hp hq hpq T.card
  let F := AlgebraicClosure (ZMod q)
  have hmassNZ : ((W.card * C.card : ℕ) : F) ≠ 0 := by
    have hndMass : ¬q ∣ W.card * C.card := fun h => (hq.dvd_mul.mp h).elim hnd hndC
    have hMassMod : ((W.card * C.card : ℕ) : ZMod q) ≠ 0 :=
      fun h => hndMass ((ZMod.natCast_eq_zero_iff _ _).mp h)
    simpa only [map_natCast] using
      (map_ne_zero_iff (algebraMap (ZMod q) F) (algebraMap (ZMod q) F).injective).2 hMassMod
  obtain ⟨χ, hiχ⟩ := FugledeModularFourier.exists_injective_character q (p ^ a)
    (prime_not_dvd_pow_of_distinct hp hq hpq a)
  apply FugledeModularFourier.bijective_add_of_fourier χ hiχ
    (fun w : W => π w.val) (fun c : C => c.val)
    (by simpa only [Fintype.card_coe] using hmass)
    (by simpa only [Fintype.card_coe] using hmassNZ)
  intro k hk
  obtain ⟨j, hj, horder⟩ := order_position hp k hk
  have hroot : IsRoot (cyclotomic (p ^ (j + 1)) F) (χ k) := by
    have hprim := FugledeModularFourier.isPrimitiveRoot_apply χ hiχ k
    rw [horder] at hprim
    exact hprim.isRoot_cyclotomic (pow_pos hp.pos _)
  rw [Finset.sum_coe_sort W (fun w => χ (k * π w)),
    Finset.sum_coe_sort C (fun c => χ (k * c))]
  by_cases hjs : j ∈ S
  · rw [← eval_mask_eq_projected_sum π χ W k]
    have hd := cast_mask_divisor W (divisor_of_position hp hq hpq W K horth hjs)
    rw [eval_eq_zero_of_dvd_of_eval_eq_zero hd hroot, zero_mul]
  · have hjt : j ∈ T := mem_sdiff.mpr ⟨mem_range.mpr hj, hjs⟩
    have hdZ : cyclotomic (p ^ (j + 1)) ℤ ∣ mask C := by
      rw [hmaskC]
      exact dvd_prod_of_mem _ hjt
    have hd : cyclotomic (p ^ (j + 1)) F ∣ (mask C).map (Int.castRingHom F) := by
      simpa only [map_cyclotomic_int] using Polynomial.map_dvd (Int.castRingHom F) hdZ
    have he : (∑ c ∈ C, χ (k * c)) = 0 := by
      rw [← eval_eq_zero_of_dvd_of_eval_eq_zero hd hroot]
      simpa only [RingHom.id_apply] using
        (eval_mask_eq_projected_sum (RingHom.id (ZMod (p ^ a))) χ C k).symm
    rw [he, mul_zero]

private theorem lift_bijective_sum {N M : ℕ} [NeZero N] (π : ZMod N →+* ZMod M)
    (W : Finset (ZMod N)) (C : Finset (ZMod M))
    (h : Function.Bijective (fun t : W × C => π t.1.val + t.2.val)) :
    TilesWith W (univ.filter fun c => π c ∈ C) := by
  intro x
  obtain ⟨⟨w, c⟩, hc⟩ := h.2 (π x)
  change π w.val + c.val = π x at hc
  have ht : π (x - w.val) = c.val := by
    rw [map_sub, ← hc]
    abel
  refine ⟨(w, ⟨x - w.val, mem_filter.mpr ⟨mem_univ _, ht ▸ c.property⟩⟩),
    by change w.val + (x - w.val) = x; abel, ?_⟩
  intro v hv
  let t : W × C := (v.1, ⟨π v.2.val, (mem_filter.mp v.2.property).2⟩)
  have hv' : π t.1.val + t.2.val = π w.val + c.val := by
    change π v.1.val + π v.2.val = π w.val + c.val
    rw [← map_add, hv, hc]
  have htw : t = (w, c) := h.1 hv'
  have hw : v.1.val = w.val := congrArg (fun e : W × C => e.1.val) htw
  refine Prod.ext (Subtype.ext hw) (Subtype.ext ?_)
  change v.2.val = x - w.val
  rw [hw] at hv
  exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hv)

/-- One finite complement works for all compatible physical sets at once.
The construction uses the common spectrum, before any set to be tiled. -/
theorem common_complement (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (K : Finset (ZMod (p ^ a * q ^ b))) :
    ∃ C : Finset (ZMod (p ^ a * q ^ b)), ∀ W : Finset (ZMod (p ^ a * q ^ b)),
      K.card = W.card → (¬q ∣ W.card) → OrthogonalOn K W → TilesWith W C := by
  let : NeZero (p ^ a * q ^ b) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero)⟩
  let π := reduceLeft (p ^ a) (q ^ b)
  obtain ⟨C, _, _, hC⟩ := common_quotient_bijection p q a b hp hq hpq K
  exact ⟨univ.filter (fun c => π c ∈ C), fun W hcard hnd horth =>
    lift_bijective_sum π W C (hC W hcard hnd horth)⟩

end

end FugledeTwoPrimePower
