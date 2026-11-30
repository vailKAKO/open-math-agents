import FugledePrimePower
import FugledeAudit.FiniteFourierBasics
import FiberTiling

/-!
# Common tiling complements when one prime-power component is saturated

This formalizes the fiber-counting argument of Malikiosis,
*On the structure of spectral and tiling subsets of cyclic groups*,
Proposition 6.2. The digit spectrum is chosen from the common spectrum
before the physical set. All fibers have that spectrum after saturation.
-/

namespace FugledeSaturation

open Finset Polynomial FugledePrimePower FugledeFibers

noncomputable section

theorem swap_orthogonal {N : ℕ} [NeZero N] (W K : Finset (ZMod N))
    (hpos : 0 < W.card) (hcard : K.card = W.card) (horth : OrthogonalOn K W) :
    OrthogonalOn W K := by
  have sp : FugledeAudit.IsCyclicSpectralPair W K := by
    refine ⟨Finset.card_pos.mp hpos, hcard.symm, ?_⟩
    intro u hu v hv huv
    simpa only [FugledeAudit.cyclicFourierEntry, literalPhase_eq_stdAddChar, mul_comm] using
      horth u hu v hv huv
  intro u hu v hv huv
  simpa only [FugledeAudit.cyclicFourierEntry, literalPhase_eq_stdAddChar, mul_comm] using
    (FugledeAudit.spectral_pair_swap W K sp).2.2 u hu v hv huv

theorem order_of_same_fiber_difference {G P Q : Type*}
    [AddCommGroup G] [AddCommGroup P] [AddCommGroup Q]
    (e : G ≃+ P × Q) (x y : P) (r : Q) :
    addOrderOf (e.symm (x, r) - e.symm (y, r)) = addOrderOf (x - y) := by
  rw [← map_sub]
  change addOrderOf (e.symm (x - y, r - r)) = _
  rw [sub_self, e.symm.addOrderOf_eq]
  exact addOrderOf_injective (AddMonoidHom.inl P Q)
    (fun _ _ he => congrArg Prod.fst he) (x - y)

/-- The CRT decomposition into the two coprime prime-power components. -/
def coordinates (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ZMod (p ^ a * q ^ b) ≃+ ZMod (p ^ a) × ZMod (q ^ b) :=
  (ZMod.chineseRemainder (((Nat.coprime_primes hp hq).mpr hpq).pow a b)).toAddEquiv

/-- The p-power cyclotomic factors of the fixed spectrum's mask. -/
def primaryPositions {N : ℕ} (p a : ℕ) (K : Finset (ZMod N)) : Finset ℕ := by
  classical
  exact (range a).filter (fun j => cyclotomic (p ^ (j + 1)) ℤ ∣ mask K)

private theorem mem_primaryPositions {N p a : ℕ} {K : Finset (ZMod N)} {j : ℕ} :
    j ∈ primaryPositions p a K ↔
      j < a ∧ cyclotomic (p ^ (j + 1)) ℤ ∣ mask K := by
  classical
  rw [primaryPositions, mem_filter, mem_range]

private theorem fiber_orthogonal_on_digits {p q a b : ℕ} (hp : p.Prime)
    [NeZero (p ^ a)] [NeZero (p ^ a * q ^ b)]
    (e : ZMod (p ^ a * q ^ b) ≃+ ZMod (p ^ a) × ZMod (q ^ b))
    (W K : Finset (ZMod (p ^ a * q ^ b))) (E : Finset (ZMod (p ^ a)))
    (hreverse : OrthogonalOn W K)
    (hmask : mask E = ∏ j ∈ primaryPositions p a K, cyclotomic (p ^ (j + 1)) ℤ)
    (r : ZMod (q ^ b)) : OrthogonalOn (fiber e W r) E := by
  intro x hx y hy hxy
  let u := e.symm (x, r)
  let v := e.symm (y, r)
  have hu : u ∈ W := (mem_fiber e W r x).mp hx
  have hv : v ∈ W := (mem_fiber e W r y).mp hy
  have huv : u ≠ v := fun h => hxy (congrArg Prod.fst (e.symm.injective h))
  obtain ⟨j, hj, horder⟩ := order_position hp (x - y) (sub_ne_zero.mpr hxy)
  have huorder : addOrderOf (u - v) = p ^ (j + 1) :=
    (order_of_same_fiber_difference e x y r).trans horder
  have hzero : characterSum K (u - v) = 0 := by
    simpa only [literalPhase_eq_stdAddChar, characterSum] using hreverse u hu v hv huv
  have hjK : j ∈ primaryPositions p a K := mem_primaryPositions.mpr
    ⟨hj, (cyclotomic_dvd_mask_iff K (u - v) _ (pow_pos hp.pos _) huorder).mpr hzero⟩
  have hd : cyclotomic (p ^ (j + 1)) ℤ ∣ mask E := by
    rw [hmask]
    exact dvd_prod_of_mem _ hjK
  have hz := (cyclotomic_dvd_mask_iff E (x - y) _ (pow_pos hp.pos _) horder).mp hd
  simpa only [literalPhase_eq_stdAddChar, characterSum] using hz

/-- Every projected fiber has one fixed spectrum, selected from the original
common spectrum. Its size is forced by the actual cardinality of W. -/
theorem common_fiber_spectra (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (K : Finset (ZMod (p ^ a * q ^ b))) :
    let e := coordinates p q a b hp hq hpq
    let S := primaryPositions p a K
    ∃ E : Finset (ZMod (p ^ a)), E.card = p ^ S.card ∧
      mask E = ∏ j ∈ S, cyclotomic (p ^ (j + 1)) ℤ ∧
      ∀ W : Finset (ZMod (p ^ a * q ^ b)), 0 < W.card → K.card = W.card →
        q ^ b ∣ W.card → OrthogonalOn K W →
        W.card = q ^ b * E.card ∧
          ∀ r, (fiber e W r).card = E.card ∧ OrthogonalOn E (fiber e W r) := by
  classical
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (q ^ b) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let : NeZero (p ^ a * q ^ b) := ⟨mul_ne_zero (NeZero.ne (p ^ a)) (NeZero.ne (q ^ b))⟩
  let e := coordinates p q a b hp hq hpq
  let S := primaryPositions p a K
  obtain ⟨E, hEcard, hmask⟩ :=
    exists_digit_mask p a hp S (fun j hj => (mem_primaryPositions.mp hj).1)
  change mask E = ∏ j ∈ S, cyclotomic (p ^ (j + 1)) ℤ at hmask
  refine ⟨E, hEcard, hmask, ?_⟩
  intro W hpos hcard hqMass horth
  have hEpos : 0 < E.card := hEcard.symm ▸ pow_pos hp.pos _
  have hreverse := swap_orthogonal W K hpos hcard horth
  have hfiber (r : ZMod (q ^ b)) : OrthogonalOn (fiber e W r) E :=
    fiber_orthogonal_on_digits hp e W K E hreverse hmask r
  have hbound (r : ZMod (q ^ b)) : (fiber e W r).card ≤ E.card := by
    apply card_le_of_character_orthogonality E (fiber e W r) (card_pos.mp hEpos)
    intro x hx y hy hxy
    simpa only [literalPhase_eq_stdAddChar, characterSum] using hfiber r x hx y hy hxy
  have hcardSum := card_eq_sum_fibers e W
  have hsupper : (∑ r : ZMod (q ^ b), (fiber e W r).card) ≤ ∑ _r : ZMod (q ^ b), E.card :=
    sum_le_sum (fun r _ => hbound r)
  have hupper : W.card ≤ q ^ b * E.card := by
    rw [hcardSum]
    simpa only [sum_const, card_univ, ZMod.card, Nat.nsmul_eq_mul] using hsupper
  have hpcard : p ^ S.card ∣ K.card :=
    card_dvd_of_cyclotomic hp S K (fun _ hj => (mem_primaryPositions.mp hj).2)
  have hpmass : E.card ∣ W.card := by rwa [hEcard, ← hcard]
  have hcop : (q ^ b).Coprime E.card := by
    rw [hEcard]
    exact ((Nat.coprime_primes hq hp).mpr hpq.symm).pow b S.card
  have hmultiple := hcop.mul_dvd_of_dvd_of_dvd hqMass hpmass
  have heq : W.card = q ^ b * E.card :=
    le_antisymm hupper (Nat.le_of_dvd hpos hmultiple)
  have hsum : (∑ r : ZMod (q ^ b), (fiber e W r).card) = ∑ _r : ZMod (q ^ b), E.card := by
    rw [← hcardSum]
    simpa only [sum_const, card_univ, ZMod.card, Nat.nsmul_eq_mul] using heq
  refine ⟨heq, fun r => ?_⟩
  have heach := (sum_eq_sum_iff_of_le (fun i _ => hbound i)).mp hsum r (mem_univ r)
  exact ⟨heach, swap_orthogonal E (fiber e W r) hEpos heach (hfiber r)⟩

/-- A complement with zero right coordinate works for every compatible set.
It is chosen from K, before the family and the set to be tiled. -/
theorem common_saturated_complement (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (K : Finset (ZMod (p ^ a * q ^ b))) :
    let e := coordinates p q a b hp hq hpq
    ∃ C : Finset (ZMod (p ^ a)), ∀ W : Finset (ZMod (p ^ a * q ^ b)),
      0 < W.card → K.card = W.card → q ^ b ∣ W.card → OrthogonalOn K W →
      TilesWith W (liftComplement e C) := by
  let e := coordinates p q a b hp hq hpq
  obtain ⟨E, hE, _, hf⟩ := common_fiber_spectra p q a b hp hq hpq K
  obtain ⟨C, _, _, hC⟩ := exists_complement_primePow p a hp E
  refine ⟨C, fun W hpos hcard hdiv horth => ?_⟩
  have hEpos : 0 < E.card := hE.symm ▸ pow_pos hp.pos _
  have hr := (hf W hpos hcard hdiv horth).2
  exact lift_fiber_tilings e W C (fun r => hC (fiber e W r)
    ((hr r).1.symm ▸ hEpos) (hr r).1.symm (hr r).2)

end

end FugledeSaturation

#print axioms FugledeSaturation.swap_orthogonal
#print axioms FugledeSaturation.order_of_same_fiber_difference
#print axioms FugledeSaturation.coordinates
#print axioms FugledeSaturation.primaryPositions
#print axioms FugledeSaturation.common_fiber_spectra
#print axioms FugledeSaturation.common_saturated_complement
