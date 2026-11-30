import SaturatedFuglede
import CyclicFibers

/-!
# Descending periodic common spectra to cyclic slices

Every physical residue slice of a set with the full preimage of a quotient
spectrum has that quotient spectrum. The same complement lifts across all
slices and all physical sets. The prime-coset and square-free arguments in
Malikiosis, Proposition 8.4, and Kiss–Malikiosis–Somlai–Vizer, Lemma 2.8,
motivate the descent. The signed character calculation allows common primes
in the two factors of the cyclic order.
-/

namespace FugledePeriodic

open Finset FugledePrimePower FugledeCyclicFibers

noncomputable section

/-- Reduction to the cyclic group containing the smaller spectrum. -/
def quotient (M d : ℕ) : ZMod (M * d) →+* ZMod M :=
  ZMod.castHom (dvd_mul_right M d) (ZMod M)

private def dualPoint {M d : ℕ} (u : ZMod M) (k : ZMod d) : ZMod (M * d) :=
  ((M * k.val + u.val : ℕ) : ZMod (M * d))

private def dualEquiv (M d : ℕ) [NeZero M] [NeZero d] :
    ZMod M × ZMod d ≃ ZMod (M * d) :=
  (Equiv.prodComm (ZMod M) (ZMod d)).trans ((pointEquiv d M).trans
    (ZMod.ringEquivCongr (Nat.mul_comm d M)).toEquiv)

private theorem dualEquiv_apply {M d : ℕ} [NeZero M] [NeZero d] (u : ZMod M) (k : ZMod d) :
    dualEquiv M d (u, k) = dualPoint u k := by
  change ZMod.ringEquivCongr (Nat.mul_comm d M) (pointEquiv d M (k, u)) = _
  rw [pointEquiv_apply]
  exact map_natCast _ _

private theorem quotient_dualEquiv {M d : ℕ} [NeZero M] [NeZero d] (u : ZMod M) (k : ZMod d) :
    quotient M d (dualEquiv M d (u, k)) = u := by
  rw [dualEquiv_apply, dualPoint, map_natCast]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    zero_add, ZMod.natCast_zmod_val]

/-- The full preimage of `K` under `quotient`, with each fiber enumerated once. -/
def periodicSpectrum {M d : ℕ} [NeZero M] [NeZero d] (K : Finset (ZMod M)) :
    Finset (ZMod (M * d)) :=
  (K ×ˢ (univ : Finset (ZMod d))).map (dualEquiv M d).toEmbedding

theorem mem_periodicSpectrum {M d : ℕ} [NeZero M] [NeZero d]
    (K : Finset (ZMod M)) (ξ : ZMod (M * d)) :
    ξ ∈ periodicSpectrum K ↔ quotient M d ξ ∈ K := by
  obtain ⟨⟨u, k⟩, rfl⟩ := (dualEquiv M d).surjective ξ
  rw [quotient_dualEquiv]
  simp [periodicSpectrum]

theorem card_periodicSpectrum {M d : ℕ} [NeZero M] [NeZero d] (K : Finset (ZMod M)) :
    (periodicSpectrum (d := d) K).card = d * K.card := by
  rw [periodicSpectrum, card_map, card_product, card_univ, ZMod.card, Nat.mul_comm]

private theorem scaled_char (M d : ℕ) [NeZero M] [NeZero d] (z : ℤ) :
    ZMod.stdAddChar ((d * z : ℤ) : ZMod (M * d)) =
      ZMod.stdAddChar (z : ZMod M) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  apply congrArg Complex.exp
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h : (d : ℂ) * (z : ℂ) / ((M : ℂ) * (d : ℂ)) = (z : ℂ) / (M : ℂ) := by
    rw [mul_comm (M : ℂ) (d : ℂ)]
    exact mul_div_mul_left (z : ℂ) (M : ℂ) hd
  simpa only [mul_div_assoc] using
    congrArg (fun t : ℂ => 2 * (Real.pi : ℂ) * Complex.I * t) h

/-- The character of a difference in one physical slice depends only on the
quotient frequency. The lift of the frequency may be any member of its fiber. -/
theorem slice_phase {M d : ℕ} [NeZero M] [NeZero d]
    (x y : ZMod M) (r : ZMod d) (ξ : ZMod (M * d)) :
    ZMod.stdAddChar ((point x r - point y r) * ξ) =
      ZMod.stdAddChar ((x - y) * quotient M d ξ) := by
  let v : ℤ := ((x.val : ℤ) - y.val) * ξ.val
  have harg : (point x r - point y r) * ξ = ((d * v : ℤ) : ZMod (M * d)) := by
    rw [← ZMod.natCast_zmod_val ξ]
    simp only [point, v, Nat.cast_add, Nat.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    ring
  rw [harg, scaled_char]
  have hξ : quotient M d ξ = (ξ.val : ZMod M) :=
    (congrArg (quotient M d) (ZMod.natCast_zmod_val ξ).symm).trans (map_natCast _ _)
  simp only [v, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hξ]

private theorem reverse_fiber_orthogonality {M d : ℕ} [NeZero M] [NeZero d]
    (K : Finset (ZMod M)) (W : Finset (ZMod (M * d)))
    (h : OrthogonalOn W (periodicSpectrum K)) (r : ZMod d) : OrthogonalOn (fiber W r) K := by
  intro x hx y hy hxy
  have hne : point x r ≠ point y r := by
    intro he
    exact hxy (point_eq_iff.mp he).1
  have hzero : (∑ ξ ∈ periodicSpectrum K, ZMod.stdAddChar ((point x r - point y r) * ξ)) = 0 := by
    simpa only [literalPhase_eq_stdAddChar] using
      h (point x r) ((mem_fiber W r x).mp hx) (point y r) ((mem_fiber W r y).mp hy) hne
  rw [periodicSpectrum, sum_map, sum_product] at hzero
  simp only [Equiv.toEmbedding_apply, slice_phase, quotient_dualEquiv, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, ← mul_sum] at hzero
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simpa only [literalPhase_eq_stdAddChar] using (mul_eq_zero.mp hzero).resolve_left hd

/-- The full-preimage spectrum gives the same smaller spectrum in every
physical residue slice, with exact size in each slice. -/
theorem common_fiber_spectra {M d : ℕ} [NeZero M] [NeZero d]
    (K : Finset (ZMod M)) (W : Finset (ZMod (M * d))) (hpos : 0 < W.card)
    (hcard : (periodicSpectrum (d := d) K).card = W.card)
    (horth : OrthogonalOn (periodicSpectrum K) W) :
    ∀ r : ZMod d, (fiber W r).card = K.card ∧ OrthogonalOn K (fiber W r) := by
  have hmass := hcard.symm.trans (card_periodicSpectrum (d := d) K)
  have hmass_pos : 0 < d * K.card := hmass ▸ hpos
  have hKpos := pos_of_mul_pos_right hmass_pos (Nat.zero_le d)
  have hW := FugledeSaturation.swap_orthogonal W (periodicSpectrum K) hpos hcard horth
  have hreverse := reverse_fiber_orthogonality K W hW
  have hbound (r : ZMod d) : (fiber W r).card ≤ K.card := by
    apply card_le_of_character_orthogonality K (fiber W r) (card_pos.mp hKpos)
    intro x hx y hy hxy
    simpa only [literalPhase_eq_stdAddChar, characterSum] using hreverse r x hx y hy hxy
  have hsum : (∑ r : ZMod d, (fiber W r).card) = ∑ _r : ZMod d, K.card := by
    rw [← card_eq_sum_fibers W]
    simpa only [sum_const, card_univ, ZMod.card, Nat.nsmul_eq_mul] using hmass
  intro r
  have hsize := (sum_eq_sum_iff_of_le (fun i _ => hbound i)).mp hsum r (mem_univ r)
  exact ⟨hsize, FugledeSaturation.swap_orthogonal K (fiber W r) hKpos hsize (hreverse r)⟩

private theorem complement_for_spectrum {M : ℕ} [NeZero M]
    (hM : CommonAt M) (K : Finset (ZMod M)) :
    ∃ C : Finset (ZMod M), ∀ W : Finset (ZMod M),
      0 < W.card → K.card = W.card → OrthogonalOn K W → TilesWith W C := by
  classical
  by_cases hK : 0 < K.card
  · let family := univ.filter (fun W : Finset (ZMod M) => W.card = K.card ∧ OrthogonalOn K W)
    obtain ⟨C, hc⟩ := hM K.card hK K family rfl (fun _ h => (mem_filter.mp h).2)
    exact ⟨C, fun W _ hcard horth => hc W (mem_filter.mpr ⟨mem_univ W, hcard.symm, horth⟩)⟩
  · exact ⟨∅, fun _ hpos hcard _ => (hK (hcard.symm ▸ hpos)).elim⟩

/-- A fixed complement in the smaller cyclic group lifts to every compatible
physical set of positive size with this periodic spectrum. -/
theorem common_periodic_complement {M d : ℕ} [NeZero M] [NeZero d]
    (hM : CommonAt M) (K : Finset (ZMod M)) :
    ∃ C : Finset (ZMod M), ∀ W : Finset (ZMod (M * d)), 0 < W.card →
      (periodicSpectrum (d := d) K).card = W.card → OrthogonalOn (periodicSpectrum K) W →
      TilesWith W (liftComplement (d := d) C) := by
  obtain ⟨C, hC⟩ := complement_for_spectrum hM K
  refine ⟨C, fun W hpos hcard horth => lift_fiber_tilings W C (fun r => ?_)⟩
  obtain ⟨hsize, hspec⟩ := common_fiber_spectra K W hpos hcard horth r
  have hmass := hcard.symm.trans (card_periodicSpectrum (d := d) K)
  have hmass_pos : 0 < d * K.card := hmass ▸ hpos
  have hKpos := pos_of_mul_pos_right hmass_pos (Nat.zero_le d)
  exact hC (fiber W r) (hsize.symm ▸ hKpos) hsize.symm hspec

end

end FugledePeriodic

#print axioms FugledePeriodic.quotient
#print axioms FugledePeriodic.periodicSpectrum
#print axioms FugledePeriodic.mem_periodicSpectrum
#print axioms FugledePeriodic.card_periodicSpectrum
#print axioms FugledePeriodic.slice_phase
#print axioms FugledePeriodic.common_fiber_spectra
#print axioms FugledePeriodic.common_periodic_complement
