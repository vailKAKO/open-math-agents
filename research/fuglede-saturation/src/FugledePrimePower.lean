import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# A common cyclic tiling complement at every prime-power modulus

The prime-power case of the registered common-spectrum implication uses
the digit masks of Kolountzakis and Malikiosis, arXiv:1612.01328, §4.
Selecting the positions from the differences of the common spectrum
follows @Alewawa's 2026-11-28 note on the common-tiling parent.
The mask divisibility proof follows @cole-dexter's accepted proof of
Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1.H1.
-/

namespace FugledePrimePower

noncomputable section

def literalPhase {N : ℕ} (a b w : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (((a.val : ℝ) - (b.val : ℝ)) * (w.val : ℝ) / (N : ℝ)))

def OrthogonalOn {N : ℕ} (K W : Finset (ZMod N)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∑ w ∈ W, literalPhase a b w = 0

def TilesWith {N : ℕ} (W C : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N, ∃! q : {w // w ∈ W} × {c // c ∈ C}, q.1.1 + q.2.1 = m

def CommonAt (N : ℕ) : Prop :=
  ∀ (size : ℕ), 0 < size →
    ∀ (K : Finset (ZMod N)) (family : Finset (Finset (ZMod N))),
      K.card = size →
      (∀ W ∈ family, W.card = size ∧ OrthogonalOn K W) →
      ∃ C : Finset (ZMod N), ∀ W ∈ family, TilesWith W C

def IndividualAt (N : ℕ) : Prop :=
  ∀ (W K : Finset (ZMod N)), 0 < W.card → K.card = W.card →
    OrthogonalOn K W → ∃ C : Finset (ZMod N), TilesWith W C

theorem common_registration :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H2 ↔
      ∀ N : ℕ, NeZero N → CommonAt N := Iff.rfl

theorem individual_registration :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.H1 ↔
      ∀ N : ℕ, NeZero N → IndividualAt N := Iff.rfl

theorem individual_of_common {N : ℕ} (h : CommonAt N) : IndividualAt N := by
  classical
  intro W K hpos hcard horth
  obtain ⟨C, ht⟩ := h W.card hpos K {W} hcard (by
    intro S hS
    rw [Finset.mem_singleton.mp hS]
    exact ⟨rfl, horth⟩)
  exact ⟨C, ht W (Finset.mem_singleton.mpr rfl)⟩

theorem literalPhase_eq_stdAddChar {N : ℕ} [NeZero N] (a b w : ZMod N) :
    literalPhase a b w = ZMod.stdAddChar ((a - b) * w) := by
  let z : ℤ := ((a.val : ℤ) - b.val) * w.val
  have hz : (z : ZMod N) = (a - b) * w := by
    simp only [z, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hz, ZMod.stdAddChar_coe, literalPhase]
  congr 1
  push_cast [z]
  ring

end

end FugledePrimePower

namespace FugledePrimePower

open Finset Polynomial

noncomputable section

/-- The mask of a finite cyclic set uses the representatives from `0` to `N-1`.
The mask and minimal-polynomial argument follow @cole-dexter's accepted
`Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1.H1` proof. -/
def mask {N : ℕ} (W : Finset (ZMod N)) : ℤ[X] := ∑ w ∈ W, X ^ w.val

def characterSum {N : ℕ} [NeZero N] (W : Finset (ZMod N)) (k : ZMod N) : ℂ :=
  ∑ w ∈ W, ZMod.stdAddChar (k * w)

theorem primitive_stdAddChar_at {N : ℕ} [NeZero N] (k : ZMod N) :
    IsPrimitiveRoot (ZMod.stdAddChar k) (addOrderOf k) := by
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one]
  · intro i hi
    rw [← AddChar.map_nsmul_eq_pow, ← (ZMod.stdAddChar (N := N)).map_zero_eq_one] at hi
    exact addOrderOf_dvd_of_nsmul_eq_zero (ZMod.injective_stdAddChar hi)

theorem aeval_mask_stdAddChar {N : ℕ} [NeZero N] (W : Finset (ZMod N)) (k : ZMod N) :
    aeval (ZMod.stdAddChar k) (mask W) = characterSum W k := by
  simp only [mask, characterSum, map_sum, map_pow, aeval_X]
  refine sum_congr rfl fun w _ => ?_
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

theorem cyclotomic_dvd_mask_iff {N : ℕ} [NeZero N] (W : Finset (ZMod N)) (k : ZMod N)
    (d : ℕ) (hd : 0 < d) (hk : addOrderOf k = d) :
    cyclotomic d ℤ ∣ mask W ↔ characterSum W k = 0 := by
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar k) d := hk ▸ primitive_stdAddChar_at k
  rw [cyclotomic_eq_minpoly hprim hd, ← aeval_mask_stdAddChar W k]
  exact (minpoly.isIntegrallyClosed_dvd_iff (hprim.isIntegral hd) (mask W)).symm

/-- For positive prime-power modulus, every nonzero element has positive prime-power order. -/
theorem order_position {p n : ℕ} (hp : p.Prime) [NeZero (p ^ n)]
    (k : ZMod (p ^ n)) (hk : k ≠ 0) : ∃ j < n, addOrderOf k = p ^ (j + 1) := by
  have hdiv : addOrderOf k ∣ p ^ n := by
    simpa only [ZMod.card] using (addOrderOf_dvd_card (x := k))
  obtain ⟨i, hi, horder⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hk (AddMonoid.addOrderOf_eq_one_iff.mp (horder.trans (pow_zero p)))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  exact ⟨j, by omega, horder⟩

/-- Position `j` records a difference of additive order `p^(j+1)`. -/
def positions (p n : ℕ) (K : Finset (ZMod (p ^ n))) : Finset ℕ := by
  classical
  exact (range n).filter fun j => ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ addOrderOf (a - b) = p ^ (j + 1)

theorem mem_positions_iff {p n : ℕ} {K : Finset (ZMod (p ^ n))} {j : ℕ} :
    j ∈ positions p n K ↔
      j < n ∧ ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ addOrderOf (a - b) = p ^ (j + 1) := by
  classical
  rw [positions, mem_filter, mem_range]

theorem mask_dvd_of_position {p n : ℕ} (hp : p.Prime) [NeZero (p ^ n)]
    (K W : Finset (ZMod (p ^ n)))
    (horth : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → characterSum W (a - b) = 0)
    {j : ℕ} (hj : j ∈ positions p n K) : cyclotomic (p ^ (j + 1)) ℤ ∣ mask W := by
  obtain ⟨_, a, ha, b, hb, hab, hd⟩ := mem_positions_iff.mp hj
  exact (cyclotomic_dvd_mask_iff W (a - b) _ (pow_pos hp.pos _) hd).mpr (horth a ha b hb hab)

/-- Distinct positions supply distinct coprime factors. Evaluation at one counts
the finite set and sends each prime-power cyclotomic factor to `p`. -/
theorem card_dvd_of_cyclotomic {N p : ℕ} (hp : p.Prime) (S : Finset ℕ) (W : Finset (ZMod N))
    (hS : ∀ j ∈ S, cyclotomic (p ^ (j + 1)) ℤ ∣ mask W) : p ^ S.card ∣ W.card := by
  let : Fact p.Prime := ⟨hp⟩
  have hmonic : (∏ j ∈ S, cyclotomic (p ^ (j + 1)) ℤ).Monic :=
    monic_prod_of_monic _ _ (fun j _ => cyclotomic.monic (p ^ (j + 1)) ℤ)
  have hprod : (∏ j ∈ S, cyclotomic (p ^ (j + 1)) ℤ) ∣ mask W := by
    rw [← Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective hmonic, Polynomial.map_prod]
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      simp only [Function.onFun, map_cyclotomic]
      exact cyclotomic.isCoprime_rat (fun h => hij (Nat.succ.inj (Nat.pow_right_injective hp.two_le h)))
    · intro j hj
      exact Polynomial.map_dvd _ (hS j hj)
  have heval := map_dvd (Polynomial.evalRingHom (1 : ℤ)) hprod
  have hcard : (mask W).eval 1 = (W.card : ℤ) := by
    simp [mask, eval_finsetSum]
  simp only [map_prod] at heval
  change (∏ j ∈ S, (cyclotomic (p ^ (j + 1)) ℤ).eval 1) ∣ (mask W).eval 1 at heval
  simp only [eval_one_cyclotomic_prime_pow, Finset.prod_const, hcard] at heval
  exact_mod_cast heval

end

end FugledePrimePower

open scoped BigOperators Polynomial
open Finset Polynomial

namespace FugledePrimePower

private theorem exists_nat_digit_mask (p n : ℕ) (hp : p.Prime)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j < n) :
    ∃ E : Finset ℕ, (∀ a ∈ E, a < p ^ n) ∧ E.card = p ^ S.card ∧
      (∑ a ∈ E, (X : ℤ[X]) ^ a) = ∏ j ∈ S, cyclotomic (p ^ (j + 1)) ℤ := by
  classical
  induction n generalizing S with
  | zero =>
    have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
      (Nat.not_lt_zero j) (hS j hj)
    subst S
    exact ⟨{0}, by simp, by simp, by simp⟩
  | succ n ih =>
    by_cases hn : n ∈ S
    · have hT : ∀ j ∈ S.erase n, j < n := by
        intro j hj
        obtain ⟨hne, hmem⟩ := mem_erase.mp hj
        have := hS j hmem
        omega
      obtain ⟨E, hE, hcard, hmask⟩ := ih (S.erase n) hT
      let encode (x : ℕ × ℕ) := x.2 + p ^ n * x.1
      have hpos : 0 < p ^ n := pow_pos hp.pos _
      have hinj : Set.InjOn encode (↑(range p ×ˢ E) : Set (ℕ × ℕ)) := by
        intro x hx y hy he
        have hx' := hE x.2 (mem_product.mp hx).2
        have hy' := hE y.2 (mem_product.mp hy).2
        apply Prod.ext
        · simpa only [encode, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hx',
            Nat.div_eq_of_lt hy', zero_add] using congrArg (· / p ^ n) he
        · simpa only [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx',
            Nat.mod_eq_of_lt hy'] using congrArg (· % p ^ n) he
      refine ⟨(range p ×ˢ E).image encode, ?_, ?_, ?_⟩
      · intro a ha
        obtain ⟨⟨i, e⟩, hmem, rfl⟩ := mem_image.mp ha
        obtain ⟨hi, he⟩ := mem_product.mp hmem
        change e + p ^ n * i < p ^ (n + 1)
        calc
          e + p ^ n * i < p ^ n + p ^ n * i := Nat.add_lt_add_right (hE e he) _
          _ = p ^ n * (i + 1) := by ring
          _ ≤ p ^ n * p := Nat.mul_le_mul_left _ (mem_range.mp hi)
          _ = p ^ (n + 1) := (pow_succ p n).symm
      · rw [card_image_of_injOn hinj, card_product, card_range, hcard,
          ← card_erase_add_one hn, pow_succ, mul_comm]
      · calc
          (∑ a ∈ (range p ×ˢ E).image encode, (X : ℤ[X]) ^ a) =
              ∑ i ∈ range p, ∑ e ∈ E, X ^ e * (X ^ p ^ n) ^ i := by
                rw [sum_image hinj, sum_product]
                simp only [encode, pow_add, pow_mul]
          _ = (∑ e ∈ E, X ^ e) * (∑ i ∈ range p, (X ^ p ^ n) ^ i) := by
                rw [mul_sum]
                simp only [sum_mul]
          _ = ∏ j ∈ S, cyclotomic (p ^ (j + 1)) ℤ := by
                rw [hmask, ← cyclotomic_prime_pow_eq_geom_sum hp, mul_comm]
                exact mul_prod_erase S _ hn
    · have hT : ∀ j ∈ S, j < n := by
        intro j hj
        have := hS j hj
        have hne : j ≠ n := fun he => hn (he ▸ hj)
        omega
      obtain ⟨E, hE, hcard, hmask⟩ := ih S hT
      exact ⟨E, fun a ha => (hE a ha).trans_le
        (Nat.pow_le_pow_right hp.pos (Nat.le_succ n)), hcard, hmask⟩

/-- Allow all digits in `S`, with zero in the other positions below `n`.
The cardinality counts the choices, and each free digit contributes one
prime-power cyclotomic factor to the mask polynomial. -/
theorem exists_digit_mask (p n : ℕ) (hp : p.Prime)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j < n) :
    ∃ A : Finset (ZMod (p ^ n)), A.card = p ^ S.card ∧
      (∑ a ∈ A, (Polynomial.X : ℤ[X]) ^ a.val) =
        ∏ j ∈ S, Polynomial.cyclotomic (p ^ (j + 1)) ℤ := by
  classical
  obtain ⟨E, hE, hcard, hmask⟩ := exists_nat_digit_mask p n hp S hS
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod (p ^ n))) E := by
    intro a ha b hb he
    simpa only [ZMod.val_natCast_of_lt (hE a ha), ZMod.val_natCast_of_lt (hE b hb)] using
      congrArg ZMod.val he
  refine ⟨E.image (fun a : ℕ => (a : ZMod (p ^ n))), (card_image_of_injOn hinj).trans hcard, ?_⟩
  rw [sum_image hinj, ← hmask]
  apply sum_congr rfl
  intro a ha
  rw [ZMod.val_natCast_of_lt (hE a ha)]

end FugledePrimePower

open scoped BigOperators

namespace FugledePrimePower

/-- Fourier orthogonality recovers the number of ordered representations of each residue. -/
theorem tiles_of_character_products {N : ℕ} [NeZero N] (A B : Finset (ZMod N))
    (hcard : A.card * B.card = N)
    (hzero : ∀ k : ZMod N, k ≠ 0 →
      (∑ a ∈ A, ZMod.stdAddChar (k * a)) * (∑ b ∈ B, ZMod.stdAddChar (k * b)) = 0) :
    ∀ m, ∃! q : A × B, q.1.1 + q.2.1 = m := by
  classical
  intro m
  let kernel (q : A × B) (k : ZMod N) : ℂ :=
    ZMod.stdAddChar (k * (q.1.1 + q.2.1 - m))
  have hfactor (k : ZMod N) : (∑ q, kernel q k) =
      ((∑ a ∈ A, ZMod.stdAddChar (k * a)) * (∑ b ∈ B, ZMod.stdAddChar (k * b))) *
        ZMod.stdAddChar (k * -m) := by
    let weight (x : ZMod N) := ZMod.stdAddChar (k * x)
    change (∑ q, kernel q k) = ((∑ a ∈ A, weight a) * (∑ b ∈ B, weight b)) * weight (-m)
    calc
      _ = ∑ a : A, ∑ b : B, weight a * weight b * weight (-m) := by
        rw [Fintype.sum_prod_type]
        simp only [kernel, weight, sub_eq_add_neg, mul_add, AddChar.map_add_eq_mul]
      _ = ∑ a ∈ A, ∑ b ∈ B, weight a * weight b * weight (-m) := by
        rw [Finset.sum_coe_sort A (fun a => ∑ b : B, weight a * weight b * weight (-m))]
        exact Finset.sum_congr rfl fun a _ =>
          Finset.sum_coe_sort B (fun b => weight a * weight b * weight (-m))
      _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum]
  have hfrequency (k : ZMod N) : (∑ q, kernel q k) = if k = 0 then (N : ℂ) else 0 := by
    rw [hfactor]
    by_cases hk : k = 0
    · subst k
      simp [← Nat.cast_mul, hcard]
    · simp [hk, hzero k hk]
  have hspace (q : A × B) : (∑ k, kernel q k) =
      (if q.1.1 + q.2.1 = m then 1 else 0 : ℂ) * (N : ℂ) := by
    by_cases hq : q.1.1 + q.2.1 = m
    · simp [kernel, hq, ZMod.card]
    · simp only [kernel, hq, if_false, zero_mul]
      simpa only [AddChar.mulShift_apply, mul_comm] using
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (sub_ne_zero.mpr hq))
  have hcount : (((Finset.univ.filter fun q : A × B => q.1.1 + q.2.1 = m).card : ℂ)) *
      (N : ℂ) = (N : ℂ) := by
    calc
      _ = ∑ q : A × B, ∑ k : ZMod N, kernel q k := by
        simp only [hspace, ← Finset.sum_mul, Finset.sum_boole]
      _ = (N : ℂ) := by
        rw [Finset.sum_comm]
        simp [hfrequency]
  apply (Fintype.existsUnique_iff_card_one _).2
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact_mod_cast mul_right_cancel₀ hN (hcount.trans (one_mul _).symm)

end FugledePrimePower

namespace FugledePrimePower

open Finset Polynomial

noncomputable section

private lemma conj_stdAddChar {N : ℕ} [NeZero N] (k : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar k) = ZMod.stdAddChar (-k) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle k)).symm

/-- A nonempty set supporting pairwise orthogonal characters has at least as
many elements as the orthogonal character family. -/
theorem card_le_of_character_orthogonality {N : ℕ} [NeZero N] (E K : Finset (ZMod N))
    (hE : E.Nonempty)
    (h : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → characterSum E (a - b) = 0) : K.card ≤ E.card := by
  classical
  let v (a : K) : EuclideanSpace ℂ E :=
    WithLp.toLp 2 (fun e : E => ZMod.stdAddChar (a.1 * e.1))
  have v_ne (a : K) : v a ≠ 0 := by
    intro hz
    obtain ⟨e, he⟩ := hE
    have hez := congrArg (fun u : EuclideanSpace ℂ E => u ⟨e, he⟩) hz
    change ZMod.stdAddChar (a.1 * e) = 0 at hez
    exact Circle.coe_ne_zero (ZMod.toCircle (a.1 * e)) hez
  have pairwise_orthogonal : Pairwise fun a b : K => inner ℂ (v a) (v b) = 0 := by
    intro a b hab
    calc
      inner ℂ (v a) (v b) = ∑ e : E, ZMod.stdAddChar ((b.1 - a.1) * e.1) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun e _ => ?_
        change inner ℂ (ZMod.stdAddChar (a.1 * e.1)) (ZMod.stdAddChar (b.1 * e.1)) = _
        rw [RCLike.inner_apply, conj_stdAddChar, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = characterSum E (b.1 - a.1) :=
        Finset.sum_coe_sort E (fun e => ZMod.stdAddChar ((b.1 - a.1) * e))
      _ = 0 := h b.1 b.property a.1 a.property (fun he => hab (Subtype.ext he.symm))
  have independent := linearIndependent_of_ne_zero_of_inner_eq_zero v_ne pairwise_orthogonal
  simpa only [finrank_euclideanSpace, Fintype.card_coe] using
    independent.fintype_card_le_finrank

/-- The complement depends on the common spectrum alone. Its free digits
are the positions absent from the spectrum's difference orders. -/
theorem exists_complement_primePow (p n : ℕ) (hp : p.Prime) (K : Finset (ZMod (p ^ n))) :
    let T := range n \ positions p n K
    ∃ C : Finset (ZMod (p ^ n)), C.card = p ^ T.card ∧
      mask C = ∏ j ∈ T, cyclotomic (p ^ (j + 1)) ℤ ∧
      ∀ W : Finset (ZMod (p ^ n)), 0 < W.card → K.card = W.card →
        OrthogonalOn K W → TilesWith W C := by
  classical
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let S := positions p n K
  let T := (range n) \ S
  have hS (j : ℕ) (hj : j ∈ S) : j < n := (mem_positions_iff.mp hj).1
  have hT (j : ℕ) (hj : j ∈ T) : j < n := mem_range.mp (mem_sdiff.mp hj).1
  have hST : S.card + T.card = n := by
    rw [add_comm, card_sdiff_add_card_eq_card (fun j hj => mem_range.mpr (hS j hj)), card_range]
  obtain ⟨E, hEcard, hEmask⟩ := exists_digit_mask p n hp S hS
  obtain ⟨C, hCcard, hCmask⟩ := exists_digit_mask p n hp T hT
  change mask E = ∏ j ∈ S, cyclotomic (p ^ (j + 1)) ℤ at hEmask
  change mask C = ∏ j ∈ T, cyclotomic (p ^ (j + 1)) ℤ at hCmask
  have hKle : K.card ≤ p ^ S.card := by
    rw [← hEcard]
    apply card_le_of_character_orthogonality E K (card_pos.mp (hEcard ▸ pow_pos hp.pos S.card))
    intro a ha b hb hab
    obtain ⟨j, hj, horder⟩ := order_position hp (a - b) (sub_ne_zero.mpr hab)
    have hjS : j ∈ S := mem_positions_iff.mpr ⟨hj, a, ha, b, hb, hab, horder⟩
    apply (cyclotomic_dvd_mask_iff E (a - b) _ (pow_pos hp.pos _) horder).mp
    rw [hEmask]
    exact Finset.dvd_prod_of_mem _ hjS
  refine ⟨C, hCcard, hCmask, ?_⟩
  intro W hpos hK hWorth
  have hWcyclo (j : ℕ) (hj : j ∈ S) : cyclotomic (p ^ (j + 1)) ℤ ∣ mask W := by
    apply mask_dvd_of_position hp K W ?_ hj
    intro a ha b hb hab
    simpa only [literalPhase_eq_stdAddChar, characterSum] using hWorth a ha b hb hab
  have hW_eq : W.card = p ^ S.card := by
    apply le_antisymm
    · simpa only [hK] using hKle
    · exact Nat.le_of_dvd hpos (card_dvd_of_cyclotomic hp S W hWcyclo)
  apply tiles_of_character_products W C
  · rw [hW_eq, hCcard, ← pow_add, hST]
  · intro k hk
    change characterSum W k * characterSum C k = 0
    obtain ⟨j, hjn, horder⟩ := order_position hp k hk
    by_cases hjS : j ∈ S
    · rw [(cyclotomic_dvd_mask_iff W k _ (pow_pos hp.pos _) horder).mp (hWcyclo j hjS), zero_mul]
    · have hjT : j ∈ T := mem_sdiff.mpr ⟨mem_range.mpr hjn, hjS⟩
      have hdvd : cyclotomic (p ^ (j + 1)) ℤ ∣ mask C := by
        rw [hCmask]
        exact Finset.dvd_prod_of_mem _ hjT
      rw [(cyclotomic_dvd_mask_iff C k _ (pow_pos hp.pos _) horder).mp hdvd, mul_zero]

/-- The prime-power instances of the literal common-family hypothesis. -/
theorem commonAt_primePow (p n : ℕ) (hp : p.Prime) : CommonAt (p ^ n) := by
  intro size hsize K family hK hfamily
  obtain ⟨C, _, _, hC⟩ := exists_complement_primePow p n hp K
  refine ⟨C, ?_⟩
  intro W hW
  obtain ⟨hcard, horth⟩ := hfamily W hW
  exact hC W (hcard.symm ▸ hsize) (hK.trans hcard.symm) horth

/-- Prime-power instances of the literal individual-set hypothesis. -/
theorem individualAt_primePow (p n : ℕ) (hp : p.Prime) : IndividualAt (p ^ n) :=
  individual_of_common (commonAt_primePow p n hp)

end

end FugledePrimePower
