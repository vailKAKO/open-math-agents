import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2
import FormalConjectures.Paper.CasasAlvero

/-!
Proof of `CasasAlvero.casas_alvero.double_prime_power` (Graf von Bothmer, Labs, Schicho,
and van de Woestijne, 2006) via reduction modulo a prime `p` using a valuation subring
dominating `ℤ_{(p)}`.
-/

-- Original Lean proof by @nitdaman (PR #1128); valuation maximum and
-- polynomial coefficient helpers now use Mathlib directly.

open Polynomial CasasAlvero

namespace CasasAlveroDoublePrimePower

/-- Existence of a valuation subring of a characteristic-zero field whose residue field
has characteristic `p` (for any prime `p`). -/
private lemma exists_valuationSubring_charP_residueField
    (L : Type*) [Field L] [CharZero L] (p : ℕ) (hp : p.Prime) :
    ∃ V : ValuationSubring L, CharP (IsLocalRing.ResidueField V) p := by
  let f : ℤ →+* L := Int.castRingHom L
  have hf_inj : Function.Injective f := Int.cast_injective
  let A : Subring L := f.range
  let e : ℤ ≃+* A := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf_inj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let P_int : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP_int_prime : P_int.IsPrime := (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  let P : Ideal A := P_int.map e.toRingHom
  have hP_prime : P.IsPrime := Ideal.map_isPrime_of_equiv e
  let R : LocalSubring L := LocalSubring.ofPrime A P
  obtain ⟨V, hRV⟩ := R.exists_le_valuationSubring
  refine ⟨V, ?_⟩
  have hpA : ((p : ℕ) : A) ∈ P := by
    have hmem : (p : ℤ) ∈ P_int := Ideal.subset_span rfl
    have heq : e (p : ℤ) = ((p : ℕ) : A) := by
      ext
      simp [e, f]
    rw [← heq]
    exact Ideal.mem_map_of_mem e.toRingHom hmem
  have hpR_not_unit : ¬ IsUnit ((p : ℕ) : R.toSubring) := by
    have hmem_max : algebraMap A R.toSubring ((p : ℕ) : A) ∈
        IsLocalRing.maximalIdeal R.toSubring := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
      exact Ideal.mem_map_of_mem _ hpA
    have hcast : algebraMap A R.toSubring ((p : ℕ) : A) = ((p : ℕ) : R.toSubring) :=
      map_natCast (algebraMap A R.toSubring) p
    rw [hcast] at hmem_max
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem_max
  have hpV_not_unit : ¬ IsUnit ((p : ℕ) : V) := by
    intro hunit
    have hunit' : IsUnit (Subring.inclusion hRV.1 ((p : ℕ) : R.toSubring)) := by
      rw [map_natCast]
      exact hunit
    exact hpR_not_unit (hRV.2.1 _ hunit')
  have hpV_mem : ((p : ℕ) : V) ∈ IsLocalRing.maximalIdeal V :=
    (IsLocalRing.mem_maximalIdeal _).mpr hpV_not_unit
  have hp_res : ((p : ℕ) : IsLocalRing.ResidueField V) = 0 := by
    rw [← map_natCast (IsLocalRing.residue V) p]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hpV_mem
  have hrc : ringChar (IsLocalRing.ResidueField V) = p :=
    (hp.eq_one_or_self_of_dvd _ (ringChar.dvd hp_res)).resolve_left CharP.ringChar_ne_one
  exact ringChar.of_eq hrc

/-- In a valuation subring of a field, every nonempty finite set of nonzero elements contains
an element `m` such that `x / m ∈ V` for all `x` in the set. -/
private lemma exists_max_in_valuationSubring {L : Type*} [Field L] (V : ValuationSubring L)
    (s : Finset L) (hs : s.Nonempty) (hs0 : ∀ x ∈ s, x ≠ 0) :
    ∃ m ∈ s, ∀ x ∈ s, x / m ∈ V := by
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image V.valuation hs
  refine ⟨m, hm, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := (V.valuation_le_iff x m).mp (hmax x hx)
  rw [← ha, mul_div_cancel_right₀ _ (hs0 m hm)]
  exact a.2

/-- Coefficient formula for `f.comp (C c * X)`. -/
private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (f : R[X]) (c : R) (i : ℕ) :
    (f.comp (C c * X)).coeff i = c ^ i * f.coeff i := by
  rw [Polynomial.comp_C_mul_X_coeff, mul_comm]

/-- Behavior of Hasse derivatives under affine change of variables, evaluated at a point. -/
private lemma eval_hasseDeriv_comp_linear {R : Type*} [CommRing R]
    (P : R[X]) (c a γ : R) (i : ℕ) :
    (hasseDeriv i (P.comp (C c * X + C a))).eval γ =
      c ^ i * (hasseDeriv i P).eval (c * γ + a) := by
  rw [← taylor_coeff, taylor_apply, comp_assoc]
  have hlin : (C c * X + C a).comp (X + C γ) = (X + C (c * γ + a)).comp (C c * X) := by
    simp [add_comp, mul_comp, C_comp, X_comp, mul_add, add_assoc]
  rw [hlin, ← comp_assoc, ← taylor_apply, coeff_comp_C_mul_X, taylor_coeff]

universe u in
/-- Given a monic polynomial `P` over an algebraically closed field `L` of char 0 with
`HasCasasAlveroPropᵣ P` that is NOT a pure power `(X - C α)^d`, and any prime `p`,
there exists a field `k` of characteristic `p` and a monic polynomial `Q : k[X]` of the same
degree with `Q.IsRoot 0`, `Q.IsRoot 1`, and `HasCasasAlveroPropᵣ Q`. -/
private lemma exists_reduction_mod_p
    {L : Type u} [Field L] [CharZero L] [IsAlgClosed L]
    (P : L[X]) (hP : P.Monic) (hd_pos : 0 < P.natDegree)
    (hca : HasCasasAlveroPropᵣ P)
    (hnot : ¬ ∃ α : L, P = (X - C α) ^ P.natDegree)
    (p : ℕ) (hp : p.Prime) :
    ∃ (k : Type u) (_ : Field k) (_ : CharP k p) (Q : k[X]),
      Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.IsRoot 0 ∧ Q.IsRoot 1 ∧
      HasCasasAlveroPropᵣ Q := by
  classical
  have hP_ne : P ≠ 0 := hP.ne_zero
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hprod : P = (P.roots.map fun r => X - C r).prod := by
    have := hsplits.eq_prod_roots_of_monic hP
    simpa [Multiset.map_id'] using this
  have hroots_nonempty : P.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨a, ha_roots⟩ := Multiset.exists_mem_of_ne_zero hroots_nonempty
  have hex_diff : ∃ b ∈ P.roots, b ≠ a := by
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨a, ?_⟩
    have hrep : P.roots = Multiset.replicate P.natDegree a := by
      rw [← hcard]
      exact Multiset.eq_replicate_card.mpr hall
    conv_lhs => rw [hprod, hrep, Multiset.map_replicate, Multiset.prod_replicate]
  obtain ⟨b₁, hb₁_roots, hb₁_ne⟩ := hex_diff
  obtain ⟨V, hchar⟩ := exists_valuationSubring_charP_residueField L p hp
  let s : Finset L := (P.roots.toFinset.image (· - a)).erase 0
  have hs_ne : s.Nonempty := by
    refine ⟨b₁ - a, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hb₁_ne, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨b₁, Multiset.mem_toFinset.mpr hb₁_roots, rfl⟩
  have hs0 : ∀ x ∈ s, x ≠ 0 := fun x hx => (Finset.mem_erase.mp hx).1
  obtain ⟨c, hc_s, hc_max⟩ := exists_max_in_valuationSubring V s hs_ne hs0
  have hc0 : c ≠ 0 := hs0 c hc_s
  have hc_img := (Finset.mem_erase.mp hc_s).2
  obtain ⟨b₀, hb₀_fin, hb₀_eq⟩ := Finset.mem_image.mp hc_img
  have hb₀_roots : b₀ ∈ P.roots := Multiset.mem_toFinset.mp hb₀_fin
  have hroot_mem_V : ∀ r ∈ P.roots, (r - a) / c ∈ V := by
    intro r hr
    by_cases hra : r = a
    · subst hra; simp [V.zero_mem]
    · apply hc_max
      exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hra,
        Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr, rfl⟩⟩
  let fV : {r : L // r ∈ P.roots} → V := fun r => ⟨(r.1 - a) / c, hroot_mem_V r.1 r.2⟩
  let rootsV : Multiset V := P.roots.attach.map fV
  let QV : V[X] := (rootsV.map fun x => X - C x).prod
  have hQV_monic : QV.Monic :=
    monic_multiset_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)
  have hQV_deg : QV.natDegree = P.natDegree := by
    rw [natDegree_multiset_prod_of_monic (rootsV.map fun x => X - C x)
      (by rintro _ h; obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp h; exact monic_X_sub_C x)]
    simp only [Multiset.map_map, Function.comp_def, natDegree_X_sub_C, Multiset.map_const',
      Multiset.sum_replicate, smul_eq_mul, mul_one, rootsV, Multiset.card_attach, hcard]
  have h0_mem : (0 : V) ∈ rootsV := by
    refine Multiset.mem_map.mpr ⟨⟨a, ha_roots⟩, Multiset.mem_attach _ _, ?_⟩
    ext; simp [fV]
  have h1_mem : (1 : V) ∈ rootsV := by
    refine Multiset.mem_map.mpr ⟨⟨b₀, hb₀_roots⟩, Multiset.mem_attach _ _, ?_⟩
    ext; simp [fV, hb₀_eq, div_self hc0]
  have hQV_root : ∀ x ∈ rootsV, QV.IsRoot x := by
    intro x hx
    rw [IsRoot, eval_multiset_prod]
    exact Multiset.prod_eq_zero
      (Multiset.mem_map.mpr ⟨X - C x, Multiset.mem_map.mpr ⟨x, hx, rfl⟩, by simp⟩)
  have hQV_root0 : QV.IsRoot 0 := hQV_root 0 h0_mem
  have hQV_root1 : QV.IsRoot 1 := hQV_root 1 h1_mem
  have hQL_eq : C (c ^ P.natDegree) * QV.map V.subtype = P.comp (C c * X + C a) := by
    have hmap : QV.map V.subtype =
        (P.roots.map fun r => X - C ((r - a) / c)).prod := by
      simp only [QV, rootsV, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.map_sub, map_X, map_C]
      congr 1
      conv_rhs => rw [← Multiset.attach_map_val P.roots]
      rw [Multiset.map_map]
      rfl
    rw [hmap]
    conv_rhs => rw [hprod]
    rw [multiset_prod_comp]
    have hterm : ∀ r : L, (X - C r).comp (C c * X + C a) = C c * (X - C ((r - a) / c)) := by
      intro r
      simp only [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, mul_div_cancel₀ _ hc0, map_sub]
      ring
    simp only [Multiset.map_map, Function.comp_def, hterm]
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← C_pow, hcard]
  have hQV_ca : ∀ i ∈ Finset.range P.natDegree,
      ∃ x : V, QV.IsRoot x ∧ (QV.hasseDeriv i).IsRoot x := by
    intro i hi
    obtain ⟨r, hr_P, hr_deriv⟩ := hca i hi
    have hr_roots : r ∈ P.roots := (mem_roots hP_ne).mpr hr_P
    let x : V := ⟨(r - a) / c, hroot_mem_V r hr_roots⟩
    refine ⟨x, ?_, ?_⟩
    · apply hQV_root
      exact Multiset.mem_map.mpr ⟨⟨r, hr_roots⟩, Multiset.mem_attach _ _, rfl⟩
    · have hval : (x : L) = (r - a) / c := rfl
      have hcxa : c * (x : L) + a = r := by
        rw [hval, mul_div_cancel₀ _ hc0, sub_add_cancel]
      have hderiv_map : (hasseDeriv i (QV.map V.subtype)).eval (x : L) = 0 := by
        have h1 := congrArg (fun f => (hasseDeriv i f).eval (x : L)) hQL_eq
        have hmul_deriv : hasseDeriv i (C (c ^ P.natDegree) * QV.map V.subtype) =
            C (c ^ P.natDegree) * hasseDeriv i (QV.map V.subtype) := by
          rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
        rw [hmul_deriv, eval_mul, eval_C, eval_hasseDeriv_comp_linear, hcxa] at h1
        rw [IsRoot.def.mp hr_deriv, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hc0)
      rw [IsRoot.def]
      apply V.subtype_injective
      rw [map_zero, ← eval_map_apply, ← hasseDeriv_map]
      exact hderiv_map
  let π : V →+* IsLocalRing.ResidueField V := IsLocalRing.residue V
  let Q : (IsLocalRing.ResidueField V)[X] := QV.map π
  refine ⟨IsLocalRing.ResidueField V, inferInstance, hchar, Q, ?_, ?_, ?_, ?_, ?_⟩
  · exact hQV_monic.map π
  · rw [hQV_monic.natDegree_map π, hQV_deg]
  · rw [IsRoot.def, ← map_zero π, eval_map_apply, IsRoot.def.mp hQV_root0, map_zero]
  · rw [IsRoot.def, ← map_one π, eval_map_apply, IsRoot.def.mp hQV_root1, map_zero]
  · intro i hi
    rw [hQV_monic.natDegree_map π, hQV_deg] at hi
    obtain ⟨x, hx0, hxi⟩ := hQV_ca i hi
    refine ⟨π x, ?_, ?_⟩
    · rw [IsRoot.def, eval_map_apply, IsRoot.def.mp hx0, map_zero]
    · rw [IsRoot.def, hasseDeriv_map, eval_map_apply, IsRoot.def.mp hxi, map_zero]

end CasasAlveroDoublePrimePower

/-
Contraction of a normalized Casas--Alvero polynomial in prime characteristic.
The calculation uses the Frobenius expansion of a binomial and the largest
nonzero coefficient whose index does not have the required prime-power factor.
-/

open Polynomial CasasAlvero

namespace CasasAlveroGoodPrime

private lemma choose_mul_prime_power_cast {F : Type*} [Field F]
    (p k : ℕ) [CharP F p] (hp : p.Prime) (m j : ℕ) :
    ((m * p ^ k).choose j : F) =
      if p ^ k ∣ j then (m.choose (j / p ^ k) : F) else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hexpand : (X + 1 : F[X]) ^ (m * p ^ k) =
      expand F (p ^ k) ((X + 1) ^ m) := by
    rw [Nat.mul_comm m (p ^ k), pow_mul, add_pow_char_pow, one_pow]
    rw [map_pow, map_add, expand_X, map_one]
  rw [← coeff_X_add_one_pow F, hexpand, coeff_expand (pow_pos hp.pos _)]
  simp only [coeff_X_add_one_pow]

private lemma coeff_zero_of_not_prime_power_dvd {F : Type*} [Field F]
    (p k : ℕ) [CharP F p] (hp : p.Prime) (P : F[X])
    (hdeg : p ^ k ∣ P.natDegree) (hP : HasCasasAlveroPropᵣ P)
    (j : ℕ) (hj : ¬ p ^ k ∣ j) : P.coeff j = 0 := by
  classical
  by_contra hne
  let bad := P.support.filter fun i => ¬ p ^ k ∣ i
  have hbad : bad.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨mem_support_iff.mpr hne, hj⟩⟩
  let a := bad.max' hbad
  have habad : a ∈ bad := bad.max'_mem hbad
  have ha : a ∈ P.support ∧ ¬ p ^ k ∣ a := Finset.mem_filter.mp habad
  have halt : a < P.natDegree := by
    refine lt_of_le_of_ne (le_natDegree_of_ne_zero (mem_support_iff.mp ha.1)) ?_
    intro heq
    exact ha.2 (heq.symm ▸ hdeg)
  have hder : P.hasseDeriv a = C (P.coeff a) := by
    ext b
    rw [hasseDeriv_coeff, coeff_C]
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [if_neg hb]
    by_cases hdiv : p ^ k ∣ b + a
    · obtain ⟨m, hm⟩ := hdiv
      rw [hm, Nat.mul_comm (p ^ k) m, choose_mul_prime_power_cast p k hp, if_neg ha.2,
        zero_mul]
    · have hcoeff : P.coeff (b + a) = 0 := by
        by_contra hab
        have hmem : b + a ∈ bad := Finset.mem_filter.mpr ⟨mem_support_iff.mpr hab, hdiv⟩
        have hle := bad.le_max' (b + a) hmem
        change b + a ≤ a at hle
        omega
      rw [hcoeff, mul_zero]
  obtain ⟨x, _, hx⟩ := hP a (Finset.mem_range.mpr halt)
  exact (mem_support_iff.mp ha.1) (by
    simpa only [IsRoot.def, hder, eval_C] using hx)

private lemma hasseDeriv_expand_prime_power {F : Type*} [Field F]
    (p k : ℕ) [CharP F p] (hp : p.Prime) (P : F[X]) (i : ℕ) :
    (expand F (p ^ k) P).hasseDeriv (p ^ k * i) = expand F (p ^ k) (P.hasseDeriv i) := by
  have hq : 0 < p ^ k := pow_pos hp.pos k
  ext j
  by_cases hj : p ^ k ∣ j
  · obtain ⟨b, rfl⟩ := hj
    rw [hasseDeriv_coeff, ← Nat.mul_add, coeff_expand_mul' hq, coeff_expand_mul' hq,
      hasseDeriv_coeff]
    have hchoose : (((p ^ k * (b + i)).choose (p ^ k * i) : ℕ) : F) =
        ((b + i).choose i : F) := by
      rw [Nat.mul_comm (p ^ k) (b + i), choose_mul_prime_power_cast p k hp,
        if_pos (dvd_mul_right (p ^ k) i), Nat.mul_div_cancel_left i hq]
    rw [hchoose]
  · have hj' : ¬ p ^ k ∣ j + p ^ k * i :=
      fun hd => hj ((Nat.dvd_add_iff_left (dvd_mul_right (p ^ k) i)).mpr hd)
    rw [hasseDeriv_coeff, coeff_expand hq, if_neg hj', mul_zero, coeff_expand hq, if_neg hj]

/-- Contraction preserves monicity, the normalized roots, and all common-root conditions. -/
theorem contract_normalized {F : Type*} [Field F] (p k m : ℕ) [CharP F p] (hp : p.Prime)
    (P : F[X]) (hm : P.Monic) (hd : P.natDegree = m * p ^ k)
    (h0 : P.IsRoot 0) (h1 : P.IsRoot 1) (hP : HasCasasAlveroPropᵣ P) :
    ∃ R : F[X], R.Monic ∧ R.natDegree = m ∧ R.IsRoot 0 ∧ R.IsRoot 1 ∧
      HasCasasAlveroPropᵣ R := by
  have hq : 0 < p ^ k := pow_pos hp.pos k
  let R := contract (p ^ k) P
  have hdeg : p ^ k ∣ P.natDegree := hd ▸ dvd_mul_left (p ^ k) m
  have he : expand F (p ^ k) R = P := by
    ext j
    rw [coeff_expand hq]
    split_ifs with hj
    · rw [coeff_contract hq.ne', Nat.div_mul_cancel hj]
    · exact (coeff_zero_of_not_prime_power_dvd p k hp P hdeg hP j hj).symm
  have hRdeg : R.natDegree = m := by
    apply Nat.eq_of_mul_eq_mul_right hq
    rw [← natDegree_expand, he, hd]
  have h0' : (expand F (p ^ k) R).IsRoot 0 := he.symm ▸ h0
  have h1' : (expand F (p ^ k) R).IsRoot 1 := he.symm ▸ h1
  have hR0 : R.IsRoot 0 := by
    simpa only [IsRoot.def, expand_eval, zero_pow hq.ne'] using h0'
  have hR1 : R.IsRoot 1 := by
    simpa only [IsRoot.def, expand_eval, one_pow] using h1'
  refine ⟨R, (monic_expand_iff hq).mp (he.symm ▸ hm), hRdeg, hR0, hR1, ?_⟩
  intro i hi
  have hil : i < m := hRdeg ▸ Finset.mem_range.mp hi
  have hiP : p ^ k * i < P.natDegree := by
    rw [hd, Nat.mul_comm m (p ^ k)]
    exact Nat.mul_lt_mul_of_pos_left hil hq
  obtain ⟨x, hx, hx'⟩ := hP (p ^ k * i) (Finset.mem_range.mpr hiP)
  change P.eval x = 0 at hx
  change (P.hasseDeriv (p ^ k * i)).eval x = 0 at hx'
  rw [← he, expand_eval] at hx
  rw [← he, hasseDeriv_expand_prime_power p k hp, expand_eval] at hx'
  exact ⟨x ^ p ^ k, hx, hx'⟩

#print axioms contract_normalized

end CasasAlveroGoodPrime

namespace CasasAlveroGoodPrime

universe u

/-- A good residue characteristic for degree m also treats degree m * p^k in
characteristic zero. The good-characteristic premise concerns normalized roots. -/
theorem lift_good_degree {K : Type u} [Field K] [CharZero K]
    (p k m : ℕ) (hp : p.Prime) (hm : 0 < m)
    (good : ∀ {F : Type u} [Field F] [CharP F p] (R : F[X]),
      R.Monic → R.natDegree = m → R.IsRoot 0 → R.IsRoot 1 →
      HasCasasAlveroPropᵣ R → False)
    (P : K[X]) (hP : P.Monic) (hd : P.natDegree = m * p ^ k)
    (hCA : HasCasasAlveroProp P) :
    ∃ a : K, P = (X - C a) ^ P.natDegree := by
  let L := AlgebraicClosure K
  let f : K →+* L := algebraMap K L
  have hL : (P.map f).Monic := hP.map f
  have hLd : (P.map f).natDegree = m * p ^ k := by rw [natDegree_map, hd]
  have hLc : HasCasasAlveroPropᵣ (P.map f) :=
    hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hCA)
  have hdpos : 0 < P.natDegree := hd ▸ mul_pos hm (pow_pos hp.pos k)
  have hpure : ∃ a : L, P.map f = (X - C a) ^ (P.map f).natDegree := by
    by_contra hnot
    obtain ⟨F, _, _, Q, hQ, hQd, hQ0, hQ1, hQc⟩ :=
      CasasAlveroDoublePrimePower.exists_reduction_mod_p (P.map f) hL
        (by rwa [natDegree_map]) hLc hnot p hp
    obtain ⟨R, hR, hRd, hR0, hR1, hRc⟩ :=
      contract_normalized p k m hp Q hQ (hQd.trans hLd) hQ0 hQ1 hQc
    exact good R hR hRd hR0 hR1 hRc
  obtain ⟨α, eq⟩ := hpure
  -- The root descends through the first subleading coefficient.
  have h0 : P.natDegree ≠ 0 := hdpos.ne'
  let α' : K := -P.nextCoeff / P.natDegree
  have hα' : f α' = α := by
    simp_rw [α', div_eq_inv_mul, map_mul, map_neg, ← nextCoeff_map f.injective,
      congr_arg nextCoeff eq, (monic_X_sub_C α).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul,
      mul_neg _ α, neg_neg, ← mul_assoc, natDegree_map, map_inv₀, map_natCast]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h0), one_mul]
  refine ⟨α', ?_⟩
  apply map_injective _ f.injective
  simpa [hα'] using eq

#print axioms CasasAlveroDoublePrimePower.exists_reduction_mod_p
#print axioms lift_good_degree

end CasasAlveroGoodPrime

/-
# The quartic Casas–Alvero calculation

The good-characteristic quartic case occurs in Jan Draisma and Johan P. de Jong,
«On the Casas–Alvero conjecture», EMS Newsletter 80 (2011), 29–33, with its
[erratum](https://math-unibe.ch/jdraisma/publications/erratumcasasalvero.pdf).
The proof below eliminates the two remaining coefficients directly using
common roots of the first and second Hasse derivatives.
-/

open Polynomial

namespace CasasAlveroQuartic

universe u

private theorem centered_coefficients {F : Type u} [Field F]
    (h3 : (3 : F) ≠ 0) (h5 : (5 : F) ≠ 0) (h7 : (7 : F) ≠ 0)
    {A B r s : F}
    (hr : r ^ 4 + A * r ^ 2 + B * r = 0) (hr₁ : 4 * r ^ 3 + 2 * A * r + B = 0)
    (hs : s ^ 4 + A * s ^ 2 + B * s = 0) (hs₂ : 6 * s ^ 2 + A = 0) :
    A = 0 ∧ B = 0 := by
  have cubic {x : F} (hx : x ≠ 0) (h : x ^ 4 + A * x ^ 2 + B * x = 0) :
      x ^ 3 + A * x + B = 0 := by
    have hprod : x * (x ^ 3 + A * x + B) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hprod).resolve_left hx
  by_cases hr0 : r = 0
  · subst r
    have hB : B = 0 := by simpa using hr₁
    have h5s : 5 * s ^ 4 = 0 := by linear_combination s ^ 2 * hs₂ - hs + s * hB
    have hs0 : s = 0 := (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp h5s).resolve_left h5)
    exact ⟨by simpa [hs0] using hs₂, hB⟩
  have hrc := cubic hr0 hr
  have hrA : 3 * r ^ 2 + A = 0 := by
    have hprod : r * (3 * r ^ 2 + A) = 0 := by linear_combination hr₁ - hrc
    exact (mul_eq_zero.mp hprod).resolve_left hr0
  have hrB : B = 2 * r ^ 3 := by linear_combination hrc - r * hrA
  have hr2 : r ^ 2 = 2 * s ^ 2 := by
    have hprod : 3 * (r ^ 2 - 2 * s ^ 2) = 0 := by linear_combination hrA - hs₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left h3)
  have hs0 : s ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hr0) (by simpa [h] using hr2)
  have hsc := cubic hs0 hs
  have hsB : B = 5 * s ^ 3 := by linear_combination hsc - s * hs₂
  have hsq := congrArg (fun x : F => x ^ 2) (hrB.symm.trans hsB)
  have h7s : 7 * s ^ 6 = 0 := calc
    7 * s ^ 6 = 4 * (r ^ 2) ^ 3 - (5 * s ^ 3) ^ 2 := by rw [hr2]; ring
    _ = 0 := by linear_combination hsq
  exact ((mul_ne_zero h7 (pow_ne_zero 6 hs0)) h7s).elim

/-- A monic Casas–Alvero quartic with distinct roots 0 and 1 cannot exist
over a field where 3, 5, and 7 are nonzero. -/
theorem no_normalized_quartic {F : Type u} [Field F]
    (h3 : (3 : F) ≠ 0) (h5 : (5 : F) ≠ 0) (h7 : (7 : F) ≠ 0)
    (P : F[X]) (hm : P.Monic) (hd : P.natDegree = 4) (h0 : P.IsRoot 0)
    (h1 : P.IsRoot 1) (hc : CasasAlvero.HasCasasAlveroPropᵣ P) : False := by
  obtain ⟨e, he, he₃⟩ := hc 3 (Finset.mem_range.mpr (by omega))
  let q := taylor e P
  let A := q.coeff 2
  let B := q.coeff 1
  have hq0 : q.coeff 0 = 0 := (taylor_coeff_zero e P).trans he
  have hq3 : q.coeff 3 = 0 := (taylor_coeff e P 3).trans he₃
  have hq4 : q.coeff 4 = 1 := by
    change (taylor e P).coeff 4 = 1
    rw [← hd, coeff_taylor_natDegree]
    exact hm
  have hq : q = monomial 1 B + monomial 2 A + monomial 4 1 := calc
    q = ∑ i ∈ Finset.range 5, monomial i (q.coeff i) :=
      q.as_sum_range' 5 (by simp [q, hd])
    _ = _ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq3, hq4,
        monomial_zero_right, zero_add, add_zero, A, B]
  have value (x : F) (hx : P.IsRoot x) :
      (x - e) ^ 4 + A * (x - e) ^ 2 + B * (x - e) = 0 := by
    have h : q.eval (x - e) = 0 := (taylor_eval_sub e P x).trans hx
    rw [hq] at h
    simp only [eval_add, eval_monomial, pow_one, one_mul] at h
    linear_combination h
  have deriv (i : ℕ) (x : F) (hx : (P.hasseDeriv i).IsRoot x) :
      (q.hasseDeriv i).eval (x - e) = 0 := by
    rw [← taylor_coeff, show taylor (x - e) q = taylor x P by
      dsimp only [q]
      rw [taylor_taylor, sub_add_cancel], taylor_coeff]
    exact hx
  obtain ⟨a, ha, ha₁⟩ := hc 1 (Finset.mem_range.mpr (by omega))
  obtain ⟨b, hb, hb₂⟩ := hc 2 (Finset.mem_range.mpr (by omega))
  have hfirst : 4 * (a - e) ^ 3 + 2 * A * (a - e) + B = 0 := by
    have h := deriv 1 a ha₁
    rw [hq] at h
    simp only [map_add, hasseDeriv_monomial, eval_add, eval_monomial] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have hsecond : 6 * (b - e) ^ 2 + A = 0 := by
    have h := deriv 2 b hb₂
    rw [hq] at h
    simp only [map_add, hasseDeriv_monomial, eval_add, eval_monomial] at h
    norm_num [Nat.choose] at h
    linear_combination h
  obtain ⟨hA, hB⟩ := centered_coefficients h3 h5 h7 (value a ha) hfirst (value b hb) hsecond
  have unique (x : F) (hx : P.IsRoot x) : x = e := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (n := 4) (by decide)).mp
    simpa [hA, hB] using value x hx
  exact zero_ne_one ((unique 0 h0).trans (unique 1 h1).symm)

end CasasAlveroQuartic

#print axioms CasasAlveroQuartic.no_normalized_quartic

namespace CasasAlveroGoodPrime

private lemma small_nat_cast_ne_zero {F : Type*} [Field F] (p n : ℕ) [CharP F p]
    (hp : p.Prime) (hn : n.Prime) (hne : p ≠ n) : (n : F) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (CharP.cast_eq_zero_iff F p n).mp h
  exact hne ((hn.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)

/-- The Casas–Alvero theorem in degrees 4 * p^k for the good primes of the quartic. -/
theorem four_mul_prime_power {K : Type*} [Field K] [CharZero K]
    (p k : ℕ) (hp : p.Prime) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7)
    (P : K[X]) (hP : P.Monic) (hd : P.natDegree = 4 * p ^ k)
    (hCA : HasCasasAlveroProp P) :
    ∃ a : K, P = (X - C a) ^ P.natDegree := by
  apply lift_good_degree p k 4 hp (by decide) _ P hP hd hCA
  intro F _ _ Q hm hQd hQ0 hQ1 hQc
  exact CasasAlveroQuartic.no_normalized_quartic
    (small_nat_cast_ne_zero p 3 hp Nat.prime_three h3)
    (small_nat_cast_ne_zero p 5 hp Nat.prime_five h5)
    (small_nat_cast_ne_zero p 7 hp Nat.prime_seven h7)
    Q hm hQd hQ0 hQ1 hQc

/-- Degrees supplied by the verified quartic good-prime case. -/
def GoodQuarticDegree (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ n = 4 * p ^ k

/-- The exact imported large-degree reduction after removing the quartic good-prime case. -/
theorem large_degree_from_complement
    (remaining : ∀ {K : Type} [Field K] [CharZero K] (P : K[X]),
      P.Monic → 4 ≤ P.natDegree → ¬ GoodQuarticDegree P.natDegree →
      HasCasasAlveroProp P → ∃ a : K, P = (X - C a) ^ P.natDegree) :
    OMA.R_CasasAlvero_casas_alvero_conjecture_R2.H2 := by
  intro K _ _ P hP hd hCA
  by_cases h : GoodQuarticDegree P.natDegree
  · obtain ⟨p, k, hp, h3, h5, h7, he⟩ := h
    exact four_mul_prime_power p k hp h3 h5 h7 P hP he hCA
  · exact remaining P hP hd h hCA

#print axioms four_mul_prime_power
#print axioms large_degree_from_complement

end CasasAlveroGoodPrime
