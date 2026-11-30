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

-- The valuation and contraction proofs above are retained from the independently reviewed Unit 10.

namespace CasasAlveroQuintic

/-- After scaling a nonzero common root of the quintic and its third Hasse
derivative to one, the first two Hasse derivatives cannot both share roots
with the quintic in the indicated characteristics. -/
theorem unit_third_root_impossible {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h7 : (7 : F) ≠ 0)
    (h11 : (11 : F) ≠ 0) (h131 : (131 : F) ≠ 0) (h599 : (599 : F) ≠ 0)
    (h3541 : (3541 : F) ≠ 0) (h8009 : (8009 : F) ≠ 0) (b r s : F)
    (hr : r ^ 5 - 10 * r ^ 3 + b * r ^ 2 - (b - 9) * r = 0)
    (hD1 : 5 * r ^ 4 - 30 * r ^ 2 + 2 * b * r - (b - 9) = 0)
    (hs : s ^ 5 - 10 * s ^ 3 + b * s ^ 2 - (b - 9) * s = 0)
    (hD2 : 10 * s ^ 3 - 30 * s + b = 0) : False := by
  have cubic_of_root (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
      (hx : x ^ 5 - 10 * x ^ 3 + b * x ^ 2 - (b - 9) * x = 0) :
      x ^ 3 + x ^ 2 - 9 * x + b - 9 = 0 := by
    have h : (x * (x - 1)) * (x ^ 3 + x ^ 2 - 9 * x + b - 9) = 0 := by
      linear_combination hx
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx0 (sub_ne_zero.mpr hx1))
  have first : b = 9 ∨ b = 16 ∨ 27 * b ^ 2 - 320 * b - 2304 = 0 := by
    by_cases hr0 : r = 0
    · left
      rw [hr0] at hD1
      linear_combination -hD1
    by_cases hr1 : r = 1
    · right; left
      rw [hr1] at hD1
      linear_combination hD1
    right; right
    have hc := cubic_of_root r hr0 hr1 hr
    have h : (r * (r - 1)) * (3 * r ^ 2 + 2 * r - 9) = 0 := by
      linear_combination hD1 - (2 * r - 1) * hc
    have hq := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hr0 (sub_ne_zero.mpr hr1))
    have hl : 56 * r = 9 * b - 72 := by
      linear_combination (3 * r + 1) * hq - 9 * hc
    have hscaled : (3 : F) ^ 2 * (27 * b ^ 2 - 320 * b - 2304) = 0 := by
      linear_combination (56 : F) ^ 2 * hq - (3 * (56 * r + (9 * b - 72)) + 112) * hl
    exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero _ h3)
  have second : b = 0 ∨ b = 20 ∨
      729 * b ^ 3 - 18620 * b ^ 2 + 68400 * b + 648000 = 0 := by
    by_cases hs0 : s = 0
    · left
      rw [hs0] at hD2
      linear_combination hD2
    by_cases hs1 : s = 1
    · right; left
      rw [hs1] at hD2
      linear_combination hD2
    right; right
    have hc := cubic_of_root s hs0 hs1 hs
    have hq : 10 * s ^ 2 = 60 * s + 90 - 9 * b := by
      linear_combination 10 * hc - hD2
    have hl : (420 - 9 * b) * s = 53 * b - 540 := by
      linear_combination hD2 - (s + 6) * hq
    linear_combination (420 - 9 * b) ^ 2 * hq -
      (10 * ((420 - 9 * b) * s + (53 * b - 540)) - 60 * (420 - 9 * b)) * hl
  rcases first with h9 | h16 | hR
  · rcases second with h0 | h20 | hS
    · apply pow_ne_zero 2 h3
      linear_combination h0 - h9
    · apply h11
      linear_combination h9 - h20
    · apply mul_ne_zero (pow_ne_zero 4 h3) h3541
      rw [h9] at hS
      linear_combination hS
  · rcases second with h0 | h20 | hS
    · apply pow_ne_zero 4 h2
      linear_combination h0 - h16
    · apply pow_ne_zero 2 h2
      linear_combination h16 - h20
    · apply mul_ne_zero (pow_ne_zero 6 h2) h599
      rw [h16] at hS
      linear_combination -hS
  · rcases second with h0 | h20 | hS
    · apply mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 2 h3)
      rw [h0] at hR
      linear_combination -hR
    · apply mul_ne_zero (pow_ne_zero 4 h2) h131
      rw [h20] at hR
      linear_combination hR
    · have hscaled : (2 : F) ^ 4 * (20801 * b - 343620) = 0 := by
        linear_combination (9980 - 729 * b) * hR + 27 * hS
      have hl := (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero _ h2)
      apply mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 7 h3))
        (pow_ne_zero 3 h7)) h8009
      linear_combination (27 * (20801 * b + 343620) - 320 * 20801) * hl - (20801 : F) ^ 2 * hR

end CasasAlveroQuintic

#print axioms CasasAlveroQuintic.unit_third_root_impossible

/-
# Centered coefficient eliminations for Casas–Alvero quintics

The degree-five range is Chellali and Salinier, arXiv:1211.2059v1, Proposition 2.2.
Taylor translation at the fourth-derivative root reduces the proof to the remaining
three derivative witnesses. All equations use Hasse derivatives.
-/

open Polynomial

namespace CasasAlveroQuintic

universe u

private theorem other_coefficients_of_third_root_zero {F : Type u} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h193 : (193 : F) ≠ 0)
    {b c r s : F}
    (hr : r ^ 5 + b * r ^ 2 - c * r = 0)
    (hr₁ : 5 * r ^ 4 + 2 * b * r - c = 0)
    (hs : s ^ 5 + b * s ^ 2 - c * s = 0)
    (hs₂ : 10 * s ^ 3 + b = 0) : b = 0 ∧ c = 0 := by
  have hB : b = -10 * s ^ 3 := by linear_combination hs₂
  have hCₛ (hs0 : s ≠ 0) : c = -9 * s ^ 4 := by
    have h : s * (c - -9 * s ^ 4) = 0 := by
      linear_combination s ^ 2 * hs₂ - hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hs0)
  by_cases hr0 : r = 0
  · have hC : c = 0 := by simpa [hr0] using hr₁
    have hs0 : s = 0 := by
      by_contra hne
      have h9 : (9 : F) ≠ 0 := by
        rw [show (9 : F) = 3 ^ 2 by norm_num]
        exact pow_ne_zero 2 h3
      have h : 9 * s ^ 4 = 0 := by linear_combination hCₛ hne - hC
      exact mul_ne_zero h9 (pow_ne_zero 4 hne) h
    exact ⟨by simpa [hs0] using hB, hC⟩
  have hR : r ^ 4 + b * r - c = 0 := by
    have h : r * (r ^ 4 + b * r - c) = 0 := by linear_combination hr
    exact (mul_eq_zero.mp h).resolve_left hr0
  have hBᵣ : b = -4 * r ^ 3 := by
    have h : r * (b - -4 * r ^ 3) = 0 := by linear_combination hr₁ - hR
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hr0)
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]
    exact pow_ne_zero 2 h2
  have hs0 : s ≠ 0 := by
    intro he
    have hb : b = 0 := by simpa [he] using hB
    have h : 4 * r ^ 3 = 0 := by linear_combination hBᵣ - hb
    exact mul_ne_zero h4 (pow_ne_zero 3 hr0) h
  have hCᵣ : c = -3 * r ^ 4 := by linear_combination r * hBᵣ - hR
  have hpow : r ^ 4 = 3 * s ^ 4 := by
    have h : 3 * (r ^ 4 - 3 * s ^ 4) = 0 := by
      linear_combination hCᵣ - hCₛ hs0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h3)
  have hcube : 4 * r ^ 3 = 10 * s ^ 3 := by linear_combination hBᵣ - hB
  have hbad : (2 : F) ^ 4 * 193 * s ^ 12 = 0 := calc
    (2 : F) ^ 4 * 193 * s ^ 12 = (10 * s ^ 3) ^ 4 - 4 ^ 4 * (3 * s ^ 4) ^ 3 := by ring
    _ = 0 := by rw [← hcube, ← hpow]; ring
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 h2) h193) (pow_ne_zero 12 hs0) hbad).elim

private theorem center_coefficients {F : Type u} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h193 : (193 : F) ≠ 0)
    (unitCase : ∀ b r s : F,
      r ^ 5 - 10 * r ^ 3 + b * r ^ 2 - (b - 9) * r = 0 →
      5 * r ^ 4 - 30 * r ^ 2 + 2 * b * r - (b - 9) = 0 →
      s ^ 5 - 10 * s ^ 3 + b * s ^ 2 - (b - 9) * s = 0 →
      10 * s ^ 3 - 30 * s + b = 0 → False)
    {a b c r s t : F}
    (hr : r ^ 5 - a * r ^ 3 + b * r ^ 2 - c * r = 0)
    (hr₁ : 5 * r ^ 4 - 3 * a * r ^ 2 + 2 * b * r - c = 0)
    (hs : s ^ 5 - a * s ^ 3 + b * s ^ 2 - c * s = 0)
    (hs₂ : 10 * s ^ 3 - 3 * a * s + b = 0)
    (ht : t ^ 5 - a * t ^ 3 + b * t ^ 2 - c * t = 0)
    (ht₃ : 10 * t ^ 2 - a = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  by_cases ht0 : t = 0
  · have ha : a = 0 := by simpa [ht0] using ht₃
    subst a
    simp only [mul_zero, zero_mul, sub_zero] at hr hr₁ hs hs₂
    exact ⟨rfl, other_coefficients_of_third_root_zero h2 h3 h193 hr hr₁ hs hs₂⟩
  have ha : a = 10 * t ^ 2 := (sub_eq_zero.mp ht₃).symm
  let bn := b / t ^ 3
  let rn := r / t
  let sn := s / t
  have hb : bn * t ^ 3 = b := div_mul_cancel₀ _ (pow_ne_zero 3 ht0)
  have hrn : rn * t = r := div_mul_cancel₀ _ ht0
  have hsn : sn * t = s := div_mul_cancel₀ _ ht0
  have hc : c = (bn - 9) * t ^ 4 := by
    have h : t * (c - (bn - 9) * t ^ 4) = 0 := by
      rw [ha, ← hb] at ht
      linear_combination -ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht0)
  rw [← hrn, ha, ← hb, hc] at hr hr₁
  rw [← hsn, ha, ← hb, hc] at hs
  rw [← hsn, ha, ← hb] at hs₂
  have hrn₀ : rn ^ 5 - 10 * rn ^ 3 + bn * rn ^ 2 - (bn - 9) * rn = 0 :=
    (mul_eq_zero.mp (show
      (rn ^ 5 - 10 * rn ^ 3 + bn * rn ^ 2 - (bn - 9) * rn) * t ^ 5 = 0 by
        linear_combination hr)).resolve_right (pow_ne_zero 5 ht0)
  have hrn₁ : 5 * rn ^ 4 - 30 * rn ^ 2 + 2 * bn * rn - (bn - 9) = 0 :=
    (mul_eq_zero.mp (show
      (5 * rn ^ 4 - 30 * rn ^ 2 + 2 * bn * rn - (bn - 9)) * t ^ 4 = 0 by
        linear_combination hr₁)).resolve_right (pow_ne_zero 4 ht0)
  have hsn₀ : sn ^ 5 - 10 * sn ^ 3 + bn * sn ^ 2 - (bn - 9) * sn = 0 :=
    (mul_eq_zero.mp (show
      (sn ^ 5 - 10 * sn ^ 3 + bn * sn ^ 2 - (bn - 9) * sn) * t ^ 5 = 0 by
        linear_combination hs)).resolve_right (pow_ne_zero 5 ht0)
  have hsn₂ : 10 * sn ^ 3 - 30 * sn + bn = 0 :=
    (mul_eq_zero.mp (show (10 * sn ^ 3 - 30 * sn + bn) * t ^ 3 = 0 by
        linear_combination hs₂)).resolve_right (pow_ne_zero 3 ht0)
  exact (unitCase bn rn sn hrn₀ hrn₁ hsn₀ hsn₂).elim

private theorem no_normalized_quintic_of_unit_case {F : Type u} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h193 : (193 : F) ≠ 0)
    (unitCase : ∀ b r s : F,
      r ^ 5 - 10 * r ^ 3 + b * r ^ 2 - (b - 9) * r = 0 →
      5 * r ^ 4 - 30 * r ^ 2 + 2 * b * r - (b - 9) = 0 →
      s ^ 5 - 10 * s ^ 3 + b * s ^ 2 - (b - 9) * s = 0 →
      10 * s ^ 3 - 30 * s + b = 0 → False)
    (P : F[X]) (hm : P.Monic) (hd : P.natDegree = 5)
    (h0 : P.IsRoot 0) (h1 : P.IsRoot 1) (hc : CasasAlvero.HasCasasAlveroPropᵣ P) : False := by
  obtain ⟨e, he, he₄⟩ := hc 4 (Finset.mem_range.mpr (by omega))
  let q := taylor e P
  let a := -q.coeff 3
  let b := q.coeff 2
  let c := -q.coeff 1
  have hc₁ : q.coeff 1 = -c := (neg_neg _).symm
  have hc₃ : q.coeff 3 = -a := (neg_neg _).symm
  have hq₀ : q.coeff 0 = 0 := (taylor_coeff_zero e P).trans he
  have hq₄ : q.coeff 4 = 0 := (taylor_coeff e P 4).trans he₄
  have hq₅ : q.coeff 5 = 1 := by
    change (taylor e P).coeff 5 = 1
    rw [← hd, coeff_taylor_natDegree]
    exact hm
  have hq : q = monomial 1 (-c) + monomial 2 b + monomial 3 (-a) + monomial 5 1 := calc
    q = ∑ i ∈ Finset.range 6, monomial i (q.coeff i) :=
      q.as_sum_range' 6 (by simp [q, hd])
    _ = _ := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hq₀, hc₁, hc₃, hq₄, hq₅,
        monomial_zero_right, zero_add, add_zero, b]
  have value (x : F) (hx : P.IsRoot x) :
      (x - e) ^ 5 - a * (x - e) ^ 3 + b * (x - e) ^ 2 - c * (x - e) = 0 := by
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
  obtain ⟨r, hr, hr₁⟩ := hc 1 (Finset.mem_range.mpr (by omega))
  obtain ⟨s, hs, hs₂⟩ := hc 2 (Finset.mem_range.mpr (by omega))
  obtain ⟨t, ht, ht₃⟩ := hc 3 (Finset.mem_range.mpr (by omega))
  have hfirst : 5 * (r - e) ^ 4 - 3 * a * (r - e) ^ 2 + 2 * b * (r - e) - c = 0 := by
    have h := deriv 1 r hr₁
    rw [hq] at h
    simp only [map_add, hasseDeriv_monomial, eval_add, eval_monomial] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have hsecond : 10 * (s - e) ^ 3 - 3 * a * (s - e) + b = 0 := by
    have h := deriv 2 s hs₂
    rw [hq] at h
    simp only [map_add, hasseDeriv_monomial, eval_add, eval_monomial] at h
    norm_num [Nat.choose] at h
    linear_combination h
  have hthird : 10 * (t - e) ^ 2 - a = 0 := by
    have h := deriv 3 t ht₃
    rw [hq] at h
    simp only [map_add, hasseDeriv_monomial, eval_add, eval_monomial] at h
    norm_num [Nat.choose] at h
    linear_combination h
  obtain ⟨ha, hb, hcz⟩ := center_coefficients h2 h3 h193 unitCase
    (value r hr) hfirst (value s hs) hsecond (value t ht) hthird
  have unique (x : F) (hx : P.IsRoot x) : x = e := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (n := 5) (by decide)).mp
    simpa [ha, hb, hcz] using value x hx
  exact zero_ne_one ((unique 0 h0).trans (unique 1 h1).symm)

#print axioms no_normalized_quintic_of_unit_case

end CasasAlveroQuintic

namespace CasasAlveroQuintic

open Polynomial CasasAlvero

/-- The bad residue primes for the degree-five calculation. -/
def exceptionalPrimes : Finset ℕ := {2, 3, 7, 11, 131, 193, 599, 3541, 8009}

private theorem exceptional_prime (q : ℕ) (hq : q ∈ exceptionalPrimes) : q.Prime := by
  simp only [exceptionalPrimes, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- A normalized Casas–Alvero quintic cannot exist in any good prime characteristic. -/
theorem no_normalized_quintic {F : Type*} [Field F] (p : ℕ) [CharP F p]
    (hp : p.Prime) (hgood : p ∉ exceptionalPrimes)
    (P : F[X]) (hm : P.Monic) (hd : P.natDegree = 5) (h0 : P.IsRoot 0)
    (h1 : P.IsRoot 1) (hc : HasCasasAlveroPropᵣ P) : False := by
  have nz (q : ℕ) (hq : q ∈ exceptionalPrimes) : (q : F) ≠ 0 := by
    intro hz
    have hdiv : p ∣ q := (CharP.cast_eq_zero_iff F p q).mp hz
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (exceptional_prime q hq)).mp hdiv
    exact hgood (heq.symm ▸ hq)
  have h2 := nz 2 (by decide)
  have h3 := nz 3 (by decide)
  have h193 := nz 193 (by decide)
  exact no_normalized_quintic_of_unit_case h2 h3 h193
    (unit_third_root_impossible h2 h3 (nz 7 (by decide)) (nz 11 (by decide)) (nz 131 (by decide))
      (nz 599 (by decide)) (nz 3541 (by decide)) (nz 8009 (by decide))) P hm hd h0 h1 hc

/-- Chellali–Salinier's quintic family over any characteristic-zero field. -/
theorem five_mul_prime_power {K : Type*} [Field K] [CharZero K]
    (p k : ℕ) (hp : p.Prime) (hgood : p ∉ exceptionalPrimes)
    (P : K[X]) (hP : P.Monic) (hd : P.natDegree = 5 * p ^ k) (hCA : HasCasasAlveroProp P) :
    ∃ a : K, P = (X - C a) ^ P.natDegree :=
  CasasAlveroGoodPrime.lift_good_degree p k 5 hp (by decide)
    (no_normalized_quintic p hp hgood) P hP hd hCA

/-- Degrees supplied by the quintic theorem. -/
def GoodQuinticDegree (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ p ∉ exceptionalPrimes ∧ n = 5 * p ^ k

/-- The exact merged large-degree step after supplying the good-prime quintic family. -/
theorem large_degree_from_complement
    (remaining : ∀ {K : Type} [Field K] [CharZero K] (P : K[X]),
      P.Monic → 4 ≤ P.natDegree → ¬ GoodQuinticDegree P.natDegree →
      HasCasasAlveroProp P → ∃ a : K, P = (X - C a) ^ P.natDegree) :
    OMA.R_CasasAlvero_casas_alvero_conjecture_R2.H2 := by
  intro K _ _ P hm hd hca
  by_cases h : GoodQuinticDegree P.natDegree
  · obtain ⟨p, k, hp, hg, hdeg⟩ := h
    exact five_mul_prime_power p k hp hg P hm hdeg hca
  · exact remaining P hm hd h hca

#print axioms no_normalized_quintic
#print axioms five_mul_prime_power
#print axioms large_degree_from_complement

end CasasAlveroQuintic

/- Explicit normalized Casas–Alvero quintics over all nine excluded prime fields. -/

open Polynomial CasasAlvero

namespace CasasAlveroQuinticControls

private theorem ofEvaluations {F : Type*} [Field F] (A B D r s t : F)
    (h1 : 1 + A + B + D = 0)
    (hr : r ^ 5 + A * r ^ 3 + B * r ^ 2 + D * r = 0)
    (hr₁ : 5 * r ^ 4 + 3 * A * r ^ 2 + 2 * B * r + D = 0)
    (hs : s ^ 5 + A * s ^ 3 + B * s ^ 2 + D * s = 0)
    (hs₂ : 10 * s ^ 3 + 3 * A * s + B = 0)
    (ht : t ^ 5 + A * t ^ 3 + B * t ^ 2 + D * t = 0)
    (ht₃ : 10 * t ^ 2 + A = 0) :
    ∃ P : F[X], P.Monic ∧ P.natDegree = 5 ∧ P.IsRoot 0 ∧ P.IsRoot 1 ∧
      HasCasasAlveroPropᵣ P := by
  let P : F[X] := monomial 5 1 + monomial 3 A + monomial 2 B + monomial 1 D
  have hdeg : P.natDegree ≤ 5 := by
    change (monomial 5 (1 : F) + monomial 3 A + monomial 2 B + monomial 1 D).natDegree ≤ 5
    apply (natDegree_add_le _ _).trans
    refine max_le ?_ ((natDegree_monomial_le D).trans (by decide))
    apply (natDegree_add_le _ _).trans
    refine max_le ?_ ((natDegree_monomial_le B).trans (by decide))
    exact (natDegree_add_le _ _).trans
      (max_le (natDegree_monomial_le _) ((natDegree_monomial_le A).trans (by decide)))
  have hcoeff : P.coeff 5 = 1 := by simp [P, coeff_monomial]
  have hd : P.natDegree = 5 :=
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (hcoeff ▸ one_ne_zero)
  have hP0 : P.IsRoot 0 := by simp [IsRoot.def, P]
  refine ⟨P, monic_of_natDegree_le_of_coeff_eq_one 5 hdeg hcoeff, hd, hP0, ?_, ?_⟩
  · simpa [IsRoot.def, P, add_comm, add_left_comm] using h1
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hd] at hi'
    have value (x : F) (hx : x ^ 5 + A * x ^ 3 + B * x ^ 2 + D * x = 0) :
        P.IsRoot x := by
      simp only [IsRoot.def, P, eval_add, eval_monomial, pow_one, one_mul]
      linear_combination hx
    interval_cases i
    · exact ⟨0, hP0, by simpa using hP0⟩
    · refine ⟨r, value r hr, ?_⟩
      simp only [IsRoot.def, P, map_add, hasseDeriv_monomial, eval_add, eval_monomial]
      norm_num [Nat.choose]
      linear_combination hr₁
    · refine ⟨s, value s hs, ?_⟩
      simp only [IsRoot.def, P, map_add, hasseDeriv_monomial, eval_add, eval_monomial]
      norm_num [Nat.choose]
      linear_combination hs₂
    · refine ⟨t, value t ht, ?_⟩
      simp only [IsRoot.def, P, map_add, hasseDeriv_monomial, eval_add, eval_monomial]
      norm_num [Nat.choose]
      linear_combination ht₃
    · refine ⟨0, hP0, ?_⟩
      simp only [IsRoot.def, P, map_add, hasseDeriv_monomial, eval_add, eval_monomial]
      norm_num [Nat.choose]

/-- Every excluded prime admits a normalized counterexample in the residue field. -/
theorem bad_prime_examples (p : ℕ) [Fact p.Prime]
    (hp : p ∈ ({2, 3, 7, 11, 131, 193, 599, 3541, 8009} : Finset ℕ)) :
    ∃ P : (ZMod p)[X], P.Monic ∧ P.natDegree = 5 ∧ P.IsRoot 0 ∧ P.IsRoot 1 ∧
      HasCasasAlveroPropᵣ P := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply ofEvaluations (F := ZMod 2) 0 0 1 1 0 1 <;> norm_num <;> exact ZMod.natCast_self 2
  · apply ofEvaluations (F := ZMod 3) 2 0 0 0 0 1 <;> norm_num <;> exact ZMod.natCast_self 3
  · apply ofEvaluations (F := ZMod 7) 4 1 1 2 2 1 <;> norm_num <;> exact ZMod.natCast_self 7
  · apply ofEvaluations (F := ZMod 11) 1 9 0 0 1 1 <;> norm_num <;> exact ZMod.natCast_self 11
  · apply ofEvaluations (F := ZMod 131) 121 20 120 30 1 1 <;> norm_num <;> exact ZMod.natCast_self 131
  · apply ofEvaluations (F := ZMod 193) 0 189 3 1 33 0 <;> norm_num <;> exact ZMod.natCast_self 193
  · apply ofEvaluations (F := ZMod 599) 589 16 592 1 331 1 <;> norm_num <;> exact ZMod.natCast_self 599
  · apply ofEvaluations (F := ZMod 3541) 3531 9 0 0 1974 1 <;> norm_num <;> exact ZMod.natCast_self 3541
  · apply ofEvaluations (F := ZMod 8009) 7999 2108 5910 4342 7333 1 <;> norm_num <;>
      exact ZMod.natCast_self 8009

#print axioms bad_prime_examples

end CasasAlveroQuinticControls

namespace CasasAlveroQuintic

open Polynomial CasasAlvero

/-- The admitted characteristic-five boundary over an arbitrary field. -/
theorem characteristic_five_boundary {F : Type*} [Field F] [CharP F 5] :
    ¬ ∃ P : F[X], P.Monic ∧ P.natDegree = 5 ∧ P.IsRoot 0 ∧ P.IsRoot 1 ∧
      HasCasasAlveroPropᵣ P := by
  rintro ⟨P, hm, hd, h0, h1, hc⟩
  exact no_normalized_quintic 5 (by norm_num) (by decide) P hm hd h0 h1 hc

/-- The positive and negative certificates use the same set of residue primes. -/
theorem prime_field_boundary (p : ℕ) [Fact p.Prime] :
    (∃ P : (ZMod p)[X], P.Monic ∧ P.natDegree = 5 ∧ P.IsRoot 0 ∧ P.IsRoot 1 ∧
      HasCasasAlveroPropᵣ P) ↔ p ∈ exceptionalPrimes := by
  constructor
  · rintro ⟨P, hm, hd, h0, h1, hc⟩
    by_contra hgood
    exact no_normalized_quintic p Fact.out hgood P hm hd h0 h1 hc
  · exact CasasAlveroQuinticControls.bad_prime_examples p

/-- The polynomial printed for characteristic three in Proposition 2.2 has
no common root with its fourth Hasse derivative over any such field. -/
theorem printed_characteristic_three_example {F : Type*} [Field F] [CharP F 3] :
    ¬ HasCasasAlveroPropᵣ (X ^ 5 + X ^ 4 : F[X]) := by
  intro hc
  have hd : (X ^ 5 + X ^ 4 : F[X]).natDegree = 5 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp
  obtain ⟨x, hx, hx₄⟩ := hc 4 (Finset.mem_range.mpr (by omega))
  have h₄ : (5 : F) * x + 1 = 0 := by
    rw [IsRoot.def] at hx₄
    simp only [map_add, X_pow_eq_monomial, hasseDeriv_monomial, eval_add, eval_monomial] at hx₄
    norm_num [Nat.choose] at hx₄
    linear_combination hx₄
  have h3 : (3 : F) = 0 := (CharP.cast_eq_zero_iff F 3 3).mpr dvd_rfl
  have hfactor : (5 : F) = -1 := by linear_combination 2 * h3
  have hx₁ : x = 1 := by
    rw [hfactor] at h₄
    linear_combination -h₄
  have dz : (1 : F) + 1 = 0 := by simpa [IsRoot.def, hx₁] using hx
  have h2 : (2 : F) = 0 := by linear_combination dz
  exact (show ¬ 3 ∣ 2 by decide) ((CharP.cast_eq_zero_iff F 3 2).mp h2)

/-- The same printed example fails the pinned common-factor formulation. -/
theorem printed_characteristic_three_notCasasAlvero {F : Type*} [Field F] [CharP F 3] :
    ¬ HasCasasAlveroProp (X ^ 5 + X ^ 4 : F[X]) := by
  intro hc
  let f := algebraMap F (AlgebraicClosure F)
  have hmap : HasCasasAlveroProp ((X ^ 5 + X ^ 4 : F[X]).map f) :=
    HasCasasAlveroProp.map_iff.mpr hc
  apply printed_characteristic_three_example (F := AlgebraicClosure F)
  simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X] using
    hasCasasAlveroProp_iffᵣ.mp hmap

#print axioms characteristic_five_boundary
#print axioms prime_field_boundary
#print axioms printed_characteristic_three_example
#print axioms printed_characteristic_three_notCasasAlvero

end CasasAlveroQuintic
