import QuinticBoundaryAudit

/-! Independent checks at the boundary using the pinned common-factor predicate. -/

open Polynomial CasasAlvero CasasAlveroQuintic

namespace QuinticReview

private theorem distinctRootsPrecludePower {F : Type*} [Field F] {P : F[X]}
    (hd : P.natDegree = 5) (h0 : P.IsRoot 0) (h1 : P.IsRoot 1) :
    ¬ ∃ a : F, P = (X - C a) ^ P.natDegree := by
  rintro ⟨a, ha⟩
  have uniq (x : F) (hx : P.IsRoot x) : x = a := by
    rw [IsRoot.def, ha, hd, eval_pow, eval_sub, eval_X, eval_C] at hx
    exact sub_eq_zero.mp ((pow_eq_zero_iff (n := 5) (by decide)).mp hx)
  exact zero_ne_one ((uniq 0 h0).trans (uniq 1 h1).symm)

theorem badPrimeCommonFactor (p : ℕ) [Fact p.Prime] (hp : p ∈ exceptionalPrimes) :
    ∃ P : (ZMod p)[X], P.Monic ∧ P.natDegree = 5 ∧ HasCasasAlveroProp P ∧
      ¬ ∃ a : ZMod p, P = (X - C a)^P.natDegree := by
  obtain ⟨P, hm, hd, h0, h1, hr⟩ := (prime_field_boundary p).mpr hp
  exact ⟨P, hm, hd, hr.hasCasasAlveroProp, distinctRootsPrecludePower hd h0 h1⟩

theorem commonFactorBoundary (p : ℕ) [Fact p.Prime] :
    (∃ P : (ZMod p)[X], P.Monic ∧ P.natDegree = 5 ∧ P.IsRoot 0 ∧ P.IsRoot 1 ∧
      HasCasasAlveroProp P) ↔ p ∈ exceptionalPrimes := by
  constructor
  · rintro ⟨P, hm, hd, h0, h1, hc⟩
    by_contra hg
    let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    exact no_normalized_quintic p Fact.out hg (P.map f) (hm.map f) ((natDegree_map f).trans hd)
      (by simpa using h0.map (f := f)) (by simpa using h1.map (f := f))
      (hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hc))
  · intro hp
    obtain ⟨P, hm, hd, h0, h1, hr⟩ := (prime_field_boundary p).mpr hp
    exact ⟨P, hm, hd, h0, h1, hr.hasCasasAlveroProp⟩

theorem charFiveViaDegreeOne {F : Type*} [Field F] [CharP F 5] (P : F[X])
    (hm : P.Monic) (hd : P.natDegree = 5) (h0 : P.IsRoot 0) (h1 : P.IsRoot 1)
    (hc : HasCasasAlveroProp P) : False := by
  let f := algebraMap F (AlgebraicClosure F)
  obtain ⟨R, hR, hdeg, hz, ho, _⟩ := CasasAlveroGoodPrime.contract_normalized
    5 1 1 (by decide) (P.map f) (hm.map f)
    (by simpa using (natDegree_map f).trans hd)
    (by simpa using h0.map (f := f)) (by simpa using h1.map (f := f))
    (hasCasasAlveroProp_iffᵣ.mp (HasCasasAlveroProp.map_iff.mpr hc))
  have hc0 : R.coeff 0 = 0 := (coeff_zero_eq_eval_zero R).trans hz
  have hX : R = X := by simpa only [hc0, map_zero, add_zero] using hR.eq_X_add_C hdeg
  simp [hX, IsRoot.def] at ho

theorem correctedThree :
    let P := (X ^ 5 - X ^ 3 : (ZMod 3)[X])
    P.Monic ∧ P.natDegree = 5 ∧ HasCasasAlveroProp P ∧
      ¬ ∃ a : ZMod 3, P = (X - C a)^P.natDegree := by
  dsimp only
  let P := (X ^ 5 - X ^ 3 : (ZMod 3)[X])
  have hlt : (X ^ 3 : (ZMod 3)[X]).natDegree < (X ^ 5 : (ZMod 3)[X]).natDegree := by simp
  have hd : P.natDegree = 5 := by
    change (X ^ 5 - X ^ 3 : (ZMod 3)[X]).natDegree = 5
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt]
    simp
  have hm : P.Monic := (monic_X_pow 5).sub_of_left (degree_lt_degree hlt)
  have h0 : P.IsRoot 0 := by simp [P, IsRoot.def]
  have h1 : P.IsRoot 1 := by simp [P, IsRoot.def]
  refine ⟨hm, hd, HasCasasAlveroPropᵣ.hasCasasAlveroProp ?_, distinctRootsPrecludePower hd h0 h1⟩
  change HasCasasAlveroPropᵣ P
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hd] at hi'
  interval_cases i
  · exact ⟨0, h0, by simpa using h0⟩
  all_goals first
    | exact ⟨0, h0, by
        simp only [P, IsRoot.def, map_sub, X_pow_eq_monomial, hasseDeriv_monomial,
          eval_sub, eval_monomial]
        decide +kernel⟩
    | exact ⟨1, h1, by
        simp only [P, IsRoot.def, map_sub, X_pow_eq_monomial, hasseDeriv_monomial,
          eval_sub, eval_monomial]
        decide +kernel⟩

#print axioms badPrimeCommonFactor
#print axioms commonFactorBoundary
#print axioms charFiveViaDegreeOne
#print axioms correctedThree

end QuinticReview
