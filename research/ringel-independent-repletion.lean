import Mathlib

/-!
Quantitative independent thinning of replete pairs, as used in Lemma 3.14
of Richard Montgomery, Alexey Pokrovskiy and Benny Sudakov,
A proof of Ringel's Conjecture, arXiv:2001.02665v2.

In a locally 2-bounded colouring, the contribution of each retained
vertex to the count of a fixed colour is between zero and two.
The proof uses Mathlib's Hoeffding inequality for independent sums.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace KnownAnalysis.RingelRepletion

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem weighted_retention_lower_tail (B : Finset V) (w : V → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (R : V → Ω → ℝ) (hInd : iIndepFun R μ)
    (hMeas : ∀ v, Measurable (R v))
    (hSupport : ∀ v, ∀ᵐ ω ∂μ, R v ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ v, ∫ ω, R v ω ∂μ = q)
    (hw : ∀ v ∈ B, w v ∈ Set.Icc (0 : ℝ) 2) :
    μ.real {ω | (∑ v ∈ B, w v * R v ω) < q * (∑ v ∈ B, w v) / 2} ≤
      Real.exp (-(q * (∑ v ∈ B, w v) / 2) ^ 2 / (2 * (B.card : ℝ))) := by
  let Y (v : V) (ω : Ω) := w v * q - w v * R v ω
  have hiY : iIndepFun Y μ := hInd.comp (g := fun v x => w v * q - w v * x)
    (fun v => by fun_prop)
  have hgY (v : V) (hv : v ∈ B) : HasSubgaussianMGF (Y v) 1 μ := by
    have hBound : ∀ᵐ ω ∂μ, w v * R v ω ∈ Set.Icc (0 : ℝ) 2 := by
      filter_upwards [hSupport v] with ω hω
      exact ⟨mul_nonneg (hw v hv).1 hω.1,
        (mul_le_mul_of_nonneg_left hω.2 (hw v hv).1).trans (by simpa using (hw v hv).2)⟩
    have hExp := hasSubgaussianMGF_of_mem_Icc
      (X := fun ω => w v * R v ω) (by fun_prop) hBound
    have hInt : ∫ ω, w v * R v ω ∂μ = w v * q := by
      rw [integral_const_mul, hMean v]
    have hc : (‖(2 : ℝ) - 0‖₊ / 2) ^ 2 = (1 : ℝ≥0) := by
      apply NNReal.coe_injective
      norm_num [Real.norm_eq_abs]
    rw [hInt, hc] at hExp
    exact hExp.neg.congr (ae_of_all _ fun ω => neg_sub _ _)
  let a := q * (∑ v ∈ B, w v) / 2
  have ha : 0 ≤ a := by
    exact div_nonneg (mul_nonneg hq (Finset.sum_nonneg fun v hv => (hw v hv).1)) (by norm_num)
  refine (measureReal_mono (s₂ := {ω | a ≤ ∑ v ∈ B, Y v ω}) ?_).trans ?_
  · intro ω hω
    change (∑ v ∈ B, w v * R v ω) < a at hω
    change a ≤ ∑ v ∈ B, Y v ω
    simp only [Y, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp [a] at *
    rw [mul_comm _ q]
    linarith
  · simpa [a] using HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hiY hgY ha

theorem simultaneous_weighted_retention_lower_tail {C : Type*} [Fintype C]
    (B : Finset V) (weight : C → V → ℝ) (L q : ℝ)
    (hL : 0 ≤ L) (hq : 0 ≤ q) (R : V → Ω → ℝ) (hInd : iIndepFun R μ)
    (hMeas : ∀ v, Measurable (R v))
    (hSupport : ∀ v, ∀ᵐ ω ∂μ, R v ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ v, ∫ ω, R v ω ∂μ = q)
    (hw : ∀ c, ∀ v ∈ B, weight c v ∈ Set.Icc (0 : ℝ) 2)
    (hReplete : ∀ c, L ≤ ∑ v ∈ B, weight c v) :
    μ.real {ω | ∃ c, (∑ v ∈ B, weight c v * R v ω) < q * L / 2} ≤
      (Fintype.card C : ℝ) * Real.exp (-(q * L / 2) ^ 2 / (2 * (B.card : ℝ))) := by
  let bad (c : C) : Set Ω := {ω | (∑ v ∈ B, weight c v * R v ω) < q * L / 2}
  have hc (c : C) : μ.real (bad c) ≤ Real.exp (-(q * L / 2) ^ 2 / (2 * (B.card : ℝ))) := by
    have hqle : q * L / 2 ≤ q * (∑ v ∈ B, weight c v) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hReplete c) hq) (by norm_num)
    have hSub : bad c ⊆ {ω | (∑ v ∈ B, weight c v * R v ω) <
        q * (∑ v ∈ B, weight c v) / 2} :=
      fun _ hω => lt_of_lt_of_le hω hqle
    refine (measureReal_mono hSub).trans
      ((weighted_retention_lower_tail B (weight c) q hq R hInd hMeas hSupport hMean (hw c)).trans ?_)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ (by positivity) hqle 2)) (by positivity)
  rw [show {ω | ∃ c, (∑ v ∈ B, weight c v * R v ω) < q * L / 2} = ⋃ c, bad c by
    ext ω
    simp [bad]]
  calc
    μ.real (⋃ c, bad c) ≤ ∑ c, μ.real (bad c) :=
      measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _ : C, Real.exp (-(q * L / 2) ^ 2 / (2 * (B.card : ℝ))) :=
      Finset.sum_le_sum fun c _ => hc c
    _ = _ := by simp

noncomputable def retentionLaw (V : Type*) [Fintype V] (q : Set.Icc (0 : ℝ) 1) :
    Measure (V → ℝ) :=
  Measure.pi (fun _ : V => bernoulliMeasure (1 : ℝ) 0 q)

instance retentionLaw_isProbabilityMeasure [Fintype V] (q : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (retentionLaw V q) := by
  unfold retentionLaw
  infer_instance

private theorem ae_retention_is_bit [Fintype V] (q : Set.Icc (0 : ℝ) 1) (v : V) :
    ∀ᵐ ω ∂retentionLaw V q, ω v = 0 ∨ ω v = 1 := by
  have h : MeasurableSet {x : ℝ | x = 0 ∨ x = 1} :=
    (measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton 1)
  have hb : ∀ᵐ x ∂bernoulliMeasure (1 : ℝ) 0 q, x = 0 ∨ x = 1 := by
    rw [bernoulliMeasure_def, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure ((ae_dirac_iff h).2 (Or.inr rfl)) _,
      Measure.ae_smul_measure ((ae_dirac_iff h).2 (Or.inl rfl)) _⟩
  exact (measurePreserving_eval (fun _ : V => bernoulliMeasure (1 : ℝ) 0 q) v).quasiMeasurePreserving.ae hb

noncomputable def retainedVertices (B : Finset V) (ω : V → ℝ) : Finset V := by
  classical
  exact B.filter (fun b => ω b = 1)

noncomputable def colourDegree {C : Type*} (colour : V → V → C) (A : Finset V)
    (c : C) (b : V) : ℕ := by
  classical
  exact (A.filter (fun a => colour a b = c)).card

noncomputable def colourCount {C : Type*} (colour : V → V → C) (A B : Finset V)
    (c : C) : ℕ :=
  ∑ b ∈ B, colourDegree colour A c b

theorem colourCount_eq_crossing_card {C : Type*} (colour : V → V → C) (A B : Finset V)
    (c : C) : colourCount colour A B c =
      (by classical exact ((A ×ˢ B).filter fun e : V × V => colour e.1 e.2 = c).card) := by
  classical
  simp only [colourCount, colourDegree, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_comm

/-- Failure to retain at least half the expected lower bound in any colour,
for a fixed pair of vertex sets. -/
theorem colour_repletion_after_thinning {C : Type*} [Fintype V] [Fintype C]
    (colour : V → V → C) (A B : Finset V) (q : Set.Icc (0 : ℝ) 1) (L : ℝ)
    (hL : 0 ≤ L) (hRep : ∀ c, L ≤ colourCount colour A B c)
    (hTwo : ∀ c, ∀ b ∈ B, colourDegree colour A c b ≤ 2) :
    (retentionLaw V q).real {ω | ∃ c,
      (colourCount colour A (retainedVertices B ω) c : ℝ) < (q : ℝ) * L / 2} ≤
      (Fintype.card C : ℝ) * Real.exp (-((q : ℝ) * L / 2) ^ 2 / (2 * (B.card : ℝ))) := by
  classical
  let R (v : V) (ω : V → ℝ) : ℝ := ω v
  let weight (c : C) (v : V) : ℝ := colourDegree colour A c v
  have hind : iIndepFun R (retentionLaw V q) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hsupport (v : V) : ∀ᵐ ω ∂retentionLaw V q, R v ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ae_retention_is_bit q v] with ω hω
    rcases hω with h | h <;> simp [R, h]
  have hmean (v : V) : ∫ ω, R v ω ∂retentionLaw V q = (q : ℝ) := by
    unfold retentionLaw R
    rw [integral_eval, integral_bernoulliMeasure]
    simp
  have hw (c : C) (v : V) (hv : v ∈ B) : weight c v ∈ Set.Icc (0 : ℝ) 2 := by
    dsimp [weight]
    exact ⟨by positivity, by exact_mod_cast hTwo c v hv⟩
  have hreplete (c : C) : L ≤ ∑ v ∈ B, weight c v := by
    simpa [weight, colourCount, Nat.cast_sum] using hRep c
  have hbound := simultaneous_weighted_retention_lower_tail B weight L (q : ℝ) hL q.2.1 R
    hind (fun v => measurable_pi_apply v) hsupport hmean hw hreplete
  refine (measureReal_congr ?_).trans_le hbound
  filter_upwards [ae_all_iff.2 (fun v => ae_retention_is_bit q v)] with ω hω
  have heq (c : C) : (colourCount colour A (retainedVertices B ω) c : ℝ) =
      ∑ v ∈ B, weight c v * R v ω := by
    simp only [colourCount, retainedVertices, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by
      rcases hω v with h | h <;> simp [h, weight, R]
  apply propext
  change (∃ c, (colourCount colour A (retainedVertices B ω) c : ℝ) < (q : ℝ) * L / 2) ↔
    (∃ c, (∑ v ∈ B, weight c v * R v ω) < (q : ℝ) * L / 2)
  simp only [heq]

private theorem measurable_thinning_failure {C : Type*} [Fintype C]
    (colour : V → V → C) (A B : Finset V) (threshold : ℝ) :
    MeasurableSet {ω : V → ℝ | ∃ c,
      (colourCount colour A (retainedVertices B ω) c : ℝ) < threshold} := by
  classical
  rw [show {ω : V → ℝ | ∃ c, (colourCount colour A (retainedVertices B ω) c : ℝ) < threshold} =
      ⋃ c : C, {ω | (colourCount colour A (retainedVertices B ω) c : ℝ) < threshold} by
    ext ω
    simp]
  apply MeasurableSet.iUnion
  intro c
  refine measurableSet_lt ?_ measurable_const
  simp only [colourCount, retainedVertices, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
    Nat.cast_zero]
  refine Finset.measurable_sum _ fun v _ => ?_
  have hv : Measurable (fun ω : V → ℝ => ω v) := measurable_pi_apply v
  exact Measurable.ite (measurableSet_eq_fun hv measurable_const)
    measurable_const measurable_const

private theorem colour_repletion_uniform {C : Type*} [Fintype V] [Fintype C]
    (colour : V → V → C) (A B : Finset V) (q : Set.Icc (0 : ℝ) 1) (L : ℝ)
    (hL : 0 ≤ L) (hRep : ∀ c, L ≤ colourCount colour A B c)
    (hTwo : ∀ c, ∀ b ∈ B, colourDegree colour A c b ≤ 2) :
    (retentionLaw V q).real {ω | ∃ c,
      (colourCount colour A (retainedVertices B ω) c : ℝ) < (q : ℝ) * L / 2} ≤
      (Fintype.card C : ℝ) * Real.exp (-((q : ℝ) * L / 2) ^ 2 / (2 * (Fintype.card V : ℝ))) := by
  classical
  by_cases hB : 0 < B.card
  · refine (colour_repletion_after_thinning colour A B q L hL hRep hTwo).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hpos : 0 < (B.card : ℝ) := by exact_mod_cast hB
    have hcard : (B.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ B
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_left
      (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hcard (by norm_num)))
      (neg_nonpos.mpr (sq_nonneg _))
  · have hBad : {ω | ∃ c,
        (colourCount colour A (retainedVertices B ω) c : ℝ) < (q : ℝ) * L / 2} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨c, hc⟩
      have hempty : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hB)
      have hL0 : L ≤ 0 := by simpa [colourCount, hempty] using hRep c
      simp only [hempty, retainedVertices, Finset.filter_empty, colourCount, Finset.sum_empty,
        Nat.cast_zero] at hc
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos q.2.1 hL0) (by norm_num))) hc
    rw [hBad, measureReal_empty]
    positivity

/-- A random replete pair and an independent Bernoulli reservoir obey the
finite probability bound underlying MPS Lemma 3.14. -/
theorem random_pair_repletion_after_thinning {C P : Type*} [Fintype V] [Fintype C]
    [MeasurableSpace P] (ν : Measure P) [IsProbabilityMeasure ν]
    (colour : V → V → C) (A B : P → Finset V) (q : Set.Icc (0 : ℝ) 1) (L : ℝ)
    (hL : 0 ≤ L)
    (hA : ∀ S, MeasurableSet {x | A x = S})
    (hB : ∀ S, MeasurableSet {x | B x = S})
    (hTwo : ∀ x c, ∀ b ∈ B x, colourDegree colour (A x) c b ≤ 2) :
    (ν.prod (retentionLaw V q)).real {p : P × (V → ℝ) | ∃ c,
      (colourCount colour (A p.1) (retainedVertices (B p.1) p.2) c : ℝ) < (q : ℝ) * L / 2} ≤
      ν.real {x | ∃ c, (colourCount colour (A x) (B x) c : ℝ) < L} +
        (Fintype.card C : ℝ) * Real.exp (-((q : ℝ) * L / 2) ^ 2 / (2 * (Fintype.card V : ℝ))) := by
  classical
  let bad : Set P := {x | ∃ c, (colourCount colour (A x) (B x) c : ℝ) < L}
  let fail : Set (P × (V → ℝ)) := {p | ∃ c,
    (colourCount colour (A p.1) (retainedVertices (B p.1) p.2) c : ℝ) < (q : ℝ) * L / 2}
  let bound : ℝ := (Fintype.card C : ℝ) * Real.exp (-((q : ℝ) * L / 2) ^ 2 / (2 * (Fintype.card V : ℝ)))
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  have hbad : MeasurableSet bad := by
    rw [show bad = ⋃ S : Finset V, ⋃ T : Finset V,
      {x | A x = S ∧ B x = T} ∩ (if ∃ c, (colourCount colour S T c : ℝ) < L then Set.univ else ∅) by
      ext x
      simp only [bad, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hx
        exact ⟨A x, B x, ⟨rfl, rfl⟩, by simp [hx]⟩
      · rintro ⟨S, T, ⟨hS, hT⟩, hp⟩
        subst S
        subst T
        by_contra nh
        simp [nh] at hp]
    exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun T =>
      ((hA S).inter (hB T)).inter (by split <;> simp)
  have hfail : MeasurableSet fail := by
    rw [show fail = ⋃ S : Finset V, ⋃ T : Finset V,
      {x | A x = S ∧ B x = T} ×ˢ {ω | ∃ c,
        (colourCount colour S (retainedVertices T ω) c : ℝ) < (q : ℝ) * L / 2} by
      ext ⟨x, ω⟩
      simp only [fail, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
      constructor
      · exact fun hx => ⟨A x, B x, ⟨rfl, rfl⟩, hx⟩
      · rintro ⟨_, _, ⟨rfl, rfl⟩, hp⟩
        exact hp]
    exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun T =>
      ((hA S).inter (hB T)).prod (measurable_thinning_failure colour S T _)
  have hslice (x : P) : retentionLaw V q (Prod.mk x ⁻¹' fail) ≤
      bad.indicator (fun _ => (1 : ℝ≥0∞)) x + ENNReal.ofReal bound := by
    by_cases hx : x ∈ bad
    · rw [Set.indicator_of_mem hx]
      calc
        retentionLaw V q (Prod.mk x ⁻¹' fail) ≤ retentionLaw V q Set.univ :=
          measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ ≤ _ := le_self_add
    · rw [Set.indicator_of_notMem hx, zero_add]
      apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hbound).2
      apply colour_repletion_uniform colour (A x) (B x) q L hL _ (hTwo x)
      intro c
      exact le_of_not_gt fun hc => hx ⟨c, hc⟩
  have hμ : ν.prod (retentionLaw V q) fail ≤ ν bad + ENNReal.ofReal bound := by
    rw [Measure.prod_apply hfail]
    calc
      (∫⁻ x, retentionLaw V q (Prod.mk x ⁻¹' fail) ∂ν)
          ≤ ∫⁻ x, bad.indicator (fun _ => (1 : ℝ≥0∞)) x + ENNReal.ofReal bound ∂ν :=
        lintegral_mono hslice
      _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hbad]
        simp
  change (ν.prod (retentionLaw V q)).real fail ≤ ν.real bad + bound
  simpa [Measure.real, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hbound] using ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hμ

/-- The finite estimate for the (2n+1) vertex, (n)-colour host in the
paper. The second summand controls the failure introduced by independent thinning. -/
theorem mps_repletion_error {P : Type*} [MeasurableSpace P]
    (ν : Measure P) [IsProbabilityMeasure ν] (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 0 ≤ p)
    (q : Set.Icc (0 : ℝ) 1)
    (colour : Fin (2 * n + 1) → Fin (2 * n + 1) → Fin n)
    (A B : P → Finset (Fin (2 * n + 1)))
    (hA : ∀ S, MeasurableSet {x | A x = S}) (hB : ∀ S, MeasurableSet {x | B x = S})
    (hDisjoint : ∀ x, Disjoint (A x) (B x))
    (hColour : ∀ b c, (by classical exact
      (Finset.univ.filter fun a => a ≠ b ∧ colour a b = c).card ≤ 2)) :
    (ν.prod (retentionLaw (Fin (2 * n + 1)) q)).real {x | ∃ c,
      (colourCount colour (A x.1) (retainedVertices (B x.1) x.2) c : ℝ) < (q : ℝ) * (p * n) / 2} ≤
      ν.real {x | ∃ c, (colourCount colour (A x) (B x) c : ℝ) < p * n} +
        n * Real.exp (-((q : ℝ) * p) ^ 2 * n / 24) := by
  classical
  have hTwo (x : P) (c : Fin n) (b : Fin (2 * n + 1)) (hb : b ∈ B x) :
      colourDegree colour (A x) c b ≤ 2 := by
    unfold colourDegree
    refine (Finset.card_le_card ?_).trans (hColour b c)
    intro a ha
    simp only [Finset.mem_filter] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hab => (Finset.disjoint_left.mp (hDisjoint x) ha.1) (hab ▸ hb : a ∈ B x), ha.2⟩
  have h := random_pair_repletion_after_thinning ν colour A B q (p * n)
    (mul_nonneg hp (Nat.cast_nonneg _)) hA hB hTwo
  simp only [Fintype.card_fin] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  apply Real.exp_le_exp.mpr
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hnR
  have hden : 2 * ((2 * n + 1 : ℕ) : ℝ) ≤ 6 * (n : ℝ) := by
    push_cast
    linarith
  calc
    _ ≤ -((q : ℝ) * (p * n) / 2) ^ 2 / (6 * (n : ℝ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left (inv_anti₀ (by positivity) hden)
        (neg_nonpos.mpr (sq_nonneg _))
    _ = _ := by field_simp [hn0.ne']; ring

/-- Polynomially growing negative exponents suffice for the error term in
the finite repletion estimate to vanish. -/
theorem repletion_error_tendsto_zero (p q : ℕ → ℝ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hlarge : ∀ᶠ n : ℕ in atTop, b * (n : ℝ) ^ r ≤ (q n * p n) ^ 2 * n / 24) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(q n * p n) ^ 2 * n / 24)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have heta : r * (r⁻¹ : ℝ) = 1 := mul_inv_cancel₀ hr.ne'
  have hupper : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-b * (n : ℝ) ^ r)) atTop (𝓝 0) := by
    simpa [Function.comp_def, ← Real.rpow_mul (Nat.cast_nonneg _), heta] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r⁻¹ b hb).comp hpow
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hupper
  filter_upwards [hlarge] with n hn
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith

/-- The product reservoir gives each subset exactly its independent
vertex-retention weight. -/
theorem retainedVertices_probability [Fintype V] [DecidableEq V]
    (q : Set.Icc (0 : ℝ) 1) {S B : Finset V} (hS : S ⊆ B) :
    (retentionLaw V q).real {ω | retainedVertices B ω = S} =
      (q : ℝ) ^ S.card * (1 - (q : ℝ)) ^ (B.card - S.card) := by
  classical
  let side (v : V) : Set ℝ := if v ∈ S then {1} else {1}ᶜ
  have hEvent : {ω | retainedVertices B ω = S} = (B : Set V).pi side := by
    ext ω
    constructor
    · intro h v hv
      change retainedVertices B ω = S at h
      change v ∈ B at hv
      have hBit : ω v = 1 ↔ v ∈ S := by
        rw [← h]
        simp [retainedVertices, hv]
      by_cases hmem : v ∈ S
      · simpa [side, hmem] using hBit.mpr hmem
      · simpa [side, hmem] using (not_congr hBit).mpr hmem
    · intro h
      change retainedVertices B ω = S
      ext v
      by_cases hB : v ∈ B
      · have hv := h v hB
        by_cases hmem : v ∈ S
        · have hω : ω v = 1 := by simpa [side, hmem] using hv
          simp [retainedVertices, hB, hmem, hω]
        · have hω : ω v ≠ 1 := by simpa [side, hmem] using hv
          simp [retainedVertices, hB, hmem, hω]
      · have hmem : v ∉ S := fun hv => hB (hS hv)
        simp [retainedVertices, hB, hmem]
  rw [hEvent]
  unfold retentionLaw Measure.real
  rw [Measure.pi_pi_finset, ENNReal.toReal_prod]
  have hSide (v : V) : (bernoulliMeasure (1 : ℝ) 0 q).real (side v) =
      if v ∈ S then (q : ℝ) else (1 - (q : ℝ)) := by
    by_cases hv : v ∈ S
    · simp only [side, hv, if_true]
      apply bernoulliMeasure_real_apply_of_mem_of_notMem
      · exact measurableSet_singleton _
      · simp
      · norm_num
    · simp only [side, hv, if_false]
      apply bernoulliMeasure_real_apply_of_notMem_of_mem
      · exact (measurableSet_singleton _).compl
      · simp
      · norm_num
  change (∏ v ∈ B, (bernoulliMeasure (1 : ℝ) 0 q).real (side v)) = _
  simp_rw [hSide]
  rw [Finset.prod_ite]
  have hp : B.filter (fun v => v ∈ S) = S := Finset.ext fun v => by
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hv => ⟨hS hv, hv⟩⟩
  have hn : B.filter (fun v => v ∉ S) = B \ S := Finset.ext fun _ => by
    simp only [Finset.mem_filter, Finset.mem_sdiff]
  rw [hp, hn, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hS]

/-- For polynomially small (p) and (q), the extra failure probability
vanishes whenever the sum of the two exponents is less than one half. -/
theorem mps_polynomial_rate (p q : ℕ → ℝ) (dp dq : ℝ) (hRate : dp + dq < 1 / 2)
    (hp : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-dp) ≤ p n)
    (hq : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-dq) ≤ q n) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(q n * p n) ^ 2 * n / 24)) atTop (𝓝 0) := by
  refine repletion_error_tendsto_zero p q (b := 1 / 24) (r := 1 - 2 * (dp + dq))
    (by norm_num) (by linarith) ?_
  filter_upwards [hp, hq, eventually_ge_atTop (1 : ℕ)] with n hp hq hn
  have hN : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans_le hn
  have hqp : (n : ℝ)^(-dq) * (n : ℝ)^(-dp) ≤ q n * p n :=
    mul_le_mul hq hp (Real.rpow_nonneg hN.le _) ((Real.rpow_nonneg hN.le _).trans hq)
  have hconv :
      (((n : ℝ)^(-dq) * (n : ℝ)^(-dp))^2) * n = (n : ℝ)^(1 - 2 * (dp + dq)) := by
    rw [← Real.rpow_add hN, ← Real.rpow_mul_natCast hN.le]
    calc
      _ = (n : ℝ)^((-dq + -dp) * (2 : ℝ)) * (n : ℝ)^(1 : ℝ) := by
        norm_num only [Nat.cast_ofNat, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
  have hm := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hqp 2) hN.le
  rw [hconv] at hm
  linarith

#print axioms weighted_retention_lower_tail
#print axioms simultaneous_weighted_retention_lower_tail
#print axioms colour_repletion_after_thinning
#print axioms colourCount_eq_crossing_card
#print axioms random_pair_repletion_after_thinning
#print axioms mps_repletion_error
#print axioms repletion_error_tendsto_zero

#print axioms retainedVertices_probability
#print axioms mps_polynomial_rate

end KnownAnalysis.RingelRepletion
