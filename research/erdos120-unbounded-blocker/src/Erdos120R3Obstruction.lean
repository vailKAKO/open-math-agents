import OMAReductions.R_Erdos120_erdos_120_R3

/-!
# A sparse unbounded pattern defeats the Erdős 120 R3 blocker

This checks the exact H2 of the reduction merged in PR #114673. The original
statement admits the unit interval for the same pattern.
-/

namespace Erdos120R3Obstruction

open MeasureTheory Set
open scoped ENNReal

private def point (n : ℕ) : ℝ := 4 * 2 ^ n

/-- The fixed pattern used in the counterexample. -/
def pattern : Set ℝ := range point

private theorem point_pos (n : ℕ) : 0 < point n := by
  unfold point
  positivity

theorem pattern_infinite : pattern.Infinite :=
  infinite_range_of_injective (fun n k same =>
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
      (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) same))

private theorem inverse_point (n : ℕ) :
    ENNReal.ofReal |(point n)⁻¹| = (4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := by
  rw [abs_of_pos (inv_pos.mpr (point_pos n))]
  unfold point
  rw [mul_inv, ← inv_pow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- At a fixed set of holes, the total bad slope measure is at most half
the measure of the holes. No measurability assumption on the holes is needed. -/
theorem bad_slopes_volume_le (U : Set ℝ) :
    volume {a : ℝ | ∃ x ∈ pattern, a * x ∈ U} ≤ (2 : ℝ≥0∞)⁻¹ * volume U := by
  have hunion :
      {a : ℝ | ∃ x ∈ pattern, a * x ∈ U} = ⋃ n : ℕ, (· * point n) ⁻¹' U := by
    ext a
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, h⟩
      exact mem_iUnion.mpr ⟨n, h⟩
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact ⟨point n, mem_range_self n, hn⟩
  have hsum : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n) = 2 := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  rw [hunion]
  calc
    _ ≤ ∑' n : ℕ, volume ((· * point n) ⁻¹' U) := measure_iUnion_le _
    _ = (4 : ℝ≥0∞)⁻¹ * 2 * volume U := by
      simp only [Real.volume_preimage_mul_right (point_pos _).ne', inverse_point,
        ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hsum]
    _ = _ := by
      congr 1
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (by norm_num) (by norm_num), mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- A slope in the native stage-two interval misses every point of the pattern. -/
theorem exists_missed_dilation (U : Set ℝ) (hU : volume U < 2) :
    ∃ a ∈ Icc (1 : ℝ) 2, ∀ x ∈ pattern, a * x ∉ U := by
  let bad : Set ℝ := {a | ∃ x ∈ pattern, a * x ∈ U}
  have hbad : volume bad < volume (Icc (1 : ℝ) 2) := by
    calc
      volume bad ≤ (2 : ℝ≥0∞)⁻¹ * volume U := bad_slopes_volume_le U
      _ < (2 : ℝ≥0∞)⁻¹ * 2 := ENNReal.mul_lt_mul_right (by simp) (by simp) hU
      _ = volume (Icc (1 : ℝ) 2) := by
        rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
        norm_num [Real.volume_Icc]
  obtain ⟨a, ha, hn⟩ := not_subset.mp (fun h => hbad.not_ge (measure_mono h))
  exact ⟨a, ha, fun x hx h => hn ⟨x, hx, h⟩⟩

/-- This is the negation of the imported registered H2. -/
theorem not_registered_H2 : ¬ OMA.R_Erdos120_erdos_120_R3.H2 := by
  intro blockers
  obtain ⟨U, _, hsum, hit⟩ := blockers pattern pattern_infinite
  have hle : volume (U 2) ≤ ∑' m, volume (U m) := ENNReal.le_tsum 2
  have hU : volume (U 2) < 2 := (hle.trans_lt hsum).trans (by norm_num)
  obtain ⟨a, ha, hmiss⟩ := exists_missed_dilation (U 2) hU
  obtain ⟨F, hF, covers⟩ := hit 2
  have hap : 0 ≤ a := zero_le_one.trans ha.1
  obtain ⟨x, hx, hhit⟩ := covers a 0 (by
    simp only [Nat.cast_ofNat, abs_of_nonneg hap]
    linarith [ha.1]) (by simpa [abs_of_nonneg hap] using ha.2) (by norm_num)
  exact hmiss x (hF hx) (by simpa only [add_zero] using hhit)

/-- The parent notes observe that an unbounded pattern is avoided by `[0,1]`.
An affine inverse of that interval is still bounded for either sign of the slope. -/
theorem original_of_unbounded {A : Set ℝ} (hA : ¬ Bornology.IsBounded A) :
    Erdos120.Erdos120For A := by
  refine ⟨Icc 0 1, measurableSet_Icc, by norm_num [Real.volume_Icc], ?_⟩
  intro a b ha hsub
  let back : ℝ → ℝ := fun y => (y - b) / a
  have hcompact : IsCompact (back '' Icc 0 1) := isCompact_Icc.image (by fun_prop)
  apply hA (hcompact.isBounded.subset ?_)
  intro x hx
  refine ⟨a * x + b, hsub ⟨x, hx, rfl⟩, ?_⟩
  dsimp only [back]
  apply (div_eq_iff ha).2
  ring

theorem pattern_unbounded : ¬ Bornology.IsBounded pattern := by
  intro h
  obtain ⟨R, hR⟩ := h.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hpow : (n : ℝ) < 2 ^ n := by exact_mod_cast n.lt_two_pow_self
  have hpoint : point n ≤ R := by
    simpa only [Real.norm_eq_abs, abs_of_pos (point_pos n)] using hR _ (mem_range_self n)
  unfold point at hpoint
  linarith

/-- The fixed input which defeats H2 satisfies the actual original conclusion. -/
theorem original_at_pattern : Erdos120.Erdos120For pattern :=
  original_of_unbounded pattern_unbounded

/-- The literal parameter guards are compact. A pointwise blocker by an open
set therefore admits one finite set of probes for the whole stage. -/
theorem finite_stage_of_pointwise {A U : Set ℝ} (m : ℕ) (hOpen : IsOpen U)
    (hit : ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m →
      ∃ x ∈ A, a * x + b ∈ U) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧ ∀ a b : ℝ,
      1 ≤ m * |a| → |a| ≤ m → |b| ≤ m → ∃ x ∈ F, a * x + b ∈ U := by
  let P : Set (ℝ × ℝ) := {p | 1 ≤ m * |p.1| ∧ |p.1| ≤ m ∧ |p.2| ≤ m}
  have hclosed : IsClosed P := by
    exact (isClosed_le continuous_const (continuous_const.mul continuous_fst.abs)).inter
      ((isClosed_le continuous_fst.abs continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))
  have hbox : IsCompact (Icc (-(m : ℝ)) m ×ˢ Icc (-(m : ℝ)) m) :=
    isCompact_Icc.prod isCompact_Icc
  have hP : IsCompact P := hbox.of_isClosed_subset hclosed
    (fun _ h => ⟨abs_le.mp h.2.1, abs_le.mp h.2.2⟩)
  let cover (x : A) : Set (ℝ × ℝ) := (fun p => p.1 * (x : ℝ) + p.2) ⁻¹' U
  have openCover (x : A) : IsOpen (cover x) :=
    hOpen.preimage ((continuous_fst.mul continuous_const).add continuous_snd)
  have covers : P ⊆ ⋃ x, cover x := by
    intro p hp
    obtain ⟨x, hx, h⟩ := hit p.1 p.2 hp.1 hp.2.1 hp.2.2
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, h⟩
  obtain ⟨S, hS⟩ := hP.elim_finite_subcover cover openCover covers
  let embed : A ↪ ℝ := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨S.map embed, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  · intro a b ha hb hc
    have hp : (a, b) ∈ P := ⟨ha, hb, hc⟩
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.mp (hS hp)
    exact ⟨(x : ℝ), Finset.mem_map.mpr ⟨x, hx, rfl⟩, h⟩

/-- The proposed repair of H2 adds boundedness to the patterns that require
small open holes. The order of all witness choices matches the merged H2. -/
def BoundedBlockers : Prop :=
  ∀ A : Set ℝ, A.Infinite → Bornology.IsBounded A →
    ∃ U : ℕ → Set ℝ, (∀ m, IsOpen (U m)) ∧
      (∑' m, volume (U m)) < 1 ∧ ∀ m : ℕ, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ A ∧
        ∀ a b : ℝ, 1 ≤ m * |a| → |a| ≤ m → |b| ≤ m →
          ∃ x ∈ F, a * x + b ∈ U m

/-- Bounded blockers suffice for the actual original problem. The unbounded
branch uses the unit interval, and the bounded branch uses the compact-stage
argument of the registered reduction. -/
theorem original_of_bounded_blockers (blockers : BoundedBlockers) :
    type_of% @Erdos120.erdos_120 := by
  intro A hA
  by_cases hb : Bornology.IsBounded A
  · obtain ⟨U, hopen, hsum, hit⟩ := blockers A hA hb
    let I : Set ℝ := Icc 0 1
    let holes : Set ℝ := ⋃ m, U m
    have hholes : MeasurableSet holes := MeasurableSet.iUnion fun m => (hopen m).measurableSet
    have hvol : volume holes < 1 := (measure_iUnion_le U).trans_lt hsum
    have hI : volume I = 1 := by norm_num [I, Real.volume_Icc]
    have hpositive : 0 < volume (I \ holes) := by
      apply pos_iff_ne_zero.mpr
      intro hzero
      have hsplit := measure_sdiff_add_inter (μ := volume) I hholes
      rw [hzero, zero_add, hI] at hsplit
      exact hvol.not_ge (hsplit.symm.trans_le (measure_mono inter_subset_right))
    refine ⟨I \ holes, measurableSet_Icc.diff hholes, hpositive, ?_⟩
    intro a b ha hsub
    obtain ⟨m, hm⟩ := exists_nat_ge (max (max |a| |b|) (1 / |a|))
    have hab := (le_max_left _ _).trans hm
    have hscale := (div_le_iff₀ (abs_pos.mpr ha)).mp ((le_max_right _ _).trans hm)
    obtain ⟨F, hF, covers⟩ := hit m
    obtain ⟨x, hx, hU⟩ := covers a b hscale ((le_max_left _ _).trans hab)
      ((le_max_right _ _).trans hab)
    exact (hsub ⟨x, hF hx, rfl⟩).2 (mem_iUnion.mpr ⟨m, hU⟩)
  · exact original_of_unbounded hb

end Erdos120R3Obstruction
