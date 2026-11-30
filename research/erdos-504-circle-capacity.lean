import Mathlib

/-! A lower-bound computation for Sendov’s generalized configurations in which
the projective gap lists at the centers are obtained by merging successive arcs
of one cyclic list. The generalized-direction sector count uses Sendov’s Lemmas
3.3 and 3.7 and the checked SendovSectors code in this worker's cone auxiliary. -/

namespace SendovSectors

open Real

/-- A nonzero vector with a given lift of its direction angle. -/
def HasArg (z : ℂ) (φ : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

/-- A nonzero vector whose ray has an angular representative in `[a, a + θ)`. -/
def InSector (a θ : ℝ) (z : ℂ) : Prop :=
  ∃ φ ∈ Set.Ico a (a + θ), HasArg z φ

theorem InSector.ne_zero {a θ : ℝ} {z : ℂ} (hz : InSector a θ z) : z ≠ 0 := by
  obtain ⟨φ, _, r, hr, rfl⟩ := hz
  exact mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)

/-- The angle between one ray and the reverse of another ray in the same sector is
strictly greater than the supplement of the sector width. -/
theorem angle_neg_right_gt_of_inSector {a θ : ℝ} (hθ : θ ≤ π) {x y : ℂ}
    (hx : InSector a θ x) (hy : InSector a θ y) :
    π - θ < InnerProductGeometry.angle x (-y) := by
  obtain ⟨φ, ⟨hφ₁, hφ₂⟩, r, hr, hx⟩ := hx
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, s, hs, hy⟩ := hy
  have hdiff : |φ - ψ| < θ := abs_lt.mpr
    ⟨by linarith only [hφ₁, hψ₂], by linarith only [hψ₁, hφ₂]⟩
  have hrep : φ - ψ ∈ Set.Ioc (-π) (-π + 2 * π) := by
    obtain ⟨hl, hr'⟩ := abs_lt.mp hdiff
    exact ⟨by linarith, by linarith⟩
  have hx' : x = r • Complex.exp ((φ : ℂ) * Complex.I) := hx.trans Complex.real_smul.symm
  have hy' : y = s • Complex.exp ((ψ : ℂ) * Complex.I) := hy.trans Complex.real_smul.symm
  rw [InnerProductGeometry.angle_neg_right, hx', hy',
    InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs, Complex.angle_exp_exp,
    (toIocMod_eq_self Real.two_pi_pos).mpr hrep]
  linarith

/-- The direction map lists the vectors from the pivot to the other points. -/
def AnglesAtMost {α : Type*} (S : Finset α) (d : α → α → ℂ) (γ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ p ∈ S, ∀ y ∈ S, x ≠ p → y ≠ p → x ≠ y →
    InnerProductGeometry.angle (d p x) (d p y) ≤ γ

/-- A pivot cannot have an incoming and an outgoing vector in the same oriented sector. -/
theorem sector_clash {α : Type*} {S : Finset α} {d : α → α → ℂ} {a θ : ℝ}
    (hθ : θ ≤ π) (hanti : ∀ x y, d y x = -d x y) (hangle : AnglesAtMost S d (π - θ))
    {x p y : α} (hx : x ∈ S) (hp : p ∈ S) (hy : y ∈ S)
    (hout : InSector a θ (d p x)) (hin : InSector a θ (d y p)) : False := by
  have hdiag (v : α) : d v v = 0 := CharZero.eq_neg_self_iff.mp (hanti v v)
  have hxp : x ≠ p := fun h => hout.ne_zero (by rw [h, hdiag])
  have hyp : y ≠ p := fun h => hin.ne_zero (by rw [h, hdiag])
  have hbound : InnerProductGeometry.angle (d p x) (d p y) ≤ π - θ := by
    by_cases hxy : x = y
    · subst y
      rw [InnerProductGeometry.angle_self hout.ne_zero]
      exact sub_nonneg.mpr hθ
    · exact hangle x hx p hp y hy hxp hyp hxy
  have hlarge := angle_neg_right_gt_of_inSector hθ hout hin
  rw [← hanti y p] at hlarge
  exact (not_lt_of_ge hbound) hlarge

/-- The sectors in which at least one vector from a given pivot is outgoing. -/
def outgoingSectors {α ι : Type*} (S : Finset α) (d : α → α → ℂ)
    (base : ι → ℝ) (θ : ℝ) (p : α) : Set ι :=
  {i | ∃ x ∈ S, InSector (base i) θ (d p x)}

/-- A covered directed edge separates its two endpoints by an outgoing-sector coordinate. -/
theorem sector_separates {α ι : Type*} {S : Finset α} {d : α → α → ℂ} {base : ι → ℝ}
    {θ : ℝ} (hθ : θ ≤ π) (hanti : ∀ x y, d y x = -d x y)
    (hangle : AnglesAtMost S d (π - θ)) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    {i : ι} (hxy : InSector (base i) θ (d x y)) :
    i ∈ outgoingSectors S d base θ x ∧ i ∉ outgoingSectors S d base θ y := by
  refine ⟨⟨y, hy, hxy⟩, ?_⟩
  rintro ⟨z, hz, hyz⟩
  exact sector_clash hθ hanti hangle hz hy hx hyz hxy

/-- Outgoing-sector sets separate the vertices when the double sectors cover all edges. -/
theorem outgoingSectors_injOn {α ι : Type*} {S : Finset α} {d : α → α → ℂ}
    {base : ι → ℝ} {θ : ℝ} (hθ : θ ≤ π) (hanti : ∀ x y, d y x = -d x y)
    (hangle : AnglesAtMost S d (π - θ))
    (hcover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ i, InSector (base i) θ (d x y) ∨ InSector (base i) θ (d y x)) :
    Set.InjOn (outgoingSectors S d base θ) (↑S : Set α) := by
  intro x hx y hy heq
  by_contra hxy
  obtain ⟨i, h | h⟩ := hcover x hx y hy hxy
  · obtain ⟨h₁, h₂⟩ := sector_separates hθ hanti hangle hx hy h
    exact h₂ (heq ▸ h₁)
  · obtain ⟨h₁, h₂⟩ := sector_separates hθ hanti hangle hy hx h
    exact h₂ (heq.symm ▸ h₁)

/-- Sendov's Lemma 3.3 for antisymmetric direction vectors. The double sectors may overlap. -/
theorem card_le_two_pow_of_cover {α ι : Type*} [Fintype ι] {S : Finset α}
    {d : α → α → ℂ} {base : ι → ℝ} {θ : ℝ} (hθ : θ ≤ π)
    (hanti : ∀ x y, d y x = -d x y) (hangle : AnglesAtMost S d (π - θ))
    (hcover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ i, InSector (base i) θ (d x y) ∨ InSector (base i) θ (d y x)) :
    S.card ≤ 2 ^ Fintype.card ι := by
  classical
  calc
    S.card = (S.image (outgoingSectors S d base θ)).card :=
      (Finset.card_image_of_injOn (outgoingSectors_injOn hθ hanti hangle hcover)).symm
    _ ≤ Fintype.card (Set ι) := Finset.card_le_univ _
    _ = 2 ^ Fintype.card ι := Fintype.card_set

/-- The double-sector bound for usual Euclidean chords and a family of `k` sectors. -/
theorem card_le_two_pow_of_chord_cover {S : Finset ℂ} {k : ℕ} {base : Fin k → ℝ}
    {θ : ℝ} (hθ : θ ≤ π)
    (hangle : ∀ x ∈ S, ∀ p ∈ S, ∀ y ∈ S, x ≠ p → y ≠ p → x ≠ y →
      EuclideanGeometry.angle x p y ≤ π - θ)
    (hcover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ i, InSector (base i) θ (y - x) ∨ InSector (base i) θ (x - y)) :
    S.card ≤ 2 ^ k := by
  have hangle' : AnglesAtMost S (fun x y => y - x) (π - θ) := hangle
  simpa using card_le_two_pow_of_cover hθ (fun x y => (neg_sub y x).symm) hangle' hcover

/-- The part of an angular gap at least `θ` from both ends admits a cover by the number
of sectors appearing in Sendov's Lemma 3.7. -/
theorem exists_sector_index_of_mem_gap {a b φ θ : ℝ} (hθ : 0 < θ)
    (hφ : φ ∈ Set.Icc (a + θ) (b - θ)) :
    ∃ j : Fin (⌊(b - a) / θ⌋₊ - 1),
      φ ∈ Set.Ico (a + ((j.val : ℝ) + 1) * θ) (a + ((j.val : ℝ) + 1) * θ + θ) := by
  obtain ⟨hleft, hright⟩ := hφ
  let u := (φ - a) / θ
  let v := (b - a) / θ
  have hu : 1 ≤ u := (le_div_iff₀ hθ).mpr (by linarith)
  have huv : u + 1 ≤ v := by
    have hshift : u + 1 = (φ - a + θ) / θ := by
      dsimp only [u]
      field_simp
    rw [hshift]
    exact div_le_div_of_nonneg_right (by linarith) hθ.le
  have hj : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using hu)
  have hfloor : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (zero_le_one.trans hu)
  have hjv : ⌊u⌋₊ + 1 ≤ ⌊v⌋₊ := Nat.le_floor (by
    push_cast
    exact (add_le_add hfloor le_rfl).trans huv)
  refine ⟨⟨⌊u⌋₊ - 1, by change ⌊u⌋₊ - 1 < ⌊v⌋₊ - 1; omega⟩, ?_⟩
  have hindex : ((⌊u⌋₊ - 1 : ℕ) : ℝ) + 1 = (⌊u⌋₊ : ℝ) := by
    exact_mod_cast (show ⌊u⌋₊ - 1 + 1 = ⌊u⌋₊ by omega)
  change φ ∈ Set.Ico (a + (((⌊u⌋₊ - 1 : ℕ) : ℝ) + 1) * θ)
    (a + (((⌊u⌋₊ - 1 : ℕ) : ℝ) + 1) * θ + θ)
  rw [hindex]
  have hfloor' := Nat.lt_floor_add_one u
  dsimp only [u] at hfloor hfloor'
  rw [le_div_iff₀ hθ] at hfloor
  rw [div_lt_iff₀ hθ] at hfloor'
  exact ⟨by linarith, by linarith⟩

/-- The counting step of Sendov's Lemma 3.7. Each internal chord admits an orientation in a
gap between external lines, with angular clearance at least `θ` from both endpoints. -/
theorem card_le_two_pow_of_gap_cover {α ι : Type*} [Fintype ι] {S : Finset α}
    {d : α → α → ℂ} {a b : ι → ℝ} {θ : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ π)
    (hanti : ∀ x y, d y x = -d x y) (hangle : AnglesAtMost S d (π - θ))
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i, ∃ φ ∈ Set.Icc (a i + θ) (b i - θ),
      HasArg (d x y) φ ∨ HasArg (d y x) φ) :
    S.card ≤ 2 ^ (∑ i, (⌊(b i - a i) / θ⌋₊ - 1)) := by
  let base (j : Σ i : ι, Fin (⌊(b i - a i) / θ⌋₊ - 1)) :=
    a j.1 + ((j.2.val : ℝ) + 1) * θ
  have hcover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ j, InSector (base j) θ (d x y) ∨ InSector (base j) θ (d y x) := by
    intro x hx y hy hxy
    obtain ⟨i, φ, hφ, h⟩ := hgap x hx y hy hxy
    obtain ⟨j, hj⟩ := exists_sector_index_of_mem_gap hθ hφ
    exact ⟨⟨i, j⟩, h.imp (fun hl => ⟨φ, hj, hl⟩) (fun hr => ⟨φ, hj, hr⟩)⟩
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    card_le_two_pow_of_cover hθπ hanti hangle hcover

end SendovSectors

namespace SendovCyclic

open Finset

noncomputable def slots (x : ℝ) : ℕ := ⌊x⌋₊ - 1

private noncomputable def residual (x : ℝ) : ℝ := x - slots x

/-- In a projective gap list, deleting the direction of one center joins
two adjacent gaps. -/
noncomputable def mergedExponent {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (g : ι → ℝ) (i : ι) : ℕ :=
  ((∑ j, slots (g j)) - (slots (g i) + slots (g (σ i)))) + slots (g i + g (σ i))

private theorem residual_range {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ residual x ∧ residual x < 2 ∧ (0 < slots x → 1 ≤ residual x) := by
  have hl := Nat.floor_le hx
  have hu := Nat.lt_floor_add_one x
  unfold residual slots
  generalize ⌊x⌋₊ = m at *
  cases m with
  | zero => simp_all
            linarith
  | succ m =>
    simp only [Nat.succ_sub_one, Nat.cast_succ] at *
    constructor
    · linarith
    constructor <;> intros <;> linarith

private theorem pair_residual {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x + y) :
    1 ≤ residual x + residual y := by
  have X := residual_range hx
  have Y := residual_range hy
  by_cases h : 0 < slots x
  · linarith [X.2.2 h, Y.1]
  by_cases h' : 0 < slots y
  · linarith [Y.2.2 h', X.1]
  simpa [residual, Nat.eq_zero_of_not_pos h, Nat.eq_zero_of_not_pos h'] using hxy

private theorem slots_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 1 ≤ x + y) :
    slots (x + y) = slots x + slots y + slots (residual x + residual y) := by
  have h1 := pair_residual hx hy hxy
  have hfl : 1 ≤ ⌊residual x + residual y⌋₊ := Nat.le_floor (by simpa using h1)
  have e : x + y = (residual x + residual y) + ((slots x + slots y : ℕ) : ℝ) := by
    simp only [residual, Nat.cast_add]
    ring
  change ⌊x + y⌋₊ - 1 = slots x + slots y + (⌊residual x + residual y⌋₊ - 1)
  rw [e, Nat.floor_add_natCast (by linarith : 0 ≤ residual x + residual y)]
  change (⌊residual x + residual y⌋₊ + (slots x + slots y)) - 1 =
    slots x + slots y + (⌊residual x + residual y⌋₊ - 1)
  omega

private theorem pair_le_sum {ι : Type*} [Fintype ι] {α : Type*} [AddCommMonoid α]
    [LinearOrder α] [IsOrderedAddMonoid α] (a : ι → α) (ha : ∀ i, 0 ≤ a i) {i j : ι}
    (hij : i ≠ j) : a i + a j ≤ ∑ v, a v := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := univ)
    (Finset.subset_univ _) (fun k _ _ => ha k)
  simpa [hij] using h

private theorem total_residual_ge_two {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (hs : 3 ≤ Fintype.card ι) (hn : ∀ i, σ i ≠ i) (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hpair : ∀ i, 1 ≤ g i + g (σ i)) (ht : 2 ≤ ∑ j, g j) :
    2 ≤ ∑ j, residual (g j) := by
  classical
  by_cases zero : ∀ i, slots (g i) = 0
  · simpa [residual, zero] using ht
  push Not at zero
  obtain ⟨i, hip⟩ := zero
  have hole : ¬ (univ : Finset ι) ⊆ {i, σ.symm i} := by
    intro h
    have := (Finset.card_le_card h).trans (Finset.card_le_two (a := i) (b := σ.symm i))
    simp only [Finset.card_univ] at this
    omega
  obtain ⟨j, _, hj⟩ := Finset.not_subset.mp hole
  have hji : j ≠ i := fun e => hj (by simp [e])
  have hsi : σ j ≠ i := fun e => hj (by simp [← e])
  have hjs : j ≠ σ j := (hn j).symm
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {i,j,σ j}) (t := univ)
    (Finset.subset_univ _) (f := fun v => residual (g v)) (fun k _ _ => (residual_range (hg k)).1)
  simp [hji.symm, hsi.symm, hjs] at h
  linarith [(residual_range (hg i)).2.2 (Nat.pos_of_ne_zero hip),
    pair_residual (hg j) (hg (σ j)) (hpair j)]

private theorem residual_weights {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (fix : ∀ i, σ i ≠ i) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i < 2)
    (hp : ∀ i, 1 ≤ r i + r (σ i)) {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : δ < 1)
    (ht : ∑ i, r i = (k : ℝ) + δ) :
    ∑ i, 2 ^ slots (r i + r (σ i)) ≤ if δ < 1/2 then 2^k else 2^k + 2^(k-2) := by
  let a (i : ι) := ⌊r i + r (σ i)⌋₊
  let w (i : ι) : ℕ := 2 ^ slots (r i + r (σ i))
  have hfloor (i : ι) : 1 ≤ a i ∧ a i < 4 := by
    constructor
    · exact Nat.le_floor (by simpa using hp i)
    · exact (Nat.floor_lt (by linarith [hp i] : 0 ≤ r i + r (σ i))).mpr (by
        norm_num; linarith [hu i, hu (σ i)])
  have hPerm : ∑ i, r (σ i) = ∑ i, r i := Equiv.sum_comp σ r
  have hsum : ((∑ i, a i : ℕ) : ℝ) ≤ 2 * (k + δ) := by
    push_cast
    calc
      _ ≤ ∑ i, (r i + r (σ i)) := Finset.sum_le_sum (fun i _ => Nat.floor_le (by linarith [hp i]))
      _ = _ := by rw [Finset.sum_add_distrib, hPerm, ht]; ring
  have h_even (h : δ < 1/2) : ∑ i, a i ≤ 2*k := by
    have hlt : (∑ i, a i : ℕ) < 2*k+1 := by
      exact_mod_cast (show ((∑ i, a i : ℕ) : ℝ) < 2 * k + 1 by linarith)
    omega
  have h_odd : ∑ i, a i ≤ 2*k+1 := by
    have hlt : (∑ i, a i : ℕ) < 2*k+2 := by
      exact_mod_cast (show ((∑ i, a i : ℕ) : ℝ) < 2 * k + 2 by linarith)
    omega
  change (∑ i, w i) ≤ _
  by_cases small : k = 2
  · subst k
    have hsmall (i : ι) : a i < 3 := by
      apply (Nat.floor_lt (by linarith [hp i] : 0 ≤ r i + r (σ i))).mpr
      have hb := pair_le_sum r hr (fix i).symm
      rw [ht] at hb
      norm_num at hb ⊢
      linarith
    have hw : ∑ i, w i ≤ ∑ i, a i := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (hfloor i).1
      have hj := hsmall i
      change 2^(a i - 1) ≤ a i
      interval_cases h : a i <;> decide
    split_ifs with h
    · exact hw.trans (h_even h)
    · exact hw.trans h_odd
  · have weighted : 3 * ∑ i, w i ≤ 4 * ∑ i, a i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hl,hu'⟩ := hfloor i
      change 3 * 2^(a i - 1) ≤ 4 * a i
      interval_cases h : a i <;> decide
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hpow : m < 2^m := Nat.lt_two_pow_self
    have he : m + 3 - 2 = m + 1 := by omega
    split_ifs with h
    · have := h_even h
      simp only [pow_add, Nat.reducePow]
      omega
    · rw [he]
      simp only [pow_add, Nat.reducePow]
      omega

/-- Both Sendov plateau estimates for cyclic gap data of any cardinality. Each
center removes one boundary, thereby joining two adjacent gaps. -/
theorem cyclic_gap_capacity {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (hs : 3 ≤ Fintype.card ι) (fix : ∀ i, σ i ≠ i) (g : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hpair : ∀ i, 1 ≤ g i + g (σ i))
    {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (ht : ∑ i, g i = (n : ℝ) + δ) :
    ∑ i, 2 ^ mergedExponent σ g i ≤ if δ < 1/2 then 2^n else 2^n + 2^(n-2) := by
  classical
  let H := ∑ i, slots (g i)
  let R := ∑ i, residual (g i)
  have hR : R = (n : ℝ) + δ - H := by
    simp only [R, residual, Finset.sum_sub_distrib, ht, H, Nat.cast_sum]
  have hr2 := total_residual_ge_two σ hs fix g hg hpair (by rw [ht]; exact_mod_cast
    (show (2 : ℝ) ≤ n + δ by linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]))
  change 2 ≤ R at hr2
  have hnH : H+1 < n := by
    exact_mod_cast (show (H : ℝ) + 1 < n by linarith)
  let k := n - H
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hn' : H + k = n := by dsimp [k]; omega
  have he (i : ι) : mergedExponent σ g i = H + slots (residual (g i) + residual (g (σ i))) := by
    have hle := pair_le_sum (fun j => slots (g j)) (fun _ => Nat.zero_le _) (fix i).symm
    change slots (g i) + slots (g (σ i)) ≤ H at hle
    unfold mergedExponent
    rw [slots_add (hg i) (hg (σ i)) (hpair i)]
    change H - _ + _ = _
    omega
  have hsum : ∑ i, residual (g i) = (k : ℝ) + δ := by
    change R = _
    have : (H : ℝ) + (k : ℝ) = n := by exact_mod_cast hn'
    linarith
  have bound := residual_weights σ fix (fun i => (residual_range (hg i)).1)
    (fun i => (residual_range (hg i)).2.1) (fun i => pair_residual (hg i) (hg (σ i)) (hpair i))
    hk hδ hsum
  simp_rw [he, pow_add]
  rw [← Finset.mul_sum]
  split_ifs at bound ⊢ with h
  · simpa [← pow_add, hn'] using Nat.mul_le_mul_left (2^H) bound
  · have eq : H + (k-2) = n-2 := by omega
    simpa [Nat.mul_add, ← pow_add, hn', eq] using Nat.mul_le_mul_left (2^H) bound


end SendovCyclic

namespace SendovCyclic

open Finset SendovSectors

/-- Gap lengths in units of the sector width after dropping the boundary
corresponding to the selected center. The zero gap has no sectors. -/
noncomputable def localGap {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι)
    (g : ι → ℝ) (i j : ι) : ℝ :=
  if j = i then g i + g (σ i) else if j = σ i then 0 else g j

theorem sum_slots_localGap {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (g : ι → ℝ) (i : ι) (h : σ i ≠ i) :
    ∑ j, slots (localGap σ g i j) = mergedExponent σ g i := by
  classical
  let U : Finset ι := (univ.erase i).erase (σ i)
  have hs (f : ι → ℕ) : (∑ j ∈ U, f j) + f (σ i) + f i = ∑ j, f j := by
    dsimp [U]
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩),
      Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have hU : ∑ j ∈ U, slots (localGap σ g i j) = ∑ j ∈ U, slots (g j) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨h₂,h₁⟩ := Finset.mem_erase.mp hj
    rw [localGap, if_neg (Finset.mem_erase.mp h₁).1, if_neg h₂]
  have orig := hs (fun j => slots (g j))
  have upd := hs (fun j => slots (localGap σ g i j))
  rw [hU] at upd
  rw [show localGap σ g i (σ i) = 0 by simp [localGap, h],
    show localGap σ g i i = g i + g (σ i) by simp [localGap],
    show slots 0 = 0 by norm_num [slots], Nat.add_zero] at upd
  unfold mergedExponent
  omega

/-- With the internal chords covered by the stated cyclic gaps, both bounds
follow for the total number of leaves, uniformly in the number of centers.
The angle bound on d is tested on each actual pair of internal rays. -/
theorem card_le_of_cyclic_gap_cover {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (group : α → ι) (σ : Equiv.Perm ι) (g : ι → ℝ)
    (base : ι → ι → ℝ) (d : α → α → ℂ) {θ δ : ℝ} {n : ℕ}
    (hs : 3 ≤ Fintype.card ι) (fix : ∀ i, σ i ≠ i)
    (hg : ∀ i, 0 ≤ g i) (hpair : ∀ i, 1 ≤ g i + g (σ i))
    (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (ht : ∑ i, g i = (n : ℝ) + δ)
    (hθ : 0 < θ) (hθπ : θ ≤ Real.pi) (hanti : ∀ x y, d y x = -d x y)
    (ha : AnglesAtMost S d (Real.pi - θ))
    (hgap : ∀ i, ∀ x ∈ S, group x = i → ∀ y ∈ S, group y = i → x ≠ y →
      ∃ j, ∃ φ ∈ Set.Icc (base i j + θ) (base i j + θ * localGap σ g i j - θ),
        HasArg (d x y) φ ∨ HasArg (d y x) φ) :
    S.card ≤ if δ < 1/2 then 2^n else 2^n + 2^(n-2) := by
  classical
  let F (i : ι) := S.filter (fun x => group x = i)
  have local_bound (i : ι) : (F i).card ≤ 2 ^ mergedExponent σ g i := by
    have angles : AnglesAtMost (F i) d (Real.pi - θ) := by
      intro p hp q hq r hr hqp hrp
      exact ha p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 r
        (Finset.mem_filter.mp hr).1 hqp hrp
    have h := card_le_two_pow_of_gap_cover hθ hθπ hanti angles
      (a := base i) (b := fun j => base i j + θ * localGap σ g i j) (fun x hx y hy hxy =>
        hgap i x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2 y
          (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2 hxy)
    have he (j : ι) : ((base i j + θ * localGap σ g i j) - base i j) / θ =
        localGap σ g i j := by field_simp; ring
    simp_rw [he] at h
    change (F i).card ≤ 2 ^ (∑ j, slots (localGap σ g i j)) at h
    rwa [sum_slots_localGap σ g i (fix i)] at h
  have he : S.card = ∑ i, (F i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [he]
  exact (Finset.sum_le_sum (fun i _ => local_bound i)).trans
    (cyclic_gap_capacity σ hs fix g hg hpair hn hδ0 hδ ht)

end SendovCyclic


namespace SendovSectors
open Real
theorem HasArg.neg_sub_pi {z : ℂ} {φ : ℝ} (h : HasArg z φ) : HasArg (-z) (φ - π) := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
  field_simp

/-- A line direction has an oriented polar representative in any half-open interval of length `π`. -/
theorem exists_hasArg_or_neg_mem_Ico {z : ℂ} (hz : z ≠ 0) (a : ℝ) :
    ∃ φ ∈ Set.Ico a (a + π), HasArg z φ ∨ HasArg (-z) φ := by
  let φ := toIcoMod two_pi_pos a z.arg
  have hφ : φ ∈ Set.Ico a (a + 2 * π) := toIcoMod_mem_Ico two_pi_pos a z.arg
  have hφpol : HasArg z φ := by
    refine ⟨‖z‖, norm_pos_iff.mpr hz, ?_⟩
    have hwrap : Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((z.arg : ℂ) * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(toIcoDiv two_pi_pos a z.arg), ?_⟩
      dsimp only [φ, toIcoMod]
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [hwrap, Complex.norm_mul_exp_arg_mul_I]
  by_cases h : φ < a + π
  · exact ⟨φ, ⟨hφ.1, h⟩, Or.inl hφpol⟩
  · exact ⟨φ - π, ⟨by linarith, by linarith [hφ.2]⟩, Or.inr hφpol.neg_sub_pi⟩

end SendovSectors

namespace SendovCyclic

open Real

/-- A point of the unit circle with parameter of period `π`. -/
noncomputable def w (a : ℝ) : ℂ := Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I)

private theorem exp_phase_add (a b : ℝ) :
    Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem w_add_pi (a : ℝ) : w (a + π) = w a := by
  have hphase : 2 * (a + π) = 2 * a + 2 * π := by ring
  have hcycle : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  simp only [w, hphase, exp_phase_add, hcycle, mul_one]

/-- For two points ordered along one turn, the forward chord has an explicit positive radius
and polar angle `a + b + π / 2`. -/
theorem chord_polar {a b : ℝ} (hab : a < b) (hba : b < a + π) :
    ∃ r : ℝ, 0 < r ∧ w b - w a = (r : ℂ) * Complex.exp (((a + b + π / 2 : ℝ) : ℂ) * Complex.I) := by
  have hs : 0 < sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) (by linarith)
  refine ⟨2 * sin (b - a), by positivity, ?_⟩
  have hd : Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(b - a) : ℝ) : ℂ) * Complex.I) =
        ((2 * sin (b - a) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_sin]
    norm_num
    ring
  have ha : 2 * a = (a + b) + -(b - a) := by ring
  have hb : 2 * b = (a + b) + (b - a) := by ring
  have hquarter : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  simp only [w]
  rw [hb, ha, exp_phase_add (a + b) (b - a), exp_phase_add (a + b) (-(b - a)), ← mul_sub, hd,
    exp_phase_add (a + b) (π / 2), hquarter]
  ring

theorem w_ne_of_lt_of_lt_add_pi {a b : ℝ} (hab : a < b) (hba : b < a + π) : w a ≠ w b := by
  obtain ⟨r, hr, he⟩ := chord_polar hab hba
  have h : w b - w a ≠ 0 := he ▸ mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  exact (sub_ne_zero.mp h).symm

/-- The reverse chord uses the same polar radius and an angle shifted by `π`. -/
theorem chord_polar_reverse {a b : ℝ} (hab : a < b) (hba : b < a + π) :
    ∃ r : ℝ, 0 < r ∧ w a - w b = (r : ℂ) * Complex.exp (((a + b - π / 2 : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨r, hr, h⟩ := chord_polar hab hba
  refine ⟨r, hr, ?_⟩
  have harg : a + b + π / 2 = (a + b - π / 2) + π := by ring
  rw [← neg_sub (w b) (w a), h, harg, exp_phase_add, Complex.exp_pi_mul_I]
  ring

/-- For three circle centers in order, the angle at the middle center is the supplementary
angle to the parameter difference of the other two centers. -/
theorem angle_middle {a b c : ℝ} (hab : a < b) (hbc : b < c) (hca : c < a + π) :
    EuclideanGeometry.angle (w a) (w b) (w c) = π - (c - a) := by
  obtain ⟨r, hr, hrw⟩ := chord_polar_reverse hab (hbc.trans hca)
  obtain ⟨s, hs, hsw⟩ := chord_polar hbc (by linarith)
  have hrw' : w a - w b = r • Complex.exp (((a + b - π / 2 : ℝ) : ℂ) * Complex.I) :=
    hrw.trans Complex.real_smul.symm
  have hsw' : w c - w b = s • Complex.exp (((b + c + π / 2 : ℝ) : ℂ) * Complex.I) :=
    hsw.trans Complex.real_smul.symm
  let d := a + b - π / 2 - (b + c + π / 2)
  have hd : d + 2 * π = π - (c - a) := by dsimp only [d]; ring
  have hrep : d + 2 * π ∈ Set.Ioc (-π) (-π + 2 * π) := by
    rw [hd]
    exact ⟨by linarith [pi_pos], by linarith⟩
  have hwrap := (toIocMod_eq_self two_pi_pos).mpr hrep
  rw [toIocMod_add_right, hd] at hwrap
  change InnerProductGeometry.angle (w a - w b) (w c - w b) = _
  rw [hrw', hsw', InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hs, Complex.angle_exp_exp]
  change |toIocMod two_pi_pos (-π) d| = π - (c - a)
  rw [hwrap, abs_of_nonneg (by linarith)]

end SendovCyclic

namespace SendovCyclicDirections

open Real SendovSectors SendovCyclic

private theorem neg_hasArg_add_pi {z : ℂ} {φ : ℝ} (h : HasArg z φ) : HasArg (-z) (φ + π) := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private theorem abs_sub_ge_of_hasArg {u v : ℂ} {θ φ ψ : ℝ} (hθ : θ ≤ π)
    (hang : θ ≤ InnerProductGeometry.angle u v) (hu : HasArg u φ) (hv : HasArg v ψ) :
    θ ≤ |φ - ψ| := by
  by_contra h
  have hdiff := lt_of_not_ge h
  have hpos := (abs_nonneg _).trans_lt hdiff
  obtain ⟨hl, hr⟩ := abs_lt.mp hdiff
  have hφ : φ < min φ ψ + θ := by
    rcases le_total φ ψ with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  have hψ : ψ < min φ ψ + θ := by
    rcases le_total φ ψ with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  have hsec₁ : InSector (min φ ψ) θ u := ⟨φ, ⟨min_le_left _ _, hφ⟩, hu⟩
  have hsec₂ : InSector (min φ ψ) θ v := ⟨ψ, ⟨min_le_right _ _, hψ⟩, hv⟩
  have hlarge := angle_neg_right_gt_of_inSector hθ hsec₁ hsec₂
  rw [InnerProductGeometry.angle_neg_right] at hlarge
  linarith

/-- A chord stays at least `θ` away, modulo `π`, from a ray shared by its two endpoints. -/
theorem clearance_of_common_external_ray {α : Type*} {S : Finset α} {d : α → α → ℂ}
    {θ : ℝ} (hθ : θ ≤ π) (hanti : ∀ x y, d y x = -d x y)
    (hangle : AnglesAtMost S d (π - θ)) {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hcommon : d x z = d y z) {φ ψ : ℝ}
    (hφ : HasArg (d x y) φ ∨ HasArg (d y x) φ)
    (hψ : HasArg (d x z) ψ ∨ HasArg (-d x z) ψ) : θ ≤ |φ - ψ| := by
  have hxUpper := hangle y hy x hx z hz hxy.symm hxz.symm hyz
  have hyUpper := hangle x hx y hy z hz hxy hyz.symm hxz
  rw [← hcommon] at hyUpper
  have hxLower : θ ≤ InnerProductGeometry.angle (d x y) (d x z) := by
    rw [hanti x y, InnerProductGeometry.angle_neg_left] at hyUpper
    linarith
  have hyLower : θ ≤ InnerProductGeometry.angle (d y x) (d x z) := by
    rw [hanti x y, InnerProductGeometry.angle_neg_left]
    linarith
  have liftBound {u : ℂ} (hu : HasArg u φ) (huLo : θ ≤ InnerProductGeometry.angle u (d x z))
      (huHi : InnerProductGeometry.angle u (d x z) ≤ π - θ) : θ ≤ |φ - ψ| := by
    rcases hψ with hpos | hneg
    · exact abs_sub_ge_of_hasArg hθ huLo hu hpos
    · refine abs_sub_ge_of_hasArg hθ ?_ hu hneg
      rw [InnerProductGeometry.angle_neg_right]
      linarith
  exact hφ.elim (fun h => liftBound h hxLower hxUpper) (fun h => liftBound h hyLower hyUpper)

/-- Choose the gap containing `u` in one period starting just after a deleted boundary.
The last gap skips that boundary when the indices wrap. -/
theorem exists_gap_between_ext {s : ℕ} (hs : 2 ≤ s) (b : ℤ → ℝ) (i : ℤ) {u : ℝ}
    (hu : u ∈ Set.Ico (b (i + 1)) (b (i + (s : ℤ) + 1))) :
    ∃ j : ℤ, i < j ∧ j < i + (s : ℤ) ∧
      u ∈ Set.Ico (b j) (b (if j + 1 = i + (s : ℤ) then j + 2 else j + 1)) := by
  classical
  let candidates := (Finset.Icc (i + 1) (i + (s : ℤ) - 1)).filter (fun j => b j ≤ u)
  have hn : candidates.Nonempty := ⟨i + 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hu.1⟩⟩
  obtain ⟨j, hj, hmax⟩ := candidates.exists_max_image id hn
  obtain ⟨hjI, hjU⟩ := Finset.mem_filter.mp hj
  obtain ⟨hjl, hjr⟩ := Finset.mem_Icc.mp hjI
  refine ⟨j, by omega, by omega, hjU, ?_⟩
  by_cases h : j + 1 = i + (s : ℤ)
  · rw [if_pos h, show j + 2 = i + (s : ℤ) + 1 by omega]
    exact hu.2
  · rw [if_neg h]
    apply lt_of_not_ge
    intro hbad
    have hj' : j + 1 ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hbad⟩
    have hle := hmax (j + 1) hj'
    dsimp only [id] at hle
    omega

/-- Reduce an integer boundary index to a circle-center index. -/
def modIndex {s : ℕ} (hs : 0 < s) (j : ℤ) : Fin s :=
  ⟨(j % (s : ℤ)).toNat, by
    have hsZ : (0 : ℤ) < s := Nat.cast_pos.mpr hs
    have he := Int.toNat_of_nonneg (Int.emod_nonneg j hsZ.ne')
    exact_mod_cast (show ((j % (s : ℤ)).toNat : ℤ) < (s : ℤ) by
      rw [he]; exact Int.emod_lt_of_pos j hsZ)⟩

theorem modIndex_intCast {s : ℕ} (hs : 0 < s) (j : ℤ) :
    ((modIndex hs j).val : ℤ) = j % (s : ℤ) := by
  have hsZ : (0 : ℤ) < s := Nat.cast_pos.mpr hs
  exact Int.toNat_of_nonneg (Int.emod_nonneg j hsZ.ne')

private theorem w_periodicLift {s : ℕ} (hs : 0 < s) (t : ℤ → ℝ)
    (hp : ∀ j, t (j + (s : ℤ)) = t j + π) (j : ℤ) : w (t j) = w (t (modIndex hs j).val) := by
  have hper : Function.Periodic (fun q : ℤ => w (t q)) (s : ℤ) := fun q => by
    change w (t (q + (s : ℤ))) = w (t q)
    rw [hp, w_add_pi]
  have hj := (hper.int_mul (j / (s : ℤ))) (j % (s : ℤ))
  change w (t (j % (s : ℤ) + (j / (s : ℤ)) * (s : ℤ))) = w (t (j % (s : ℤ))) at hj
  rw [mul_comm (j / (s : ℤ)) _, Int.emod_add_mul_ediv] at hj
  rwa [modIndex_intCast]

/-- The real lift of the line direction between two circle centers. -/
noncomputable def liftedCenterDirection (t : ℤ → ℝ) (i j : ℤ) : ℝ := t i + t j + π / 2

/-- A chord within a group whose centers lie on a circle occupies one external gap, with
clearance `θ` at both ends. The cut starts after the center of that group. -/
theorem exists_internal_chord_in_external_gap {α : Type*} {s : ℕ} (hs : 2 ≤ s)
    {S : Finset α} {group : α → Fin s} {d : α → α → ℂ} (t : ℤ → ℝ) (ht : StrictMono t)
    (hp : ∀ j, t (j + (s : ℤ)) = t j + π)
    (hgroups : ∀ j, ∃ z ∈ S, group z = j)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, group x ≠ group y →
      d x y = w (t (group y).val) - w (t (group x).val))
    {θ : ℝ} (hθ : θ ≤ π) (hanti : ∀ x y, d y x = -d x y) (hangle : AnglesAtMost S d (π - θ))
    {i : Fin s} {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxi : group x = i) (hyi : group y = i)
    (hxy : x ≠ y) (hdxy : d x y ≠ 0) :
    ∃ j : ℤ, (i.val : ℤ) < j ∧ j < (i.val : ℤ) + (s : ℤ) ∧
      ∃ φ ∈ Set.Icc (liftedCenterDirection t i.val j + θ)
        (liftedCenterDirection t i.val
          (if j + 1 = (i.val : ℤ) + (s : ℤ) then j + 2 else j + 1) - θ),
        HasArg (d x y) φ ∨ HasArg (d y x) φ := by
  let I : ℤ := i.val
  let b := liftedCenterDirection t I
  have hs' : 0 < s := by omega
  have hbper (q : ℤ) : b (q + (s : ℤ)) = b q + π := by
    dsimp only [b, liftedCenterDirection]
    rw [hp]; ring
  obtain ⟨φ, hφ, hpol⟩ := exists_hasArg_or_neg_mem_Ico hdxy (b (I + 1))
  rw [← hanti x y] at hpol
  have hclear {q : ℤ} (hqo : I < q) (hq' : q < I + (s : ℤ)) :
      θ ≤ |φ - b q| ∧ θ ≤ |φ - (b q + π)| := by
    let J := modIndex hs' q
    have hwJ : w (t q) = w (t J.val) := w_periodicLift hs' t hp q
    have hqπ : t q < t I + π := by rw [← hp]; exact ht hq'
    have hJ : J ≠ i := fun h =>
      w_ne_of_lt_of_lt_add_pi (ht hqo) hqπ (by rw [hwJ, h])
    obtain ⟨z, hz, hzJ⟩ := hgroups J
    have hxz : group x ≠ group z := by rw [hxi, hzJ]; exact hJ.symm
    have hyz : group y ≠ group z := by rw [hyi, hzJ]; exact hJ.symm
    have he : d x z = w (t q) - w (t I) := by rw [hcross x hx z hz hxz, hxi, hzJ, hwJ]
    have he' : d y z = w (t q) - w (t I) := by rw [hcross y hy z hz hyz, hyi, hzJ, hwJ]
    have hpq : HasArg (d x z) (b q) := by
      rw [he]
      exact chord_polar (ht hqo) hqπ
    have h {ψ : ℝ} (harg : HasArg (d x z) ψ ∨ HasArg (-d x z) ψ) : θ ≤ |φ - ψ| :=
      clearance_of_common_external_ray hθ hanti hangle hx hy hz hxy
        (fun h => hxz (congrArg group h)) (fun h => hyz (congrArg group h)) (he.trans he'.symm) hpol harg
    exact ⟨h (Or.inl hpq), h (Or.inr (neg_hasArg_add_pi hpq))⟩
  have hcut : I + (s : ℤ) + 1 = (I + 1) + (s : ℤ) := by omega
  have hφ' : φ ∈ Set.Ico (b (I + 1)) (b (I + (s : ℤ) + 1)) := by
    rwa [hcut, hbper]
  obtain ⟨j, hjl, hjr, hjφ⟩ := exists_gap_between_ext hs b I hφ'
  let k := if j + 1 = I + (s : ℤ) then j + 2 else j + 1
  have hbLeft := (hclear hjl hjr).1
  have hbRight : θ ≤ |φ - b k| := by
    by_cases h : j + 1 = I + (s : ℤ)
    · have hk : k = (I + 1) + (s : ℤ) := by dsimp only [k]; rw [if_pos h]; omega
      rw [hk, hbper]
      exact (hclear (by omega : I < I + 1) (by omega : I + 1 < I + (s : ℤ))).2
    · have hk : k = j + 1 := if_neg h
      rw [hk]
      exact (hclear (by omega : I < j + 1) (by omega : j + 1 < I + (s : ℤ))).1
  rw [abs_of_nonneg (sub_nonneg.mpr hjφ.1)] at hbLeft
  have hjφ' : φ < b k := hjφ.2
  rw [abs_of_nonpos (sub_nonpos.mpr hjφ'.le)] at hbRight
  exact ⟨j, hjl, hjr, φ, ⟨by linarith, by linarith⟩, hpol⟩

end SendovCyclicDirections


namespace SendovCircularCapacity

open Real EuclideanGeometry SendovSectors SendovCyclic SendovCyclicDirections

private theorem periodic_mod {s : ℕ} (hs : 0 < s) {β : Type*} {F : ℤ → β}
    (hp : Function.Periodic F (s : ℤ)) (j : ℤ) : F ((modIndex hs j).val) = F j := by
  rw [modIndex_intCast]
  have h := (hp.int_mul (j / s)) (j % s)
  change F (j % (s : ℤ) + (j / (s : ℤ)) * (s : ℤ)) = F (j % (s : ℤ)) at h
  rw [mul_comm (j / (s : ℤ)) _, Int.emod_add_mul_ediv] at h
  exact h.symm

private theorem modIndex_val {s : ℕ} (hs : 0 < s) (i : Fin s) :
    modIndex hs (i.val : ℤ) = i := by
  apply Fin.ext
  apply Int.ofNat.inj
  change ((modIndex hs (i.val : ℤ)).val : ℤ) = (i.val : ℤ)
  rw [modIndex_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)]

private theorem next_index {s : ℕ} (hs : 2 ≤ s) (i : Fin s) :
    finRotate s i = modIndex (by omega) ((i.val : ℤ)+1) := by
  let : NeZero s := ⟨by omega⟩
  apply Fin.ext
  apply Int.ofNat.inj
  change (((finRotate s i).val : ℤ)) = ((modIndex (by omega : 0 < s) ((i.val : ℤ)+1)).val : ℤ)
  rw [modIndex_intCast, finRotate_apply]
  change (((i.val + (1 % s)) % s : ℕ) : ℤ) = _
  rw [Nat.mod_eq_of_lt (by omega : 1 < s)]
  push_cast
  rfl

private theorem next_ne {s : ℕ} (hs : 2 ≤ s) (i : Fin s) : finRotate s i ≠ i := by
  rw [next_index hs]
  intro h
  have e := modIndex_intCast (by omega : 0 < s) ((i.val : ℤ)+1)
  rw [h] at e
  have hi : (i.val : ℤ) < s := by exact_mod_cast i.isLt
  by_cases h' : (i.val : ℤ) + 1 < s
  · rw [Int.emod_eq_of_lt (by positivity) h'] at e
    omega
  · rw [show (i.val : ℤ) + 1 = s by omega, Int.emod_self] at e
    omega

private noncomputable def gap (t : ℤ → ℝ) (θ : ℝ) (j : ℤ) := (t j - t (j - 1)) / θ

private theorem gap_periodic {s : ℕ} (t : ℤ → ℝ) (hp : ∀ j, t (j + (s : ℤ)) = t j + π)
    (θ : ℝ) : Function.Periodic (gap t θ) (s : ℤ) := by
  intro j
  dsimp [gap]
  rw [show j + (s : ℤ) - 1 = (j - 1) + s by ring, hp, hp]
  ring

private theorem sum_gap {s : ℕ} (t : ℤ → ℝ) (hp : ∀ j, t (j + (s : ℤ)) = t j + π)
    (θ : ℝ) : (∑ j : Fin s, gap t θ (j.val : ℤ)) = π / θ := by
  simp only [gap, ← Finset.sum_div]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => t j - t ((j : ℤ) - 1))]
  have h := Finset.sum_range_sub (fun j : ℕ => t ((j : ℤ)-1)) s
  simpa [show (s : ℤ) - 1 = -1 + s by ring, hp] using h

private theorem angle_at_index {α : Type*} {s : ℕ} (hs : 3 ≤ s) (S : Finset α)
    (group : α → Fin s) (d : α → α → ℂ) (t : ℤ → ℝ) (ht : StrictMono t)
    (hp : ∀ j, t (j + (s : ℤ)) = t j + π) (hgroups : ∀ j, ∃ z ∈ S, group z = j)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, group x ≠ group y →
      d x y = w (t (group y).val) - w (t (group x).val))
    {θ : ℝ} (hangle : AnglesAtMost S d (π-θ)) (j : ℤ) : θ ≤ t (j+1) - t (j-1) := by
  have hs' : 0 < s := by omega
  have hpw : Function.Periodic (fun v : ℤ => w (t v)) (s : ℤ) := fun v => by
    change w (t (v+(s:ℤ))) = w (t v)
    rw [hp, w_add_pi]
  let C (v : ℤ) := modIndex hs' v
  have wC (v : ℤ) : w (t (C v).val) = w (t v) := periodic_mod hs' hpw v
  have sep {a b : ℤ} (hab : a < b) (hba : b < a + s) : C a ≠ C b := by
    intro e
    apply w_ne_of_lt_of_lt_add_pi (ht hab) (by rw [← hp]; exact ht hba)
    rw [← wC a, e, wC b]
  have ap : C (j-1) ≠ C j := sep (by omega) (by omega)
  have bp : C j ≠ C (j+1) := sep (by omega) (by omega)
  have ab : C (j-1) ≠ C (j+1) := sep (by omega) (by omega)
  obtain ⟨x,hx,hcx⟩ := hgroups (C (j-1))
  obtain ⟨p,hp',hcp⟩ := hgroups (C j)
  obtain ⟨y,hy,hcy⟩ := hgroups (C (j+1))
  have hxp : group x ≠ group p := hcx ▸ hcp ▸ ap
  have hpy : group p ≠ group y := hcp ▸ hcy ▸ bp
  have hxy : group x ≠ group y := hcx ▸ hcy ▸ ab
  have h := hangle x hx p hp' y hy (fun e => hxp (congrArg group e))
    (fun e => hpy (congrArg group e.symm)) (fun e => hxy (congrArg group e))
  rw [hcross p hp' x hx hxp.symm, hcross p hp' y hy hpy, hcx, hcp, hcy, wC, wC, wC] at h
  change angle (w (t (j-1))) (w (t j)) (w (t (j+1))) ≤ π - θ at h
  rw [angle_middle (ht (by omega : j-1 < j)) (ht (by omega : j < j+1))
    (by rw [← hp]; exact ht (by omega))] at h
  linarith

private def liftAfter {s : ℕ} (i j : Fin s) : ℤ :=
  if j.val ≤ i.val then (j.val : ℤ) + s else j.val

private theorem liftAfter_eq {s : ℕ} (hs : 0 < s) (i : Fin s) {L : ℤ}
    (hl : (i.val : ℤ) < L) (hu : L ≤ i.val + s) :
    liftAfter i (modIndex hs L) = L := by
  have e := modIndex_intCast hs L
  have hi : (i.val : ℤ) < s := by exact_mod_cast i.isLt
  by_cases low : L < s
  · rw [Int.emod_eq_of_lt (by omega) low] at e
    have hle : ¬ (modIndex hs L).val ≤ i.val := by omega
    simpa [liftAfter, hle] using e
  · have em : L % (s : ℤ) = L - s := by
      have eq : (L - s) % (s : ℤ) = L-s := Int.emod_eq_of_lt (by omega) (by omega)
      rwa [Int.sub_emod_right] at eq
    rw [em] at e
    have hle : (modIndex hs L).val ≤ i.val := by omega
    simp only [liftAfter, hle, if_true]
    omega

private theorem liftAfter_inj {s : ℕ} (hs : 0 < s) (i : Fin s) : Function.Injective (liftAfter i) := by
  intro a b h
  have back (j : Fin s) : modIndex hs (liftAfter i j) = j := by
    unfold liftAfter
    split_ifs
    · apply Fin.ext
      apply Int.ofNat.inj
      change ((modIndex hs ((j.val : ℤ)+s)).val : ℤ) = ↑j.val
      rw [modIndex_intCast, Int.add_emod_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)]
    · exact modIndex_val hs j
  simpa [back] using congrArg (modIndex hs) h

/-- Both plateau capacities for generalized configurations with arbitrarily
many distinct cyclically ordered circle centers. Cross-group directions
are the chords between their centers; internal directions are arbitrary
nonzero antisymmetric vectors satisfying the angle bound. -/
theorem circle_center_capacity {α : Type*} {s : ℕ} (hs : 3 ≤ s) (S : Finset α)
    (group : α → Fin s) (d : α → α → ℂ) (t : ℤ → ℝ) (ht : StrictMono t)
    (hp : ∀ j, t (j + (s : ℤ)) = t j + π) (hgroups : ∀ j, ∃ z ∈ S, group z = j)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, group x ≠ group y →
      d x y = w (t (group y).val) - w (t (group x).val))
    (hanti : ∀ x y, d y x = -d x y)
    (hnz : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d x y ≠ 0)
    {θ δ : ℝ} (hθ : 0 < θ) (hθπ : θ ≤ π) (hangle : AnglesAtMost S d (π-θ))
    {n : ℕ} (hn : 2 ≤ n) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (htot : π/θ = n+δ) :
    S.card ≤ if δ < 1/2 then 2^n else 2^n + 2^(n-2) := by
  have hs' : 0 < s := by omega
  let g (j : Fin s) := gap t θ j.val
  let base (i j : Fin s) := liftedCenterDirection t i.val (liftAfter i j - 1)
  have down (v : ℤ) : g (modIndex hs' v) = gap t θ v := periodic_mod hs' (gap_periodic t hp θ) v
  have pair (i : Fin s) : 1 ≤ g i + g (finRotate s i) := by
    rw [next_index (by omega), down]
    dsimp only [g, gap]
    rw [← add_div, le_div_iff₀ hθ]
    have h := angle_at_index hs S group d t ht hp hgroups hcross hangle i.val
    simp only [add_sub_cancel_right, one_mul]
    linarith
  apply card_le_of_cyclic_gap_cover S group (finRotate s) g base d (by simpa using hs)
    (next_ne (by omega)) (fun i => div_nonneg (sub_nonneg.mpr (ht.monotone (by omega))) hθ.le)
    pair hn hδ0 hδ ((sum_gap t hp θ).trans htot) hθ hθπ hanti hangle
  intro i x hx hxi y hy hyi hxy
  obtain ⟨j, hjl, hju, φ, hφ, hpol⟩ :=
    exists_internal_chord_in_external_gap (by omega) t ht hp hgroups hcross hθπ hanti hangle hx hy hxi hyi hxy
      (hnz x hx y hy hxy)
  let I : ℤ := i.val
  let J := modIndex hs' (j+1)
  have hL : liftAfter i J = j+1 := liftAfter_eq hs' i (by omega) (by omega)
  have hLi : liftAfter i i = I + s := by simp [liftAfter,I]
  have hNext : liftAfter i (finRotate s i) = I+1 := by
    rw [next_index (by omega)]
    exact liftAfter_eq hs' i (by omega) (by omega)
  have hjn : J ≠ finRotate s i := by
    intro e
    have hh := congrArg (liftAfter i) e
    rw [hL,hNext] at hh
    dsimp [I] at hh
    omega
  have hbase : base i J = liftedCenterDirection t i.val j := by
    dsimp only [base]
    rw [hL]
    simp
  refine ⟨J,φ,⟨hbase ▸ hφ.1, ?_⟩,hpol⟩
  rw [hbase]
  by_cases merged : j+1 = I+s
  · have eJ : J = i := liftAfter_inj hs' i (hL.trans (merged.trans hLi.symm))
    have hg1 : g i = gap t θ (j+1) := eJ ▸ down (j+1)
    have hg2 : g (finRotate s i) = gap t θ (j+2) := by
      rw [next_index (by omega), down]
      have e : j+2 = ((i.val : ℤ)+1)+s := by dsimp [I] at merged; omega
      rw [e]
      exact ((gap_periodic t hp θ) ((i.val : ℤ)+1)).symm
    have h := hφ.2
    rw [if_pos (show j+1 = (i.val:ℤ)+s from merged)] at h
    simp only [localGap, eJ, if_pos, hg1, hg2]
    dsimp [gap, liftedCenterDirection] at h ⊢
    rw [show j+2-1=j+1 by ring, add_sub_cancel_right, ← add_div]
    field_simp [hθ.ne']
    linarith
  · have eJ : J ≠ i := fun e => merged (hL.symm.trans ((congrArg (liftAfter i) e).trans hLi))
    have hh := hφ.2
    rw [if_neg (show j+1 ≠ (i.val:ℤ)+s from merged)] at hh
    simp only [localGap, if_neg eJ, if_neg hjn, show g J = gap t θ (j+1) from down (j+1)]
    dsimp [gap, liftedCenterDirection] at hh ⊢
    rw [add_sub_cancel_right]
    field_simp [hθ.ne']
    linarith

end SendovCircularCapacity

#print axioms SendovCyclic.cyclic_gap_capacity
#print axioms SendovCyclicDirections.exists_internal_chord_in_external_gap
#print axioms SendovCircularCapacity.circle_center_capacity
