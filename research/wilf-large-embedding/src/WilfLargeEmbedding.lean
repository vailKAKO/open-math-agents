import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2

/-!
# Wilf's inequality when multiplicity is at most twice embedding dimension

See Alessio Sammartano, arXiv:1111.1863v3, Theorem 18. We use the Apéry
representatives and count complete and final residue columns directly.
The proof of the small decomposition case credits the accepted proof below.
-/


/-
# Apéry representatives and positive generators

The Apéry set has one representative in every residue class. Its positive
indecomposable elements, together with the multiplicity, are precisely the
generators counted by `AddSubmonoid.embeddingDim`. See Sammartano,
*Numerical semigroups with large embedding dimension satisfy Wilf's
conjecture*, §1, Proposition 2(i) and Lemma 3.
-/

namespace WilfLargeEmbedding

noncomputable def multiplicity (S : AddSubmonoid ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∈ S}

def decomposable (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b

/-- The first disjunct accounts for subtraction in the natural numbers. -/
noncomputable def apery (S : AddSubmonoid ℕ) (m : ℕ) : Finset ℕ :=
  open scoped Classical in
  (Finset.range (S.conductor + m)).filter fun x => x ∈ S ∧ (x < m ∨ x - m ∉ S)

noncomputable def positiveApery (S : AddSubmonoid ℕ) (m : ℕ) : Finset ℕ :=
  (apery S m).erase 0

noncomputable def decomposableApery (S : AddSubmonoid ℕ) (m : ℕ) : Finset ℕ :=
  open scoped Classical in
  (positiveApery S m).filter (decomposable S)

variable {S : AddSubmonoid ℕ} {m x a b : ℕ}

theorem multiplicity_spec (hS : S.IsNumericalSemigroup) :
    0 < multiplicity S ∧ multiplicity S ∈ S :=
  Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∈ S})
    ⟨S.conductor + 1, Nat.succ_pos _, hS.mem_of_conductor_le (Nat.le_succ _)⟩

theorem multiplicity_le (hx0 : 0 < x) (hxS : x ∈ S) : multiplicity S ≤ x :=
  Nat.sInf_le (s := {x : ℕ | 0 < x ∧ x ∈ S}) ⟨hx0, hxS⟩

theorem mem_apery_iff (hS : S.IsNumericalSemigroup) :
    x ∈ apery S m ↔ x ∈ S ∧ (x < m ∨ x - m ∉ S) := by
  classical
  simp only [apery, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_contra! hle
  rcases h.2 with hlt | hn
  · omega
  · exact hn (hS.mem_of_conductor_le (by omega))

theorem apery_lt (hx : x ∈ apery S m) : x < S.conductor + m := by
  classical
  exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1

theorem mem_positiveApery_iff (hS : S.IsNumericalSemigroup) :
    x ∈ positiveApery S m ↔ 0 < x ∧ x ∈ S ∧ (x < m ∨ x - m ∉ S) := by
  rw [positiveApery, Finset.mem_erase, mem_apery_iff hS, Nat.pos_iff_ne_zero]

/-- An Apéry representative is the smallest semigroup element in its residue class. -/
theorem apery_le_of_same_residue (hmS : m ∈ S) (ha : a ∈ apery S m)
    (hb : b ∈ S) (heq : a % m = b % m) : a ≤ b := by
  classical
  by_contra! hab
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab.le).mp heq.symm
  cases k with
  | zero =>
    simp only [Nat.mul_zero] at hk
    omega
  | succ k =>
    rw [Nat.mul_succ] at hk
    have hdiff : a - m = b + k * m := by rw [Nat.mul_comm k m]; omega
    have hkm : k * m ∈ S := by simpa [nsmul_eq_mul] using S.nsmul_mem hmS k
    have habs : a - m ∈ S := hdiff ▸ S.add_mem hb hkm
    rcases (Finset.mem_filter.mp ha).2.2 with ham | hn
    · omega
    · exact hn habs

theorem residue_inj (_hm : 0 < m) (hmS : m ∈ S)
    (ha : a ∈ apery S m) (hb : b ∈ apery S m)
    (hEq : a % m = b % m) : a = b := by
  classical
  exact le_antisymm (apery_le_of_same_residue hmS ha (Finset.mem_filter.mp hb).2.1 hEq)
    (apery_le_of_same_residue hmS hb (Finset.mem_filter.mp ha).2.1 hEq.symm)

theorem exists_apery_of_residue (hS : S.IsNumericalSemigroup) (hm : 0 < m)
    {r : ℕ} (hr : r < m) : ∃ w ∈ apery S m, w % m = r := by
  classical
  have hreps : ∃ z : ℕ, z ∈ S ∧ z % m = r := by
    refine ⟨S.conductor * m + r, hS.mem_of_conductor_le ?_, ?_⟩
    · have := Nat.le_mul_of_pos_right S.conductor hm
      omega
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
  let w := Nat.find hreps
  have hw : w ∈ S ∧ w % m = r := Nat.find_spec hreps
  refine ⟨w, (mem_apery_iff hS).2 ⟨hw.1, ?_⟩, hw.2⟩
  by_cases hlt : w < m
  · exact Or.inl hlt
  · refine Or.inr fun hpred => ?_
    have hres : (w - m) % m = r := (Nat.mod_eq_sub_mod (Nat.le_of_not_gt hlt)).symm.trans hw.2
    have hmin : w ≤ w - m := Nat.find_min' hreps ⟨hpred, hres⟩
    omega

theorem apery_card (hS : S.IsNumericalSemigroup) (hm : 0 < m) (hmS : m ∈ S) :
    (apery S m).card = m := by
  calc
    (apery S m).card = (Finset.range m).card :=
      Finset.card_bij (fun x _ => x % m) (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hm))
        (fun _ ha _ hb => residue_inj hm hmS ha hb)
        (fun _ hr => by
          obtain ⟨w, hw, hres⟩ := exists_apery_of_residue hS hm (Finset.mem_range.mp hr)
          exact ⟨w, hw, hres⟩)
    _ = m := Finset.card_range m

theorem zero_mem_apery (hS : S.IsNumericalSemigroup) (hm : 0 < m) : 0 ∈ apery S m :=
  (mem_apery_iff hS).2 ⟨S.zero_mem, Or.inl hm⟩

theorem positiveApery_card (hS : S.IsNumericalSemigroup) (hm : 0 < m) (hmS : m ∈ S) :
    (positiveApery S m).card + 1 = m :=
  (Finset.card_erase_add_one (zero_mem_apery hS hm)).trans (apery_card hS hm hmS)

theorem multiplicity_indecomposable : ¬decomposable S (multiplicity S) := by
  rintro ⟨a, b, ha, hb, haS, _, hab⟩
  have := multiplicity_le ha haS
  omega

/-- All generators except the multiplicity belong to the positive Apéry set. -/
theorem embeddingDim_eq_apery_atoms (hS : S.IsNumericalSemigroup) :
    S.embeddingDim =
      open scoped Classical in
      ((positiveApery S (multiplicity S)).filter fun x => ¬decomposable S x).card + 1 := by
  classical
  let m := multiplicity S
  let atoms := (positiveApery S m).filter fun x => ¬decomposable S x
  have hm := multiplicity_spec hS
  have hm_not : m ∉ positiveApery S m := by
    intro h
    have := ((mem_positiveApery_iff hS).1 h).2.2
    simp at this
  have hAtomSet : {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬decomposable S x} = ↑(insert m atoms) := by
    ext x
    change (0 < x ∧ x ∈ S ∧ ¬decomposable S x) ↔ x ∈ insert m atoms
    rw [Finset.mem_insert]
    change _ ↔ x = m ∨ x ∈ (positiveApery S m).filter _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxS, hi⟩
      by_cases he : x = m
      · exact Or.inl he
      · have hmx : m < x := lt_of_le_of_ne (multiplicity_le hx hxS) (Ne.symm he)
        refine Or.inr ⟨(mem_positiveApery_iff hS).2 ⟨hx, hxS, Or.inr ?_⟩, hi⟩
        exact fun hpred => hi ⟨m, x - m, hm.1, by omega, hm.2, hpred, by omega⟩
    · rintro (rfl | ⟨hx, hi⟩)
      · exact ⟨hm.1, hm.2, multiplicity_indecomposable⟩
      · have hx' := (mem_positiveApery_iff hS).1 hx
        exact ⟨hx'.1, hx'.2.1, hi⟩
  change {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬decomposable S x}.ncard = atoms.card + 1
  rw [hAtomSet, Set.ncard_coe_finset, Finset.card_insert_of_notMem]
  exact fun h => hm_not (Finset.mem_filter.mp h).1

theorem decomposable_card (hS : S.IsNumericalSemigroup) :
    (positiveApery S (multiplicity S)).card + 1 =
      S.embeddingDim + (decomposableApery S (multiplicity S)).card := by
  classical
  rw [embeddingDim_eq_apery_atoms hS]
  unfold decomposableApery
  have h := Finset.card_filter_add_card_filter_not
    (s := positiveApery S (multiplicity S)) (decomposable S)
  omega

/-- A summand in the semigroup of an Apéry element is again an Apéry element. -/
theorem apery_of_add_mem_apery (hS : S.IsNumericalSemigroup)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a + b ∈ apery S m) : a ∈ apery S m := by
  refine (mem_apery_iff hS).2 ⟨ha, ?_⟩
  by_cases ham : a < m
  · exact Or.inl ham
  · refine Or.inr fun hpred => ?_
    rcases ((mem_apery_iff hS).1 hab).2 with hsmall | hn
    · omega
    · exact hn (show a + b - m ∈ S from
        (show a + b - m = (a - m) + b by omega) ▸ S.add_mem hpred hb)

theorem decomposable_apery_witness (hS : S.IsNumericalSemigroup)
    (hd : x ∈ decomposableApery S m) :
    ∃ a b, a ∈ positiveApery S m ∧ b ∈ positiveApery S m ∧ x = a + b := by
  classical
  obtain ⟨hp, a, b, ha, hb, haS, hbS, rfl⟩ := Finset.mem_filter.mp hd
  have hab := (Finset.mem_erase.mp hp).2
  refine ⟨a, b, Finset.mem_erase.mpr ⟨ha.ne', apery_of_add_mem_apery hS haS hbS hab⟩,
    Finset.mem_erase.mpr ⟨hb.ne', apery_of_add_mem_apery hS hbS haS ?_⟩, rfl⟩
  simpa only [Nat.add_comm b a] using hab

end WilfLargeEmbedding


/- Finite residue columns below the conductor of an additive submonoid of the naturals. -/

namespace WilfLargeEmbedding

open WilfNumericalSemigroupConjecture

open scoped Classical in
noncomputable def sporadics (S : AddSubmonoid ℕ) : Finset ℕ :=
  (Finset.range S.conductor).filter (· ∈ S)

theorem mem_sporadics {S : AddSubmonoid ℕ} {x : ℕ} :
    x ∈ sporadics S ↔ x < S.conductor ∧ x ∈ S := by
  classical
  simp [sporadics]

theorem card_sporadics (S : AddSubmonoid ℕ) :
    (sporadics S).card = sporadicCount S := rfl

/-- The elements starting at `a` in its residue class whose quotient by `m` is below `blocks`. -/
def columnBefore (m blocks a : ℕ) : Finset ℕ :=
  (Finset.range (blocks - a / m)).image (fun k => a + k * m)

theorem columnBefore_remainder {m blocks a x : ℕ} (hx : x ∈ columnBefore m blocks a) :
    x % m = a % m := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  exact Nat.add_mul_mod_self_right _ _ _

theorem columnBefore_quotient_lt {m blocks a x : ℕ} (hm : 0 < m)
    (hx : x ∈ columnBefore m blocks a) : x / m < blocks := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  have hk' := Finset.mem_range.mp hk
  rw [Nat.add_mul_div_right _ _ hm]
  omega

theorem columnBefore_mem_submonoid {S : AddSubmonoid ℕ} {m blocks a x : ℕ}
    (hmS : m ∈ S) (haS : a ∈ S) (hx : x ∈ columnBefore m blocks a) : x ∈ S := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  exact S.add_mem haS (by simpa using nsmul_mem hmS k)

theorem card_columnBefore {m : ℕ} (hm : 0 < m) (blocks a : ℕ) :
    (columnBefore m blocks a).card = blocks - a / m := by
  unfold columnBefore
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro i j hij
  exact Nat.mul_right_cancel hm (Nat.add_left_cancel hij)

theorem columnBefore_disjoint {m p q a b : ℕ} (hab : a % m ≠ b % m) :
    Disjoint (columnBefore m p a) (columnBefore m q b) := by
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  exact hab ((columnBefore_remainder hxa).symm.trans (columnBefore_remainder hxb))

private theorem card_columnBefore_triple {m p q r a b : ℕ} (hm : 0 < m)
    (ha : a % m ≠ 0) (hb : b % m ≠ 0) (hab : a % m ≠ b % m) :
    (columnBefore m p 0 ∪ columnBefore m q a ∪ columnBefore m r b).card =
      p + (q - a / m) + (r - b / m) := by
  have h₀a : Disjoint (columnBefore m p 0) (columnBefore m q a) :=
    columnBefore_disjoint (by simpa using Ne.symm ha)
  have h₀b : Disjoint (columnBefore m p 0) (columnBefore m r b) :=
    columnBefore_disjoint (by simpa using Ne.symm hb)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨h₀b, columnBefore_disjoint hab⟩), Finset.card_union_of_disjoint h₀a]
  simp only [card_columnBefore hm, Nat.zero_div, Nat.sub_zero]

/-- The zero column includes the start of the last block. -/
def threeColumns (m L a b : ℕ) : Finset ℕ :=
  columnBefore m (L + 1) 0 ∪ columnBefore m L a ∪ columnBefore m L b

theorem card_threeColumns {m L a b : ℕ} (hm : 0 < m) (ha : a % m ≠ 0)
    (hb : b % m ≠ 0) (hab : a % m ≠ b % m) :
    (threeColumns m L a b).card = (L + 1) + (L - a / m) + (L - b / m) :=
  card_columnBefore_triple hm ha hb hab

theorem mem_threeColumns_remainders {m L a b x : ℕ} (hx : x ∈ threeColumns m L a b) :
    x % m = 0 ∨ x % m = a % m ∨ x % m = b % m := by
  rcases (Finset.mem_union.mp hx) with h | h
  · rcases (Finset.mem_union.mp h) with h | h
    · exact Or.inl (by simpa using columnBefore_remainder h)
    · exact Or.inr (Or.inl (columnBefore_remainder h))
  · exact Or.inr (Or.inr (columnBefore_remainder h))

theorem mem_threeColumns_tail {m L a b x : ℕ} (hm : 0 < m)
    (hx : x ∈ threeColumns m L a b) : x < L * m ∨ x % m = 0 := by
  rcases (Finset.mem_union.mp hx) with h | h
  · rcases (Finset.mem_union.mp h) with h | h
    · exact Or.inr (by simpa using columnBefore_remainder h)
    · exact Or.inl ((Nat.div_lt_iff_lt_mul hm).mp (columnBefore_quotient_lt hm h))
  · exact Or.inl ((Nat.div_lt_iff_lt_mul hm).mp (columnBefore_quotient_lt hm h))

private theorem columnBefore_subset_whole_blocks {S : AddSubmonoid ℕ} {m L a : ℕ}
    (hm : 0 < m) (hmS : m ∈ S) (haS : a ∈ S) (hc : L * m ≤ S.conductor) :
    columnBefore m L a ⊆ sporadics S := by
  intro x hx
  exact mem_sporadics.mpr
    ⟨lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hm).mp (columnBefore_quotient_lt hm hx)) hc,
      columnBefore_mem_submonoid hmS haS hx⟩

private theorem columnBefore_subset_last_block {S : AddSubmonoid ℕ} {m L ρ a : ℕ}
    (hm : 0 < m) (hmS : m ∈ S) (haS : a ∈ S) (hc : S.conductor = L * m + ρ)
    (haρ : a % m < ρ) : columnBefore m (L + 1) a ⊆ sporadics S := by
  intro x hx
  refine mem_sporadics.mpr ⟨?_, columnBefore_mem_submonoid hmS haS hx⟩
  have hq : x / m ≤ L := Nat.le_of_lt_succ (columnBefore_quotient_lt hm hx)
  rw [hc, ← Nat.div_add_mod' x m, columnBefore_remainder hx]
  exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_right m hq) haρ

theorem threeColumns_subset_sporadics {S : AddSubmonoid ℕ} {m L ρ a b : ℕ}
    (hm : 0 < m) (hc : S.conductor = L * m + ρ) (hρ : 0 < ρ)
    (hmS : m ∈ S) (haS : a ∈ S) (hbS : b ∈ S) :
    threeColumns m L a b ⊆ sporadics S := by
  have hfull : L * m ≤ S.conductor := by omega
  exact Finset.union_subset (Finset.union_subset
    (columnBefore_subset_last_block hm hmS S.zero_mem hc (by simpa using hρ))
    (columnBefore_subset_whole_blocks hm hmS haS hfull))
    (columnBefore_subset_whole_blocks hm hmS hbS hfull)

/-- All three columns include their eligible elements in the last block. -/
def extendedColumns (m L a b : ℕ) : Finset ℕ :=
  columnBefore m (L + 1) 0 ∪ columnBefore m (L + 1) a ∪ columnBefore m (L + 1) b

theorem card_extendedColumns {m L a b : ℕ} (hm : 0 < m) (ha : a % m ≠ 0)
    (hb : b % m ≠ 0) (hab : a % m ≠ b % m) :
    (extendedColumns m L a b).card = (L + 1) + (L + 1 - a / m) + (L + 1 - b / m) :=
  card_columnBefore_triple hm ha hb hab

theorem extendedColumns_subset_sporadics {S : AddSubmonoid ℕ} {m L ρ a b : ℕ}
    (hm : 0 < m) (hc : S.conductor = L * m + ρ) (hmS : m ∈ S) (haS : a ∈ S)
    (hbS : b ∈ S) (haρ : a % m < ρ) (hbρ : b % m < ρ) :
    extendedColumns m L a b ⊆ sporadics S := by
  have hρ : 0 % m < ρ := by rw [Nat.zero_mod]; omega
  exact Finset.union_subset (Finset.union_subset
    (columnBefore_subset_last_block hm hmS S.zero_mem hc hρ)
    (columnBefore_subset_last_block hm hmS haS hc haρ))
    (columnBefore_subset_last_block hm hmS hbS hc hbρ)

theorem extendedColumns_count_le_sporadicCount {S : AddSubmonoid ℕ} {m L ρ a b : ℕ}
    (hm : 0 < m) (hc : S.conductor = L * m + ρ) (hmS : m ∈ S) (haS : a ∈ S)
    (hbS : b ∈ S) (haρ : a % m < ρ) (hbρ : b % m < ρ)
    (ha : a % m ≠ 0) (hb : b % m ≠ 0) (hab : a % m ≠ b % m) :
    (L + 1) + (L + 1 - a / m) + (L + 1 - b / m) ≤ sporadicCount S := by
  rw [← card_extendedColumns hm ha hb hab, ← card_sporadics]
  exact Finset.card_le_card (extendedColumns_subset_sporadics hm hc hmS haS hbS haρ hbρ)

end WilfLargeEmbedding


/-
# Wilf's inequality for at most two decomposable positive Apéry elements

The counting argument is Sammartano, *Numerical semigroups with large embedding
dimension satisfy Wilf's conjecture*, Proposition 4 and Lemma 6 (arXiv:1111.1863v3).
The two declarations in `PeakCounting` are reproduced verbatim from lines 27–52 of
`proofs/WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three.lean`
in lefttosolve2/open-math-agents, blob `3ca26adc880ce28281f9af0c4a1ed02406a1080b`,
Apache-2.0. The file's contributors are irwincollin, yooeonwoo, and Cameron-Lyons.
-/

namespace WilfLargeEmbedding

open AddSubmonoid WilfNumericalSemigroupConjecture

namespace PeakCounting

private def peak (S : AddSubmonoid ℕ) (f : ℕ) : Prop := f ∉ S ∧ ∀ s ∈ S, 0 < s → f + s ∈ S

private lemma count_peaks {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (P : Finset ℕ) (hP : ∀ f, peak S f → f ∈ P) : S.conductor ≤ (P.card + 1) * sporadicCount S := by
  classical
  let A := (Finset.range S.conductor).filter (· ∈ S)
  let B := (Finset.range S.conductor).filter (· ∉ S)
  have bound (x : ℕ) (hx : x ∉ S) : x < S.conductor := lt_of_not_ge fun h => hx (hS.mem_of_conductor_le h)
  have hcover : B ⊆ (P ×ˢ A).image fun t => t.1 - t.2 := fun g hg => by
    have hgn : g ∉ S := (Finset.mem_filter.1 hg).2
    let T := (Finset.range S.conductor).filter fun s => s ∈ S ∧ g + s ∉ S
    have hT : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := bound g hgn; omega), S.zero_mem, by simpa using hgn⟩⟩
    let m := T.max' hT
    obtain ⟨hm, hmS, hgm⟩ := Finset.mem_filter.1 (T.max'_mem hT)
    have hpk : peak S (g + m) := ⟨hgm, fun s hs hpos => by
      by_contra hbad
      have := T.le_max' (m + s) (Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by have := bound _ hbad; omega), S.add_mem hmS hs, by simpa [Nat.add_assoc] using hbad⟩)
      omega⟩
    exact Finset.mem_image.2 ⟨(g + m, m), Finset.mem_product.2 ⟨hP _ hpk, Finset.mem_filter.2 ⟨hm, hmS⟩⟩, by omega⟩
  have hcard : B.card ≤ P.card * A.card :=
    (Finset.card_le_card hcover).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hsum : A.card + B.card = S.conductor := by
    simpa [A, B] using (Finset.range S.conductor).card_filter_add_card_filter_not (· ∈ S)
  change S.conductor ≤ (P.card + 1) * A.card
  rw [Nat.add_mul, Nat.one_mul]; omega

end PeakCounting

/-- A gap whose sum with each positive semigroup element belongs to the semigroup. -/
abbrev peak (S : AddSubmonoid ℕ) (f : ℕ) : Prop := PeakCounting.peak S f

/-- Sammartano's Lemma 6 in terms of the positive Apéry set and its decomposable elements. -/
theorem wilf_of_few_decomposables {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (_hmpos : 0 < m) (_hm : m ∈ S) (A D : Finset ℕ)
    (hpeak : ∀ f, peak S f → f + m ∈ A)
    (hD : ∀ d ∈ D, ∃ a b, a ∈ A ∧ b ∈ A ∧ 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧
      d = a + b ∧ d - m ∉ S)
    (hcard : A.card + 1 = S.embeddingDim + D.card) (hsmall : D.card ≤ 2) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  classical
  let nonpeaks := A.filter fun a => ¬ ∃ f, peak S f ∧ f + m = a
  have split (d : ℕ) (hd : d ∈ D) : ∃ a ∈ nonpeaks, ∃ b ∈ nonpeaks, d = a + b := by
    obtain ⟨a, b, ha, hb, ha0, hb0, haS, hbS, hab, hgap⟩ := hD d hd
    have summand {x y : ℕ} (hx : x ∈ A) (hy : 0 < y) (hyS : y ∈ S)
        (he : d = x + y) : x ∈ nonpeaks := by
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      rintro ⟨f, hf, hfx⟩
      exact hgap ((show d - m = f + y by omega) ▸ hf.2 y hyS hy)
    exact ⟨a, summand ha hb0 hbS hab, b, summand hb ha0 haS (hab.trans (Nat.add_comm _ _)), hab⟩
  have hnonpeaks : D.card ≤ nonpeaks.card := by
    by_contra! hlt
    have hunique := Finset.card_le_one.mp (show nonpeaks.card ≤ 1 by omega)
    have hDone : D.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      obtain ⟨a, ha, b, hb, hxab⟩ := split x hx
      obtain ⟨c, hc, d, hd, hycd⟩ := split y hy
      rw [hxab, hycd, hunique a ha c hc, hunique b hb d hd]
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    obtain ⟨a, ha, _, _, _⟩ := split d hd
    have : 0 < nonpeaks.card := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  let P := (A \ nonpeaks).image (fun a => a - m)
  have cover (f : ℕ) (hf : peak S f) : f ∈ P := by
    refine Finset.mem_image.mpr ⟨f + m, Finset.mem_sdiff.mpr ⟨hpeak f hf, ?_⟩, by omega⟩
    intro hn
    exact (Finset.mem_filter.mp hn).2 ⟨f, hf, rfl⟩
  have hP : P.card ≤ (A \ nonpeaks).card := Finset.card_image_le
  have hpartition : (A \ nonpeaks).card + nonpeaks.card = A.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  exact (PeakCounting.count_peaks hS P cover).trans (Nat.mul_le_mul_right _ (by omega))

end WilfLargeEmbedding


/- Arithmetic for the conductor's complete blocks and its final partial block. -/

namespace WilfLargeEmbedding

private theorem quotient_bound {m L r x : ℕ} (hm : 0 < m) (hr : r ≤ m)
    (hx : x < L * m + r) : x / m ≤ L := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hm).mpr
  rw [Nat.succ_mul]
  omega

private theorem quotient_sum_bound {a b m L r : ℕ}
    (hr : r ≤ m) (h : a + b < L * m + r + m) :
    a / m + b / m ≤ L + 1 := by
  have ha := Nat.mod_add_div a m
  have hb := Nat.mod_add_div b m
  have hmul : (a / m + b / m) * m ≤ a + b := by
    rw [Nat.add_mul, Nat.mul_comm (a / m) m, Nat.mul_comm (b / m) m]
    omega
  by_contra! hn
  have hin : (L + 2) * m ≤ a + b :=
    (Nat.mul_le_mul_right m (show L + 2 ≤ a / m + b / m by omega)).trans hmul
  rw [Nat.add_mul] at hin
  omega

private theorem remainder_sum_lt_of_quotient_sum_eq {a b m L r : ℕ}
    (h : a + b < L * m + r + m) (hquot : a / m + b / m = L + 1) :
    a % m + b % m < r := by
  have ha := Nat.mod_add_div a m
  have hb := Nat.mod_add_div b m
  have he : a + b = a % m + b % m + (a / m + b / m) * m := by
    rw [Nat.add_mul, Nat.mul_comm (a / m) m, Nat.mul_comm (b / m) m]
    omega
  rw [hquot, Nat.add_mul, Nat.one_mul] at he
  omega

private theorem bound_from_two_full_counts {c e m r L n : ℕ}
    (hc : c = L * m + r) (hr : r ≤ m) (hlarge : m ≤ 2 * e)
    (hn : 2 * L + 2 ≤ n) : c ≤ e * n := calc
  c ≤ (L + 1) * m := by rw [hc, Nat.add_mul, Nat.one_mul]; omega
  _ ≤ (L + 1) * (2 * e) := Nat.mul_le_mul_left _ hlarge
  _ = e * (2 * L + 2) := by ring
  _ ≤ e * n := Nat.mul_le_mul_left _ hn

private theorem bound_from_two_counts_and_tail {c e m r L n : ℕ}
    (hc : c = L * m + r) (hlarge : m ≤ 2 * e)
    (hn : 2 * L + 1 ≤ n) (htail : r ≤ e ∨ (0 < L ∧ r ≤ e + 1 ∧ m + 1 ≤ 2 * e)) :
    c ≤ e * n := by
  have hupper : c ≤ L * (2 * e) + e := by
    rcases htail with he | ⟨hL, hr, hlarge'⟩
    · rw [hc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hlarge) he
    · calc
        c ≤ L * (m + 1) + e := by rw [hc, Nat.mul_add, Nat.mul_one]; omega
        _ ≤ L * (2 * e) + e := Nat.add_le_add_right (Nat.mul_le_mul_left _ hlarge') _
  calc
    c ≤ L * (2 * e) + e := hupper
    _ = e * (2 * L + 1) := by ring
    _ ≤ e * n := Nat.mul_le_mul_left _ hn

#print axioms quotient_sum_bound
#print axioms remainder_sum_lt_of_quotient_sum_eq
#print axioms bound_from_two_full_counts
#print axioms bound_from_two_counts_and_tail

end WilfLargeEmbedding


namespace WilfLargeEmbedding

open AddSubmonoid WilfNumericalSemigroupConjecture

private theorem pred_conductor_not_mem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hc : 0 < S.conductor) :
    S.conductor - 1 ∉ S := by
  intro hf
  have ht : ∀ x : ℕ, S.conductor - 1 ≤ x → x ∈ S := by
    intro x hfx
    by_cases hx : S.conductor ≤ x
    · exact hS.mem_of_conductor_le hx
    · exact (show S.conductor - 1 = x by omega) ▸ hf
  have hle : S.conductor ≤ S.conductor - 1 := Nat.sInf_le ht
  omega

private theorem wilf_with_many_decomposables {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hcpos : 0 < S.conductor)
    (hlarge : multiplicity S ≤ 2 * S.embeddingDim)
    (hDcard : 3 ≤ (decomposableApery S (multiplicity S)).card) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  classical
  let m := multiplicity S
  let c := S.conductor
  let e := S.embeddingDim
  let A := positiveApery S m
  let D := decomposableApery S m
  let L := (c - 1) / m
  let ρ := (c - 1) % m + 1
  change 0 < c at hcpos
  change m ≤ 2 * e at hlarge
  change 3 ≤ D.card at hDcard
  change c ≤ e * sporadicCount S
  have hm : 0 < m := (multiplicity_spec hS).1
  have hmS : m ∈ S := (multiplicity_spec hS).2
  have hρpos : 0 < ρ := by simp [ρ]
  have hρle : ρ ≤ m := Nat.succ_le_of_lt (Nat.mod_lt (c - 1) hm)
  have hc : c = L * m + ρ := by
    have hf := Nat.mod_add_div (c - 1) m
    change (c - 1) % m + m * L = c - 1 at hf
    dsimp only [ρ]
    rw [Nat.mul_comm L m]
    omega
  have fromA {x : ℕ} (hx : x ∈ A) : x ∈ apery S m :=
    (Finset.mem_erase.mp hx).2
  have memS {x : ℕ} (hx : x ∈ A) : x ∈ S := ((mem_positiveApery_iff hS).mp hx).2.1
  have pos {x : ℕ} (hx : x ∈ A) : 0 < x := ((mem_positiveApery_iff hS).mp hx).1
  have amin {x : ℕ} (hx : x ∈ A) : m ≤ x := multiplicity_le (pos hx) (memS hx)
  have nonzeroRem {x : ℕ} (hx : x ∈ A) : x % m ≠ 0 := by
    intro hz
    have he := residue_inj hm hmS (fromA hx) (zero_mem_apery hS hm) (by simpa using hz)
    exact (pos hx).ne' he
  have bound {x : ℕ} (hx : x ∈ apery S m) : x < c + m :=
    apery_lt hx
  have splits {d : ℕ} (hd : d ∈ D) : ∃ u v, u ∈ A ∧ v ∈ A ∧ d = u + v :=
    decomposable_apery_witness hS hd
  have DtoA {d : ℕ} (hd : d ∈ D) : d ∈ A := (Finset.mem_filter.mp hd).1
  have summandsBelow {d u v : ℕ} (hd : d ∈ D) (hu : u ∈ A) (hv : v ∈ A)
      (heq : d = u + v) : u < c ∧ v < c := by
    have hwidth := bound (fromA (DtoA hd))
    have hu' := amin hu
    have hv' := amin hv
    omega
  obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  obtain ⟨u₀, _, hu₀, _, _⟩ := splits hd₀
  let hA : A.Nonempty := ⟨u₀, hu₀⟩
  let a := A.min' hA
  have ha : a ∈ A := A.min'_mem hA
  have first_le {x : ℕ} (hx : x ∈ A) : a ≤ x := A.min'_le x hx
  obtain ⟨d₁, d₂, hd₁, hd₂, hne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < D.card)
  obtain ⟨d, hd, hdne⟩ : ∃ d, d ∈ D ∧ d ≠ a + a := by
    by_cases h : d₁ = a + a
    · exact ⟨d₂, hd₂, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨d₁, hd₁, h⟩
  obtain ⟨u, v, hu, hv, hduv⟩ := splits hd
  have hE : (A.erase a).Nonempty := by
    by_cases hua : u = a
    · have hva : v ≠ a := fun hva => hdne (by rw [hduv, hua, hva])
      exact ⟨v, Finset.mem_erase.mpr ⟨hva, hv⟩⟩
    · exact ⟨u, Finset.mem_erase.mpr ⟨hua, hu⟩⟩
  let b := (A.erase a).min' hE
  have hbE : b ∈ A.erase a := (A.erase a).min'_mem hE
  have hb : b ∈ A := (Finset.mem_erase.mp hbE).2
  have hab : a < b :=
    lt_of_le_of_ne (first_le hb) (Finset.mem_erase.mp hbE).1.symm
  have second_le {x : ℕ} (hx : x ∈ A) (hxa : x ≠ a) : b ≤ x :=
    (A.erase a).min'_le x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
  have hdbound := bound (fromA (DtoA hd))
  obtain ⟨huc, hvc⟩ := summandsBelow hd hu hv hduv
  have habwidth : a + b < c + m ∧ b < c := by
    by_cases hua : u = a
    · have hva : v ≠ a := fun hva => hdne (by rw [hduv, hua, hva])
      have hbv := second_le hv hva
      omega
    · have hbu := second_le hu hua
      have hav := first_le hv
      omega
  have hac : a < c := hab.trans habwidth.2
  have hbc := habwidth.2
  have han := nonzeroRem ha
  have hbn := nonzeroRem hb
  have hrem : a % m ≠ b % m :=
    fun heq => hab.ne (residue_inj hm hmS (fromA ha) (fromA hb) heq)
  have hqA : a / m ≤ L := quotient_bound hm hρle (hc ▸ hac)
  have hqB : b / m ≤ L := quotient_bound hm hρle (hc ▸ hbc)
  have hquot : a / m + b / m ≤ L + 1 :=
    quotient_sum_bound hρle (hc ▸ habwidth.1)
  by_cases hEq : a / m + b / m = L + 1
  · have hremSum := remainder_sum_lt_of_quotient_sum_eq (hc ▸ habwidth.1) hEq
    have hn := extendedColumns_count_le_sporadicCount hm hc hmS (memS ha) (memS hb)
      (by omega : a % m < ρ) (by omega : b % m < ρ) han hbn hrem
    exact bound_from_two_full_counts hc hρle hlarge (by omega)
  have hqsum : a / m + b / m ≤ L := by omega
  let B := threeColumns m L a b
  let T := sporadics S
  have hsub : B ⊆ T := threeColumns_subset_sporadics hm hc hρpos hmS (memS ha) (memS hb)
  have hBc : B.card = (L + 1) + (L - a / m) + (L - b / m) :=
    card_threeColumns hm han hbn hrem
  have hT : T.card = sporadicCount S := card_sporadics S
  by_cases hextra : ∃ x ∈ T, x ∉ B
  · have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr hextra)
    exact bound_from_two_full_counts hc hρle hlarge (by omega)
  have hbase : 2 * L + 1 ≤ sporadicCount S := by
    have hle := Finset.card_le_card hsub
    omega
  have onlyColumns {x : ℕ} (hx : x ∈ S) (hxc : x < c) : x ∈ B := by
    by_contra hnot
    have hxT : x ∈ T := mem_sporadics.mpr ⟨hxc, hx⟩
    exact hextra ⟨x, hxT, hnot⟩
  have onlyTwo {x : ℕ} (hx : x ∈ A) (hxc : x < c) : x = a ∨ x = b := by
    have hxB := onlyColumns (memS hx) hxc
    rcases mem_threeColumns_remainders hxB with h0 | h1 | h2
    · exact ((nonzeroRem hx) h0).elim
    · exact Or.inl (residue_inj hm hmS (fromA hx) (fromA ha) h1)
    · exact Or.inr (residue_inj hm hmS (fromA hx) (fromA hb) h2)
  have rem_large {x : ℕ} (hx : x ∈ A) (hq : x / m ≤ L) : ρ ≤ x % m := by
    by_contra! hr
    let y := (L - x / m) * m + x
    have hy : y = L * m + x % m := by
      have h := Nat.mod_add_div x m
      have hmul := congrArg (· * m) (Nat.sub_add_cancel hq)
      rw [Nat.add_mul, Nat.mul_comm (x / m) m] at hmul
      dsimp only [y]
      omega
    have hmulMem : (L - x / m) * m ∈ S := by
      simpa [nsmul_eq_mul] using S.nsmul_mem hmS (L - x / m)
    have hyS : y ∈ S := S.add_mem hmulMem (memS hx)
    have hyB := onlyColumns hyS (by omega)
    rcases mem_threeColumns_tail hm hyB with hlt | hz
    · omega
    · have heq : y % m = x % m := by simp [y, Nat.add_mod]
      exact nonzeroRem hx (heq.symm.trans hz)
  have haρ := rem_large ha hqA
  have hbρ := rem_large hb hqB
  have harlt := Nat.mod_lt a hm
  have hbrlt := Nat.mod_lt b hm
  have hρm : ρ + 2 ≤ m := by omega
  let paired : Finset ℕ := {a + a, a + b, b + b}
  have hDsub : D ⊆ paired := by
    intro d hd
    obtain ⟨u, v, hu, hv, hduv⟩ := splits hd
    obtain ⟨huc, hvc⟩ := summandsBelow hd hu hv hduv
    rcases onlyTwo hu huc with rfl | rfl <;> rcases onlyTwo hv hvc with rfl | rfl
    · simp [paired, hduv]
    · simp [paired, hduv]
    · simp [paired, hduv, Nat.add_comm b a]
    · simp [paired, hduv]
  have hPairCard : paired.card = 3 := by
    have h₁ : a + a ≠ a + b := by omega
    have h₂ : a + a ≠ b + b := by omega
    have h₃ : a + b ≠ b + b := by omega
    have hfirst : a + a ∉ ({a + b, b + b} : Finset ℕ) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro h₁ h₂
    have hsecond : a + b ∉ ({b + b} : Finset ℕ) := by
      simpa only [Finset.mem_singleton] using h₃
    change ({a + a, a + b, b + b} : Finset ℕ).card = 3
    rw [Finset.card_insert_of_notMem hfirst,
      Finset.card_insert_of_notMem hsecond, Finset.card_singleton]
  have hDE : D = paired :=
    Finset.eq_of_subset_of_card_le hDsub (by omega)
  have hDim : m = e + 3 := by
    have haCard := positiveApery_card hS hm hmS
    have hpart := decomposable_card hS
    change A.card + 1 = m at haCard
    change A.card + 1 = e + D.card at hpart
    have hdcard : D.card = 3 := by rw [hDE, hPairCard]
    omega
  apply bound_from_two_counts_and_tail hc hlarge hbase
  by_cases htail : ρ ≤ e
  · exact Or.inl htail
  have he3 : 3 ≤ e := by omega
  by_cases he : e = 3
  · have hm6 : m = 6 := by omega
    have hρ4 : ρ = 4 := by omega
    have hres : (a % m = 4 ∧ b % m = 5) ∨ (a % m = 5 ∧ b % m = 4) := by omega
    have hsumres : (a + b) % m = 3 := by
      rw [Nat.add_mod]
      rcases hres with ⟨ha₄, hb₅⟩ | ⟨ha₅, hb₄⟩
      · rw [ha₄, hb₅, hm6]
      · rw [ha₅, hb₄, hm6]
    have hfres : (c - 1 + m) % m = 3 := by
      rw [hm6] at hc ⊢
      omega
    have hf : c - 1 ∉ S := pred_conductor_not_mem hS hcpos
    have hcmax : c - 1 + m ∈ apery S m := by
      apply (mem_apery_iff hS).mpr
      refine ⟨hS.mem_of_conductor_le (by change c ≤ c - 1 + m; omega), Or.inr ?_⟩
      simpa only [Nat.add_sub_cancel] using hf
    have hsumD : a + b ∈ D := by rw [hDE]; simp [paired]
    have htwiceD : b + b ∈ D := by rw [hDE]; simp [paired]
    have heq := residue_inj hm hmS (fromA (DtoA hsumD)) hcmax (hsumres.trans hfres.symm)
    have hb2 := bound (fromA (DtoA htwiceD))
    exfalso
    omega
  · right
    have hqa : 1 ≤ a / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using amin ha)
    exact ⟨by omega, by omega, by omega⟩

end WilfLargeEmbedding


namespace WilfLargeEmbedding

open AddSubmonoid WilfNumericalSemigroupConjecture

/-- Sammartano's large embedding dimension theorem with the native Wilf invariants. -/
theorem wilf_of_multiplicity_le_twice_embeddingDim {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup)
    (hlarge : multiplicity S ≤ 2 * S.embeddingDim) :
    S.conductor ≤ S.embeddingDim * sporadicCount S := by
  classical
  by_cases hc : S.conductor = 0
  · simp [hc]
  let m := multiplicity S
  let A := positiveApery S m
  let D := decomposableApery S m
  have hm : 0 < m := (multiplicity_spec hS).1
  have hmS : m ∈ S := (multiplicity_spec hS).2
  by_cases hsmall : D.card ≤ 2
  · apply wilf_of_few_decomposables hS hm hmS A D ?_ ?_ (decomposable_card hS) hsmall
    · intro f hf
      apply (mem_positiveApery_iff hS).mpr
      refine ⟨by omega, hf.2 m hmS hm, Or.inr ?_⟩
      simpa only [Nat.add_sub_cancel] using hf.1
    · intro d hd
      obtain ⟨a, b, ha, hb, hab⟩ := decomposable_apery_witness hS hd
      have hpa := (mem_positiveApery_iff hS).mp ha
      have hpb := (mem_positiveApery_iff hS).mp hb
      have hpa' : m ≤ a := multiplicity_le hpa.1 hpa.2.1
      have hpos := (mem_positiveApery_iff hS).mp ((Finset.mem_filter.mp hd).1)
      exact ⟨a, b, ha, hb, hpa.1, hpb.1, hpa.2.1, hpb.2.1, hab,
        hpos.2.2.resolve_left (by omega)⟩
  · exact wilf_with_many_decomposables hS (Nat.pos_of_ne_zero hc) hlarge
      (Nat.lt_of_not_ge hsmall)

/-- The actual merged low-embedding leaf, after removing the known large-embedding range. -/
theorem large_multiplicity_leaf_from_complement
    (remaining : ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
      2 * S.embeddingDim < multiplicity S →
      S.conductor ≤ S.embeddingDim * sporadicCount S) :
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.H2 := by
  intro S hS _
  rcases le_or_gt (multiplicity S) (2 * S.embeddingDim) with h | h
  · exact wilf_of_multiplicity_le_twice_embeddingDim hS h
  · exact remaining S hS h

/-- The remaining range is equivalent to the actual merged R2.H2. -/
theorem large_multiplicity_leaf_iff_complement :
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.H2 ↔
      ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
        2 * S.embeddingDim < multiplicity S →
        S.conductor ≤ S.embeddingDim * sporadicCount S := by
  constructor
  · intro h S hS hm
    exact h S hS (show S.embeddingDim < multiplicity S by omega)
  · exact large_multiplicity_leaf_from_complement

#print axioms wilf_of_few_decomposables
#print axioms wilf_with_many_decomposables
#print axioms wilf_of_multiplicity_le_twice_embeddingDim
#print axioms large_multiplicity_leaf_from_complement
#print axioms large_multiplicity_leaf_iff_complement

end WilfLargeEmbedding
