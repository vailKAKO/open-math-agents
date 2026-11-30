import WilfLargeEmbedding

/-! Native examples and finite certificates for the independent review. -/

open AddSubmonoid WilfLargeEmbedding WilfNumericalSemigroupConjecture
namespace WilfReviewExamples

private theorem finite_complement {S : AddSubmonoid ℕ} {c : ℕ}
    (tail : ∀ n, c ≤ n → n ∈ S) : S.IsNumericalSemigroup := by
  apply (Set.finite_Iio c).subset
  intro n hn
  exact lt_of_not_ge (fun h => hn (tail n h))

private theorem exact_conductor {S : AddSubmonoid ℕ} {c : ℕ} (hc : 0 < c)
    (tail : ∀ n, c ≤ n → n ∈ S) (gap : c - 1 ∉ S) : S.conductor = c := by
  apply le_antisymm (Nat.sInf_le (s := {k : ℕ | ∀ n, k ≤ n → n ∈ S}) tail)
  change c ≤ sInf {k : ℕ | ∀ n : ℕ, k ≤ n → n ∈ S}
  apply le_csInf (s := {k : ℕ | ∀ n : ℕ, k ≤ n → n ∈ S}) ⟨c, tail⟩
  intro k hk
  by_contra! h
  exact gap (hk (c - 1) (by omega))

private theorem exact_multiplicity {S : AddSubmonoid ℕ} {m : ℕ} (hm : 0 < m) (hmS : m ∈ S)
    (lower : ∀ x, 0 < x → x ∈ S → m ≤ x) : multiplicity S = m := by
  apply le_antisymm (Nat.sInf_le (s := {x : ℕ | 0 < x ∧ x ∈ S}) ⟨hm, hmS⟩)
  exact le_csInf ⟨m, hm, hmS⟩ (fun x hx => lower x hx.1 hx.2)

theorem all_naturals : (⊤ : AddSubmonoid ℕ).IsNumericalSemigroup ∧
    multiplicity ⊤ = 1 ∧ conductor ⊤ = 0 ∧ embeddingDim ⊤ = 1 ∧ sporadicCount ⊤ = 0 := by
  have hm : multiplicity ⊤ = 1 := exact_multiplicity (by decide) (by trivial) (fun _ h _ => h)
  simp [hm, sporadicCount]

def ordinary (m : ℕ) : AddSubmonoid ℕ where
  carrier := {x | x = 0 ∨ m ≤ x}
  zero_mem' := Or.inl rfl
  add_mem' := by intro a b ha hb; change a = 0 ∨ m ≤ a at ha; change b = 0 ∨ m ≤ b at hb; change a + b = 0 ∨ m ≤ a + b; omega

theorem ordinary_family (m : ℕ) (hm : 2 ≤ m) :
    (ordinary m).IsNumericalSemigroup ∧ multiplicity (ordinary m) = m ∧
    (ordinary m).conductor = m ∧ (ordinary m).embeddingDim = m ∧
    sporadicCount (ordinary m) = 1 := by
  classical
  have hmem (x : ℕ) : x ∈ ordinary m ↔ x = 0 ∨ m ≤ x := Iff.rfl
  have tail (x : ℕ) (hx : m ≤ x) : x ∈ ordinary m := (hmem x).2 (Or.inr hx)
  have hc := exact_conductor (S := ordinary m) (by omega : 0 < m) tail (by rw [hmem]; omega)
  refine ⟨finite_complement tail, exact_multiplicity (by omega) (tail m le_rfl)
    (by intro x hx hS; rw [hmem] at hS; omega), hc, ?_, ?_⟩
  · let atoms := {x : ℕ | 0 < x ∧ x ∈ ordinary m ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        a ∈ ordinary m ∧ b ∈ ordinary m ∧ x = a + b}
    have atoms_eq : atoms = Set.Ico m (2*m) := by
      ext x
      change (0 < x ∧ x ∈ ordinary m ∧ ¬ _) ↔ m ≤ x ∧ x < 2*m
      constructor
      · rintro ⟨hx, hxS, h⟩
        have hx' := (hmem x).1 hxS
        refine ⟨by omega, ?_⟩
        by_contra! hbig
        exact h ⟨m, x-m, by omega, by omega, tail m le_rfl, tail _ (by omega), by omega⟩
      · rintro ⟨hx, hu⟩
        refine ⟨by omega, tail _ hx, ?_⟩
        rintro ⟨a,b,ha,hb,haS,hbS,hadd⟩
        rw [hmem] at haS hbS
        omega
    change atoms.ncard = m
    rw [atoms_eq, Set.ncard_Ico_nat]
    omega
  · have left : (Finset.range m).filter (· ∈ ordinary m) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hmem]
      omega
    simp [sporadicCount, hc, left]

def table (left : Finset ℕ) (c : ℕ) (hz : 0 ∈ left)
    (closed : ∀ a b : ↥left, a.val + b.val ∈ left ∨ c ≤ a.val + b.val) : AddSubmonoid ℕ where
  carrier := {x | x ∈ left ∨ c ≤ x}
  zero_mem' := Or.inl hz
  add_mem' := by
    intro a b ha hb
    change a + b ∈ left ∨ c ≤ a+b
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · exact closed ⟨a, ha⟩ ⟨b, hb⟩
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)

private def atomWindow (left : Finset ℕ) (c m : ℕ) : Finset ℕ :=
  (Finset.range (c+m)).filter fun x => 0 < x ∧ (x ∈ left ∨ c ≤ x) ∧
    ∀ a : Fin x, 0 < a.val → (a.val ∈ left ∨ c ≤ a.val) → ¬ (x-a.val ∈ left ∨ c ≤ x-a.val)

private def aperyWindow (left : Finset ℕ) (c m : ℕ) : Finset ℕ :=
  (Finset.range (c+m)).filter fun x => (x ∈ left ∨ c ≤ x) ∧ (x < m ∨ ¬(x-m ∈ left ∨ c ≤ x-m))

private theorem table_facts (left : Finset ℕ) (c m : ℕ) (hz : 0 ∈ left)
    (closed : ∀ a b : ↥left, a.val + b.val ∈ left ∨ c ≤ a.val + b.val)
    (hm : 0 < m) (hmc : m ≤ c) (hmemM : m ∈ left ∨ c ≤ m)
    (lower : ∀ x : ↥left, x.val = 0 ∨ m ≤ x.val)
    (hgap : c - 1 ∉ left) (hleft : ∀ x : ↥left, x.val < c) :
    let S := table left c hz closed
    S.IsNumericalSemigroup ∧ multiplicity S = m ∧ S.conductor = c ∧
    S.embeddingDim = (atomWindow left c m).card ∧ sporadicCount S = left.card ∧
    apery S m = aperyWindow left c m := by
  classical
  intro S
  have mem (x : ℕ) : x ∈ S ↔ x ∈ left ∨ c ≤ x := Iff.rfl
  have tail (x : ℕ) (hx : c ≤ x) : x ∈ S := (mem x).2 (Or.inr hx)
  have hc := exact_conductor (S := S) (c := c) (by omega) tail
    (by rw [mem]; exact not_or.mpr ⟨hgap, by omega⟩)
  refine ⟨finite_complement tail, exact_multiplicity hm ((mem m).2 hmemM) ?_, hc, ?_, ?_, ?_⟩
  · intro x hx hS
    rcases (mem x).1 hS with h | h
    · have choice : x = 0 ∨ m ≤ x := lower ⟨x,h⟩
      exact choice.resolve_left hx.ne'
    · omega
  · let atoms := {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a+b}
    have eq : atoms = ↑(atomWindow left c m) := by
      ext x
      change (0 < x ∧ x ∈ S ∧ ¬ _) ↔ x ∈ atomWindow left c m
      simp only [atomWindow, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hx,hxS,h⟩
        refine ⟨?_, hx, (mem x).1 hxS, ?_⟩
        · by_contra! hbig
          exact h ⟨m,x-m,hm,by omega,(mem m).2 hmemM,tail _ (by omega),by omega⟩
        · intro a ha haS hbS
          exact h ⟨a.val,x-a.val,ha,by have := a.isLt; omega,(mem _).2 haS,(mem _).2 hbS,
            by have := a.isLt; omega⟩
      · rintro ⟨_, hx, hxS, h⟩
        refine ⟨hx, (mem x).2 hxS, ?_⟩
        rintro ⟨a,b,ha,hb,haS,hbS,hs⟩
        have hn := h ⟨a,by omega⟩ ha ((mem _).1 haS)
        exact hn ((show x - a = b by omega) ▸ (mem b).1 hbS)
    change atoms.ncard = _
    rw [eq, Set.ncard_coe_finset]
  · have left_eq : (Finset.range c).filter (· ∈ S) = left := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, mem]
      exact ⟨fun ⟨hlt,h⟩ => h.resolve_right (by omega), fun hx => ⟨hleft ⟨x,hx⟩, Or.inl hx⟩⟩
    simp [sporadicCount, hc, left_eq]
  · ext x
    simp only [apery, aperyWindow, hc, Finset.mem_filter, mem]


private def few_two_decomposableLeft : Finset ℕ := {0, 4, 5, 8, 9, 10}

theorem few_two_decomposable :
    let S := table few_two_decomposableLeft 12 (by decide) (by decide)
    S.IsNumericalSemigroup ∧ multiplicity S = 4 ∧ S.conductor = 12 ∧ S.embeddingDim = 2 ∧
      sporadicCount S = 6 ∧ apery S 4 = {0, 5, 10, 15} := by
  obtain ⟨hS,hm,hc,he,hn,hA⟩ := table_facts few_two_decomposableLeft 12 4 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hS,hm,hc,he.trans (by decide),hn.trans (by decide),hA.trans (by decide)⟩

private def quotient_equalLeft : Finset ℕ := {0, 6, 7, 12, 13, 14, 16}

theorem quotient_equal :
    let S := table quotient_equalLeft 18 (by decide) (by decide)
    S.IsNumericalSemigroup ∧ multiplicity S = 6 ∧ S.conductor = 18 ∧ S.embeddingDim = 3 ∧
      sporadicCount S = 7 ∧ apery S 6 = {0, 7, 14, 21, 16, 23} := by
  obtain ⟨hS,hm,hc,he,hn,hA⟩ := table_facts quotient_equalLeft 18 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hS,hm,hc,he.trans (by decide),hn.trans (by decide),hA.trans (by decide)⟩

private def strict_extraLeft : Finset ℕ := {0, 6, 7, 8, 12, 13, 14, 15, 16}

theorem strict_extra :
    let S := table strict_extraLeft 18 (by decide) (by decide)
    S.IsNumericalSemigroup ∧ multiplicity S = 6 ∧ S.conductor = 18 ∧ S.embeddingDim = 3 ∧
      sporadicCount S = 9 ∧ apery S 6 = {0, 7, 8, 15, 16, 23} := by
  obtain ⟨hS,hm,hc,he,hn,hA⟩ := table_facts strict_extraLeft 18 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hS,hm,hc,he.trans (by decide),hn.trans (by decide),hA.trans (by decide)⟩

private def strict_no_extraLeft : Finset ℕ := {0, 7, 9, 10, 14}

theorem strict_no_extra :
    let S := table strict_no_extraLeft 16 (by decide) (by decide)
    S.IsNumericalSemigroup ∧ multiplicity S = 7 ∧ S.conductor = 16 ∧ S.embeddingDim = 4 ∧
      sporadicCount S = 5 ∧ apery S 7 = {0, 22, 9, 10, 18, 19, 20} := by
  obtain ⟨hS,hm,hc,he,hn,hA⟩ := table_facts strict_no_extraLeft 16 7 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hS,hm,hc,he.trans (by decide),hn.trans (by decide),hA.trans (by decide)⟩

private def complementLeft : Finset ℕ := {0, 5, 6, 10, 11, 12, 15, 16, 17, 18}

theorem complement :
    let S := table complementLeft 20 (by decide) (by decide)
    S.IsNumericalSemigroup ∧ multiplicity S = 5 ∧ S.conductor = 20 ∧ S.embeddingDim = 2 ∧
      sporadicCount S = 10 ∧ apery S 5 = {0, 6, 12, 18, 24} := by
  obtain ⟨hS,hm,hc,he,hn,hA⟩ := table_facts complementLeft 20 5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hS,hm,hc,he.trans (by decide),hn.trans (by decide),hA.trans (by decide)⟩

#print axioms all_naturals
#print axioms ordinary_family
#print axioms few_two_decomposable
#print axioms quotient_equal
#print axioms strict_extra
#print axioms strict_no_extra
#print axioms complement

private def tailBoundaryLeft : Finset ℕ := {0, 7, 11, 12, 14}

theorem sparse_tail_at_e :
    let S := table tailBoundaryLeft 18 (by decide) (by decide)
    S.IsNumericalSemigroup ∧ multiplicity S = 7 ∧ S.conductor = 18 ∧ S.embeddingDim = 4 ∧
      sporadicCount S = 5 ∧ apery S 7 = {0, 11, 12, 20, 22, 23, 24} := by
  obtain ⟨hS,hm,hc,he,hn,hA⟩ := table_facts tailBoundaryLeft 18 7 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hS,hm,hc,he.trans (by decide),hn.trans (by decide),hA.trans (by decide)⟩

#print axioms sparse_tail_at_e

theorem column_examples :
    threeColumns 6 2 7 14 = {0, 6, 7, 12} ∧
    extendedColumns 6 2 7 14 = {0, 6, 7, 12, 13, 14} ∧
    threeColumns 6 2 7 8 = {0, 6, 7, 8, 12} ∧
    threeColumns 7 2 9 10 = {0, 7, 9, 10, 14} ∧
    threeColumns 7 2 11 12 = {0, 7, 11, 12, 14} := by decide

#print axioms column_examples

end WilfReviewExamples
