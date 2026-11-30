import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic

/-!
# Rank bounds from the order of a finite group

Each generator adjoined outside the subgroup generated so far at least doubles its order.
This gives a uniform sublinear rank estimate for groups with the stated order bound.
-/

namespace Unit19GeneratorBounds

universe u

private theorem card_mul_two_le_of_lt {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (h : H < K) : Nat.card H * 2 ≤ Nat.card K := by
  have hi : 2 ≤ (H.subgroupOf K).index :=
    (H.subgroupOf K).one_lt_index_of_ne_top (fun e ↦ h.not_ge (Subgroup.subgroupOf_eq_top.mp e))
  calc
    Nat.card H * 2 = Nat.card (H.subgroupOf K) * 2 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.le).toEquiv]
    _ ≤ Nat.card (H.subgroupOf K) * (H.subgroupOf K).index := Nat.mul_le_mul_left _ hi
    _ = Nat.card K := (H.subgroupOf K).card_mul_index

/-- A finite group has a generating set whose size is at most the base-two logarithm
of the group's order. -/
theorem exists_generators (G : Type*) [Group G] [Finite G] :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ 2 ^ S.card ≤ Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  let good := Finset.univ.filter (fun S : Finset G ↦
    2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G)))
  have mem_good (S : Finset G) : S ∈ good ↔
      2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G)) := by simp [good]
  have hne : good.Nonempty := ⟨∅, (mem_good ∅).2 (by simp)⟩
  obtain ⟨S, hS, hmax⟩ := good.exists_max_image Finset.card hne
  have hsize := (mem_good S).1 hS
  have hgen : Subgroup.closure (S : Set G) = ⊤ := by
    apply (Subgroup.eq_top_iff' _).2
    intro x
    by_contra hx
    have hxS : x ∉ S := fun h ↦ hx (Subgroup.subset_closure h)
    have hlt : Subgroup.closure (S : Set G) < Subgroup.closure (↑(insert x S) : Set G) := by
      refine lt_iff_le_not_ge.mpr ⟨Subgroup.closure_mono ?_, ?_⟩
      · exact_mod_cast Finset.subset_insert x S
      · intro h
        exact hx (h (Subgroup.subset_closure (Finset.mem_insert_self x S)))
    have hi : insert x S ∈ good := by
      apply (mem_good _).2
      rw [Finset.card_insert_of_notMem hxS, pow_succ]
      exact (Nat.mul_le_mul_right 2 hsize).trans (card_mul_two_le_of_lt hlt)
    have hbad := hmax _ hi
    rw [Finset.card_insert_of_notMem hxS] at hbad
    omega
  exact ⟨S, hgen, by simpa only [hgen, Subgroup.card_top] using hsize⟩

/-- The order of a finite group is at least two raised to its minimum generator count. -/
theorem two_pow_rank_le_card (G : Type*) [Group G] [Finite G] :
    2 ^ Group.rank G ≤ Nat.card G := by
  obtain ⟨S, hgen, hcard⟩ := exists_generators G
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Group.rank_le hgen)).trans hcard

/-- The degree order bound gives a sublinear rank estimate, uniformly over finite groups. -/
theorem exists_rank_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (n : ℕ) (G : Type u) [Group G] [Finite G],
      C ≤ n → 2 ≤ n → Nat.card G ≤ n ^ (Nat.log 2 n + 1) → (Group.rank G : ℝ) ≤ ε * n := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ≥ N, (k : ℝ) ^ 2 / 2 ^ k < ε / 2 :=
    Filter.eventually_atTop.1
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).eventually
        (gt_mem_nhds (half_pos hε)))
  refine ⟨2 ^ N, ?_⟩
  intro n G _ _ hn hn₂ horder
  let k := Nat.log 2 n + 1
  have hNk : N ≤ k := (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)
  have hnupper : n ≤ 2 ^ k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hrank : Group.rank G ≤ k ^ 2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      2 ^ Group.rank G ≤ Nat.card G := two_pow_rank_le_card G
      _ ≤ n ^ k := horder
      _ ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left hnupper _
      _ = 2 ^ (k ^ 2) := by rw [← pow_mul, pow_two]
  have hpow : (2 : ℝ) ^ k ≤ n * 2 := by
    have h := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (show n ≠ 0 by omega))
    dsimp [k]
    rw [pow_succ]
    exact_mod_cast h
  calc
    (Group.rank G : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hrank
    _ ≤ ε / 2 * 2 ^ k := ((div_lt_iff₀ (by positivity)).mp (hN k hNk)).le
    _ ≤ ε / 2 * (n * 2) := mul_le_mul_of_nonneg_left hpow (half_pos hε).le
    _ = ε * n := by ring

end Unit19GeneratorBounds

#print axioms Unit19GeneratorBounds.exists_generators
#print axioms Unit19GeneratorBounds.two_pow_rank_le_card
#print axioms Unit19GeneratorBounds.exists_rank_threshold
