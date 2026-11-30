import PairCounts
import PrimePairSieveDonor

/-!
# Uniform upper bound for actual prime collisions in the Erdős 912 quotient tail

The all-pair Selberg bound is the quantified estimate
Erdos884.prime_pairs_bound from the merged Selfridge variant. The source
credits Daniel Larsen, Jake Mallen and Arend Mellendijk. Erdős, *Miscellaneous
problems in number theory* (1982), Theorem 1, uses a short-gap pair estimate
in the original problem.
-/

open Filter Finset Erdos912WindowMoments

namespace Erdos912PrimeCollisionTail

theorem scale_pos_of_one_lt {n : ℕ} (hn : 1 < n) : 0 < scale n := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (Real.log_pos h))

theorem scale_sq_mul_log (n : ℕ) (hL : 0 < Real.log n) :
    scale n ^ 2 * Real.log n = (n : ℝ) := by
  apply (eq_div_iff hL.ne').mp
  exact Real.sq_sqrt (by positivity)

private noncomputable def pairEndpoint (a : ℝ) (n : ℕ) : ℝ :=
  scale n * Real.log n / a

private theorem endpoint_bound {n j p : ℕ} {a : ℝ}
    (ha : 0 < a) (hy : 0 < scale n) (hL : 0 < Real.log n)
    (hj : a * scale n < (j : ℝ)) (hp : 0 < p) (hquot : n / p = j) :
    (p : ℝ) ≤ pairEndpoint a n := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hmul : (j : ℝ) * p ≤ n := by
    rw [← hquot]
    exact_mod_cast Nat.div_mul_le_self n p
  have hpa : (p : ℝ) * a * scale n < (scale n * Real.log n) * scale n := by
    calc
      _ = a * scale n * p := by ring
      _ < (j : ℝ) * p := mul_lt_mul_of_pos_right hj hp'
      _ ≤ (n : ℝ) := hmul
      _ = scale n ^ 2 * Real.log n := (scale_sq_mul_log n hL).symm
      _ = _ := by ring
  exact (le_div_iff₀ ha).mpr ((mul_lt_mul_iff_left₀ hy).mp hpa).le

private theorem gap_lt {n j p q : ℕ} {a : ℝ}
    (hn : 0 < n) (hL : 0 < Real.log n) (hp : 0 < p) (hq : 0 < q)
    (hpj : n / p = j) (hqj : n / q = j)
    (hpt : (p : ℝ) ≤ pairEndpoint a n) (hqt : (q : ℝ) ≤ pairEndpoint a n) :
    (q : ℝ) - p < Real.log n / a ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hhi : (n : ℝ) / p < (j : ℝ) + 1 := by
    apply (div_lt_iff₀ hp').mpr
    rw [← hpj]
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (n / p))
  have hlo : (j : ℝ) ≤ (n : ℝ) / q := by
    apply (le_div_iff₀ hq').mpr
    rw [← hqj]
    exact_mod_cast Nat.div_mul_le_self n q
  have hdist : (n : ℝ) / p - (n : ℝ) / q < 1 := by linarith
  apply (mul_lt_mul_iff_left₀ hn').mp
  calc
    ((q : ℝ) - p) * n = ((n : ℝ) / p - (n : ℝ) / q) * ((p : ℝ) * q) := by field_simp
    _ < 1 * ((p : ℝ) * q) := mul_lt_mul_of_pos_right hdist (mul_pos hp' hq')
    _ ≤ pairEndpoint a n ^ 2 := by
      rw [one_mul, pow_two]
      exact mul_le_mul hpt hqt hq'.le (hp'.le.trans hpt)
    _ = Real.log n / a ^ 2 * (scale n ^ 2 * Real.log n) := by
      unfold pairEndpoint
      rw [div_pow]
      ring
    _ = _ := by rw [scale_sq_mul_log n hL]

private def sievePairs (X H : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 X ×ˢ Icc 1 X).filter
    fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 < pq.2 ∧ pq.2 - pq.1 ≤ H

private noncomputable def tailPairs (a : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (tailBins a n).biUnion fun j => orderedPairs (primeFibre n j)

private theorem tail_pair_to_sieve {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a)
    {pq : ℕ × ℕ} (hpq : pq ∈ tailPairs a n) :
    pq ∈ sievePairs ⌊9 * pairEndpoint a n⌋₊ ⌊Real.log n / a ^ 2⌋₊ ∧
    Real.sqrt (n : ℝ) < pairEndpoint a n ∧ 2 ≤ ⌊Real.log n / a ^ 2⌋₊ := by
  rcases pq with ⟨p, q⟩
  obtain ⟨j, hj, hpq⟩ := mem_biUnion.mp hpq
  obtain ⟨hmem, hlt⟩ := mem_filter.mp hpq
  obtain ⟨hp, hq⟩ := mem_product.mp hmem
  obtain ⟨_, hpp, hpsq, hpj⟩ := mem_primeFibre_iff.mp hp
  obtain ⟨_, hqp, hqsq, hqj⟩ := mem_primeFibre_iff.mp hq
  have hn1 : 1 < n := by omega
  have hn1' : (1 : ℝ) < n := by exact_mod_cast hn1
  have hy := scale_pos_of_one_lt hn1
  have hL := Real.log_pos hn1'
  have hj' := (mem_filter.mp hj).2
  have hpt := endpoint_bound ha hy hL hj' hpp.pos hpj
  have hqt := endpoint_bound ha hy hL hj' hqp.pos hqj
  have ht : 0 < pairEndpoint a n := div_pos (mul_pos hy hL) ha
  have hgap := gap_lt (by omega : 0 < n) hL hpp.pos hqp.pos hpj hqj hpt hqt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hpsq
    omega
  have hq2 : q ≠ 2 := by
    rintro rfl
    norm_num at hqsq
    omega
  have hge2 : 2 ≤ q - p := by
    have hpodd := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
    have hqodd := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
    omega
  have hgapFloor : q - p ≤ ⌊Real.log n / a ^ 2⌋₊ := by
    apply Nat.le_floor
    exact (by simpa [Nat.cast_sub hlt.le] using hgap.le)
  have hroot : Real.sqrt (n : ℝ) < (p : ℝ) := by
    apply (Real.sqrt_lt' (by exact_mod_cast hpp.pos : 0 < (p : ℝ))).mpr
    exact_mod_cast (show n < p ^ 2 by simpa [pow_two] using hpsq)
  have h9 : pairEndpoint a n ≤ 9 * pairEndpoint a n := by linarith
  exact ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hpp.one_lt.le, Nat.le_floor (hpt.trans h9)⟩,
      mem_Icc.mpr ⟨hqp.one_lt.le, Nat.le_floor (hqt.trans h9)⟩⟩,
    hpp, hqp, hlt, hgapFloor⟩, hroot.trans_le hpt, hge2.trans hgapFloor⟩

theorem tailCollision_eq_zero_of_short_gap {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : 0 < a)
    (hshort : Real.log n / a ^ 2 < 2) : tailCollision a n = 0 := by
  have hempty : tailPairs a n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hD := (tail_pair_to_sieve hn ha hx).2.2
    have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    exact (not_lt_of_ge hD)
      ((Nat.floor_lt (div_nonneg hL (sq_nonneg a))).mpr (by simpa using hshort))
  rw [tailCollision, second_moment_eq_pairs]
  change ((tailPairs a n).card : ℝ) / scale n = 0
  rw [hempty, card_empty, Nat.cast_zero, zero_div]

/-- The eventual threshold depends on the lower bound a₀ and is uniform in a ≥ a₀. -/
theorem uniform_tail_collision_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a₀ : ℝ, 0 < a₀ →
      ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, a₀ ≤ a → tailCollision a n ≤ C / a ^ 3 := by
  obtain ⟨C, hC, T, hT, hsieve⟩ := Erdos884.prime_pairs_bound
  have hCpos : 0 < C := by linarith
  refine ⟨4 * C, by positivity, ?_⟩
  intro a₀ ha₀
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hlog.eventually_ge_atTop (4 / a₀ ^ 2), hcast.eventually_ge_atTop (T ^ 2),
    eventually_ge_atTop (4 : ℕ)] with n hL hTn hn
  intro a ha
  have hapos : 0 < a := ha₀.trans_le ha
  have hn1 : 1 < n := by omega
  have hn1' : (1 : ℝ) < n := by exact_mod_cast hn1
  have hLpos := Real.log_pos hn1'
  have hy := scale_pos_of_one_lt hn1
  let L := Real.log (n : ℝ)
  let t := pairEndpoint a n
  let D := ⌊L / a ^ 2⌋₊
  have ht : 0 < t := div_pos (mul_pos hy hLpos) hapos
  rw [tailCollision, second_moment_eq_pairs]
  change ((tailPairs a n).card : ℝ) / scale n ≤ 4 * C / a ^ 3
  by_cases hne : (tailPairs a n).Nonempty
  · obtain ⟨pq, hpq⟩ := hne
    obtain ⟨_, hrt, hD2⟩ := tail_pair_to_sieve hn hapos hpq
    have hTt : T ≤ t :=
      ((Real.le_sqrt (by linarith) (by positivity)).mpr hTn).trans hrt.le
    have hlogt : L / 2 ≤ Real.log t := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr (by positivity : 0 < (n : ℝ))) hrt.le
      simpa [L, Real.log_sqrt (by positivity : 0 ≤ (n : ℝ))] using h
    have hlogtpos : 0 < Real.log t := by linarith
    have hsq : (L / 2) ^ 2 ≤ (Real.log t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogt 2
    have hDle : (D : ℝ) ≤ L / a ^ 2 := Nat.floor_le (by positivity)
    have hLa : 4 / a ^ 2 ≤ L := by
      have hpow : a₀ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha₀.le ha 2
      exact (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ha₀) hpow).trans hL
    have hmass : L / a ^ 2 ≤ (L / 2) ^ 2 := by
      calc
        L / a ^ 2 = (L * (4 / a ^ 2)) / 4 := by ring
        _ ≤ (L * L) / 4 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLa hLpos.le) (by norm_num)
        _ = _ := by ring
    have hDlog : (D : ℝ) ≤ (Real.log t) ^ 2 := hDle.trans (hmass.trans hsq)
    have hcard : ((tailPairs a n).card : ℝ) ≤ ((sievePairs ⌊9 * t⌋₊ D).card : ℝ) := by
      exact_mod_cast card_le_card (fun _ hx => (tail_pair_to_sieve hn hapos hx).1)
    have hs : ((sievePairs ⌊9 * t⌋₊ D).card : ℝ) ≤ C * D * t / (Real.log t) ^ 2 :=
      hsieve t hTt D hD2 hDlog
    calc
      _ ≤ (C * D * t / (Real.log t) ^ 2) / scale n :=
        div_le_div_of_nonneg_right (hcard.trans hs) hy.le
      _ ≤ (C * (L / a ^ 2) * t / (L / 2) ^ 2) / scale n := by
        apply div_le_div_of_nonneg_right _ hy.le
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDle hCpos.le) ht.le)
          (by positivity) hsq
      _ = _ := by
        dsimp only [t, pairEndpoint]
        change C * (L / a ^ 2) * (scale n * L / a) / (L / 2) ^ 2 / scale n = _
        have hLne : L ≠ 0 := hLpos.ne'
        field_simp [hLne, hy.ne', hapos.ne']
        ring
  · have he : tailPairs a n = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [he, card_empty, Nat.cast_zero, zero_div]
    positivity

theorem window_second_moment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ᶠ n : ℕ in atTop,
      windowMoment false M 1 n ≤ C * (M : ℝ) ^ 3 ∧ windowMoment true M 1 n ≤ C := by
  classical
  obtain ⟨C, hC, hB⟩ := uniform_tail_collision_bound
  refine ⟨C, hC, ?_⟩
  intro M hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  filter_upwards [hB (1 / (M : ℝ)) (by positivity), hB 1 one_pos] with n hlo hhi
  have hle {upper : Bool} {a : ℝ} (hs : window upper M n ⊆ tailBins a n) :
      windowMoment upper M 1 n ≤ tailCollision a n := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply sum_le_sum_of_subset_of_nonneg hs
    intro j _ _
    positivity
  have hlo' : window false M n ⊆ tailBins (1 / (M : ℝ)) n := by
    intro j hj
    obtain ⟨hj, hw⟩ := mem_filter.mp hj
    have hl : scale n / (M : ℝ) < (j : ℝ) := hw.1
    exact mem_filter.mpr ⟨hj, by simpa [div_eq_mul_inv, mul_comm] using hl⟩
  have hhi' : window true M n ⊆ tailBins 1 n := by
    intro j hj
    obtain ⟨hj, hw⟩ := mem_filter.mp hj
    have hl : scale n < (j : ℝ) := hw.1
    exact mem_filter.mpr ⟨hj, by simpa only [one_mul] using hl⟩
  refine ⟨(hle hlo').trans ?_, (hle hhi').trans ?_⟩
  · simpa [div_pow] using hlo (1 / (M : ℝ)) le_rfl
  · simpa using hhi 1 le_rfl

theorem uniform_tail_occupancy_deficit :
    ∃ C : ℝ, 0 < C ∧ ∀ a₀ : ℝ, 0 < a₀ → ∀ᶠ n : ℕ in atTop,
      ∀ a : ℝ, a₀ ≤ a →
        |((tailOccupied a n).card : ℝ) / scale n - ((tailPrimes a n).card : ℝ) / scale n|
          ≤ C / a ^ 3 := by
  obtain ⟨C, hC, hB⟩ := uniform_tail_collision_bound
  refine ⟨C, hC, ?_⟩
  intro a₀ ha₀
  filter_upwards [hB a₀ ha₀, eventually_gt_atTop (1 : ℕ)] with n hbound hn
  intro a ha
  exact (abs_tail_occupancy_deficit a n (scale_pos_of_one_lt hn)).trans (hbound a ha)

end Erdos912PrimeCollisionTail
