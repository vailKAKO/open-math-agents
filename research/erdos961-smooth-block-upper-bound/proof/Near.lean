import Block
import QuantTheta

/-! The quantitative ordinary prime number theorem supplies prime multiples in nearby blocks. -/

open Finset Filter
open scoped Topology

namespace Erdos961Gap

/-- Use a strict margin below the constant three in the registered estimate. -/
noncomputable def blockLength (k : ℕ) : ℕ := ⌊(11 / (4 : ℝ)) * k / Real.log k⌋₊

theorem log_nat_tendsto : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem ratio_tendsto : Tendsto (fun k : ℕ => (k : ℝ) / Real.log k) atTop atTop := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp log_nat_tendsto
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  simp [Real.exp_log (by positivity : (0 : ℝ) < k)]

theorem blockLength_bounds : ∀ᶠ k : ℕ in atTop,
    0 < Real.log k ∧ 0 < blockLength k ∧ blockLength k ≤ k ∧
      (27 / (10 : ℝ)) * k / Real.log k ≤ blockLength k ∧
      (blockLength k : ℝ) < 3 * k / Real.log k := by
  filter_upwards [log_nat_tendsto.eventually_ge_atTop 3,
    ratio_tendsto.eventually_ge_atTop 20, eventually_gt_atTop (0 : ℕ)] with k hlog hratio hk
  let r : ℝ := (k : ℝ) / Real.log k
  have hlog0 : 0 < Real.log k := by linarith
  have harg : (11 / (4 : ℝ)) * r = (11 / (4 : ℝ)) * k / Real.log k := by ring
  have hfloor : blockLength k = ⌊(11 / (4 : ℝ)) * r⌋₊ := by rw [blockLength, harg]
  change (20 : ℝ) ≤ r at hratio
  have hr : 0 < r := by linarith
  have harg0 : 0 ≤ (11 / (4 : ℝ)) * r := by positivity
  have hlow := Nat.lt_floor_add_one ((11 / (4 : ℝ)) * r)
  have hup := Nat.floor_le harg0
  rw [← hfloor] at hlow hup
  have ht : (27 / (10 : ℝ)) * r ≤ blockLength k := by linarith
  have htk : (blockLength k : ℝ) ≤ k := by
    apply hup.trans
    dsimp [r]
    rw [← mul_div_assoc, div_le_iff₀ hlog0]
    have hconst : (11 / (4 : ℝ)) ≤ Real.log k := by linarith
    exact (mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg k)).trans_eq (mul_comm _ _)
  refine ⟨hlog0, by exact_mod_cast (show (0 : ℝ) < blockLength k by linarith), by exact_mod_cast htk, ?_, ?_⟩
  · simpa only [r, mul_div_assoc] using ht
  · calc
      _ ≤ 11 / (4 : ℝ) * r := hup
      _ < 3 * r := by linarith
      _ = _ := by dsimp [r]; ring

theorem prime_in_real_Ioc_of_theta_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hθ : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  by_contra! hn
  have hset : Nat.primesLE ⌊x⌋₊ = Nat.primesLE ⌊y⌋₊ := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · rintro ⟨hp, hP⟩
      exact ⟨hp.trans (Nat.floor_mono hxy), hP⟩
    · rintro ⟨hp, hP⟩
      have hpY := (Nat.le_floor_iff (hx.trans hxy)).mp hp
      have hpX : (p : ℝ) ≤ x := not_lt.mp (fun hp' => (hn p hP hp').not_ge hpY)
      exact ⟨Nat.le_floor hpX, hP⟩
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, hset] at hθ
  exact (lt_irrefl _ hθ)

theorem hasLargeFactor_near : ∀ᶠ k : ℕ in atTop, ∀ u ≥ k,
    (u : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) ^ 8 → HasLargeFactor k u (blockLength k) := by
  obtain ⟨C, hC, hθ⟩ := Erdos1100H1Proof.zR Erdos1100H1Proof.zm
  filter_upwards [blockLength_bounds, log_nat_tendsto.eventually_ge_atTop (3 * (C + 1)),
    eventually_ge_atTop (2 : ℕ)] with k hk hℓ hk2
  intro u hku hu
  obtain ⟨hlog, ht0, htk, ht, _⟩ := hk
  let t := blockLength k
  let ℓ := Real.log (k : ℝ)
  have hℓ0 : 0 < ℓ := hlog
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  let d := u / k
  have hd : 0 < d := Nat.div_pos hku hk0
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hkd : d * k ≤ u := Nat.div_mul_le_self u k
  let x : ℝ := (u : ℝ) / d
  let y : ℝ := ((u : ℝ) + t) / d
  have hxk : (k : ℝ) ≤ x := (le_div_iff₀ hdR).2 (by
    rw [mul_comm]
    exact_mod_cast hkd)
  have hkk : 1 ≤ d := hd
  have hmod := Nat.mod_lt u hk0
  have hsum := Nat.mod_add_div u k
  have hu2 : u ≤ (2 * k) * d := by
    change u % k + k * d = u at hsum
    have hle := Nat.mul_le_mul_left k hkk
    nlinarith
  have hx2 : x ≤ 2 * (k : ℝ) := (div_le_iff₀ hdR).2 (by exact_mod_cast hu2)
  have hxy : x ≤ y := by
    apply div_le_div_of_nonneg_right _ hdR.le
    exact le_add_of_nonneg_right (Nat.cast_nonneg t)
  have hy3 : y ≤ 3 * (k : ℝ) := by
    have htd : (t : ℝ) / d ≤ k :=
      (div_le_self (by positivity) (by exact_mod_cast hkk)).trans (by exact_mod_cast htk)
    change ((u : ℝ) + t) / d ≤ _
    rw [add_div]
    change x + (t : ℝ) / d ≤ _
    linarith
  have hdℓ : (d : ℝ) ≤ ℓ ^ 8 := by
    have hm : (d : ℝ) * k ≤ (k : ℝ) * ℓ ^ 8 :=
      (show (d : ℝ) * k ≤ u by exact_mod_cast hkd).trans hu
    exact le_of_mul_le_mul_right (by simpa only [mul_comm] using hm) hkR
  have htTwo : 2 * (k : ℝ) / ℓ ≤ t := by
    apply le_trans _ ht
    exact div_le_div_of_nonneg_right (by linarith) hℓ0.le
  have hwidth : 2 * (k : ℝ) / ℓ ^ 9 ≤ y - x := by
    change 2 * (k : ℝ) / ℓ ^ 9 ≤ ((u : ℝ) + t) / d - (u : ℝ) / d
    rw [add_div, add_sub_cancel_left]
    calc
      _ = (2 * (k : ℝ) / ℓ) / ℓ ^ 8 := by rw [div_div, ← pow_succ']
      _ ≤ _ := div_le_div_of_nonneg_right htTwo (by positivity) |>.trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg t) hdR hdℓ)
  have hx0 : 0 ≤ x := hkR.le.trans hxk
  have hb (w A : ℝ) (hw : (k : ℝ) ≤ w) (hA : w ≤ A * k) :
      |Chebyshev.theta w - w| ≤ C * (A * k) / ℓ ^ 10 := by
    have hw2 : 2 ≤ w := (by exact_mod_cast hk2 : (2 : ℝ) ≤ k).trans hw
    have hlogw : ℓ ≤ Real.log w := Real.log_le_log hkR hw
    exact (hθ w hw2).trans
      ((div_le_div_of_nonneg_left (mul_nonneg hC.le (by linarith)) (by positivity)
        (pow_le_pow_left₀ hℓ0.le hlogw _)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC.le) (by positivity)))
  have hex := hb x 2 hxk hx2
  have hey := hb y 3 (hxk.trans hxy) hy3
  have hstrict : C * (2 * (k : ℝ)) / ℓ ^ 10 + C * (3 * (k : ℝ)) / ℓ ^ 10 <
      2 * (k : ℝ) / ℓ ^ 9 := by
    have hpos : 5 * C < 2 * ℓ := by change 3 * (C + 1) ≤ ℓ at hℓ; linarith
    rw [← add_div, show C * (2 * (k : ℝ)) + C * (3 * k) = 5 * C * k by ring,
      show 2 * (k : ℝ) / ℓ ^ 9 = (2 * ℓ * k) / ℓ ^ 10 by field_simp [hℓ0.ne']]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hpos hkR) (by positivity)
  have hθxy : Chebyshev.theta x < Chebyshev.theta y := by
    have h1 := (abs_le.mp hex).2
    have h2 := (abs_le.mp hey).1
    linarith
  obtain ⟨p, hp, hxp, hpy⟩ := prime_in_real_Ioc_of_theta_lt hx0 hxy hθxy
  apply hasLargeFactor_of_multiple (d := d) hp (by exact_mod_cast hxk.trans_lt hxp)
  · have h := (div_lt_iff₀ hdR).1 hxp
    rw [mul_comm] at h
    exact_mod_cast h
  · have h := (le_div_iff₀ hdR).1 hpy
    rw [mul_comm] at h
    exact_mod_cast h

#print axioms blockLength_bounds
#print axioms prime_in_real_Ioc_of_theta_lt
#print axioms hasLargeFactor_near

end Erdos961Gap
