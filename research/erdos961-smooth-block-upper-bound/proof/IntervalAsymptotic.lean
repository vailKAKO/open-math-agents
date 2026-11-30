import Interval

/-! Prime counts in real half-open intervals, with a single threshold in their length. -/

open Finset Filter
open scoped Topology Asymptotics

namespace Erdos961Gap

noncomputable def primesRealIoc (x y : ℝ) : Finset ℕ := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime

theorem primeCount_realIoc_eventual :
    ∀ᶠ h : ℝ in atTop, ∀ x : ℝ, 0 ≤ x →
      ((primesRealIoc x (x + h)).card : ℝ) ≤ 5 * h / Real.log h := by
  have hslow := (isLittleO_log_rpow_atTop (r := 1 / 10) (by norm_num)).bound
    (show (0 : ℝ) < 1 / 10 by norm_num)
  filter_upwards [hslow, eventually_ge_atTop (100 : ℝ)] with h hslow hh
  intro x hx
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  have hlog : 0 < Real.log h := Real.log_pos (by linarith)
  change ‖Real.log h‖ ≤ 1 / 10 * ‖h ^ (1 / 10 : ℝ)‖ at hslow
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity)] at hslow
  let a := ⌊x⌋₊
  let H := ⌊x + h⌋₊ - a
  let z := ⌊h ^ (9 / 20 : ℝ)⌋₊
  have hH : a + H = ⌊x + h⌋₊ :=
    Nat.add_sub_of_le (Nat.floor_mono (le_add_of_nonneg_right hh0.le))
  have hHreal : (H : ℝ) ≤ h + 1 := by
    dsimp [H, a]
    rw [Nat.cast_sub (Nat.floor_mono (le_add_of_nonneg_right hh0.le))]
    have hy := Nat.floor_le (show 0 ≤ x + h by linarith)
    have hx' := Nat.lt_floor_add_one x
    linarith
  have hz : 1 ≤ z := Nat.le_floor (by
    exact_mod_cast (Real.one_le_rpow hh1 (show (0 : ℝ) ≤ 9 / 20 by norm_num)))
  have hzup : (z : ℝ) ≤ h ^ (9 / 20 : ℝ) := Nat.floor_le (by positivity)
  have hzh : (9 / (20 : ℝ)) * Real.log h ≤ Real.log ((z : ℝ) + 1) := by
    rw [← Real.log_rpow hh0]
    exact Real.log_le_log (by positivity) (Nat.lt_floor_add_one _).le
  have hlogz : 0 < Real.log ((z : ℝ) + 1) := lt_of_lt_of_le (by positivity) hzh
  have bound := primeCount_Ioc_upper a H z hz
  rw [hH] at bound
  have hcount : ((primesRealIoc x (x + h)).card : ℝ) ≤
      (z : ℝ) + 2 * (H : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ)^2 := bound
  have hz1 : (z : ℝ) ≤ h ^ (9 / 10 : ℝ) :=
    hzup.trans (Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num))
  have hz2 : (z : ℝ) ^ 2 ≤ h ^ (9 / 10 : ℝ) := calc
    _ ≤ (h ^ (9 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hzup _
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]
      norm_num
  have herr : (z : ℝ) + (z : ℝ)^2 ≤ (1 / (5 : ℝ)) * h / Real.log h := by
    apply (le_div_iff₀ hlog).2
    calc
      _ ≤ (2 * h ^ (9 / 10 : ℝ)) * Real.log h :=
        mul_le_mul_of_nonneg_right (by linarith) hlog.le
      _ ≤ (2 * h ^ (9 / 10 : ℝ)) * (1 / 10 * h ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hslow (by positivity)
      _ = _ := by
        rw [show (2 * h ^ (9 / 10 : ℝ)) * (1 / 10 * h ^ (1 / 10 : ℝ)) =
          (1 / 5) * (h ^ (9 / 10 : ℝ) * h ^ (1 / 10 : ℝ)) by ring,
          ← Real.rpow_add hh0, show 9 / 10 + 1 / 10 = (1 : ℝ) by norm_num, Real.rpow_one]
  have hmass : 2 * (H : ℝ) / Real.log ((z : ℝ) + 1) ≤
      (202 / (45 : ℝ)) * h / Real.log h := calc
    _ ≤ (2 * (h + 1)) / ((9 / 20) * Real.log h) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hHreal (by norm_num)) (by positivity) hzh
    _ ≤ (2 * ((101 / (100 : ℝ)) * h)) / ((9 / 20) * Real.log h) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring
  calc
    _ ≤ (z : ℝ) + 2 * (H : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ)^2 := hcount
    _ = ((z : ℝ) + (z : ℝ)^2) + 2 * (H : ℝ) / Real.log ((z : ℝ) + 1) := by ring
    _ ≤ (1 / (5 : ℝ)) * h / Real.log h + (202 / (45 : ℝ)) * h / Real.log h :=
      add_le_add herr hmass
    _ = ((202 / (45 : ℝ)) + 1 / 5) * (h / Real.log h) := by ring
    _ ≤ 5 * (h / Real.log h) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

#print axioms primeCount_realIoc_eventual

end Erdos961Gap
