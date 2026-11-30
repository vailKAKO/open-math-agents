import Mathlib

/-!
Kernel-checked countermodels to weakened A190638 proof routes.
These are NOT counterexamples to A190638: each explicitly fails its first
power congruence. The exact equivalence with the source predicate is proved
in the accompanying oeis-a190638-composite.lean. @leonidasbuechler previously
reported the B-only obstruction and n=1642837 (desk note 501098).
The n=1463649 countermodel adds order-coprimality. Candidates were reproduced
by scout.py, then independently certified here with only kernel evaluation.
-/
namespace A190638Countermodels

private lemma pow_step {R : Type*} [Monoid R] (a : R) (e bit : ℕ) :
    a ^ (2 * e + bit) = (a ^ e) ^ 2 * a ^ bit := by
  rw [pow_add, mul_comm 2 e, pow_mul]


private lemma bad_zero_B : (2 : ZMod 2927297) ^ 4284535326753 = 2927296 := by
  have h0 : (2 : ZMod 2927297) ^ 1 = 2 := by rfl
  have h1 : (2 : ZMod 2927297) ^ 3 = 8 := by
    rw [show 3 = 2 * 1 + 1 by norm_num, pow_step, h0]
    have hc := (ZMod.natCast_eq_natCast_iff (2 ^ 2 * 2 ^ 1) 8 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h2 : (2 : ZMod 2927297) ^ 7 = 128 := by
    rw [show 7 = 2 * 3 + 1 by norm_num, pow_step, h1]
    have hc := (ZMod.natCast_eq_natCast_iff (8 ^ 2 * 2 ^ 1) 128 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h3 : (2 : ZMod 2927297) ^ 15 = 32768 := by
    rw [show 15 = 2 * 7 + 1 by norm_num, pow_step, h2]
    have hc := (ZMod.natCast_eq_natCast_iff (128 ^ 2 * 2 ^ 1) 32768 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h4 : (2 : ZMod 2927297) ^ 31 = 1774947 := by
    rw [show 31 = 2 * 15 + 1 by norm_num, pow_step, h3]
    have hc := (ZMod.natCast_eq_natCast_iff (32768 ^ 2 * 2 ^ 1) 1774947 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h5 : (2 : ZMod 2927297) ^ 62 = 784390 := by
    rw [show 62 = 2 * 31 + 0 by norm_num, pow_step, h4]
    have hc := (ZMod.natCast_eq_natCast_iff (1774947 ^ 2 * 2 ^ 0) 784390 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h6 : (2 : ZMod 2927297) ^ 124 = 2534046 := by
    rw [show 124 = 2 * 62 + 0 by norm_num, pow_step, h5]
    have hc := (ZMod.natCast_eq_natCast_iff (784390 ^ 2 * 2 ^ 0) 2534046 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h7 : (2 : ZMod 2927297) ^ 249 = 351576 := by
    rw [show 249 = 2 * 124 + 1 by norm_num, pow_step, h6]
    have hc := (ZMod.natCast_eq_natCast_iff (2534046 ^ 2 * 2 ^ 1) 351576 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h8 : (2 : ZMod 2927297) ^ 498 = 567951 := by
    rw [show 498 = 2 * 249 + 0 by norm_num, pow_step, h7]
    have hc := (ZMod.natCast_eq_natCast_iff (351576 ^ 2 * 2 ^ 0) 567951 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h9 : (2 : ZMod 2927297) ^ 997 = 1400160 := by
    rw [show 997 = 2 * 498 + 1 by norm_num, pow_step, h8]
    have hc := (ZMod.natCast_eq_natCast_iff (567951 ^ 2 * 2 ^ 1) 1400160 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h10 : (2 : ZMod 2927297) ^ 1995 = 1266975 := by
    rw [show 1995 = 2 * 997 + 1 by norm_num, pow_step, h9]
    have hc := (ZMod.natCast_eq_natCast_iff (1400160 ^ 2 * 2 ^ 1) 1266975 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h11 : (2 : ZMod 2927297) ^ 3990 = 1358517 := by
    rw [show 3990 = 2 * 1995 + 0 by norm_num, pow_step, h10]
    have hc := (ZMod.natCast_eq_natCast_iff (1266975 ^ 2 * 2 ^ 0) 1358517 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h12 : (2 : ZMod 2927297) ^ 7980 = 1354293 := by
    rw [show 7980 = 2 * 3990 + 0 by norm_num, pow_step, h11]
    have hc := (ZMod.natCast_eq_natCast_iff (1358517 ^ 2 * 2 ^ 0) 1354293 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h13 : (2 : ZMod 2927297) ^ 15961 = 2697919 := by
    rw [show 15961 = 2 * 7980 + 1 by norm_num, pow_step, h12]
    have hc := (ZMod.natCast_eq_natCast_iff (1354293 ^ 2 * 2 ^ 1) 2697919 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h14 : (2 : ZMod 2927297) ^ 31922 = 1957903 := by
    rw [show 31922 = 2 * 15961 + 0 by norm_num, pow_step, h13]
    have hc := (ZMod.natCast_eq_natCast_iff (2697919 ^ 2 * 2 ^ 0) 1957903 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h15 : (2 : ZMod 2927297) ^ 63844 = 916999 := by
    rw [show 63844 = 2 * 31922 + 0 by norm_num, pow_step, h14]
    have hc := (ZMod.natCast_eq_natCast_iff (1957903 ^ 2 * 2 ^ 0) 916999 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h16 : (2 : ZMod 2927297) ^ 127689 = 1223344 := by
    rw [show 127689 = 2 * 63844 + 1 by norm_num, pow_step, h15]
    have hc := (ZMod.natCast_eq_natCast_iff (916999 ^ 2 * 2 ^ 1) 1223344 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h17 : (2 : ZMod 2927297) ^ 255378 = 1660274 := by
    rw [show 255378 = 2 * 127689 + 0 by norm_num, pow_step, h16]
    have hc := (ZMod.natCast_eq_natCast_iff (1223344 ^ 2 * 2 ^ 0) 1660274 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h18 : (2 : ZMod 2927297) ^ 510756 = 43947 := by
    rw [show 510756 = 2 * 255378 + 0 by norm_num, pow_step, h17]
    have hc := (ZMod.natCast_eq_natCast_iff (1660274 ^ 2 * 2 ^ 0) 43947 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h19 : (2 : ZMod 2927297) ^ 1021512 = 2250086 := by
    rw [show 1021512 = 2 * 510756 + 0 by norm_num, pow_step, h18]
    have hc := (ZMod.natCast_eq_natCast_iff (43947 ^ 2 * 2 ^ 0) 2250086 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h20 : (2 : ZMod 2927297) ^ 2043025 = 1944250 := by
    rw [show 2043025 = 2 * 1021512 + 1 by norm_num, pow_step, h19]
    have hc := (ZMod.natCast_eq_natCast_iff (2250086 ^ 2 * 2 ^ 1) 1944250 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h21 : (2 : ZMod 2927297) ^ 4086051 = 327683 := by
    rw [show 4086051 = 2 * 2043025 + 1 by norm_num, pow_step, h20]
    have hc := (ZMod.natCast_eq_natCast_iff (1944250 ^ 2 * 2 ^ 1) 327683 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h22 : (2 : ZMod 2927297) ^ 8172102 = 2894529 := by
    rw [show 8172102 = 2 * 4086051 + 0 by norm_num, pow_step, h21]
    have hc := (ZMod.natCast_eq_natCast_iff (327683 ^ 2 * 2 ^ 0) 2894529 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h23 : (2 : ZMod 2927297) ^ 16344205 = 1774947 := by
    rw [show 16344205 = 2 * 8172102 + 1 by norm_num, pow_step, h22]
    have hc := (ZMod.natCast_eq_natCast_iff (2894529 ^ 2 * 2 ^ 1) 1774947 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h24 : (2 : ZMod 2927297) ^ 32688410 = 784390 := by
    rw [show 32688410 = 2 * 16344205 + 0 by norm_num, pow_step, h23]
    have hc := (ZMod.natCast_eq_natCast_iff (1774947 ^ 2 * 2 ^ 0) 784390 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h25 : (2 : ZMod 2927297) ^ 65376820 = 2534046 := by
    rw [show 65376820 = 2 * 32688410 + 0 by norm_num, pow_step, h24]
    have hc := (ZMod.natCast_eq_natCast_iff (784390 ^ 2 * 2 ^ 0) 2534046 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h26 : (2 : ZMod 2927297) ^ 130753641 = 351576 := by
    rw [show 130753641 = 2 * 65376820 + 1 by norm_num, pow_step, h25]
    have hc := (ZMod.natCast_eq_natCast_iff (2534046 ^ 2 * 2 ^ 1) 351576 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h27 : (2 : ZMod 2927297) ^ 261507283 = 1135902 := by
    rw [show 261507283 = 2 * 130753641 + 1 by norm_num, pow_step, h26]
    have hc := (ZMod.natCast_eq_natCast_iff (351576 ^ 2 * 2 ^ 1) 1135902 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h28 : (2 : ZMod 2927297) ^ 523014566 = 2800320 := by
    rw [show 523014566 = 2 * 261507283 + 0 by norm_num, pow_step, h27]
    have hc := (ZMod.natCast_eq_natCast_iff (1135902 ^ 2 * 2 ^ 0) 2800320 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h29 : (2 : ZMod 2927297) ^ 1046029132 = 2533950 := by
    rw [show 1046029132 = 2 * 523014566 + 0 by norm_num, pow_step, h28]
    have hc := (ZMod.natCast_eq_natCast_iff (2800320 ^ 2 * 2 ^ 0) 2533950 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h30 : (2 : ZMod 2927297) ^ 2092058265 = 2086245 := by
    rw [show 2092058265 = 2 * 1046029132 + 1 by norm_num, pow_step, h29]
    have hc := (ZMod.natCast_eq_natCast_iff (2533950 ^ 2 * 2 ^ 1) 2086245 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h31 : (2 : ZMod 2927297) ^ 4184116530 = 1783139 := by
    rw [show 4184116530 = 2 * 2092058265 + 0 by norm_num, pow_step, h30]
    have hc := (ZMod.natCast_eq_natCast_iff (2086245 ^ 2 * 2 ^ 0) 1783139 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h32 : (2 : ZMod 2927297) ^ 8368233060 = 1528673 := by
    rw [show 8368233060 = 2 * 4184116530 + 0 by norm_num, pow_step, h31]
    have hc := (ZMod.natCast_eq_natCast_iff (1783139 ^ 2 * 2 ^ 0) 1528673 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h33 : (2 : ZMod 2927297) ^ 16736466120 = 436908 := by
    rw [show 16736466120 = 2 * 8368233060 + 0 by norm_num, pow_step, h32]
    have hc := (ZMod.natCast_eq_natCast_iff (1528673 ^ 2 * 2 ^ 0) 436908 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h34 : (2 : ZMod 2927297) ^ 33472932240 = 2490391 := by
    rw [show 33472932240 = 2 * 16736466120 + 0 by norm_num, pow_step, h33]
    have hc := (ZMod.natCast_eq_natCast_iff (436908 ^ 2 * 2 ^ 0) 2490391 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h35 : (2 : ZMod 2927297) ^ 66945864480 = 742763 := by
    rw [show 66945864480 = 2 * 33472932240 + 0 by norm_num, pow_step, h34]
    have hc := (ZMod.natCast_eq_natCast_iff (2490391 ^ 2 * 2 ^ 0) 742763 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h36 : (2 : ZMod 2927297) ^ 133891728961 = 1835534 := by
    rw [show 133891728961 = 2 * 66945864480 + 1 by norm_num, pow_step, h35]
    have hc := (ZMod.natCast_eq_natCast_iff (742763 ^ 2 * 2 ^ 1) 1835534 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h37 : (2 : ZMod 2927297) ^ 267783457922 = 873818 := by
    rw [show 267783457922 = 2 * 133891728961 + 0 by norm_num, pow_step, h36]
    have hc := (ZMod.natCast_eq_natCast_iff (1835534 ^ 2 * 2 ^ 0) 873818 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h38 : (2 : ZMod 2927297) ^ 535566915844 = 1747644 := by
    rw [show 535566915844 = 2 * 267783457922 + 0 by norm_num, pow_step, h37]
    have hc := (ZMod.natCast_eq_natCast_iff (873818 ^ 2 * 2 ^ 0) 1747644 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h39 : (2 : ZMod 2927297) ^ 1071133831688 = 2752549 := by
    rw [show 1071133831688 = 2 * 535566915844 + 0 by norm_num, pow_step, h38]
    have hc := (ZMod.natCast_eq_natCast_iff (1747644 ^ 2 * 2 ^ 0) 2752549 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h40 : (2 : ZMod 2927297) ^ 2142267663376 = 2228497 := by
    rw [show 2142267663376 = 2 * 1071133831688 + 0 by norm_num, pow_step, h39]
    have hc := (ZMod.natCast_eq_natCast_iff (2752549 ^ 2 * 2 ^ 0) 2228497 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  have h41 : (2 : ZMod 2927297) ^ 4284535326753 = 2927296 := by
    rw [show 4284535326753 = 2 * 2142267663376 + 1 by norm_num, pow_step, h40]
    have hc := (ZMod.natCast_eq_natCast_iff (2228497 ^ 2 * 2 ^ 1) 2927296 2927297).mpr (by decide)
    push_cast at hc
    exact hc
  exact h41

private lemma bad_zero_A : (2 : ZMod 1463649) ^ 4284535326752 = 1352113 := by
  have h0 : (2 : ZMod 1463649) ^ 1 = 2 := by rfl
  have h1 : (2 : ZMod 1463649) ^ 3 = 8 := by
    rw [show 3 = 2 * 1 + 1 by norm_num, pow_step, h0]
    have hc := (ZMod.natCast_eq_natCast_iff (2 ^ 2 * 2 ^ 1) 8 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h2 : (2 : ZMod 1463649) ^ 7 = 128 := by
    rw [show 7 = 2 * 3 + 1 by norm_num, pow_step, h1]
    have hc := (ZMod.natCast_eq_natCast_iff (8 ^ 2 * 2 ^ 1) 128 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h3 : (2 : ZMod 1463649) ^ 15 = 32768 := by
    rw [show 15 = 2 * 7 + 1 by norm_num, pow_step, h2]
    have hc := (ZMod.natCast_eq_natCast_iff (128 ^ 2 * 2 ^ 1) 32768 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h4 : (2 : ZMod 1463649) ^ 31 = 310565 := by
    rw [show 31 = 2 * 15 + 1 by norm_num, pow_step, h3]
    have hc := (ZMod.natCast_eq_natCast_iff (32768 ^ 2 * 2 ^ 1) 310565 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h5 : (2 : ZMod 1463649) ^ 62 = 541072 := by
    rw [show 62 = 2 * 31 + 0 by norm_num, pow_step, h4]
    have hc := (ZMod.natCast_eq_natCast_iff (310565 ^ 2 * 2 ^ 0) 541072 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h6 : (2 : ZMod 1463649) ^ 124 = 1299853 := by
    rw [show 124 = 2 * 62 + 0 by norm_num, pow_step, h5]
    have hc := (ZMod.natCast_eq_natCast_iff (541072 ^ 2 * 2 ^ 0) 1299853 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h7 : (2 : ZMod 1463649) ^ 249 = 886892 := by
    rw [show 249 = 2 * 124 + 1 by norm_num, pow_step, h6]
    have hc := (ZMod.natCast_eq_natCast_iff (1299853 ^ 2 * 2 ^ 1) 886892 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h8 : (2 : ZMod 1463649) ^ 498 = 737872 := by
    rw [show 498 = 2 * 249 + 0 by norm_num, pow_step, h7]
    have hc := (ZMod.natCast_eq_natCast_iff (886892 ^ 2 * 2 ^ 0) 737872 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h9 : (2 : ZMod 1463649) ^ 997 = 693887 := by
    rw [show 997 = 2 * 498 + 1 by norm_num, pow_step, h8]
    have hc := (ZMod.natCast_eq_natCast_iff (737872 ^ 2 * 2 ^ 1) 693887 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h10 : (2 : ZMod 1463649) ^ 1995 = 242054 := by
    rw [show 1995 = 2 * 997 + 1 by norm_num, pow_step, h9]
    have hc := (ZMod.natCast_eq_natCast_iff (693887 ^ 2 * 2 ^ 1) 242054 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h11 : (2 : ZMod 1463649) ^ 3990 = 269446 := by
    rw [show 3990 = 2 * 1995 + 0 by norm_num, pow_step, h10]
    have hc := (ZMod.natCast_eq_natCast_iff (242054 ^ 2 * 2 ^ 0) 269446 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h12 : (2 : ZMod 1463649) ^ 7980 = 1229218 := by
    rw [show 7980 = 2 * 3990 + 0 by norm_num, pow_step, h11]
    have hc := (ZMod.natCast_eq_natCast_iff (269446 ^ 2 * 2 ^ 0) 1229218 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h13 : (2 : ZMod 1463649) ^ 15961 = 138569 := by
    rw [show 15961 = 2 * 7980 + 1 by norm_num, pow_step, h12]
    have hc := (ZMod.natCast_eq_natCast_iff (1229218 ^ 2 * 2 ^ 1) 138569 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h14 : (2 : ZMod 1463649) ^ 31922 = 1220179 := by
    rw [show 31922 = 2 * 15961 + 0 by norm_num, pow_step, h13]
    have hc := (ZMod.natCast_eq_natCast_iff (138569 ^ 2 * 2 ^ 0) 1220179 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h15 : (2 : ZMod 1463649) ^ 63844 = 1320049 := by
    rw [show 63844 = 2 * 31922 + 0 by norm_num, pow_step, h14]
    have hc := (ZMod.natCast_eq_natCast_iff (1220179 ^ 2 * 2 ^ 0) 1320049 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h16 : (2 : ZMod 1463649) ^ 127689 = 682127 := by
    rw [show 127689 = 2 * 63844 + 1 by norm_num, pow_step, h15]
    have hc := (ZMod.natCast_eq_natCast_iff (1320049 ^ 2 * 2 ^ 1) 682127 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h17 : (2 : ZMod 1463649) ^ 255378 = 299731 := by
    rw [show 255378 = 2 * 127689 + 0 by norm_num, pow_step, h16]
    have hc := (ZMod.natCast_eq_natCast_iff (682127 ^ 2 * 2 ^ 0) 299731 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h18 : (2 : ZMod 1463649) ^ 510756 = 1360390 := by
    rw [show 510756 = 2 * 255378 + 0 by norm_num, pow_step, h17]
    have hc := (ZMod.natCast_eq_natCast_iff (299731 ^ 2 * 2 ^ 0) 1360390 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h19 : (2 : ZMod 1463649) ^ 1021512 = 1201765 := by
    rw [show 1021512 = 2 * 510756 + 0 by norm_num, pow_step, h18]
    have hc := (ZMod.natCast_eq_natCast_iff (1360390 ^ 2 * 2 ^ 0) 1201765 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h20 : (2 : ZMod 1463649) ^ 2043025 = 592877 := by
    rw [show 2043025 = 2 * 1021512 + 1 by norm_num, pow_step, h19]
    have hc := (ZMod.natCast_eq_natCast_iff (1201765 ^ 2 * 2 ^ 1) 592877 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h21 : (2 : ZMod 1463649) ^ 4086051 = 1023068 := by
    rw [show 4086051 = 2 * 2043025 + 1 by norm_num, pow_step, h20]
    have hc := (ZMod.natCast_eq_natCast_iff (592877 ^ 2 * 2 ^ 1) 1023068 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h22 : (2 : ZMod 1463649) ^ 8172102 = 1023532 := by
    rw [show 8172102 = 2 * 4086051 + 0 by norm_num, pow_step, h21]
    have hc := (ZMod.natCast_eq_natCast_iff (1023068 ^ 2 * 2 ^ 0) 1023532 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h23 : (2 : ZMod 1463649) ^ 16344205 = 11813 := by
    rw [show 16344205 = 2 * 8172102 + 1 by norm_num, pow_step, h22]
    have hc := (ZMod.natCast_eq_natCast_iff (1023532 ^ 2 * 2 ^ 1) 11813 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h24 : (2 : ZMod 1463649) ^ 32688410 = 500314 := by
    rw [show 32688410 = 2 * 16344205 + 0 by norm_num, pow_step, h23]
    have hc := (ZMod.natCast_eq_natCast_iff (11813 ^ 2 * 2 ^ 0) 500314 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h25 : (2 : ZMod 1463649) ^ 65376820 = 846616 := by
    rw [show 65376820 = 2 * 32688410 + 0 by norm_num, pow_step, h24]
    have hc := (ZMod.natCast_eq_natCast_iff (500314 ^ 2 * 2 ^ 0) 846616 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h26 : (2 : ZMod 1463649) ^ 130753641 = 444875 := by
    rw [show 130753641 = 2 * 65376820 + 1 by norm_num, pow_step, h25]
    have hc := (ZMod.natCast_eq_natCast_iff (846616 ^ 2 * 2 ^ 1) 444875 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h27 : (2 : ZMod 1463649) ^ 261507283 = 1222988 := by
    rw [show 261507283 = 2 * 130753641 + 1 by norm_num, pow_step, h26]
    have hc := (ZMod.natCast_eq_natCast_iff (444875 ^ 2 * 2 ^ 1) 1222988 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h28 : (2 : ZMod 1463649) ^ 523014566 = 1125991 := by
    rw [show 523014566 = 2 * 261507283 + 0 by norm_num, pow_step, h27]
    have hc := (ZMod.natCast_eq_natCast_iff (1222988 ^ 2 * 2 ^ 0) 1125991 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h29 : (2 : ZMod 1463649) ^ 1046029132 = 522460 := by
    rw [show 1046029132 = 2 * 523014566 + 0 by norm_num, pow_step, h28]
    have hc := (ZMod.natCast_eq_natCast_iff (1125991 ^ 2 * 2 ^ 0) 522460 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h30 : (2 : ZMod 1463649) ^ 2092058265 = 999041 := by
    rw [show 2092058265 = 2 * 1046029132 + 1 by norm_num, pow_step, h29]
    have hc := (ZMod.natCast_eq_natCast_iff (522460 ^ 2 * 2 ^ 1) 999041 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h31 : (2 : ZMod 1463649) ^ 4184116530 = 175495 := by
    rw [show 4184116530 = 2 * 2092058265 + 0 by norm_num, pow_step, h30]
    have hc := (ZMod.natCast_eq_natCast_iff (999041 ^ 2 * 2 ^ 0) 175495 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h32 : (2 : ZMod 1463649) ^ 8368233060 = 392767 := by
    rw [show 8368233060 = 2 * 4184116530 + 0 by norm_num, pow_step, h31]
    have hc := (ZMod.natCast_eq_natCast_iff (175495 ^ 2 * 2 ^ 0) 392767 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h33 : (2 : ZMod 1463649) ^ 16736466120 = 238987 := by
    rw [show 16736466120 = 2 * 8368233060 + 0 by norm_num, pow_step, h32]
    have hc := (ZMod.natCast_eq_natCast_iff (392767 ^ 2 * 2 ^ 0) 238987 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h34 : (2 : ZMod 1463649) ^ 33472932240 = 274891 := by
    rw [show 33472932240 = 2 * 16736466120 + 0 by norm_num, pow_step, h33]
    have hc := (ZMod.natCast_eq_natCast_iff (238987 ^ 2 * 2 ^ 0) 274891 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h35 : (2 : ZMod 1463649) ^ 66945864480 = 1254958 := by
    rw [show 66945864480 = 2 * 33472932240 + 0 by norm_num, pow_step, h34]
    have hc := (ZMod.natCast_eq_natCast_iff (274891 ^ 2 * 2 ^ 0) 1254958 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h36 : (2 : ZMod 1463649) ^ 133891728961 = 651323 := by
    rw [show 133891728961 = 2 * 66945864480 + 1 by norm_num, pow_step, h35]
    have hc := (ZMod.natCast_eq_natCast_iff (1254958 ^ 2 * 2 ^ 1) 651323 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h37 : (2 : ZMod 1463649) ^ 267783457922 = 551467 := by
    rw [show 267783457922 = 2 * 133891728961 + 0 by norm_num, pow_step, h36]
    have hc := (ZMod.natCast_eq_natCast_iff (651323 ^ 2 * 2 ^ 0) 551467 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h38 : (2 : ZMod 1463649) ^ 535566915844 = 326518 := by
    rw [show 535566915844 = 2 * 267783457922 + 0 by norm_num, pow_step, h37]
    have hc := (ZMod.natCast_eq_natCast_iff (551467 ^ 2 * 2 ^ 0) 326518 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h39 : (2 : ZMod 1463649) ^ 1071133831688 = 347515 := by
    rw [show 1071133831688 = 2 * 535566915844 + 0 by norm_num, pow_step, h38]
    have hc := (ZMod.natCast_eq_natCast_iff (326518 ^ 2 * 2 ^ 0) 347515 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h40 : (2 : ZMod 1463649) ^ 2142267663376 = 996235 := by
    rw [show 2142267663376 = 2 * 1071133831688 + 0 by norm_num, pow_step, h39]
    have hc := (ZMod.natCast_eq_natCast_iff (347515 ^ 2 * 2 ^ 0) 996235 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h41 : (2 : ZMod 1463649) ^ 4284535326752 = 1352113 := by
    rw [show 4284535326752 = 2 * 2142267663376 + 0 by norm_num, pow_step, h40]
    have hc := (ZMod.natCast_eq_natCast_iff (996235 ^ 2 * 2 ^ 0) 1352113 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  exact h41

private lemma bad_zero_period : (2 : ZMod 1463649) ^ 6520 = 1 := by
  have h0 : (2 : ZMod 1463649) ^ 1 = 2 := by rfl
  have h1 : (2 : ZMod 1463649) ^ 3 = 8 := by
    rw [show 3 = 2 * 1 + 1 by norm_num, pow_step, h0]
    have hc := (ZMod.natCast_eq_natCast_iff (2 ^ 2 * 2 ^ 1) 8 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h2 : (2 : ZMod 1463649) ^ 6 = 64 := by
    rw [show 6 = 2 * 3 + 0 by norm_num, pow_step, h1]
    have hc := (ZMod.natCast_eq_natCast_iff (8 ^ 2 * 2 ^ 0) 64 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h3 : (2 : ZMod 1463649) ^ 12 = 4096 := by
    rw [show 12 = 2 * 6 + 0 by norm_num, pow_step, h2]
    have hc := (ZMod.natCast_eq_natCast_iff (64 ^ 2 * 2 ^ 0) 4096 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h4 : (2 : ZMod 1463649) ^ 25 = 1354154 := by
    rw [show 25 = 2 * 12 + 1 by norm_num, pow_step, h3]
    have hc := (ZMod.natCast_eq_natCast_iff (4096 ^ 2 * 2 ^ 1) 1354154 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h5 : (2 : ZMod 1463649) ^ 50 = 406066 := by
    rw [show 50 = 2 * 25 + 0 by norm_num, pow_step, h4]
    have hc := (ZMod.natCast_eq_natCast_iff (1354154 ^ 2 * 2 ^ 0) 406066 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h6 : (2 : ZMod 1463649) ^ 101 = 45575 := by
    rw [show 101 = 2 * 50 + 1 by norm_num, pow_step, h5]
    have hc := (ZMod.natCast_eq_natCast_iff (406066 ^ 2 * 2 ^ 1) 45575 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h7 : (2 : ZMod 1463649) ^ 203 = 325388 := by
    rw [show 203 = 2 * 101 + 1 by norm_num, pow_step, h6]
    have hc := (ZMod.natCast_eq_natCast_iff (45575 ^ 2 * 2 ^ 1) 325388 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h8 : (2 : ZMod 1463649) ^ 407 = 1282013 := by
    rw [show 407 = 2 * 203 + 1 by norm_num, pow_step, h7]
    have hc := (ZMod.natCast_eq_natCast_iff (325388 ^ 2 * 2 ^ 1) 1282013 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h9 : (2 : ZMod 1463649) ^ 815 = 512423 := by
    rw [show 815 = 2 * 407 + 1 by norm_num, pow_step, h8]
    have hc := (ZMod.natCast_eq_natCast_iff (1282013 ^ 2 * 2 ^ 1) 512423 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h10 : (2 : ZMod 1463649) ^ 1630 = 163978 := by
    rw [show 1630 = 2 * 815 + 0 by norm_num, pow_step, h9]
    have hc := (ZMod.natCast_eq_natCast_iff (512423 ^ 2 * 2 ^ 0) 163978 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h11 : (2 : ZMod 1463649) ^ 3260 = 88705 := by
    rw [show 3260 = 2 * 1630 + 0 by norm_num, pow_step, h10]
    have hc := (ZMod.natCast_eq_natCast_iff (163978 ^ 2 * 2 ^ 0) 88705 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  have h12 : (2 : ZMod 1463649) ^ 6520 = 1 := by
    rw [show 6520 = 2 * 3260 + 0 by norm_num, pow_step, h11]
    have hc := (ZMod.natCast_eq_natCast_iff (88705 ^ 2 * 2 ^ 0) 1 1463649).mpr (by decide)
    push_cast at hc
    exact hc
  exact h12

private lemma bad_zero_squarefree : Squarefree (1463649 : ℕ) := by
  rw [show 1463649 = 3 * 11 * 17 * 2609 by norm_num]
  apply (Nat.squarefree_mul (by decide : Nat.Coprime (3 * 11 * 17) 2609)).mpr
  refine ⟨?_, Irreducible.squarefree (by norm_num : Nat.Prime 2609)⟩
  apply (Nat.squarefree_mul (by decide : Nat.Coprime (3 * 11) 17)).mpr
  refine ⟨?_, Irreducible.squarefree (by norm_num : Nat.Prime 17)⟩
  apply (Nat.squarefree_mul (by decide : Nat.Coprime 3 11)).mpr
  exact ⟨Irreducible.squarefree Nat.prime_three,
    Irreducible.squarefree (by norm_num : Nat.Prime 11)⟩

/-- Even adding the order-coprimality condition does not exclude n ≡ 0 mod 3. -/
theorem zero_residue_countermodel :
    1463649 % 4 = 1 ∧ 1463649 % 3 = 0 ∧ Squarefree (1463649 : ℕ) ∧
      (2 : ZMod (2 * 1463649 - 1)) ^ (1463649 * (2 * 1463649 - 1)) = -1 ∧
      (orderOf (2 : ZMod 1463649)).Coprime (1463649 * (2 * 1463649 - 1)) ∧
      (2 : ZMod 1463649) ^ (1463649 * (2 * 1463649 - 1) - 1) ≠ 1 := by
  refine ⟨by decide, by decide, bad_zero_squarefree, ?_, ?_, ?_⟩
  · rw [bad_zero_B]
    have hh : (2927297 : ZMod 2927297) = 0 := ZMod.natCast_self _
    linear_combination hh
  · exact Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one bad_zero_period) (by decide)
  · rw [bad_zero_A]
    change ((1352113 : ℕ) : ZMod 1463649) ≠ ((1 : ℕ) : ZMod 1463649)
    intro hh
    have he := (ZMod.natCast_eq_natCast_iff 1352113 1 1463649).mp hh
    norm_num [Nat.ModEq] at he

#print axioms zero_residue_countermodel

end A190638Countermodels
