import Mathlib

/-! Independent arithmetic checks for the three-column counts and the exceptional residue. -/
namespace WilfReviewArithmetic

theorem base_margin (L m e n r : ℤ) (he : 0 ≤ e) (hn : 2*L + 1 ≤ n) :
    L*(2*e - m) + e-r ≤ e*n - (L*m+r) := by
  nlinarith [mul_nonneg he (sub_nonneg.mpr hn)]

theorem full_count (L m e n r : ℤ) (hL : 0 ≤ L) (he : 0 ≤ e)
    (hm : m ≤ 2*e) (hr : r ≤ m) (hn : 2*L+2 ≤ n) : L*m+r ≤ e*n := by
  nlinarith [mul_nonneg (show 0 ≤ L+1 by omega) (sub_nonneg.mpr hm),
    mul_nonneg he (sub_nonneg.mpr hn)]

theorem exceptional_tail (A : Finset ℕ) (a b L : ℕ) (hab : a < b)
    (ha : 4 ≤ a % 6) (hb : 4 ≤ b % 6) (hdiff : a % 6 ≠ b % 6)
    (hsum : a + b ∈ A) (htwice : b+b ∈ A)
    (hlast : 6*L+9 ∈ A) (hmax : ∀ w ∈ A, w ≤ 6*L+9)
    (unique : ∀ x ∈ A, ∀ y ∈ A, x%6 = y%6 → x = y) : False := by
  have equal := unique (a+b) hsum (6*L+9) hlast (by omega)
  have upper := hmax (b+b) htwice
  omega

#print axioms base_margin
#print axioms full_count
#print axioms exceptional_tail
end WilfReviewArithmetic
