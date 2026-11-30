import PublishedSplit
import SplitControl

/-! The strengthened inequality on the full published split module. -/

namespace PackingReview

open Erdos60PolaritySplit
open scoped Classical

theorem publishedPlusTwo {K : Type*} [Field K] [Fintype (Point K)] [Finite K] {a : Point K}
    (S T : Finset (Remaining a)) (x y : Remaining a)
    (hne : x ≠ y) (miss : ¬ (split S T).Adj (old x) (old y)) :
    Nat.card K ≤ (threePaths (split S T) (old x) (old y)).card + 2 :=
  Unit11.SplitControl.old_pair_paths_plus_two S T x y hne miss

theorem publishedPlusThree : type_of% @Erdos60PolaritySplit.old_pair_paths := by
  intro K instF instP a instFinite S T x y hne miss
  have := publishedPlusTwo S T x y hne miss
  omega

end PackingReview
