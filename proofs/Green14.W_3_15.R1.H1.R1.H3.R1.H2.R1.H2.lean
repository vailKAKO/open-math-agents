import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1

/-!
Endpoint case of W(3,15) on 218 points. Positions 108 through 119 are blue,
and positions 120 and 217 are red. The finite certificate rules out a coloring
with no red 3-term progression and no blue 15-term progression.

The bit-parallel propagation lemmas adapt Michael Siebert's merged proof of
Green14.W_3_15.R1.H1.R1.H3.R1.H1, Git blob
29566c32eb2e060fba0d746c0b5c239f47330f77. The four-stage certificate and its
branch data are specific to the present case. Each kernel check handles a bounded
window. The blue propagation rule joins almost-complete segments of lengths
three, six and twelve. The split heuristic counts unknown sites in five triples
with binary carries. After propagation, the checker repacks surviving assignments
in 448-bit lanes. The registered statement comes
from Git blob 2c4a962cfca5b129c6d5c6261aac07fd49b17eca.
-/

namespace GreenEndpoint120
private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

private def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (448 * 2 ^ (n + 1)) = 2 ^ (448 * 2 ^ n) * 2 ^ (448 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 448 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 448 n = 448 * 2 ^ n := by
  change 448 <<< n = 448 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 448) : tiles n m < 2 ^ (448 * 2 ^ n) := by
  induction n with
  | zero => simpa only [tiles, Nat.pow_zero, Nat.mul_one] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (448 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 448 * (2 ^ n * 2) = 448 * 2 ^ n + 448 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 448) (hj : j < 2 ^ n) (hx : x < 448) :
    Bit (tiles n m) (448 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 448 * j + x < 448 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 448 * 2 ^ n ≤ 448 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (448 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 448 * j + x - 448 * 2 ^ n = 448 * (j - 2 ^ n) + x by omega]
      exact ih hh

private def AtBit (j m x : Nat) : Prop := Bit m (448 * j + x)

private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

private lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 448 → ¬ AtBit j m x

private lemma low_lt_448 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 448 := by
  change (1 <<< N) - 1 < 2 ^ 448
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 448 := by decide +kernel
  omega

private lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_448 hN) hj hhi).mp h)
  omega

private lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
private def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

private lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

private lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

private lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 230)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (448 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 230)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 448 * j + x - k = 448 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 448 * (j' + 1) + x - k = 448 * j' + (448 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (448 + x - k) (by omega) (by omega) (by omega) hb)

private def rawR (_M k m : Nat) : Nat := Nat.shiftRight m k
private def rawL (_M k m : Nat) : Nat := Nat.shiftLeft m k

private lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 230)
    (hm : Masked N g m) (h : AtBit j (rawR (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (448 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 230)
    (hm : Masked N g m) (h : AtBit j (rawL (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 448 * j + x - k = 448 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 448 * (j' + 1) + x - k = 448 * j' + (448 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (448 + x - k) (by omega) (by omega) (by omega) hb)

private def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (rawR M d r) (rawR M d2 r))
                   (rawL M d (Nat.land r (rawR M d2 r))))
          (rawL M d2 (Nat.land r (rawR M d r)))

private lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 230)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := rawR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := rawR_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx

private def segmentInfo (d b n : Nat) (v : Nat × Nat) : Prop :=
  (∀ i, Bit v.1 i → ∀ k < n, Bit b (i + k*d)) ∧
  (∀ i, Bit v.2 i → ∃ e < n, ∀ k < n, k ≠ e → Bit b (i + k*d))

private def runTriple (d b : Nat) : Nat × Nat :=
  let b1 := Nat.shiftRight b d
  let b2 := Nat.shiftRight b (2*d)
  let both := Nat.land b b1
  (Nat.land both b2, Nat.lor both (Nat.land (Nat.lor b b1) b2))

private lemma triple_info (d b : Nat) : segmentInfo d b 3 (runTriple d b) := by
  constructor
  · intro i h k hk
    change Bit (Nat.land (Nat.land b (Nat.shiftRight b d)) (Nat.shiftRight b (2*d))) i at h
    obtain ⟨⟨hb0,hb1⟩,hb2⟩ := bit_and.mp h |>.imp_left bit_and.mp
    have h1 := bit_down.mp hb1
    have h2 := bit_down.mp hb2
    interval_cases k <;> simpa using ‹_›
  · intro i h
    change Bit (Nat.lor (Nat.land b (Nat.shiftRight b d))
      (Nat.land (Nat.lor b (Nat.shiftRight b d)) (Nat.shiftRight b (2*d)))) i at h
    rcases bit_or.mp h with h | h
    · obtain ⟨h0,h1⟩ := bit_and.mp h
      have h1 := bit_down.mp h1
      refine ⟨2, by decide, ?_⟩
      intro k hk hne
      interval_cases k <;> simp_all
    · obtain ⟨h01,h2⟩ := bit_and.mp h
      have h2 := bit_down.mp h2
      rcases bit_or.mp h01 with h0 | h1
      · refine ⟨1, by decide, ?_⟩
        intro k hk hne
        interval_cases k <;> simp_all
      · have h1 := bit_down.mp h1
        refine ⟨0, by decide, ?_⟩
        intro k hk hne
        interval_cases k <;> simp_all

private def joinSegment (shift : Nat) (a b : Nat × Nat) : Nat × Nat :=
  let allRight := Nat.shiftRight b.1 shift
  let nearlyRight := Nat.shiftRight b.2 shift
  (Nat.land a.1 allRight, Nat.lor (Nat.land a.2 allRight) (Nat.land a.1 nearlyRight))

private lemma join_info {d b p q : Nat} {v w : Nat × Nat}
    (hv : segmentInfo d b p v) (hw : segmentInfo d b q w) :
    segmentInfo d b (p+q) (joinSegment (p*d) v w) := by
  have hplus (i k : Nat) (hk : p ≤ k) : i + p*d + (k-p)*d = i+k*d := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hk]
  constructor
  · intro i h k hk
    obtain ⟨hl,hr⟩ := bit_and.mp h
    by_cases hkp : k < p
    · exact hv.1 i hl k hkp
    · simpa only [hplus i k (by omega)] using hw.1 (i+p*d) (bit_down.mp hr) (k-p) (by omega)
  · intro i h
    rcases bit_or.mp h with h | h
    · obtain ⟨hl,hr⟩ := bit_and.mp h
      obtain ⟨e,he,hv'⟩ := hv.2 i hl
      refine ⟨e, by omega, ?_⟩
      intro k hk hke
      by_cases hkp : k < p
      · exact hv' k hkp hke
      · simpa only [hplus i k (by omega)] using hw.1 (i+p*d) (bit_down.mp hr) (k-p) (by omega)
    · obtain ⟨hl,hr⟩ := bit_and.mp h
      obtain ⟨e,he,hw'⟩ := hw.2 (i+p*d) (bit_down.mp hr)
      refine ⟨p+e, by omega, ?_⟩
      intro k hk hke
      by_cases hkp : k < p
      · exact hv.1 i hl k hkp
      · simpa only [hplus i k (by omega)] using hw' (k-p) (by omega) (by omega)

private def segments15 (d b : Nat) : Nat × Nat :=
  let v := runTriple d b
  let w := joinSegment (3*d) v v
  let t := joinSegment (6*d) w w
  joinSegment (12*d) t v

private lemma segments15_info (d b : Nat) : segmentInfo d b 15 (segments15 d b) := by
  have hv := triple_info d b
  have hw := join_info hv hv
  have ht := join_info hw hw
  exact join_info ht hv

private def spreadOk (d n origin mask : Nat) : Prop :=
  ∀ i, Bit mask i → ∃ a t, t < n ∧ a+t*d = i ∧ Bit origin a

private lemma spread_join {d p q origin left right : Nat}
    (hl : spreadOk d p origin left) (hr : spreadOk d q origin right) :
    spreadOk d (p+q) origin (Nat.lor left (Nat.shiftLeft right (p*d))) := by
  intro i h
  rcases bit_or.mp h with h | h
  · obtain ⟨a,t,ht,he,ha⟩ := hl i h
    exact ⟨a,t,by omega,he,ha⟩
  · obtain ⟨hle,h0⟩ := bit_up.mp h
    obtain ⟨a,t,ht,he,ha⟩ := hr _ h0
    refine ⟨a,t+p,by omega,?_,ha⟩
    rw [Nat.add_mul]
    omega

private def spreadMay15 (d s : Nat) : Nat :=
  let v := Nat.lor s (Nat.shiftLeft s d)
  let w := Nat.lor v (Nat.shiftLeft s (2*d))
  let t := Nat.lor w (Nat.shiftLeft w (3*d))
  let z := Nat.lor t (Nat.shiftLeft t (6*d))
  Nat.lor z (Nat.shiftLeft w (12*d))

private lemma spread15_ok (d s : Nat) : spreadOk d 15 s (spreadMay15 d s) := by
  have h1 : spreadOk d 1 s s := fun i h => ⟨i,0, by decide, by simp, h⟩
  have h2 := spread_join h1 h1
  simp only [Nat.one_mul] at h2
  have h3 := spread_join h2 h1
  have h6 := spread_join h3 h3
  have h12 := spread_join h6 h6
  exact spread_join h12 h3

private def force15 (M d b : Nat) : Nat :=
  let v := segments15 d b
  let starts := shR1 M (14*d) M
  let near := Nat.land starts v.2
  Nat.lor (Nat.land starts v.1) (Nat.land (Nat.xor M b) (spreadMay15 d near))

private lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (_hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let v := segments15 d b
  let starts := shR1 M (14*d) M
  let near := Nat.land starts v.2
  have hs := segments15_info d b
  intro x hx h
  change Bit (Nat.lor (Nat.land starts v.1) (Nat.land (Nat.xor M b) (spreadMay15 d near))) (448*j+x) at h
  rcases bit_or.mp h with h | h
  · obtain ⟨hst,hv⟩ := bit_and.mp h
    obtain ⟨he,_⟩ := shR1_at hN hj hx (by omega : 14*d ≤ 230) (masked_M N g hN) hst
    exfalso
    apply hn
    refine ⟨false,x,d,hd,by simpa using he,?_⟩
    intro t _
    have hbound := Nat.mul_le_mul_right d (show t.val ≤ 14 by omega)
    exact fb _ (by omega) (by simpa only [AtBit, Nat.add_assoc] using hs.1 _ hv t.val t.isLt)
  · obtain ⟨hu,hspread⟩ := bit_and.mp h
    obtain ⟨a,t,ht,he,hw⟩ := spread15_ok d near _ hspread
    have htd := Nat.mul_le_mul_right d (show t ≤ 14 by omega)
    have hh : AtBit j (rawL M (t*d) near) x := by
      apply bit_up.mpr
      exact ⟨by omega, by rw [← he, Nat.add_sub_cancel]; exact hw⟩
    obtain ⟨htx,hnear⟩ := rawL_at hN hj hx (by omega) (masked_and_left (masked_shR1 hN)) hh
    let y := x-t*d
    have hy : y < N := by dsimp [y]; omega
    have hyx : y+t*d = x := Nat.sub_add_cancel htx
    obtain ⟨hstart,hv⟩ := bit_and.mp hnear
    obtain ⟨hend,_⟩ := shR1_at hN hj hy (by omega : 14*d ≤ 230) (masked_M N g hN) hstart
    have hm : Bit M (448*j+x) := (tile_bit g (low_lt_448 hN) hj (by omega)).mpr (bit_low.mpr hx)
    have hnb : ¬ Bit b (448*j+x) := by
      intro hb
      unfold Bit at hm hb hu
      rw [testBit_xor', hm, hb] at hu
      contradiction
    obtain ⟨e,helt,hother⟩ := hs.2 (448*j+y) hv
    have heq : t=e := by
      by_contra hne
      have hb := hother t ht hne
      apply hnb
      simpa only [Nat.add_assoc,hyx] using hb
    cases hcolor : c x with
    | true => rfl
    | false =>
      exfalso
      apply hn
      refine ⟨false,y,d,hd,by simpa using hend,?_⟩
      intro k _
      by_cases hk : k.val = e
      · simpa only [← heq,hk,hyx] using hcolor
      · have hk14 := Nat.mul_le_mul_right d (show k.val ≤ 14 by omega)
        exact fb _ (by omega) (by simpa only [AtBit, Nat.add_assoc] using hother k.val k.isLt hk)


private def union108 (f : Nat → Nat) : Nat :=
  (Nat.lor
    (Nat.lor
      (Nat.lor
        (Nat.lor
          (Nat.lor (Nat.lor (f 1) (Nat.lor (f 2) (f 3))) (Nat.lor (f 4) (Nat.lor (f 5) (f 6))))
          (Nat.lor (Nat.lor (f 7) (Nat.lor (f 8) (f 9))) (Nat.lor (Nat.lor (f 10) (f 11)) (Nat.lor (f 12) (f 13)))))
        (Nat.lor
          (Nat.lor (Nat.lor (f 14) (Nat.lor (f 15) (f 16))) (Nat.lor (Nat.lor (f 17) (f 18)) (Nat.lor (f 19) (f 20))))
          (Nat.lor (Nat.lor (f 21) (Nat.lor (f 22) (f 23))) (Nat.lor (Nat.lor (f 24) (f 25)) (Nat.lor (f 26) (f 27))))))
      (Nat.lor
        (Nat.lor
          (Nat.lor (Nat.lor (f 28) (Nat.lor (f 29) (f 30))) (Nat.lor (f 31) (Nat.lor (f 32) (f 33))))
          (Nat.lor (Nat.lor (f 34) (Nat.lor (f 35) (f 36))) (Nat.lor (Nat.lor (f 37) (f 38)) (Nat.lor (f 39) (f 40)))))
        (Nat.lor
          (Nat.lor (Nat.lor (f 41) (Nat.lor (f 42) (f 43))) (Nat.lor (Nat.lor (f 44) (f 45)) (Nat.lor (f 46) (f 47))))
          (Nat.lor (Nat.lor (f 48) (Nat.lor (f 49) (f 50))) (Nat.lor (Nat.lor (f 51) (f 52)) (Nat.lor (f 53) (f 54)))))))
    (Nat.lor
      (Nat.lor
        (Nat.lor
          (Nat.lor (Nat.lor (f 55) (Nat.lor (f 56) (f 57))) (Nat.lor (f 58) (Nat.lor (f 59) (f 60))))
          (Nat.lor (Nat.lor (f 61) (Nat.lor (f 62) (f 63))) (Nat.lor (Nat.lor (f 64) (f 65)) (Nat.lor (f 66) (f 67)))))
        (Nat.lor
          (Nat.lor (Nat.lor (f 68) (Nat.lor (f 69) (f 70))) (Nat.lor (Nat.lor (f 71) (f 72)) (Nat.lor (f 73) (f 74))))
          (Nat.lor (Nat.lor (f 75) (Nat.lor (f 76) (f 77))) (Nat.lor (Nat.lor (f 78) (f 79)) (Nat.lor (f 80) (f 81))))))
      (Nat.lor
        (Nat.lor
          (Nat.lor (Nat.lor (f 82) (Nat.lor (f 83) (f 84))) (Nat.lor (f 85) (Nat.lor (f 86) (f 87))))
          (Nat.lor (Nat.lor (f 88) (Nat.lor (f 89) (f 90))) (Nat.lor (Nat.lor (f 91) (f 92)) (Nat.lor (f 93) (f 94)))))
        (Nat.lor
          (Nat.lor (Nat.lor (f 95) (Nat.lor (f 96) (f 97))) (Nat.lor (Nat.lor (f 98) (f 99)) (Nat.lor (f 100) (f 101))))
          (Nat.lor (Nat.lor (f 102) (Nat.lor (f 103) (f 104))) (Nat.lor (Nat.lor (f 105) (f 106)) (Nat.lor (f 107) (f 108))))))))

private lemma union108_fact {N c b j} {f : Nat → Nat}
    (hf : ∀ d, 0 < d → d ≤ 108 → Fact N c b j (f d)) : Fact N c b j (union108 f) := by
  unfold union108
  repeat' apply fact_or
  all_goals exact hf _ (by decide) (by decide)

private def union15 (f : Nat → Nat) : Nat :=
  (Nat.lor
    (Nat.lor (Nat.lor (f 1) (Nat.lor (f 2) (f 3))) (Nat.lor (Nat.lor (f 4) (f 5)) (Nat.lor (f 6) (f 7))))
    (Nat.lor (Nat.lor (Nat.lor (f 8) (f 9)) (Nat.lor (f 10) (f 11))) (Nat.lor (Nat.lor (f 12) (f 13)) (Nat.lor (f 14) (f 15)))))

private lemma union15_fact {N c b j} {f : Nat → Nat}
    (hf : ∀ d, 0 < d → d ≤ 15 → Fact N c b j (f d)) : Fact N c b j (union15 f) := by
  unfold union15
  repeat' apply fact_or
  all_goals exact hf _ (by decide) (by decide)

private def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (Nat.lor s.2 (union108 (fun d => force3 M d s.1))) M
  let r := Nat.land (Nat.lor s.1 (union15 (fun d => force15 M d b))) M
  (r,b)

private def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (448 * 2 ^ g) ∧ s.2 < 2 ^ (448 * 2 ^ g)

private lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb

private lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_448 hN)
  let b := Nat.land (Nat.lor s.2 (union108 (fun d => force3 M d s.1))) M
  have fb' : Fact N c false j b := fact_and_left <| fact_or fb <| union108_fact
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr)
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (Nat.lor s.1 (union15 (fun d => force15 M d b))) M
  have fr' : Fact N c true j r := fact_and_left <| fact_or fr <| union15_fact
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb')
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (448 * 2 ^ n) := tiles_bound n (by decide +kernel)
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (448 * 2 ^ n) :=
      tiles_bound n (by decide +kernel)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (448 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (448 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (448 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (448 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (448 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (448 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (448 * 2 ^ n)) * 2 ^ (448 * 2 ^ n) := by
  set S := 448 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by decide +kernel)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel)
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 448) (hx : x < 2 ^ (448 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 448 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (448 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 448 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (448 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 448 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 448 * j := Nat.mul_le_mul_left 448 (by omega)
      have hle : S ≤ 448 * j + y := by omega
      have hle2 : S ≤ 448 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 448 * j + y - S = 448 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 448 * j + z - S = 448 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (448 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    decide +kernel
  | succ n ih =>
    set S := 448 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (by decide +kernel)
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢
        omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private def preferPool (g M high fallback : Nat) : Nat :=
  let present := Nat.land (diffuse 8 high) (tiles g 1)
  let saturated := Nat.sub (Nat.shiftLeft present 218) present
  Nat.lor high (Nat.land fallback (Nat.xor M saturated))

private def dilate15 (d x : Nat) : Nat :=
  let x2 := Nat.lor x (Nat.shiftLeft x d)
  let x3 := Nat.lor x2 (Nat.shiftLeft x (2 * d))
  let x6 := Nat.lor x3 (Nat.shiftLeft x3 (3 * d))
  let x12 := Nat.lor x6 (Nat.shiftLeft x6 (6 * d))
  Nat.lor x12 (Nat.shiftLeft x3 (12 * d))

private def gapChoices (u available d : Nat) : Nat × Nat :=
  let d2 := 2*d
  let d3 := 3*d
  let d6 := 6*d
  let d9 := 9*d
  let d12 := 12*d
  let a2 := Nat.land available (Nat.shiftRight available d)
  let a3 := Nat.land a2 (Nat.shiftRight available d2)
  let a6 := Nat.land a3 (Nat.shiftRight a3 d3)
  let a12 := Nat.land a6 (Nat.shiftRight a6 d6)
  let a15 := Nat.land a12 (Nat.shiftRight a3 d12)
  let u1 := Nat.shiftRight u d
  let u2 := Nat.shiftRight u d2
  let ux := Nat.xor u u1
  let s := Nat.xor ux u2
  let c := Nat.lor (Nat.land u u1) (Nat.land ux u2)
  let s1 := Nat.shiftRight s d3
  let s2 := Nat.shiftRight s d6
  let s3 := Nat.shiftRight s d9
  let s4 := Nat.shiftRight s d12
  let x1 := Nat.xor s s1
  let y1 := Nat.xor x1 s2
  let carry1 := Nat.lor (Nat.land s s1) (Nat.land x1 s2)
  let x2 := Nat.xor y1 s3
  let parity := Nat.xor x2 s4
  let carry2 := Nat.lor (Nat.land y1 s3) (Nat.land x2 s4)
  let c1 := Nat.shiftRight c d3
  let c2 := Nat.shiftRight c d6
  let c3 := Nat.shiftRight c d9
  let c4 := Nat.shiftRight c d12
  let a := Nat.lor c c1
  let b := Nat.lor c2 c3
  let e := Nat.lor c4 carry1
  let ab := Nat.lor a b
  let ef := Nat.lor e carry2
  let any := Nat.lor ab ef
  let repeat1 := Nat.lor (Nat.land c c1) (Nat.land c2 c3)
  let repeat2 := Nat.lor (Nat.land c4 carry1) (Nat.land e carry2)
  let repeat3 := Nat.lor (Nat.land a b) (Nat.land ab ef)
  let repeats := Nat.lor (Nat.lor repeat1 repeat2) repeat3
  let valid := Nat.land a15 (Nat.xor any repeats)
  let three := Nat.land valid parity
  let two := Nat.xor valid three
  (dilate15 d two, dilate15 d three)

private def collectChoices (u available : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, two, three => (Nat.land u two, Nat.land u three)
  | n + 1, two, three =>
    let gaps := gapChoices u available (n+1)
    collectChoices u available n (Nat.lor two gaps.1) (Nat.lor three gaps.2)

private def pickPool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.xor M (Nat.lor s.1 s.2))
  let pools := collectChoices u (Nat.lor u s.2) 15 0 0
  let raw := preferPool g M pools.1 (preferPool g M pools.2 u)
  let upper := Nat.land raw (tiles g (Nat.xor (low 218) (low 96)))
  Nat.land M (preferPool g M upper raw)

private lemma pickPool_sub {g M : Nat} {s : Nat × Nat} {i : Nat}
    (h : Bit (pickPool g M s) i) : Bit M i :=
  (bit_and.mp h).1

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (pickPool g M s)

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i :=
  pickPool_sub (firstPerLane_sub h)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (448 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (448 * 2 ^ g) := tiles_bound g (low_lt_448 hN)
  have hpool_lt : pickPool g M s < 2 ^ (448 * 2 ^ g) :=
    lt_of_le_of_lt (le_of_sub_bits (fun _ h => pickPool_sub h)) hMlt
  have hmask_lt : pickMask g M s < 2 ^ (448 * 2 ^ g) :=
    lt_of_le_of_lt (le_of_sub_bits (fun _ h => pickMask_sub_M s h)) hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  exact firstPerLane_uniq (by omega) hpool_lt hj hy hz hby hbz

private def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 448 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

private lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (448 * 2 ^ g)) (h2lt : s.2 < 2 ^ (448 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 448 * 2 ^ g
  have hoff : Nat.shiftLeft 448 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g)) < 2 ^ (448 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 448 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g)) < 2 ^ (448 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 448 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 448 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 448 * k := Nat.mul_le_mul_left 448 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 448 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 448 * k + x - off = 448 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 448 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 448 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 448 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (448 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 448 * (j + 2 ^ g) + x - off = 448 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 448 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 448 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (448 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 448 * (j + 2 ^ g) + x - off = 448 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def branchCounts : List Nat := [0, 0, 0, 0, 0, 22, 61, 30, 18, 16, 16, 10, 7, 6, 4, 7, 1, 2]
private def branchOrder : Nat := 0x803d8d2100a07060200d60e0901d414120c0b05d7d0cecc1a1816d5d3241e1c1513110f0dd1cfcac8c6c4c2c0be2a282221201b19cdcbc9c7bcbab832302e2c2625231f1dc5c3c1b6b4b2b042403c3a3836342d2b2927bfbdbbb9b7b5b3b1afaeacaaa8a2a08987695a4e4a46443e3d393733312fadaba9a7a6a5a4a3a19e9d9c9b9a99989796959493918f8e8d8c8b8a88868483827e7d7b666564605e5c585655545352504d4c4b4948474543413f3b359f92908581807f7c7a6a68676362615f5d5b5957514f

private def readBranchIndex : List Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | [], _, _, index, used => (index, used)
  | count :: rest, bits, digitsSoFar, index, used =>
    let next := Nat.add (Nat.mul digitsSoFar 2) (Nat.land bits 1)
    let consumed := used + 1
    if Nat.ble (next + 1) count then (index + next, consumed)
    else readBranchIndex rest (Nat.shiftRight bits 1) (next - count) (index + count) consumed

private def readLongBranch (code : Nat) : Nat × Nat :=
  let digitsSoFar := Nat.shiftRight (Nat.land code (low 19)) 1
  let part := readBranchIndex branchCounts digitsSoFar 0 0 1
  (Nat.land (Nat.shiftRight branchOrder (8 * part.1)) 255, Nat.shiftRight code part.2)

private def quickBranches : Nat := 0x5c809e807f70879041808c806170bf904d8096806870ab8090707e805970000054809a807a703d909f7086805d70af90488091806370a580817065805170000056809c807c704a903b808a805f70b7904b8094806770a78085707b8057700000528098806a703190927083805b70a89045808e806270a380807060804f70000058809d807f705a903f808b806170bb904c8095806870a98090707d8059700000538099807a7037909f7084805d70ac9047808f806370a480817064805170000055809b807c704490358088805f70b390498093806770a6808570668057700000508097806a70ad80927082805b70a09043808d806270a18080705e804f7000005c809e807f70699041808c806170bd904d8096806870ab8090707e805970000054809a807a7039909f7086805d70ae90488091806370a580817065805170000056809c807c7046903b808a805f70b5904b8094806770a78085707b8057700000528098806a702f90927083805b70a29045808e806270a380807060804f70000058809d807f704e903f808b806170b9904c8095806870a98090707d8059700000538099807a7033909f7084805d70aa9047808f806370a480817064805170000055809b807c703e90358088805f70b190498093806770a6808570668057700000508097806a70ad80927082805b70899043808d806270a18080705e804f7

private def readBranch (code : Nat) : Nat × Nat :=
  let key := Nat.shiftRight (Nat.land code 511) 1
  let entry := Nat.land (Nat.shiftRight quickBranches (Nat.shiftLeft key 4)) 65535
  let used := Nat.land entry 15
  if Nat.beq used 0 then readLongBranch code
  else (Nat.shiftRight entry 4, Nat.shiftRight code used)

private def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := (readBranch code).1
      let bit := Nat.shiftLeft 1 p
      let l := collect h ((readBranch code).2) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 448 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩

private lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := (readBranch code).1
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h ((readBranch code).2) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h ((readBranch code).2) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 448 * j + x < 448 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 448 * j + x < 448 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 448 * l.size ≤ 448 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 448 * (l.size + j) + x - 448 * l.size = 448 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 448 * l.size ≤ 448 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 448 * (l.size + j) + x - 448 * l.size = 448 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩

private def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False

private lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (448 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (448 * off))) (448 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 448 * (k + off) - 448 * off = 448 * k by rw [Nat.mul_add]; omega]

private lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


private def allClosed (N g active : Nat) (s : Nat × Nat) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  Nat.beq (Nat.land (diffuse 8 clashes) active) active

private lemma allClosed_sound {N g j active : Nat} {s : Nat × Nat} {c : Nat → Bool}
    (hN : N ≤ 218) (hj : j < 2 ^ g) (hs : StateOk N g j c s) (ha : Bit active (448 * j))
    (hcheck : allClosed N g active s = true) : False := by
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low N))
  have heq : Nat.land (diffuse 8 clashes) active = active := Nat.beq_eq.mp hcheck
  rw [← heq] at ha
  obtain ⟨x, hx, hcx⟩ := (diffuse_bit 8 clashes (448 * j)).mp (bit_and.mp ha).1
  obtain ⟨hrb, hm⟩ := bit_and.mp hcx
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_448 hN) hj (by change x < 256 at hx; omega)).mp hm)
  have hr := hs.1 x hxN (bit_and.mp hrb).1
  have hb := hs.2.1 x hxN (bit_and.mp hrb).2
  exact Bool.noConfusion (hr.symm.trans hb)

private def lanesLo (g data : Nat) : Nat := Nat.land data (low (Nat.shiftLeft 448 g))

private def lanesHi (g data : Nat) : Nat := Nat.shiftRight data (Nat.shiftLeft 448 g)

private lemma lanesLo_at {g j x data : Nat} (hj : j < 2 ^ g) (hx : x < 448)
    (hb : Bit data (448 * j + x)) : Bit (lanesLo g data) (448 * j + x) := by
  refine bit_and.mpr ⟨hb, bit_low.mpr ?_⟩
  rw [tiles_shift_eq]
  omega

private lemma lanesHi_at {g j x data : Nat}
    (hb : Bit data (448 * (j + 2 ^ g) + x)) : Bit (lanesHi g data) (448 * j + x) := by
  unfold lanesHi
  rw [bit_down, tiles_shift_eq]
  rwa [show 448 * j + x + 448 * 2 ^ g = 448 * (j + 2 ^ g) + x by rw [Nat.mul_add]; omega]

private def clashMarkers (N g : Nat) (s : Nat × Nat) : Nat :=
  diffuse 8 (Nat.land (Nat.land s.1 s.2) (tiles g (low N)))

private def keepActive (N g active : Nat) (s : Nat × Nat) : Nat :=
  Nat.xor active (Nat.land (clashMarkers N g s) active)

private lemma keepActive_sound {N g j active : Nat} {c : Nat → Bool} {s : Nat × Nat}
    (hN : N ≤ 218) (hj : j < 2 ^ g) (hs : StateOk N g j c s)
    (ha : Bit active (448 * j)) : Bit (keepActive N g active s) (448 * j) := by
  have hnone : ¬ Bit (clashMarkers N g s) (448 * j) := by
    intro h
    unfold clashMarkers at h
    obtain ⟨x, hx, hcx⟩ := (diffuse_bit 8 _ _).mp h
    obtain ⟨hrb, hm⟩ := bit_and.mp hcx
    have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_448 hN) hj (by change x < 256 at hx; omega)).mp hm)
    have hr := hs.1 x hxN (bit_and.mp hrb).1
    have hb := hs.2.1 x hxN (bit_and.mp hrb).2
    exact Bool.noConfusion (hr.symm.trans hb)
  have hclean : (clashMarkers N g s).testBit (448 * j) = false := by
    cases h : (clashMarkers N g s).testBit (448 * j)
    · rfl
    · exact False.elim (hnone h)
  unfold Bit at ha ⊢
  unfold keepActive
  rw [testBit_xor', testBit_land', ha, hclean]
  rfl

private def compactLanes : Nat → Nat → (Nat × Nat) → Block
  | 0, active, s => if active = 0 then ⟨0, 0, 0, 0⟩ else ⟨1, s.1, s.2, 0⟩
  | g + 1, active, s =>
    if active = 0 then ⟨0, 0, 0, 0⟩ else
      let l := compactLanes g (lanesLo g active) (lanesLo g s.1, lanesLo g s.2)
      let r := compactLanes g (lanesHi g active) (lanesHi g s.1, lanesHi g s.2)
      let off := 448 * l.size
      ⟨l.size + r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

private lemma lanesHi_fact {g j N m : Nat} {c : Nat → Bool} {b : Bool}
    (h : Fact N c b (j + 2 ^ g) m) : Fact N c b j (lanesHi g m) := by
  intro x hx hb
  apply h x hx
  unfold AtBit
  have hs : 448 * (j + 2 ^ g) + x = 448 * j + x + Nat.shiftLeft 448 g := by
    rw [tiles_shift_eq, Nat.mul_add]
    omega
  rw [hs]
  exact bit_down.mp hb

private lemma compactLanes_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ g active (s : Nat × Nat) {j : Nat}, j < 2 ^ g → Bit active (448 * j) →
      Fact N c true j s.1 → Fact N c false j s.2 →
      let z := compactLanes g active s
      ∃ k < z.size, Fact N c true k z.red ∧ Fact N c false k z.blue
  | 0, active, s, j, hj, ha, fr, fb => by
    have hj0 : j = 0 := by simpa using hj
    subst j
    have hnz : active ≠ 0 := fun h => by simp [h, Bit] at ha
    simp only [compactLanes, hnz, if_false]
    exact ⟨0, by decide, fr, fb⟩
  | g + 1, active, s, j, hj, ha, fr, fb => by
    have hnz : active ≠ 0 := fun h => by simp [h, Bit] at ha
    simp only [compactLanes, hnz, if_false]
    let l := compactLanes g (lanesLo g active) (lanesLo g s.1, lanesLo g s.2)
    let r := compactLanes g (lanesHi g active) (lanesHi g s.1, lanesHi g s.2)
    by_cases hlo : j < 2 ^ g
    · have hlow : Bit (lanesLo g active) (448 * j) := by
        simpa using lanesLo_at (x := 0) hlo (by decide) (by simpa using ha)
      obtain ⟨k, hk, hr, hb⟩ := compactLanes_cover hN g (lanesLo g active)
        (lanesLo g s.1, lanesLo g s.2) hlo hlow (fact_and_left fr) (fact_and_left fb)
      have hkl : k < l.size := hk
      refine ⟨k, lt_of_lt_of_le hkl (Nat.le_add_right _ _), ?_, ?_⟩
      · intro x hx hx'
        exact hr x hx ((join_lo (show 448 * k + x < 448 * l.size by omega)).1 hx')
      · intro x hx hx'
        exact hb x hx ((join_lo (show 448 * k + x < 448 * l.size by omega)).1 hx')
    · let q := j - 2 ^ g
      have hq : q < 2 ^ g := by rw [pow_succ] at hj; dsimp [q]; omega
      have hjq : j = q + 2 ^ g := by dsimp [q]; omega
      have ahigh : Bit (lanesHi g active) (448 * q) := by
        simpa using lanesHi_at (g := g) (j := q) (x := 0) (by simpa [← hjq] using ha)
      have fr' : Fact N c true q (lanesHi g s.1) := lanesHi_fact (hjq ▸ fr)
      have fb' : Fact N c false q (lanesHi g s.2) := lanesHi_fact (hjq ▸ fb)
      obtain ⟨k, hk, hr, hb⟩ := compactLanes_cover hN g (lanesHi g active)
        (lanesHi g s.1, lanesHi g s.2) hq ahigh fr' fb'
      have hkr : k < r.size := hk
      refine ⟨l.size + k, Nat.add_lt_add_left hkr _, ?_, ?_⟩
      · intro x hx hx'
        have hcut : 448 * l.size ≤ 448 * (l.size + k) + x := by rw [Nat.mul_add]; omega
        have hidx : 448 * (l.size + k) + x - 448 * l.size = 448 * k + x := by rw [Nat.mul_add]; omega
        have hbit := (join_hi hcut).mp hx'
        rw [hidx] at hbit
        exact hr x hx hbit
      · intro x hx hx'
        have hcut : 448 * l.size ≤ 448 * (l.size + k) + x := by rw [Nat.mul_add]; omega
        have hidx : 448 * (l.size + k) + x - 448 * l.size = 448 * k + x := by rw [Nat.mul_add]; omega
        have hbit := (join_hi hcut).mp hx'
        rw [hidx] at hbit
        exact hb x hx hbit

private def fitLanes (size : Nat) : Nat :=
  if size ≤ 1 then 0 else (size - 1).log2 + 1

private lemma fitLanes_bound (size : Nat) : size ≤ 2 ^ fitLanes size := by
  unfold fitLanes
  split
  · simpa
  · have h : size - 1 < 2 ^ ((size - 1).log2 + 1) := Nat.lt_log2_self
    omega

private def advanceUntil (M active : Nat) : Nat → (Nat × Nat) → Nat × Nat
  | 0, s => s
  | r + 1, s =>
    let next := step M s
    if Nat.beq next.1 s.1 || Nat.beq (Nat.land (diffuse 8 (Nat.land next.1 next.2)) active) active then next
    else advanceUntil M active r next

private lemma advanceUntil_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g)
    {c : Nat → Bool} (hn : ¬ Goal N c) (active : Nat) :
    ∀ r s, StateOk N g j c s → StateOk N g j c (advanceUntil (tiles g (low N)) active r s)
  | 0, _, hs => hs
  | r + 1, s, hs => by
    have hnext := step_sound hN hj hn hs
    simp only [advanceUntil]
    split
    · exact hnext
    · exact advanceUntil_sound hN hj hn active r _ hnext

private def closeCompacted (N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, active, s => allClosed N g active s
  | r :: rest, g, active, s =>
    let keep := keepActive N g active s
    if keep = 0 then true else
      let z := compactLanes g keep s
      let g0 := fitLanes z.size
      let M := tiles g0 (low N)
      let packed := (Nat.land z.red M, Nat.land z.blue M)
      let active0 := Nat.land (tiles g0 1) (low (448 * z.size))
      let next := splitLanes g0 M packed
      let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 448 g0))
      closeCompacted N rest (g0 + 1) active1 (advanceUntil (tiles (g0 + 1) (low N)) active1 r next)

private lemma closeCompacted_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hn : ¬ Goal N c) :
    ∀ (rounds : List Nat) {g j active : Nat} {s : Nat × Nat},
      j < 2 ^ g → StateOk N g j c s → Bit active (448 * j) →
      closeCompacted N rounds g active s = true → False
  | [], _, _, _, _, hj, hs, ha, hcheck => allClosed_sound hN hj hs ha hcheck
  | r :: rest, g, j, active, s, hj, hs, ha, hcheck => by
    let keep := keepActive N g active s
    have hkeep : Bit keep (448 * j) := keepActive_sound hN hj hs ha
    have hnz : keep ≠ 0 := fun h => by simp [h, Bit] at hkeep
    simp only [closeCompacted, show keepActive N g active s ≠ 0 from hnz, if_false] at hcheck
    let z := compactLanes g keep s
    let g0 := fitLanes z.size
    let M := tiles g0 (low N)
    let packed := (Nat.land z.red M, Nat.land z.blue M)
    obtain ⟨k, hks, hr, hb⟩ := compactLanes_cover hN g keep s hj hkeep hs.1 hs.2.1
    have hkz : k < z.size := hks
    have hkg : k < 2 ^ g0 := hkz.trans_le (fitLanes_bound z.size)
    have hM : M < 2 ^ (448 * 2 ^ g0) := tiles_bound g0 (low_lt_448 hN)
    have hpacked : StateOk N g0 k c packed :=
      ⟨fact_and_left hr, fact_and_left hb, masked_and_M hN, masked_and_M hN,
        land_lt_of_lt hM, land_lt_of_lt hM⟩
    obtain ⟨k', hbranch, hkg', hnext⟩ := splitLanes_sound hN hkg hpacked
      hpacked.2.2.1 hpacked.2.2.2.1 hpacked.2.2.2.2.1 hpacked.2.2.2.2.2
    let active0 := Nat.land (tiles g0 1) (low (448 * z.size))
    have ha0 : Bit active0 (448 * k) := by
      refine bit_and.mpr ⟨(tile_bit g0 (m := 1) (by decide +kernel) hkg (by decide : 0 < 448)).mpr
        (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
      omega
    have ha1 : Bit (Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 448 g0))) (448 * k') := by
      rw [tiles_shift_eq]
      exact active_step hbranch ha0
    exact closeCompacted_sound hN hn rest hkg' (advanceUntil_sound hN hkg' hn _ r _ hnext) ha1 hcheck

private def windowCap : Nat := 7

private def windowBase (g : Nat) : Nat := min g windowCap

private def windowCount (g : Nat) : Nat := Nat.shiftLeft 1 (g - windowBase g)

private def checkWindow (N g r0 : Nat) (rounds : List Nat) (height code : Nat)
    (s : Nat × Nat) (window : Nat) : Bool :=
  let z := collect (height + 1) code s
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    let base := windowBase g
    let off := window * Nat.shiftLeft 448 base
    let active := Nat.land (tiles base 1) (Nat.shiftRight (low (448 * z.size)) off)
    if active = 0 then true else
      let M := tiles base (low N)
      let red := Nat.land (Nat.shiftRight z.red off) M
      let blue := Nat.land (Nat.shiftRight z.blue off) M
      closeCompacted N rounds base active (advanceUntil M active r0 (red, blue))
  else false

private lemma checkWindow_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {rounds : List Nat} {s : Nat × Nat}
    (hc : ∀ i : Fin (windowCount g), checkWindow N g r0 rounds height code s i.val = true) :
    ClosedState N s := by
  intro c hn fr fb
  let z := collect (height + 1) code s
  have hcount : 0 < windowCount g := by
    rw [windowCount, shl_eq, one_mul]
    exact Nat.two_pow_pos _
  have bound : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    have c0 := hc ⟨0, hcount⟩
    change (if Nat.ble z.size (Nat.shiftLeft 1 g) then _ else false) = true at c0
    split at c0
    · assumption
    · contradiction
  have hz : z.size ≤ 2 ^ g := by simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp bound
  obtain ⟨_, j, hj, hr, hb⟩ := collect_cover hN (height + 1) code s fr fb
  have hjz : j < z.size := hj
  let base := windowBase g
  let i := j / 2 ^ base
  let k := j % 2 ^ base
  have hpow : 0 < (2 : Nat) ^ base := Nat.two_pow_pos _
  have hk : k < 2 ^ base := Nat.mod_lt _ hpow
  have heq : k + 2 ^ base * i = j := Nat.mod_add_div _ _
  have hprod : windowCount g * 2 ^ base = 2 ^ g := by
    change Nat.shiftLeft 1 (g - base) * 2 ^ base = _
    rw [shl_eq, one_mul, ← pow_add, Nat.add_comm (g - base) base]
    rw [Nat.add_sub_of_le (show base ≤ g from Nat.min_le_left _ _)]
  have hi : i < windowCount g := by
    apply (Nat.div_lt_iff_lt_mul hpow).2
    rw [hprod]
    exact hjz.trans_le hz
  let off := i * Nat.shiftLeft 448 base
  have shift (x : Nat) : 448 * k + x + off = 448 * j + x := by
    dsimp only [off]
    rw [tiles_shift_eq, ← heq, Nat.mul_add]
    rw [show i * (448 * 2 ^ base) = 448 * (2 ^ base * i) by ac_rfl]
    omega
  let active := Nat.land (tiles base 1) (Nat.shiftRight (low (448 * z.size)) off)
  have ha : Bit active (448 * k) := by
    refine bit_and.mpr ⟨(tile_bit base (m := 1) (by decide +kernel) hk (by decide : 0 < 448)).mpr
      (by simp [Bit] : Bit 1 0), bit_down.mpr (bit_low.mpr ?_)⟩
    have hshift := shift 0
    omega
  have hnz : active ≠ 0 := fun h => by simp [h, Bit] at ha
  let M := tiles base (low N)
  let red := Nat.land (Nat.shiftRight z.red off) M
  let blue := Nat.land (Nat.shiftRight z.blue off) M
  have hM : M < 2 ^ (448 * 2 ^ base) := tiles_bound base (low_lt_448 hN)
  have hfact (color : Bool) (bits : Nat) (fact : Fact N c color j bits) :
      Fact N c color k (Nat.land (Nat.shiftRight bits off) M) := by
    intro x hx h
    apply fact x hx
    change Bit bits (448 * j + x)
    rw [← shift]
    exact bit_down.mp (bit_and.mp h).1
  have hs : StateOk N base k c (red, blue) :=
    ⟨hfact true z.red hr, hfact false z.blue hb, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM, land_lt_of_lt hM⟩
  refine closeCompacted_sound hN hn rounds hk (advanceUntil_sound hN hk hn active r0 _ hs) ha ?_
  have checked := hc ⟨i, hi⟩
  change (if Nat.ble z.size (Nat.shiftLeft 1 g) then
    if active = 0 then true else closeCompacted N rounds base active (advanceUntil M active r0 (red, blue))
    else false) = true at checked
  simpa only [bound, if_true, hnz, if_false] using checked

private lemma chkN (g r0 : Nat) (rounds : List Nat) (height code : Nat) {s : Nat × Nat}
    (hc : ∀ i : Fin (windowCount g), checkWindow 218 g r0 rounds height code s i.val = true
      := by intro i; fin_cases i <;> decide +kernel) : ClosedState 218 s :=
  checkWindow_sound (by decide) hc


private def rootR : Nat := 0x2000000000000000000000001000000000000000000000000000000
private def rootB : Nat := 0xfff000000000000000000000000000

private lemma rootR_bits : ∀ x : Fin 218, Bit rootR x.val ↔ x.val = 120 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

private lemma rootB_bits : ∀ x : Fin 218, Bit rootB x.val ↔ 108 ≤ x.val ∧ x.val < 120 := by
  dsimp only [Bit]
  decide +kernel

private def redExtension (r : Fin 217 → Bool) (x : Nat) : Bool :=
  if hx : x < 217 then r ⟨x, hx⟩ else true

private lemma redExtension_eq {r : Fin 217 → Bool} {x : Nat} (hx : x < 217) :
    redExtension r x = r (Fin.ofNat 217 x) := by
  simp [redExtension, hx, Fin.ofNat, Nat.mod_eq_of_lt hx]

private lemma ending_index {a d t : Nat} (he : a + 2 * d = 217) (ht : t ≤ 2) :
    217 - (2 - t) * d = a + t * d := by
  rw [Nat.sub_mul]
  have hle := Nat.mul_le_mul_right d ht
  omega

/-- For an admissible prefix, a progression in its red extension is exactly a red triple ending at 217. -/
private lemma redExtension_goal_iff {r : Fin 217 → Bool}
    (noRed : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (noBlue : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    Goal 218 (redExtension r) ↔
      ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
        r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  constructor
  · rintro ⟨b, a, d, hd, hlast, hprog⟩
    cases b with
    | true =>
      change a + 2 * d < 218 at hlast
      by_cases hprefix : a + 2 * d < 217
      · exfalso
        apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd hprefix
        intro t
        have ht : t.val ≤ 2 := by omega
        have hterm : a + t.val * d < 217 :=
          lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a) hprefix
        rw [← redExtension_eq (r := r) hterm]
        exact hprog ⟨t.val, by omega⟩ ht
      · have he : a + 2 * d = 217 := by omega
        refine ⟨⟨d, by omega⟩, hd, ?_⟩
        intro t
        have ht : t.val < 2 := t.isLt
        have hterm : a + t.val * d < 217 := by
          rw [← he]
          exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ht hd) a
        change r (Fin.ofNat 217 (217 - (2 - t.val) * d)) = true
        rw [ending_index he (Nat.le_of_lt ht), ← redExtension_eq (r := r) hterm]
        exact hprog ⟨t.val, by omega⟩ (Nat.le_of_lt ht)
    | false =>
      exfalso
      change a + 14 * d < 218 at hlast
      have hne : a + 14 * d ≠ 217 := by
        intro he
        have hend : redExtension r (a + 14 * d) = false := hprog ⟨14, by decide⟩ (by decide)
        simp [he, redExtension] at hend
      have hprefix : a + 14 * d < 217 := by omega
      apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hprefix
      intro t
      have ht : t.val ≤ 14 := by omega
      have hterm : a + t.val * d < 217 :=
        lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a) hprefix
      rw [← redExtension_eq (r := r) hterm]
      exact hprog t ht
  · rintro ⟨d, hd, hpair⟩
    let a := 217 - 2 * d.val
    have he : a + 2 * d.val = 217 := by dsimp [a]; omega
    refine ⟨true, a, d.val, hd, by change a + 2 * d.val < 218; omega, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    by_cases hbefore : t.val < 2
    · have hterm : a + t.val * d.val < 217 := by
        rw [← he]
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hbefore hd) a
      rw [redExtension_eq hterm, ← ending_index he (Nat.le_of_lt hbefore)]
      exact hpair ⟨t.val, hbefore⟩
    · have ht2 : t.val = 2 := by omega
      rw [ht2, he]
      simp [redExtension]

private theorem closed_to_H2 (hclosed : ClosedState 218 (rootR, rootB)) : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro r hr108 hr120 hmid noRed noBlue
  by_contra hno
  apply hclosed (redExtension r) (fun hg => hno ((redExtension_goal_iff noRed noBlue).mp hg))
  · intro x hx hbit
    have hxred : x = 120 ∨ x = 217 := (rootR_bits ⟨x, hx⟩).mp (by simpa [AtBit] using hbit)
    rcases hxred with rfl | rfl
    · rwa [redExtension_eq (by decide : 120 < 217)]
    · simp [redExtension]
  · intro x hx hbit
    have hxblue : 108 ≤ x ∧ x < 120 := (rootB_bits ⟨x, hx⟩).mp (by simpa [AtBit] using hbit)
    have hlt : x < 217 := by omega
    rw [redExtension_eq hlt]
    rcases Nat.eq_or_lt_of_le hxblue.1 with rfl | hlo
    · exact hr108
    · simpa [Fin.ofNat, Nat.mod_eq_of_lt hlt] using hmid ⟨x, hlt⟩ hlo hxblue.2


private lemma br {s : Nat × Nat} (p : Nat)
    (yes : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (no : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s := branch p yes no

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup0 : ClosedState 218 (0x2000000000000000000000003000800040000000000000000000000, 0xfff000000000000000000000000000) :=
(br 143
(br 85
(chkN 8 3 [2, 3, 2, 6] 12 0xd22e699d6589da31b746838fdd1b78f652de6d8b857a731e23870b0ee2ba8ca3b34995e10ee03e8cc216612b14614773ed699684099485cc7e816dc43d695ad7599b742161dca785ad90f2ddfa59a4fec1749add183bc9877ad1cec7d98590a8cadac1b80d134f00d3824d2972b87e8902ca11b6fa684c792ee7cd33b807e3c29cf91d682486ad6e86b12dd3771e16fa29e66052b80f92e65dbc06b56c12fa5bad721eb4841deb41235696b812b01b8423db80dd3dd1a61a8f85612dda7e6e88cda3099bd7f40d1d5)
(br 149
(chkN 8 3 [2, 2, 3, 5] 13 0xdb85a9ad1f4c427f15081be9b6e35eb70c9bb2e2dd3aea213a8eea379eb8c5483575c2d461b8429abab596698348afa2925c7d1ddbf5ccb1e4cd6e15d0abb2daeade71cffb140b36ba826e363ea93ff7dbce8cdb974c7ff4ac47c7579c7dd729e6dd69b7573143c2f0811f70f0d87bfe3e7bdb917bafa3bffb718d1995f5b4d28aaff19ce8c8434ee905fe1211f4867b11aafb75b8a367c6d1edf76e65ae81ed)
(br 77
(chkN 8 3 [2, 3, 2, 6] 17 0xa34196e6d1975ccb41ce99737568a7cb93088445c8603ea313f07f4541ce882ef5183fe5e91041f65c42cb910562b2e220fe3bf2be996d365d95b76e22c10efecbbbccf74410b4537fe4dc349badc11acc142dce8a8626e750b349de74071dd18a33502da68a31cb376dc22b4354fc8fb1f0b7ad369f4476e02d0c1a3223a4a753e288b4e99eed50778fc754534b6e775b22d51551fb2f6e85cc0ec1aa809a393e8a2bfe63d69e97e2bfcf1fa31f7068a65b1f36d1ba9e69d453ae8318d9b5cc7d57750b02413a793e6d0de0bbb06fcd081)
(chkN 9 3 [3, 3, 3, 6] 18 0x118f030401750ee7382b6010038fcbc11576c6d81c7e1a3197cb41a4d4f85284ba8349edc29fb518a76f5a114ccbe56b6d156e0d117d5b708a3dbdd10d148afa216d1111549b6b48b5bd30322f51e122b0bd5080dc2535b970c30f7418fc103a78f2cc072d184bead02cbfa8773aa8cd4f5c35b31fc210596cc0b0dbad24163ed201cb84aca32111310c40d695a6eb1352b41deb48f94e3f86abd8350fe5bca4c7e762812cfc739da93106a379d1886fdbb30233f65d149ff0cfc0a29ad68cb8ec1f98c155c27c869d18f9daaeb77510d460cb155cae821a25fc7cc4ea3a976ae043506e75024dc04344dd0c047797ce31df321dc6a049b91adc55cd5b6b7085873aed082d46ef105af3113f09fb0f9d085736f1f67f07e470d6ae0cf19d5885904db0b61958c4874601f42a3d3c2029c7f2f046a621616e2e07d868f499504b30971859b661ca57b731e2907e4bf99f98c106bc60dea46be75a13eea163ef6c65f6d1defcdbf336d187b51e9b095a167ee5426d9b6a4e35e85958118ab4421d588598f8ba8f0984ad53b728c535a0dd21d48547af32e1275171c67ba79c66609878ac6277c57b61606a807cee42a310cbea7db736e3bad004778f8a5559f88406ae39f35ad0b8bd7))))
(br 157
(br 101
(chkN 7 3 [2, 3, 3, 5] 10 0x36cc7d67b6c24292b0a4ad1d2708fa6d5691649edf6d8774b36e9e58cb32cef5da540f3cb8fcf294643a6b5e523b24d6ccba4b9e3e94eebcc6f4c59a9cb33ec38c7b2d1a97794e51b0a98fe568edcf2b6b)
(br 77
(chkN 8 3 [2, 2, 3, 5] 14 0xd333f1daae0fcc42c3b558abd0b80127c9fc2cad4689f0bd52abec13a9fed575f14d4431562852abe8059624820221469df56cca7552acffc7d59e981fb2c76542dd436a3ef2ab8da1a5b9062304beedc3e99ee82634ca0bd205374a9bad7f4c32232de36746927c23cbf75469972bd08b70c51c9fc7dba068cd28d6d91aab94ad4688637a6020c60e9d1ae7bc82afa0aa7d58a0fa5ff54aba64ee929d55271a7d88d940ba8db930a99b2815ba338b1b40b7d35f9dd3a35b)
(br 89
(chkN 8 3 [3, 3, 2, 5] 15 0x24caa6ed302d2671b5ff99be49aa82c23951551dac43d3753f48632195bcdecc71994e90c6de388d6e8b1a54853a55f013135349a50c43dd31751b664f357baed213e2d0f9b852a8adab665226f5648b86337218a7e998b1d49afe47ca4c7d2fdba437502f548e6a171e190cba89bba90c84356d010a03aea5b842b70ef999056164275021b4c89c866f9e716a7ec71f9a4d163324de62798e56cc19528b11aa4eb1463f37314249bccc4d42d5855d79d628740b1062b8fcc766b49904b7d35229014e8a56f660ea67ae0bf2113eda31699d02714856f5677)
(br 81
(chkN 8 3 [2, 2, 3, 6] 16 0x10853f4a93b2629f30eba385092902c254651c9a6e4f8647748b665ace0c3102db9dc295981659de162740d19461d763f8fd7f027781f4bd5f07d27c240827c0cbe6665db71eb8f813189fa1024a4364f908a68c1bc9c6e98cb874585316d334f2c2805d3a9518864e5487658299654ec1ad394e121abefd8534e142bab12f520cfa9dc24d37d87035cba715adf981dca9a8f3f51a8de4e292f1271ac7a2f6c028d00a34a49f19e983515d1c50db9bf59e99a68a54472be141da94ffe22a9cb5beb327e0d54a7fc62d20f0b07464afba0a916a7e14cf5200a354ff768c01a31732c799bea433470e25fb4bdf99ea547f6274a98d37055185d6ccbb741b817d12fd0ca3dd08637a611db8c5fa06cc62477db4a2d5e5)
(chkN 9 4 [2, 3, 4, 7] 18 0x12fcfc6a1563567c9d65de78f84c515d242bee98f8a62bab10d3627541c5220ee0f9249f53f1268327d14daea017cc0b569d258f0251e8ca32b0a79bf27dbaea0a7ce9cef8f8118f83e03ea434eaa0df648afc2bfa6f3c7c3a043551b9f98fb9f9dd562d68d7a1ca628476e9265db74901e1bf0aa77981c7d09249a14a4adb1c563bfa0dd477022200baa1630a6b45ea76ccfa3ea8d355a1324a33e89bce9b58810cde76cd461325a4ad6953a671849b62e2ce49a81d6d33e14f1319adf27c48ae8c43e1638c8d09b746a433e4f8a3231d5eba81005d44951813127c3ec9290fb2534cc6b01369f4776e5189349f565b2e846a753cc6a52a335811ea04343cf9a95182d6c5eb8324f99f26e27cd49a2cda70f934af8d8e7d9f71b762c27d6e0d8bfe33fe4fb3e77ff509f75d2f834b71936cb7218cd184c90238a07c36dba915ff73e4687090a08d4bae879b823528f8a47aa94dd9f34d6e59e5c268c7ac535917a6078afc4795b7754209fbaeabaf0161a37c770905b8dfcdfbf631f3503e77fd5480d52551d452bff35210a1a81acaa4350994890cf9a9decc0346cab9446a46a6d893f514eeb64be1d033a78927c290ddd36ba9571aa1f2dd2fcfd29ad04fbf61f1ae3e0cd1c14da321aeefad1810a6ac8f814257adbadcd38780a24094eaab38b116a48bab2f6cf2918d)))))
(br 129
(br 149
(chkN 8 3 [2, 3, 3, 7] 16 0x26d373ef7e26f1ab622ddf6dbceac055d6ad3701c2cb8ade7c4356c2458ccde3467fed81dafdefd57d726e9d26eb757fb5f80f6d185b96f6c66e24310c384f96f5624459581345f3db6b722c1c73ed81c5257462f788936c563ae262455e79b656a4a3555b03f62dc56877999f0adc256db19ff330adddb463ef8c67d496edb28fceac38e58d069882beffda31d8fc6815b09f75c8d0203adc49dc1279ab2d91a2de2cdb837aea43b792d94a9c091aed01faeab9d5d1ef91deffb42a1527eb82a4e1579c5ad85477c4a2de756699a7d771873c847abcf0aa9e3b47e0ff29bc8923fc97c6eb73ae5d0708f2fa9e872bfb7d)
(chkN 9 3 [3, 4, 4, 7] 17 0xcb8fed160cfda2f0b89468732e9dc451ede1d307785c429c354a815f3e6a4ff89fb883b8ff081bfee0d3f98a673ca8e7f5f332bceb4fb36df7e62aabcb6982bf6a33b3cc29ade7907af28de69a32c7751a6a0e9d6f0c57a9c579bf05b49f6d2bdc23cd561974174f9a674aad7d1fe0b02f482b32536510f2b8bfb30d0641b0c16afe9d69a71c66427c5b6e6e1445958ed1f82b2dabd1fc161855160ba330c161a19cbe61af0b3b18746b61dd380bfb2da7fecff574e34fb3eb2d940ebeb7ff09be63e828a95853a68555e59bf19656f4057db1f2b1dcdccb087eda65691f2eb7ff37882048fee7eb4ea6a06f538f909d70859e679958526f06fc7f085c6f5c29fec29d3ade5b0aa8aba39d0b76fa0ca777b0c1602e9c77961bea85146a7658a33be70b0efa75b3eeae983b0bfdf19a122a7746017efa8c2f4ffcece66a2769d740e3132e9c8356deadf9f681587a7506e60aa9e3cf6c549ced0fa30ea76799cd89082de6aca453ebc0113a0f6cefec13bc9cdb7e60b8716f9529070c407cda653bcc0ea44e1a86bff9fac183f51b887645d3a8e36756c3561885e65e06b04284d63f0586b66dc3c7527f69fba7cb02da61eb8fb0959786dfa8551bee9c0aa30a88d59d9d7295185484283d5c732cdd799e6a6a7f532d06153bc13d42acb159b761fb17e97f02b1d0e4f0acb757860a7af5bd6c0e17b0c5b65b0e9fb47de3a9c56073d6af5c15bd48d4667e1599fbd7ed86ed568531ce9f6c5202a75b65c78d93))
(br 136
(br 83
(chkN 7 3 [2, 2, 3, 6] 12 0x22c869d1e851adc5b2c17a614e9b6f746d9529f4f088b699d81e2f4acae504ed37d34c0f8785566b773084434fce3aa9c8d52f2b66dd8f21df4b656d61667b246b2dc69da2da9b75d435957981e561bf5ebb5f66ef9d181)
(br 68
(chkN 7 2 [3, 2, 2, 6] 13 0x184260493eeb94f19c424267da7c07b28a70a5f1f7746e2cff4c3f6f371adcb31bee20f6cfae3f6cdc6b7bd03b0b525b73d54844b85c76dbbe8a43585f102d470f0a4efc261662a3eb96e337752fb6efb4e0ec2d46ca2765f6ebe83f4cca65317db581ea3798e2b62d9e9b739fdd53a679875f6652dda7b77d8b)
(chkN 9 3 [3, 4, 3, 6] 18 0xd383d7a4d967bed791f11f7bf1b5455e2425b8d3aa7a9234e5f230e0875fd0408424fcbedd170c57ad6db1520addc766001c7b0a374cec2cdb2b00bc7e9d50abdfa4d666394610b158abba2bad0088db742d6a413d3e05c2dbba653e2369cbe1aadc02f7485274cdf904854f96652046e10f265f011d10fa65bbdfd17b77d02f1de0f791df96542ad33b01e0b65c3c15e56a958aa541c0af752654178591f6c13b6c2fce8c6d91c9f6e9663ed3ca57611a99b40ddd1d1f4276e1aecef446893eacc132431ed7cf7a959502cc7d3a2c43b1e32f769e4f8910e17aa0dfeeb6e16fba679056ac9817aa0f2a82f4e8dd414f3b65a1c2f4c298100a0c2dac0d7f5ceca7d5d30b2ae5046dbc4d56b523cc6e05b2d76040bdb8ad05c9fdcf0355a6d655cafa05bd4d1c0953db90d16c2d67ee5ab6614f03f4cec07e51b77d048ed0e1618baa16be70aa0fc2005b7a6167655cb65a3fb075ed2ae33b62c2ad195db79897d3aa83ed3d19562f74a3058fb17b7d328da6154dfa359eee53b47a97c751f6cca775ac753eb9834ea890b1a624a608a6b41223297114f13daea7a8aa0ff682a93aa7a0ba30218f88dbc9f71618cbcfc58b7e3e0435d3c8325ca71f11b0c481dc7d8661d98c7fec46c312ea699571f14e1d1c687d6300449ea8c131a1ee1c95b0dd527d1bbc62435f1edc35d9dea38b327278097d9230a4e3e8d043e94c2faaa34208fef8bfc3bba51c95b2a28f6dc60e89fb28cfafbf3ab)))
(br 87
(br 79
(chkN 7 2 [3, 2, 3, 6] 14 0x31c6c4be245c18de637b6931eac38e5631e5926e379e5023affc6857fb697fae176b5225f29d3799adc66373e3b87aed7d3295fcfa46c10a8f8cbf6db2bc5781e03c3f94b58ebe3bb46ccadb2bf1978fb59db57cb863edf9ced18db97cfa6b552dcd32bf80df4d5fd1dda4f9a62adb06fd5239ccacdbfb1b61fe87a2cfad6a64be7d04ca49f1482a984e8b65fddd9d76dddabd6d75)
(chkN 9 3 [3, 4, 3, 6] 17 0x87c31e83c23c3a1e31e8f6f2c5981e4ee311b6cac05eb91c1533fae47c71b01c75f6c2ec31278e8e6df6e59869330ca85d32529d472b16656f3156d85e11de1bb2c4107f0b7ab0f2e27e1467deb8dc921d9693c20db0a483f4c0a937a8f475dd5afe47d563be1290f5d73afafe317523e1f7af2584c2a74ea8fa19fa32e9f427ae02d962355cc7ae51d683a434ebae110c7d618dc4fcc44e90fae6bc90375263874ca3ed0493755e49eb587557e2315fc98c7ab86d9ff1e83c04d4b582bcc5195c9aa82dd57c7525d0b03c35a3e05abbae1037a308c2d04c64383d260dea41be088c28125d4329a78de9c689b9e8ea6b8dfc770fa8f9378701bd9e3f463b9e91aa5ac097d0f44d1636d4adf4c4beb7c204db693467d1ad48e70a53a6da53c2bf572c8edc69a4e59a6a3079842c21fce8d26d60283c8703d1b9e1df07938d0eac6fd39f2bf98857d8eeab3e86b8d53547185799e669976369e46c58d805c77511f01d8e6b5202cbf55bac6897c26a5af4391fc22350ca4faba03b09ae8cac15bb5f4c33d7e8ea520a7d6d1372b4991dbe50ed0a57269671a02cdc24fa1fe2cc7b373b5f51c35fcffd4c713749cbe922e7a3bdacc723f1bafe1dcd3598243fc7726e22328f0f12e224320a3e4691c1ff0f195b87afb0e06ecb8508d3215a61fe122dc869b84a39ea92faea2350c0f10f2925f5b75d73))
(br 101
(chkN 8 3 [3, 3, 3, 6] 15 0x157e4c773a1f2ccb3b499a6326d1b187c91da69336c59a6a374c4d49dd34d1c6e8cdb06e4d680a2f32e3b03c0f460de3e505d663ec398e1b79ab20ceba35da36c2750ed48c73b59a3fec7d3463cdcf41ed98474dc779167ba53f3a7a300da6d9b1f46e7d6b58268dc6836755189f9671a46c5e989ae78fadb1e99f4e24cc9b46e48531a09ea7c6a48de514ca50ea339e9d26d6b61f4c94e538414fd8513c8edb8ecc69215f8516576c61e7926b309bcd4807eb48d5d1bca3e93409e1269b7ad5273c763da76b2b)
(br 80
(chkN 9 4 [3, 3, 3, 6] 16 0x75c23cd840d196c9d167ea04f5224d2b0291c4fd860849db5b3bd8e56d5174ac49aa83298ae3ebaa3b882b736982c62b54b2805b6aa47dd39823a41fdb72ecb34707f1d8ab9c10eb54aa0f034ea54f2d2cbe618f85329d7147c21625f7385a48eaad1bc3a81c7dcff0b58335a823ce08ae15d072e41e30a42cac310b4106bae131f0264f8963de667c55dbad175ae519584f9f5d4085304f323d1846ea15fa9d23a8ea6dd1a38de065f04fb580897e27d4cbe296d1b62c12cafbb7eb86f2da0809a38115d068d5a4eb4855cba3058134e500b9ba864e317bbda01067c09573babf0a48d3ff1bccb07ae1beeff8a7cdba1a6433febaae04fa3a90d0aff5fc08982332011355b886b57fd49d404ba1fcd20cd54b93412320405a9130cbaa2cdf2f8cf9d5371b6a4deda2bfea5afea30bf4dcea292ea8d3737c79a93aa6e8f3a13e15f990a4ca3cbe0eb854b8f5cdd14cbe130d0afcea268b190208e6ed7f0bf2add6771f8d)
(chkN 9 4 [3, 3, 3, 5] 17 0x27ce632cb73edb04e379d43c6980ed90cb3e336d4c4859c6ab58c32a60d657b7266eb6cb753f4c86a44bf522cf8d268669acd379d0265faf56e32ea3cf4c71fd9911a1a07a08cadc13e506ceae85bed90ea790c73dbe3118c2d267ec9dd30d3373297da65bc3c28d3a7b344653105274e6e0a1397ffc9701118dc11d334caeddf4bd1943c2487adc0532f373e43db119b6dd2a3776f4c271a7ec47b659c3c27d0fd31997c4bfa6323349c372adbbed194ec7551b6b763c0e6bfeda314e16b329e5321d1ba861fb0b0cd1ae8ab1aa30d76726078c217a73736efa66bbfe4334c47370a2671a5eca1e82ea8cbc1611872aa8595e00fa904d524178e45b282cc21763a4a3817ad61abd70a25f0584149a86c072e14c096e6dc216518d584178e059b6177573d8e4be240b5b817c7d7009ee98aa16db458238bca1d86c83965bd3ed07ab6eb9b63dcb03c29c72b1572b2fb64c0d76e8c56018257804f46dd1f69b61b7a6079f6163c442fcc7d493ecc68c02620d5201e20c4a7ae75c0d184bba8d53715c2d5b84351cf8177fc9729ebae803f4755572e8274e7a0074a0cc68c24755ded6be7))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup1 : ClosedState 218 (0x2000000000000000000000003000800004000000000000000000000, 0xfff000040000000000000000000000) :=
(br 143
(br 139
(chkN 6 3 [2, 2, 3, 4] 13 0xed6bc2f02f07daf3d651af827b9af019b983a7b2ba8ba3ebac1ed3282f04f56c15e76cbed36e38c660fb3f9ebdea90436ca6b4201d4f1fc5)
(br 83
(chkN 7 3 [3, 2, 3, 5] 13 0x1ee2b4f41a7505986d741087a6d2dd21f97b47b95bd710ab7b72eef15f1582d863b483ebabe41b299ba8104c5399e7566d9d18af9ee167d82fff72826dd6dc3395081cc3fdb2898e61e59b1e667db8d0f8b2b2cda67e9f62d6dac399b04feda66971bec56ac8369c3ccfe1bb74572c832bcfd1167c227761c5c5)
(br 76
(chkN 7 3 [3, 3, 3, 5] 14 0x26d623c36131690ed23c37500dc22361d6862c32345750e48dae19dd1b76b76bae84b41ce19910f91ba8468439236bcdcc311a2df63a908890dc7cfb48df94f9d486e31308da47571a1953b8d25a569dcebb2e841dc6ea79860e6dd6a5ad721e3309e6fe87683e4629f6b8f75b3b996b461898a84662ad32ea151961cd7d)
(chkN 9 4 [3, 3, 3, 5] 17 0x432b47751e11dfe2e3dce8c95e2185c109b4317e67c41133adbf68a30941723209e11cce8132dfd39c567b8ef16043dbdc885513ad1ddcf848136a0304f405e99c9a416d7f54c38a2b4f5dac330c371ecdcfbdff2cc53f4c2c35b92b186471411cce1396e823c30237008884e975348f5fa32127dcd005c82c0b8a738ac168ba6089b89bf4641be8632b37ed5cab1dc674e587845ed7566914acd7058d27a16edd1417d5643ed017b83d2b229d50cc3fd2ad59dc43016198b088ee839aa24728b9fe75c1fa3fe7b98f18557b2d1df28673508fdd332b4c6e03fc4e93f4fdd2044369c273e2c12a01518d5cf9d4770868584ab811ee1887f411fb4044bf547a40b017a7cecd1c95804778a04605d5facd1b802f7d30f02d14728b9a0f5f4d2f7212750ce5fadd7782172278ccd059de65f686287c6dfe543533e38d1d47a4fd61696e950ef2a438595f160d383e9986c5e19bd8370f3f62c55fb47a6ba0b2ee40b7680f9ee929e7b2ce1e27bef285a34f5e87c0de0a8da594d5ecd31f7a75add3dd970c3df1f0b38da617d95a4f461ba9ee36fa707da04013d619decb873c7a4b571acf298f8f45ac365f4fbfce7b5f95759a1f3f46e3bc5b486b9969c3c3df2d621ed60af3b3365b4f68ea7bb5ef676858f7568f787947967b546256e1a08cf8efda61b3f9df96759bb16d387c55b))))
(br 83
(chkN 9 3 [2, 3, 4, 6] 17 0x1f41da99941853327d41a385b3b6585bc91b24d6b9087663ef3c2ce8cf7a7ab92e2d8ec560463d1f939cb3a31275f96f8e36d659807a3339421a8daf7504811acf741a355a9241ad8de98e4fa2a393e896916725a67459c91304c023d3ea1e25fa09c4927f69c497d01693f6746f9c723dd6f86036cc29f6605c8ab8161c58fb027d131a7e6479d8357cad6eb6e12ef7519ce82ad23aafa43dc569755c4c6c398df5b61f911d469a3e86b1a11deedd6ba8c096821ade5399ba927d091eee341a7e4e9f55f2096a682be6fc2f85ad7837e837f071a2d87747ba04468100b3f00e58f69c16f9ed663698dd37e5b8902766fb09319c9c60f69c19ba25f37e0d4ec1abeea661d9cda604c540f5671c38556c13f625ed6078bf23a83b27a3790fa270e55d8eb655dfa83fba71f4099d8778f4633f55d96b641bf4832dfb02638b4cb359071c9f8120634adeba6c5004faf66d663053826bb31b09f5606f4cc6cbf632f86eb95b1a0f08dfdb375c821bcb2a8639659cc66d9b284db76b798abe182dd707991ad0436a35585397c2f86ed3fb831cfe348d05e5c4dd2fabf887c4c5febcea1)
(br 148
(chkN 9 3 [2, 3, 3, 6] 20 0x3ddadd48c33f17fbbe1fffa7ffe1df2a321fffb5d3709a18c407ed6461189a10a9afa446d52104c2b210ff9be1d48d5fa6f84d2232a92ec29bc59c910e62c87061c8dbce1807b933d4fa2846930e753720f2488cefdac4c9d1e98934d28a92f72dfdd2df669259e8492460d88d6c923969a7dba733bf31e288e0951379d152746f4ddcc866ea28584c67c60ae0b9c0b03f486a223315c7f609e177305d564d148efb115a677cc46b9b483fac48922492750a7dc91ab792dd12223a43092a732ea091b79c3388a863ba24b73308d43dd025cc1668c2875a5a610975c5a238b454250d3711a97c488d12eb3a3922841ccebaa6e498b40f471550d8736f32354e39cb13076610f4b74ab859472c26b26eaf3862e2652f825e4c4f44474d209ee6cb263983c73f3eb0b4c4b5431a70b68c47445ec13f2e18dd4308db4450877d9f0664f6e3b3ce186587e61d9556acff6bfcd10f8cb621b2e0958a7706b92ef8ec1749b6e3b3199e08e4f2926e49e21bac64a7196b098ed1c29b9656124e2fd82b05ba8575a24a6bcc1078e449eb12319927465162fcc0f435849a617b61c90583b7549317908bde28cd2dc53b88e736145398255f475c98f613b5bac767583d1c35a35c6cc4f3601e563bfda4981e0ff6f30ca0c2bfb79c584e7b86b45327d76b4838efb2ce2c3a77461750af7533f24d2f721416ee3c2d23f995a3)
(br 153
(br 138
(chkN 8 3 [3, 2, 3, 5] 14 0x3f40e56e82a56e4394310df472243dd0dd4e2ed469df8335ef21fffb8c8d77c7b912d470338f9f53a248b3e8f302e53b0653bca9e62151b7da1f589d2afb15f05f93fec7e6e358bfd0f07e5bfa2481399c891adf693833332b4c5a16c987b25e6331ca9eeb4380306dd33496be712fc3c468131bb4f3ad724bc36a7d502d97d0f29042a6725ec97d3a7d20b90cd6e248685f413e9888d93266472e23bf3b063a3295817e4c0924a7b1dae9c10fb74cd301ca65c91bc3)
(chkN 9 4 [3, 3, 3, 7] 18 0x9e3293cd663eb06fbdd3ae783b37f1e61f6837d1d8627bd843e7c6fd4c27fbdcb7db9fae7c199dbf6744f6de9f4cc31d86fff43b830fd57f4c3bf337cd7fb73f4fd13dade73b1629bf4492321c98754923cb1ef3a7249453932ffb04a81b1392e39b2c364ba3847179db0f4c551705f4c67d8cd3c30391c7614f237d2196ed7d620b93110fadc7361cb8d1dd6199c9df980be46fa004ce5f041981627224cdf39c734da46ca8e44bee4cc1d40e9a3555a5ee1c9df690306118ce2b34470a7a6762b07ec4837c8fe6274d9ac8ffca1c83e0fcef8673a03e9d391224b4ccc8da43307e199f7f4ef866467eceb49395055da7b918d3331390c48e487a7ac25ccd8619b4cb73690cdf1a6e76e2bf634f9f0cca8cb2ae7c8d0619f2dcf7fd26d1ff073a654188f6f17460dfca3909eb087fa7d391f55f1bf10c43e7caf93c2d2189d31a68673c614ffe8a6e307cf86fdb4fa0c7f39efcf8dfe989bfd8a41b48df95ff337e2c4690f27e98d337dc9f5c613c446f8f4fb17b736e138df5bfa19b5362dfd0c4f96a7c53f36cb8b24c5345b2e2875d67b7254ee1c9f42546a60772acb933182de675b98e81254d61af8a09dcfa28f88490fb62812532a49e53118c5904c7ccb40d94d14a8770bfcb4587756f9e199))
(br 158
(chkN 9 4 [3, 2, 4, 6] 18 0x23159c9ce31fdbb4dad9af70136b69f39b4c75a197d3f32ddda7bc11b77ba08ade794eb82302f28331351fa04c5065a26c38da66281583cd7720538204ec020f61e98042b72b7e978aa10560f29b1e17877a697c687285a4f705b3c02c6f4ce456056e608e5083d1c690b1596fb4b4c73c6cd8d055ca1aa38c080faabddce11c0858031a7b95863ee40b4c650b59e64b9df619c4a6d33b05a724e15c9aab2cac5121686ce741235064680c102de707a0a12b14c2f158d82d2195d6b908537831dcfb841572d2b72d7ec20adcc6edc2721b9f4be087061eb73905343122d1143a63dc37f18e735843b6b54f9ea8e7dc90c64c796cc011ddaee2230488cf78d14cb733eb40c95728421b5b48463b890ee77f56958f7f300f6a0c73e6f8a8484c2d43b7e9f1a4080224ee230060c77ed1162dee359b50f3833da36f9848656e1cfe9ee6872b50145121cc6add840972567b8264b86c9ba5db0439192a4369cb464dc09c1ea64f1be13c6ff3e22a991c2f9534c262a86db8263e8fb37024ded4861590d043a7d721af4c55165f055cb4c8626e06a85b15c6344897dc9f435a9877b5d3d3687660ad4db721b08fa43d30fad603fa68e026a6047dc23ee9d51f4018daa01e04adc5cc186fee7c29b91be5ba18a848722789c4762adb81a30a3b31583c0903965bf1584078aa3803ecdca2d50ac720f94c80b3b150ad041e01ee2e464da69b2a1d1e975)
(br 123
(chkN 9 3 [3, 3, 3, 6] 19 0xb0a7a66b14ed71ae229e8733c0bf8753e9caf6b71470651a3bf4e276b4984fa6e38fb309ccc1d8906f9dce98f159ac8f67e621a746f8e486f6116dfca796263200fd20b53b8e994c4630d4cc93826531907ef7e6786fb884ca71a53dc53a13a7b39b1fa3336f7e598c9660e59f136b3c35f9d5db363dd1c4c37c9c77d3941ef4d0ce465944df5c6b6581e6472327a11a664adc2309021184bcda6faa60d7af9df32233b487a6da34c5c1383d1c0e3b34fcc19871384cdf102e934db3e4db5fdb9df02d1d863b16ed35a94f2b6b277ce9c49b4de69734caad60779b3e63dafc251c69ce84cedb704e641fa7ac3354c0ff668be24dd2d16a25861a32dca484d84c4083a7a2bc1915d5cb5f24e191b3ac2b72c387e23ab75248bc4c46ecd84c723712712984f4cbe3756f991cc1669040be9b25863d71eb88325860219e297615b8930e217b0f72c773116b274b680e8921417217c22892721f39d01d26c966925160897d05397c2f8105f23994e82693c50be12fc2fd3e260be5327477d0df1d5244c6bf4fbeadfb691905ba92d323aa88a470bed3497d2a810fb15b48ccc727d1680ef8f96b90224815b88e7a3966a49f54fb680eaa3b3324a0cefe95033c1f8e45a765cd8277235e3b4d94ecd329f73a4b8924ae39a6763935b4e9d946c1b66da6cf02bfd272a0ace9b69dece2d33594c6ba726cec0f0dafdb7d24a854c4cd58b)
(br 138
(chkN 9 3 [3, 2, 3, 6] 19 0x9a824bfd72081e1b8d374dd4306474afb9209899866332f8a629c10dd9ab747c82921cadd5f08ed62a6615f8d7b24e19a8dd32432be27635ba39350b8bf084c84e3fc15d791caf8ce5fd7f20804974e97ffb0f1f0fff30c34209a814eb3e0998f9084f9f4e8e7d3ad66624e1adff435458cc5bf109c18c3079ae30f1fdd66ab41d82646311ce5b747fbdfb4ff4fd77c3541216bfce86537d5f9b439b88753ead9201822495159551fec7b5a5f10e376bff38ebb1a1f208ddec494309eb57c6dc9e4703825e1e4b581df8797c92a66125ae822474034f7a7c09af86fa15ab504219a7046a20a9f3b371feb1ad5a2bc31c8354343abe172370dec7263e8264fa831d0092f808b8884397c051f43a13b8fd02dd0874fb74ddcae37bb35060f6a8c7d54ee833dc0844f7f31a3586ce61adca1fce31f0798f1815fe1e0f43ca19cd420084cac1dc6f4dba4708634c7943bf8e2b738207707b4e1e53e16f579d9fecd41533f46e0ad57f58eb4b4552789d67c4b29f48655158386372535bc1350c5ff108342e417fc6751623adc2ab923e5ba1969542bc70a62624088e35fedc97836be1201c37d6b08fd66b11c4f2b3ac43cacd68e278907847c2123e98dacf611e0cac0b89239cf6b7321f964c3bf53cfae6933d81e1204c39edaceb092180f42c3cb29f974c11e5f3eb900d9d7287adc663ad4c63c9419d15fcefe5432a419d637c169bfd77161a1847834103c6f84d6e0b50e744ff53e2e6c55079cc6ec9c304a4924a988e936630e474abd8e554b4720ab907855fad1e4d09975)
(br 98
(br 63
(chkN 7 3 [2, 3, 2, 6] 13 0x2e6b318ac39c998f2c53d1c2ca7b1e0f01e1cddf93793189c3583c4c13e38798f391e4c82fbed3e6694d2fd6f8a6e487d72ab2c1639934539a5c46a18842ee674a88ff6ef588eebe325f43b74e42e54cc39e0f878a729d53d9504f8f153b14fc785d1feddcb29e437bf8df1984cb702e869bcef5e992f90e17dbb0f53caa2b1274c278f0bb9196260d609ef0e17439b)
(chkN 9 3 [3, 3, 3, 6] 18 0x18da89deb886d7420cfe0a110c6dc63446ce90cf710a4f5d3455e34892505a67a4d83acd53e82394d9582c49c7553dc162e498cf1e54420b90e38334383e42165becd493d88686ae98831a41d320ee853325bc900b820f8033792aa42cd17eb05d0e55432a8add667c68f80441d22edd1be8d4393aabc902ea673798df63c23a4c385fac058b9ade6c7b4c35c2e2fc412b8f1bfd64fed434e0bea5f3ad6e20f5a1abe3acafc121d6b1af6268470b826e82d05ae439589b1a268f402874ebdfc7c9330498d038fc30b7ca9d91c2b5439ce8cd969fc0ee0a6c3c53505ba38cea90ef61074c2cec2ac79582a8e8763de63653c02fab7f2aa4cc9256e43eb24b1e171cce434c2cec4d87c7c2e6634e5f96eaf88d03862a9515baceb873dc535d78d3b7d24e7493dc87c68558fb9d27df3507793a4cabac15b7f4cebe7d79a5a62774f5e7247e086ba71ef9ab5f54f31be339d2483d624e5a4ca8927a4d6b2483cd3aa24ca81e8421aa66004ef4dba6787a7bb589a03542c5f5fc0de98d78f799cd0e03c1b72dd349bfdcfa611ff4bff5e3b9c112e1ef04ab4fb8c0dc14b84757c7c684e1373bac4d872b04e550e738a2ab5a4c3600f5b980ff318f07959ba87668df63caa12d))
(chkN 6 4 [3, 3, 2, 5] 11 0x570f3685ba3a1e23a63216e23a60afa991a38cf58d3239437c4f09ccf9886268c38f750cf99ef247714fd51d70a74e4ac7b858725692f33de095)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup2 : ClosedState 218 (0x2000000000000000000000003000800100000000000000000000000, 0xfff000044000000000000000000000) :=
(br 82
(br 142
(chkN 9 2 [3, 3, 3, 5] 19 0x69e71ce77055a1be565a16aa82d5a4fe177b0ad554f141be830be57dba0b140b6ea28ef1a052b03a6be2357a8ca6fc698eb54814d31be634695aa4143ff968741069cef8e189ddae289782c106b158b286fdce36557bbd88d17e66b61ce5a5b8241298d1c4a4ee6e8502c6c506a5b266e1a85f0e9243a57f9c6f18ea628cd747bb7419f5bf31ef56286ec94573e38f4f36b2d0d7e63a19f5b1d9ee66798a767aee28dee714e6fabe168e85bc7a6e66b706e8d189adee155bbd914555594d6574616e2f857cb5ee61013b892f70b7972b3898d6f5a38851e6cf3ceb416b705f49b82837cd81e0ae71d0df1af9be6fcc5ce9b9691a8315f56f3b58c64698dacb6f614e7bebe05bbed6676600adaa9dff25eb45577d666963ef77b1ee7b15a2f5c2d519ee5d01dd779ad6b1ee03e738255ad613d4b)
(br 154
(chkN 8 3 [2, 3, 3, 5] 14 0x114262a02e6da7c606a0c26b1f256fc681bba6986621ed74cefd3e77e67c118f07fc5a7b8277123be3b99e4fff4bc7b639dca4c4365dd30772a6be35b18fce491d15a04418182f634dc78e69bd8049bd78a14eb9c6d3ad3ae830b36e5b86dee39151be1239e33ae0b0206a2f538b8dc14b24924ba1a6efad9be379685a5b2bccf13ea77b16e136ddc6623a16834af85ac4e313470f4f72ea9ce69616d8c2b98d1a5799e732d38b1e57abe00ad9cd2e092f6513777e4ca72e9cd2c13316b33b3)
(chkN 9 3 [3, 4, 3, 5] 18 0x13a3882dffc78094772b65201f8f059496e6c1402d07c92713763979aec6f90d2c25b96919e47bb130d657c17ce02e8d96130935bd827fb5d3e28a7b2e289c0d9be5a292dbdf98a36b21e28de57c09a7f86c0f79bddd82d9b906d51405c6a90170e3dd6c7bd6be8fb8f0b7e6ba8e1be6bf57f974251c262787bd3deff7697a6390be1744c69c6d3057128e0b4496dec138b243dada9f719c7140b4b3b837c24b48e724b71a2ee82db3cb42d53f1d8aef616a8e28e34309a5c12a0f6f7a329050ba3a7b451146f9dd6c8d3d95f6ea9e314f8a2d81be33dcdf452d04eb68e13fea4a32d828dfc6dd7013ebde9882e4861dccf3dc4c37cf61329e37a697945d06fe8e4103c9cef9dfb6e24a4416ea3cdc38c9c2c1f5df475185eb616d1f2c09277b024b64ed627853f1a242fc128ff7d15f3de6e27dd8e7f772e98254651e5258991a05f7d51c928c2713ba19ef65b8254cca31bf29e8d0dd39046a52c6518ae525457f49a6ef35b00a6e19eca6fcdf00bcdedce6502ff29cbdb9cee11a028e4e13738f647723711bc637c8d921beb6e75b8b66b2089acfa0ce45f94b1fa65a738affc9cb769b8d1c7bd3e3e8b54fbdb2847923be106e71e504fbd91c7ba7e984f4fc6827c6c2bf9aaddc4398db8d3f7469a3b1ee55f0afa9f920b5185f14f927b8e357f731a2e8cf9ee3771d68e8834f2e836a7ad81bc12a734b0ba966301bb8d1d8cca96b61df7193b1e2785f91a7b8dc02a7d9ed6651ad9e6ea08dca8475b258471363dac92dd2ab733b3)))
(br 74
(br 126
(chkN 7 3 [2, 2, 4, 5] 14 0x2ba6afdefe2ccf5ccb316d1408f76c3952b7854886c259502262afba1d70a4b5997fc083bcd94911e83b8112e6e52e4694b138b16c1bfcdd8c1bfcddcc9b8b634cc8d35c8473653ae7b9eff9e2c289bc120b5c3d29424ddd77ba5b68d3f602fed482d2a6befbdb0a369afc58ccd7c8e5227370a6ae1b8226fcd71b66b7)
(chkN 9 4 [3, 3, 4, 7] 18 0xb6a64b5d837d2f282844cc00f439586d4c96e5140f54daccc48526fa1e2dccc24e4be90f6b044eec7cb67dc1727d88c566624a82463eaf55f9d5a3dc2608f7cd0c7cac7bd3aafce3df3423045f84455f359504a9f622a6118d3b842fa2d051dc75d9e6ff97ffd263b89039763364d07eda4ac6e468fb6d33c51a9b4e3fce1b5f64adc4cc7dce82178852416a986ff6d781105ee862df2a1de4666caa4391990c48eeb64dc251416737915f1dc75d4e687782ca2608c484ce66d334b10c34b3c6efb130bb62982e4da715085cc54a6abbeed44143930b65aa79cdac93415a82d42fa2bf5d87ff926af3d15fb17b8e642416d319eeab88f9ca4e34891a6b5387bad90adf49b516d264c8da7d6e43c67ba2d8933d16a7a93a700fd87a436b126204a19dc0bfaa177d95fcc42807d6dcea76c8257d0665cccfa6d18c84da8a7baae8d2239dd1dfcda53f575bcdf4c0ab908e68392aefeddca3982833b82a77a7c0df2a86878479b8ab915fdb41e98fa629313ee7c66654998898dc834910c68495337f46899062a41c990737d35bd98e70a231a67a0a04f1f7d1ddee09f23099b4bffe53ea5f677cfa554b0c74defce4da3177cbffeb64422919107044298c6620c2f3eb7f3936b6c3e9ee4ff1157c77132b0cf1bfdaa9f1dfcdc2d51b9f39d2ca7d487737231ac92cf135b8140a7a529bee91a63e92a627f94809f4ee33b38b))
(br 70
(br 126
(chkN 7 2 [2, 2, 3, 5] 12 0x258770d1370da5bbf8df81a1436b4d2c525d0b19fd8776100b8e6a3b86f6c0dfc29685f0d81f1601ff6e4a8fb5d1be2d0df6d8536c6f828b52c3ef6c2ce4a78b52af8432d008ee4361fb458cc330d8be2dffb219c974c39b8cc342ec69a67286359cc583eccd2b300a91492cee0594806cca7014b5d15aa736a5acc42bb3713)
(chkN 9 5 [2, 5, 3, 5] 17 0x248df2194829b41841f460b9b0f04325f45a4b3306f8ae106655cfc531f73f615055af0dd4d960b5233115cbc837334bdb0477d921a99e2d9dc939b7209e9f39730cf7d519cc50a7d4ca7cd5dff2d99e15f3bcdb931f3e854cc333b1de2fd8047253f1a82c539b0201469ccf48c24d3eeff81f668ee04ba423607a6ae411c521022291c6837ef6c4837f928d2490906d710f67c6811f45a039a15ff343eba2be427a21f8604a9f39ba469c893bf8e4a8932937f9f5b0e4a84d3e63e53adadf16c6c5b18fadfd86ed82a960ad1968550857e360ddb0a32b0f8a17f9a77d30afada9f29da56f953bf16f8da9fdb0fac7cb61df48fb24a9f677fcf89b522bb647161470604f753e0ba4ec7df5460d923350a0c33e6b26343db930f4dbadb26e19f02a6a771e704edff8ad3e010f71a1a97f53e17cfab636c0b08cfb9cd3bd9856a9e165dc5a43b887cb54d4e87b8b4810090d5c215219f2d1102169ec683d3945b569043ed6a6d25ae2046d65c2d210225a0d5b1416c3f4fbffce5a81f2df91eb5b61754a1014f4bba497e4bf6b18f96a5fedb4811f45a15ae9492c15b53b8d64bb3726d86791cdfdb7842bfa172d31a290d4a6d42bfecdfb48cb525d14c3a8dacfb9b06ed257a5c50b4ba7d092d5851aeb9dc1af3eb74f3402184ad185df42d350d70ed2ba2381e934dd9c913))
(br 126
(chkN 9 3 [3, 5, 4, 6] 18 0x11459e553eb527da4ee237121c137ca6fc6b493ee2af88d693b88c0ab3790df2aaf904463b84867954ff7beb82bf0748825a16a18d2ce48d857e0d26c3aa7f747db590e2df32bf1055f951b9e679b9a6d4f37120b605c7cc0f3985a1d213ed2ecc6be6f9ed3654ee412eb2e218d40f11d5c03fc7ae111bf90c344325aae425a12dccf459a5a2a9024ee4b2957eafb9002373cc5631bdaee09043acdfb03bd30b259ac340eb941a6e0f1209711bf95f90c9610b92d04f9e90e6e15a17a6a435e50dffeecd5f3326e15a96a4d33d57c454b2969b89dceb8962d821c9bf0d18896b337ce55f11904840b39abe5d118db8a18234b2e99ed814db2ccdfa7ff8a86fd2cee329dd495f26eb326eaf8aa9f119115f3d0b3db153b84b3d59b89495fabee42788cce2c699b948afd9a2cdc8dc733749121ee27d748610dc95f89f9babe1854952eb88965d71027daccba39878d3b89853f144fb4c58fb4b3bfa6e16e29ece27b9dfc28e78b936d67296614277db0df36ce48ab6875d085c88385a5741f64f37fb565c6fa9f10e19b984e4ee961be458dfdfff18b6c6ff3defc286de5313b91a4642a55f10c5a2e8290ce4a55f0e714e472847296770ee0a52452318a5c5951373bf9a45a725d57cc202774b136d)
(br 138
(chkN 8 4 [2, 3, 3, 5] 15 0x3ae49263ec30eb9209f5466639db21939ba67d375bf82757df46fe43d315f013dc46abfa7f611c049c4d00d5c7d57fe58bb0e5bf9f47fff1bf96b9027f7435044b01fb333ec0d4173b6248119898dc16917982b21020ed3e15a071f5b11fe054fe51dff343553f05c84f9c84fb9fdd3dcdd39227d8b0db67cac24444c860d4b43a3dc115f618a8972d431059f2be0df2d61f3e731609f29c89c6822fa329591a45bae463e05059fc277)
(br 142
(chkN 7 3 [2, 4, 3, 5] 14 0x42e5f451abe7d3d037f066e017d368b696524452220a7d0704c1beaf89e130a631ca5835a7ca4a958afb9f067cb5b52f6c3986e09b6dab4b890594e44196810af85e153e793dd571bf8d2218fc5220e39f2be37ecfed82b2fce5b6ca20b9651353e56209efcf8b647cc57e46adfce54ff3fba77)
(br 154
(chkN 8 3 [3, 3, 3, 5] 15 0x3ddb445ebb083b970d808d646c98d66656a44572330cc04a72e4519959ee9622fd98c49fd953ed265616cab5867a98f72c8a960ef051a8624c4e37004f43a462da2853f046e1d6681fb33120aff9a0a6e6b127390b89dc3bae8b69610449bff3bf9ddcfa6e2333e1ba18569dd9f65cafb68bb7d9dfc116c259a6d233133d30cd77e2310408dc1bc900cdc4817128705027ec2e0b9a7b8935a898205ca770cb95b9450ef85a41b629184f553b814b13)
(br 158
(chkN 8 3 [3, 2, 3, 6] 14 0x564bf39113df3504e7c5aabe8d0fae7cdf09f3cf763c882befa6ff9e984b6d1b4faaf8fa4f14f9fffeaff89eda10fd36d0df3332b957c1beb66fc881c29b6839527d53650557cca4f2b23105e7361b6592c530083c418d53eaf2b09666535b1059a056a5bf8b56c2bee4674f84fc162d8dd3042377d29f5d7101666130202cce36282983dc9f4668b5439cad4c63e854f816683353718a0ef4f8679a53f9f4cd319adb5890736ff3461c7c8a09ee2d9081d2b8ecaf8253e5b259ecee037cb823ba9f8a53e8a02d62422ebf22d7f89df4c2861be8d016915b69195)
(chkN 9 3 [2, 3, 3, 6] 19 0x5abe9c9106fc3cfa8ff1f5ee77fcf883ea4d05aabfbe8cd270443ee57449b92d57c4195f8785b3653d04cf743cf2e08be414310f57de677ebb08506d50c1cdf72d26679a105ccfff18ca65a219cb98aff74635181e8d339b890dc11617d18ff372272ec278d1058fc3d36e4490f037f2b6912be67dba09cfa6ff9f3e77082148cafc29d30274e35a4ee091b92469a4e49cc9c8649138b5820217c4e440e1ecdf30a493959ee466500b0913dccb09c6f91d33bbe8b67b81d6eb4d9e2153e53f0457da6a7f749c8277d4f96c6e24c836a6b43eafcefcee25c84172244649857c49ee23d33084a3a5fb2bec3c878528687919cb68a35b0e68cfb4f8b6cd35e989382dd1b8fa871f554afc48fa9365ad8052cc25a46b359549199951a6d2968d21e7d06ff0f4b392252a308c2f9cf8bff1185fe6874afc299189e6e126564837f039a8d0ac51b89004488444f7b7c43dee8d016139cd1140b4cf70ac689786091a8a39efa4b3dc8e53b87723446139a69e70da7711ca0e3bf96fc5a7d090264b4c39c8a7cd5210efa5257283bfd30f154b2316fb90272ae477f3935e11cc5cd005c73debe6b2ae3944b456582772b13)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup3 : ClosedState 218 (0x2000000000000000000000003000800010000000000000000000000, 0xfff000144000000000000000000000) :=
(br 134
(br 74
(chkN 7 3 [2, 3, 2, 6] 14 0x7a375697429f7fc5b7210c6ef70618a38052437f4283630855fa0dcc8feb7e2a217210bbfe7d4cba247b848b4a4cb95fc57e552f5a9cb9f1b8e7d0d74dbba14d066fe10d0642eaa7cd756f3c57f36977748377fc1be1baef75b8842db9833ae15ffeee3e7306370757be1baeba3ab6f687badb1c161eeea05b2d4c77b34b6e66fe41a6eed5d3691)
(br 70
(chkN 7 3 [3, 2, 3, 6] 14 0x2a9a0c084b5c90c659bf6a4987a9875d0daadfd154fe6842ebe6cbe242ecae689a2c3716aeffa390c7359a9f176afcb5c82717ce7cc19f76d7d0c16ebeeb7241f9b74df8128ebb0a2cdbae4b317c47150aff77ad0c6e77fdbb379d)
(br 82
(chkN 8 2 [3, 3, 3, 5] 16 0xed5b72a782a9a0ef07b4f7431eaedbb75b760c31fa94faef980bfed473b4ec970b6042d818259867d675ddbaa490b18e466a14987c3bfafb19d718ff5f5fbd4c66bfed472a06a9a17cea0d821aad4b418d1f1fd441d7fdae641e2017f9c1d3ecd215d1253c2d17ca785f22431eac6e3ba04b19742fc432bda144d75c8220ee9ee1a3dcb4b53ddbaea28dec4f4bd1fec7f69ba23b1eeb7367063710c219bf8cdcc370494fc8d8cbb37)
(chkN 9 3 [2, 3, 3, 6] 19 0xb4efc6e0df13cdffa9cf95f9b8044c4dd4cc66d09910c64456b186f94d1fe2795fabe6fc6fe97e1309e32c4c4fc78dc0dd2657f1bfc788f3eea06e9b9772fabf459d743cda2627f84cdbcff696a10cdf9114cda227be3c04c6f2604c6ea437f8497e37f4ff69510f106b6dd2be8e13dd90c37f719b8544e11dd5baa7e5f37fc6fc5d35fabf1bf9bfe177b69f11c1e2f94f94fb1a1f719b8effcdff3321f3f5fe4f9ba09f4d0c6055f0058dc774b517e082f8b404b553e5a8bf0497c7327cafe848798dc775d42bfba21fba4f9efce2e8bbcfa9f6bf15f4153edd731745f934f1c92fa0b19dabb2a419b8afcaff97cafa6e26e8fcfb99182347004aff5446359d9046d8c3b7749fe210f4757e0cc9fe7c332395fc9dcca791df6ba1fe32c0bb476f3e17dd4a7c2fb74af869ba37c2bf6ee3eaf8dfc39eff8af3e9a15fb953e92dd2d036878ed6fce7d48307cdd4c0bf2682220cd5fe59938df5fff4b8066e0df4b89d556fe2fc1b10e0aec02232200c133a7c414badfc44222b26aa03e6fcf80bfb7f25f2d374d1776a6309f31d3e6ffb89c79f29f5cb34dcb7954df53f3893887537113b5c03cfe3e2eb9f1be7673e27ddffbdfaece7d4c26e5f986abf9a2457f0ddafa5fa0c1ba9f010371761a5f8adabdc3d55fc9e134bf09697ce50caf68f7f30e76a10cacbf41b091037d6caacc598de0f7410ed46e2191418577437e13ed0a77))))
(br 82
(chkN 9 3 [3, 3, 3, 6] 19 0x1bdd899ba0d64e8e57fa7cdff11d8f25c0292f610c1b91bd9811ddf7366bb13adc4624b1882cff3bd6a92c64b05c1ee60bf0b866764907b59efc8f17acca025addae66319eb092b753e26cc263a1998d065b6bf1d612a7d8c23addafdceccba1315fcbffc75ee9c890990c6e31b5f99db966538caccc63709b8966ba0e88f66e6146eb5a494f19b9853f4e371dcba31ee7d6641b8498c6439835b09cb75db3f302fee8626fe63e2d178ec57f0d1251c9e9f3be2293e17c8c32e85c91d2f885cd6a6bf2ebffffc55b857fa7c4917e5ffe8e53f77d665082cf7297c33dcd3e05bafff1f21f69dbebba6e8ed824fc2d922f8907727c2f8ea84c8dc6fc35f85f7523495be0df2309dd816c9753deac53eb7723a229be1d228dc49a7ccf2702fc95b9146637fac05f93d61b9df211dccf98b3dd39864479437449388e28535f86ffd61377486371d4724312b7db9503a54c60bfafc1585115d4ab74c8376de0c6e89e77e2de5f1b81bc524a0e5f6e99f38b)
(br 78
(chkN 7 3 [3, 3, 3, 5] 15 0x2c20721861c5324339ed0465a43392b3ddba08f08332fb9843cdfd5dd0c84e0ef93f6992be3775a2dc4db14280dfcabab2e10ab998439e1750eb84acca9f391d0bffd8df60a2fff05836bf08a5417b46fedd31b5f9906bf9a532a86d7e8313db8373585b8aca45ed6e99f3)
(br 74
(chkN 8 4 [3, 3, 3, 5] 17 0x37c1bf9d5bfd4fb3fcb69253e43678dc3dd4c8442371efc53832dabf2bea7c2af766b588357e313dc6f17ec29cdd9a8796c2fc54f7f37507cf92fd2e377dfdcfbd8dc6f841f3f24fb6b39f731bec61cfd3dace7dcc6febfeb3acafe35f95418d68bf6a6b704f9cdafcafc079cc16c611f9f152bf53eb375d74f8a7caa0c6e643ddafe9f758ba17e67997d61769f2a20fec1ea614e9f196d16a2b925d82b952be86f71b80dfc4b58aa983fc375b899efe1098d06affeccf25fb740bffdd5c89f6ee3eafc6e7d9df0dd6e419743713b31b40a76c7c41f69d4079276bbe2eee998b)
(br 70
(chkN 8 3 [3, 2, 2, 7] 15 0x11d4c39933581e09f37ce499ae64110e371a95ff2e97c19f56470fe6bf0d13c909cef92734a6e76621ecd6a57f21c663799ea697fec21cd29f53eb063c1eb65ce4b553ff692a6415aa49eaa3eb29ffb10cbf9a6685648565f391bc5082c68a242d99aad370a624afc561fb0264c1d078370ea986fe33d2f8dd2fdafc33d4c741d6d8a6bf43e49411b9142e132ca7e288237c2e6548c9345614102a37cb03d26056d54dc82db53910e8ed63b0aa5c50932fca9ccbe25069b86114d5714a91908e828980eb0954dc8de6b38b)
(br 130
(chkN 8 4 [3, 2, 3, 7] 15 0x33dd6232a5d08dcfb90ba5a796681396b18fb9fa7c4653e2f9c8f7ea65d6b1752e294fa1f2ecbe3291974da143edad4c166e024c3eeaefe548c9211dafcda548dcfab69f2492402d646e7d4c2495238b1d15632d1cab5f1399777242ac92abb11b910a4a0c507795cd73b2823ca844b613983da027348c13891965e482ae609582a5a6d0e90c0ee1768938604e48d9419028a1272841195cd1ca2c1750e4eba0950572d27763312f71b853ba828dc2a3a4dc140e655f)
(br 142
(chkN 7 3 [2, 2, 2, 5] 11 0x3a2a799249c411be197e496111ff17cc45272b4f8c7de7250641a4e161cbe30a2f9ee8d692733b05617286b5303384fb8aa61463c9e13cadda7b8e914c687c4bf840e05fc3da4beb7e567b8e9523)
(br 138
(chkN 8 3 [3, 2, 2, 7] 14 0x9f3be0e94f72156b6337788c63318cefe8ee605b7bd3d05cfd87dd3cef99e17dc8cd712e93ee82757f33e08823a4712d9ee61501d27d8c5437f5d66938364d3e0276392496b126632773a7fac19953b5ecab13aa91c4d16e3e33c3648dd1524a393834492af6d6249395f8474b8a81730a86343242701496b10b9cbe1505a82afd5fefb0fe2d8afe08bc8761b9fa9e97cf53be5a1ad6c566631fa7abe4e1ac5ff998dfc272d09d5f0d7237124142be25864ef3a7c124941799e737a7c3a57fd61566fe16e3e0dfd9e277511cacc7fcc16893a86c904e8ee679e51e72708dc0df0fd99)
(br 146
(chkN 9 4 [3, 3, 4, 6] 17 0x1fba11f754cefb34ed8205fd7dba4701fed68a4f9df37439fb7f5f2387f82399ee85f55e68e5df077fed66eea0cbfa7c9c9345768083d92d611f2dcc8c15f82e4052f90514afb34069f11fd8238bfb50129f6688e48539a5308f9a77ca74feef586fe156a72492e613a9f31febaa94c5248085a847ddaa4e0b91224ed54f88c11e3c080247843596975c90dd45ac905a464212ea0e191248c264c09c8e2f5c7ac15208dd709eafb725605f723ae13d3f14cdc23bdcc8c4bf9a842719ca450919ee60f689a821af1f31520cd6ccf41724111c57272bf4fee8dc37ccf0cf1223005da7be58465b4f8533208edf93cbf1453e374905337e9fabba2aa291e1126372bf9477c46421ea5b9850372b0ad14179ac7865d3f9acf1054fc52bffb1d727eb298927b1bbac27dd33e60ed03262ec09bf0bf037f2f86fc1dcf15babb709182f8c8ca4684612382afc1217fcf82d4149751df97dea1684737f097f8aea4e37d4d2fc5308e6fe6637c5f24dd9b4138dfdd6ac8e9f14c2f93fdefc0be53cff335d9b4edab046ea82ca97cc9c8dc04f2fa99b48ce55f1d)
(chkN 8 4 [3, 2, 3, 7] 15 0x4b9849123711c463b56028df2846e781d4c0553398a524c64583298831508dfcc23f3e7b007e5a9bc8cd2724216324cf43379f6339f931cfc107ee92653c0f498b96c9605cc7349c50cb87533985b3329e18a633171ba66733b0cc1ed61ee8e24b999eb5450a7c0d3dac488e647439938c6833981e57c6693a794c13eda630dfa98499f314c4f067e591e48ab53718a242f59562d92ca629d585fff98319594e0883e6b600e5ba8dc4bac118dcadaa738407ba9baaa9981e2427897d6ceb8590847879ca9ea619f589023219c2d615f13c648f28e7cdf0e82d9d974cc1db4fea27e3729f5df30bbe6961bfc9890a7cd9a7695ea76d06e97d6c1bc3ccc5fb))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup4 : ClosedState 218 (0x2000000000000000000000003000800000400000000000000000000, 0xfff000154000000000000000000000) :=
(br 138
(br 68
(chkN 7 3 [3, 2, 2, 5] 12 0x31f826be2715d5fb8c6307904b76bf0049ce58d9f05ce367c966634dcc82c6211ec6fa8d7fb63306fe66ab55dcc75a389ec68ddb871e9a6cb79223b90934c67b70aff58eed38d43017e1babf24771278b75d59a519241e17e343bf25ba25b9b09e6e6099)
(br 74
(chkN 7 3 [2, 2, 4, 6] 13 0x2093edd3975c69b975d888e0dfadf74a703d375618d88dfb9832ae37e237ae9ca741add0c422197c1a67d9a2117c2ed581317d565a35174e42ff5ca70be731b0616f2506861c8920d6e168da2f75ac01b93f4f13d611eac37f437bf84adc2aa7a0f4e4c0e5d4878ff587225ba432ea581306ad3320c0dea9edeea32ded)
(chkN 9 4 [3, 3, 3, 6] 18 0x16c91cd8524afc92b7431109f2354f96e3bb90f557057b45aea05a54c74f868c46337e27ddbea7a95f8ef1bba09f9255dd2adac829202e67aa18824f90ce3dd8dcd0ab27331dc67dc6842172972f9048419f57e5a0d1c6e7d774733997c2d218d17c486fdba17c2fc4297dba4bf2415dd0be5d6b09ad79a10cbecd239776c4f987b2d0555fd0b9c9610d38de9324abca5dacf827d9f1508d273791dd685ce09e348455d6f6375080a352504272bf34b44172db4b13a6134cf95fc6fe486fc6f76c6837f1a2f82f8ce6bcc4205f42f3132f86fc62365bb884e36fdfc6d6f71128bdd0a3580524e58c023bae9ba27c2fa5f395b01e5d7abb634096eedaa9bae61b7bbea472ebb42fe342872242fc6fc7ac68eb37eb7b693e616d1c6fd8f18f5867f750c42f31690c8e4e35f1b33e04c12ee3a8cc76f4e0c2bf12830ca38478317c0903c12d68e19f8b27842cf19759572091065a3d92108916906ba52e31a46d3e13e5f24e1ab02507d608ee44f19269f1244adfcc74f33cd9f13e0293e3977ffce49e6ab13e0a02c1738d05a2093f2eeff8371ae44fa62109f04a132211ce9c1906672f86175923a85b243907c6c18e8cbb11e90b886993f063d29718d054ef84f3022f813fb68b0a3b89e1cba8eedb29d304d46f7fc547a817b27c528472db4b08fda0d18813313ba37)))
(br 123
(chkN 9 4 [3, 3, 3, 6] 19 0x9097c4854d88c23ab4b02e5058ef9983bd385d837967f982ad2c8f4828d3b66b017284bbe3734cd819f0757a4d336b70e449dc4c3911847841486923207b75c748d2960b36ccc76550791ad2d6246d2188c7add1a48f088ddd2d89719b127b7e7d61db2d94d23365931d616cad60cf09eb65d20f00b8a6beb0980a672cd88ddb691bc6fb9cd6b5214919f993833f6cc84c2f80f0909b91149fcc3a919c9ee829213ab01e2ae6aed16a4e3700a0c69da960dccc4ee8273de2ae8dd0e92c488c667a0d8262824081b89721ca3448b47a32d6ca3588d491bba84334d36fa4d5919cb7708324e72f2e7b4aac451927eb0995f0e83ddd33e2546de283ac2dba48f41d4255af829c42db1710a1b6c629503cc8f606fbbb6aa174dbb70e83bc66e0c2db3e2db58295e75c7472391dedf38b0f7a4edb78afbccb62a048605ad7a5c8db161ec3ab6b3cf3a7eb7e934d39ce3721f5c3a90f059a2312c53a5c149dbd234bac68a9b439db119df09a44faed373690c1b6d8cda78921f583b3dc499816eb151bedb57f88138921c519b0ae812a707cc4394361314b0cd34f41209fd3da4318b6c623543768ab9512f604fa4d4878e1856fa5acc2ed2185837093d04886135ff1eb082436377412d7e6d8dcda19e263475c4aea118fbb6d8c79be2ded88fd6c163bed8b073b78f1176e9d552c4592eec6c2dfdb7bb1e18f67f6fb453edf5dac29c9cedb66dc5917bffc094bb1f77e6453582cdb1be0aaf88b6d7b9b83d3)
(br 96
(br 83
(chkN 7 3 [3, 2, 3, 5] 12 0x19ff38b14e03c626d5fda62c276e077cb1238e2a582898798155abffe302ed8db8e9092e2ce3131b0f73aa48982f91c0f92c26360b72feddbe983a423991c2917563302d2c1e005efc63253e262be2dd30d)
(br 143
(chkN 7 3 [3, 3, 3, 6] 14 0x34c15b0256d53dc7b8ad413dc0ad8ef9eee3aaf61685aef1dd9fc25fc0968ae351ddee0103434ebfe5a4662b6ea5a8e70ba6b431fa7e0d1206ee6d2772983da02e4fc971ee43b72d19f3bedb9b78bda3adc65a097ba3b585ae934c5010076d6e0847d2ab86e16eb46cdbda1641026f71eeea0171fd705a7a4dbb4bdf828eedbd7)
(br 78
(chkN 7 2 [2, 3, 2, 6] 11 0xb533fa60c62e9f31a6c46e39827d3bb5be237af74e42ff1d81fe62473d5117a76c0b6e90f4ce6318a143ac1fa514d28a142d459b18fc5758a78b82b7dc7e75636c282dc6cb36e4ce629d8c642493db71f98f70e71b8b3996873e68b22c6c16f61c91f5e98c5c67315b2c0562d23511c5863160d11e9c55b)
(chkN 9 3 [3, 3, 3, 7] 18 0x3b698dbc1171be13e2ae3e33d4e4fc69046e06e4f98c662e6a7a85c69f506fe34df0bb8e3e35fc68d7f1a07dce2be3c2f4f824f3c7b5e17e301b5385e9863e9e2b4c6643e634e9e4e0a904fe90dce61051b4e938a22e36a91c20e3f9a376c38c6c2c63cbd35210774081600c1177bf6a1a4095b6b0437f1a4f91ab59224c6abe010dc79aac5baf4905b5c629a8538cdb86f042356f17d41be2696dc3511418d0683583d73dc468d6098fa8908635ba2362b4cd3e2a4418d01f2514d42c39d77a8086a1a016bc430f1a7aa0b8a91d7b66eb6f8d3623098501617a70dbb6aad2926a39ccf851d9b74693f77fd4c5f3e29e4729ee624550a533602ff589bb0633993e7213126618f12d60bb6358dadb39858b2a82ca769319cc48bb63859cc2936134591ad2241fa6ea36c48141e131542c5814ac2ddaca4174c69edda48b0ada1d5ac4383c48df34858d1a6145652c6639ac2e1bc2a1dccb467bac39f184ede04f9b904dc63622a93ac5805e3737584d26127adc627cce7053dbae2cb79499d388a0b0af23b3180fff18649db620e98bf3498ccdf22c7303c49482dd8921312523205271cca76f2eac2911813f26331be334f1204f9e38461479891beb0662414013b2391aa45a0be7c632e4c660486f9ed8626f88c20cbdef811196e7224db0a5382e38134e0a37a61ee286fe991fe27e32b7c2fb742837cb416ac73d3d5652d32739caf87466eb3b8b5b))))
(br 143
(chkN 8 3 [3, 3, 4, 6] 19 0x2906a080d3c76c11b03c0ed77e917eb01de8fa5262fd6f7719a55a7795f54231a43632ef45aa80f68f75a9deaaf6b629dded2cfe9ffc51a5eeaa63eed3dd6daced22991bf8d4367b835d27bbb4084113a7ae16c4d2eb8dbda53bae6b8a3d95aa8d2296214e93b82cd0654ee8652a64ee178475cf712ba0988c6216c485e2bb507f04b9c104a081306d47bb58773dea859a65d1dc16b584f42ac2326216e93312aa77b1d7122d611911b58865d1895118582a24da04bbe7bb99ea106fe9846d356333b47ae48223690f5c81eb70826a0b237681047da7b9ec7b1645ee91)
(br 148
(chkN 9 3 [3, 3, 3, 7] 19 0x5799cc2d93211e614d7143989093373217090a23a6e37c57e9b99f30e68e2382c28e7e63cf74ce9c028921b99371bfe60e06fb9f6689f3198290cecf30ef859b7335dbcc490dac12f34de6f8c63adc27a7c770c7cd9e1e67762cff06fb733cc862178c1099731149dbad3e609c499c102b8f2ed8279ea5267fccc82785cefb98cc53dcd4f260705fee68be6240ea9bf1a4b98914eb7890ca9f314c9a398e04e3a9e1b69f365199d873128679b8c2863b999e241fd60505bc2bbee69be313c1cc4c991facda090503f48132667f6b13f6c8c32f4b285118ec19f0b5db8c662486236b4d8b7e9348d9cb890c1e2618f14f622dbee37b8907a726237f1be31eb8c46c490e48058b51cd2f6318a3313044529d6f5b8cf71b919727ae37c3625081be4e67b8c71a3f138dc9c6362774059ddb76399e63c10d8160f321a9d4d25a52431dc39dbd9fc6f91548665a3b93e235a44f5c62363231e285232a3ce0ab47a0ae20df67d4e76cddc4ee1dd1a3ac1c2221a55f8506d625b361893c1474aa349be5a35349dca9180ba4318b85242d42e2643b8492d0a3b98cdf0cf859ba9c67741a58c53b8d2c6b461d304232206fe50af233ba11a15230e95d8b)
(br 153
(chkN 8 4 [2, 3, 3, 6] 18 0xd3c867590caaece64c374a98d89d6e6e31d9992609fa788ccdac49952b0eb83279618ccc542c67bac75c13dfd419f599e77e625f4fccf11833636f1ba82c4460423725b8b7a18096e738e0cd8f0789b6471684ef637a629ec70d89310c5e665a643ad0c5ec27e77859a52fed46c10eba6ed231a646d2418b2dc8ddd22a46962dd118890c9b90da4d2c4433d11888b5936989eb07a2437c0437da74d896836798861b01d3458cb11188bd9a42477da536d30962431a78e760cf9b7463c46394a8eaed233b48c53b810e08d894594fca7e0f7a69f8d9a62c75e94fff03056f229cc3603da6929fc157f9bff00dafab105bf5d7fcf413e4611c5a9e441243758736e8969470c71e643bc42817cb4d3923b9b7493d19710ce5115d)
(br 83
(chkN 6 3 [2, 3, 3, 5] 12 0x1b73aa3467c5f06a0f0d85c0fb6e168bf2453e2f9dc2bfb1e26db80de9f5c5f422146ab54869c2132486cd1d717db7194221d685)
(br 163
(chkN 9 4 [2, 3, 3, 6] 16 0x1242a1d0abde3893e673eb738f7aa34c10b1059e6246dbc63f59920b9075b3e09a8dee8f5a720b98b469e6893d77a9eeea35a4b34b443e311a8704a87bb598fb2f1a65c2c2bd71ba134b4d247331a4cc837e3524646bd701ea784cd3eb80f2d19b789ba1268b5e6350b45f5b9e8d26fade722106f93e72ea2dcd6348841dd69a37ac8d31330e9062f119e11953698c8213a40b6398c42d76f0c317cc54c6e30870c99920824890c460589adc69823245c71e74e5e238d680bd38204e9a11b52691a74c474fceb1197f9b63b90412771869f8dc9c4639f19911448f3d22a494245a7a7e9fffd736c5feebe234f8843a7fba1542360f5d7d21ebae540ba731c17c4aac76f248ad95ce8a0e1d616f3270c9571827154369d3043838fb669135b85)
(br 78
(chkN 8 4 [2, 3, 3, 6] 17 0x76e70ef2aead799fe1cf79c727fcff753bc3bdd75ee7eb09fdd5af7b0ea55082bba8d692d1d6e62a2de30852675410981e54ebcb1d685cc13e056a42162e1a7a44612cf8c3a479996df51e7759a696d1bf11951cfa6760c7cc46cf848418bd22309f50c88da4a8d30b3bc78424634f5858c8b80937ca843a6365ba1a91ec7b75adc75c1568bbdf2d41221ad74f58f6afebf88631617b1a70abeea6bc32ebbaa1348c5a46584d49fc82ca62ea0dfbabaed7f4311c51888c8612dd1e80509685)
(br 73
(chkN 8 3 [2, 3, 3, 6] 16 0x1d6d30d237a672e37903c370995318cc0d48f04871dc6aae66e81e3764e99d43756feb021b396d9056f39d373085cda63421c10be4200d3e1bdd2b8f18f048b548dc234c511b04485f744333cda6342a41b037d704eaad453acac3769fc956d50d23724467506e08ac27fbbf84d0951e62456c6211b8047a42c2695bc692464864586ede1099076d26c34d09bc6c2711812dc9bc5b4b985)
(br 63
(chkN 8 3 [3, 3, 2, 6] 14 0x1193e17dba43693288f4c65c134859079f1722c3a20d7fccf95348dc8223d3c7837dee0df8d2205cc7af88c791c6fadf3927c1731ec4a46fa188d8ab517e0803d77a98f89a63ebbd4e62e82520e8df94c6a118fed0bb898f8d02b171e1705ccf8dfb529f99c1dd1211b489d36db09013ebd23211cbe1d470e646e37608cc9effae39b1091160a4f116e8d428611c8c6413c437ef509a183376a790d08be027ede249db636e2baf896e4575c5ee8698b622243716d0a0e73607f59c8cdc67153f5bcb7d30eb73827b94fcb75bc2c5c8d0bb1e69b485d27048d42a4c22dec60875f1f0a36488d4342dd0b37)
(chkN 9 3 [3, 3, 3, 6] 17 0xd353f1575a2c414917fcfff2485fa7e642ff53f0be4622f7417c8c656e7382d5a2ff29fad517df34f5e715ba18b7c12113fe67a1f0eede4683c03edfeb8f0388596079d721359a5ec836ba63999871ebe690c2f84debdd0b1711bba05c096e0a017a8075fc2f99add7b8c7c1926be349feb00b1763e0a352409b8e2f0527acf76a0b803069f8bfcb73309bba7b9063446920131710b14d44871c6ee95f02cdd09c9f45eb09f4fff4530addecc2afc1005c58224479a38991190eb446950dcaf059b4c684116d0be7145612350996e8c3141ac1235045fb5fc5882f68dd3d21a7acdd8d71822337508d38d17c4809ddd30bf11b8cc2b71074c6d0cdf075d38ec661611cb49c11ba175a56d520b0b5fa11718634da2371fdd00b63c6b4c28415471e415ec5536e7499ce571409dd3690f6c0ec2f4e9c1c7a91ec1b1ddbc0e398d3cde2924263d5c03d08dda45c06eea3453f8bef9075e09f3dad467045cd40eedf41b781c432bf8df9888da45c8a04c111a4d3f17f843820b34d68b82327f5e6a14e2dd11813bae31a0111317182027d635088d824286a79f34c09fd22df5eb57bf05ba8d3500fd27320b4b8e9802b513fd67b199a8b869e9348dcdb04d2236ec50acdb88d06de078d14f1a6342a43ad1c4d16927184c226a5239c591b74cad3118e653c68624abe17d1acd2911990b37))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup5 : ClosedState 218 (0x2000000000000000000000003000800000040000000000000000000, 0xfff000154400000000000000000000) :=
(br 84
(chkN 9 4 [2, 3, 3, 6] 18 0x1d78486831ef6c9b13b6c4f1c66f28e8db9b34a6fae6e694194b0c85843a20e6f6f6e29adf20d6d4f81e16f8e5f33cc2af6e1b519926ccfff325b912614a7f9cbfb60ef8781f7973ba8eab6a7c1d64f1e87d6240972730d62b5690a9829e6e41237e70150cafdaf824c8e4659fa7c3dc1b8e1cf9828d8834353fb710d8ad8a794cc86e27ce7e6c4f15f194308f84a1edc39a1857515f8cbcf2d98d213e669079e6afe77c29f66246fccf82475b704f993e0d34f8371328791a2473f07563cccb680f1973361390d0602a1cbed2696d1bf192fec7cea63e4994d6c02e24375724563e7251aace69f28cc5d65f0535bf4f8909313465190f6e298dad81a24ca6268cd20f75320ea6448efa6edf037556ecc06fb927c4b4f19b70a4e2efe1fe796190e6ccb8c37ca546dc287427c4f11b566cb76609bf117e27b6f3664dbb0b89b76171e331d206fcf87193c6ccf98963a96cc958b38cafc37dec6dd5fc6821f2a937ca86f889671a33fe6f9547c8d09cb4272bfab8d987c441c69ef6c4b43a0c437b0f72c33e25064e19f27c8613f07b60cf8a93e1ffe25062184a98a7d8f8977f57ee430c4938432bf12e467c27d2fe0abfff8921edcbe16d4dc44f844df8476e1bf3e7693748546957dcfc3ca7da4ebb672da368af9889ec703c36dbc1c587b831eb063617c71d2221a5182acc1eb7d3)
(br 89
(chkN 9 3 [3, 2, 3, 7] 19 0x33f150f159a56e530cf85b7c1cec628ad6fa359f2de9f015a76de6052b1e7b6fb3495bbfe51375bec42fb6e45a7ce2d397b452fb09f16b13482b6e626a4592cfb9317c392b079a55617c4f9ce57502962eaf397c699b34a9ade0839852709babff632d2e42aeea66ac7d995b8d3ce29a34e6d2ea05ca0c8583163ed2da414fef1f6b0a54ce737b6461ad4a0c0eb592fec7983191e906323b363a81dda7d8cc1edcca67b6d06144c3297da433e4fa5fadf0bed39a09d3e14fae025b8884629cbe17dc4c83bfe3e674ba867c3fc374db484f9180ff0be79462752dc5b88d484604da2304a81dd283451a42c654533e62aa40af73e665b715ab02b55d273326dadc3132836d0a22ccb6c00c1abd74aa8a41b4859a6090b68798dcc9743ad34e6973154be31170f4196e6d6926e72f31a56eda41223d4b01bedcbe15f31dbd2a48a20b6c1b0c8574721c8e56fa44601692dd06e2ebb60ed4f68c7d07b7e747a60aff8e5413138988c4a82cbe06e54145f389d586833738d5a36ee771ba9587df3ba858eb46114be02015bc183b3)
(br 87
(chkN 8 3 [3, 3, 3, 5] 18 0x17fb1265312540f79937012cf76adfd702f3e2bfaba19b40dd0d4815eb435b813d60a474c36e514dd421f5f34ebc18a1507a43120a23d345730a80f3ab8c48882b2fd0c43091b809e3439b8a789f31196a4be5f9ac5fef7e5ffe57f3b46e6dcdc41db3dc44ea461d6aecd18f8cba242bf29a9f9b50c4623574c6d08c667ffc231982087d7ab9b4baea2e89148cf181226339b1426f6612861d1668623d379809d3b35587f81417142308c87da6b4b7397ced08c6b32e7c19c31345824091ba5b5e0947d46e4f409322373ea409f82e426f172f91b0c884bee5262446525bb70c8f3e3739d59b2f94c1217dea1b919b475c265f02f99cb57fcaff0c1ee3eebbd482c7c8d87370298624881)
(br 91
(chkN 8 3 [3, 3, 3, 6] 16 0x14c4b9c15891d0f3e71bc488d5f10c47d6414b0e5078e435ab5e2308796f7550872697843754bed55431c13dc0ad86d4184f390696430b20d2623218ecaa0f14f571dbac2e374c0ee3f05a55ec9f8dec71747b0ee3f4127f1a10c47369365e18cd098d21a0c1c6235e24b62347caba58b4835ded8a037f6a6f82a6feddc74c4de34e52fd984c69a5fe6e2dd505098dba19503d56461dca16e2eab23fc4f5b34c26cc11c682c5ded8a451d0466aed4b73)
(chkN 9 4 [2, 3, 3, 6] 17 0x3b7481c958a64b43b65fad5b733cf816c5d21a1db468aad323b4cf111cbe4bef73d4124f14d5ee309625ea1d05aa69badc332f9b748020f34a58a517e6e40654faf99e6561bc2d2676a589fd56d3967925cee29da9b86eb51af8d0076ce49f10ed7ac09025a25c06286902b609b6a5e99c43aadb5e875584f588fc518cb496e6769145a89432d290e44f1035128633a41c89c709b9ce389014cf19a8334f791a85812f6eb63021142fc6753d9a96a350b0b7d6c6da11bb447d0de63d41f32453694b88b56aeb2fb18221827a1f588dce46f1048862d895688fac499cce448e817ce04d18db84b4a188dc7ac1faa21b9c432d813ce3a025cf3abf57a71cf2f90d94e6e3e5860e56c48719b99eb6911b0c082bb7691a6aa5fe32d55a2bf69c9b72b086b6a7c07cf773c1718ae20b9359589be90b105cd1894b0218973eb0eb9c5b4b36c09aa0788dcb28274c05e643a326c4eb306748e93757cc7a9f59a585b13d097f683e7175c0801e3cf04d386ca5ac419d40b88ce18d2d611a6f12e264098d52c31d0488d12dbe9b8b2a18e4698cfd94b584fb0c09cc76b90100b594894b04bdb83218437214fdcbe14edadc0449370ea6c71a196e0225c44c69139c94b2c495071cdc4e0e2ca71c6060ca44ded948904e5e9c5049571d21b0c29f71d6b58e404b6e312734b3d5d)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup6 : ClosedState 218 (0x2000000000000000000000003000800000004000000000000000000, 0xfff000154440000000000000000000) :=
(br 134
(chkN 9 3 [2, 3, 3, 6] 17 0x17ffb1808918c25caffafcc604ed52298d0de0c1bf8a7f637d57051209b308d069614f1fa30cfd3b8c24554a110c4bee51bda4bf3702fc14189215d11aaba18e4461072e46d50bfb321ecb96ff60a87b65255c460525a191aa7b49b11f1e11ae42430e6f72117c438d4910f122ae8623eb04b139f1bd183dd0ed5244611f69098851ee6b95f46a0a4909697425d577b84b8be9242e7d1a266e7a04c11180b59c111882b7218288d16a60b37525a1a0e088c391285ccdfc12c2dd59a04b976a0d09ef571ee9ba0dda12ba26f0f41b34414303ea45a0dfa1851d5748790ece3488a7d060c62ea67c05f975df6d80b0c188c292343da0521adc73c183f03e4198c6ac3750a447042c838d212236d4a6e5d05e36d0a86fc693fc375bcba0df57eab9daba1ba3e0b44b9f15fa0eae360d713572eb9f2ae5a2ae2548ab893d1172037e7d0d0666087a18bf47ce5cfb6811526fcd6b50df0df8559c1a4d375b9378bdd)
(br 126
(chkN 8 3 [2, 2, 3, 6] 16 0x12404b4323ae645ba43a230c8a7b5c5f5be9b8e75625b983823dc45522d14fcd8183495d0265f4182ab48aca3283521bf86e25aceae05084de1e141d5d0148d06b30202e9d4e1065374f87317dc84bd3d759842e5265f07312e584736609992d18b48485136257426e49ee13e844cdcf43304f91c3c26692290a58ed3610890787477f837269199c88c09060ed2f4846140b2f8a9063b16156462f8fbd2e52fc2327c6bf236997c41d2239b8756e4441cd805fdc1a4ae8830b318aa934a487429e6ff16079ce0c283babbd47685b11eb04ea44233d09b8b07842207ff8bc7706237b805c306234296da20e2c6413f368b0660d49683999127a20d8524c9c94868e7da62c88299b8313e1b8f4656e6934f3e458cd581dc1c5856ddd)
(br 138
(chkN 7 3 [2, 3, 4, 6] 12 0x2fe089f53e0c7d098abf7200abfdbfb12f9df72ab198dc39828d553dc5be75428d41b58434de0a34873aa1731ad3792b70831e90dac120f53136fb43098d107f6ba2e93fc661155e0d1ab705f1b898e76b498b)
(br 142
(chkN 7 3 [2, 3, 3, 5] 13 0xf703bdb325267c69678980bce349da487ff99f135d830c8236ddb3be7b9a44c197533e133dc747ac4f7e2a67c158f814a4cfab506f7e64191d130463b9508e463ef7076cf8263f1ba5942ac50aca0ec294b2d580ba5152c8c89561069626531d81ff62ac660c46a39b08da32594919b42654115309f8d0eb3712fb4c8742617082dab26f247a42c361dd)
(br 130
(chkN 8 3 [3, 2, 3, 6] 15 0x43ac200babdd5a419d46508db9b3493e538221e68e4643aabe67c1b6c72efe3b5888e917e1dba58609d7053919a1748c9e9046fe02432242192bf1d2480a098864d27a2fc444812a657f0da973707d60ba3dd272258475e9221e8cd6813a4cf61974c445ee04fe589027c48c9ef5c93ac3630fd87507ae5394dd6e400f53fb5d4dbac0c1d3e10e6837f3d17c33c2bec5d12ed314306649ee82da33c744b04ad4962d3d0ee91b9e4850444d7eabcdcba2197c412224a089113d08c6ab74823a5b49232d2823a3edb4116d55e6d1a57f00f12a706b7)
(br 146
(chkN 8 3 [3, 2, 3, 5] 15 0xdbd7087a4e45305ed867b609ee36c6697c53eb77b89218c82ba4ce44c13d021e976ade0b347aba22a18b7ab199f6e41be8629333685bc539d591911484f8665bd190ced0a086c51c152c75236df14c1ab23c24136c64660919a373e1556e2466ac14f43d194dae8460b86492f9f665d60c8ddd726230c8752fb34cf812647b4611848504aee58118be5b840ee688c11c58236e5528424ca50faccf1464f8c79303c49c9a334a58254f5853e7d6e19f4fd599dd)
(chkN 9 3 [3, 4, 3, 7] 17 0x2b0791a3d31216911a843d9b3169334628c1e14cf72c160f61dcc6e9e817738222861e908738220b9c38df51c3c86b70e704a609ee7260cc907b9eac1749a281c76079accc48645a10e4c73f4f3326f2d56320b12b626d37ab9b45b2d690e48ed244c485841947a31c81e5a46691bb6a828624e1eb722d5894b1c848c83296238a454d9acc6163588ccd484553433089be14355c3c0be43d2ab4945126d0a26e960764eac73498dd93430a7ddf335633120a0e9264dd18b4c67a830c60a91467a4dd06123d829600a39481daf89e6325a108f46abc2460caaca62423099b69096642b3c0cd591872eb933192756358586b77dd666359d811cbee5d6aaab4b122acc8e8259e89d229e96536575851b956323091c9bac76631df18f8efb3e8ff425d6b6be3b26ed7e4c4829c1493d41e92ac6433e84ba2423d29628d96a614c485956e611a5cd853831cdefe25d6156fb6108898ccd965307a431da4cac19ada58932cc821e56a624098dab2585632ba0f0c7cf7127a320dfdd4ab198904c18ca10caeb5836c3c0466461d0248a0c6608e574120fe17a18a5586f96fafc3bf5b8974e531b8c7e1f570a686338d197dae7a0915260a5667095622abd0f2d866ade52c1442128353026ac8632161b52c73b5aac499ed83987a599e1163051876cba3d21339419ed10623ab0b0ce506b729b1208d585bad4c0660c4c120c464412ba093d07e9fb)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup7 : ClosedState 218 (0x2000000000000000000000003000800000000000000000000000000, 0xfff000154444000000000000000000) :=
(br 70
(br 130
(chkN 8 3 [2, 2, 4, 6] 16 0x8aab3926e042f937e234b4dca4ddb1a01fa54c6919719bb4c4df4850a59fea371ba8eb06920cbac11d0370123cdc20a9ad14481d2aea19f129612fb9125a0a19a24ab082634a783024a91df6a6a409f2a9b890c8ea0c13e4bee48e242fc6867dac554c0a1229ee9253e539a0cc997cd317c61d2921dff0a1711d5d125ae8d0b60b5f811e9a7c65f992822f846ebbbfea7c230de4cbe00c1219b82ef99282423ac2050ee69e804a7c0f80c12114a9f8d083a44becab360b06691a6ac2f919ce687306cdd30ab832becdd2423a44618311119ea20e9c23241a1118467b4630a58ca4875742241c241e9856d)
(br 134
(chkN 7 3 [2, 2, 3, 6] 15 0xfb42e220a10ff61108dc20a15d113ae6887cdc3720abff6c6fe0d362cc1fe1ba1a0f744366b7536836d0b48a1a96b2c7fff023300b4dd2f8120a9209693e10e08865aa61d78d43cd420056e5e29a0d36cd21fb0061efb208bf8e6976868438e0b079100f119672860b748cccb8b0472528525747234c1210cf5fcdd2f904a607fa6c5a53722f9e89)
(br 138
(chkN 8 3 [2, 2, 3, 6] 16 0x37fba06e43db6e9cb8c12e84341c35a3d0870455e6dd42cd15fb0b8a0c8d0d072a709ce08e857a8d974719782a64d20c85ad54213be7ba0c1fe4f94c42a7c41431b0e234a704ef9ee6a39d09df97c4690c12e8f46ee4238100cbd4f803042f9ce3882846d2fb989082e60c860ab1d9b0de0f74837301bfdc190c4383878c37e9333e375cfcdb0a0c873709c546e1bf49887810da0a8d08539b499ad2f9e84e37eba240ccd8ef18823a354185ddd2d108ba1bb349c6fe0d122ef1f9c9)
(br 142
(chkN 5 3 [2, 3, 2, 5] 8 0xdd6dc134b6e0ce7cda0a6570908e984df9195f)
(br 126
(chkN 7 3 [2, 2, 3, 5] 14 0xa9146f95f1520fcc5a5541b9865a5cf83c28865b558fbd2da19dd055d03216731185017a575d40eb84c85124caecdc0df3e611543e5b30d5c15c2370548dccb469db03ca7192dfd8c3a5067377f37082666e0a6107ba8d3f6ba9602fd883d33608d0ca84582dd33e63cddfb6cdfef7cd2f345fb108da5a9)
(br 158
(chkN 8 2 [2, 3, 3, 6] 16 0x1c40cf750799831511822304624f4434180f2906e8243a9a17680794c670574488c2d53449e8824241218d1245c86406fe64b498cca625c809cba12350484f5c4bbb6041eee4450673b6d08919aa00f1204648610b95d1c8a6f708d0b89eb58654e02230ca5876d589c66248824092a8327048bd0865f983f8ee0aec500f56432be33f8eed841c510f7ff9c118e90c0bad750d2a7ccba4b0daa7c9c81f04ce1)
(br 154
(chkN 8 3 [2, 3, 3, 5] 14 0x348aa292c160a4be65c09ca490c7232bae225f029b9e8a7062412148e9502ac773fd495054766ca3d38433298a72619b9184753746e7c126b49a6eac42967a462488c483b85c486832e8c8a31ddd0d0a6a486734914dc8029b893690d0b8869cb4d8d7fa64d1a4db9127a11aa4c90da59a6dc226fc48693ba24c48ab13360929bafcc46a9813e6a04485838200968a6644604a4ca82c12e609f30542e2212099e8d13908a7244ae8a6c78a737dd1b)
(br 178
(chkN 7 3 [2, 2, 3, 5] 12 0x11d379b53051248fa7cc14c7a478225c449d183dd224124247240748d1f09508382922485bac3d6046ac8c1181e2d519ec90430e9523c23495ddaa79827f305c75186789e5e15a310e38905aeb4136809108657082b05091c5)
(chkN 9 4 [3, 3, 3, 7] 21 0x167303c2dd8121526090788eac4bf77c2fccf87424166c418dc8309a7fcca31bb8ea3d267c5221a31d10436a7cc693273453488c3aed0117f8d2041e4443016051b2fd08d35643d578e05e483c8da33d13d61a62bb4e6397b806488b563998f148e72030488916c01fe44812068e480326359a097a44c13d3b5a40cba8e91b3527082405f72cd126d118468604a1d3f678cb121628dc8e60b341c8be264c3846b7c237519f9a3b59e23326ff99a6790dbff04664765f4213e13e3a17e0efc5d356f7fba5434c12201ee68a9284468be69ab3d1174a4cf70d60f4142921066dc9e81d3bd250927046d559e91b74a9bf81ed58e8552fc13b7ff3708c0f068c214afe4e57e08cdffbbe2bd63a691d7466e86cfff26defe2729abf8ebd22f8bf19e23046850617c9c6e65dfc1182c21d115d6c304548215a3169d737dd09d74732ac450b2f97ffd5ffb74abcdd684c80ec1c1210837382cd0eb4b8823ab23d624df925044dc93d229119e84238128e28079ec9eb17415420a93eed18845f147ba1a2e8a3e3ba8309d571690d083c79b915027ac55cc15278b04c84787814c91f3e0df99f4328ccc27249e9df1114a188684461d72347393318ee62341908f7ac4804b981f76149b055302577cc12474da8ccf80b523a09f3eb32af89ba31bf126ac495f1a4494a8c5c41498935a6d470e6955a1e729604317d0ba8e486698a0304836f90f39019204c3c093d16d5985490c8ca8a339099b025ccd2120fab26ca42dab6bfcc28f766eab19a8ef34db48911f593bbf)))))))))
(br 62
(chkN 9 3 [3, 3, 3, 6] 19 0x174c239495d32d31182b7ec5f9971092140b140ae6d26608afa10b5c6ba318ca0ca5c431814206a0609063524f41af8d0a4a0f0c7199713b03932c608270284169ec688d060f13371b613168079f127d8433275c09a98129219cc01eba3629bf85a032fc25f9907cafe433197c4a10130297c05a9eb91e10044ae946e31db46465d053dcd3ecc24265e09b61a147dc18fb0b066e61490cffed1661ed827dd69f687cc1dffeccf4231618254ca82212a83691e91856a0c28f4ba20e0ab527cc0a84414b05012e8f66e6454d210f08c8534a92e88d5fe30ea522795f151892e09467a47a673ed36908c7a42c25a0c88d2e6e195d3485136d09f01005495f99885154fb4a48f506da2df8442047b2f85a922acb5d4a4f30a59f3ad6b34462b4b6ace7f2475768bfe6b82dc5d7a3620579fa3050a40baa1047370c33773e97da067f15bfea45a57fcc4267e560b58bac10b5469b9e990c584c8f414fe099c242839b857ff090990a0166e2d0b4e7cccd5f1809a15188d834982610d32ba09bd7fe8e37f26fe609f470bb6ffcd57845d21497994f849255c82b2597ca137c2728ee620baf06e23d218d10bcddff4dc2f8130a4986090cbe66cc74435980da94310789988629330d13733219e92651a93d69f4dc08f3021b02b3cef8c556dbb30c548069f2a4314f330df1cbe5984e1ae7cef91a8603fcaacc2aef99fc4624d2133cf4a7c4e678799393f6607fb5fcef99e52a7d2f950209fcc876be54661587aaf8dc89dd)
(br 130
(chkN 9 3 [2, 4, 3, 6] 18 0x11878294c2b6aa2e13241bb420d5f93e231134f89f6a641c6c10030f8d420d3374fc1213d12075fb4bd2d30557c7d95821e9eb4504f15f6ba226d9dfc2fd089349890f39223496a9f3d09230158a82226fefb1200912308d5f8ba3223a7f9f26e0a2287519c44410fae550f4210f2d744e984611d16090809ac4842259f02749766fc63ec552c612a22ab918cabf9a0f7484113a4c9cbec1537e0b5d452efe0d09024df811e93e3af842a64753bf81049ecbe461194848a4278a0c10815a894953052cf9091b88f506131a20d244a6e095219e273bf12eb11c1d2afc0bf84c43bfda77f33e0757e4be0733e692b0ca5fed238b04fae81693fa4e609ea0324831acd4be027f095521283125d7127a474f84b2ad7f55c3d8d710274a35565a197508c251b3710424caef18445d927538a4c124e69082afb57e8b71873c6ba679f054a6a5371e8a51ae267c56753219e30e4caeabe3a03c3a77c54d22b32e31dac42a623d4db491b090d07460bf1091905cf8746fc54111ee92330abe11d32d13645061d211374f88cc90c2bf36231a6b4af88d5e0bd3f1cdd2c38df7a4546b9b995d0aba5969f0bf7d856d)
(br 134
(chkN 9 4 [2, 3, 4, 5] 19 0x4f9c90888441fe6636c660402848d160055f1bf2bf4be4611802e4a5c447c5b72e7c8d3335c888e77e0e0803cc71a5aa701e22437329a10efe87b41dfe3430c5df331d746731096b3e2590a4fa9468d49079e899b842053f37a5897608cf3af1a05ff5d9675e4e5f423ae87b50c4843c2628222461e81173e0608a3028448e6434b2e99e68db8233e0df15224267d4b48b421113acbf19f2d4b1cf9151857e0a5cdc8db41bfeb793e0af3e67ccb47d7fff5bd4acd0f01abfffa35491f1cfc1cb1b710dff91f879046dc64c73f9a2d0f6369b4f9da53e57cafdda754dc090c029a14f3e02297b8d02f95f8d8ba53822183cb401297b2586957169092d867a51f1720b7470fa1e732bfd74a38d14f9531124083ddfc8d39f57f93e734f0a31795004c56ddfc0f53f88055463269be69984e87827f8c1fecd4d91f1b7116dce01297b2582743e9e77f42e4a315f9897ffea7c5da30233fd66061e2bec3e266a9f0bcb6a71bdb09f51a9e29f461acd11c1e672f89dd)
(br 138
(chkN 9 5 [3, 3, 3, 6] 18 0x30f587386197b219da8296126dff9493e53d5fc27ddfc1577dc94f0d6e70cabbd94f33a7c9cc7ccf85f0cfd3daf91d374f8936dc1291369f4319f5890541429f6b135fe4f8475b03c974f45a6f8c13ae8e3925a0b64b3e139c61749e9ee453c9d372f9b7d627cc6e8efe0ffe357e18fa157ee3fb209ba2093f4fd3c2fdc677f09f3bf87f877f6b77c9c97c29fba1aa327c53dcabf94ccc3749f57e15fd3ee427ccdd7b625f1049fa7c9c97f8dd7562483fc8409dd2161b893e4913eafe6eaae6f8c7565718afe085de35bf62bf0aff74fb0927e9e77f0aff244f87f851f10927caf87ffbbe39fdd9beb29e38ee89f9b6befb8b323a017f2587d6c33620b77ac93c625f77f621aedf8b1d15731928d6e857e1fe13e77f8df603d4dc857e05ba72410ff299980cd5fbbf93a6df72f890849f11b05cd0e6e211c47a4272626ff8e90fad4f8042fc66410c7caee989909e5f21d3efb120ed0b416bfa34d627755a00896ea1e3cd38c3a93e27719dfc6fc17e37f3604fe5dcb0fd9bb163a05fcd86fdcff189c8dfb45cdc2bf7dcde5f0b40463e2771abf0bf72013300832cf85f8dff1baf741957f371369bf1bec2fe5f1226e49bab60e95fba817fd697cfb72255f83)
(br 142
(chkN 8 3 [2, 3, 2, 6] 15 0x5f4262650bf1bf820dfe11d99ff32095076c304ba3d9b818a92acfbec8c0b58c14908a6eab232ee90298d0c94952356b4836a93307082d23693d11027c281290a48cafcba65cfa103bfb696951b4a76c11cdca42d752173e2db498eb4c8da36e6e752932e357d88e84f36861d297f4f80aa32957e177499fcf8e813c539c108b4f8529f4bc25d9b8619ba5cbe6400c50a1d05fa9ef23adbf029769f4be655f146af8cb95fc10da8e6e29f4fffc2e7f94fe3c0bf64db491847c6e7f6e0c618e217d2f363d48da00fd3372d2bcbb56414b0a66e07d18aba7ca99dd)
(br 146
(chkN 8 4 [2, 2, 3, 6] 15 0x8a86136c4c8ce9f7dc111c2fd089088128e66326125a19183d92fb2bf0ba234fc100b848cc261fb391388e0852afc463d73e04abf0284c857fdf61246042edd48de6273253ee65f033e0b9a7d2f8c9d7187b4c9194f8c90b34f711fdd594f94c2fdd615787ae75cf446cbe0493ea617c091998e862eba7c2fceb42293116a48f429423d67c45a48c86da0155b6d2fb89485b9303fc07fc9b1f77f33caf93e28d6cafbbe20c9cd8cda318726e44745ab335040f33a7c9c41936686fb7fc73f2652a7ce7cbfccfac04d185337cb41fe0951c504a1f7b05f79e1853473db0c967367d3e4986c0f16b26aa1ea4e5926e68c9631c35059436a7accee805a94308e5f3901dffcc3fcef8ef83d36e448e8730486236d016a42b2bf9494fd54d89dde3)
(br 158
(chkN 8 3 [2, 4, 3, 5] 16 0x61db711117474cd431b4af84fb9f418e41bf5643e7db66e368e8a4858419a5f023ad3b60a46051c6ba53c28d2179f118dfb6985260bf4195f88dc6f296053abb5b6e30b1dfceae32e83c7461412bf118238d423a8397c02d6b08e8f430a91d41c11b5086de35df30175a231c71425f1d6a344784830bf5d1e8832bfabf1c7b73623833700183c675625d0750e699105e66486530885314cc68d222bdc67b0477f433712f8229a0cf71ee069f137078c831a71a11d3cc8537119e7072fb920c1981823d14d083a7ba0c5d41034f8e48d9bb61ee223aed1e8a6db42cdaa058ec0f00f0284c33d03a0575ac00b1833dc4b3be08f9fa9064b3b8229a10e69f2be97d76289)
(br 154
(chkN 8 4 [3, 3, 3, 6] 14 0x7995f21b7405feec989327877e6e8e3a4dc6d4dd48534fabf3eb08296cda7d9e25aad2f814a7ba136660e686315961765ff318c2ce46609f3353c313353f886ce41eb765f9b57e4e3778857e9e24e9e5317e9bb34cd1eb769f32519ba2fd4f947cf9990402f3f27ba53f3743eb1213c253769053471d696b318da1201d23306475cd2c52c21b54c747ad213364604357dcc2819a7b68ddc28373fa44608d8b0c85063a960633773e23d2615d0b059be3)
(br 126
(chkN 9 4 [2, 3, 3, 6] 16 0x8ac25d3201062e506d24f9a66e0802e66300cbe8439427b877dcda609e8926e1a58c11cd097448410100b9a388b069f4be2415a79fcd19549efc5a5d0e24fa9e7ca7d5f980b9b9b864725ff9142772a7c9f29e4b059ceacefa1e106669fd601e82628793e6602c66a40337cd0336a8ef339450661c1e194b9b13ba32a586f84b37ead8f0dfdda1e148a3beefe27c27f9ff30b441e94b9b0df89fff4f93e77f9b88db40ae6e1c57e9623aede63963c0f0b82e6c39ddbcd94289bf3052ead8c2870de92e825cd2cc896236d01cb177c464f8472fb3449983d97c5a22799247379c686ff761c23b9bcc6296af33564d845c6ac666ee6807cdbaceb18cda590574140b9427d37566eaaf34cf3e3a1ceebae75885d60f058e7cc3983cce6e03ce4568a0b9b04aae6eb09ce906486339bb98c3a5e6da961bb36696d1985a90a774139a26c3a25ca1e331e665b5745257fccb34ca43690cc3dbada12155f)
(chkN 8 3 [2, 3, 3, 6] 16 0xab73d06cd63c558e8383a562e9045355c1cdc4617c8697c0485839a14e8c2d45ab1db479774820d72dd3ba53d0eaf82f9d3e24d465bdd24c0fab1060d9add4b007caa457e18c52d3a94a5863a68c74923d3124ca6a4c262834b9b08a3b048473f0e3b61ee852da2d4b0df94a6e6e94bbf57e6137473236e91c8b46d5232a39b2305248f32d00d198e1a238d9460fdd3494ca7d9e4db2dccdd8b0451b2f750427e6e7a1d64c03d4f35061d426911210ef73159a5267355a7ca476a9b4e5ee87a6ffcdd0c17e498ea9f0becd20c5208f66e1c775cc8eaa53cc62f3e1cf7514a7e6e8756231bacfbcc63c0a1ee2437314fee8ec4faa189dfeea9f11b59989eb)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup8 : ClosedState 218 (0x2000000000000000000030001000800000000000000000000000000, 0x2fff000000000000000000000000000) :=
(br 143
(chkN 9 3 [3, 2, 3, 5] 20 0x117310c44c7c2c0823a7d71cf418131e0df76ca07eb6ebb97b47f8442d6f197222f4e537d36502731701a8605d0ce40d68e781146cae4175b7b05977653936f5e74bb3de5c100444cb79eb8b82354aafaf611fc8da446d5dcba042f0802b6c27b806b42bcb6b79d83f3dc035b7a3e8faa3c3af8e46473c68b09cdd978605cba5339e3e194b6f6e56f2b5d7399ec5e095a498328f0e1968ca19c2393e8db2fae13a25cbc9a6fa19dd1cf9de31ca74d37d5aadc5e97ab76ebeb686827fceb53996cb50e6ef73e59ba726f3dc7be5aa44552a5b299e5ba133eb68532dfab9e4469be988b6f2133eceb996d12496c5b25ce65336c119cf65ba21b609ceb5a3d71c9af0fe4116e6e04e62e0682c92a2220b3de1c2a0b2ee5b22f611039eee754d33cbec0dc481722996ce6a9f6275a28c2cf70baf7518f7ad171ec5d67aa15b9c229aec6ff4973d5cb3d)
(br 148
(chkN 7 3 [2, 2, 2, 5] 12 0x93bd1cfcc5b16dccce19922da49cf7594488c29b8bbe0d74fde99e4f3082d1c4c454965124e0f7e76b3cc52284fba22dde0c2bf8a6b5de756ce60f73be5c432e325868ca91fdce71932ec9c3cdbe3493dbe51cebb127bb587d67fe50a99e32d7ba36e462132bbe1fb)
(br 83
(chkN 9 3 [3, 3, 3, 6] 16 0x38c4e241bfd37e8a86fe8f5f20b0cf70af8d31986cb0de3c4954af61d18ad7d51a34f4d311da6254638e1f285de8e7c277a9d34eee38e9d18cb8e6e1544838ab47163209cad8fe3f30aaf5a634cac4d77190af811efc9c4f133be32552a39e4fa60113b8bc8a90f1e25ac3deab5f2a85994436e9c9cc3ed5cb7a2469ddaad18f76e87b9eb8b9c4b58b805ddeab9ce28b3b2a906aa73a618eaee8d83baa8b0d9cf99558514a946ab962abdd9fe06d542f8c3b8a18fbdc0954f79caac2e745bbb580bf2d7816a33dc08631207719ef54872fd82fe2af3fae1b2a84f88d309d5452231e32e355cc7d99388cde847cc6991099cb8cdc3411916d31e8706c54d606e1f5fede46b6ec7b0ebe31fc649541607a39d0475f08c68bd97e32971cb4ce69a4bf49f27b445be327204ea01e204fa61606fa3f18488c644e8b06f87e561ea84e1571c38d6af0ad8db7838af3b16fea8b8e39bbef5fe4f2bb9574c65cc3d037d36dc8d220d16a691aea168e4559634d7e4bb90fd319730e5ee22731ea8c0f3cf2923dc31eed7f86867dc83486da69b9802c3727335f4bcabf62ba7cf1b5b)
(br 153
(chkN 9 4 [3, 3, 2, 6] 18 0x3eabe431f74c5eb96983d7de7c8dc6239c403efc9de677c46cdce4f44311b347d04e17c44be3fcf66e1eb8b5813e4f3721b1d31cdc555e4f52738bc9ef581a1d8d756de7105dacfbe5cf1cf72361eae40bd8f39554e7b59efd87339828a137630446cd29fbd8d222429fd3efaa311fe25c8f42dfafe2547c47d2221a8c0bade7d0271dd38c6a48910c8facfd69bcc43d8def89cf6fb1641710eb1a71d7f31dbf8e7469c397be4d37d077fc8f4fbd6d3390f4fa56a1fd8eb9bbed26444edca309afa3e9de13a9f56890266eb709caf88aaea8d23a62304e2546f215a044a18cbe5c4f4821247ec3d218466e83e3bb87abb95506d33934f6e24f8a0eeefa24cf41efdaf5c87bb9430f793393c9ef11c9112237c8c7cc6045a08fe5ec2f05c4d6fa5e989ad244824f674a87bfde88daf9521e2a156bf7af3eb0a88efacf13b0507c66ea6e51c988a04d7067173c7b57ecc8e79e81b0d9d075f7e7425ffeebe12effe7d493d0485ffce9f5bae32d3ec543dbbb8c37c9e5ef9550e1a0d98bcbd9cc39f21c86bd86ce7cf10f2655e79e99092172739a1dcfe469ddc2466a813d6ddc2534ad1ccdba637c473f921de41997e7a7bd51347a7bb98c6d3398d839d7ea95634eb3cd5ca79b9f3c8d1)
(br 73
(chkN 8 3 [2, 3, 2, 6] 14 0x468b4518f95a2e98c835e3e568a261cf0715af56aa9150fd8427a2129c14519fe56718ad155f5bca619931a2ab98738bd62b0f6e62635e986b9d75d06932b8f11b55efcaf73a1e2145412a1af9d554fec48dd1d0ac548da60c83bcdba57ef41523195b8e486374cbd8090f3d0cf9db8f667c8ddd3ac556e34d5e562ac5f9ced19e6534506eece3ca115e9574dc62f4a899e48b06aa077c91cee3c22bd2dc8a26e7db7fb0aa2865878bf6779910f94738a63c7df163edf54aaa61ea1e48910ec7d53cd8fd7e3ec8cfb878d3c7956d0499fb1f7af11f5e48732e237e7023f32a3d4cee89aa7e42b7a3a231f2b212afd83995c155568732be538200f958f99f57eac6891975f6106d54e7af30b8f3d117)
(br 173
(chkN 8 3 [3, 2, 3, 6] 15 0x2e2710b319ee3ddde15ebc73ce34c6c5673d7f03d2a732b5507bc5cf8cae6c7c875634c62a9eb4d042c0172f21ab5fa34f5eeaf87bb9f898d06de713dc1ebecab96dce78f5c774e6a60d800f5f5fc6bced781ba1ca8058c236d71aaf739d56b410c4d54390e3de70e79e0a11afe86ca2709da70e566521d2f80e99976e26e7a27dd21c7b842df4398267319941fdef016075eabc4e3967131b2df46ef173cc887e5193965bd88672d31cbe994c8cbf6d34265a6904e588c709d703e624daa7a1532f1374f473d565c3e68c2a9eb9358abc74c3af1dd07ae5bbe58455d7d0e33ea655e21b389fa1dd7c332fdaffe634e755196aadf1a442aeb2a8378fd7b9d1)
(br 93
(chkN 9 3 [3, 3, 4, 6] 16 0xbd87335b71ee09f647f77c87deea0868d9b7cb035cc130a37b2a635dfcb9f8f2373185b89ddc347279c78df438d8c7898cbcb9be90e37d461ee1e3471b9099af9f4e71e3279a30d03461f23743e35ffcc686bf87cddfaf3a0698f18fd7fae920df21304dd6fb7135e88df5b4dd7aa5f1aad5d746826b42aaff095bf09a5cbb84a9f93ae36d24899cfc813e54fc9baf5b432ef6a86925f6262f6aa1dcdd40d0985b9399f79b8eee3229892483a69a631f25b426731be209827af94ce409e29719146e4fa1339b106f3dd5439cd34aa4d157ecc94f9e1ee8c97e64a67d31f13424398f65396ed52ee97f1a730e7fdb1f55afc9e90ed3091befb2aaed16eb0fe3ed0f5446e3c8d0639bbfd6f124e065e9e3eee3237c5df4c67eea9f7e42432d0ec7ddeaa687dee9cd5398d8682b15772efa62ae98488e1c659f177aa13fea82c9773e1f291)
(chkN 9 4 [2, 2, 3, 6] 18 0xfd3f675b711aee320a6461d5dd376dd1c19ea68e27fe89892f70f76b53249d4ac1ed5428255ca545df8854ea732b3be05911d4479e2aba85f059091f5b8237741eee98a7e9354926fa0d9fe97e21f25df816ef80d27adfdbc39dad1c4f39aec4ce202f8956355f5bd247d5dc4cc64e197898d768785909cd0609f881ff3957d9fe05dbd26374c1bf544f07b24564e13e52a1cfdf97a8e06a36e60b0f753f57d252fdaf8c09cd47b7573eb126dfa5f23b6e13af77514a872e64131911cf553523e7a35e762b7bcad6eaef578e9e3c49e63b3be65154c88f5f7bf79f58f7fc4bb98d0f7bf3bf164e4717677dafc58cb3c04d73f93d8fcefaa1df561e1ef7a097232193eeebd841e798f931b2c1ca8f6433e82cc60918aa81206dfd4fc9d5fef7c75556de20ad0cebb9c9b54f432a1815515390dd3a30170473c1877be089aa101fcdff352dc8fb7446284611c3bdf6997a87137b864f7104d56e69eeebcc241deb6e38e98a84eee1115795dc8c8a65d40b02dac059de9915c9af02e1c3693bb1179ed782f290e1385915ec26f0ef76b0d70e7bce1e8ca7a05dbcfa131ee7d56d7ff107a6a750f5f56f43b186f95f46ade5456f11ea9d5123db4cca0b5db2c87552aeb20e2cdd5eaefa7c4465e83181ca258f039a6b732a2da6e7f750cca23698ca25afde995afddca67a652dc721ed5dd3be3d8399a3fb))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup9 : ClosedState 218 (0x20000000000000000000a0001000800000000000000000000000000, 0x10002fff000000000000000000000000000) :=
(br 143
(chkN 9 4 [2, 3, 3, 6] 17 0x32c57bc8899c012b9704e3552d29fa0857c1238425c2632f2d7f39fc7f15e03b8cd7ebf96bc84bde8b435cb2e08e783b5e83871f1ea4443c7c02e7e1de57fbb1cfc4b8c6af38e63adb90acd98f97040fc827bebd57088438f5f8f8d53704b5ec21ecb2a07c73d8e319353dad8938eab845c1375b9ddbacd38ce7e643613799dab8738e73f0fe67f1967c82770cff3f1dd6c31cae6fe3bf90e4ae52200e65e6ae04dd54fc85e48b68540edd71864577931f5ac11c8d84e74c73aaa9121d3a553d8d4886446f441112bf95b84f4513e0bf9d26ebd22da1a191d6f4367bf1dd957a445a95758b711bd6986be82bf1a0cb618c1f201f1e5eaddbafa2a90e39cf7a8344c757af9225b4472177c687b90bc111039bd4bc1490705c5dc10aef72483475e5106688388d51778e0ae38b9440f54c71bf2d09550445ee1ca7608e3729bbb0a67304c86554897a325155e3075b3d)
(br 153
(chkN 8 3 [2, 2, 3, 6] 14 0x3d47a20c68ea88e4efaec643cc75cb3c5bd77efe4e5587f1836d7c1b0f4b6f416a1b1d303f09f9e0c93bcb11071671f11af273522dcf7184fe6371cbb1cade97e39abf19cfde47526f127a3144eb8d07043b3549813fc8af327ece9dc8a20cdcc50dc52626341a894d8c857fc6d349f1171c693e2d60b5c6244441c7cc83326fa7a20d27e4c7d3a647b8c8d833cf1de17aa1b2347acd3390fae48b719ee0a3ddf50c9e43cfa13da6e4bb20e99041be7fd6862426c10dbcddc38f5ef786e08228beac7a220a8f9875824588044d5dc06a989e997b)
(br 148
(chkN 7 3 [3, 2, 3, 6] 12 0x19271cf27156300ece2b4416b122f9e13fcaef1c6be2839b5c72a8e10f8f159456007bb93aee2c585de398f778a547428c5322362a188b1b9710c438b2d04e6454f4a24531eeca8c6c73de2c8a105c22abc86839bb2c8acff1bff3594893a4c9b8c6563613d1fe0d905bfd2449dfbbeb)
(br 173
(chkN 7 3 [2, 2, 2, 5] 13 0xeb1d6c41aa88afd7cf1cf2a844a1c141b3ad36470d8905137138faf06995128e34c6cde77fe1d51f34d7d6560ebc439ed7c115e3a489eb06c87855142ef01c8d213d3187531a38cbc67a657b121587a85f4168db287ad7cc5ec32868826199d1121f5d5)
(chkN 9 4 [3, 3, 4, 7] 17 0x412110918df9ec438a41791127788e3729fdd4397bb8fbe34dc63d720ae3f13afc801ebe3093c7eb229577aee87af0ad54f70564eaa32f19bc263a63856233d359ee8415c71266d8faf1ce50f6abd9940ac9fcf8c263dcdc58738d162eccb8c691413e579f190fd331c4d1c82104c93b185dc53a91ccc68cd7147cf47431d5e6415b2e1cf48b634222cc8f37199c73090a2d508bddec2841338e63105ee2c1ac50e83bc13dd8cd790629af427baabdc385dbdc58a85d9a98e09ee1af83d6f6271e43b58850524428f83532141ff0eb12426b8f3d7d013cea4faf1c4d89bcc510f82848256099e4f516483df1e38cffb992277cc27152671d52ae9c3833e5e31149f1663f10f58e26f2141278f0527ac272a1091ca88b04862cbbd38731c2be96805f7eab1c77cf739c7877aef1e0b143cebd14c84c1104e67dec707f55147982194dd7c387ae3459f43d39b54509b6a471ef61e59e2a1d8e0a154501b13c7bdd520934397b45c7ebcb465e33ea9e458b35e8a261ed3a228a7d1371c78bb130a3a0a98fe31905014ce695729131e228ad7829683326727a8482e3498f38ed786f8893e4f47579497d0efc707789e3f3c8f5d118e4ec7837ef332151645be82b5512c78c7321409cac48aac743e642b1e3a248531e096a390e2ee1c171c0b1a4382d18a3dd448dcb8128635be96a15d)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup10 : ClosedState 218 (0x2000000000000000002020001000800000000000000000000000000, 0x90002fff000000000000000000000000000) :=
(br 142
(chkN 8 2 [3, 3, 3, 6] 16 0x3942e7517951e39f7f70ad50d867af649c749ada673b93c9c8fbe1f175c78bb63f4b280be967a5e673ef979d24694b79c71d7a227ff44f6a839860ccbe7d55d3be4e78bda257dd6c3e7f89ec02f5f93930f8b698e63710fbce92a382044eaee54fbb9e0731993ddd0f4ea21c7b8e63421ca59ec63899a5efae3d31c116af7e27d2d33ef9479e79789fe271a8ee7b65ab44897672288e909eea945e55439872ea151e3f9944770e6880de1c4de5f4a847f9513218e5a675b41a9110c0954f5742a69f30f06f8e82ea3ebe2f7)
(br 134
(chkN 7 2 [2, 2, 4, 5] 13 0x1fc72434b4bf1c43a195896009c893e84ef4133790ed606ee443eb83e704b3b910904beb477d2abf496d212e4094b43986124b3b8ab0f21eabd6fa865eb0dd7c4a9860dca91c53c8a0fec87418872b7dcfbe3e18fb7d6be8e2ac385df77b432702195e3f861384d8613b1c10efebb0cd6f709d55d613e236844f708f589d11b)
(br 150
(chkN 7 4 [2, 2, 3, 7] 13 0xd5458e2584f448896a27a31cf5464955ac154b5551c210f9db3125bb3a2423ce91855b4cb56150df23598c6bd1512ab7d0972544d707e4b304d662e04caa5a8c3d612307aaa51b5f3b34172599e082f944a1805ff4f17a9368ceac3611467ac3422161493ce508a495e0883a4d66917f15c3744d1e53740f84dd0bf8af26899)
(br 146
(chkN 9 3 [2, 3, 3, 7] 17 0x29f65ccbbdc8703a9842246444ef3deec4b0cfcf827ba8c19225197c7a871c7119a2515d16a650867320d117182288e9f7514b790ee84f73dd20ca15128f914477894451f2137d710d1cfe4e41fdf7190ca13d9204dd85b9909c731c46f56616b441a44fb8c889cbc9ee9145f479c79e9ef276e20a173a8cf706608a382874837793919920403bed9e532d43af3e09eea311ff0409863d438e0e44ad5afb3c5599bd0b7324f247de881da3e74ee826723c9ce9519d11fee4087b9dcf4bd09888b3fd5eb97d17ae789044172534b4983bd14194c72879ca3f73203f4b51bee43270944043af868404cbc8327bd5dd70c9cd130c0bcbe851e7321efcf7dc27dde54426727b9e8fba3b0f8b583d393dca31f626a3a2c7daa3873af6cc25c9444c1ed1bee647451326365c0413393d4200d1a1c1eb9123cd1ace884dec3922c21cd13d3f5ee97544b1ba7de76698f9ddee2be3b9c9f58608cbb7448376ebe8fae73dd540a121cbd4b92411e8f7c320a15d43)
(chkN 9 3 [3, 3, 3, 6] 18 0x1460a28a1ea8ac6ff98161e11fcc65c24b7110ba4d60842f9e1bb146effd210d1a1d9e23c3f28fbee8d27add51423ef8f86ac21ab5110f82f617b468ef33d31c2e11f1e08d67bc234b9a30610f47bd3d90f379f76bc308e6b3dabe5175cc7c08f509f7318e8f30dda477359921c18e74735e1995a4f37af3224e0cb088e39ecc663e227a1a5099a2691ef0b2e0fe9304f339c311c213be979c7f8c3473ee7a11e0b0d0c77c3a42c33255e239f30efe1eabe6f41c19aa2b2ae563c47038ede49cc3196b00ecf1dc3d3979bd1093c3f5f288a3a4d64e61869479e376639ec311e717b541c1df120a1aecd1f9d275623a48cf870baac19fefe489bb041e9e7ab6be935dd3c1b348380f5617a251defc16ec08eed1da526abc38f248cf14508774843ce2b550210e93591f0d993865c4aad454defc7ded451123a4bd2055192349a6f5df7bfedcc331d2c1408bb47339ce12ad0ed7362617a0ee422933bf5db881c550713f91207ed22ef0a39a59c0fea8fb89553ddacaabb619541d9e262ed9e36b8e38c6563b09df7599de7deec420f50a395e93ee19ff75db93bcce4724ce4af081d709dfeea3187f751c13aec77a98784a33d421efeea3a3947b3748f8e77a8daca33a84688a27a84134baa64f7eaff158738ebb6503faa2111cf4acc82183a5861bb88f7f86ba18727961e24c307ed2f7e879df86ecc59c163430e4cbc9b4393dd225f33771cb1807730f0b78798cf74323fb)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup11 : ClosedState 218 (0x2000000000000000010020001000800000000000000000000000000, 0x2090002fff000000000000000000000000000) :=
(br 91
(chkN 9 4 [3, 3, 3, 6] 19 0xfbdb83bfd8279de2c8d13373eeec12e97d746b8ddc23c388e5e8ef3741c688ff9b91e9f12fcc90e2c099b90d0603ddfc93863c1898fb131201c4d177a230aa2d0e6c625aa6ebd137587709b8c58a7e8b8b2e23a9f8d321509ede7473c1cb7263bffd72dcfb4e99712df164349863f3c1fcc938578b63416a3e4b528994571115ec261a2709fe64ec8a2d63ad48a97e59e20e2b2eb5498280ff974513116dec7f28fa4151909bd18626b35b97a9d8b4182197e2466dab4849143ffc8c4699437a4e451178e391a7be18fb96abcec9d19091cf32137a1a75c15fdbf8941d3e51db84dcd4ca29f5076a19a6628b5071a77720cf27e7827e454c773cea4d7bdcf161955c764ba2c8663f9d203934cbad79e11e1b91cb9c567b91c6c499915733a4c766b9dca19782d2585674313aa8c693994da4c09e0aeea213fd9084fd667499fefbaec09e72a28b0f9d760cf9b9e2b8ff64e88e2dcb382749bee6328a0d26876182e28541d4dfede6e4c82d32167e4df17fe91864f7999a9bfb5983babf2ae6f4f36941ce8cf23916538b77dd1e629142bd3fce43adf738e7329611b3761c50cff87992be788a47e5d41311be4e4ba467d21e698e7b791171cf7cf0cb4b3846b347fb832ea7211ae5d79e3391d14323572963d8f68e73e60e1066de9909721df99930ce11e45d6f1f7e7bce1398b05b93bd0eb4a1c1445878b1f78fe4328b724e49827c9e789e5265b43eb36e1d09e47bd0b48749a70d9e5)
(br 85
(chkN 8 3 [3, 3, 3, 6] 15 0x618c3e78dffb91c26e8e37cb588673bb9e1dccfc6fb121c2c749a43b4bae8473f4832e48c24653932f31a0fb992d11b9673ee2379c27dc39f77ee657711bc9eed7f6218a3dd32230ce18bb7223218cde8c3f2dd3eb890eef16190c5f7519979077337a3a0ac7bfba8c9a64b421f49942125caefe464870ecc23f933927a4f3846dd16f73c89cbd6276889624faf219d0e65e57711a2e4b88bd471939c27dd16e27267e2d8e59f95f97f8bdf37621bbe939ef27d61a2ce4191de2d624f48f7c2093ddad0ca833de8902c4dc2df71549890922e96b7d2067ee9312e449e97b8e5a5d6a7ee2872b02cb77dc672b12def847dd09cec5e4f76b13)
(br 151
(chkN 7 3 [2, 3, 3, 5] 14 0x7393adeab87ff09a2de475992192de51c26e27c451e799678fbbcc565a168237babbbfd9fe4b9d197124bc8df5c81732130ce18073344861ee09f4da43f2390cd12bcf71ce18682d8d11e8f192389582cc619a2277ee2b723341b058651e3259c375afe5bf7033f74b4c84de4174416fdd87c4e2f76b)
(br 157
(chkN 8 3 [2, 3, 3, 7] 15 0x77d6e8799e41d989e37c30c5ab87bade492ca867dd8efa0ef403dea0ecc04de968988dcbac838b19ff2fd8e1179f049a630e4bf615794f31d8befcfc73f1e746bd34c5f792438e6752c73b1518cff728a680eb33949bee73d2669dd799ccbfcff049e6e4733669b31855fbb8e3ad89af077ddba69f39204b94b2d3237584afcc92514da2619eb39083f324e6cc2d51bc80d12c7c77725db58721ac7c932d9209bc9ce12a3cccc5be915a416de9156e0ec78425bba04f4a2bc893284dee45658b43)
(br 169
(chkN 7 3 [2, 3, 3, 6] 11 0x33860c84f9c8ec4725d9f44d3a430cc5a4cc72a840ce3c139e898f8696458ac1d451144899e7f62a79c591fee061c69399a3499469d751f65bf7e783af04b4c8662d14828beb3ee5455e344d8f1)
(br 175
(chkN 9 3 [2, 3, 3, 6] 22 0x4bc13c18a456b24f2b0c3ac565c2229f79b9168c6f89bb7547144587a237eaec3147148ae7870a3abb1e2abca3a7fd9e63aeec59902d8d3366228abe957a9e67aca31458f47a48b065ee19502d331409e6f1594c345731a3ee73f6f25bb589033371bfa51586260a24eaff993c950909c503a672ddf88f316e704f14146cbc5abb5fd8e4eebe264d2476538b9070e31ab7999315723bbffb5fc97e42dc51be7247e254158ae272273a11707c445f20e930e517c8b445f2d65461f2e2722608e2b74cbe83749ccf179098a9144123994bf8bce905b0ef230fc8b51c7df8cbf0861f132f293ca0ac53cee849eed6864530a8ee9cfe6120df8d09b9690c9e2945ac93ca7df0f12285b66fb7584f9012330fc5c94479838a79716b3ce139130d)
(chkN 9 3 [3, 3, 3, 7] 19 0x95dccc58715fd60cb909e184e898af33908d8a72b32722b0e2c46b1e29aca84d5ff702b877dcc84c22c5c3c95bcd62bd0e831ef8afbb0c4b94d066deabbdf0a855cef1a656613458e9476a2de8267ad88c32ab30e5cf9559dea2c122622e2ddc22eb40bfb7ef56a63a68072ffe0c520c5ec955ca84c7441c9b304a0fac2bd9782973a117378a114ef7ae2f720890562ad4abb8b9fc3dd4338825a506137132ffc75e0a5aaf3a2f62d0e28864ea399ed38471bd41b0d148724c321b1f13eb51bd3a470eb585ffb95b81e706d3148297173a22f6e2195bd1e71486fb11ddc3de28989d23eb6d208475730f5dc43595c782def51c1cbbee8612a46bbacfcc41922ef5d577135897df209d9712230a3cea362c30c39297b935a68f7d13ac511b44d69231e360857fe62bc209bb4239c1c569664468ade826ccb7857ee8ade7f743837f0a8c8d4582c445b5494d325e8cbef17c4830939c832a01e0ef526bb7d36f91df45038ac049deafc5e41204c563e1c56e2fa262ed098acc272bcea4d31e275f915e0741b908eb61df724b23c388bf73979e25472f279e2419e74e3cf3ba21e0dc7ce2c7917fabf21de6ec939b89ce9ba6204fdede4d063c5328426454b26c3a1969ba6212752585a1684bcfee4326bde5dd8f10b7bb90cd243b37dbacb32dc775ebedd6fbe43be0779990cbdfcd7c3f1793ca0c65c43ec3e18872d1db37271790cfc50721e2d219f5c443b7e3c69f2f7130d)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup12 : ClosedState 218 (0x2000000000000000080020001000800000000000000000000000000, 0x12090002fff000000000000000000000000000) :=
(br 142
(chkN 8 3 [2, 4, 3, 6] 15 0x3f4f7ea7993680a74d7f8bc8276bf4496ce2db9d66ad217de5e2d816bdadbee7dcb6637d39d0c116cbaf70fbf720c46b7867eb9f09a0c44b60ef2f7d69a2e42184c73fd96ce5de4402725b88befcf04eb6bb7b8c35be3a617fe2dbe82bf1bbbc42eabea27d7bd50c63459bd8179711f5ee3e96f0c671ba64e4fa5a56befc68c92a8e3e761d99545ae2fa190abe8e3e73df8d16b)
(br 97
(chkN 7 3 [2, 2, 2, 5] 15 0x7dc9c46bbc2e63059903a4716c5caf8d11c2cc635eab96d10cbdfc1971a3b9d6a4e1d39db7c8b32d088b68828982e9b8d45a11a251095dbed6667af4873e266f38c67d9c68260cf92d5a82719f3d74648d3f61209877c8dd59c688f44cb0dacaa7da38cd04c11749eb02c2b11fbc3d3)
(br 93
(chkN 8 3 [3, 3, 3, 8] 16 0xc30ce962d92d86e554bd41921a557996ee302677069b504e342f372925a4be7dd665a87796b1089c1396ad496f7c342125cc7c34b79e53dec1bf2d6ddd19cb3396ebd4349b9b41a1316bcfa4d2fbb5a496d5c6bfe40b41acfe3036cdc91a139b4b5cfc1a1b4b5c87be3190dacfebabc902be4b5ac1b51ffc65ba615f89024b5caa9ada626013c7d5c55af91aabd992dcf5e740d239de1399e26f213b3a5e0b7fe7c699c1bf73497455cf09f38d2ef6d08f1ab6e40e898c826dd391bcf70874f3f5f1ea6426a7540d55cfb8153fc9fc244cc67be9912ee7b8135bb4c46e472d632758f38f5bc91e6926b32d3dd7d)
(chkN 9 4 [2, 3, 3, 7] 19 0x5bf81408b48de785ada13b8dec7b0d7dc05917dc436726ee77dd9e263d40856677dc1fc7389021de0fb2ee7809b5f757f5c472110fde3443c4873cad9f392dec0b6cd1a013bb1ef6b6e40cfd8998d2cc967d21bd9b4097b0c4cc68984e09ce426ef8d2bc0b485cd985b7296397d7b02598c84cd38fa343648a613b9e2e2bcefdec3df39dceb9ed8fa10b6f60ba11be340a12d0c04fa247dd3fcef05cac870b8592c88133ab713d305bb32b58fa364a5e677bf20142c469399e97adbee641051c49ed7a325bfb024b68e55c85af23ee34b6e42d013979ddaa10a0891ed6d0fa6c6025081068ee1050847f1ef604b706a74fb1d008d3af7b34a7476cc15fb37b0eadb91fb3a014ea48925812e403ba77f21d7a696724435869663a4201135d0074c5566ab803d7421d12ce405244c0293e40b98dcd504c0486d6faf73f4438308cd826b4fb8ef10449f413bfff9c098dfb835e05f5eefb88ddfd9af87013f6857696175de1680c163efb8fbc1198d23406b42286cc138b4ad410d1210625040de88c533222b6e41df7b662a230764e6487130defb8244c3912765a0cbbc09bddf4b61a011bdf719f3240cf391a5a397bfd8270e0f772ba87b36bc3))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup13 : ClosedState 218 (0x2000000000000000000020401000800000000000000000000000000, 0x92090002fff000000000000000000000000000) :=
(br 143
(chkN 9 3 [3, 3, 4, 7] 17 0x28959d26e0da40b450c7c3c500f14f747ebb2f8433240ab3e43d215f3705847394577e5c0bb58203fc51cf7277a22889bf5e6e2e190416a2c3d31a45d8373dc62375046eb4fbee0efeb94dd42bc6fb9dcebe682a5debb9f8d3d70b83848864e4da7d1cf8aaa4438feee5a6924df92d4f6a244170426fc65b991f782445685a8f9c2794539289114709cedda65ec9c30d137158482328371b9d8fe385c738903b8e8873058f59beeaaf60af8b8e7b1161e88d488877222cba4e1944b3921761f25a3a867e315858164438e1c2eb7f5d8f817e477b8c55edee073d783e72efc633ade1602f4b5f7b0773e9ef1ca82b367b17821110617e73db8c63e738e560877f5e296887c3bc99cf631c16e7879148e7255a77a0378b0f21eda539b843e3b9793d99da7f7860402d6f9d4db3821dddcf0f5433d1410d63e410aace9f0cfcb99e6e419d0fe00ee3a271e3b0d9caf7241154ac3bc8cf8638e0b0dee4843373dc0bad0cf36aaad9263b9024963e0b1115843eee16c3ad38def8443dedd69ffd6f0b844ce7b2a39c3d33d)
(br 88
(chkN 8 3 [2, 2, 4, 6] 15 0x1ec4dd751d86670f7550fa6798a120e6a8c7e79cfab84aa07ec12bb43c0efbc798f08f0709ee299afe3aab9184f7bb553be13261ca8118af3f608b1ef615bb0388b76f787117ecfb43dd98f7baa0b16b30e489a6c31ef0b8859d8aa8e8a799216a49d9541324085477a7d60861f0c8759b1c9fe7a568bb8806f870e05c5ee075c3fd0b61c2fcf21c5a17711209b35bb58abfd88a73f7cf43c0ace451a63561fdf3d0f2230f0a0905148c39a65545619ce2acff1189dada70e1509670202b38d3422d2ec38d70f3d2b)
(br 83
(chkN 7 3 [3, 3, 3, 5] 15 0x35f3ccf572198639fcf5707f219594f73c86762bf549b87515441674a23efa7865573b0d14155f3ee69a2828a3a448703e4d7dc43d557d867a4221d34af7133aae31e0a12d3edcf054afbdd544d493de34aa1635bee2c38878ae79d87bfc34587712b235f6750567022ae14961a2954a82c0b51bb056a82c07bbfb309d88b0ee780b63aaa2f184fdb5f9)
(br 73
(chkN 8 4 [3, 3, 4, 6] 18 0xd2870b9ec8a20e9388be38ad735722b9e675334c99b04da1de9895d3057042aaa2e39c79ee1e34e3aae6395e5615a2aab49521c56a7f621ef443b95333c2b0f056cfc6ec63f4b88df15becec3ae4f148bf6932385d541e999215e9f5856a3514efc4f68721c878d3d6b1370e43b586bfb33da78ce7b1d54aaebc443951c70fe5c674439521dadd6f279339c9af8cf415327b7138e2dd60e26c54a6bb871cb0b4fd9a4cef3c469f267439e90e87b1e67b8ceadc0a93d51d434fb43c52ae9855c91a239e6c1987e10112657a43395c931cc79b3d8acec69aa9316144395945d68d4bc762b65c3b558b31dc4560748bd4745957ac7671392bc222f8c5724d2439e91ad257f16bb3)
(chkN 9 4 [3, 3, 3, 7] 16 0x1c422ea351d6a8aba4c52654751505dd811759b3b00b888bdf73dafe56075d3c5e75e4ffd65573de473f55c87c4f6f230f9e673dbc9aebc73e28af227b1ca2991c88811178f9750278bc422f645f23df7fec69e27b1a869e23d2b55eb17042f702d16082ae70c08543de3c13582cf70d13714c32b150860b0dd46a4411dad094fc9054d684d4f61c3d9d66a0ffe939359045deb78847e2f7c5febbce9a5ef9108fe4f6727be440ba845c43aa3c11ecf4eb4bc4dbd9cfeb471d49b7bab847b3ab58567573370aa23cfeb790aba66cabd6f6713a8e8b9a43d9ee84af8eb843ac30226f85863b05868e4f7610eb0c8835d2c20d5ac49ec3857cacfd067ad368e15b9c20746a75e21a9e9edacef6621cec7b97adf99c5602c88bb672b1d4ece715c3e9876195dc7785b7015990fa5d68e115dccf0af91878ea437b80b5be6ad27b541e95c90a5be6155f8c2463cf709aa35f63e2f922bef57e23585474f3d6420164ec7f4b6e73c604b1ff7e074496e4e3be3c397b33a1c1c21877b9e8bbc3b9fb8defe0997cbd1dc27c91789c68782c5487719ef6aeb3d1edb434e345698f3c683c7cf2772ef845de286ce8212a55eb2707516557bf109dcab91ec1deae3c9b878a438a88e728b6a0b75b0c3429f36f62aeb5bdc74c8d1)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup14 : ClosedState 218 (0x2000000000000000000020001000800000000000000000000000000, 0x92090402fff000000000000000000000000000) :=
(br 142
(br 91
(chkN 8 3 [2, 3, 3, 6] 16 0x2da1de4323b79d26943e528d50bae21784bbb8e99cf79375d5c464275573e6e0caab49fae5d405f3b0e6f6675c329d5dc75cf1cffbc35d1158c5b73cbb1a5a2daa80b73fefee73ce486430efa2df85d5ec34bcb87bf9510659f16cfa872e8293827f36e9e7f4ef1445f2aa4dbdfadf9e49cdfc45271567ce277a430eefbba675c0a7ef5c272df26704beeacf9e67177279bf10678d161f2f3e4ddc4af3979234b4632db0d743bb4dc44dd0eee14119ab8bc9e6eefa0465be5c45b71fb8e3cf875de88e586f23933e3baad14b6d2df65690b717ee693b2599c7de8b0d50bb8559c390eb32d2a8b9cf73beeb6554b437b2ee33e437dde7480b5485ce63146aa37c967f7ca3d8ae7be116f4c5b512ad9b9087f70e59e896cf71cc14b3d)
(br 85
(chkN 8 3 [3, 2, 4, 5] 17 0x659e12d46f5cb28bd7267aa10c4346e57110e499c2da1b8b5c387ea1d98f6b7add515487a5252c65b3514924a59afc83de381d2d54fd41510efe867711adb9e32757734aa9570bf51fe5bed7e4fd08d1fe2bb72beb34eb95b8da274eeb351a19c9f44dc17e45586d3fd0fbe486554b0d5eeee16b6ea336e54c23a2ac3bee49699d9b98ccee97a23147eef3a5841987923cc3b583cd1f3951971d5f3146d33b8297455a2c24349f27971b0dc869dea1be8f23a79ebe2f7)
(br 79
(chkN 8 3 [3, 3, 3, 7] 16 0x1465482bdcbb8cb7e0b71bdfe7c51c58329f9758f02f199761ee9d68be40977a42777b955978c1a8525a8f75ed0c2dc1b8d860ac18b6b327872aacdf63b0c72b052d46f6e40ef052d46056bf4dce33dcee5d436d1078c832a15c228caacded8639e0d04dbe18b6545b02acf8d862af687cf04f4632e14dd71b6896f625a8f9e86ce21cf614b6f2694b10ec6a37945dd045833bad977ccc827725e9c8bd318aa188dede5ee2750f74640b7161ccbc9977919bd5dfcdf463c53cf5b0c820b73817d6058ed1871cda8e2bcbac761445c305114ad18eca3abcf04f0431c1a0d19063214b4c7d4fc8a164d61ae8c7b8dcfe71359705a9f8e9e5cfeb3ce1d9f1)
(br 157
(chkN 6 3 [2, 2, 3, 5] 9 0xfd6d65c1ddb60da447d972d83feab9b5f469955db0cb305e33ee8a0e0dfbd6989655462af7b87ba862ee6c14a3414dc6d4d3ef87ba7d96c17ccfba28399)
(br 73
(chkN 8 3 [2, 3, 4, 6] 16 0xe7caf8d2b63760d87660afee99dc5b89bc539e7c057f2abc6946d79ffd53f1cf95376cf49a5b6f4418388c51e72a314d16fd25baca73fa23821462fea0ef407d21b4dfaed7a39f5b2a3779c73d6e2c1967a788557a8320e2b48756d22c186d83a788ebb693597730f3a3cfcb88877bf9b820f3f8bbc55de78a4cdd87ba28c56905f3e7c8725829c4cf839e4b65d05f317b46c3dd6d2081f2e642ae213aa7f07c446324e30f9b8b75b5977d117ee3efbaa7e5bf3cce71b6843ba2df181c27197d3dd039978f9e1370c549fe072378d8f6d8743)
(chkN 9 3 [3, 3, 3, 6] 16 0x9c30e6c9f740be61381dc7d701704c6c21def303fe88da79f309e65b518a02c3ccbad98faca23a4e1972773eab8e9cfa8b2f17df9d1867765d37375750cf7e28eebce5f146f722c10579f5bfd19d17483c612d77745bf9ddee87cf3cdd68ff3f774dd4369392f5c6cba0c4df2e87cf73eb702b8d9733e7522838c3f647d97dd1d7a32db2e25ae82a1879d19e6a25b3b9c7372ec5157f7e9b97474a3d675851a7ae973a0afea0d570eb2ee5b439c330c1c618a5492f7e2d62f5c2fef7d570aad4d6771db2f3e6e8ed943385b5f475cc38ee4ce0581dc7952472d6288275b36e39afc946c7670c7b7ef7d97f227aa2b42ee3a893bdff273d5157ccaffdb4f74d8735f46beea314655e71cce63b2c384d518763df67d6b0774dabcf8a39e4832ba0aa33ee5c07492b4b7f0774f5d21e60eb4ba5dd362f3e0d68b07cfa9f81c4d53f65ca914cf3c7bb8ca3773eaf5a4a332da3a2289d6c613b8e56fe099773f1be451e526d0e82f38e4697773eeaa7eb604ed35b3b977efcf2d5f72eab4ad1dbeef2eada0ef77699ca6e188ab60ab30c7d793d1946763cada8f9e59a8eaf5f1))))))
(br 127
(br 169
(chkN 8 3 [3, 3, 3, 7] 20 0xcb36bb32f989be24da587233366ba287aef8ca25543c87d1c781f91dce125573d7fc3839fceef63e1e7b4b2a32a5a1c321725f189c149e5533473baaff9dfc4f86f94b7053be65053ea8f99360e0ce523195366497c60c92f8c38e533e6072781446e33e9c70f0678d465d27bb8e430d0c9c2e0ed530e4f292cd61cb9e37cb7e20d30d0d0f3dcd8930a09cec3444b8afb9f763c9c1be3a8b54afd9465bfb7a0ce20936e3c149c4eb9f6f4d848970627878c30f7d2dfa0d842b3621f460a4e86195182d5eb)
(br 163
(chkN 9 4 [2, 3, 3, 6] 18 0x13612725b0513639016ea4ada3a5e13a6ead988caa3b598459784ed78eaab39b01fad8666d6fc4ef3470fd79817237d6643c7f183273c673c38cef18e354d69b2df5b335fe16ccacc32b32dd7ff7f9388f2944c704f37440fd2f8cefeec05ab68f66274649ce5663bcabb67813c4f34d9916d0c2db965b3156cc65e671e5119393cf3006ce0cf3d209e04ea38c9e67dbf09e03ef89369556603f72f3126d1558f740e648227974250c33dc6e4861edcad8e2e6af3c41f36e823ca23e10f7c355ba6f8477ba0a1883bd2f4eee5f4073587b3daa39fccea7b8493c2db9556330c8ee7e793952df8b6cf04f23e51dfcd9b577c611c976fdcf1eeaff73f9c4b6d2a38c556a8e28cae185425665a6559a59ec3c2a35aa896926c719dff446d20465f30386537e35548d5545b7fe7914f3f7ea7ee7cc673ca9388e23b749d6fdcf9cff3aff1cf447317df1971c1679c57b28a28f3a31a5109821572da3ba1a6428f181c3bf9937ba65fa39cc9538a8eee0ce5236d0a9e8e315ca3dc168e6b0556a8f550c720a9be7384d68a1539aafa39cf7ca72658d02d9709ac9b8b0ffb)
(br 175
(chkN 8 4 [3, 3, 3, 7] 15 0xad9a0cc424e31509a2d2231c73a151271e9119e87bfe1719ccd80e3bb9c63d177e45a326c8e1ffd89e51897f465b41e7f8b696aad7ca99154abeca379c53581be8e726795cafa06fcdd98cb1a6bfb16c24fa550c71b938df6e7d2aa3d8254754a8ecb333d556c39ccd1c50e7c3663af4586c7c54b3ec558f2db5807e77dee3f914d617552a1470b0fedc7ce7dc9e5878a38a03fa6f2e385dce1949f66c7bec16a994a2cb1555ceb628fcd36762ae504e3c2e5b6b272aa296f6500e9784b32dd58798f518b7952f33c8e6ed52ae12704de3fdd10af275b6beb)
(br 166
(chkN 9 3 [3, 3, 3, 6] 18 0x9b8384fde8c147282049dc89d413bb940b7665f3228fd5b4ea0891bff7e84a0d116d7431ff5056f287ee53bb1f763f44f9f1822c667819ffb1ae5a4ed0f00a34b791c77effc1ce957dee4933ce60d6c23b2fe874f63b2dde75467aa85d9857f8cefc38f4bccf3dda24d9df79aea8c140e640711de81d11f1bcce3fd0cde90c9e16cefe5799ace3ab7713639d6f291c16046be6c66286372f3aa6b121cb2c68e5947bad8132e116ea9542ecfec3dc4f5bd1c5bef304dbf7bf5ef6fb80b124ed175c7b2dbdc1ef256c167a65fbf38f75bc23f3adffbfbdefb8b64f170f3d7d9cbc314747fb4adf9c8c76f7bc3ddbef7f7bd9e51cbc1c7b6be27a485e9beef73a2fddea39496316f473db9cb327bee7b5457a5ed65447111e849b34709358822628fd13941b89a82251bba095188d677a2ad98b5458f05839d012b6074728d571546acf7576f3321926c556c2b8f056d28d36fd31e5414455b6e8943eb)
(chkN 9 3 [3, 3, 4, 6] 20 0xcf41f19df0cf2a24e30941bcef5a451b8c492c79955eb0dcf66043cef6cc19f6f95318900577c7a4f4ca4611b67fa16c57f4f7613149b0da4088fecaa679a51ce467e516736f3e311c4725b124b1953cf5f0e44bcc9e71dd8dd5b59f58734444c7f3186e46fbcf744582248a0ff664d22a18da6ccd54615fb3518b8028bce23adf6be17d781ef1a3a6dd7556c34a3f18a8e7ed2d0c5b0bdb3d78cf598dfe735ee7aa51838bd724f09e5be6f8c8b83d5b432a33ce56a059b708e629afec0a9bf57adf469239c756cce42cdca5fce09aa0b2a3b3deaafb5b3582bd1ecd2d767d85037fedeff9cb397b1c53f2ae317ca19f5597ac6e9908c48f709bd0776783b3d891173e7bded980a4659de8cba39918fc96513d63dc2aefb1e07fb0f6cb66c7807b7fd9f6b365cf6bb5be3b7e194e99554ee19208927f13fcef2207bd0f6cf395b8f61ef9cee12f9deff7a77ca9247732a48926c5424c847b33ddef598ee704bdd8f1c83fd8f60b65150b5456c57fa8f395ff610cae3f8c342a31e17552a466789e01c652c46172dde88a7b2b772348afba25de36d0b3352cdf744a25546b57b007bdb31182a6a5b1239c8eb7c6af946b31a93fe1966e30aaa9ac48aa5749680705d98470b2a96196df3ab301f09acb3abd67b0f)))))
(br 157
(chkN 9 5 [3, 3, 4, 7] 20 0x2cfeea2519d5192c2a0771bcc4d5b0aa185506745b63871c74486c3ab8b3875192cb3152da8c973a20d9becb6a333970aba5f1b1e072089b7f06a872a651563024ab4d67977d0a81de6e32d88fa58e32a2f78d2e742afada28d98ee12a31c6b679fd8b7674f10457e83af7bd55cfdd4a29a4b2358c382dfdc9b058662c2862f68c17e1d2bf663b8a2968d097056d0fe312c574e7451991c64df3f4e99a20cdea744896a79dfe985ece95218bd9d21add9adc43cb6ab90cc7f735e65322aaaea3ef05453403d1620a8cc16121b0d2cb451fb35eaa16b12aa5c38657b3ad36d09d5bde90448250c7be98bd2ab37dad9b4b315637d0d0d3c6254628f1d27f624eed6613ac4496e7bd1967f655e62ccb415134615ab9405a27ef1a8fee73ee2b44f76b01ffdc93269268fd53efcf5b03792aa5ea8b1c2b061e1f783c6415b9f707d211fe373d576d2da59e81ee943c49a431d5f0e931239eaf0685fe8c82b351968e7dea74662863e268fec43b1d26242feaa97d14ee542a95691215b36b39d54d63b16704c74995553189f302ff13d74103b82259e43acf0f29af55498f7936aa0a4daf3b84dab66a31060cf70cd1b0d579eb631841de98a4c4907e6542adafa598835b36f1b5f0852fe3989516f1e31f63c4dd88524835bc310bae34a1a5f822de19eb0a581)
(br 169
(chkN 7 4 [2, 3, 3, 5] 15 0xc66e8c9b0b9961c87a24da5f18e7320cd5ca3b719f76b155cf9b0484613cf0486887892736b8f2846cae3194df9910cb8c08b3dc72dbf87fb0dbce3b4384f362b5d9af4caa47145af15aadbf870883346afd861b6b2e0d22965421fb1ad77f720b1e561be0ad1fb63b1f5404e3fd8accf11b4e8c039366446e3fb38f4c37d058ec369954b3d)
(br 85
(chkN 7 4 [2, 3, 3, 5] 14 0x1f7518afa5f7bfa9f545b26808b63ac357855cad55f7155753415aaa34757c38e8cbea78e86b2dfdf0c7d955543cf168b6fb8b32b09512df3c89cf1758eb795e05c4a8c5e89e25b2cc8a3abe0ad466be7a10acb41779ff706b57fdd6f0c2090904a8b75a05879e970f)
(br 91
(chkN 8 4 [2, 3, 3, 6] 16 0x2bc1bfef18ff70e5661975466d943ef1e1d26aa548ac316f8dfb946aad9e6ca2a3ae7702b8db379a6d1c5d63f3abe1968fd9456c270c327d3aa6f6a04e5687fdaa8ed0883d745511cf04568b0e97cf0844a6e5d10a582e12ecd5ee25d5bedf89642aa41469545cc7cf870569b992e88b0eaa2443c69688de7ad8c6fa4f972282daa4ba23522b1a347be19548773e6caa54a2e7a1f28c7e7a5c3caae79561c43d19b5d8ec167f73be3946ae52aa1cabcf39ff75b270d21d944dc9d0eaf887a22746f187e9bf0e7dbf4fb7a9d2a09cb58687851e7874bd36d)
(br 163
(br 76
(chkN 6 3 [2, 2, 2, 6] 10 0xb6bb657982d7d18eeffd76cb3667ec28cb49c040396b3c3bfcff61f745fa5b7a5425b1e05ba7d71d322a88426344ba5a0200c14be3)
(chkN 9 6 [3, 3, 3, 6] 16 0x318ee54e20226c9f862bc60123009540e55c64b65679c43dd5e630211a57c4f72ff3880cdce7c3fb0070f4c798a849df8dfbd389445a6f87735b2810540e1f1816d52ab3258ec2b959e230ac018b949601cafcc19cd2bf638cb4074c16b58031a2d3880b1857afaf0ca2474632d6210f898d945b5471f5d2f2f6fc2b214695f1cfdd74b1d74be7f1c2b1738c12b32af73ed8e6b8a11cab1865e09549e116ff8e8acb9f4ba73e2ab663a5e18b7fc72b44fd6a0238c4acf2e3a73aa945ac769b0a85cc6568e28f1c511aad411204bad1e1f1e788ec34500f1aad11ca3c34575e787d57cbd1df9f65c73eaf894d1344773a1f7bd27cfb2f54e7c8ec404c1bdc31d0a2abc422f041d7141454d06535058c098d9326d97151acb766157d1368baf73cd7adaee1810258aa9343b9884aa9379f0b7f13f639f5bf89e30271de6cb953f425062f60f9f61b2f66047189118d3c76663954304b2ef55d8eefa349581c2413ea31ecc0ee33b863a7f9992d1065fbdf9e69bd215b4bdfae83256c6530b7bd698c954495134c554764311a569b358b7cad0cb47d959ad360594323ccb4ee63890b50ca82a05f79f20af5a6e31f42a97e2446e30397eb93823faba3ffcfcf7bdaf03e1cf8386ea5e8c84a698e476220d0fa0e3e1eed7e543ddd5743771c3114f7c7eb82d892ee1a2c6854b6c604930c704abb89f68a681bee733458861c6ebc5b6531d54c49ccbdf18bdf9d34c25f5d4c74b2d0d))
(chkN 8 4 [3, 2, 4, 6] 14 0x377ec072dbccc9e61d1bc07471af9c3bc3b31f79b79b28abfbf8b48654485bc3d301fcee187bb463b9465d5b513225f32bd06be7239dd5fb3698432a46b9f53c742b14434107f56e19ce8a41c30efbf89e780ef06322b3b3eed7660bbed8f9b1465616c0f465d3ede856a312b32a17bbb8647d357857bdfee8affd63c2e05bf76b65b3057cf555d39f442bfeee7555be316c55ce28d8b9d5e0af3e2ad4578e7e3f3a2abe2aad8ac2be8caa39f71cfdd0156ad8b63b5d2df661cfdd1347870f))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup15 : ClosedState 218 (0x2000000000000000000088001000800000000000000000000000000, 0x20002fff000000000000000000000000000) :=
(br 153
(chkN 8 3 [2, 3, 3, 6] 17 0xfe6039684be0f65178883e6b201fcf1c5907e277c685c03c5828e3f347199374e857e0fc5e43be0ea407792947b205171678e9833666e8906b514d905ba606e3f51139df67881409f8d98338ef4e322bb8a04f65c7c4e4a4740da3a8bcccfb4333131cc41c269929e6647a2d671888db995ad908d4f3301dda137b20e13f25e0e3fc4f41599b4f2c1ba1b669e3b775886c1953f5ad9a208d5f1998fad6c9e8171979713df07b26d99c11886cfa59a2593d116dbb25233823a1651058cc66f69186c3d49ed7d145f7ced08e27f9828e5674e88a7b1e89ec7e06d36a7d1177b)
(br 173
(chkN 9 4 [4, 3, 3, 6] 18 0x8fbd809331e9cc138d34f5520ee0ae8bd4483092cc88282285641ff23e5df514a0b2e6b91f2ec685943b31772aa4ba7a0aa919d1072c823375dfd54459434e9f4667232f66a29b2e91821517fbe116a71586f2f04a4de1ae0e10a92891f50541dea227a0baafaae36631ace311ef81d0ec9646b83a3fd1c4dc1cd32cdcc10445fe0f1af6550d8ed562a6614d908b10cef59c0da0bd8368e7d63aa8360da3999bcb410ced3a7d02389378da1e2bf3644d31da6d4c10d7a38daac3387b3936aa7a5903faee550482769b07196aaac2a7a3b104747b37842c2695e67a20a958ce3d0bc2d60583fc2b6497ac998132be54153d05d909c472a3b3611c66327ad65907f9df1df330cfb30f158b7d0f33eccd838220b8f817d969a902ff781f01fc1c6704f4f781fdef2719d17bcb)
(br 138
(chkN 8 3 [3, 3, 3, 5] 17 0x1363b3dc10cba19c9f4660bd5c7df18fc441bd8ee4304d738a5ce355d4b2236c838d737b890f81c47b5489b1983d102f224d2bc0cc5e77044776af41c26fb60e9b37ae843c7151984df8d0dfb0412b2ed7e9110848defd0e7f5eef4110719be84e7799f8dd0ffdeb4c079bc196b180e235d4a4360d1ae4d0daef10cb8a1f0d9af4451470bc0fda43ee252715d3d066e4830d8cc9bc403f1a21cb8a6a8be89a179e96816abf11dc886bd41adc4f8c90632fa0f85ac35ae87b292ee3f84e257e67c64f50391089f4653689654452a2f704821ac1c662b4463a3a890ae8fa615ba9ed08a0964775d01c44d60eac90a6d13dcb)
(br 183
(chkN 7 3 [3, 2, 3, 7] 12 0x7638f1a38e24e71a38ccde23968671b1dd931d5605027e2169dcfdb1584f3609f1cef0279be3e3cee2809c29dd95595f1986f1378f55d388e360eb8c123791f1e333b820d904dece3394e3a239de10b1166c05cd8ed4a8852c60449cde47ca42c0b3d13617848fd168857b)
(br 148
(chkN 7 2 [2, 3, 2, 5] 15 0x17837f18a9986f0bbc466474ff4bfb28e8e333670ce6ba94221849682a5a820a20fbe29f565cd73d505742a125ac62bc3cf8f1c89e6632be085dc74d8d0c667aa97b9f44c731cb4aaba15a3db14a70ab6d1c0a2a8447330b0aaef85ea7639502d166f2c08d1c4edb331b6544d4707f8de23f18e824465a610cd11ea16b)
(chkN 9 4 [3, 4, 4, 6] 20 0x33fd48f55285ef827fdb323a0938d088c543a5a169750629e893fbdf9901caf01f3fdefc31c1e360a910c52a264c75ba1fef8cf291390df431955171910c783b6671db28ad3631cab8eec41aea1ef7e4fc62955362a03a6c9c4dd96984fe26afb8d1c0bced4e2907318f544cbe14214e54d8379384d3f827ef8e8586307451042d3f877e298de48af7f9aa48d4161f7cdb69a2968a416a7a2f61df617127f0b768b20e0b01decc2673eb8f6a9007838f964f4828bdaba3394f73d8e670706393f99b20f2f2cb89b6669e8831c1e8d94528bdfbf9610dc42cc60642e098c284305966320c51e882e21641cb358e38f144ae91635c5df085b891ad6c469858980a0737b1cceb7837c69db882a0f97049b9046f03e39de417b31c5164c5c58c6c7b197378c7378d0858fd4636b81507633d2098fb4bb8ce130b58cf97b75203948285314258cd60b31cf627f0de25ef80ef799d6f0de76a42cc704d70f71a296365fa8ce21b19ad968bda10f0a670a58b2f6aaff0b4535e1048149fe2bdf2be521ce39484c151c6e8933e22085907b4c60de16c731855d7509dbb2ab1a1ec77105950af8aa731cd955176c361365ea7cb007c7b265d886dac03c5659adee89c631e35da24a4098305106a76e21b1068e4160b1863529d21828f585ece212623d616b38d7a123381e29ece3095ea0dae8968cb2a0ad754f9d49c5dbd037bb9e62ab26ff93854ee04955b9662d48452b1653ac857cc0e6b13cc856ee15fd23d104548a83b5217a6fb8f))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup16 : ClosedState 218 (0x2000000000000000000280001000800000000000000000000000000, 0x28002fff000000000000000000000000000) :=
(br 129
(chkN 9 3 [3, 3, 3, 7] 17 0x83679bf2af7f0f7f279532a7811ebc64ac3ce319104ca9194ccffc9c21314319149110d36078210e7447b487e13de2ca71afa7878ad766bceca788affd9718b7e0b8cc8ead7f1189c66f38c1c15e3c218f4e5537046df1adf6330f1520d4df9df14f90a609df79753dc04e9febe31229faf710c426ea1dfbe249b7152efc788e0eff1b1d1ea8ac0ac71782ac677c42eb2947672ee6711b2c5617cd8142433b121638c60b2ec2a41eac0c68fd72603b291d0f29aed64283b94c98c64f1483d586bf26a71dc10ecc71a07130e152084cef7189047362aca65e08638d5205fca83c428c6c207870c70e556da388ff1ca955066c677907ab5d0ba86130ba4fcdffc238f8eb97e202dbe05ca03d5964279b8431a1c494a4d64089927458524c0e4995ab822c835aa540f563df1a996bfb8850ab1e190a5582f175086148b3c95ab5ded7d156a5c423aa291f5361c438bcce339521f5f4d98fa7cb3c84c8fc882bdc2309994142664870c859d01c8815568703bed5c0a050d791d51663d9d48a5e58f2ae5216740763c15f58d1)
(br 157
(chkN 8 3 [3, 4, 2, 6] 14 0x470ab22cdbe2bef07513410ab26765d381347e158f2debe09802f721f0952dac93c09d968e14a4de0cd9865b7945b07e0fea763363a98a1c7ac20e1da522f03e594f8e19e345721039e98f1a8321b4406d19ff8b363dd4c795defcb38d21522895ff3fd543202861f0823e542b1e63bb4da136d817e3e7f338db527ab728b1e21fbe5b8781f9d54e8719657dd548ef53a10229050a84e1ca7c7374b7039ebec193)
(br 87
(chkN 8 3 [2, 4, 3, 7] 14 0xb37ba347a650a22ece3d2eeeffcbab3076ba9111b5da1ea18a7ed23961e9d4599a996b30243c0e7a870475a90dfc65e0a1c3c5390dee65f68a5975ac17d04fa90985305f59c7530bac6f52a21db8ea4faa226b70a77529dcff2cc70465a9c204131ac5983be80735d2e412bad56e0267523dcce19e1c4ca417cb351f42744f405f29d72cc45235c1d0f99b967a1971d4988a5660709993)
(br 136
(chkN 8 4 [2, 3, 3, 6] 15 0x3ad04c4230dacca42089e34fc782445b7293adb6c40112630452470e1a78fa7acacd748725ca78efe3daf1dfb32cd765f14acd0e0477cd3c7accc7aeee996ed1eeddf435f74cb2e936880822cf1a36daecb3d01b35710d75e97f15c4a883ba7752e807c6ceafb045c59bba0c41ed4bf6dc68c78912ff8d1c67c9e7189ebbba5503865aecb08c1dbd58242ff2e9df6b7e8c4d63deb66bb267554731eb25bd7c71630aeb2633d31171958cc69c319bc6ff6235ac9e83f9)
(br 150
(chkN 8 4 [3, 3, 3, 6] 17 0x53bc9d4ef318a793e314814d3e9e0c98dfe779d7c8c793e312595a8ceea04d1cdafde3a23cbdd4463778f30f53c26631c58c9ba9d6f93c7658ac363b823bc63f982751498f26b2d379dd33fe8e6d99970bca415f755a8ef04a5ba7d1bb4f4788d71928f1670660b2e58a3960a6df8e21e52b337a1c10a72c576bf8c98b9664101cb1dfb1c32db12a27de2719d5451acb99d96a453bdc7a53c119657bae1077f4e3bd883ed7f112e5394a341f5120ebc5f2623893594711c76883de4cabe9262aa449a3bbe4986bba3dc0890ce8ec793cd7e61cb35924de5659493e3871586c3be659c0919476911e4c65a4d1ec8134f5949bbf4e12e471bff758cb349edc9e29cea64a4879317ab1963d5227fd4fd8b5e09e632611b268e469bf21b5b)
(br 80
(chkN 8 4 [3, 3, 4, 6] 17 0xcacf129066cca41963b629379c6ca2e5f0651ca56e6d11a640853daa27bb8acce995ba718223513d104c94be9441b31827b910f7839504c56ecb638cc70fb615ab00eb621c9e5b5563eac03d5edd9013e50b545583ed9bcab26e8e52378eb85aca719d4e0fd888b0b966cc791c8d176bc03c1650f4dea4cb31997da23bddd40bdad4eab443ff916426253a1559bb8c8db1bd483dd1e5f7d233887a750468f1a6432e2b2267d3b823ed91827836608d05bfcef135b825c6fab172cd1c471315bd0c6acab471bca3b613e393)
(chkN 9 4 [3, 3, 4, 7] 16 0x9fe44ef8532c994c089941aef562ad4c9bcf1855f912a21931a912664ab43fc9e69c4e2b7d2a1f4519d5df8b1e98db80b886d4904c624ab0bbca4cc8b7d569332d371797ddb0c88cf741358a30e1721c14eed7b1e3be0a1763df64c4c52c22db087eaa55e23107cdb935c429c7e12b85dc4c6548296e346bf68a41566ea19d4a6e5b712ccb67704c286a3d1bd8efb04b36bd8f2d82bdccb8a7d98a4aa182753ecf88c48610daea4ba2189db1a7ba6b9773d3dc21d9c17d015664edb32c616614c9677a32d9ff04b62441db138291b2882a415944c099543d94d7c7e55f1ae0fabaea2cdd5261a04d63757d830daea4d01bb8025dc7c1fc01c7fc857933b812c63788d43381fc8439b18d8fdb121d41c639df101fc86d27665387993750b83b1cf3b61748b88dd581fa4d6e08d71aeba07df3ba57e216fc86cc608bb966c683e282153180e4d8396ebda03e6331498ac0b70fe37ad45fc95c2b98de634176bc0fe3e796d81c07ec56e09e841beba996cacfe0fd1b54aad78283356b3750c6ac3c9e102f8c2c43557328b1e71d773ce5aae633a4d9c5e71d4f11adc65e6a1c65f3c446996ea0e75b411adcc55771269e8c632f24422fceeb2eb5698c5e76efa2ac99ac4e8d9)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup17 : ClosedState 218 (0x2000000000000000000080001000800000000000000000000000000, 0x228002fff000000000000000000000000000) :=
(br 145
(br 161
(chkN 5 3 [2, 2, 2, 5] 9 0x36cdbc25936d09e9cf2720f90ccab238ce88a50bcb1ea99fe59bd2125ea7272b)
(br 71
(chkN 8 4 [4, 3, 3, 6] 17 0xc8ac8525efbe8dd7d01f02cbbc8526a0aea71fd46f174195de5cade485158e0863cac50b855bbbe9269ec7c4d60dd27d57f2b70ee3bc2f2d85e09544cb38fc472e271750b7e3e619dd7d093c4fab73cba9c7ccdb9f775b415e2ad43a63a2ba8c7413e96d156ee215ccf9d4ced917cc2ee55f43e99dbee835d8c6afaf3554863f1e4ddfef785326abea4985eab4e79170f517e3ea788d8c8d103a31e9cb60fef783e16fc95cf35688a5c4c6aaea429229e891f23f7be47d46ace7ad87df7d44442817d77e2eb17b47a95d1ff03eaa63852f38e5718c1f8242212b3d)
(br 125
(chkN 7 3 [2, 3, 3, 5] 11 0x28ae8229fad661c77a0e3c93419218feb3bfc8a78aea03e9315c117515e2a9a214c99d6b30ba8911ea462a48221723e5d17c1422ccf3f795ea8572edc49705f419d77604860841024e13d390912b)
(br 91
(chkN 7 3 [3, 3, 3, 5] 14 0x3aa5bde4c6be2b871f0b2a708ebe46af61706bba8d74202cdc26e6608eb676e595df26a8a692298f642b6663aa89adc12cc8af949d3e376c8157537fdb927a5067913d6d3f51d61cf77f5e3c996c5e889617893f222a595d2ff8e00976eea3548a49f5b8a099ed359ad8ef5143da098561e7275dd8a21f9059a7ba1933d)
(chkN 9 4 [3, 3, 3, 6] 19 0x177a8bcf72acb6353dc50ac3e330f3bb53a91085f0225ea45da93561c7c12dd5dec3443eb2e32bb4b71ed1973212f2732a4c72af6097766a2edba2a67cae0ca5ba847ccfab0d10c7a227320ef1ecfe544bbbed289e8c70a4b25f765b7bf233820687d0d4b538838f6ea9052eb451f887eb7b8a3b48fb8a2d10a3cf3de3c15df245187053968a28bc7a928410b5a8be9daa33af2e225a1cdfe7af71dbd6b239e020fdd557c20cc5495da09ec29ee3b62891d61fbd4f3375efcd49621ed35e152096fa1a3236dec4775e3c0fd2d4d10486a7b95d2fe0efa58287e97ade9ffa10abac272425f95a90d13d025ba9ae11f4b5526ff73c8fd10cd77a3f3dd09ec384bf6d48962b8a54e84f45f1cf20c8480a7f87ff7bfac3cd117db3de4e2180e98573d417dba28ae7e0251e20cd1ed52b72612c32e38ea253bd8ce0821c27b9a93a321b60ffa99a842cadf1cb6eaa6894496639cb09ef5703223c71f56e8a9ed1db47880ef87e85271d2cb555e9c41cd525b3d9302f44f743e65c7af51d7b5864c218cbd83ad1c752e25aaecf60f91ff80dff5ba8965719729751d50b8c99ef3bc3cd4e3c999fd0527e7d6883ae1e2c1208531ff9318f26f7a2fad17b0eb267bb5841538e63cf7429224ded67c9ec7f)))))
(br 149
(chkN 8 4 [3, 3, 3, 6] 17 0x1d26ab0fa3d4bc72358cef09a93797de2312cc978e9259a1f16fd9aacb58d08572cde54ec697f04df2b33cddc9657e780facdd6c4840c7cf19e6ef8f5982d934b0fc3e9490ac9262f0d968a42596c9838f2eb594d0df13385b871c168cf91e8dd32137d02f93e3268966721b15dc41d50ecd560b71ec4362ccb4c77551421cf587deb77a3fc382f1e8439a92c231cb7b50d2e4dee396dc64314de21971125e80ee4644de2fa561f5d4b7b9e0e29f918ae31f89ae1d71d2fe5a9a6398965363fd10b47a790b4f44b2916b1a23f5bfca78b47a9672f7935b)
(br 153
(chkN 9 4 [3, 3, 4, 6] 18 0x3d5487e79f3c29f547e4312f320ef203916212605e608e3978f5e32d1ae3e1c6a567d4141899f56be4e34820efd952f2e7c683e3853e69b499ef2382a6c63270449faa3f24c89052622c635ec73f9333926446beae9d139cfe0d0de44b7279259bffb3fe19d0d2f6bce64c32cba68190b2fe07c8bbc33b1038ae0cec64cc9c865974d790a79d98f1877eb231f80743793e93a9339c73bc63e4644b4d7c93e7e270389b224d258f5d7c9bbc6bf1cd765d963fcfe3de14e5369335f549397bdf68b20b8661716b193458d0ef8a0bc989ff4101f3be29d58f681dc1b2f31afa3f0b96f63e8d0771d9f38fc47beae7538c4bfd7cc0e9b52aa53d9fd2c33fa5a6fd44b67f237bfe4521eceea7be85f4104befaf6a65e3be97a9e41e35ffd94e317f9de9bb2f9fce309c2f3de7f711b933d4e45a38e5f3bf8f557b5c7b82692d2cc3a912c77fac52f6440a7589e13eb2d7ade8e38d1cb64c8257a4c13e0f5e9624ede2fe71c21f8eca39bb4b19fc1d2f1ca5c54df3c59b7c930353aabcdd778a2c9900feddf52fe1b127ea4bf8ccfe5783c5555276a5f55c3b4c83e97f520d16849ed324bfc1927c687e74fbe42975c99b69629f36999b1a21eab32b91f5aa901f8b54aaad53459bd8cdd624f1c23bb19b2a582bc98cec835930a659bf220a921e836a499880f8fe789e97659a0f8cb341998239175a19c9a62302ddba19cb8f588e6629e77f1de52fb41b02debf2e33a6d3e875eb199125d11fa2cfccea7fd6a2d368b5eb168cc8c684713f1cc74b12e4baa7b26f7)
(br 157
(chkN 9 4 [3, 3, 4, 7] 17 0x1350ea4e14756becc0dee52f0e6383204e41a793d1243acdf64c102e860545e8673660a0d78917a1811edb3526719dd7d4520e840252f075f97087660a7d1108f90876684a4b40d81087c65a63c6f0bd0fa14965ea9040182ea00c103a2cb40738cb50e142a0b49ecd8f057d10a080e82eaf54389027bdb30872b04482a4e0ee447f1d62e258f10615f469314715b38264ac16bbff3b7ebdf3cd37e4ef8799909bcce81f91a27bdb701d4ec78201fc9e3a2f8c45d979a6edf137ef3d69ddea423fc1027279319915489cc682d46b1846c9e7846307003f8e67d58fc10eb824f36a4072ffe26e5ef3cff4408fcc27ad36a3270e36f3fc0adbea62c25f16a59e1d84e8b6222d9f2f1062c2bc9fb78e14bbff8d1dc2743957ff055173a41db1c654292a2703a4e09948a198e414be2d7631db119977cdb18e55c649ed990a91a826406b27b78e63520463952a94990a608ae8717ef9c6db2dcbb11a4f9463b6ed197d6899cd2aa2c2a6476bb1115a6e1e143ccedfa6fc49b3456f841b3eaa431ff5f331a9d2631fe8c3e6770e0abbe329927148c91c7687aed9e295521a4f6cd7db6270cc3e2c2bec51c7e482721e7cf1f7d11870882a33398feea0060a188969062a8f9b63b6098867f6a9df4225a549790e6fcd98ed430227743276bebb0eb76112d1310aabdf6bdafe87e30a0b37d15c4414a8566fcd10570878fc138c8d99773696f7)
(br 161
(chkN 9 4 [3, 3, 3, 6] 17 0x5d0b356db19d98b35953942b774455d3d6605e773bfa35276c625409c2f37ab05c762b662ac4e3c2a2d715364f23c95cb4ba750bbb724df8e714ffc0ed98cd74e22e2386766b20a21f52cbba83d522e05ea79995f7aae8363379392d8d056ccb34719168cb66523255e3ecd1aa1e86d719ea90f488445a73f16c3eb7e1eb773af3f2bccd652d538e920b4f42a0a597ad59c6f51738ecc35e9e5aa6aa11d41d58d9966fa0aaf882ea4133642247dc4744dcafaab5f475d036e3c635ec87444e4b4b34185b542e5d425615438ab825563d88e3c784eaea455a91bf0a6addf156a7344844297577c539a1463d89690ec7d5617f33f5d05fc55898d35dea12fd5a1195df38f1e0a33e6c6a90eb04a61c8d55b3fdefcd763d0e82ba0e7c1b5ab43857fddf2ef1b3548cce4b58c960293f84c68bb25fab7bf208dfb342c6a92342aaf31ae8aa15431131ff3560a2dc2dead171a72a4b473fc21c8bcb52f1c520a4fef7e1694984b7d4f73e36af1c971f8ab8527f197326273f3386a58ceba2eb1872ab88a5e38620ae39898d0c662263f9ab18886b5c7793ea59370a5bda0c4aa5a1c8bc789dab05fe54abdb232ee0956bb97855f379e6394c8ca55c67ac132b8c846d754107c71edd262b85a9aca82ef8c6875583f3118a5e6a9066accc3963caa1c4c55ce92d8f19777d9aaf164541b3ace7a8cd3397065d5059d48b4e44b137d26c0fcc6bb33f01fbbe07d9b57525da155258653bf99ab4392f9e468c5)
(br 129
(br 77
(chkN 8 3 [3, 2, 3, 5] 15 0x1c4a85e0c60fbd9d543b498ba3785d73f2eef33c104fd62bc67149af54fc577bc9ae3751e6740648923f16fe2152e9105ae5c5371c3cf8c571def05e379c6ee9a38b1c9d51c6d7a3f9351157a2442dc718e0d7582cf561905de1e55971d361af87aae399937108fb121820559ccbde82fa6bcef65c31c7e2aa7d4d0de633bd448850c773f07fa1864873a3bf2e0ae770c71dd5443410dce396843cae399c21e3c7e043be55d6fb26086df9700f9da4d458e1b047955cabb947e5731e5fc38daf8f5424fd71d09568914b)
(br 93
(chkN 8 3 [3, 2, 3, 6] 15 0x20bbfadb6bb7be17857f985ec63ac88a536c9c613caf0bfad0f5d8efdb930a7d45326835dbccd849bbd05642feb126efdb38cd8937785e45dd8561e5924d5e17ed857cecde3c2971db43ce336169c13290ab47eb0502c3cbd9b2b863d4bcfab9ea78235f3eaaec614f5a1ebbf514cd916714863d6af0bc3d60abc9317c39c610f33ea57067d60b3875b385fea452c15ab08a582aab2ff53aeccf6f811ab578c64c229605786992917f73f714dbbd5)
(br 143
(chkN 7 3 [2, 2, 2, 6] 11 0x190fffabdcfc75f196edd790e7e972972c204532704a7e1525ca60aa8564cb42d7b85a9dc88aee7e522bc73f5ffc23842bfad4857a97bf3b1fe012925c2fef7d85cc110c572916e01c252f55d9112f04b71f)
(chkN 9 4 [3, 3, 3, 7] 18 0x3df63e9e09ee24c9b5653c13dcd40a63c1789ae53c175156acabe26ba0ae817a9d3549267b888d7a5c717d194d12e12a79f40c18707d22ce33ae8ac112bd0ca428134f4bd071e0088bea0a5f0fea127574bf3e9c612538f22c2b38ac5bee357d51f4e31167fdde9308b3c39682a753bfbff1c6af1577c35f238fccc776aa591c6571f31ed9c67189c769331f584ca62aaa15bb24d8f98f6c483257555d8e352355386a76630c89dc62b76054ccec3e080d60eda90d50f1df14d02d2aaa7b94d950c664c284eaa75904fb177641db15e12db05552781af9c10f3d793a69d8724f09777f6dafa1eaabb65938705ac60aa1bcd3f1e7c638fcc171f3184e76bb25eb256082f5dbcd65efc6f13c15aa8e09fccec66a97116b1910538f98cb46425e6aa6082b775d84e2abb63e29b578e0637522642286f215e20ab1cc68631c1968117543795d18f82098aac90fe7ea29e0aad5588c64c4391498ad4f572ec2ee2e1fcc8eb255822bbc111f99bc2bcabcd774e09eeb87155dc9e390e2b89bf5aec5536443beaff9bd9fdef9572e9ac60555f563f521bdc61bead0e5919fd4544fc88dbf3558aa690e37c98a4335655951558feb15b6d0f6422bb159b13fe31cc9c9a89fc9abc934139190a7ad9454563b22c608ddd8f1f89106a46463f18a98c41813229fd4a755aed2fc767f530423f0bfedaed49b618fa995785e9a13ff6c2965c7332621d48d7ea8a88736af220de14f1ff359d4dd07078858d))))
(br 125
(br 87
(chkN 7 3 [2, 4, 3, 6] 14 0x1782cdd45fcaf06c2c1020ae09e81dd98f60b904dd0caf1e87fe08b33df1c568d7551220f743ab670e317abd8e37a4d4882055720ba974e34987d578bdefa9156a5ef8afc55b3a9178ad4452a2667b91044358224772ce75cfa80ba0c6d26b322dc926757beca8fea71c7be72527be39d8b38e14e3e3cef0bb3966a78efb95906c6f5354e304cea0d660ad9b92b2d)
(br 147
(chkN 8 3 [3, 3, 2, 7] 14 0x1c53738cee38c13dc4974151785c25f42ce0f1851b6640bc13dc48ab820a7710e3582757db502ef1c1b320be904484da760d599b22099104c8a877953bd987a9d04e9a8bc115f8a35ea7b8908e6b990af17deb2cc0b89598dfc41b08367c66f47f02e378e7b8e3b34dd0634c19de259b94738cfa12abb25a2ce6e3b84865f4b3056cf8829f4b472ea0dee3371bf39595d1d)
(chkN 9 5 [3, 3, 4, 7] 17 0xdb63cdbb30b43614b5ab05d6606e75664693d5d90ea448f8345a7d79391d0c74d8be1c55d3c3c0ae645fb62ad76db2ce9d945e0645fb6bbc70e3b78e5a8e1f6ac29dba76bccc7bf8e364d808f1ebed45a55e3a382f3367a20c849770e415d17b88a743d582fdb4d9c4eec8c78bcef330cd64af49b38c7db176b3af63d59bc6becc17bcb8eda6d94415d3b0c849f5458f558ceec7648b3a79cbc967af017d9c3b1c155f10f76c7b5017d5d98f257d99d86ccc12f27d1139127662371a38f3b63b3386ccc75ee1d537e2578762399498ad9805e5670e0d9cbcd58e34e6252eff1dfb282bf1c707e79269899aa5c60fe1c5e045d49b8e63b8a08bc79831ff5e01f69c747f1b38d94363d56aa45e71aad0f8ecf44750924c27a70af753bb31a4e5e674d244fb5601107c83e01d78ef75877b879871799c32240cc39bc41c7e366166efcc9c8b862122f7928f1ab0d4c7438bc72f733907c5f64f58714d23efa0a0a91f7d87091c534af5d197523d0cbd91b47f43e93673285d1b67f5037645726cde932d8d01a520ab357b3fb2e1dfbeb2fa85ddf5345aa6868498bd5e50df13de57ad436ce0d9bfd6fb296d1288c743efa31d35efa3c51a38beb6eca8df5066ce8d0b95e3796ba8e4e21f7ae1d8f1d62fab931c80967e55e1b7bd5)))
(chkN 7 4 [2, 3, 3, 6] 13 0x3a908bb43c36960bda86720508767d637ad43a1a3be4111fb50cda721db66861cf5c3ce8422f74fb50d2cb4870868acd1a26055df4b1df53d8f4743223aecc150e3ae5fa58a7a58ef9ae856f55cabd3899c9e877a4a09447a2dc7a1d9459a3edc982755f5b6fcd7675829d843cf45ae3eb5da5f9))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup18 : ClosedState 218 (0x2000000000000000002008001000800000000000000000000000000, 0xa0002fff000000000000000000000000000) :=
(br 97
(chkN 9 4 [3, 3, 4, 7] 19 0x55648e27caf9f79405d92bec70a3f6f7e37c24b653649fe915fd3390fa97f55e199c9313fed5102ffb0551e52884df3837ca83877eca6cafdde386e95ed8fc1fd210f0caf807c1ff87bad3a6098092dfde1cda2da6e65e147d7746951f793f057ecb4f744df3e906ccf1f84deeb4fb4de69b4c983ae41f3d4c7f68f43da309bdab6c716c7aa24fe5eef26cef3eccecfe779bc4dae9d49ff94f3c2f02f935d69c8229e0fda9eb7862e817f4d6ec16bfbae4ffe3809a3e3df6513e9c8574ad9d41453f360ad36912f97dced261d3955d30cc3412ae7513eccd27bbdb147dd12ea9c8e39e8a3f4bd8e0b02e9c0fba8a2c9dc3a4766a882dc7fdb140b07577f699803eefed51b20cd5f1d45dd2a721f7bab3b2158ba75415fec55c4d69f7060be7d55ee8261d114dff6c798f33376cd11f754e52fb4c31fef0c0fbaea3e833bbf6094569ab524bed25b8e7b419b97514fe88aec31868fae9646f76cdac2be33066b906fd650be776687a993baee0d4507aafb5c13cd52058f4dd0d00f8694f6d18166185364caf4fa776682ff85ddc099de0c8ff967d76b19f0aa56cd194f6ba9866b00fd5c2ceda32c827866b15fed75adc21ea8947b45d6b31e0a055d8a69854ed1da34557c4714e07a254cc176f57719f6adc9)
(br 85
(br 84
(chkN 8 3 [2, 3, 3, 6] 17 0x13a91b736b25dc9cc81df32772df6c33f6d314c865b2927931979361a68524ff57ccf89c45e94da1f5dca6641c4ff34e4caf896660851d2937d9441c4e6493d36d0fb8b590761a4c4e5129ca44679052f93fd48881a30e1beb6e33e092ffda1857fa303e57e97a09f4521d6192d641fef7e53ea636f878f679912f3282a37925ea66ca8e7bb8b2fa3ba1bc84f9974333948a6fa2473bce911f438b19c65e4f6c9bcac20ed532162384b12b3f65dca6d606efaa32a6d33)
(chkN 9 3 [3, 4, 3, 6] 19 0xa4642ef77970a28b6aef3610e1f261648af6ec170b10c64a9b6523227f26093b53bd963d970545c29336a9342208921498ecbc156dfbe778b733db6778988c0bf6a1d19732865e028580b6a872f7f813db1b5057a6f8276f32fd77932ef30f084773d60ab448acfb4bd6e2884edf6cc87fd239c0fbbc098387f12f2312f1987fd84e4c533bd2f07733b66785a8387f3bfec1177c5cdb906d33652607732224309d9197ed0944fb0ba12a14d91d2dfc0efd49b9d2f489612ccfeccf4584dcb3832470e9500ff2a452c07f8292d091c3a0e0efc7e0ebb72cb541729096431badfd4f0cf5ff53262119743978a41fed41bedf0c0543293f5a56e0bfd0fb424a813d3c15de29670ad52213f53c3773b9d309a25fa6d813f70f24d9ccbbea181d6195f265ccea4fb1533e558a84ed9443ab7320378794c489b32c3db04866ba3366e43bfcebb076f433260cedb680e3257491fea78b52749e191fe574dac05c34586d99c327177770461367f6c861f5ce9826324f2605eecdb09c9c1097b6121b7c7adc25b0d3ff6cca2c13e467d0c09f5c87da541209953300bb66424664312d2f219517a8673662ef9079215d5733cdb9dfd972deee0a646a46ba4bea59771ad376967c3bf992b2dcc7cd722ba19f2b9aed219f2dcc88ae8ed236181f3ea59dc0572393db08ca7b68c1903a5bb4560ca5bb4565fe5bd6e1))
(br 141
(chkN 8 4 [3, 2, 3, 6] 16 0x32520edb06da1b5339901c46ae9044854e98a21ff0c11d2db49b4c52d301c3f5a87f8228e50bfa1f35c27e0b81e8b3832420da2ad16be4070fe087f3bcd377f81eaee8c3bba096a13116190ca790f6fa6291483fc1d203fc11a6a5e5f452da33a8ceeef68ebd1218477d82ddc499be0a5548bba914d1c7824d36b75243db0ae3eac73a9170db57ca807bba1d193751177d31952da10cdf63c51950a29170576eac29c7cee1979a33a0aba8fb2bb6778335729dd16a571efa07ed215aa418eeea442213fc894d7fb1e071483f739f755de1ae4411237d2886e6aee1)
(br 91
(chkN 8 3 [3, 3, 3, 6] 15 0x5dcea67b1f36fdf3c5673d6c9b7bc97cf14176987db9238b994e4ded3cb8c3fb09d77ce87bd4b67b8a5ddcf2d9ecbd2919d27384d174ceff7269cb6a08fdfeef015a68e6f1ea569c751dfea379ed2c132dff741372ca0f54176dffec5bffda9c97eaeff06749cb4c5c32ca720ecf443cadc4c154b7921916f2b67bd6415364b5d3ecce280a268ff4521a9ec3d31e42677e17e8e50cd15369369b0dcf69a619e89ec2e92e3f51ed8b0409fc155d7455a405f1ddd71f4505e8a9786520ad58ab94cdac37d59a6e9623f6195522aefac329173d42fe5baae09fbbd57ebb0d771cd26d7b08c772ae9b88c14a47d3ba5f6e1)
(br 101
(chkN 9 4 [2, 2, 3, 6] 15 0xc86cfb2f1977db5025f42fb586b5dca7aa88e7827d2a7aad905b4bbd695abb1497ceadd057efa132ff684e1bad0ee6bfed36ab6d74c1d65fbb85bc11f7d4a9b47d5d31ed70851757d13e07eb55b8cbc15d185ea85041bf68575d2a18f165eb620bab6edcbd7d83adbbb4e4a6b5134585d125161756e84bfb627cb9f7ba19e56ac26fa0e44d08aedb85f5b990dd97dda5d7d098fba60ee1025745f08ff8dfd64aa156b0edd48ba5b91f6bf73e9b829d435fc4f6ce57afa36e64fafd5dd4b6d5c3ea2a686bff6be828b85dd6e0765ccd12890c5bbe8438bda961dc1deee19abc5026fba625fd0c676e29b9751b7b7f65099142669b961497d118922632faffb732ba1af5fc67a4b6d840b94a3b7322289b6e86331f665cb6f5c827d8490d560b2f90556b7f1576ffda7b14774eb577d185d40e431f7b7ae20a3e433911f7d5b85de8baad445bb94e09bbdaa4cb96e2331fb70988397454304b9ee7c2fe1375df455f2eed52ba137c7d10cf2aebaaefa2ea1945054b6f9)
(chkN 9 5 [3, 3, 3, 6] 18 0x3d4ba47de4f563ef637bae45411679f2e39f462eedce425e935a28bbb7395b8ba8201f6ea367c03d1b6e4ffadc1dfd346dbb5ed915d7ae53f1a69fadd2f8b2da4be841cd28a9a358d85be949453af5eae0eb8ddac0fcf3ae36b941a2d5736e7555cced8db6b59f26984de4671e19dd7d12433e54176cefe53f5b991cba8ba130d2c85cd7e465c4eab32f235b68e6f427579d0f533b6756e8f56d2ff85a8356e7d193d509d76c3ee98ce3c0ddd930a9165b8b76dd23aee83833a5ba361659f4a2c153444b1cf4b1debab701d3a03be8cba8ba560ee5d1776fd7077ebd5c1953793af577d1cf263ac116a641c3266a416ef7fd732f22c86a96d18fed96e36d4ddc46149939076e8a7f67688e7ba92dafc6d5d1cf4b0db95e7baade64137d390074b12e8a4cba641909f5df6ae1d50fa5a8cba39a21a24c0e64936d26f1f41538e65ca2a325adcea1539ec7db34c671f26dd0bbd74e896ab991d7437d0ca9e70964366f5d6a3f6d5f4fb5984dcbc9483b58ebddc434dc77368834efa96a22dd442e75323ae640ef7c2fe467b483bd182a5ef08e557793c8e6ae339d073f1d2cba867218e5576934320c57499cad82fbaebaa21a04bed5c2ea8952df98a124eb37053ea1833f376dc54150d46a21a419cd5c51be90d47ce10342df494e0c463320e4cdb88db49d691048655a4dab70ac59f70a9ed))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup19 : ClosedState 218 (0x2000000000000000000008001000800000000000000000000000000, 0x20a0002fff000000000000000000000000000) :=
(br 141
(br 89
(chkN 9 4 [4, 5, 3, 6] 20 0x426f61817eda58df065cdfb7ce1706febd5ab0a8ec1d9b8b1ac4f7ebccccd23ef499f4f150e3472a2bfed9ac5e76a98db321311877f6dc6c74b02bef1bf6cd6c75daaa10554fe33be8f561ce5508762d9c411d00a65d55a195dcb825fdb57c6466a40ea921a8dd47790d77ae5111c1d5a977c3db26e2d48ba86ab5b819a9eb864bb976d35fd6a52eb98f55a8f6dda4696a0a539775c772eabf3a0a7284cc8150c08d1d4a8adcb2da14e59dab83a17f01ceadb5976bcfae33949b557577df20eaee6d668f30746ed0bb8e8cd86a41431bbd1c68f3467dad04cf252797d57c3341fce1aaca3337505f518fb53a7fdcecebbc403f471bc6fddc4b530ef8aa9e9636cc8e94c4fd597702feee2a27c36eee6476ac3ceefd733b78bbd1974a4293359b7f10531fe072a0aeff1bc2b4e6b0a49f190cd10a4bfea2b743cda519dcb815fb35b3e7f0661d52290a519b946ea516bf36be977afe43419d5f2a15c136779bb817e65e4668bdd1774681f52196bfd6cdc08d2d9c1953568b793b854528b1984d9dc5e5f40df45a93ef91492ce3ab458cd9c5c06ad55be46d898cd9e8c2af6cc8cc6bf1f55f2ba7a2ab2aec0a524e1343fc83a339f4a56ffb8b258a4761759d2ccc19677912f489ff9411f947ab2243c770444dd43ae23371dc4d2c12eb4773d790eba48d58db3233c19f37b6648623ab19b4c678cfd38b52068134b878334b6d297d3ae059d3e86eed9926e2cbb99a936cfbf24e8989636be949986d17b)
(br 84
(chkN 9 3 [3, 3, 3, 6] 17 0xefade30d076d062433aafdb1f8c12e898d86e2a41f7974b73b3875c5867a3ed9d9488410ddb7b325599c0ccddae673ef8b59c457fedb73ebdfaa1f6af8cf159ca18f1f9af8857f8b5c6f3898d9c7da8f88b67a0fb62d83f9ed8e03b38bba98d1dff6a1bd9c331b960f90ba73acb0d1a6556a3c46f0c8d7c59c7999295b047f253b6d2d3823614bb7ecb344e33d1f6b6ab2c9df1024af96efd5ddc7c4f33a18f89e8fb52fa04fc47b65c6863eec92de6676c024378fd9c5f4e34f147c949e853c46dac13cef895e89f2999a65b0c71a1ee6ed41c59a2c3f21de7555d74d28329ed0cbd97799d56b44ffb0e378865c47d0fe26d48cf51c6b4cceafc7db58218cd70396e89551bc4d229cb04888dc7338290733fbf6c0759ca290df2b544371d33d8b)
(chkN 9 4 [3, 4, 3, 6] 16 0x1907a6b2a05ea4d7f62620b8fdd3c09949ebecfb22f239caf1ab04b3d13798787aab797b0ba3a09d904d1c52f213a263148a465d7675a9ee0887c0e264d711444de5b4e34332f046264f76c36b9c264704c8e3bc4c603f89c12cad8d87a71a219fed74592a3b1bc67555d1d0f50936f716053da295b849b6c784e5d9cf41df6752b502ece7a1b2d48c1710e3f65b2216f4ad76cd21371c7c5e982628f922cf4445b1bb23785113e23d291bc741ea1f65d9d083d5b65decf20c9143f44a4520e178d7c3032244c860772e6ba921f7b793d015476407f0aa363e520ff238e964cc2bf7ea9c3e39461acf105cf544cb96dc62f4c07548f4444c6452131b0c86c26f60f61ab784ea43b91130b33a25b637940522a329d328c69bdb0c554aac52bb1651999e6225dfb7cc18d11794caf6f2291a516a422f66d8d865a597cd1096d61755dda0966486d6cb567b34c58d6667a3582346c87aaf9ec51831d0f50c6b39b60b9442f4fc1aab89a2c8635998cb4f0cfa6ada634d0c58cd48a46c0d6cf3755651736d4f96b8f27a5223b5dafe0f4fb3359f2d6d35b0a59c10c6b2ea433fd91ab04c6c3391298b1486c7a21c5e988ddb3be120cea41cf67a1b04f91fffe6727f16a8d4fe248e583b7)))
(br 153
(br 97
(chkN 9 3 [3, 3, 3, 6] 17 0x22c1cef0a91caf917642ba9ffa88bd24759073d1e68fc0e39471d168298d8bb38e3483bc88e03c1593e8e837e5e39072da255a88aa2cef8a0cfc7e61895f20ebca92cec87daa49435dc73c5fd241110af973e287d832d13a55367d5922ddc762fb4a3553bce52514290afaa0e554fffd7743e83c93d146f20eb2a7ef329fc9853e24aed9f6e477c50568e4f685be4cfbba8a8229fcd274fa26616fb33316f330cce45ffb086af9caac5bc9450abefcbe9171c322de57ee998ad4df2c5ac3cdcc69ad144533390e4a65f041f6ae5e17f1c2efb71b46af0731b56229512706af6ca79f5b6ab63b5dbc15fc582a33ccd6e48a7d51d5f3f0c2bd8f83867da19d1067442bb1f16f6d52ade69305d53db64af91f48ef47e8d0ad123fc792234c9662f0cb2c3d31b)
(br 101
(chkN 7 3 [3, 3, 3, 5] 13 0xad11b587db96b33027926467568b0db59938bd4f082fbba7bf14e4cc0bfc55bce5a7164588317142b6a1f4cdada7cf055dffb66ddaca31a8a4bd1497b59cabc3eb59cf3ead48dbc69de1cabc33e7a2e2917a64472327d016a3e66496a867a0dd131ae5488bd8731a09fdd430c9de979c91a73a60b76ed548234ceeb9223cccc91b)
(chkN 9 4 [3, 3, 3, 7] 17 0x5519a4ce4731fc0b5661f19a9f8af17ef98f0cdc8a73359db0ad5690aa3f908764e472923266391bed292b3e42d0e4cc5a0e46fbd4f3c3be2bfbd2619ad42ba4cb4f5e59c670672779725a3cb94711b66664432520c94d4acbcd516ab287a614db666d307fa2dc8a48fa46c8b33c521bd3238825aad1ebbfcce2344f6b9093a715c6b9ef7ed83d1979824d49c914fb379d57b3d445e4f25a2e8572d038c7f9e6731eea33fa92fc122c6112ac3322f21aff38fd26a6089fd26f7bbfcb5ec6317715d89ca2c63a3fab82075231e2c4e45b9116c68618e2ce4c8a556f6442dec4f6a422d5f6322660f704e323560aa9330d11fc5f98d05a22e41563e445b9e7b22f267db14198b198b333d3c97ade678b1381557a4e28744df18aa3d59545bddf8a7266a48fc2e0afbe1f1145a647a8d4d11f9505f927da2d9ce60f912c6625ad5cac85ab249828be4458b3943e4582a79e1dd3a3d4364c4e16ddbc893ab47e87c2ef26416998b0f44577c2e65e4cc22c9a3f6bd5e6bccf042e4b73d554bd83a7d2939191effec523273ba92663efcd2617797b1b1665add69066ae292cf2f61ca38db4c521d791919f192d4ee960df832d36ef7160a6ef46a4fede63ecabce28fb2a728b54cc8d1126660fa669be4249ea343d4d33e788fe66ce1cf4d2d064ae9318ade5b9cc6a98a01c9a66229685a7a157d1c646aff2418efb6d2f9343e19075207e97b3d16b)))
(br 157
(br 129
(chkN 7 3 [2, 3, 4, 6] 15 0x6b1e5ac274438ddff33599e38d1c4c7911e349cd867834c84c9e26cb62eac1684df4ab6d9565a55913204c8c58f30693a4c5a726679889f7cfd879bbe0737d8f1e756d26d63cc74fcab0df637bf6997c31c5b29ac79edd5d688bd2bb98e6c55b1b3c38e5ff359699ef03cdebc71d59eac6d20ce9ad18cd6cf7e8e78b399bfb5213df606d68e377ce7fb38c8d485)
(chkN 9 4 [4, 3, 3, 6] 17 0xcacbc6824393d32223dfca476df9820e609e834448223e7d446e501fc8078d0d751b68b36ccc1a30c76d9439d3da03796342f69aa9cfaa90caa7d47bd487bc6d4fab2ea38d3d45e0874a9c76700fecadd69dac118facdcb76a8e4573ab38bd7ee56d8ca25563283d988716e40973a71a5a16a7a647df25226cc631a087fb50b5dee42d013f6c76a07c21d9a6c294d98fd506d4ef2d4b76e0c8bc51ddcc61959effb505a2f77eee5106ee10cb62c5ab1b9d319e07793d5c8074152432ccbbfa91ca190c7bd324372470cfa2430c897ee52d0432d8b09e9c6816d9f90da5a16f97d0666e18ccc12cc1c125a7b246525997e85bb6ecaa453e6ee1973c56ebf9ebaef2230f3285fcef21ebb8bc7267aef8e43e8d5cca0cf3d9efd07e292196a1e6532b3d0ff2168ee4634751e92c469f0e18cbf68f43969b74de1973e351fcb40d96b385e0bc2bd245e2ffb5fc1e925f45f0f17a650f8d2dc301faaabc0dccc3d1a492936e230bb0d06fd6d3790f12edb86c46b3cb50f9904df465dca1f39c4cf487d48391fc53b9098399733d77e719e36cf443252f219790fc2594b908f2756f3a40996e9fe673e84f30c1fb6ee71dfd897d2659e00e2696c789be3ab00e26f2ab7d8787345e4fa259ed3e16b))
(br 149
(br 151
(chkN 8 3 [2, 3, 3, 6] 14 0x155cf559cf067cfc7b1d57ef8ee8fe066bbf60ea30b4092dc7aad46ce3ede4cc29be8c9bd1fc32534d8382972a63216f967a21da87d704f8efba0efbb7a5eae85bc91ae926466f2a235dcbe91aad09f1df750c7e8277635454969467db1e5ab30a6e465e5f475d7412b35196a18fb5d76a8853c9fc696a907c307dd6aac4eea49f419eea484ecc32d36963cddab4913666cd7433f481357ba0cc691ba5afe77fdb4d482d4714d94ce8f1)
(br 169
(chkN 7 3 [3, 2, 3, 7] 14 0x16d5884552649f6826331b84131b7db09990c95a20ef892e9996496097a7261371b902d33cf565592c5bae85ccf083beebf3990380712263aee4266744f471b90a4edafebb23e0ff51239ce3b07f9c68ebb2d06424b544ceac49a38cc38dc96812e57472a473479c3bfcea7ac83fdf100ff6172bc635115dd7c7f9)
(br 127
(chkN 8 3 [3, 3, 3, 6] 14 0x5e1d238712adb71c504714b53416cbceb99c7f0cceb95688271b148a2f5797745496381353b7650abe82afa478613813ede191d77846f051324f865a1c93a1e13e15507a318fcf0665a71c54d055f58ea3c3038e3ab595788a55661e097185997e1d1866c49f1e0de3a19b20be287d7be5de206fe31688dbd16e96a68124e45e38fe4575c2f61e2f717231f8b8d77363749db60cee96a909ca217f19775bee799fb639f471e05a2f4bcaeee1c30cca56fab417adfc204f0e6c3d3973db6b7c73d7709cf532f228cea82f1dffe39378f3bf5bf2f552707fb0727aeb866270cc4eabf7ca46f2dc3023ab1384f8f177efc6fe7e1e117)
(chkN 9 4 [3, 3, 3, 6] 17 0x5ebbf67d6be1a885983d16185e087dfc31ce17fd83b936e16b1a199835f0cc812cc88cfa336b90f0c5f562e90c1752ccfdaccad4dc773eacdc877e652639cc8beaf08e473e898d6f8ff8ec1995dd7498f42639c3f7cab1e975fa2f1f6e791f12ff3c8ff5d1ff73f42c7c2beef5a36f2efb7be4b3ec3fffd70cf1f4424d876f04db6afab1cf33f71a0cd3f10f5c2ec18bfea7f1ff0e574c47fe5b1415ab0570c2a37fda8c97b615ed2afcc0ae1ed8cf47f3ae4e9333f7cc35dc66d219baee76795617bdf2bcfc22e99e18df4cf33138ab6c17faee676669199ca5986a79c8cc33599f4e497cff7c1984c5e8d0c84e8abc1d48fa72593914b153d5ee79cec30b7dcabdef8e30e8b51dcfcf130ddb782befbe9893999062389b0c644733a783bffa9b691319199f4c76eccc3048bac30ef387ff30cde59a3a2f3c3be5aa273fbf31dbc739dc64c4fbb639f870f0ee0ae75835d168ba2d7d14f8b44b27561dbc41f387fe930ffe07138a984c84689ff3f0d27ef8e7a7a4edea44c27047f0f755451dde7b799fd864137504e8826ba31390988ac2dd33ce472d0c8de0c5df32134196854e688e789ae8e873f60b708981f653e95f86034c9d48f85a24e7a22de5aa247dbaaf33062ef99f99066de132bf0c13bb0351a06eeb2813db73f0ddd4d5f1))))
(br 129
(br 73
(chkN 7 2 [2, 2, 2, 6] 15 0x22c8b2222d9fc1c558ecc8cc0e3ed4c5b1b3bdf0bca263015136dc6907ae0e6309f98d55225a3463c4c1cc644039b6898c6d75cc647d55e511db88adde12cc6a5c41391717287873c8b88eca82aa52c4c4beac44a40e00eaf2297178e00ecf594de3a8f9)
(chkN 9 4 [4, 3, 3, 7] 19 0x130ea138f567d510530c38958fcc62aca89cc31d49b9e6c8bbbc70898d8f548b02a6fc588b6bf6fec8bbbc755f7c560752157368ebb36cac2f0e76c2a4e0e43c5d8c39b87a5f38c789839130c2fe2a72ac3aa5813ab52db75cfb4426d175f88ab2218d5957e6a636a809a59171055d4ba73a0d862a7a8bc5bcdf4f520bbce71b193fcd8c39b4b23578eaf3df0deead7f0effb63c4e476da90af522be34c60df86ebc430c4ca8c32a5163054cd1619dd91fb05071659548bb5316879cb6c7dc5a5e73c41147ff697d5e38eb4e011138d538e6376956f7ca789f637888458f57d1aa1caad17f6bb1f626ab87855ddc570c75c4f1d454a5f3c15ff6c0722e304ad395538aeb5ec622c891f75cead792fb40df07ae55a091098edd7831fdc5aef1c70e42776db558ab2207aa22d8fec63a0a96bfb8ebc15b1ce556a433e2d5614c59dc8ba98e1441abc54298b19915d8d09d2adb8b0cffb3d4a91d2cab4191656a809fee2c1d5655d52209f153d16708d57bae55361d7525516b29b76fd879a9c3c7814d5fdb6cab5df307be77e75bc71f197d5873a5f86a7e207fb9bc725eeb9e60ad5abdef8559e8867a3da45aac5dedc7aa31eab3cf1d74823cfecabc78ae19571bef9df928865c6e4ba431da963255ba8e557479e2589ba226435782e89d595744178875eee32a7d58544d942ec9f99c6713a2c761394b0468bcab6d36ca260e01cdf258af1455e63b7fab2adcd55238aea882ac6e7526601d8f63c6956ac8dfb768568f90d))
(br 125
(chkN 9 4 [3, 3, 4, 6] 17 0x2e9bdba2d618fb36df66f1d23807cbe1b928d252f59aac2cd1c9e7c592f0cf492b5476720aabc776f331c8de6bbd5c439ca65d1a30f2da9cc599497b2b6c19e5b58b26d16e7df2bc1cca7203796eeabdcfabaa1982aafe20fe2d038078b39f7ced49443eccf28ca6f9e579b6727dacf9e57a4c580bc5f3cac153314b89c8bcca725783d53d0fa9b8b0ba24a8a566198ddb097f989f6d9556578c3598bbbc700e92558e231b60ff6bb4d86796a98e04e51785dcb048b0700fb6aaca5a77e4c739e3b3bc5797067948220f92dc7158cbcfeff3bed432e39683ee2f2838af9e31f2b4f98d2275c2ef5e35971906a5e39f2290cbcbfecfb8d2aeab9017aa73f6c76991f74f394b40bb91bc53a621e506ffb1c890551c17a8c785e0b5e0bbaef516c6b2e1fc105c8ba35b65af52be5e1c8ba5e67b6d95dfef851998d0a59fa422f0fedc91c46c5e50a66627aa0e0b9cb4c720d1179826db4ce42755a8e09bc53458cb4bc9c83f7f882e40e05f1c826907979df6a199c89eac7f0a6a3779646652fbaaca148ee9197a3d3e2361cfdb6c35e67f794332a0ca7bf666f329388de0af1335a82a6f9690d5833cbe6a816abdd7ab1f716db39e293791771639ab238e0aa922ec91c49a3333d508539556235772e2187dc489b672d306644572969d810cdf59d32ce508deba9d3165565332ab49906f8b23a9ee46d13f91b67)
(chkN 8 4 [2, 2, 3, 5] 14 0x130af908794e14b11a251736e4720324ecf2be648cf154da2d66217e8caee3af77f21f657c8cf8bdd395257814cbfcb084ca9c986ccb38be20eea429f91df0896e4f324af3ddb29e2719a2cfb0a8cbae668784c5a05fc2722712e1e44178b029f6f372c28be3cfca1b4c8549c4d995209acdc486324da9f4614f9553b703bcd99dd05ca2cdb6ca664833c4f9b91b)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup20 : ClosedState 218 (0x2000000000000000000210001000800000000000000000000000000, 0xa8002fff000000000000000000000000000) :=
(br 89
(chkN 8 3 [3, 4, 2, 5] 16 0x7db3c4f594b3ec0bccff6bb3da1e97940703e3d4bf83f01f6238be866890e355dad6b065adc6b30fb0f64179ad67ed1c7da5a9c0e6723f394e2ed683f0f7f0f78d5ff677b581cf7aa2b61cab5653b1e875118f1bbe89be5aee9c50f3c51ccf53b28dbd7c2e63e9c3de702ea7873395e99b6073c91fe7ace97461b6a429dd0187a335acc967663c29bbbcd192cbba8d37fb1774761d584632fa30cc8a5e5fb77a236fc9c7fa8307a83e6ee56995df3)
(br 84
(chkN 9 3 [3, 5, 3, 6] 18 0x523177e0bfec5236149901aa4c78866747186f8810a61cf429877d06d0dadaf0718699fa7ad9c6621778c6cfa38c4fdf10fb0db2a7431f74f38ae8a76e7dbe99aa090e22f2d9ad4b2fedef86cec43acfd9886c65c3f7bfa1e9625bed64637d070c62577f3021adb1b8fd863fb7daa0f41cb6e214f1621b0d73d15fe2fad7e447fdffaac0cbbec65b89d1cf296236b41ce2590bc081f469d827ce8c16dc61c67e9ca74355235c4ed48bbabeaff7be9d3e8a489ef94a1869f67d4190db452aaa7513d0bbc1779778d1efe4e5ddb45aa9c78771bc4f614fd0c6fc17698c09c4835a1a1cf7752299b8a674f68f4c1c6c72ff13cb8e7418f354811e4c7c50f3d013fc6a58de4d39d14b682408b3e4f41b792377052c69d120effbd3dba194643bd177a75559049d853a7463ec4f97d037dcfb1a9111c5afc8a546f33bfa2cd69495be4ce500bd4fdc3805ea5d6c6cb873d8a79c5257a60cc3853ef55e26d18d743dfd9c65777f30bbbefda1eca2b1b752f3eb14bcdee9c10f1aa2c67b52f20e26fc42444bb8cbe9d8254f39f7d1dfa9e297794fe7c786555e477f6718cd5b5c5)
(br 74
(chkN 8 4 [3, 3, 3, 7] 16 0x22e6e75d3b5eaaa40b73a7da22ac531f6b0fc9772346f3198b0e29f6f2b6a4521f7556fc99cf5ac6b1158fb44b2d95ad6cb3d04a8d65160810f4ce6ba281c1f76fa752670d81bcbce9f7558c35e8a096d2c2963a30b6f7c36c67608fcd914e2375a2d658f2f283732e6361a899f98c5146d75b3b72cbba2b2e09b68d6198c318225da862eea2a44583ed7d10ea4758b827068cf414c6e5d043b438ae291d3)
(br 69
(chkN 8 3 [3, 3, 3, 5] 14 0x9e2f3f69d56de2d8d8f4ce06ba35bc6636df91499d0f86712d721e0bc81071e52953eb61df614811971121f6a5061ccec71438eeea42423ddc88473a18a9e23104c19b8f3c6ba0f6aaa4bb15e40f997721808f2f6f7be1b52b66706cce441b820058cc47dddca7cb8aeb549c6128643a894910c6a4cebb174cfb2ee1714b8d689cad0d09ca4f43ac5f8b976774c04d3a931c53898db60e0a60bb587a663453b105c74db7e620ed86da1c171d32ee436322f981a3)
(chkN 9 5 [2, 3, 3, 6] 20 0x28d386c713be1c3643b5a911c36521f60a8c39121c2e535433949e89d52670275a37c68caa17f0ba1c06894131c785d12e332f3ae7c5b235206c5c18c1758733875cbd3910f475d07056aa4ce4e82fd4448975a99eefc68e5f10ec67183f6bf04e1f9c736ee67811fbbbe98cba76bd464baab1a38e277d8c716352cf807522979d3bce1996529d1171fd18c0d6b471ad61889758c63078715a93ccc679d1619743bfed3e35abba8bad38d37d18c8c471334feea9f6f331a8c4671134ea6853f7e69f21c19e2e31dbc74cfb557bdaf14d3a8d8d1c3cd4c39974e2b79c30bba9d31903bcd9f1e73a3cdf4a4487df3bbaecbe08b1a9ccbaa4d5182187221361f8cbe763298cf7a218d4be8faf7d0e0d119c69f8f063530ef3f63e9490eabc453cf56d71443939ec53c135a921dfac37d15a7a8241068f51f1a9971a8f75e1e864461c1ff7d19bc443963bfe1de35aa46512523ee1c37b62e43834877d10fc54853c6abab1843b1edaabcd1456f16b1061df6fbe4ca3b554386cf70c7b66b15b94f43d7df2b60a69fc40761f8eda9de6cc3f61e6d5df6cd6960f4f765dc58d06231f46bc8fd94c5155eef28aeaba04e3de6aff9d45df4cb75931bcd2e34d0d9f7e8122b4ee9817ad3183a77b62bcc609dbf321e2f104b6c8eca2965fd2e9e914cff6d181)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup21 : ClosedState 218 (0x2000000000000000000200009000800000000000000000000000000, 0xb8002fff000000000000000000000000000) :=
(br 142
(chkN 8 3 [2, 2, 3, 6] 15 0x9b7d8ab9c799d3e98c86b36b083aba9d31051a6735a97921c086b8779c2ea3db88a8efb88cfd8efc38e2ef3be0abbef74e3ca2cdacbece27679297ebbe63ca29d0f84b63bec753b9e2acdac22dde754f20bf584fa83778c3bbe3c5977bf50637d87c40dfedd48f50f4f7429fcc514e98f315a6235df1e077ce50d7e4798a296b8308a6b77fcddf77b47be86e20a69e1e29ad96699ad9c0f5addfee28b0ecb34c159f0958e336b247f14c6b30cfc52df1569b68f25436a9719b1cfb3ee3a7ba7d9a7c4669f770c9369b8b33bbabbf22de9acc190214cdb4f778c188adabb231863d297390a29ef4d66319b47a7b9b43db)
(br 151
(chkN 7 3 [2, 3, 2, 6] 12 0x25acc4bcb75e6064298e086427c51c59136e8ade6f2636707626790981713e28d76811e60d13f929dd31ed96411c96cf133c84c9c1a42c113eb12f3137e76f286d89b398dac1bc4877b6c35102b17ad36cef892f82fdbedd3)
(br 145
(chkN 8 3 [3, 3, 4, 6] 15 0x5af6a08a2c7147bed5176cd2229ac1068e7d3da0bf3d778a3a4696e9ac11eb38130e3ae4c27cf94653d56857f2e66c58234f3f6edc674503ddbdd05afbf6f77b46edae9e7f21174a90bb9ef9694521eea68070e8b9b64743c6f389b41f9c23957bf33dc5a42ad304daa709ef18fa28d44fddd4853b6437d0d5ef29321af918c0ee1fc7cc663f6ba41df498e5fc292d71f318bcef105c498ba1f4d3183fd2fe09ca17cf473c52efe4bb8987aa40c8bfbabbf1ed04c7d218be23e5c43d23de26f33a15fbb88cdaa70810cba299a22ef266dc27bca50cb5456104c1fc0803a4c255154c10dd2bce29ca7a5bc29d30e082efa9d2c3ce31f050c0213219db7fa1)
(br 157
(chkN 7 3 [2, 2, 3, 5] 14 0xf69260d65694575c049d96faf5beb34992c0c10d30d24c0c161a2b381c15510c5dfed8a096703f1ead99414563f13704de4b0562ed8aba358a083f912682a5e4f3da3cc541d21f7775251299d14be9050c933ddd1e6ce5ab)
(br 148
(chkN 8 3 [3, 2, 3, 6] 16 0x6e8dd67f49263a9b05321b71b260a24d1c4eee6dbec1441d22641ddf6e05199d39d8e22f3abd4e09c3950876b07612becc51618a460c4addda56645231774196e37e2977833a1be59c7a186b2aeb21c3c01cac518e159bef91b6ce3396f7504bbbc9b57a7d21e1653d3c9e419530e622b8a1ba8a6549a58a9d9ceb63eb5456190c8af219dbdd8d1b61379bbaf4fa4341e11a4c9df6eb6f2f1)
(chkN 9 3 [3, 3, 3, 6] 16 0x75538aab4d2cbd1032d6fb158a216bc69a6349d9a43f99f2e1db4e341bb4c51582038631adb83da65c1bf7769eb8af5dcebe38af91adcfa11d88decf840846e0b97674108377677be536a20f3e0272eced619c4e5db99aca10e9e5cd343c18d046bba9177db4bc27a69b4a28d3a66534ceb6e34bbe14552699762743cc2af33d3ba834cee35855e36c48ad9d8f1288aa0a9c6dddf08c3771dfa31a5bda68a53e1e224d2cf4342ef9767275a47d292b0a748cf3b8fc28a45298d76914a4ce43ce817c3ade65ccfb3ed8963b750554adc8a525704db0b3af1761677be0be38ac77c408c78a5b6bc8e2393677de631078a2da29ac7bbb4e26e9cad0723e10dd451277de74f94059b11facb7ce0594347c3d6d22a14fbbd6bb7de51167486321303b5c3863adf86d9098c28637c6537d60dfaf53828d795e61335eb7f5937ce4ece337ac9618957da6e28c33aa2e3a40493990984e0e8e13bba54d7961e517177f93f92c43d90cfc381fcdf6599b208ca5d68538514bb848cc126dba1b4a91f5ef33ce1f8b11accbc391ff12daffe7dbbff0993fde627fbcd6fd7fe7f0e7b3c4d61799cd703e3823abf8471dd12f7cfa12f0ddce7821344ad9eedf9))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup22 : ClosedState 218 (0x2000000000000000000200001000800000000000000000000000000, 0xb800afff000000000000000000000000000) :=
(br 142
(br 97
(chkN 8 3 [3, 3, 3, 7] 17 0xda17c2eaa8be6798e9177691705f7728fbd38416c2e955023768aacfad60cb6ed9447dbea8e9aadc6b36308fcaf382bf637ca465fda6f1e6b31f774e3ee9cac3152c77d95f85f0bffc4d75442eff6ab2afb54c73ec4fe08d79473ec6fa3ee1878a3b5854ac9748320dfaa50f14c6175fb14adc23ca2d9dd7d59abe34d50fa576c59a77de51db770a0cfd68b975ac6759693583fc058cc79df33eab43a6e5dc5689f7fa35e55f4fb417e9f5745be9ba70b14748a14d398cdddb69c1157e47687ca1369da65df7585f41774d8c6f0c67148289f140ef229c770ab3947618f8ad34f36038ef6c38d8e1c2e5b6beb)
(br 91
(chkN 8 3 [3, 3, 3, 7] 17 0x29338a2ce3dc758f99e27d6be452b228cdf3ade2a18e56346f4d81c7bd1177d7a8f6d511ffd8a8ce0e5663046fda963878a1668d533cb2676318eab362b1e7ec163f23456f20e633ec0f0f1774b28a7b08daa878aa4b613d30fbb7c6faa074380afbaad2679566ccfe70875b2e9d15486f85de6e9c2816ac31874abcf4eb626d6416eebd2cbdfefc8c36345017ccda1e5)
(br 85
(chkN 6 3 [2, 2, 3, 5] 11 0x14e9698ac21d975c396a592caefba631efdae3ca1f6aff39a475d6b3b651618de2df5b5854e74d8e829aeaf9)
(chkN 9 4 [3, 3, 4, 6] 22 0x2eb8e6cfbdd01cadce15bb7a7b1dd6cad315358efbbb7b3fbdf0141c1fa897ff63e1af2b4d042641699ac5fad2df8f0e086c7df338fbbbd68c54f4ed115fe11ae1ea9974511ab62fec71941c9be321b39445bff7b6e311635448bc6ce0fb16ee0e5b873296ced8c237f6288d8a5de0ee86b8a6157cfdeb1aca37617ca667ae22b5b0b4b288b85048bda7bbafae8630e1b9cafac85628ab6586152ec54397c41dd6904f081883d595515918f36b38f2ded659878a7e9acc60bd66eb0856297566af944abe16d98ccbda7b8ece88b77116efb70c3b7bbeeb488c6b638a609148d0c45358990704473ab736dd6c345185ad36611d4518959d177fb1535977358af5cc6f7d49d730dd752f7caf22ac914ace9868677274513364a243c32be191d295d375a42b685255f6b22a953b5adb785943dd140edb752ca2f69856fb7157e7c1432b243fb3dfcefdf65775f7c8a762872b508abd3d10dac70863cebdfe9c5705ec38f6cd35b1bd49ee9d55c641eec794a2d6d3e46cab86f618a8fba78253828ae14da90571e5be53f664c7b4d362a8614f148b44d71dbb54bae29436318f8a7bb6d947bb4b6d176e7d8fbb66763b486c299b31bef2ee8a34e0705aa26d4ea5656f05057ec16ae1f39635e877bf15e45543c5793221bcce81ad3a1bd8f713037f4ee7159a9fb86eb8a7c73f5875a1ab18d31e7b75f088d876b32e8a45c375d9665f6b1a907729635b1e4c71a10e2f69e70915eeba3ce95535d98ed5232050f7ce672b14d51ee6117c6bbd31c3c50dbb61376b77cbe81))))
(br 145
(br 127
(chkN 9 4 [4, 3, 4, 6] 18 0x65a7166de7b0b394274f6a1fcb7bbc7691caead1bd9c670be3defafb6383fdb0eb33d3ac9efdb1204d399cbba1f47b6f03f9bfd772d9dfa43d1f63ac4e5e9c3f8eba709adece5bddf976e16c1fd385bfbad0bb170af7c755d09d26b7ade5075172ddbf6c0852ce05f6edeca16ffdb34463ec6e7daec109a39e6abcb4f84eb083e66477fb4799909dd3dfec2b8f5be2964efc261237c6961474535328157d71db09d58dddb6537d4805a7ca61650530edda548cac3560a65674ff3ff36c2a4613c7875c3666be4702cd9d4f65a83fbe33c3e954daced93794dbc22e53b7413d21eca8df63e286fb384e8cc13ebbf02e5c3440224fadb795a4209a81235be70262e16e776cba1645f8a8e9035944ed2596ddd04db7b71b36d663485471e9c564750a23bde3f2acfa230513accab09b2f3a72de2dfdbe37d6f0df1d23f8b4ef7cce07e05a733cdff633a9c3bd5f65470efe96e8eb19647ad20a4aba977083d5)
(br 97
(chkN 7 3 [2, 2, 2, 5] 15 0x513ed3a17d45d50f152604a0aee2a138a1a60a2c9ed865153abb8284cc79449a38b593eb61e983bc55dd9b8549a63ec4d0ec70bdcf1452ef4d288d3dd523614ee866d4d3b26e8e88efb2eb1ea287177a752e78b541b56a0955d453942ef84c6a424a79ff826bb1452d28a1ce9aa50e5b822dd6c981)
(br 129
(chkN 8 3 [2, 3, 3, 6] 16 0x3be638773a4c1d58e1e89ae1b62bcf262bc21ef4c0afe46579da40abaf3dde4c1aa4d9da4f6872b47f0420b38afde3ecc90d861a8cbae136111d0fdf0eb781bc284d0ec3d705e44ed08d3871a70f447b1f61c56c347e6d9bd8f04263b11214d10ff6057df0fef7a18887642f78273e8be9d871ef87753243893e715a5fe092784c6a408442ad343512902b094a884cc86f190985d220533da0dea70ddc0642fbfda308899a23beb7d859aa5bfc3b6aca91cab3798f3be7aa0126faa837cabd827adf41537e74fb135227f1582aba294fe150c20f99f786a4dd017ec548eabe61344337ed4a7f32417d84c19fbb7dcf8f1e6eb15a91a7ad0c52eb3cc9c26640cc10fd8426437b87a7)
(chkN 9 3 [3, 3, 3, 7] 17 0x8a9c0b67afb0ea704733f7a43dfbacfb60df779da9085b7b221d210e9eea1853b0d4e9b48c8a54e7a1da9c3623b6cca1e08105ceba71f4ec69a143ca0afee837c499f36a13747548341d19a2eb81afa6a55f21f42191d3daa53997027481f11353aa12d4ced233824bb84be93fcb7dd19f4ed8e712699be69b75f728423d2de988d77319a7daef520f4efb5338ce7b85ba9053d14d1d236aee2a13e5be9db898b5339e8845aa129ca76e7ac3ca0f5bfff742ad2876cc8327d21c3a886dabea639c8dba54da09e919c2b9a37ee71be3be66eea4738d6d45755cd70cf682ff8d5490e1c5dc654ba84733450e135fc297565cb8d3121f5d61aa1d334d5f61a904b4b6c4c61a9ca21909182322961f68426b8db835ffe7668d2240b96f9f6c8256860a7af9c2bcd1310b4990d4643513ad3d1d4bb86fdd59acff81f05f6b827cd60a90230fefdf708193))))
(br 148
(br 129
(chkN 9 4 [4, 3, 5, 6] 19 0x34855d8c69aeb7835d70ac167358755157f3831e70d19eb4adc32e8ebd5cc58f841bd9c6777ca6c71ceaf5be6cc70ff052cc20a5d4683582cecfe0707f61958bbb15bc71ddc275a63a10ab6c26b7d1177368c78d5e17fc3543ee356f063fb8d5243670c352ce20e399d5e9615e6732132b0656f3799c7576a3426c4f715e864684fdfaa4415eabf3a90356f16f6b7d8999c77c2bef7da6c62d663dbccea6a8c657c4b7883f7c4bdb91c4b07e7147e37dbd771def0e34ffe9b53f6b789ec791c2afb4d938f725a6e1fce6163e1775f8eab8975a63eadcb8ba17f2583fbdf9fc20f5ede1d7bba9b7cebcdf3839c401e371df65ffd9fc1f8275aba67c9b35edcc773a38ad5f26103a34259900f87ef3fb1f00f051fd8f0546847a7f9d69f78e0276fad63b5807c326177fb8d3ebae0cfd9f68b18b7d26c6067331a517d6363a9099ee446bdd40bfef77f93fa4c32d6a487c42bf08d5867bead2bcb7c7f81fadf9fc57eeb583557fbc3af5befd0f65c1fcc38fad78bba3d5158d7f90718c9821b19b3efbc327d86b45d76138df6af7bfbb99e75e930835a28d62c72a1895054da4e0a97b)
(chkN 9 4 [3, 3, 3, 6] 17 0x4d2d9e4cc67a4982f4999cc67b971e4f4a56cf706b83b11eeb28208c4b38cef6263100f77313d0876e0a90b267627a16faccb8e90a9630b5517b9e85dc4c46627a0e2748d6c2dcc4f5b7c86432634733c261ee8d47f25149d522042ce7b26860985b89a0d91268eb23a31ebe3a423a4cc9f667f906b91c3aa58c7d98ccbc9e9e4318be6364931de22cfdbdea837c4849adcc77709521f726a4f6645229bbb6852c6633a1df670cb18411b8955f2fa07acf26861f7c9487a63674696ac5578ed94f31957886c47042fa7a3798cc64d48cb838c3e3e2165f5af772df96bdd1bb04f70e38d6318c24277711b4a90f7230909d87a1c49a7c9a54c993ad2c63afe5a51add3cb1ddcf47912137d235773e848a4248dbbc998c1ee27e4a7491027642449835f1f3fe44ee8c42653a788c3933191a850c4ffa894e7ac314e7ae3a4339eb8ab77429c1cb2b67bb733942bf1bcc5b664fa5dcbbb4b6d942abb94f95a4d79feae150cf77438e83a27dedd6c549d736ddffe346ad7f39dae14ddc527700dabb3b5cf715767ad4b2eed229cb4eaa1ae233213627a14a0b8d1cd39488c42618ddcbbc69aea4148eb187e20aa5986b223691888cbfce31304655a7ed1c62d223177dd9d09f2dcf482837d18f1db1f7642ef191813b21d61dddac5ddc626db9f4e323aa08d38b33ba50f5e93b7704f890cfb97ce1))
(br 151
(chkN 8 5 [2, 2, 2, 7] 16 0xe35a8d08c1137c637ece2efc4b68229d2db8a43ba9eeed99e2938f76a8e333a3b58028601473384d8b89439778a34c6096659e884e6799d6c877be716d0f75905132cb68badf29c0778ce84c285cc64e25cde50084b030544c62081320969188c6049d94da1346f1067ce8cfbe1ddb44fba1eeeb817133beed8ce08e5db35a63e2378098bd97ba8d5010e4f5a1347127d51e23792cc7c36bf2d3)
(br 127
(br 157
(chkN 8 3 [3, 3, 3, 6] 15 0x258c7d8bec26548733d4f1a4d92c270f1af2adfff04f3f854c8161e67f138c80366262596e1e8e097858b1c16e9c9c97f6cfa429d9f6f8834ee727309e64e9bfb39c13ce8cd393fbdeb653bccf3b7def870550d2c53b6f0419f3718f70a9ca1963c1be5536a43cedffb7d0ab1e242dfa7cb0f141f5df951ee11d0ccff7a413fda6e29171ce336824a4c8a50c1be55f50fcbba29419f4932331f321ee05150f891054852afec7f0b6e0af98126c0cf9fd87e93187ecaeeddc2a00fef3e4d056efbada3ed0e55260aa3fd7d159c682465dbb44c8f41962a461ad07d25698ac91b44b2f72581a8193259eaded86f32b1f1bcad23c25b08c261949c2a188753957d7b832ad95a7499ea2d5)
(br 154
(chkN 9 3 [3, 3, 4, 7] 20 0x312b773b448c2a646612bfb29adba32fd88f2e6130e3e43b5f5c56f3984afe3cfef74d6ce63fd70d374037ed4ddd06a23095fd49168f5cdd75f3fdbf0837751cb90586a21bef83b95fd8fe135b28562815fb0d65dd273233baef7c62bbbf4b61394b277e6283193f456ef0425f993fddff4dd94c37646034494e3ce896677da4c5443cebbbcebddff428b5feadf9b8a6ee744cbb9772efc6376884b099fb4e97714a09914cee39158429c265a49baee748c456b611a51d773a26b731f2cdf653ba8d1674ad51ac22614ceb9f19274641f10fbb042794271ac4ca453971c09dd5dd377e89badfa93204c5695dcd2bbf3f2f9af1363c465f74d60eb1f3a21f2f1188fb672be711d32eb1166f8c46a451b252b63126ee7c6b3bce8314ff675265f752c187ba4ba28332fd715d6d1d4b74be4163c2f3a0d20990260a6e326d4b063c4492c1525ceb8c15b08fc42e631bc6f9052cfd79f581a131d61d9985c57409865120ce96fd685bdbeb7c1aac502a46f71e73a7ba5fc9b0408a4b7cb7ce85d540b6f94b7e5119fcfadfcda1545618bffbe419b7095dd49b59f746216ffa2633bae230d0cb6e13eca42912b7fbac26de2fa5dcc3d76904785fad2e2b7046b737c1ddfba446c320b1027374173e3bddd2c62bb88d6c73ffa6ea91decc0962f970fe2db5d134bf54577047841dc574cb84f84f8dd5ff7598adfd2f8100e515faa16f6ed61c6095fe7cdffdd1203fcdffc0817e4785449a30f3d536ed61555f12b359dd7d3d)
(br 160
(chkN 8 3 [3, 3, 3, 6] 14 0x1f60a4b1f6b37bb8caa6c0affd954da38de7d84d2f48a3d6039e8b66302e2d214c1dd6e307f8de47c219e6e12c1f0b880e1b5905f61668ff7a58e3efac71fda1f0ceb4b6bdd0a8132aeb9d4d855364bfb0c4a9af1e04d0696fa1c626d70f14099acb68e8b547385cabb433ba1de548977369eff6e31c55f04df64b0297c4b0b84f6e13bec97ba2413049ac578c9fe7792c24f6ec2542bf6f70578df7bb0e71bacc64725ade5)
(br 88
(chkN 7 3 [2, 2, 2, 6] 11 0x24facabec020dfeb7dbdde7943ae16b047ebc275e5dd054df09acd50d7f636f5bce28fb2a4b03bac069be1316feb11c204defb7ca1841c4c65947502d61f65453d794a243296bdd0577586a9e62a15fb5daaacc567)
(chkN 9 4 [3, 3, 3, 6] 21 0x2d9f616c87f74e071184d1c04d9fb53b59f62cdf68f4e1533d4e0f8410c671f4716c5b7180ff8aae2ff799938a184d1c7d8119c326cdf4e2d8df6f38a6ce308624082fdd5b14fbad7d635fc71f280af99b69fed8f3598f7d83c500aa1fda6f4bad1c19fb7596c05fb02ada6c08fb5387286537179c3d359ba5b0561056cb5a2fd9df8d646c71c50d6a3229cdf1bc74155b05e7ca177ec16eea82d890b8288f288efd3bf11f5b1d6456e108fd6f34ffe4537c0abb79dbf2aa2868c6ad27fb08e082ba42b14d6c438fde945c70b7e3a27fb75aa8e39357f897faf1bdce4e8eb7c56fd88dd87df9a913853c6b56fc6f3ef1f772990c4a92cb60a535d9ce17052dfa594e5027a7ca77ec7eb0249c27f27e75bf09cba12b7f6453d614e14b1c67be535e1fda19efeb2b7e798cbe76ffecfb4dbcf8c79a59f797ac29c33ad6defcb22e29c78d36428a6288265749c590a528ac32296ff2a5a1b68616245064a71f1feb7a4d2d57ed9412e9d1fac22fda58388b8fbb16ffb12c1dac4d9c7b96fc65c7ac1e9507107cfec6230a589fec469911adaef4827153243298b7e6487d61300e27f6d638a3826fbc2dd2d9aea813fb1492de7d6530f333f777145b4dcba526dc274420edd0c65a51448efeeb7193fc27d76eb37fcc612371697eaf42b771adf635ae96f8cea31fe23d61b496fbce2892704ffd82735646b15431149ccf9d0a6344e0943eb1f665b77461eb2584b1313ce813b789c43027a0921f17be587)))))
(chkN 9 6 [3, 3, 3, 6] 18 0x3d136da5572de156967c731c2077ab9883b2fa7463b38deb7c31a3bea7ed0a98a9da608d65b82413370567096cef7cdb35c3839d65267821fa96a798b5c67298206e96f7d30d75233a1c87ca0e32a969c18d1ad942a3dd1fdcfe51f4c74c316bb5b396f07e879969c29d3970716b0e6783b702bd5d2c668ee572ef1aa4abc385dcd52eb4236384f43de1c54071045f0e7be56990e14fd6af29471de5395570911df0afc377538de63ade579109be14b1df5dd1a2aa787113d0d148dbb795e675982e929d5702faf67512be3411eeea70f10523719310506a851aadcb9e87d29213ab383d6bc3853cdd2cfb5b84523df33e9b497797df82bb66de5e7cd29b045282ade2044b0c7a3993eb4c10dd4fa960456a59e8ea470825e9b08112d8434d323044b0bbf3e060b0ed9b60ef653a8815fbaae72594f5553dbd482ec7e1afec55b6a4536f36c45c436a9571c29fb38d5e71c74c4e8792e9d5e0add696a75511fe97f612cd58630d2f1e1ab0fec2aa1a5f681716711af7d681dfedd75ac2cfec7d2cb7b3fb59b6fbc718fab4a70c3569c1025ac771a3e94e10231c77844b07222b43f36dad8ed3149f5a605641da5910d8706a059775cb7d0ec7bea8bdc5))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup23 : ClosedState 218 (0x2000000000000000000800001000800000000000000000000000000, 0x2a8002fff000000000000000000000000000) :=
(br 145
(br 85
(chkN 8 4 [2, 3, 3, 5] 20 0x53f12f7baea60a36e9272a60a3ff09badf9ecca31acf751823422ea21dfd6a3a7f9c695df3a8ca79a1dffa366f38ae75b3508efa38e2d6898e855b77067ac2609ddca30987d47c72a09e9c90495f2b50ca5e4afc5715a04c9d672437992b7260a84c14c86de488cc9f56459a311a1949b7771ce99da7ba8c4e4c36e4953935f96d025aed7c19e71cd9951cdd873167399e7257c83ddad443dfad474ff38541532cfb090da724c719cd02726ee69a4adc9de9cf390b54377c3e06ad8e7430985f0201fb9028401e7526d8ad18db9221f9255766d85f03e431f9225ba6609ce9355225dcf75698f0409e3c91ca4adaac2dd8f240344c939826bf38628b5892d78e31e4ab7caa83892b2b616fed6615920be1375840177f3d5a333)
(br 101
(chkN 9 3 [3, 3, 3, 8] 17 0x1dfed9effb5bd9eeb3ec76b78133b6db3dd6548326157fb759549f3c45b3e1c3bfeb23fc798f43cc7fd9549d382bf67bf0f7604c64e7beba8a2461184c65f6ae31edb36898682f8861b898c8122c26447bfb6bb35a9046133df09f681af7e0c5046fa8a0360fbf8421e471432ecf97f82044fe8fe19f7e4f93ac46db36fdf3ae9e29d309c9f398f0be67a8a4d0ef7ade6b05527acbbbdf3bf53eef9e3b1c8279fc644902abfbe4973d57931f51fc32fb717dff214fb7152602a79c53b9c87e526f70fc1affdc53293229148b7a21a4fb484a9746dc5a7e714c36e8e139f30441c21f79a56285507cb7f81451f9f6df6ab29856ee2876bec56bbb865e0f9498218a93eba085bf90d7d04c65261907f85ff20648bc4300b35ce84e78af26981a52e7018b0409c5010a99925dc15bbb5f73c57902686f71154813430d25fc0c11e4644ce527243fc61d300c93dc7d610645f0981087da72021a04e5fc89052fe17d4c54fe794924ccaae2253447d9579abc701ae47502db49511f43df7d4bf99020d18e2fa1a896feed7aa89c9125fc322f9f7454c55b)
(br 93
(chkN 9 4 [3, 4, 3, 7] 18 0xf62bb9c26930d904267b6197c14daede0fe03b6ce4879e04e5fdea09c90fffc51271d462a2389b9fc8bbf2f62156c9f5c29fcbf468a51f5c121bfebba5e58415fb8a2675c5ddceb7a3abab9460bf1b7da4c37f6182518a7f15cf590390adc7945a322fda4f6c4583e639e37c575eb8e78a66e922b5947bac3576d056291436c533d70ebb699418cb95c8cebe388aa32a835d88d8f04418b1bf2450238a55761bf21a14667ae1186aef26519991411e295f2935dc4e74198a9325c84ea6bf368a32a4b9d44c34e703bd9ccf3c5ab9145ff0aaf461e783eb86d26821ee0bae9336bf5775e86f97d0c2ad33ce2b507cfe406e92daef26071ac6c7945322dc19534ccc3d41b179d2fecd39fc9156db403fa6c22b83f99c0d3c92e0d03f3ff8a09fddbcd6c1523cb96985bd2ceb51ceefce7b7f04e5fc17c99ce6f1ce4ffbfc79e7ed8a154ffea91)
(chkN 9 5 [3, 4, 4, 6] 18 0xe77783ff3e19fe878f3907d23fcf5ba93cfc8b7798114ee9a86a73c2444a8b713f7a990b7357adde3e33b9e31e263391f9e55761b4a8bce78c7f3caaec130d047e7955df98236f1e47063ceca89a9e86bb10d0426fa51a7406c17df3ce0ed77ce25fe099d0910861f43609cbde5464fb1d99d548c7e0a8eebb32159d0579e8677e077a7e73dafaed0cbbf3d707d432a1b0455ca9d7433e8084de79c3bb9e53c679cdfe25fe0a12ef548e38e7d0c24e4c74184825cd5c1d71cb5bba1868644347f9713ff3a04435bf558ce7f119311c77d1feec5df9f262b877d0ccf91f9cbad7da0a7a384f9e73868837d4ddb629cf424de49cf73d199d547904d25a7ae01eda3170faa3e72294e4c73c9a2dd8ccc7c1dac5dd24c9c85407cb739eeaf3eb808558fa9820af3c77fb5e7ce1de65ce1d4ca0fae55fb489ce1b50c1e8c21f5d57209c8688a6486da3a9122a0bb4d6a403f83cf20d388f77693589c9e3800a18894c1c77bc25ea8d84838e7b452f7b45ef5d07c8f3daa3359ec08d3935186117faeed55c2b57e4eb53bca8d144c133c9e79d04a9e6ecf2360466fa39f9336acd4602616395773e6d6955f69efc926020af6f9126f255f4c7bca6c8e3626339d3ae1ab09d7179363e7b30c522f7))))
(br 149
(chkN 9 3 [3, 3, 4, 6] 19 0x22c2ea1f1884c893060e199316f2bdcfe7027753a426576935263e2b9cf47f03f5fc9768fe36e2d83238380ebbda1ca4cda653a330e45e8a1ff8ad67458fe75cb406adc982f1faaf5dc543e33a1e5a930b4af5b9d24c24d6cae5a87d15f7c80ef2937b02dad63f905f2616838f25a939d24c65e5f46c930679cab9336bae6dddc533819dbe949aee0e0b62a0d26b6a6883be048e6433e8e4bb6ea4131b71548ce3902530e75cebb3fec9a8c75abc00f99abf5e29148a57a3ff5c17c9c951875f8ddb15460fe42882fc06eeaf7bf2cf4947f50f937bc221f9ce7072d821ff6af5bf217a8cce490e66ed7790bd8ea3c27a05a65c85a8656bd8178d82d1b7d21c994815c379e2aebb9fc5dd4ff5d1ffad8a63e52935696c852409140be49d79e28b38e7ebf150f82f519681f1c3b79e8763a6e2b09158e2f0ffc80d7122693a363b3bdf28c2ff2070abe9a2e8ca56cf70c9345011ce87933d14c3d131af808d8e71b8ba30b586938a86f7)
(br 153
(chkN 8 3 [3, 3, 3, 7] 14 0x1aa5fc836c5f93394968cb9ccea0c67c711f7beef01073e3f96723da0f59c41e319c880c51cfa69373e8c20c0f8115e7799eb5469326f64156809cf220bf3dd1c592605f023d00f9ed1bdb9e225266014102464090eb44983f46e78de18331b3da4c6221e39f46710f9f36f6b1f106cdecdd1f64b48938796bb7dfe7bd0409ef9017d2c7c7be5a645ee07abbdcbd8680d8683eb552199136d94ad1b6931d940d1b07ae6083e3f74bdf8e54c148eca3ef9e661cf3ca76d9c392305f94ebc71b6da3727c887fd846cb3a7d045f1fab0d9c5bfbf4cf174f22f9e569891ff92bdcfdb5229ef28bf50e70f9e462d1)
(br 157
(chkN 8 4 [3, 3, 2, 6] 12 0x1847d3982a38e0e4b505871e4841c77376066574c65b6ab2b1c8cace03f17e1a205fea67e1b608b71cbb9ec9f2069045a190ff97208c8b4face2cc35d71680d822d49bec92099749179363349b39ed18432a1710c5506172cc6f481bb30cfb32a6d924eed815d79df8ceccb3c7907778408e9135582b950d0f9b24a74da431e4a90cb4829d218101be54dacc4c663626f0c2b05767b46f7)
(br 161
(chkN 8 5 [4, 4, 3, 7] 15 0x827d21873cf56ade3973f0f91573b867ccfdcf95fcdee78d3075b0455d5bc6cd2d52296167f1a60f3c67ddc88730f1ca74faaf0cfc669ab38da46d6983166dc4c0fdcf19d3ff2bd8951cf5675ea85f77521d6afab20f3d9fccfeb78cfd079e7ac3997ab89882af67f73e2c8d1009ce905cb39065a10e2ce426f2463fed04c83af5504d5665417293e797aed20969050f73e457f0982d414ffe7227cf07f22fca9c710ff6177fb578ad581bfd95fcad5d130a9fa9b898caaf6c5df6e7d2b4cf062c14c8f9d94135dd491613c244393ed9e52535dc51058fb933f55f9c61c7c5e07f9879cabe3cf519939fc13413b072466bece49e93720a90e5f6491c0fe3f90e7a3e16d81f45338bd7264c28665491ba3c3)
(br 129
(br 77
(chkN 7 3 [3, 3, 3, 6] 15 0xc717fcaa18ca9f98e19e78b61a4c2af780cedbbede9b67f23f2b8bffce23f2b9cab5362ef5a1a33a3f04026eae79d9571aecbb47f4df39368fe834fd729c1d9dfc19c95732cef7f0ce3619caec6fff04e7f9f1fc90697f1c75731725d3ec5dca666ad4f2188476e713157321387f3c1daeb5ee7f27db9cc79b5daac591)
(br 93
(chkN 9 4 [2, 3, 3, 7] 17 0x55dbab7e82aff0cff6bb6db6855db7ae390dc26da1ebb830672bb629ede8e0ebbbede561e7184aef362e8e735410d8302fca57a8eee74c2830ef2bf0d5c47f83390d7d0e7ed16bb0655f560db0fd61576772695dc4c578ad5fd9e426ab29e2e6c5de9ecb77c659718dbb0f9ff61f7a4cb921c71d599fefc8647df1b383bddf9d544c15e721f8e2d6e191ce1b56418b39dd0cf162bc71c1f3e53ab5ceeff57f83f73f1cabf9edd6d0d42f07e578658952aceb99d5a17f3baaddf6d48da15e4fcf5179d7673231e65f413f5781dca93f3bf9d542f1b4659c22f9fed542beb1fa90ad82ceeff0bc33f9967f543887bbd0f87c96861e7f73c6f14d59ebe517f61c9987a6c7ab9e0ef775219dc94c1a6fecfbbb04d1fcf336730fe714b9e14abce6ac679dee730c5e261d6acde15fea2bfbfd8677c5c3839dc84d5e09ddfd6a91)
(br 101
(chkN 8 4 [2, 3, 4, 6] 16 0x65c0cf3d1f03e4b8fb57c2831ca0c86ba20decd855e9c26d7e6d3e84b911f0dd0f8b076e5740a7368626ce3965c269b2f5851fd1fe9b41b6f90215feaabb35ba2afb736e13bb9eb9a39ca84a7e0fc0dccfcae4b91f0bff3e083ef0f3c4d4f4386782431633f915ec242ebd5e38e387738268b55e393655d8ffde7f5d0f56747e26873aecbc581041db5d121cfb6cb4e37eeb0275f1971fd8988382f7f27f8b13fbcc5dd5ff7575aa47223fd5f85360b7833e8a7778204f1d744dd5777ad52439c66719d4898c8f59ba0fc810d02e86fd908ab75c8a4ba35ef247f632eb2f4ad58e50e525dfec8ff6befb9b1304c7391975c85789bac566d270f0a71d6f39046e7ec6389cdc591)
(chkN 9 3 [3, 3, 5, 6] 16 0x1c626f5157bbb1fab522f4656e7571f90e337e3e0fc13f519cdba5f13f07e47c13e7d471aebd71f04d8f9cf3d4864ce527af90253f0abdb9cc19f54834f206b60861329d7da0826326d7d871ebf63f5a78d04644c7dc1b0d5a92d2097577073b5f1f7a99c67fb826f0e4de2d61e79cf57220ebc1831314f39e1eaa2626c4c5372ab5616827879e068554f30f3c4cce1844ce55e61e7d586127f73aa89adfabc1313fe7c5f5c8816f1b9c4c8232eb8084cc7c2632462c53113aef51a835fd6d2d0cbed1613c2e61c73f8d0e7388c58ebf1a1c71f5f9e23560d7ad0e38c546bd637ffec4c677dbace7ddc597653d173ff9c85787fcdd5c10ce6deb94c558f936671573d0e71d50d41ffec4c39c9f9c66ae7eaf07f3387aabe0d87ae47ff3eac7da6f9c1cf0fe0cd51fc18b2d524d86a26e0c6577d70dffd8f8d60ce52e177fb4df1b9c2376a608209a88b3f8c4dc1936a79c1ac1dd96f9c7))))
(chkN 6 4 [2, 2, 3, 6] 12 0x1b348abf5f090f53f6710fca2b0e127ae863616808f68c4d561e8499ee9b502d67a0ce9f4d27a3f4b4867d1ec3e4809cde965670474827947a0441e949eef9)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup24 : ClosedState 218 (0x2000000000000000002000001000800000000000000000000000000, 0xaa8002fff000000000000000000000000000) :=
(br 127
(br 129
(chkN 9 3 [3, 3, 3, 6] 20 0x671ed6bba2146563f3d94ed7da3d9469ccfef0b71dd183b338f0ad382a67eca329caaee3f85395a3efeb8aa150c79a95978def79df8b7bb3216fb76ebe83ea97d95a7a206b13eb955d9778fc425ecfaaa703b892abb41a3897d1b3e2f4aaecefb53447798c7d3a5e55761df641de271efb55b3f96d44af682b4ef679a9f1e092f02b2ff5a2eb8ebbb7b05688aa5574b7da442a123ba887551e7dd974bbab0ce55362ec579ea7fb55a90752b4eb7aec76144c84ca84dbe04c64aaee4e3f0c27f2af30826f955900ddf6aca89b2bd89b3d89795eda31ed4bbce24d2953e38a7db2c8ad580be9cae3f0f9c7b4dac8a9769b239ce97a3f2a1ce573fc6f9ecec4d6b0d72f25fce51f7877cff7f4628caac88d96ac2a51bccc90da4463b09827363589c7847e57b58eb6710d7444dbbb0991d58ecb86156191fe3c10c8ade833775edd8083bf8f2f23fe78de799d91fb27)
(br 101
(chkN 8 3 [3, 3, 4, 6] 13 0x254d661a814bedb897d9b932e29a39ce12ee0ab31a92757949780817d9d6a0394e71ce72931df4598bc1fccee47581f33b2fba1df85ec775cbf6f94cb9afe174cee9ce3b58fa2099290fc52dfe49977b36555f9f0d116636e5978b30fcdfee73965c265b502e8f8fa72ea0451c272ce0279c5cfa6d09a240a8edbdc610a1454f1e2f047f1f471d663d48f8b7ebd1410b7a21a1563aebe8c75d3d0e5ce241fe17c0c9)
(br 157
(chkN 7 2 [2, 2, 2, 6] 14 0x75f5410aacd5a2db74e5466791d960854b6d7f927a05748293e065b5cb4ac9ae4d9413fa5b697d9525d6262ee4efb1559f308a744ec95bbae416ddf4e4768875db2924c8293e7a22cf9e48f3a3570821e955392a39dd6544c45942aa3e6f7)
(chkN 9 3 [2, 3, 4, 6] 18 0x1195190c938e6f409ef4a98ecd9451951396667cc04d9950daec46320acbf636c656c564c697baab1d244cdb0dda3e265b71dcdb19f3498937b947044c2a95131949fd876d1f17d813a3c228ca9ededa8444984f1cb74449e5ad28a2ea98f4611b32cc339419e4d6d47b645b28a327b78e63b583522e263abba4999477cb711136db7465d7c562e8916933d16dbadb657b823a6cf6e01ba3e3daeb9acc6519ea0810f751dd8a36baa03d9e1b2051c56a556409a399a330a916ac7fb4b62beebc902657ed56457cb33a7ded7b845d1abe51d9e117155efa3290b5a32a04bde4c5c0e7a5191d6415e622d5f597b81326073dc71de06e7b9713f12fdbdd077e5cb9b6d32fdb9bace16fbb54196d3ee1a3ce29d5ab69224e398f89ac0bf5f08f55b907c5d73920e744d7d22c4ec5f384d65b57a15d542be53923440afe383eb501e213ff4b0b74239527446ea951ad17b44bba0e7424046648b2a2e731c58c7667151935bed0c3458fb6375868e531863327d927698d45cc10ae1b82b1c3a8bb0d113b668b593680849f7b5ee513dcda1248e8c98885765096e9f6082bd151de87ba89541fd3d1d31c1de5427b4d7467b93f8135dd19e98c5995498747789397ed99c77d5dd0fbdbc9e532b1ed67e8c9b4338f8c7918ec92f454da9d1cf8f33868873d535eeb2893a38548dd930ab91ba8fb61cc7f5441633dc7ac70271318a773c9d10a9ec95beb))))
(br 131
(br 151
(chkN 8 3 [3, 4, 3, 5] 16 0x14637e014151e6a1e51f5d241afb60456026d56d470482e22bad14a16306ef15b07c059737f8658717d0802b62bad0cc9c320a4e3885ac2b7740457e20131d190b1d27b409d0d571723e1c50c5e8c12729b9f61c7dfb3b4256c07da4e47226656b3bbdc51a91a41f19a66d7ac6983eca66391d197cd4219aefeb034a56c575690a3f84245ef2f13a2f190fe1aff8ea352ebb8b58b5098cc9bc64d1)
(br 87
(chkN 9 3 [3, 3, 3, 7] 16 0x114c9aa8d3a0d47bc3a8d0c65a2c264439deb994ef1ceef99d64bb7ba312f7235a5f4fcd4cb443590f9c270e2b3d009e5cf4c74651c3946cba1fec32eff6198c5c519e85023e84c725bd0e86330f78fe77ae055183fda466130222e1a8809908b461c2b3bc5c04ce44a30130fce097b9a5dffa36a2b0285f027bef0145f5587a30ccd5c6de3cf6fb022200fdaac13d71175f7c559e85e73808acce6a750f71c5c655585c5f0e1139198f68d38a3b78d767fcca74fa726145185ae4d730e28f2e6d1384c13c5320bec2636ba48116fe739e884c519909d3f31d460407ff9c351909e3a8e1cf443e54516aea3551c702a8bdc8b7f9b620ed8b9ce05f9c0d7fce74ff8ebd23bf9d479a39c076d95bb861f757773ee9e28bbc145c27a85f1a72b7433fb604f4d20161c5827a817fed3a4eed9ab4e1c700b6d86d300a3f7ac523f0833a046f9a83fec3c2f605f97298ea020fe87c21f4075fcf5ac027b63d2bcea70090d4e6dc3da190674e6a5fc7d1169e3fee735dd4326dcb441f795df17a8cef5136cf7ef31e17d3b1a9)
(br 79
(chkN 8 3 [2, 3, 3, 6] 17 0x5ebeccb4c32af88a64a886dd19d909843b223098dd3d31925ef73fb4cd198446130471524c8536e186b714d756a8cc9c8c2ea4653899dc8ad7f0670dd4c28ad74109a922a8c82a3630668ce50ea62985082268c140ac93d4528c9fc4becad0a641ed18987f2d86b9ea280ff0e087a561eada91156c2e22a185439054d3e5cdd3182648927a56590ee27c3bd9053d3195f8204ac9ed68a3c70d4ad5b8748a34971630cfc5ed2ee2eeafed9c9e8fa8a52e7ee207ec7853cfd605c279d4c53467b0534293bab45dd6a6a14e86b633638236e098d2789ac83d7148f7045256a3c2518235b755dc65e2c9ed9d)
(br 103
(chkN 9 3 [3, 3, 4, 7] 18 0x1457747f3a8e7d1438dbd16e82ad3a2eb6fc51479ea339e6ff28c3f3bfcdeb07ddb597126c519fc1abd89d65362d11471e53d33082ba66d0ce971a3d7ce71511af84a345db85baef474dd87ae2c27ab0c53ac6933cee2a3a3940eb0fd61dfa7f1f44a3c4ce517b0c8dda22899a7d97aca7b5fc0faef8f3ad185b83d3213d27da2ed28d4708dda28bc79dde1117773dbb4586221a033ba6af5a26b9bb469a29f8ae7832d7dd11c229f69b2d1ed17875c22ef9aa33d0f78934ac13f7503ebb9bad716a97fbbb9fd184bf48356e756e9856adb9d4c3bbb61d4ce51d5ae894488d36a9a037475394e8f698577019e7d36b44f43aaeed22be15195e39ea32d19ea293425ff523656eb483313a5f7d1f76f4c4bfd5b6d275e5334419dd36e8a8fb44be8f15b07d5311fbb9aa1dc4511ab1d8654c761d997c29d5bacab2a0f546ced8ce27a473f37ea226adfd1fea7cbe4573e9d317797c3dd3946d5dcbb93ed2618f59c4507c6fda6b7db871db1c76fac497730d9cb771d303ad28b7716f4caee8b72188ea7234e87bd3a6131158e462df499ca8355b8b77506867752bddf0c1)
(chkN 8 5 [3, 3, 3, 5] 18 0x3082a7a249eb8ab4c9ee63a3098eda3177335a6a054668cf73d28eb45c2299ad87063b9c34514435ed6466fa76a28abc3d7431d7d7327688bdacba19866433454c14e2b0a1925866453a377086ed0936a758715246632a2c617765ca787148b840a537b83315968917508829aef14e5a4c96a441b443a993dd47b5041be247bb95111193d208eea2c6358274473b5c396a7b8ba4f14de79f62a1de755604bdc5cad87049e75b3d768ed1eada1c2f5a6406bd62ef713114d438c5ed08704f4c692b69ff8b70e025ef6a922e9a229cf6867088bda0be6782151df0f5c82c21bbdac2862faac261a186b72f33b091751d78a97a48b55b758751525c8e314cc1bce62b093a1a16d6ae48bad1a7)))))
(br 103
(br 89
(chkN 6 4 [3, 3, 3, 5] 11 0x4ff0cf65dc9794ddfe8ff0cad44d2c319054cd1199b7ce3686fdce65ef19bdd39ac0cc45ef9ea845bb8cca8531509e9824107a3)
(br 134
(chkN 7 3 [2, 2, 3, 5] 12 0xf57d87a23b35d4e0d89d4f5ab6420d8c7d6bde1b330375aa287def6d134ad51e7442fb2e1765e565109c272bc31f5eac315b899a685ba68d62bc3e70ce332b13b9d454e0d79ca7337b824d9afada0b9ca2f661959eb5488f61b69b451fd3b49acac5)
(br 79
(chkN 7 3 [3, 2, 3, 5] 14 0x518ad36ed8d934bbc53a908b610990c9590e2441f3a6c5c30c7d8c6c6a8a1546d86c75a2b1470fa2baf11a6ee123768d14634de2d70e753198f7ed89ad6568cf4750c833ba3641a681ddd2187e8d87da26b8b281917d2fecb9f69fe9c53c7e5606bce3ccace85fa7c70e74da71774e9085fa7357b389be2b4c1)
(chkN 9 4 [4, 3, 3, 5] 23 0x4ef6904824bc2fb6c7a9acc413213ed79d103bd1326d11630b307fb4f30bba9cbcad1198532a9b59829e8a332518a9b587b60499e5210c8a333ef0cc65345decc1c29991baac7ba538663faa843fbea31ba64df867368975c5340d7a911e6b6eb1e6642567ec26099b075dd15df43b898570d56965f60d65a2117ce17eda7f04bec262fd39f63ee9c6f97cf3dd2bc301517d5a226e186a43bcd4745866f1581137a8e8b0d3f80d09e181d26e1987449cf3330eb862b88c26569e7fe73847fc4fc8a0daf937ce33a209bef0e1c97959ea3f7ce8d5cfe29fd4d73ec9fc2f8fbf3052bc38fc220b79b22f319937cea3a2ef0169c2bfb134a8e7ec8a84d0f2f8f3122a8b5df74e79169b87618f3320dfedcffd9b4f460821710effee0c3cbc0eb8fa6e18c7a99f7e61aeec116dc45b6eb4c1d7c2a20852c8a9bfb69be7a7c70a3bba6843919784be9be74ee7f50f5877391f26a3f1589fcbc79a6fbcdb1387af389ff9991ce97fcca854ce9e084dad637b8a3ef0c330451d10886455b62344d70e7a7b22b860a9bf83162c69ed1efe6d44549b83147a2629cafb2fdaa8651c45dd31951d8c764cc1f4cd8da6cf6e10c3e18c4e9a5183b9ca322b1a9ca706bb055e5f46634d0a38a9bce6bf839514cc6366dc6ea6c50d998136a9515cf3d7f8aed6da25139f8d54e0cc3b1fcf17884da36dcda333d0c8513bddcda63eba56f187c36b))))
(br 129
(br 159
(chkN 8 3 [3, 2, 3, 6] 14 0x79b3f833da725df8b188747dec630ebdb773da8c7f0568808dd6695725dc5bf7abbd1319090647cc604c81a5beab1a9750f9a04df7447d87bb855f60fe47d8f43a5f75e29a5128b898fde571f77701050bb8faef8eeb8e24e2a27fddcfb6ff0d25337dbfcffe88f7d13aa1c9fd1fbd9112ff3151bcce034a8c8b795e22738b9e0dc78081bccbbe33876b04c65da227b87551f688c7fc4fdef9c3eb9c1ae3daa203246541f26a8897f6bd915b)
(br 167
(chkN 8 3 [2, 4, 4, 6] 16 0x1b6b245f1099b6f7dcf0162f1e30e898661c10236f15b084291605ec26643ae6486419d26be9d7a261f1194c850f3ca67ec1df8b6532e2b64e41010838e056d8f3ae243de398606af7040a8b2eb626b0cf7fae1356c0e3cc8fa39f8eb631e2f1fc45ebeb930c4cf309098abdbef3320b7e66412e4089a3a84c0fe384dc761f6a8f1fb2a18664866a75009d5ed4417d573921b88340243069c8dbc71d444e90dda05ed6c459535916f6d309e3f9c6eb1eea2b798c302b613ff5dc46f96c4802b6ba29f8f2dd10c6fa13392ea8809bea6f1fb33)
(chkN 9 4 [3, 3, 4, 6] 18 0x9887a26376993b674321f68c38aeae21c4e2e85ee7ebbd70dda29bcda633a221db5c9121c2f9f439f27878213e2054cf6b1c19a0b1f5d97068bd739562ee668fae0ded02ff106ab70d84a305332c7d728cc6c3e228f8834ef04ec38d6e18c986bbe10658e0c39f60ad33ed8c531654d8cf73bcf676441c63ff695c75eb4a38630cce187033d7397bdcfda3aab70c3384ec69ba98c61ba9d91ab80deee261575bb5bcdf6c331a0994e944ea7b9131c8bfb16ffe7041bc41ab0ce6ae331d44c7522e2769a6106488fb87e2c608991c58c37c396dd70caf9e63defdef0712ac7079e73c26adb88e7c7d77decb8c3f316dd7ef37f819fbbbe7b180d56cc70587def6c739c9ae7b5c39da1da4747d7416182b7a130b7dac3232f42de1a088be8c35b519dcf30a645f10c6433041ac120d19863224179f971b62ae413c3a8dcf32e221d461fc4d343bef7f3b9e63dad1f98c5df9dee74ec2ea685f39eb6cb8bb7bc661c766ff208fb33760cc127e7b18875dcb7ef07f1dbd958103589be85d898a8cbe9de1a74a2630bbf330cde6486125f70dae1c138ad5a1c1409cba48cc9226fa0a7cf35b0fb4c375439cf7b3231ce9d8139da19c8c95f5c093b146ea0eeeaa317ca307f97eba747da1cec56a382041dfcfed618ac2ac9726bd6ef870e21c0ffa1faef57bc57866375013f5b3448a1)))
(br 125
(chkN 9 3 [4, 3, 3, 8] 17 0x493a99198641fe197bfae11d66646673d77960811061def4d1260a1105577121a9bcc6636066cdef1668e4319f3c094628e093493479f0e421d6432719c9195c90d0d3802a3b36be53490ceecec5e33def877e5e76a326864014982764bc1ec0c15172d30fcf0a78124be9921811d37556934228225661f40c91cd13308e64666701f3a99c893d3807d5a053a56aae726433a0b9220083ea3431b5b0c80347783ef83e27017db5319d18d85e0d832068d44d30fef07267042cccedb2d1883462fe79cf01de7c3a6c9067467285de4100782c30fe8641d5c6482bb36c59e982726421c34194c14c3b3430209da4088386bb430cb90cde94e0e7a30f28238132d339820b9d4e50911f6640be05bb8626808e85333d61b62c6f8958034631e6659b9374ba67d544333943e7a668f3337d1a9443788ebba8d3eb924aaed0c5999a0c33bb72710936747d728cf4cc7f0fa557619a187d515199f108f4651d9828cde667de1983419f1a3067c419b9c7d7451b28c9cf114e667b441c1b78998c9a6324e51e78dd5)
(chkN 9 5 [3, 3, 3, 5] 17 0x2f4e45fae0b8031f85f9e47f55ecc7c23ac898d8056755ac41d26973805eb27368d9a7de042cc103cf0836a07c869237d70d5cf03bae4911c6a05d7068d80eb2f3ab8fc414c1d775e976a8cd53394239f483f8ba35e7934f52135bac6eae5a83ab2f3aa09bac3a37c4026f5c957982ce9fa16ab71359b74aacbcc15f4e25a9541c2e543eeef999d1166138306c42e707f26b9e64fa0da2826975c1347e47c17ac8da6d16b379aae0f9cf04d06d40fba8558e056ab4a3ff7c3e2dfc26a6caf30559865071636078802ca33ba39006eebbeaf14138d12a010bbeed5e27df333ed1c58e2633768ea0ed1f9563f153f25c87546b39425575c0ae273ce820708a60572e17c2abd19d3f43fce32e64f799f5c392a2d65fc3fbdf0408a63379854572e8379c73af5ac6604fde7275cc9503546b2184c537233026723302ddf79660119392afb1982857ceaa681376ea6d60afb198db535984c32e4a82b260a13d))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup25 : ClosedState 218 (0x2000000000000000020000001000800000000000000000000000000, 0x2aa8002fff000000000000000000000000000) :=
(br 127
(br 140
(chkN 8 3 [2, 3, 3, 6] 13 0xc31199e19bec50af0dd16515ea49a22abc36fb548a1c6893a6a3f86c27c3c730a747a61524e890b446528b0be229389c718f446c321953ee38ac7037464b122d5a455beada7caa5bf870992bbbee3c2d516108315276dc5619d0e534089a8b51397d2f4f445c561169c887c27b874623a1c19f6f951159f7771d50238b71dbe51ddf1e1eb1e8ae22a957d925dc76e30b7e30d81d74e347c7ab)
(br 142
(chkN 9 3 [3, 2, 3, 5] 18 0xaf0af0dd5652df1318dda2ce4955070a9e887e3056897416cefcf63c66355e2b68c7f0a8e7edb8e3473cab8e89d771274d0a58838a2ebc7f3ae9a07ed8a07a46b60b73b9775c7ae344a23d36be845515b55714d75c39eb71a0ea4cc331c714674fc39f8f8a19d551f5c55d54907c225f146663faee32a90fc6d7c2a64831573cba4e20cad91bcc7c2315d5689d4cd34aa361549fd6f5be78e7ad998de4dec8396836b28afb5185be55c715248b478f299cf39ea7194d47f39e0e01f1ecad9c79451ad055356fb8e2acd50235ba2fb00eb67dd552552dbeb2998e8e357934a4fa0727473c1daf89f1c2791b2ad8ef8e327fee3d47d609bec4663be82dc7186ee2adb8c88f1e45ed35fdba3147ba63a930bed1075a363ddfd64551bb5c794a31871efaab011ec9c3)
(chkN 9 3 [3, 3, 4, 6] 18 0x18f7dab18fe7a9391176ce506938651144cc1aa84c8aa32da9470b70fd60eb87b6870399f08e21699f8bcc6623d47f3be89c4ab2d922a98d1c2438c7641faabad6e4c3143c50bcabf61721c55c324eb84bedc44d2d158afa06bddfec57e1aa21c48552373f7157411e3ce7fd98823c788b77fbaaa47584d6fc51f42446ddaa0551e747a1d4a8caeeeb597d1c715882f1bc78c7d571aed0e2e4543aa85d4977718bba9dbc3614f3e28257763eafdd10b7230ab34486795bbb8c3eeadddc7b70fbaa24e365c7ba3aaeee339ee3aa3ea2aad1c22aaef3a594317a55f4aa264d582aef89d2acf5e822a6aec68f7d35262ffa20bfdca4b7ffcdfe7a462ef1aad2b78a28295789d5bcf47f49857e3ead1fb0b42d8a3d23788b7abc938fe454da228dbfed8ad999267da285c2badd11c7ed7a43ab08b57d709ae85d8a10f17ae5a499e82d71eb87ecdcb64c7266888a775149c305d8eab49518d890bdebbbee319ca355258f262ae2a8f0ce31bed0b63b4fb56b439e5a2f3bd8e5ba2632af0a4c981cf124e87fb55c54951a4f0ce3198deee5)))
(br 131
(chkN 9 4 [3, 4, 4, 7] 18 0x177b9f6b31cd10b9987d2896c34cc51fb09aabfd8ebfd2349a8f6627cf048b32b495bc4ce4b604b3046fe89d996b1e693904ade662e04f6f12b35b63c4172ffe331f62d7b8ac2e21a30fece3acb5c4e79ceef80ade545b53f2863c43bf15f566a238b7fad812a67119a7d529ee73dcb67a663e82afb45a43be84c4f4058636e8f089c39ce5b077edfb62db3b9e73c39508cce71092ad32b0249f28c2ef8acce16f47482b57f95e2b86ee7da8f1130ea8703e1d777ee286f2efcf5bc15f9e378bcc4bbf38f688c614cc7cf8a77988c4ac7b1a3df5be880bb42bcc6e31a3ed162513d5b21335251a28542633424d07dfb3359a482d333ad1e7977144ab91e98c861318fa2b3c2c42a10ecf098ce516a812d3e7158bb98ce7c6c51590e6d5df099a97b1df0e7624345868a64e42a261f64a28269a493e9340d25d375dd5e07def80fc3d50452a2566d74dc1b99956eec7884d2cd89099114abe955c9143ee145aa2a9559b10d7b0ca4d321319d555c43bdcdfeaa84a216b8d5519ce335b627a09a5dd8a3f67f47fd578bce73eece7c78bb98f623798e2998c25a1877777c73bbe7705e4f46cc7dc53498e8e51145ac6378f5085be8b188b1aa2c425e57a2a33d5b53566381c05e37a8ccb1cda19299d0cbe969664707a26701789a1826fa0e5f4cc35ee0b9de1bbf6d31705a6619d9c6826f7aa1bbfaf70e91e882ea32788a651e6aee21e2fca168cc90345a02169929c771c31b)
(br 147
(chkN 8 3 [2, 3, 3, 6] 16 0xfa7314f76180e8b3dcbadb630a38b398a2cd08cb1bd8e77216f18c88b7dc31351657a34f76db18e454668cce1bcf721c2628f7a37b0230b0c4c32c6727a650e7becabe90ebb1632298981947b32cd74247d8b63e21959c5a19f5f8b3de1835e79c84c728b117778d04f891ab7061344fd8fb2e3575dc5862ce48e645356a1c6f519af8132767fe7a5e37c5e1c552047cf67f989cfe7521774d61b0a93d8b402c22d3ddf5c4025237b8aec385a25f62ad18f161a95b33)
(br 151
(chkN 7 4 [2, 3, 3, 7] 13 0x1c90fae0cd984cb4a445a9b386f0b4e4267d29b31579839da16fd7064a6cd16f36996a1fc711ff2d33d6d107b9d833684196b286e2604d75a6538b4305d7386107b7698997a865a1065a2605f5ee32c586516a7d776571b4f1c2cc596bbc87333ede6397b8ab294c15ab63c1da6199dea2d33df8d563)
(br 103
(chkN 9 5 [3, 3, 4, 6] 16 0x1baca67481317950c4ab6d06130733b0866d9d5298b67529c18b6545b16cc8ac583d83994196c2715f36529d5b1816cb5c62f9caf1cf17d7046dbd6e2c1caaa739099521c1df5bf30db96f3ee816d15b5dc1e2c2610e8e0e8bca641dc6457cc2a262eb9c31f325db7320b74f1a546389e1cfb519514774c968b6322d15078b4d0bbf3ea827f351a1c39f6fbaf38b01d4794c8ef8a816f3bbe5d158b83ab8a117cccb4c7ec501cc8aac729d1fdce076314c6543df73e295538b073ca8cc5c539650ab14aa9d5b68dbe98a672132d04c1c1c9e8ef4d6cb33909e12de5dc5b66ca8b0efe7560ce515012bbe587157d8983ceeecf2eb88a3f7d6e1c3af3cdba8d4fada731db729df76c6be0773c3a1c596f00f16f32d95f0f57170c2dff71a87c7a751689a2ba1f1682d87039cfed751347aa7e2badeed2361f16d6adb884d2d0cb8bc1c9ae3547e83d3d13745a17a10bbd6f5cc656b68135b8619e0e5695ee7e7b1f1bcc71ff1d786318fff8ffc75e341a7d31f13568db37fdba689d11baadf2df4bc08dd5defa79d3e1cd3aa0c55a3711bbfe7c7853e733c73f9c07bbd5fb09df62308ead58ef03a5e57b0d9fc7e96b0d479e1344d9d8d13597a231e34ee715e07268469ffcb4f3e22effb46aadc533)
(chkN 9 4 [3, 3, 3, 7] 15 0x28c1af4f7721eefac2260f78372430216f66658630dee43193d04c023d07f42620f7cb874ece198b607166ab071689ab754cea33d1c86672f71975ca7e393aa8caa7da29a55eb81f839683316ad8b6867b0ec61164dab321322c66757d066892e433ad515a8ffd70ca68ab321979edfe260e844689a2d460cc8d94263b94efb552daea8dc91a3ba2d46648b05bceeb8269a6609218ba26c38632fa062819aa5a1e87d835ee9aad164359bdc329e8990e18e74387f0c8ef9e198579d9ae3aa63caaab156532fb5190c09d39882b57542ae5f4344d072579e8dd704d4672c789062579dcffb03148aaa8b10f142f55723d0aa5b152546658dec3eb1fcf095bc0ad5c5916c7bef9dd739e558918827efdf1f6f75d39efba2af0cde76f04595e78cd5eb7add5047fcf56c796f9e760fb162ae66af9e0975c1a19bed383ec58cd347debd58704d45c7e7988b79999ae7a1dc853ccdf428bbccd57f619b157833a292144b6ad5ee783d503f8ab57d53b05799d9a2c2299bec3857a3d5d3b1f1))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup26 : ClosedState 218 (0x2000000000000000200000001000800000000000000000000000000, 0x22aa8002fff000000000000000000000000000) :=
(br 127
(br 129
(chkN 7 4 [3, 2, 4, 5] 13 0x468e72a778568e50abd62c1c95513bf2a2fb4157b45fd8fba27d8d5575e87ec7ca37d9cf973f9ea0fc6533f6eb5589e47b31f957511dac49aef0e7b4b7ca60b9dec7dd163e77a34a394f764e345b1ca7374e057cde38ac58380ee8ff289caf6b1d567600ec548826a8d7b3de57f47ebda20edc8779dce9d6c4f7cbd3b83ed33)
(br 93
(chkN 8 3 [3, 3, 3, 6] 15 0x1d6ad0bc2f8475f94cac47b8476372dd691b0cc15330ea7fcf6274a9c8572ee82ae52649e5db927a4eb9b0dd93ca8bb20f994cba382b95fa7db6c6315ca2fc71ca3a66390e7f4649f2387449e5dbeb0e32794e3ba47b21c82a6d261d59b30ca64a99bd9666bcea6259e3c98ca4b93ffb70695c11edcdbe52232b1a4dba0c9bfa46cb63429d2044b749beeb39738e41ef2cea0ca996c99836a7ea6ce53ac8548c05bb67a6d930fb277a56991d66645179418f9e663193819f3934a65567b614fee958bfb2ac7b49ebe0ac993c0891c9a392663fb0c7ba146ea836b22aece53d94c75c15e8cacd996649c136969fa73c46621b2ab2591afc9bd964579c2ff63a714f26caef904657a8e6609ecaf42a3632e660c5c9)
(br 85
(chkN 7 3 [2, 2, 2, 7] 14 0x32c680a4d92aa6d2659b2a3acabe1d24c27acca6e95495936d9566ee6617f8e7dc4489f39053ee505ae72ab316155302d93ca7d0afd9a48d98dd6512933e88d6424c4d5fb337b893230af89ca43fef8bb916d823162a46631a458ab26bbca7dad00525888c237219a4c93dd1de8d2396086522d31aad55fb63)
(br 77
(chkN 8 4 [3, 3, 3, 6] 15 0x8e8b8d298e7a8cab906654838b29accb3d273b66e83b2a6ec5fd819ee950af174656b48dd50774ffb1f28cefdd3924ce449f4ad3946a183bc6a8eee59ab74e504ebbbaa340833eae7817ad73f288b0acb8f240dc18658823372eddcdd3744b4948025b0601bbba906b5093bc1243ca09db82392a9c99b4aad163ee5ad22d94c48397066cc34064b182ce480c1b4b283bc1c5ce89d838209650aacc594c0112433313ae22486d367ba554e90c24151396f4b3049cc1459b57afaf7)
(chkN 9 4 [3, 3, 3, 6] 17 0xe77501dd39f24621c75a2f941886c5cafb259eb02f640e1d7596c582a47bd533acaf0b9971d376c823910d8b96d98b7e9be5cdaab169baa4ce3462750c53fea556458517bf61d595d008898867236ac7e1f1baba18ee99f010bf96e9ff5ab5c221753fe52c7c33268e863660aaf89b672fef8665dc0934cba3574658d23b4911264727d419b96e966b2052419b2c6b6cb324045fcca25e34a7026592237280e3e2764d3f0673a220b6b9739e650d0155e7f82112f48def96afa22c8fed662cd8e91cfb904ed8104889f45513f7ba24c4a34ea758ee4411fddd1affd8394b58cca750cce486241463f663ec95a997eff11c0fbe468355635cfe2d4ee0a5319b389d6739f13814692754b41b0c65a8dca6904eab2d37cabcf160a91a988e49874472b6eb27d2cfd9646ecc9d08b7729c8e3bb546302662e29f9ab1f053f833a24ea0b9767f08b2ea7e27ece013e96811cb1620ceb486d064331b30513a568e3422c8969951d6415226593331777836d557c4e8ee5414d21bb38d57bdc598247166087fc72b3651c9120d96d46bf6604b42348c5b385a6346837cee13cdb9d662c14a6236498c92867d0b4880d9bdc05e0c2a6c0379636cd391a0e653b00a348d936653e38e127b6236612766048d23ea0aead93650463556ccb4f5922cce4ccb3db0ce4c1082558f89593290ce44d4be57810545c6c31c17d31f2366f77b)))))
(br 129
(br 91
(chkN 8 3 [2, 2, 3, 6] 16 0xe3f375849a901ca43f9cd8cea60c7ef18d8b5f26e7b9c4be55d624ddf32e7b9dc47673e675e5ab053f5f2fa904b38ce76e71c6a7f986377fae1c31c394f9e0c7df26d7b9ee77b333de6bc9773c46779afb793fbde1d40fa997b1867a9e97b195e0e31bdf87161cfa897dca1d8c66779168fcc6f619e195854078b39076668b71ed0cfc58cd8fb9f44f3290e7632f8b11b2f0558f699bdd5)
(br 79
(chkN 8 3 [3, 3, 4, 5] 12 0x32c70f05ce73cc69a389dc87860cb1b0df40bb070ec64ff883e315e1a910f2622e1d8ccee21274f5267c31f5c7b4ccc30270d8e9b49c3bb4c618fd3e189357fa98d4b90a3830cfc1e7fce7f5b04af063830631938a7278d553239c71c1a77bfd4c7d8d4926630c7e9c77e34c7ea2d52152372a8d266343330770efaf51b9e53047afbc93aa525a0ef06235e90cf37be2635c9ce43086fa663eb9ed7b)
(chkN 9 4 [4, 3, 4, 7] 18 0x190c705275eea4e841c5d163a4994d28d52a863167239f0ea7c7352dec72accee50f31ccf17da2abb6b453c5f3e8906327255c9fc1512e5c607e9c73af0a7e795f169b8623f8b63a8872678ffb44dc32a9cf734fb61de2df3ac586cffda0fd5aa267c403f98c5ead349999ef9df51bd45a33d2f82bd3bdfad2e82bdbcb4adf5332ab911b162d04716ba93011aec1c5916fa9b0e21d3453c5bd45a669339db6308dca24a620c398d8f833e75a29d34af46ab79e6641a5fc39fa783c60e3efe63f7e9c3ef3f874d2b4e78acf3878207c6ddb93e2f0c12777628203d3d47e67aa9807a301ea82b26ce22c1e1c63cf63177b2f349e1d592f0bac34bd062e1dce0e7b8e1c5fbeb7b9fd385b278e1e7c70e0c786aff8c6efd3c7d9d3dfe706fd8c31d3e1831f7fe6fd5ff0703e65e7878b18ade632ca2d2f6587ab3cc57a1eacad319cfdbccee7a1e2f6c6bddf7be046eff9c39773df57fddf32f9b4e3350fe7cf1e706a7e7330c8a8659fc562ce47d957999d5a2a473e2cea629318a190ee47231c3ebc7699aa15056a926a747f553365320f3ed4d65a73ceab90d13716937a863ec67449a2cee33fd36efd41ee969ea197195f1a3199d695aa773a4c4ff56a6cf3873ceac8372025f69f4699fa93679a4eac79c1b93cd2667dff042af4e93077e3723e998af0cce69daf43ed846a7a5f57d68a97b)))
(br 147
(chkN 8 3 [3, 3, 2, 6] 17 0x2374e2ce4fa02fa716473902075c8d38b0df7bc36e4b61c73cc9c9e8d3436186c8e3ac3910f4fa0ab306d5a0ef061215b37981134f5caacf32cdc990c917b0d302f67b8f40115a04c786e7e47d9755c6c447a664c0f64ec6c3d300a4cc8d34773461e9263d014311024087b028693117b9988bd306e4d486617037c6a7756991b7be06e3462661ef3abc53fadc306c2d239b6d33315e0f1a0cd5e357a9e88f8e699d4dd69ede1d1f1)
(br 123
(chkN 9 4 [3, 3, 3, 6] 18 0x43b0cd341955a7ba2325f86a4f7154a7743ed5fb605242bf74535bc0a4dbe34d5e7687e26999f3687a5bfb42e69fe9da17bbf118c31c13df4db686293203fd4e1e51ec5bc488cf6a4cec3219a6f703dd3557db28ec55dd2a2449893249def1eb04983fbb54ed0203bf0e9ac6ed61e9a9f334c8d033bd5349b4c095369edf13dc14e3789ef0e39ef749bd8d33dc66246e8ced89f89e950cc770cda67b8a867b6242ac3bd11f98e2643233e1c99ef95c8f52eef5026bbb40265045a008b74d0ccc69b9190e5f4b419e994de6a4499939cb8635f630b9a69316855ef02e5ee2af3d26ca36db4c3ad3b5ee67c46c0b78995916f999307ac67155154ca0ca4a813a1d947dd3311f2994289267e756008f74ca60a375b65a67274f402f60f7d30236c606c7ba7862776d866469bd86c3de9811a7cf16e1b936c54b2db831cf2aa659d3007cf6a80588027ace6615e3d02a773ddb04d353e1882c357a9d1fbd7df0ccd3c37ab9e1c7bc285c6bf674ccad303f4e569ee6637c40df99a686c33119ea1bbb8ced99c33ca097a6da81f46e9e18c3d3299bb559789ca98b)
(br 131
(chkN 9 4 [3, 3, 4, 7] 18 0x6d9662cc9d5ff1bc52456f13d9e6b3652da205ef563e502f81938606377e5ec5b70d8e34648fa1b06cc6b345c7758619c5c2da21ee1e5ab2757a0f71b01c3120c9ec34368d89c889a7b443ebdd4788a2f61ee4ea26d224be0453fdf11e9dc4b85a07d571793412568bd7d0907d571b00fbe84d50f61ba29a1a00f91c346cf6194d67c1368bd8da45c4ab9e9dc0d318eee207cc30c8fac5ebe86ca94eacc31109d4ea78dade19e9f8b9def9862202e213ff45de0de3c3e57215ae68a090c3eea86e8836ed1446e36b427fd378d3eb1e2568e3552e75269c589687d76b94109ae4b5ec2d090131af61edd50ce58c091a20c274c31d38d6312e7534c36c667e0fe891288c6c4a262d7a68a2e50f4e3e99c57acf8a1c09e863222b435c4446c2275a71ef1219598be047b8616436a91ac4494339368d831dd8d871e97a2322f73318c4769a2619bbb6e31e90e227e8cedd130e090e1ea770d11d14128cdf9819eba2aba08f4c795c875c39ee5e3772e9d4ffd6a2d1cbdc69a6bb877e9994e65ff534d8d12342fa8977f5c3411a745867a660757d97b182cddfa32f0da0e92898dc84be2634b7a5fa28238d9f0f2d5866e58d412ee439e99f83f1778d626651311b188627ba40c9ddc6d31b94e6af8a9)
(br 151
(chkN 8 4 [2, 3, 3, 6] 16 0x12e27559b49a6dbf42419e9d6826a86819fdb4c48ee2095bd022aef634eae1a34dec660674d2395319946a879fdb96db4aac14a62a1a17467ba2a533ceb4dd8205d28b026432e4ffbb98998b53afd0bbee99883b28bd3678336dee86749cb2b4e5f1de34fcf5e5dc1f1e74f69d58711ac3bb866f31fac3f3699a76fbed7ff37e0cf6da4db5365f7c7a99e6873e6d35929aed6879f59bf1985333cd69866c7a0c32a7efd15239174cc47fdcd110667048b7b8328b698cdc83e45b4c8b6999c8eca6619b4996ff066e5a4ae39298cd945d37fe98f7e1f4be0f9a637ecda2a4883da5fc0fe9c5838d9fa6a4e4dd1266ab0118bd7e994e080f65b17af03eaba6ab29bdc34cef167be543)
(chkN 9 4 [3, 3, 4, 7] 16 0x1a55672338d00f2f11a660771e5c7b5a25f47fd5b1a1f88b270e63544cccb57af10fe191d648b22c56c6e50fc2b43fca5fe2374fcccfdf0cac84d3f59e97e3446a3e4d22599ea499872447b87cf22def6180aac02666501395d4ccf7559167023c6bb38d48ca0ad343278b196341a59991e88dca4403fcb1a0072c6faa933001c3124e01293372f60cecde68b2af48ddb3011cff3b7c4fb616883af6da480fb4d24cc2dabcff916db0b6aede8635e8bb7910eafa37cc5643197e90c53576e303ed90fb38f38b01234fa18c59f5341be8b8d3ea89161e9998d32f23b6f56a422c9b049755f5e22e0827b3a78f7ca8cd86fa1bf8e0445ace08977d1079e4d0ce9c343cc0ebcb5ec26beb1c332308d660ea47b98e4dd79bfdef066ea972344607d491730e1ccbc3ddc866d32d11a4bb923af0ce9c3e998f7998116b3866459662a3ae51af8bd3331ce1910e62c64461f9e21ecc72ca5369c5811cb2fa1cd3650b65f7534d948bf7d0f5a66196ce35cf4399ead49d92f0ca66f6e4ca77d485a3d196de62a4ae0b3a7eea91cfdd3d29ef629ab1f66623729a3386e9995dcf2699d48662ff6555935ee3f817998efbcc3ee9e731aa2ca661c794cc9c1cebe66abdb08ff1799f3d483d5)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup27 : ClosedState 218 (0x2000000000000000000000001000800000000000000000000000000, 0x222aa8002fff000000000000000000000000000) :=
(br 157
(br 129
(br 142
(chkN 9 4 [3, 3, 3, 6] 18 0x39caaac875198a1906ab12f9d0c76ffd82d18424eb7e1cc8392bf64bda7467bcc70efa13b4e571573ab0d3854b79c51dd3ea753463ef12f2a2be5943199e7b74e2cd3beda74618cefbe082b2f1cf062a73bac2b1f4e107769e8d3fcd7c4167fe3c83415bd3b8d9e39c65766332f19f6674e2b1a69d77835a4bc05e32895610dbb643834f3635e8ff4ee7328efdafeffcef9a79c1c0fc63f7fbde07d2678f5ad3ad3c11778d1692f1a81e888dbbb4c14d87521efc19d69c9ba34388fedf043b7e0c4ec214c8cc26721eb0ec6f3518e7a353950afe96f857d06d314dc376de9c7a82d3b3c1ace95821d71bd3e135ec60cfb76eee38d06b770dc838d822d4d52045582dbe270effa5486953ea6318c67ddd05ce4de50732f7f8efe393f829319bf2731e6c63b7e5f0e440c954d0543ff3b8c3dff784d8fcc85020a8b65ef3188563d0e1779782957d1eb2fa2441bf5bee34d3d5c6f7a3f221895692d75c26ddc1ad3bed10ae23854d5)
(chkN 9 4 [3, 3, 3, 6] 21 0x719dc32128fc33da6dfad18cd3a9971bf4e713f616851dbf555cc54864c4e6746dd119169cbe8645b544bd49f6ece79101de0a976f3a1d5944311bf75cb6ade45596bcc38ab212d3128f9fb3c8f2c4390a992d0c9dd5fa6e79bbd58f3570f3a0543731fdb90213fc54bbaf4cd59118b1d54298e6d19049cff6320a7cff63fa99eb04cd9a454ac46e42a67e499be9b9573ecac5ffb5fd56ee11f8c571ead4803783bd292ae4643ef9cabad642aa6ac14fdd5ac89eeefa3939d54c9e5552672fa16f89720cb92bc334ebbf3fd9770a034e4cbcc39ce24c8e1c24546f8326faee87f20a0a90777e7056ef56ad4edf9809782ebdbe8fe9b9d2a79adf613efd8548d36c7f0f52b4437f0f38f37da9ccf5c539be9b79ac82a67ee0a90f7a933e6947325bf64769b871f6241533d4a1f8c4ebb148ebd3947ec51cd5254c87d0cfe7a3292b04db51b5e2d4383b9065c6a5e4e6ac067de6fa91f6a6ac869b2394322a03b91da6ccff4d938fb0e37d56262ec9c574c3ce9fad77159a62ba30c7d3a1fac562487ca1b7ce881264b7369dafa00fefcc9dad7e6d31be968d7f3a790bdbffdf4345eb9098c876637d0254930e4ad10b44926133979657d369ceeb1c812e79c72cf2a1c89ca042a9323f63cc9d33cadbe0c4a86c98556f910cf2b56ac07d1bd398e1cfda3eb34caf799587da73181f28e333d4e6deb5dca7cbf679b8df75634d1c352735f4e679447d118cf3bac22cffb0462ff5df9eacaa933))
(br 147
(chkN 7 3 [2, 3, 3, 6] 16 0x13e980f94b3db047f3d241db324688d624d8246a12cf2a4c327ea0c67df1bc2f7a905fa837d1669d822d650af9a4c4811e7f63600224d6081fcb4f5c82629168a4f68cc60cc2643a3ca518b4c6318129db0cc9c302d12b300c3b90cd9a219c8b401d31b1ec11c90f2d188bdc2d55e1)
(br 151
(chkN 8 3 [3, 3, 3, 5] 15 0xab051950da4668c46f185271b296b2f1acf542dfb3a302f2b04f3e71666734c663843e78494d198f4c32522194890cf68a313e445e6630ccc60f949328c1a2d197d0131c152d417d2cc0f993860a890ccca9272d7f69b31a6cc2df3ab9d0aa18b373442199aad8ccab23321e9b107da55c98c414baae12dd03e458cd9d543b0bc943055cbc866f37a068c19f66131da047679a7a32a699cbcb1847d8fcdf469b322f7)
(chkN 9 4 [2, 3, 3, 6] 19 0x28dc654a326eedc7040bad4adeac8889d927d1393a2a4359e307adb98954d1c657ec141969d9e8721e4a6cac10b2865b9f4a886b24f7a1a55f2a46cc05d479443895911b26f6cc0bebe17e57a5e4feb211e8c2fdb54a99813950eb89512a8d698763c2b573a0e53fca9e9a48823875e86efa0e67689f5b7cc1ee12ffb12db8caf5c8ed7326cca8f5a3493dcc226539ee57f1eeabde8f7edb31371759d908612f751a885ca199248e332afb05ab17712a20a0ce543c2619dbb355cd8a419ca0fe3977e8d4906729964d39241ca98eb22314f94a8ef57b6984ce28c6a4e5bbf9e180ac1d7d9b287565b379b1ebb0fc23e11f829bb2ebceb66599e6b382072cfd5f6486dbdf6bc5b04f7f3c71e65577199d7cb558c178a482a71c6a557012153b9c719bc8260cd13ea8dca4f58c77237c2ef20a16d1dd950bbedcdd991a718c7a2dac7a35caee33f328b9c739ec90aedd58a403c6d191af5791bea956e35196a083983e62b8ec7262efe60b7294f3859b92adb09d189d34f68890d2fcaf8e5f459e53373950521c43959d3685a44fbe6f705396cda68b1c8a3ca66ab056986716f71483d54a08050f2998b32a52e45e8b0334302f7420cce6cc6459d59c86c9149c67201325366f2d3c7633b))))
(br 161
(chkN 9 4 [3, 4, 4, 6] 18 0xaacea9e555c8abc7d204666a7291b1621dd5cf921af9785f663cd9967bad3541a51eaecc67d672bb0928f573614f58e26646f9aac7db146de25f73d4b8bdf33999f6e72c9865a2649b558168997cf7f451f9cb1f285a232bc657733521bfd97ac39caeb29a6de7f651b2445dd678d062a9b0cb8dc8541557d39e74f33098ebadf771696f2df776dd18b19c22c6f0fd9dcf63f442a08bbbd595e7e397a2aedf13390c9cf99462d5e4473ca99fc6f14ab6355e559f6ab8b29e3f9aa083a3f2672d0cc5ac655e39dc502aef54ca8ab736659c5f903b84958a4451f9520cf468a4523f243e78629a8dd61cc58a8528bd22b1b8e31c2a8f2829cd3305224cd75e4337229d219e5aa0ce8c064ac6d196fe3b909b19c699c15e60decf6bece8d8f940694c66642d1967ff3270c6c20f9a9438b42afcd48b7350f21d74d7804c1723233f352131c84d16c7c8f5c928b0e4b4d32f2205ba4ca2d946c16c5234a66ff66acc5993dbe92e61d8c56a9f161175befd4f0e3eabc661094fa910adca5799d4d18535a366349c32b)
(br 147
(chkN 9 6 [4, 3, 3, 6] 18 0x294130f10a4d6b4f70da5a32055f6ae26d53af1f785ac2ab19c985a5267f521d8455f98ccbb87fec7c8fb9ef5c2a45267c14bbc4f7378c3cf0264feaab3d585c42fe7b9bc732644718aa4c939b157f349d58629795133afa675de62a93335255893a3fd0e7d1b1e7b9ab08c2e7eca865161788d3330ce0a2c33eb8e4a64c08f3ab2ac268b029937826e7a2ccf2f0a7572646355e027855aabe795a9a4db6ce7fd86fd321f28db1bfcf4399964ad671f6f353c3b9e6f4be2c79b9e53378a6ce7dabead48e7a1d4843cda921df5f6267d8283799e9df6a62c08af2921cccce878530f160a61cde29670a4deafab2386027cf29cccceab521ebf64e5594f3cce442bcce69a2c67764704fecfbab523ed49748e1c7e090a3bba70bc5aac02abaa459cc3cb37bce557b6459d697b969a29134a2a4c4445fbf325e430b8de20c4f146993e188bf63b5d8ef10cb89ec58d31257d662d4f722851426c10250fb7f0cd5910172fff424d6be09ea3e10c145751c46f8e8de023d215d73cf08fa4a68a2293f987738dbe433bff3bc9cfbd30645c71f3fc76e2c599be1259817a3a294c9cc802a669c5dd8b32709f2e6d0cd5910d3b7eefdef85383f655cc38139b74da45c09f0f4da7888b29e61b54d17b6299bbc51b54c86f0e7e0f3c4e24873ae03045afa19ab7236c623445afe35131e99cd33890c2609e18279b6fd183785111cf023afa786379b63aebe22bc2d1b4588990879e15e20baac6dc8d336f11955aa8d3eb79acc1fe37b98763c7)
(br 151
(chkN 8 3 [2, 3, 3, 7] 15 0x598de7eb0fcc8e04f67e6ab3b1671ad7f3ce8d3837cb48e150db1676131f5c69cd3799bdde116545de679b4d174e393b92698138b9205e2c0f38279b466d825c84d461559a18545395135521bcbe8e4267d232622cf3d653713795e0a79ae5a6ce45849d6d30e0e4cf6da71e0254dc8731777af7b8865329758531569f11278f117c40abc73ccd7767db69a3053fbe6f293238a429bbeeb6e29d220f9a8cc85703fe76c51f3c59a3e3a621c6424a7cca62a15ab69b9c702810a1edbc85c71def731eac67116cea43de2d0e8f2865c63cee99b4cf3199e633779baf3bb856df0cf8da6ce0cdc8662755f971bdc330a78de661a29e66a5e5cf1c7e62a9329d5ee86748534fd3e219d4aaf2d563)
(br 155
(chkN 9 3 [4, 4, 3, 5] 17 0x2ac4ee383115db0c13eea2ec917360a530263cc4853a31319f1024cc885a05b93f38e7eba688fc12b46cbe4131de0ae659ce7f7d6f1756f33e20cef7fcc488237f1a355f90cdd6f355918ffb475d2f96e24fb5979be85487563cdf5b41f72c399c6572ba04db391965099d666d309d8f7d9462f3ed9ca82bcf0cc9a6f6bcea67abe2309cfd9e70e19b09cd595736470c31ab0212dab2202ce5199db6fb39c4f5609eadb6bacbe4f20481f51f921273cebebb38f284c275369c3e3c50aa278a1c8a44518bd4acc2cc5ef75514f1c538ad3721982bccd66eaab9c937885eb95359b4913894c66a6acb39b08713d9b90a3928bc4e4098a44aaa4cc04f133374cedf580bb399aac7aa3fa1f6185ccd48e7a2999491ca2ef9e92177cfe346d794802f70f7bb33ca651f5f111579952473eee8ca3eb6704fc45788ebcce1142a729c78b0b3277204d983e8bcce6794374cc488f6da5ee198ca2b99c7f2beaf963)
(chkN 9 5 [3, 4, 3, 6] 18 0x39194fab31322db0cb0f4dd99b5e7e443898b3d3e4f43206da3023776c34a36733e21521ee7d9b1e6563c9c5172022ee67bbf7e40133f10859dcf7205a6fa3e4f43323e491b62f941a25f2595f4bbfdf911c15e2af47f47e0b788b9c45fcf024b46466cf561969b6c19baf77c866f10177b90c833fb71ee9cd5c3b180bfec4a74f24604b9835da4cfb7bcef82990a58cc78e7a9715318f29b17d85e05ec67bf1330cb8827fb1bf6fb9cfb22e37223f520cfed2fa2eba9fcabc46a3f19adf8ebdde88e58d77f60ce3fc782b3950a5f655e60a870cd8dda0ebabd499f1f58c7abde6f33608b6cefb9ec7abcce2bccee7dddce1f55e1c98abf890e4c14b15780beee55cee3fb1bc318bd1ccc2957bc806992715c7c0ccbf4de34c6ede30fa6667e9bb48556fa4c66e323cd0de26fb6157da247fdbce135d746abc57d104e53446644157d51988cf106747cddfceac099126b6c13a5e44afb7c221495e9b57774981bd5fc671aee64ab1baa78d2649e6b90c813569be31c756dfe55ddfcf9b4f1c0560d4bce3855955d8df8e1be8917bc2acdfe63df768fc67ed3628fcd3abc4d8ef8ef31684428e7f062d710a9153c616477fb670e3f70ea7578f7de63f045f55e14ff9c7ecf479c05798d017101a81f7c37f5d4837d5910af2bc5871c71c75ef689af257b892f1bc8d1bbc5c5))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup28 : ClosedState 218 (0x2000000000000000000000023000200000000000000000000000000, 0xfff800000000000000000000000000) :=
(br 86
(chkN 9 3 [3, 4, 4, 6] 15 0x3a866b66391604ea761e76f161b4bd27a4a73118f16933b058548f16c9588ec6f4c0ad599a9c9629cefb10fb8fea0bca956a743a1fb7eb0a7d9f59664b07f0f3675bc808022f4b3b007ac3a4253a3cac62025d2b508c526ad21eb1b73073c095c908b2de7ec46baae4d3b5d64c2b5991f49926ea4a844396facf74e2b40c4a84f6360d78762ed25eba7b21e7b42214e81085cd0e2ba74b6b00c10819592dfa73b300d0f2cf1cb63b00fee4c8785c13fed0f3b5982ef60f766062347d6893b7b9e730afecc04ac478aaac6c9cf29256b1235d48407ae18be84eb737ff99957797134d0b8d0c21433e927cf89c8e6e12cdacc5b0daaf1c0da5510baad1e01159ccd6966391e7615aad66f73b94fd08d880601f118ce88c569aed06ced11c9a49faf625493995d6887fd23e735a817d6bb54e5595c9a58a79318a9c62f73aed71751379d768118e6a752d966b57d8eeb4dd2d8134a6f912443739bbae255bfa889287373c969c407d79324c437311b6f3a12a4a3d9a3ecb729955696563d5b7057e81a7406b50d5)
(br 83
(chkN 8 3 [2, 3, 3, 5] 16 0x3a0cc3b4f86e25c62dda627c66e34782d2a14b761c0ea9498da48a4ec4821e9c9edd4c23da6a5c493c63bfe8b614d49ccec04a9a38d92fb41d69847d3598e5a65a11f4d5f19a991a53234a666e21274ff55f4792e741ad1ee611e2413ba2751fb71b10dbafd4b427e8622d5a9921966e3fd471891d3a38e760c499d39fd1d6186264864190e75fa9736075864efb0e407ec721b012712064251c849e74216b4139b29dcac42277f586327635a0dfa964e95862731d619092c3b657d1b8b)
(br 101
(chkN 7 3 [2, 2, 2, 5] 10 0x92d7a9d6c8416e5493a9ba7d87f205c8ab4112d56cbc22ad0fe112102961156934f20496763101008680fd68ad07c0508d826819f433ba428e06ab4876c0dc0c43b6d20401915680a490e52b)
(br 77
(chkN 8 3 [2, 3, 3, 6] 17 0x9b521754310dbc82eadbc6b0e9a6fd1b319780cedec6a8e3fd11cbda52c5684988adfd97a9d6c62a7e42d78b421a24b178c5573a8069ab754096efa794e5e578a79ed60d80f91f52ab9d4fd4d8d932a8519baa1b258962f12e9d8bc88f0068f79aa1b24d469d08aa5799ffa70b76ec485d40b58d53586c07ed60beab2a5817312ca55a25a11ccb7e44233e2af51d93b5166f61ac9c16abb78161f9fa2d3747405d562363f4c56c17934d6f7a5e57d516e9e4c0b6ab1730a46ca29b730249b2b48a34e97b9f90d2ac2de980cd37eb28ee018ec6803339785b05fe8b63b54fd550580dac658d019ae74095be5b0d00c1a1dcbbaa4e62aad9efc816c8d4818520daaf3fad29a01a74fa194e87d536dc4a91efc813b)
(br 71
(chkN 8 2 [5, 3, 3, 5] 21 0x14e98ca09cf80893b61938b352693b6a412edf14592e27de44ad7e7c29e3663a0e968e326f20277030a5e40c69f262771901a20efcc5a7376e232224c0d08259202236dda588c469a9bcdb736a96916863267703210c40c8ce82fc6a3b8d71d69b4b6e33ba430db4b0dd6a4cdb0f39ffdbad6987f126a456419bc90ef599dd37492cc36929432fb6069649d107cdb88c662a1258818ef6614f5b6decc362b3a18d6f1d52b524562200f6fc852061d08cce4e3434eaa9d486c7629ad158c52c71524a4b931292c8fa16bfd)
(br 65
(chkN 8 3 [2, 3, 4, 6] 23 0x1cfcf28fb3fe97f15d6a751d06f81a9d57820d9200c74fd3b968a788fa29f7166819f46506a4567349274369714a59d40ef2acc1bf318fd32d9ded6a429031683e00d2a4a5c1ae6ff9fa4d2ff5a414d5f9ae06e2dd690b3ca063b88ff7c83afd9b85206927d00c0357edb794efeb4edeb414953b00bfc40d48e8ac96d21a52f14da2dcc7d0fa06123a9bb8b4f9027cb4a0f6e04230ed4e030b767e401e5d2ff46dde59a066df8c54af8e846e5524a14819b7753e8ea6e3ae99d220effa3d9a8294ade42aa3a3c6b25cb5ccdbc90b926db816b7f9481bbf99e16ee8520f8a5aeb4dbc9fd0463692fd01bc4fa234a3a36e022bad44ba89bda817d540dbbfa09118ea5a1)
(br 92
(chkN 9 4 [3, 3, 3, 6] 18 0x626eadbd1fa1ca47625ca4c488ac623123d2e6b8ae4c6a0afb10314eeb4f9057d2e448f99f8b3622b0d8c52c9b9bff9252fe4d411cdcc524ae0dd9a57c5b578212f26274fa356dd052e2b897abc90ec6a44abb3f1b74fffd3733f1decc37e2fcc6803353cc6948b4c47d2931abd7088a4ca6fb1e0d72851961f3b85b3b9491ed93a6b0efcaae62291b0e6cfcc52e2c79a1f37c3117e3a97e1b8c46aa28253efb3a6532b11a9dc2577e3ba0f6f661880736478c5eea84ee5525b1bd332ee2eb8d6d729fb886d1f955ae0dbdc3e35e30237d1dc31b39daa2da89cc6c4416c0e2c03b3f2209cc440c039d4b4bd684ba6e373e1237548cbd5622931472d234aa628f71298aa5bb3f2660b548884fc927446c467e92871dbc99bd863b746a492e4931a753f0a7d30911a925c56497318c9a9fd52b526623657fe1223f23a1a06f5a1dfc411bd7fccf5bf2d34f341b9af5a9743e0191f29099216857ed7414ba1f068a6b76e1dfc0c0dcb401cbf6e0fa4926b36dc46d349aacfc36fa63b80d48898eea1)
(br 68
(chkN 8 4 [3, 3, 3, 5] 17 0x7905a25f424f9122308f35a40112d306497d820060b1693b871b6e9221f4624fccf88f29e98ee277434b691189ae2369f20089cd1d64fad45a1a037d6c5a54f6e097cbfdf40aae01750b4343987265bff1dc824f889f7ac82029631f2a67ccc6dea8096b11889f189686295ec97a4d2afce8da38b98ac4e80b757ffb8ad4a8efee297009274cd3dd67c6695859563ebbf85617b711db7034c446cf85aafc3193d797c4a11bfea7ccd4b82fcb7320dcb70bf9d04e984fda64b91b8c3ca38938bc9932918b8a64e94dc42f795ffe4b804acf2627b15992348ca8a402e225a44683113b004c851d)
(br 80
(chkN 9 3 [3, 4, 3, 7] 17 0x2fdcf84bf675a83c5b73c90f98b8d98dfb6e31536b862026deb47927d2f663715fa3ff34ad2b66dd74100d3804afcad6d00c6a0f915be4acb7dc59b16793149a480a9ed8dbf3e12e2f94b9f05f35ad75cdb92e358d0e52e352d9d03504b533435274e06854b72603589089f8d46c0276a66d80c052f13bd6db7305f6eaaeaf90854806abe42b98cebd9e447c96847d5aa1f025624798196e66a74a7d63b862eaa23bc5813e7ec12fc52e9b8f480413fd6e3e54f0a7d9b4e744fcd86decc63a6e39d7b1673a5600275a73d8d76e633af31612e56b1188d85f1aceb8b5c188da1f9d797153167e414faddbd9ce8de0c59810366d054e59a48fa62c7736e892c407b6978e757c87562f2127d719d0920683f275ceb895925e697aa92c922ce4a5d0fceb35ec2cfca75cc39b171db8b320b6d48fbaee22d6aa0baec443fe56a28a38a476173187cd252626a2fc32cf82873bb1f45f4b80352a3b7ad1cca43ec998d6ba85232c5e504633a1a39b1f71ad50436edf2a123)
(chkN 9 3 [3, 3, 4, 6] 18 0x519d13a42065a274b55f04f0b9df03419dc01e699a32fa108188d5f1c4840db4033b95aebacf7506140167c46540a129bf05472759a17c8c9d83d310734771ccb44ecbe021a0e4b404ea87e7402b710e68728404ee33f3124d0f988685a2fee8029700d88c64c47e4c167c5275d09d54469f5d06dd82035496a3441f90a774fa1a8262047d5b8abe44677b51270427734b78324ea523e866b1eb69a4ee8c4ee1a6a241d7cdb5030cd62065bc1089899f6d00a06a2c424eedd0ca468b4aab08ecfa5813edb10e6c46a93eb133ba451310903055894a4a88351a5b9b5f412335284b1419f6085ac162127733433f021ae2011dc06c516d369dd00d3ff8ee327d00c979b11f4c17e3543e173102bb367f96d1c96174b84e29fd64f3addf5d85c8ecf89047f312e7c6296313be9025df40893b0a4c5244959d0b5a60b52a5ccf81a0ad2e92536600edfe4c16a3d05c81a2b95fa0ce8497d2b2d434c7ae2446846e0cebf16b4827ce4258822978218a5a4d04a5b43962772304b7311b101ae60b2580891e7d618f9ed81877ff6defe2a26cfc89449b3124b69096c7ccdb24bcc962595a7c89646f61680166f5c97916892b006e64b08b8c7516cee98b124acf3a416bdb107dad15d88d835f5b101b4c9a982d03516e9f49d38e5f6e8ab3406c96769e8793b5625f47b967c4e9ce3e3ebab8d5f867e5a87d5f0b608943b7))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup29 : ClosedState 218 (0x2000000000000000000800003000200000000000000000000000000, 0x20fff800000000000000000000000000) :=
(br 83
(chkN 8 3 [3, 2, 3, 6] 15 0x36e64db891dff3205ba147bfe66f413d2099bb6686450cee88612e610e2e9012a39876ede2a8c0eeddacc789890c88a26bfca588263be914813fafe9e25a40ce88657c1ea5ddae35b8fa2449adcaf8d357e7749a52639fb42fcb298add38dba16e8a9715139b32d0f17a269d71e909b9da7da59714511b10e1e09adcd2976c7d36dc7144ee9e96b3496ba6e62df769ff47338ca396add2418c9887a77009ccefb416889f6f5ba29693b9467d32dba26b7fd3f409fee94be69023169edcfa333b161f4265be9b7410c5f123eda85ba18cee8956add35b992fa5ea70484e1e2893bd052928b0c529d4a276e8f1bab3fd8b420d6a448268b221ac4a191469133d3742c09deb7566d7fa04d26137a693ba2e7493c324d86e766a0b2a12b)
(br 139
(chkN 9 6 [2, 3, 3, 9] 16 0x1e4d404b501086d5270f96b1596ef47f29cc63f21f47eb600b5c47c790afd3ce9ad1066cdb43c4f9f7f588abc991f4508f139684a3047e585f8f8916f4b298817790f21e9791ed7adb9e73f2c2d813b32c874e22e6cdf1ff68d209f2421bff433fefd4396a345ed0250c9bbc42e7047ddf3f2e3f1e403dafd4989fbbc12e8f97927cf1fad9e82f05e6a8fc31430f88465a11fb5acb47d4fc17b177a3f024efcb4da3f1bd140f695411d52d69c5e7a18f918a3f51808d34602628ff685fe79ca76d19eade7f0a7db9181ad523bd0e8aa8ffd2a835aa822f47e277d5069d889d624d8def5fdad154c48c633a04f511926ab7a13f7a8f7fd6afe9d67ad50da9d8a14a3e8f4936945d689b9d6bf5a89bd7fda336212f47c9a2c39dae8f31f4e63ccff6b1fd08f8753818f5a3e4d96a7e708c9397a1c3f45a1023ed1265a6f4866c49b2d4b777d3816b)
(br 146
(chkN 8 4 [3, 3, 3, 6] 16 0xf205e1c5e5b1f57a62140bd979359e194e21ed24d54f4166230cc556da28c4997868e3e926da1ba2c8ffb4f83d76895eaae3bd8817c9e1893ed1e82c2293c36ddbc53f40b5488fe988fd97a4d0da8a31128c469c8ffd11edc28eafec5e985226214e8f46e04f9e89b9f188df0dce8939d2d1243c8877619904de88465f4bd092688bc9daa50c10f2de9f4c5b774f266bf4bd26ee88c3a5ac122a338cf255a6e466c2691cb04d2323541191936d12ef22b06f8994ef30f29f8b227a04ce39b498eedac40bb149867e4cf44677481285a47976aec4811a389e9a3067b6b113fc4aecec12c3292b34c15766d08c2387a2d3ba4881)
(br 160
(chkN 9 3 [3, 3, 4, 7] 16 0x8c49b5854dcdb88c07f604e280e6c0dc8f4c45d5c3285e4552308c3736a1790a2ae8456f3277a34d372ae0b54dac315ba79655b3421ac6ed302815a7576bf36a6d189bad5bba60361b29b4884d030069a2601b4d975700db6dab393fd00683fd00377c575cd877e5b30fdaa067eb58aa075711850060354118359d5f4c007fad68f93624984dcd413aa8cc40c4df6c08aa26b36dee9e52611e992667f9619f47b1ed655518adec554296ae24d3091a61407fa337912f9b799307bd3fd619122d3602f201a5edd657b62b615bfa0656813adfd51c99d45ed6813b5453d0921f915a6ded08c070545bac405b5006474609a2fc81097b79ae04da62e8a8f16f139b136aa26f625a706b9ec4cb4a73573e09fdfe845fd336a89bacac33e02ca37f13f21184da68a9b12b3415fb562c8e9)
(br 167
(chkN 8 4 [3, 2, 3, 6] 16 0x149fac412041442f36d1fac56da5e45bfb469c30926d05f6c4a408d2065e33e52d60536a1012b7da36c8cdbfd55b103ddbd263e4db3aea56f012ab6a1b5e716aa3fa00ff41efe9a77a8a3736a697a4501fe847c56d420b73d237ea0e9930f56b623488d8da87a532636e4c57228a6d48b2611fb7ba37430e04d29342949a1fd0eaf4fd6d6196c3dd25655dfa1f7f4dbeafb5a96b04288dc0c82867e98a0ce8c463fdb57516d2f4c547ae3b437abb5fbc9b4f53447ed7efb5af68c53412d301b0cf505d68c08cb70992dab2e02c1b2f17a4fd04c1aa53d7189d4aeba44b275404c8de53ba44a0b540835fd010cd8b233f6774e991)
(br 153
(chkN 8 3 [3, 3, 4, 6] 14 0x6b8ba379196061b931aced35d69344423038669a6c562328c0ba6ed90fc86b69a6c989d033eb4dba3b776aea4480bedf9037b70100f91ae2fb409fee7a789f6cd9a611c3fd193f8edad979864434f5fa7f8ceabdb112fb304eae618dd9714a4f6c7b7682727546d8934bb9f8dd1ed7e291dac6b54622f61df5a622317a61576f16e7b6dac2de4c44a433ded883613db82e23d3ca01907163df5c031b08e26b709aa4633a791b2dc7a37ddfd08c9b9d1582b4cd325c9bfaf307eda898ef6dc5d685a8bd69db46ea048982e9a11c0fb40f906de41448c0d3a97794d3cbac99dae7803e76c023676bcc58ed79139d05d36f6c405a276bfa23137668981047065102cb907a611bf6ac5a748e9)
(chkN 9 4 [2, 4, 3, 8] 17 0x8bed7919fa10c50bcde955b637e130d766dbdba2fe8c422834dc56e936adca11021eac6b456fed1b5e188f61a2dba7d5e8281d03fdf3071a6e1fe851fed6de873e5b5a66a6a8c745ed19469a56b13c8ef695a9351c13c8bdfd13ecdad76a183a22f905d476a7eb161d685e8995bc7e4a3cd4d0177b6304237180c53f469bda047de8980eb64db45b9ae2b2de3bfed5156eeb9162fc8ad1711eb7bcc9bb534f4f26bbaee7e28c166b3575eb493569e92f65e081893eeba3cd3ab46e73c9df6ce894aded35c9d1dbd88e0f5ae47264504983eef07f1745ad7df92deed2766c17f234c5c15ee8dd41dbd84bd1a301356ed8b8f73604d1e03cbf2792b08c6dddf915c58c7d3662261b7ceb513f28b007e4efb4031478fa0b114627da4b3a043d9becb2504ac3cada4713009b7fcda513e21e6d967b21adff412e57d89847d656114066c4c87e4cd1cffd91e1313e36adc8eac41daab5a68a459b047dff0f494a7f34efffef7fab4cfab1629eea3dd1817e27371d62e748e9)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup30 : ClosedState 218 (0x2000000000000000000000003000200000000000000000000000000, 0x800020fff800000000000000000000000000) :=
(br 149
(br 140
(chkN 9 3 [3, 3, 4, 6] 17 0x266c0613a24088bb7a3f34db7dac79c6d0741358a58aeb9d0252a2cf42762d348bed0314ffd29bed3825a7a8f9c5aa3caf638c7b7d4d2f15a068bfd13ab7c473a3e6d887eae8bac524045d1d01f3813ce8eeba7189293a0a62fd5d42e6003e242eb628f53c31b78368c388371c425d7d6dc7da31214f8834f6c5480a9798a9275fa72317da3a78722d24d321db6a635ddb162b61cb66ff26e2e07f2e83f39b9d5af7cef102ea64af6c436cf6a62dc580a2e4bc589ccdb45d18101bce96fd3c9dc73922e8d88c40649ce9c2de98530314e07162a41e9b114f6da99edc448246663c5aea93b024735181f78eb138d4ba254946732d94a1e9cfd21d6652b52e891770d0958259ddb02ef3ce8e80e6ccde204b980d2749c6e25316fd394a6c0c531942c4678d3e76dd385207c40336a9fe8c5a62c14f1ecac452531512d2f62b40d3600ff5172459a9a2c6d3efeb118a1c31b)
(br 146
(chkN 8 3 [2, 3, 3, 6] 17 0x36cdb7d9cf4713d8f2636d8a8df666e39d8217796e4d2546530e1276fe391cdb61e3c6c09e5e8786e4d96cad306c624dfd11e1843b1935539f58ab934701387f2d1cb6e39c78765c984be1e4da63606c4a915e97b9a147853a31a625a7ac128e14c6c77874e4511845a3aa158639e98b1c8d36218fe96626a8778655d3b4f46026a8baad663b9261c390816e1a768c84b36961c91b28c17fd313f50e3b0aa5ec4d5e84ad49d3e8f55429e23dfd2110dec9814b6a3d24524c74845266ba45519476693c32b)
(br 95
(chkN 9 3 [3, 3, 3, 6] 20 0x9331340d53c8f3573f25e229f94478901a116c24a647908cf682527e221c7238a7f15b9d09d954f298cc53b3fd38b296c8f29b4c47a52339edb2509729749d0f55cd89b11a2c4bf4c7d47c47b1dcfea2b9d443f4eb79fdbc09f4d2621fa72fb784e5d43d95668b6ff6b90f738ee2759b2936d361c5f69a6678db95661ce9b2f3bdd1875299747d6b89b9d23ca61a299750f11a111e332daad67c64c14dcf3f1a8e206154946f6930e2907b27dd73a3f6746a9a455d2ae03ed275f74d56759ed876687a71fa97f1050743bdec4ee9c7becb7a61b62eac69fee559d188f0069434e9e955fc4e3a41f8fd47c3c55a9fc4350d5b931a6f6699eff54e36a116cdad31726a84d0e9762c24090b25d233146a4dbfb63c3b68c0e92533cfd6929c3c29a3a7117fa535b107168a335dd322ca3252de9e19f6036988c5d29a3d964c0a9336d4c8f1280357d1e4d5e94f4c0ba70140da62f89d8a63787d879b63d40cfbf6a6ab8aa9567c447bedceb35dd30a6c7a1c492e93494c175600f8b49eda7947bf59e9b2b49a6af0cab14f4d67163601a7ff67fa7fe47c6a753d4778f2e9ea31c0d4fb72ed1803535b22d6642030c80d075a9b857990183fe6c282d9d239a68b238e8a634e8c24db1d27777deaffeb0dae55a259b03d2069aeed14cb647f10e7e8faff53d08948c35ff5adf57ce25d06bb4745a16bb40e6e4c0516a3db6b504e56abe16dee9bb4140c13a0f4c740a843b56c0c47a173c991ff4b311a9ed33373)
(br 103
(chkN 8 4 [3, 3, 3, 7] 14 0x9d052d48526352681a2d73f1190e992639f4cec739d8df6a982e3b1268429263bd33af138ad51a3528fb49a14fb436abb89ce77a74e46bb4dbd35b14c0ce4f12dd5738a624f14d25c6a360f726aa8e9c2dc687badf525c6a2da6833abc4ec8d56909348b6d04f10a04cfab5e25302ff14d068e4da532d3d50c9833e25373a8ce2e72bd1b26298539c7b0b4e2ce4db416f38cc7399c991d6fb7f42d452126c9dd3599364794c53cb12190b2604c2a74661c0a61a2467a632058b3b04d370c84852b5d)
(br 139
(chkN 7 4 [2, 2, 3, 6] 14 0x55f6e7d5d02b48971d31da51c7534d75a4e76991fe9eda3075eb269c2308f0a5b698a78688f1fce3b0b7f1fce3397873ae88c29b7ede78148e4fe6923a5a70214ecd57931756612812eaaf4a4c738923de85dd359fe8d88602da817d48e2cf4cfa0aba24936dc477a16977b403f85f52cd74b38734d2fea1)
(chkN 9 4 [3, 3, 3, 6] 18 0x25a43d94f4e5eb7966768f65e196a60bf17ce07de22ae89d5d11674f603ab8fd3d0fe177f49a921a1e96e3903068eafbdba6c3559dafd0697524fdd3b3a715a39fb57419ae8dfccf9db3623750a625669bcf04bce8f6388f8782ee3dbcaf4bc340f5d54cba2304f18705c2d5329e0d3894e1c6f0bae87f34c872ea988c6547b6a1e2ef1f7a1933f5161d091fa9a3d61f5a16ff424fd87f6e9803d327426cb5a4ba4693d6774d16040952f6af521fd26c849a121431fa73a8b7ae9922d8d3fd5e90f10956d0eab43e6c7121bd29ffa212587a3cd312cd81a8fd3275469769774cd314da40fbc23ff5a6a85dd3a76189a08c4bf44a8fab261374c052dd3f9e13ba74fa700dd3fdab24ec04d751eca4a018b4fa0eff5542eb7d689a7504d0dfd0344ce8ea0d7ded06f25fb49a04099d08625a54d161afcffabba6045d3537edbd7429feab48f118680be9a9f68ef01a2834bbc43ef4d66a62ef16511a19305bf464a9bfa29a1e24fd214561ae8519774e75c4a6db71a2f482d35ede00d2f114d0c9c91b0b3534d0104d120587a4096b55f54b3e7c98099dd230c2814984d4385e7875e94a87aa02a9d3c9004158693f7924179e0982d3ae85db343a6eaa4a2e83f92c9a12b))))))
(br 155
(br 101
(chkN 7 3 [2, 2, 3, 5] 12 0x1d6cb5322b132c6cab09f2115247536c4242b68c0d348b1923448df9926d784a0622c403e5d3ad1becc4946cfd491121975374c2db1110079a0d174b613dbe604a3498fa23e41f68dd79e22ba9bbb74e0b68c16bec91254d16ba365e9a6fa45323e9162792d98bec095)
(br 146
(chkN 8 3 [3, 2, 3, 6] 18 0xf22e8d0e64da415162a8be9817b5eaa27ec7dda2e8d4ffd1f9bc7404d1c9bcc49891a76bd701170e448a52613a66209f3ed3305c0bd569891da179331bd053b74f58baa30099d27a337c50ac6d9ccc5466a55a1c6c5624e9d166f8e8531b39f59563123d364e37c14cd44bf76e28499589316999e380ee9a945111a622f4cdf1d26e2b1758587ef9af4488815e68bea22de8a7cfb4127f6768c44ed0953a645052285914e74cf3698db17b)
(br 131
(chkN 8 4 [2, 3, 3, 5] 16 0x735386603453af7b96e70e7af388ac3fb9c23fcc56719207e2b0fe733788f9ff8ebe29b0de560acde8f08f3796e9fbfce78fe6dbbfd25a631738fd285e32ba8f3d36500746cbb74fc5a0ad49bc18adf691eca8d733ac1a898d69c904b893543e2d1bf2e34c8c7a918b46f8d1a794e7da0e99067da8d13555e34d9788e7536a7207c048df9c90ca06b50fe925a927f74fae494a296d9c807dfecbda04d59a796a8b8526dd38a63669c97945f308f4ef29256aa16e34bb941bfd89a9281a461146f973c7)
(br 134
(chkN 9 4 [3, 3, 3, 7] 17 0x7ef1007cc45a563ad9ee8d152463bf68c9224946c44c74946ab406a502e600b885b2cb61ee3416e21bfd049e68b5b3da2d18750512e7da798e615fe7c4468f15e7375cd8e74e3f56c2bcdfe21bf4e37c59cf11a6ce68b10fd6f137f825a7dad393a231f69dc49d530d0b0fd11b983528f506a9d28dc4ab60d5f54c0bfeaffa872660901939a82f8e38530b13a97484b83529486d463771eb823f555a27e07c22c2a3e042c2bc082d6cfb1b15e01851044e3dcfb402c9d282a8c050b5316a174e6987bdb138a7405ada349437fa1492ceb882c96905be63306c25a40e8c14a9a37f493a774d21200fce8c16f42bf0310f81f13b4b40d9d1c5295e29bd84a4fb7e613a4e06378a6f71602c97899b10e2c5282914d22b9ca745ad80a7ce2ffb5d163f62eff29c66e616cb0bc259b539fb16e2af1ce364a33058b8a79d0ba0c35314dd06e7e0be26d9cd4c9d8b1b7166f1c2d08f6a2d5233451142d88b63373ed5d)
(chkN 9 4 [3, 3, 4, 7] 15 0x6db652b05503fdf292a369258b1d48b02f2e61c76d28db4a738b1c49fe57a5ab14fae45bd8a69b75a2da48baa160c89e350ec5e5621d725285799e31db03698b65a2845550362169a14f8ac45196c17562d5622e8f2c00fc98c5a2e51364702c7515885a8fcaf02e7da3984b8c3993bec7771ed81de72bf16ba09788b64b1f8779b620a23d46f29253ca72709e0d568e00e6ca6f2cf095db3ae62445f223dcd24731ccef80d1e5311789cc9d88c515e46f8291462e64f7a138482ae9918811e66e51788aca645f2241e40d8f11599fb08f9d0a63a1b8c4062b3c53eb08a8f2be67938c42ea329ebe21bff3a2be83c4ee01fb0a78a0c29ce874af12b9b103bc574c9c41dfd4f1fb168df1dc29a369c7952299b51bafc4e6246214e0a695e14314af2519dc2713a40f6c2489a73118b4f91c80312cf65459b1169def8c18a5d20a2d82b9adf9c8368187ff194db169db8bf3)))))
(br 83
(chkN 9 3 [3, 3, 3, 6] 17 0x47ab4d89b32e338e2936474557c19db55aec746dd9a1a773296188e0efb63a428a2690e1958711589db0efe389d461b0276c8f32197f66c9a12a7135b87332131b6243a57d3afd271df329911bfa26b71b94e9b32899c4c83913b6ca8a56770cba51c56b7e658872885ccc84de8136dad86cbdca496d91f745ea3b752466e62f649cf6e0ae74a6db88fba3ab9c6d9c9843d596e9c1cfe891b14ce372257182a4dcc7127ca641b06c8e4a73241b15e5b31293a53b8b75fa37270afcdbf4ee0246e17e4e4d9dcc824ef99e3bd9ed826d8b9d38e63717e609373e6b60b08a264f2c8d45115e6269da46f4bc0a93c32b04b48c4088e8ab3931bfb04957f9e9d2f656186f853c7b34d84f94fd339307b4e4d293f4a4a7da0cd6e7447a1cb18fa7499293662931d16863f14db2cdb87aee9cb68e6da119b998e4daed1c2c7d0ba4d7a830e74fce2398f26e72d02e939d71037cd677484ec94bfcdf623c9fe8e9261721bf52f4251c5053cdceb8a4d2917b5444ec50b62090121a6c43423ec5e18de998e34d1d874e1791e29b14d811276d8769c92c404a719f3e8cd216e9dcf0bc53e3cd8a6fd4788f432697e58fd5a8121457e3e284bdda28e915da869dcc2dc68d5488b4e1631c9d9653a6dcc170e22b4c8e57ce74e2393a2d9257d2f171a71c13a6ffdc7934be346ec993ad23a8b4424e28b5de49d13750f68bd5324c4b4a2c53452143c31b0bdfd098d1e893058d692282a4da56a57c8e7b4e3346d16438666a0859595)
(br 77
(chkN 9 5 [4, 4, 3, 7] 17 0x1bd1a3697a29fa0aba6c5fed180d3908cff8da9c598de361ac43bd6c168fc7585f46510259a1a7730a78b5b659cec3016a73d94f97ce051be4016279fc8175b62adaa1afe6ea8719b5555b118a286847a204a2869cb6e61434e2aad386de98d2f73af34e5562b6033ddf3ba66de1d385c6d961ec34a328f4b0e9c2ae98d8555bd30153b0de68d8cbcd3057928a122c0aa3a74bc36c5cca94e62522cc0c6d95dd391cb6d66034daae5e0f86dd3bde56d49b7bc73feda9372fca10ed89f8a7145269aae0336daa2fe823f9ad3aa8c86f4454386211374db68a14f9ea72db2deb0c1fcb0970334ca91ce5560be50845c2f618d317109561aac5bca0fcbc4ffc7bfb6e9f6dddec32b141577947f42295779149fde8870f2c6cfd511afdb5e85e0ef97a9fd5b6185bad0535bd36573e9f82f0fe362d74c2da681b0e9c51e5c50269fabe34f26573825bad311f6e09dde06c5af5b73c7516eb46d4e1afa77516a1731ba542aef9e50c14513bd6caf0d3a88f4204f294fecc29f36ef1474eb5e434a284428a3300ecd37f41e72b4d6c9b73ad0ab74063fffe668a9a55d44a2da86f401ad873578a85ab68f0069ffe57adaac2fc41ccb55e39ada2cdb1ab2603597881aa799aac522926d3b0c0fec49781a31a62d94c48c8b77a2b26c351e58c42c61a9f9d5af6468342197a34426985e0fa37f401e9dec989a8dc305c57621479d6f6252a3023611e23e5ec46f0eb6346a251aba705e53d11b73f3)
(br 167
(chkN 9 5 [3, 3, 3, 7] 19 0x58b47e4a34fd4f38fcdb051ef4d34abbaf256c36c8e156d14d20694f9acc16f7e4b32d96a165aa58702c4414541296e2f4e8d25a6a8a20443fe68a1a2a027122fe6d3924969871b1d766ab0500c36f3558283a47059b4a23aada669f596a759ba234c9fd466dd6d216167efe38ea42eba255cc394582bcd6c3ac9690eb2444a8a38fe60a6b39255a4dbf37bf2518fd53928b438a33992d24724a8f6fcc6c0115929b1128d17cc0a84af0c129aad50635ea0d53a2b298961a8c13a6fe6ab512d305c5ea03ffe8dec38d9218724f4a5a5d40ea53f4f54514d30409e2a5860eb7312c33df21a1a80c9beb00736b5fd02b2fd2738604747493c5a80ff74c29d3691d221bd9614ff6c5fcc0a566e817cbd349276af58db890ae9aa96a0fef3758ac0c119e84d3a8fa431cdf53f8d07a24a7ae7aa9fad46f4a00cf4a5baa2828ffa05c14576c537279aa0971254512301edc4beba48e396987aa24bb65147237d7f47451fd69713f424f62a68dbd5d6aa318e6a1782f51864bbcadc681f0ab4fcd4b57580d8757097d56a970d41f22146f29d927a3e8dfd0f2522ea0066fe9259b4a49390cb34a8e00ecdd6558ed512f96d36eb0365ad454031dd30f5462a6de843e9ffd7f15e4ff8df4463c3fd71a6ef65a8aa8f45c5a9bd28133d3687b2fe36d294a8e683bfb984f6f9d0527f41217d0ea21cedd15246c9457861aecda2eb92b9d052445cb3992badea193)
(br 71
(chkN 9 3 [3, 3, 4, 6] 17 0x5da5ec14b7e402e565ef746248502f5b2535e8ea92f126cc06bdcbf4c2e109ee48534a7b97ab49ffcc6c055ee5e87f25b0a353031258a8d0e55a424b754de40c649207cc6c2a9b027a3034bd2536dbf78de57866eb49888996310e236b7975a87f4903bf19daa2e2108f1b2d83e7edaa28fd1dc24aacead134b342d8bb37f401feb4ee988132431330b7f5a45e740947bf455a39a18a9baa1eb8242d01bcc67fa20a6c5606b549e200ff5b40192fb3698cff47e9589878eb2b69e94a7e869cd7ed122913a9dc151229fd00d2ce86ffe07041101feb4eec684bfdbfd69803f2e7da8dd2a5b019bab315fe96a2d2380f4d53f40600dc49f898d025facff559669c743c5056cf90c2195bc90fe86a2d51196cfa5f4885281a95aa1bb73d0b6c4a60d813c6a8b804d3f8d5a2fd1172c092ae2d354f46949aa55b54a29ecde2877965b1c715b7eb5f989b42ba6a8c737c5335a5fb6bd713a241589db91c87ff4fd0af58d1d0b42a034924a8b1fae5a9e8032b694a00c3ffe4e0da5334dfe341bf8bcd29487b73480f751c16baf494508ef23db749b3035b39215eeb4a52480ccea813a98d9c4a6b64be5bf31989d1794ca82f97a606fe0fe272b548ff2c363bc5bd93)
(br 65
(chkN 9 4 [3, 4, 3, 7] 18 0x73a8d6d14946f31c6f7316c5b43a8d2bc9cef63d8d853e72d9970d649de02362fe60a6db730de383daaa5a316dcc39fd6bd9cc6a372fd31cc2e147a61b03ee9d1c5e7e27ef32f1bdec87518dfd72a0b36ff2cf5e4be1c2ce5f942997cfc92bd924a66231ca232145831171be492fe60b97ff25c9fc6bfc997a1ca8d885e62a799b02b96cda5372f22fbcaf0c34c0f880d719d9b53c29214d8ac0c436a01a9e2b4deefe9546206a788c57a4699cc039b53ff4462b69db8ab6ad23a18908aea84f53d36e621b5bd16c532111a6d146c495b2b0afce1805e75ba578efc588ad8613aa6c434690361f91e70c176e2561bc828e9e422e223aa2af91b24e38ac01b14ac3bd35248ef49175ab0c1978d3f2ec3638c3d7b1e48da296a945b2b1faf22ed357ae0ad6c6f4909527885646a9d44ead95ea429c72df98d93)
(br 131
(br 147
(chkN 7 2 [3, 2, 3, 6] 13 0x221bca8acb211e884d26a87d8625e366f4a43e3569f7c00e5f8616a9fc9069cfe557295b05bf27b1f815526a4a3d211e554d6f4492525c7a07cd50fbce90cc9725fd61abc46a4c3c92b6f7c16fea90d4a79e14a4c6a08d823c6a5fe4884a8d16c93f48d521c7)
(br 159
(chkN 8 3 [3, 3, 3, 6] 14 0x6d212f1b248d22623298f139851712bf29ceb4a7c46345e46115e8557bc424c43573f19f73fe22bc4a2f2b78fbc24e93543eb79d03a0387c468bc890fc931fd9b0d41117b89187ae3a424c4e262db8482f2dc266c5be99d02f4a388182a2f332dc3e0bcde4bd662a2ffa8f08988f4ef817889dfd2126a378b5fd093103dd26b3b363f61f1a87435122563c457a1f11c67fa621234abc24c4ef37a3c3462398e62f1523055de57854de0cf89579ebae4a21f955643951747a1124f4841ac931c2e4f09bd16b9427f4474bc2a242a13fbb7006af15ffa1259e3cd86a170943e3af0f85d6bfa3a11e140b874df2395399976f4f9)
(chkN 9 4 [2, 5, 3, 7] 17 0xebbbc4fd8b5e1c6349fad50f8a29ff96a4fe3427e5a17fd05397968ad231972d75ff52e01ff2e3583c43575c35885ed9c91de0b8f6f5372353603fd18edc65c0d251a3a2f4b74e51662455944f32e9288f56a8d1ddbf273a1f5a9d765ce74dc95aa5dcfcc365c3411ebe35d56c3e85fe44a87d090f8d51f9d677a51bd884611eccad232b7dff21ef4a0a6a27eeff43ec56c16f9c345e9a9887aa2cabb6d869d6fd8df21f48fe4c5af8aba8b34715e785af592e24c4950e3b99466b9862f1f51a1a91415107d03f7e511dad3ae245112fd6186f93c8f32448465308f247303f2d7deba84425498e870288fce877529510fb86492a6d34d2f878ba1cb0a8132557519255a82c54c69b29ceb48c62a407cea514d88d894dbc694d94d24a45e6bb7f9662330e4948b3ad416204dcfe4dbc2d56b5ff4c30930d14e6c431f4cde619194ff434187a62e874bd4d094435515346928214b8b97a8e2551fda78068d519be27bc53c34692987fa16a8950c68a292bbce7e4bbf487d876f06b8ad843867784e584bc401d125b375aac16e1a295378630f89f81b861bd08d71d1e0745ec702e4e1fc1dfefc5d8e8e26e882e1fc0f8264ed944172d412886cbc3ea4e556c6f91b)))
(chkN 9 4 [3, 3, 3, 6] 17 0x584ee6b349290cbcea35b438b9945b73519ec178747248de1d094bea8f3560e7c56c25538779db21f7b1b6946c21d57e42c8b5b1b66ba980a9e420156f124c58d8a6870dbd8bf986db9e38a625fd238d836f6556d847dbeb329555b047e29443f66f6372fd300085e517f2a34bc39f6ca42cb62dcbfcc51e51bf4c7ecbc4bc0c05a5eff31bfb007946f51a5e2db98b67387007fa17aa0e6946dcea32a86ce72f47fa621c36958e43ef600437e79c94b67b06e1d462fe736059cc22dcf1cf7a435ef65bf237fed2871b171e5ec28bdf9452d9cfcc0da9a29cf4cbc2d8d9cd47a654157bd885c4becc53087fea1f2d98cb2f75c9ca90eb3f3419946597956979cd80325e69b152d4880bb6cab37da6e5e6579fbf2fca2928f7a2c2f460297966c4840f7ef792192cfc970177d92c7cc59b125c9fcb3312105d565b932f3cc3951b248885397a48de04b3420068aa7ef69f300865b3f21b9790952bc3)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup31 : ClosedState 218 (0x2000000000000000000020801000200000000000000000000000000, 0x2fff800000000000000000000000000) :=
(br 139
(chkN 9 3 [3, 4, 3, 6] 17 0x87f3996a83a77ad80a25afbccf310e4b765b121dfbb9d273bf1e677c49dfe3c328e1dfbb87f183b5dc381487c2516205515d0c79dac62b62285108ce1cb77a647d512891c06332212056204c382a88678f42195a874851466ba4607fb9d6f96e2af9c1fc8dc6951e2d92b087a5b7bcf787fe2ff2dfcdd2de94f0efa769abbb1ce95ef3ab9ed600cb6124b5a2d91048f445098d102bfda862446716b0d68f6dc7167c4d12490c7a7d08f23237b8feb07547539914e6508063271a4fbdd60778c65e775d68e3e75d21d7e27557d66638f6b1c429608911ee375832bae3758148babc865d6870806019de9b938ee65e326ee31cfcca3c8c253b9f4414b9a256b3cd1eb627583ebbfae9c06c0dc467ac23475dad89b8cd4e649b93c39564319e3c2309d27eb030bb27eb57c4ef588dc63a06a46d5050a5bd27954d628e95b5e848d7ad80c5be739f566cc73ac5b57c866ea78782dde82a38de4235f7a4bce73892a86faeec3be248e662f427ac77ccc6f3ad76334729d96aa1b05438f26c4da39ae6e2d9cf365fea765936cb21bb8713084ba86bb38a1e5b9f6f421e271879f4f27a692344a22786be7139470de8f3451f9ac6fbb45ab1cf65ba956ed4e11ea910f547c8a38ec41238f3b1e89acaf34bf4f50c395)
(br 151
(chkN 8 3 [3, 3, 3, 6] 17 0x1c51a751870e16fffab776433b85bbb43be8b62de5e8da263cb62da1826ed971443557110abf4249fb2f2f16c86bb12b0e5e1fcc30b78653a22bb1ef510faf2de68ac09e1ddc6b904d7a2dc390ee48e252d9de8612f37f8dd777a400d28bd4afa2db92782aec84d2a38bbda8605d29ca5e137724ab093ac579dff6667da1cc8334d0ca1c8986e3018688f63c77a1ccfaf46281f84a1f8ec2293d5ace5e87478779283fe2718964a18668a72fb8f15fe53171dddb582e2378bbc2522afdd712cddda16d2ff7c09ada1e2a2e4f05b27a50a96d9fc5d0c2781ae3da0ebed1137cfe8fef7c43f8d6f8bc38ef43d14e471a551d23496fc3d2c9bb006ad26a28964f10aac9c7f44aa2c4341bd37375dae8f7f13a504acc374b5d5)
(br 145
(chkN 8 3 [3, 3, 4, 6] 14 0x3973ebd051de9785c5a8afcf24fd02f974a1f5a195c7764784f48a86f932863b92a036505e7bde28aeebdd43d0c7c333571d6b5acbd3ce114cba1d612890f9ef2e471a2170671d8f5d6b494d18f1a4d31f08eb031d31c8f43d6a7da1a1dc9841a61ad234eaabaee5174e487240a02d167f87a1e5f4e6381fd776acb8f7f86cbc3809ece9f7e1d470643703ecbfbf1de24b51dca65349cdd9cec78282f570f31e1e5e31d9ff0862435e59755dc90ef2cbaaf943bf9d0ecfec712cea3e1208470c7aed9238a5510512fbcdfeeff4bc1d77627e70fe2e0d4491fd341747f3d8763b5a1)
(br 163
(chkN 8 4 [3, 2, 3, 7] 15 0xba2beabd5538355d4d0d63ac40b82cd624c50823d6fcca39b38de69bfb188c95220e75eea6532819970b111dac23cdb09ad341ac3fe563a105b27e569057d9f776f34dd54a00dad1a10e53d1108e108aae4d6bcc3431422fd892eb488f11911573560a91559ac08c6e57138b5b16bc55c53598a6994ca3d71392a01ada1f54a22a579376b1c72a50a911945774f50999a51f91f8e935360a855cfa57ef9da7287be579d1f09769b63b29365e15f0196f89ea75bf29cad872c5a52fc78d043c41b5fe06f427526cdc73c7e5fe37ca8566c2b7671c3cb7d6eaf935e16c0c85c81627a352f610b7af73cda3822dfee300e6c3d11255b5dd539caae70d2ae1ff8bfdef3f50997c33d6b13)
(br 175
(chkN 7 3 [2, 3, 4, 7] 12 0x134f4448e0b1d81155d754675cb4e55dac61fdb888a8ca24313624d6a27a51224e28911c7edaeadc8e554555d51ad538065d6251394d10f4d8ad5058ac39fbc722261969c068ed2721726f1c4fe762895138b3442f0fabe43b0472d10447b6fc4f09f0faa1366ec36b33)
(br 127
(chkN 8 3 [3, 3, 2, 6] 15 0x17caab693909ce44721dbc057bf4d84b249ebb47d791af7b5e723dfa3bdf245c0fe12a39cc9e75b4bc4a1be024dfb7e55b3916c4e9bd216d9649c937a61f8e32ad80aeb2da3847aeecacdd794472dc90ab911a0673f7566565d6a9788fd216c0cbbd31a0923b4ee84b94afc23ac296e48b6bb724e32d112fabd24a730fa7194daaf2ae9c2de587b88ca4f16e9ce4394b8f1a2cc951f49d827adbada4039b00e9cfb712d9984c53f5b12d38b612a76115592785b037aa8b4851952dd9387a1850f5f9d7fab5b7e26e37278c3d69b0a25bb87d5)
(chkN 9 3 [3, 3, 3, 6] 20 0x1969cc4a70893cd6091187abc13fde3b1bc0337f91d6ff1c2d81ebce4716b638b88eeb1d72f73adb48ebe3641f8abc90193621f5e910c9755c43eb5b16c06d2c4df13ad6bd1109ea7e8fc256a75ebdceb60748a7749386901cbd87ac22bbb224f5890465f66630faa00c6fc77bcd67bcec391bea7b4adebd0f01dcd220186aae3ac4e07a475b8c8a9eb30f00d0f691d6b7cf3b55d401f13924837c0c27a7e7eda9afcbc1fc03d7bdf0dfe75b0fd17eb7bee787d5006b68788f9c8cb8b5b14d0bbf7b597a0fea81a760d73a224ea79c90f48ebd253dadb42a9ad5c1aba027aea86bf57af9cab8f0f42018324fcab2c78ac7647bcc04734c9850f2fd8ab95674f023f65bca652b3df2d8ec57549c38d080df7961f4e9409ab6951ce45b22929ace788884ea3a5113b6203f85cd63b4a22845d2397a5bd25ef90e5e23281b4806cb1a09f996923ee8caef67f7bed38528fb19514ae69c39e255c8eb7846a5f2b0b4a512b9a702e954e84f6ac726b16d88e69da472d7a48069a426b3d0848f57695bfae16dcb49ac3405a384d5bd1e9c12819372bf57dad886b2bf9d2f43c44a14f5606e410d5e0abba7472211e6d76eb3489feb6bb07ea7a785af5accbc6937e9e0b87f3592f759df9d878d2f7f6b10ce888ac9ea8984af5111291c4516f40b95eb65d0ed2b5a8b115e6235b5e947a229a1c5acda5d4a846d1e80d6fc4e13bad6c0387d533)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup32 : ClosedState 218 (0x20000000000000000000a0001000200000000000000000000000000, 0x802fff800000000000000000000000000) :=
(br 151
(chkN 8 5 [3, 2, 3, 7] 17 0x7b7bfda8d2ed8cd647f9b701dd803f527807a475dd9d657c0624080612d3246b5d8642782241ad6fea10afa490892eff423c8b18e827b484f384e89e71d047dc9aa15d11e27aa80b120c31134dd5a09c1abe4d8180601b5ee79d53c03224e0d67508d7fde9b23d503e819d112753c76f528bb2112d2430c8490d76d37a698b0af63459dec4095be8f6bab05dd262ef3dbf49788f157184bbd8cd6017a88fae94ec528bb97a9c2eb198bbcd757448a4acb8bb4a31f68068c18f7d1e8a18c0f69cf73d19b3da591fe9211d2e5dbd7992fd255d241d5dfd315b)
(br 91
(chkN 9 3 [3, 3, 4, 6] 19 0x148c0673e0bb75180425bb236dc542625e39b8036a795a98f6f4413bacafd5c01adf90140dd4662b69d086a875199fb18265b07527d5214a8b6a16fd2d541b2cc697fa129a89fa1f694d98c11b19fba61a82d503216d66e6e3a86657d1a03211e9ace8fd35cb09c0281fe86bf75fd11abe09d2a135ad095d44da50a97bd15427dd40656a14af2a31552a5834e771eea9b8c61556a3d21f53b54c6b7c25fe98e6e2aa5ad1298e6ef434def4b8d1f500347d109ba32525996909c0d8c18e6ecb32142527bac6dc9e030ea96762c57f487d6a635182b49a6f74c74a20aff3d500a9c747ed54da5a545116ac69573aa2b49a52cf42ae0f1ce795a1d8d740f64fc97e74a0872b1fee7c74b045f3d5cabb9fdf47ec74aa30f7c39cfef83f77fb3fa3fa8c8f47ec74aeb547547e578f4a343e3f3c09fe9b9fb4a50232bad52e68f663095d74ce81096a33d1ee34c7e70857f591c6f0996ae2c226f5f13fa990b60613faf8c879d74e4b31cad3615ab61d8c6313697d46313a6e084e754392f0bd827f582327c59362601e98153626f9baf95e25c26475a531f19465447f46ab2d99c6b1)
(br 181
(chkN 8 3 [3, 2, 4, 7] 13 0x38d0ce4ae3d851c7765d95a2d370e15cc6ac128d1e8d4193b032f64f761410fac4e3c05830919d59244b93bda76de890eff4e3d219769f40ffc6b15bf25d8cc8318ada086657a6308109d21c1a779bbeb39d7716274e44813efc3ac4c84e1ad7625c802e4c9571c813eb104bce12b4622ccbca6c060f6541516646603a300f1e13d165dd38ac79eb3b2ecad580af0708155cc2ea3cc10d1840ae904dffd858916e3ad876330855fae083413f5f1a0d88c447abd383a04ec189277deb21f63e37bbffaf54fceb53dd8184f18f80d6f9cddd3f3810ec64e73091ceeec35e4fce190d0d7c6069d0a5)
(br 81
(chkN 8 4 [3, 3, 3, 6] 18 0x30825e1c73bcc95663a5a8e749d218cdf43372c60cc33379de191d638d1560cd5d382b9e2b31cec2b63c3b183be8d8f4fda63a8e3789dbcfce353906960d6bc11fc2e707f768404fd77683d7a3f8116f41f5aac878d781273b53916ab758cf3bbd28094bebcea43b151bb4ed63f95b0271c2b479621c4a4a9c1dfe9bb4390e4a2425c2140825c481495b0c60596960508c06d205d40a724a1c819b8bb4b3acb4218c492c9403e7f5a1372532cb8879bb6a3eab9ce05889b2726f4c035bf21a6fac41dd809e6f4a814c6fd8ba37b2d5e43af953bcc846aa3125690884d7f4e341e93d)
(br 191
(chkN 8 3 [3, 4, 3, 5] 17 0x24f4ae3b4298447f84295ced03793f68972ba9f893b748d62be1a303beac20aef51215f0f1812577193beab539f0dea51c7553a8304b9d47ef4e3a4554bed0cd0e9d1d067568c618709664ec32f6725763020e7f540b192801a50bf818d55c7a2523f713b16ff5ef66b2d8a363a72b8bd023551bd585da8bcf2469c19b4a7327193a09f56110fa78c08ca8d28eb271519b8d4fd8c34a7e0a38e1f63024cc03bd0ccaf46935a39d1f33f4bf81f51816d2ef6a2256a43b195ca77382b897b92690943a892c15cf56a8d83176f6e312cf6570f67aa3cf7a099444b098cceb435ef7da8d318f4199ec4b48e3123a5728c7bc796c179c37c8194bd62df3d4e19c389546ed3bcde3e8cc4a6455ec21cb78f8b7da8af6a335f3b1)
(chkN 9 5 [4, 3, 3, 6] 15 0x1e6ec43b3d4e05d7c665184a298c9cc85199a0c4b5f0cddf5864275d88f83bd0c6bb83199d8b04e95146626288683d13248412048abac2086978ec654a726d893612332dc4dc18cc8d1e1df13ab7199913d60642c1c588633d305d76f3f321d7b788f425f1f049e9ace3da06f42758834c8cced19bd0e58b6833da72043b4c893d0c8cdc5f4a82ba583d4ba2a7e3521d778e0c9563c150ef6639ec2b36ef8a32c2dfdfa72582fec6882fe9ff887bbc51f5e393aa2b69b55e2055115defe5f6847e54ee12e665ba8a3f12c228e3ffd3d083122b8105216101aad62c267ea7a238f1ef7ed78642827a5d6fb45b519ebdf900ad437d3ade0909d512e0fed796f9769c9625c5ab3ea7e84ca67cb657d76a87224e7f840f18aaba068854fc575d51a489322d6a843c7fad2da0152ec20415c09d54fe9ca7aa2e80a5c1a5e7))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup33 : ClosedState 218 (0x2000000000000000000020001000200000000000000000000000000, 0x80802fff800000000000000000000000000) :=
(br 143
(br 133
(chkN 9 3 [2, 3, 3, 6] 17 0x364147382dee5873dd99c22ec077af2739e8060463222e1e8093449773673e131879ce7879eaac3a815a819561bce863a1e47ac7189cdaae5fa42acca3c2dd8dd6e30914cf64819bd535398dc60641fd8a6c22600fad25c683020a607d6c20d89997f7ba06dc7d61271fde9471cf5a00d1f926205eeeae0eb852f2292719e8e7229204c749ce04408ba131a72d5573e88836262ef9ca7959eaee986799b8c3ff3bfeeff33c38f9f2bfe933eec64b26799985a576ba09ff1d3910e7d77a488bb369193ef17645af99e32e355c1981b183d335dae823c671aed3a68fbf7cf7c15b42e06e4f658bd0345b4eec595d838790f6585e9c73e86029d368f7c4cf4bb7586e07a79ea843f4dc77663866de8fe1204dd8c8b853a3fd1f76e35bf6f847191198a7e3e70899aa5bc21fcf762e43cc756b47388cbbe3175bc7191aaeb156c4cce87bd7dc6a7cde5)
(chkN 9 4 [3, 3, 3, 7] 18 0x3bdd8ecbb1bf242dfcf7714a71679517ae0c8bacd162ec5c173b970462a4817b7e8e2605d6ff299e61c945197bfed22bd767f6d1cf360139e2adfa5fa5845db3c56489be747177856f59e53d8796f1368e02e57296f8a0ae53d0ab9d1e1fe4054f3c9071423a717cf2a90cc62cc9fd1ccf00b5f5dd183f08e1fd68ec2a1759cbc23950ba3fb5f23fdd827959b93e447114bd6a9226f626d7461cd82c89f69b0221e0bd20332e387bca1569238582fcf8473a3b0b2f7f8b34d87ec79271cbcca9b8be4634923fc4405f6f315562e1c0ac7faef0a6c2b42f081a0c62695b98ccb06742a7b75df487791a7cb08580523d28a0321a2eec0bf9452a442a0b08b1ff382ede39fccd9af6382c5cf6ac65e29a51597ad067bdf689b9ae5e4834d6cef9eb92f0182ec392631e60c139b198a049798c630ef1321cda0e2936f203194730e4b4c88d845dda6d4e87b8d8fce0fce73b0e337eee5e04f4a1e034706e1cf8f99fc36167b48cf69ed9210eec2a8e325e82a2c8724124369ab46d3cb00a3fd85964e863e7a1cf7856f4904e5a38b7f900887f9c20f6cd68b82dbd812cee9e6de0f654dbe70cee518f0f1e855d711e2a9af6219261d6f63aa012d888a85d3d1748f3d6fd333))
(br 147
(chkN 9 4 [3, 3, 3, 6] 20 0x5daaeaa69b5f191ef6b03554d2c8bd7d01934da83bb021534d062b0487257132e425554d7125c25bd0240ec81bd9c2e204cc5dd3d582587d573c268905691a45e081cb228bacd72cb0987ea5d301b9e8a9a0afc20ca3d5d4fc46e9a5e9a9426c38c776e69c2eacd8d96330984dc9f49ce26032772887c1b0cb2661fd280373aecd3b265c34b4e0487250b39a951416df06695151e3493a8f2d509ba669812366e72aa00aaa54555ae88d2e916af344b04ee00e984772c6b669d98c6fa36440a6651ce52869ce9a73707f5bf4bc1424e52fbd154e018114b93b0c129a55c9bce26b9c03c31a77ad27377af2ec3fa504e2809d7b0dd694cc090e087d9ab91176c65dc3c5d334d4b544d35e072c2f6aee20982c7c87668e29b7a6ad21351f0c55c9c63f57bd2340aea51b92017470355222ac38874711f293806af04e9ad66421c0c0806d7862bd0f250e7ccfd8e7cc81b9c2ab34787094cb5b917435994184f8695cf130459514c845cd590ee25bf75d8e04d366aaa1c4769b8de81de9dbf13c0a54506989274ad6660185b8dd349550c7dc818e58e1c5d6992a4bbff23a1d56f46d882711634384e1ae96ddce1d2cc863d11c33de05f291c12e6ed8704aa08f890371bb21b0ef46b71298df30d38cb4e532732945d08fc349412ade8e4ca573c4c30e5494ae2630cc3d5887ab14dc5d6d32bc47aea5331280bb7c94c79a2aa54788fce05d2c109d47554b246c490fed3334878487a9ea8c7e4b094f54a70be5bd31f75d840e5a1)
(br 151
(br 99
(chkN 8 3 [3, 3, 3, 6] 16 0xd166f5a4240f8fd226b66bacbc2ae26ec861d20e967e7e965fb0409e7e358f9fa9b8065b1209ab9a9ef57fe699b7f43f56ffeff7cdb3709bd00c0d6f78fea9f875d53435abc5b0100b5806d7c3cbc1d4cfc0ebf8356ff786a9b8623789c7f4240c93f1006441bfa268935690457a6b5336e18242981e1b4813b177c62ca1e98b2649d2bfc48642261fbcfce96fa096e9d7132725eb8be9385932b70d765877b5655da5b459e28d02ba1b4aead07d77e3e1a1bffbd1a78fbe84ce6ae06e731a82c7c0b104757fe8551738a52786b0ebb978fd3ecdcbd1a8934a5f782f6cf5fe5e5fff0c3ad996c02269c47c33c9e1294bd014ecdcc7c13d9f1afac7c8ed0230e1d56fa59438240aec5)
(chkN 9 5 [3, 3, 4, 6] 19 0x4f6902cb8a2022628e4f653dbcb7e5dce239cbd4c6045b6913fee4471faf6e43f8d13f8d206b2634b8637381a6d514efda204d1fb097d35716b4ad1cf86ad722b8cff4819b94d19f80e98d34cbc01b1a8867e06dd69adaa0af3526d680c5186049a05fe8cbd0c3843950dc8624c60370225f4b37191afbfa1c99759d6c61c89599f55413446e062890c87631201feee8c7cbca30e167450f2f55cfe71dde90ebe1bf68986fb1434778fa46feb9ca7126372098a2ed29671687d2762df6b6bcc68a1cf90362b8929ac554af277b2e518a256b0feb40d096bcfa47c1963c09f68873443dd128d5c53bd97f3ce06f72471c85806b63951e7022535e1a39ad8d027ad8f35b6333f036939aa55568351fdae1c7535ebd08fba8661fb9fa35c51fdac2bc9e052a2de41be35e61ced88b2bd4bc864743a529c46a501978268f44e72128894c8aa2c26b33ee188ee761fe93733349298c7402c5c87799e0f80a5e2381f4bc1d02ea09d6cfd72771a5d6cc72f31b76dd21d5ed103015333b867456c4bf5107c53ddbde97c6853dd83eb3177fa631a1f8af03e97ad92f02e74ba601a1e72e2dd289ef4bd37ea35d216d35c443d36c92e1d52e35d37a691d16f43fbd89a5768b5913fcd508d32037518c11cdcf7d35d7c3348e8d24f7b447db198bec52207e8d55010050e4ae58cfb4e88babe2097d8a514bc27ff4e345de90209d3fe69a6d511acb991377d83e75d3630b2632ffb0f2ef5147df2be362915d))
(br 155
(br 127
(chkN 9 3 [3, 3, 4, 6] 20 0x6392827a767fc4fd6a5af11c76794cbadfc2464c44fdc8a36d2d91cc7b716d956bef778fdb52cce40fb2b2c7207fde59fa818720d01b2e3732ce5b4c7b70fe5e80b7a63ca722ec0c7203e31c99fe806117d0069a0da3c321ca359e52501d327d8772c4bb2cc657794d7d76e401be8ee4bc7b78d16cc6e222ddee4c3ca09c6606331bba10ef677a8d5e1deea4a87631dea30c7aecb8dcc74e1ec3f1f6a3ca3731c3c7efab34053543a8f2b6e1057d9ad9dbc4c6c73cce224b35b318c3b3091d722cc15d419b15b16c4861c6e3c3e5025c828311d093395668c3aabc4bcea3c20402d9a2cb3224e0075fb3c300c8ee761de8f7a2c0c4487c60dc73f169537559642a8eef480a87470b3c333f2b68e5961e6563064488d6789664a7530e1d464da3f4cbc71bd191dbc5a44827fb75b8cee04fd91eab75bec5023d75b11a44e58423a5284de2e7ed1358c238e05b272253a69171f96fc74bea26887a6a3fa1f110b6aff39efd3a5e9475d6dcfda09c70cd8c0d5)
(chkN 9 4 [3, 3, 3, 6] 18 0x1a6f7c5813084bb586b9fb881f3ae0daad78aa72619d1947c196b0d4d09caf53c7dbac4ac9993a332193a3303bd2c869c7faf2d83fdd8ce0814a613ab89768b19391981870af8b43f3c721925a773c72334189daf02f666976019ac66d3f79ca689a9daa0d674e58555084d03390240ce608665d81b8d06731a430213453f4db78661a42076c875bd6339f4d21f5d029404be3e960c64e466040949f5e5b0242b7fbd4eafe217b1a4bb0ba9c505081f06b7a29fdec6b0d8534e7c08eb4ffc1fa9d56af07f2dbdf5bd8d148857a9f887203114aa765c594a5d7ea9f8a6879ebdc694642df999813b1b0d9e6b8b021aff34a861c5192b5e1a1c69761a51d694cce7cfb16047bd2917b921af89e8f99b0c1a1ad5e3314f0a6b198699184cc6b7297c08324f014581a72036b9d0ae0a87ce319f5c034cc480c086b0dc37d1d49d138cd288b3219a54502f64e95e012a95674d39b9ca5453305f10718695dac1ca3fcf5e2cc0c669d71195b0669b738e190e4666494088d57f161d1c395622c743aebf69614707e55a6c05c8338b75e986fa2c75ada2c9c64b799d54a45889a550d73f110bba403120439d78752e9904e65762432ca0187f6becb48139c668ff9e250ce1ed26b33d1fd5a3cb))
(br 159
(br 99
(chkN 8 3 [3, 4, 4, 6] 14 0x34aae0100f10d5a8d40306a74097d031a27449e84a05c403463d871efc68f5466301b787a3b47a2e77f93583afd2e88bbbd234c5b2c3f38d16d319bcdd6cf17b95960523b5feb8790f8cc65efada51da247a253e96d474fdef9c2f635284b571d77aea6a34dc69ba517a4f67a4694a5ed1e110f9b9e464668ba363c4593d9d910f692da5129e88fcf72c2913f4b3cf9d46dc2c7cf7d0e08dea1e1e6b13773f7bc467818d38ae8013355c46356c8d07411bdfde25d2edc757069a887dd8c8e4961c2a4a228b7b0052805ec2a1a662344974572e8c3aeae0d014a0ad9b9634d)
(br 127
(chkN 9 3 [2, 3, 3, 6] 17 0x17137b2e7c771c71feebfd117fa5b8ab4d98a3a56ff8f12be875beacff44ba7ec035bfb75a56c69bb23d9506320b1affead8522089382c22bff8b65bef466e32be0228e922970b7d7b516f0b13aec9fc4a278d43a469c69220fd6a02ede0fe9e3f85bceeb64a018883f00ecec9458c0b16ede240b116e854dad2d5a424eaad0ea6a0c951d4d894f58d1ee1220c84bf4a866b2a78b218288b2715878eb27155b1fb16ed368c279f65b7588d13e9bac213dd7fad29413f8c66eb6fff6e891fbba330a990a9fbbaeb198ba306e4ac7bedd651baff5a6ec2ca5e474806a76934898cb68461e0444d5a1632b6179c220a88a6d104bae04a32f289468c0294b7ce0ad196c029734095b66a5eb23b44ab4452fa21656f9c093c51a32892fe8098da6ec09eb68fce34bce12fe9128946aec74df502d2f28915d8bb2b479fc00ccf38b3a40632440b4d0b7bad3061434ad1f47dc263b52ffe2deb60dc6485b70e98dca291f84a6f743da3d378534ad0596fb5ec773c16f7d1fda9cf07e9a3ff1948fed587ae154d05d1f1fc1c9512b56dcb5d21d5e85709856a278493f99fd930945356a644d0a96b7b1fb48741336034ae1dd09ab6d2179c47b8d372f87)
(chkN 8 4 [2, 2, 2, 6] 15 0xb672879d66516d16446bfefeb99a0c22cb7618f5c4564c66410f03eb33418c62732bb4d1d7a45be4eb679d39a4b68b35b3c336545c3f9d29c418958b015105218c91289dfcfcf09c7bc4606ca6672bb025cb2a1e545b6111e5537161bd1622cde878cc5cd679a5e787194c82b163ff01255c9280c7376434d0c62c329487ce2ec4e62946488cbaf8022fce2ffa9f87fe3943bad169a3f4a98b4c899bd83a3b7de25fa5d8cc6b71e7164cdce8f678136df7389720769f66af5fbbac25467835b244722a9aba1da646624ba110465e9aa7eabfe8b26646a6e470c3c237087488ae9cb)))
(br 127
(br 129
(chkN 8 3 [2, 3, 3, 7] 16 0x8790fa27d0904a6c9b55d6b0fd8634416ffdfb3d36568c9bc782b47ec518ddd40cb1e70ab9edfa4bde43d79a57ac2fd0997833feaedfa20e52f468f9ef616fc9ce459b7dda0c9d9ba30874624a37dc722c6183dc2af63c5dd8df73ceb67fb2c3c0653689575bd851dbe55d6127bc788b720d39eb4157cb4547ce4ff74e139a473868319d5986ad5591fe728b55e138b2b4a2c9fecc2ab87806f87862c02edf79fbecfe617ba215efdc297be9a6aeec71d1099b87)
(br 179
(chkN 9 3 [3, 4, 3, 6] 16 0x4ee523827cb56d234d5dd9c8eb279b0a99e5bf5598ccf82f784b95578e5aa481b04d3ef2bc9a24b3c55a48bbc19e55c76609e56df02b661b361f97a1c95bb512182aadd65dcdd1bd82ce9c7bb0cfbb7b151ef5de918ecfca5da8d1c9cc71878e639151d127f250ef222f0fcb0a2f644575a85c51238e0ef7b65d10de79360493817bd7e89e758537942ae4ab6515d2650b9573a75c19c887859bc70286785044df718ae9bb238130b3671eb3ad76dffe690b0f00b77a4e7df97ce28ca9962aab87857954782733e4b4b2873e5e57b0a75809f585d7d568fe57822b7f4546573f87b2a47bac9e758284e88d6e59e3a594e6acabc7ddd38479559bccc34926d5a6c6d04fa403e33687aac4ee539bbc711ebb0fa73868ff56238c3e3d2e337af87)
(br 163
(chkN 9 3 [3, 2, 3, 7] 17 0x25cd9863b3d2b622f4dd8864eadf8aeeffccf1211c48eb4950d3c6bb59a8d1e6c517bf62c318ac9ec8586242bd88c78a9cb6878a93c2d86e7b36b48ab15d9d7f51ce18e8c5862b37943ea0857d5887b0b7ab2e04ea095dacc1615e168e9a11eacf69b0da1633cb5a1679fe55a42884994e957223cd957065b59f9d7621961d3e50d00c05e90a39f29cbe92da866bb55a6cca54b31f4aa3d1e11cfa473fdb4950c6e6ed3602e928cfa4a637238dcd680ba557060e8acdda8542a39cac7ef7d1c15fb45a6ce77be57ddb906e15edae5a5ef8e76d1d39cae5c3dfe3f5075a020670e1a1f0f787ae1a6120dc75aab857025187bc2547bab2d86d38a265a40eb9598666d868c1dcc8577d0d0cdc75ac4b78eb99a36bd572d8b75a47f750668c0f86da807f360601b0c97e3a55f082b57fd007faafb94d8d06ae4cf012e4a91de64de6d0f4582407563d8951da5956d88479b39cf6faab0520ad937394db0d1da8bbd7a1e0fc092aab7b20add3c9)
(br 99
(chkN 8 3 [2, 3, 3, 6] 15 0xb54aab1a6ad950fe76bccb7633dceb56bc8e0fe6c67a6d0f55b9d89af0b8174a2525d365702b0c0f3e5838d1ca90edf986a33edd85de53967f90e8d8f55867957d25e77b0972fbc088ba0bdec73be4e15e0a4faf9efc3a9bbb1074fc6667e6216664549c66bb5a80ac44f5ab3ce60827ff59c93fbf5e2085d2e2c82fbf4da6e21f0227b40112d27a11c9d6fa53f5cf3ad87b5d9568e73af0bb270a55be9d624e727f879a80ecee533ce415bbc213465582827951255aec0abb476930e5c31566ab30513cb3632209ef6bb1172559768e72ca59239cc3e1f7532a1f0f647275d8ab2c11faa3052722388bbb4f63de75ba7)
(br 104
(chkN 8 3 [2, 2, 2, 6] 13 0x30ccfa20a4a04c2472d8cb4a84c4e6d433e9c75c0a36889401dbd138eee6e615a9660ed1a77508f84b61488e79b308894f0653ddd594eb7b9c51e37247cb197b78e311275dc6ad5ce08b9c9c43edecf4596f72056eb465a1a0c05b528e13cc54a336079c46d116c2910d3ed656639512a1859e4777463df8dc8b1d0904cd8abbd82f08ed2735f7bf6bfa5fb09104fce0feb5463dff3ab5470fa722dc68789d224e08d9bbb788608d1a7315a89d8790d17ef05e7e5)
(chkN 9 3 [3, 3, 2, 7] 17 0x59910684bba91c9a11f5030eae46a82eb8b65bf28f6e401d5f6f5a39110d3f52f8a7ca063f75fdbd189a00dd4e489461a3931d6e5dde1cf97c59fcb6f51cf5a9b26fbfce21ff28237d018c4eea304477fd31916c7bfc65c8229b75d3738eb72844fa189dfbfdc986322b47b7b50b624c4a71444b0d2e51ed05cb6c728712de50a394b6a18939c48623ca5398cb6064443f28a81cebfca256c4d99396d0d18a9dc4b7b1812b6e45b0a3652fce63111d7e76396b45b0b62a243ae413ad8c425640562f6b52ce5f3e5a30205ffe3910234eb75a51a8f3c7bfa70679ec40413b18a72716f9e7b0c71c9e5ff94efa97e3173e6c8851d9b2e9c34171c76f139b4469d967b08f3c57b9e675b94369138c19adb9e61d3c7f946376bff40dff474f50128e8a2d8b98d38862575183728ca448ed78e5941fd39476f146860a7397778e3ce10d462586e47bc4b0c1419adb1ede05713cf4f9409ce018c8344729c81be5a3b514e44fd61b906a9b220d56e58ddd02e57fd8ab87a39c99406a1eb5ca2bce47117b1ca348e1b9465423b2f3c3f2cca2256bbdaf288455a8e11aea441b943f2ac543dff61a36d688e51579fe8fce176cbd6731a09fad163730ce57667b6d1d3e1))))))
(br 175
(chkN 7 4 [3, 3, 3, 5] 12 0x3edca5f562a9b3ece4cf69c591619393da704e65a60134c0644cc014308b0e2dc9c6ad6c8ab5310cac4c87d811d2a8318e1b908a2862472827ca04cf8b0e4aa1e5b08d599c380240ce956bec372456190672562c6243558156205cf382ba6024a817211604adbe1d721e5390225c88b99bd84454ed092e9f6e585a40824339441f1030ae175cb)
(chkN 9 5 [3, 3, 3, 6] 17 0x11612ed29b7210ecc5bd9ce72d28ff96349ec7bb5bb4a4126ed61c0d7964a5711e708ff96ba720cfd48bb65e1e8e7b2d257b510e66724bd718dea12c3043f867c5833327204715792e38c710f725bf03057b1103ce6b13b0433d73eaae0dad672647b330c95026930b900e51cc6910672aac448d2bc61d8895960cc8b9c95065e39e9fda861a50972999d72547fd25cc3b175054ccd6199ca5ee77b0a6d60ab23321e861573961ce7a8621ccc0d28438b0ab90181512e4067a0ab90d0cf7e94cbac2e4079600b9018051c7a2accc521c380d923de99ca5d783283720326d1633870c8e61d2801b98722c5347da9a5e0d7162ce50f7da6c5422a6b0b2c59ace52f1662ed409764dd7872d69b128cd17958c38943582712052f382324d6253d1c98deab50212b3d8c3ad90e032a7ce7ad60979ce7497687166ec8fe76b21ee7ca04726b75cbf78d3bb559c8346339b7986194d309569bd7716bc6b0d61fd577519fdad569a7a0c8f5ad45af165ad343528728b578354ac30d6ae7a55873569534882cc94526ddc584d3d6b22ce56c1d2a1867ae26426e1b9ab870fb86154d5584d6b4a8b13516619352855daf0dc9e8d34d22e4917ba7))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup34 : ClosedState 218 (0x2000000000000000000080001000200000000000000000000000000, 0x20002fff800000000000000000000000000) :=
(br 125
(br 141
(chkN 9 4 [3, 3, 3, 7] 16 0xd6c7af406d788f56e3050173fdefdaf23348dbb4d594acc9ed317756546b0a09e063df836677162385246c7acd9c761b2cea83103e7aad5cd8bb77eca1af27f588fb78e55b6d6757c8b32d1a9678f8aa1734f7c18d982b5e6f7be5786cb4b30535824563e22eaf344739ec7430574ac2947510a629a68f9fe4fe0d68eeb5275a7f11e8d9832a7d6fa97187571c7f2be88af15f153fe3c752911a09f54475e7fbbf053374f158edbfc3b5d82e3ebc9b0de140343ddf106cdc6eb47aba718a28c4ea8bc43eba8937dad012df07e11faeb5888faff909e47e463ac0d66e3119d66b63c69e013111811a380e4cc36a336b58f90d00cf7f1f007088bb7eb73415eb1880a3c12b0276e77c11b9d253ffd082effac824611f1a391f872ef80dde1fc3addf4f11c5a787)
(br 151
(chkN 9 4 [3, 3, 3, 6] 18 0x2d768733742f7d26015eb138ae87695f78afd7c33279ad4f077b9eb63d388f363f69e2e887be311a9e9b38e2d8f8334d8ab6d5e3f40f5f53d1e7191c6645bddbea4d3538dea7bac3786f230bb43a627d39af9d64f015e90d768fc74d8061f8efaa0850f4dd63af1caf279581bc9e43c77bd4e97bda51d404cff11ecff25bb088762c2b8f0cb5a5c11fde8f3db1d559f844d77bd3f837f1190ffd7445af466b4e27506c10dbfa1d6bd388f458666c0fdec67fc591eeba767a30c72784f42bb35a3c3789c0e89cde4254175af7a4f1d84fd31636f163b23d3915566c1223992e95d58548476fe88dc71e1093d288f4608d2bb41de39de67e34f0de2a638dfc5a627908ee2c2784aab7be4f47a2ede14f688e8bc452073628cde11f8f5dabcac7bd1c86bd11697a33de3bc7bdebc9331cbaa5363f51e9b45dbc19e6cc80c5a41a6c08931903f8e6753da7186b03219288a3c63a98b4234c590bd4232147077eda921b2e23c4f23fb4e0acd86f38c3f47f4da97b4b)
(br 81
(chkN 9 4 [3, 4, 4, 6] 17 0xfd11a504e4fb335f8b156535ec7dd88e4a2363d16f3b66daec28d7a13173c4227c5a9ef3560c35a2f1a8b7df08956af752508f91ec745b4ecc09f35603fe6e1429fd7af4a84b36bc14f257968e3d694c706bcba813b0de17b1dcf15707e07d88afc6f3bcafad5df91a5e4dec74bfba81bda84bf8bfce10cfe9790bd3a97fad0202fc2f523e2df23ce102612e83fbde02ea1b0e22eec2393793ac9776c1acc47884088844045fc56f94de5c02cbe38b494ec8b2b46f63f927fe1d2c179e5663bf583f8ef3795a226211dd7e4879706f4b98f1350031ff6bd8e8e94c73c84fabd8fd608991d752ec0615e4fd746057e2ab87fc5da3a51278eea8401f22255d1fc5fd2605feef1c6f09bbbc237b8d26c7cb89bd7a3fe17a54ba701fdef63d98790fcc8517a058f05d79af55c71aee74086588d793a14a21bdf004aebc641118faf2a866bd8e64286becd0ce58f12117af5e93fb9fb335ec70afa11a475e0fd2ba8c70a31f02940ac4314bd99693a220083ff32fe2ba49893a020fd8eea0ea1be73fe39052509fbe93a17d9d6c39c68b6be0bca843022232008963bf51fdaf3308804fa868793a64ad9977369600ff409eee9c27112ab7e749d274ccdd1bd823d98bd8e24f5c19d6f3053ad5e31272e84ef23a6451b9e8e05fd637817912a1bb3d5fa470e74eec79a398997b0870df25e88fe125c0802241546c443392f6750952b)
(br 91
(chkN 9 3 [3, 3, 3, 7] 17 0x23eccc7a8d96ec11dd78aeeac2ae5ef7a3d0f7929f77d608eebc445fe9fa1fcab978934a47d608d4a2c04abe798f4376117c446548f0f01fd5697f5aefce3854621788c1bd6ab87166eb2aab1764645aac23bb178d7fafc893eb438e5dbf61d2c7d2128853faa30e13d98f32393d1f58ebd20a714734a1ab1168ff769343d569607497765de39d68e5dc3f2d39b70a7a58be2ca7f122e9c53d1e0bf16842cc5e97fbe67002ef23ecd578fe40a3cc194a588f2925f591885e5561a0f22f33b33f54801ebf665a295d017d9f94bca7615f271177746f2a7873f17b1871fa63d6194b019468f4e45e51d8c783f624b27f6bc08fcde7e2f8728c6f2593a8f4e2be4b01f3c2bea4962a273b239b0afd302feb4525239388bb7d248f320bd6657b1e0a872a0af5a1f1cace32be1d91776331faa78d6fa3c31f176f8560a4e45c39c6964f08b235bea4ca8751939512c1dd5b848c5e93e684e1a647593cd345dd9d665c60c49caa9e8c273f53ffadf523ac9d2a8e1cf541a5ce8bffde53a3f66e54fd8724bf5e7acf2567ec593a1a3f5a7d49743662eddf88b52556666a4999b7b)
(br 131
(chkN 9 3 [3, 3, 3, 6] 15 0x12e42e333967940bea8697ac4eb15597ae9e1b6eb4fc7918a406b32a8341799d558f10ebc7037e86713562901d9a1027e39afac8c18f5b58ed571e8f0c7279d89c8e47b6c108de9ff2d508e2f55ab28acc271fe4296b19053d6db55a7919d7e46b53de59d2c59d51b7b300c369e09d32d62f33956f588ce4b12ea894ec8e6c2bd8f44f2fd0461795cf2eb84f25aa5c49b53cfaa7e6688fc8aa46963e9e435d6b4096522f6bb891832461aba2351e08c34d706b86e6f1aae312c23dad7b4f8758bcef0d35f34e3c75a550de6b91bf5d58c381195e34fd5ad17135fda25bd51b2465cd4ab44aba51f5cfd974bad19a460ed115fda7946bb648bdab8cd6ba86f0bd5451eb00747df28baf9450d086963f76dd63b1440c468f5212acf2f108e958f5986a1a7)
(br 201
(chkN 8 4 [3, 2, 4, 6] 14 0x5263e6bbc908100fa8d4514ff80467e41f7c817b06aafaf50ba8d6abaade405464b5a61184cba8d495461a518c735a3c8b3b08d15d74e14d3bdf18f64323bac95e57b761ed4af47bf2542947966f659f933a7e026771c46a31871d4611f848c744b5d0468f6be2e85f24d19384791a2d6fa4dd819dbb3d36e2560c1d1473b060ca2e74a82a3a155d69236d2ae02014b1687485d619d2fc80c2595791901bdde8256a477e8a38fe6799b96612c0e553c6aa311de9acccae08d3ae341a9e0163ca567d620c9dc61fe331791a5247d5a00beebc534ef61e40a8b08bd2c4aef30a5e0ed1846ba0baa48c9347061545acc6406da05e017b4379018cde9660d11a8cccafef)
(chkN 9 4 [4, 3, 4, 6] 18 0x1b63a490ec180c2371e306203252a8acfac3219eb01b8c3fc13a504e9476a712c3f5bbc55a780c4a39f061fed71f851f11799802779d9ad2c35bbf3f849524b55178adaf0ea0d53f892c38d7cf3ace2ebbb1c6b78e9cde75b5f7188eeb2b05eeb3b149995a9615c3fbe06ff12faa7ce97b9430abeea1f447da028f985da2397f3b5b7119063b5aa447c11e649c554aae4ac46218a3f6fab44bcd65f20923ee37be3e98ba9286bd852f6bb06576bd47b8e5e7e8b39d7b00c01c2864b7a05ee315d98292b6e505d1bf79b391ad6a5dae7a9de45d9911e66cae3ad033854ba9184bf90bd5a922b0d10cb375937765e939935f1391eb3831aca8ce8cae2900e8c2fe9795f85f08f17f1c87d8887e75f43de56388c51c201213166c580da731fd0b5ec4606009290e2c1eeae064b0f88df48b5990c24fa01c3aae740eff51e2b847ed9088e9c3efe8084bda9e326c63ec44de3c9b2ffdbbd463fe536ef8efac022b11bca6cde3cf58c66d1c5bedb813b5890f5a23e1a4dbad8fbaa8decdb8ba462b45a8c039a51aafda6dfc9e58434ae641f548affa3e91887d2ce8f64aeb15de6f4bd1848d1d3ff1f5d66f30bd811a9c2a257453234d1c75497b451f4779f5d58f88fae0eec6d1375ec52ccfa8745bda19c815f1dc9f47b4383002260c462b8fb7be4622761c4ff58ea521d76ec52474f28e08c75465745325429390cf8f230ed56851e09e630e09f8e67c798f56bb5506dcac715ecc7dab3bf23aff4474f0a54fdf4c24663b12743e89ed0acdcd665bd0afbefed99fadb35e3c3346f666af)))))))
(br 134
(br 86
(chkN 8 3 [2, 4, 4, 7] 15 0xba624b08e101b4b433f40c4b3d6b176d6e225f6ad81bc8b106dac0318911ed3bd96a0242351fa067ebea9e7e85a0dc60dffa4588b5a716908a72741a3faaa5fceba738039d00f6f4e62438430ddd54186c43f761b23fc8cea58f611a9ec7bb0098a2cba16314d9670f1b0ef9d087ff48bd924b68e4e769453fac53fae6c11ead3f881786fac1b7555478b54701d383afdfd3c880d0823ff5f426a2253d1291c7843ed1e9f426222e90bf5282687e585da1ae853c0d1ffad69610a19fa1ac6e9e9b27f8190f12d3f886f2393d99da3f7b56f4b02f9b11d53894c46360180bd2fe88d2e018cf8b15b93)
(br 91
(chkN 7 3 [3, 3, 4, 8] 14 0x1774ef306d67a41401855bf73e11811dfb8c4f9a2df37c587637a9c046d8821e29451eb5b09d23eed2fe846c64c1bc278d63ef64b467aa4c73d549a528928d547a44a93629604f4bfa0a34abea3e724c55a74a96335d39c963b7581be9eee6c3ac8f34342521d38029693232987dbb8bc704dd3e6a529050b047bb314a56cb0167645bdfa6dbb4e14dda5bde1)
(chkN 9 4 [4, 3, 5, 6] 16 0x1b65786e9e0c33315b0fa379cc18cc962098c186c974ef636cf6af8749643002c79cfa6143a7e2ff873ead2360079f081b582113eab5073fa36ba11e106cf60b753b603a700cdb7d390d9186b23007fa36842efe98ce89d63c55f036fd2bdac9d718a33a36a7ec4961d836969ff87ff47f07f07f95eba15e47844efe87ec3eaf92d4fd7436e048f0f3c18a7f9a0a43e05061d8a70215fc0e6abe83c239e9d742c3d45e368300362fd473d9766bd76f6837183fb9f0d38c262f630bd5ee9dc46a037d46a6284e3b511d74ec09315208e3ff0a5c14a2a86ff447aa94f11cffb4e019183647bf4e323c8d0803a271f521c194f23c2e9191e1cffa8f6be7c73fe871a91dfedd89fea08df463c4e2847d01969a674fd3dcd57c25fd046a411a911e979f095094b3ed6830dba9fdf5189484ea12972cfd1c7821a74304e06af89e8320d8e4a007b6d6affa80333eeaa7dc746cc29832ec0c250329610240d9f4204e9e43003cd4bfa7abe8323176948f00ccfa885e6765a0ff69c67d96c741a9a58afb1c57d8887b70d68333e26c715b2f1b38b1c4807a47eb5a0d8a3c17a0ce3a47ef6a90cdc65341ae99a8362461ce12a5544c01899186b87a0d8cdad8465312fe98e4b658f4a408f0d3b8a51fbdab6863f5298fdbea2e80d7a8d52ee21aa155d284294427a63f6a5e6c193)))
(br 140
(br 131
(chkN 9 3 [3, 3, 3, 6] 15 0x150ea44bd51b70e4b92d1fd38350a841ccdd09894815fd70ec7a1a725b9e890eaa623d47ea20c3d6a55f4f1a1c42d391f9dece258bd47b43cbdf0367fed88dc62a53c27f5aaaec8f4b006290cfcc69e688529ff3d7d13fc4f5bf1388f469daa84be8a3f6cc823d8d10d4ed55cc384e1458f9eb25aaaec362b8fc71969c620cc3cd9b713e9e118908d0827f7ac030650bad88fa03fd0e48d7412eace4abf3919fa07b704f62039d096460316a650a9f7a10edc1476fd128f10f8e231afc3d131eeca34f06f5d0480ff40eaef10f577f380d1f95e37a1a704f0323e6f6d284391eef3d02aec57b427c70a7234784f769ba20cd1538ed8fb79615f85eeb2315fbf4e7c8c15c65d6918dea3c15f81f5b8f6e08fbd692371bf674233af88918e8f71815466e23c488f5d26c71628fbd320354c62abc45329f9abb23db5b)
(chkN 9 4 [5, 3, 3, 7] 17 0x1061d47e4e34551d586a56dbc70c757c3b9c4515ece75b0f2f6a48b8f38eac27875182b94a9f9cc55d1ed14093200f3c50a06f1e8c63c1a8eafb69c321211b05ec27cb4a8c658532e8c080582f6d2840cabde44aad46c7a708833e50ef651d3b1c206aa4158bb4f5311f63413990af6cb08f62c71abb5978f035638f56008288bdc53b1160aa44503193ce3915e44503ef8fccb53da23c18a98aa3e71179fde1b112dd102bf388b4c541519e9b60cc4fbc5dedb8e088bda587203835eb59a40ee77ad16c4213b2e92c271d3ac5b1da9fdea7e08c347ac5ceb8911ec13cdcedef3bcaf5393a9705889deb14e8536af1c589093891b6a584d631d089e7322589dd68b190f58b9d1181bbd8491d149d8833ce73c58244e33b6ba02918662dfb860c14e4e8f321ce84279d3236deb3b062779cba2776d2def09cee08936f498e8317762584eba00f6f480be5fd653ed9ad88da5))
(br 143
(br 133
(chkN 8 4 [2, 3, 3, 6] 17 0xd48ea8260d5d55a46044ca3d0c981393459268524074877eb48246924206e4fc10c99e919ed376a530aba3d494c4ebd94c0fa8916a4611f273a49a11d08c3255b9c6576461194e6a4d3614111321e939f84c539e918262329ce8904632a420a949a3c48877ad285747391865260d723e75d3aab6de025372646536945d38e35222d2f65d864257bced223e4c04a3eece30ff0de0a1c2097aa231303d4252178988c1781a3c099e94d3954027b7eb0188d1e6dd3c9835a3e4ef45307ce05017f544dc726e70068fbb2233e5a99f1692e57f26831249bd53635820b5eb26695d1a8dfe8fd4bf8bc47a10a78c5327047ec9a9cf64425fd1e2f539ec0be4d08db1)
(br 95
(chkN 6 3 [2, 2, 3, 6] 11 0x33ce53f0da4fb44405ea6f3263ae4fb45379a2a3c713ffd106777f685b464d46b609b9d0afcdd5c4647cc857e1ff969de067a81367fb423f9f8bd4c9b5812edf279221b7b)
(chkN 9 4 [3, 4, 3, 6] 20 0x1d664ba0a647ac46cd471505937e893422d452ee914e4275a99af278455672e9faa449b3f9690d8091b9b1764e28645df3a924c27ca29e74e5832cc90d085d8bc27fa5de12982a9007fa532d93126822455e4ff7cb4e38678ac739c73b382b4f9f785b4317ab75a10f1d0bc8b6c7525d90d14ce5b271ff692615cde6917815a79308f9311fdecf1f8a7031f61cce32ef03785b50debac24476de82a297493fd1cf0fa4f48875dc9bcc7f9661739d621e8576ed4790f23c474e75a9c985ef5c9aafce39fa077c4d9d2f9b29f694f177b56f232f449a1891a828138349b2e9f2b67a5abb41942126705bd0e926ba67fc21df260a67fd10c45e748ba3cd6811dbc982de874935d7e9a85390e5e4c499199d167ff84e73bfb72c112917a3f768057aca237e8ca6ba7cad81af7a8f32031e819c257520eacfdeb6ef50e9114c863d115d0115bdec9b4f9c7a2066b4a51eb7843bd36f87b4d704bedc1317ce9ae25e1b09d5d24a4135ded9b3ac1ed694a3c47d98ed5225c612f5aed299d5240ff41ea5cdfeed23e30daa930ae919d633e032918f9755f0a3cc2433e8c28f52e3231f4a65a3a865faf7e8f299ea16b0c9db0445fa2895bd097f7a815a9ebda3d820f6d5ea5994a4f6fbc48e3ad309176e97b01304f487e8865a544d422a2c7695d087cebd5d8025d3225fad22e8db59440db1f9d275ede5444bf46ac7f50a83205e44bf5a42b9f4063ccda0d0f897e8074f3805a46c01d5e0f680b068222639519e1a3)))
(br 146
(chkN 9 5 [3, 4, 3, 7] 20 0x130e79caadd4252257ad225fcf96027cf968a511b9b02cfd157143aba0d22919b197445e460d61f1cab691f44796fd0eb430f8e451163a48c73285e6f51e18e234310dc5f42839c8d7594449b73f1ac10b3ac43f5894d874ca11e3e2b2cf463d0846ca163ee5d10291e23c79304c1364686bb14f2af9268419123a10e2bcb2d8f8f24eac63c9d9f6d38678de2211bd7b088caf62821f58eb87521d11f24dc50bc7909859e68e59968f14e3843be858e753b1cc717be94ee74563adcab675205aae755d1f4abcd5e829123087cafd0b19de48c14c3e3a3d0c9822a70599c23cbf28a59b9d3840ce1d1ea705a6ccecb2ac24d0fb416142189d315e4211930bb7c94857b3b14861e723053cf2f638c3564684368f6b0a51ef23085b1cce118be1d3604665c62bc908324782c57e5ec290e0ba428bda4fc9aecca2510ad20253623e79353859178e1c79d1ed756c4c729e28de2d29c32d6cb1d1493637b116fb17e9ae9dec38aee77b584c545964bd4ef64eb5e9a3)
(br 155
(chkN 8 4 [2, 5, 3, 6] 16 0xa7ebd6cab086256d7acb17a46438cd8b2e35de087d6a44314de6f6cceb0eb136fc9e77daf8522f798d871e46aed752921d3776b15bc7087eb12db2f6cc61435db3549af5b0b1e6f43be8deb6dc39e5fa32bbd8886fd13d7bda793129c75b137d6875985abc13c465fe1b05b23eba79c6b32cc3fd3813dde57b1fad66bb47a516c006464ee332138923c822749eda5127965b22bbd07b4e32da4cf24a8e37abc30c58191c3780c8f261a842c4ca0c49c1ed5df900e2e3813a9d989e1080e2dc695142c4a2213f90ca110fa5523c9971a2fa863f933da04a66082c9caf4562f6140afc0c465fe29e385ff4f35d8823f1dbfd4f3891a11b6a653d8e0a8f08ceac5498f558d893234bd4f090d8271b2da4f4a56b)
(br 149
(chkN 9 3 [3, 3, 4, 6] 17 0x5271a0c67de03f37abc5bf4e02195238c0e1e705d71fbc09098aec5df1acc6a621eecdb4b3bd1bd229a497439c8cd4536b92e55a8f68a724baea7688d1ae26dcb44bc4c24133329817badce2616fda4736769f495c76c9bb3fd04c245a3f66c4627a38463a09335d1ce9d7ef3f29a3f26c47db85485beb1de57e06bd1eb3a2754abe27548e8b40d0a55fce857f565bed039b006a57deb5985203136dace6ca7fa2dadf84fa983f10eef07e6721d57ce8f08e8f01dfd4794fac5e08fdbe71bcbd35d1c13febd737c423997108fab6d8e88f4388d52b7d629999faaffccfc140c8d8823ccfcafecd7606ab199678f238d8eb77c4f59895fa6d4e8fd133d08f7a1d05093204d592acc0c09f38cfbbd4a3c04f9e9e39d1ea7b133f12cc09a3895561fca415668f178ab53e1c942f71807f05e730a8a394d588fb61bff8feb478dfe136d8a5d68f3129ba9185987fa3ca636864cab98948e7a257810ae4584db7ce4d93c18ab99018654864a40dd8ed39832f40672832e8de9a3)
(br 131
(br 167
(chkN 8 5 [3, 3, 3, 6] 13 0x1fa13b69b047f594e8a6c10f5b6e89d6db3d779c62891edcfff1e6d80d7129eb32edd102352eaab97435427b0e3e88c2923c28fe23a5e0a876bf3f8f51fe58bb130c89f56e309ba7f5e3cbb1b74733ed2fd0d6f7ace375c3e1c1fb4f753bfaecc2c2951eb3f76ca6131fa86a251db23d54eb1b65b301286f237f1df6d948f32d50b8e04c88dbfdad1c7760f72b4f17e84f1b4226c9c27dd865e2efdb1d2cdc5c6422ec4ff4bbdb1fb8e6747a38db63d085e1eab444222f2aea948182c8e1fc09fb77613f9f7bf34b8c25f6ca42776470176e1e10e9abc45ed58f7f652302ed89478bb07f43f6c8f05fef3a5)
(br 152
(chkN 8 3 [3, 3, 2, 6] 19 0x21c8f5d9af4386d1cb34386c7477f58ce278bfc3becc2f23d0f6be53c9fd61d05e3ac5ffae28f540effeb488c4c666e25c2521a88988f23fd0ef43438aea22411aaf37a05a97357a16d163d63384f8723c4e9ff8122609e15889c62fd1dfad5f91c0c13fe88eec08d374753f5e5209feb1680d8821f3717f58afc0ea8ffe0efa7f5806463123991d5b0c7b5fd6b35b0b0288bead1e46122721f6e2821ed91b1eeb13709eb5b33846038a479da3d33f2885bdb375d89f39daab054682c2d89a5fe43af3a3f05f3cf20d112ed1017ce3b5c44ff4135d017b44a9cb)
(chkN 9 5 [3, 4, 5, 6] 18 0xbb2a8989c5beb0252ed826cce31df12ed310e954165bbd16c293c43e1667ecb470abeb4703bd60af62c3d68e7eebf0ebb21db6bb55d501d03ca130064fd206e2608bea493ef42784fcaf7e77c26243b49f3706a162ff873bc2f08fd61357b15b147aceb5b3ae1ebb10f9b875b6bb47048656c1947db555d9c93f1c2781d4709eef17fad81347bb670c793fad0f5db2cbcdb18fd6b65275e3c04db7440c658e2747cbf22df7632e3558b6e3638bd4f30a9e8acb1842d16acc773e3c1d5beb30a9fb6018060a8725aa251b0946d4f2dbcddaac2dde9884b1c76adb1c5e1959f4a5b23d3fac0cf9dbb49776c9e461e56c1fe06e7638ccab2d84b56efbdfd6090d823ab658715f8f058a32d51fb458feb075d1fd4a3602547f7ac511266b7af831717e81a67c8e6eb615737238a28fea6ee2217ede82f4de75282606c4ef4610189a505bb471fb0ec7842e7b1e5ba28f968f08f5b0a28f12b3eb04ed15beb16c03c2018eed97a8f1375bb347024643be24b6b3c7eb4516c8c16bb0b61b82890b68e47b64f53)))
(chkN 8 4 [2, 2, 3, 5] 15 0x36c5671474a36f8d0613141911a5451d025badba90665f05d68578a84198a0c7e0938895fe5c6f64a11b2b6c56f24f0f776194aa34573cde10966c137b14fce45a28d04f36d7c4f451bc8d51a77b0de4753f04f561be6c894e278294c84ee704ef7363d929bc0d29369f4469e0c63d3aad54b7c613c279b5512b2aac13cca2ace6c574e16c4320b51a2853ce39fbdfb714ce5d859e6ac45bbf00e2a8e6c2a994736c3fa2b8f2c013232996389fc4fc813b69ba37ba7ed)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup35 : ClosedState 218 (0x2000000000000000000200001000200000000000000000000000000, 0xa0002fff800000000000000000000000000) :=
(br 143
(br 136
(chkN 7 3 [2, 2, 2, 5] 16 0x16b187293ec894c76c64a3105b658c94a679c36d18e1e3cbbd86b60c68ec3f219ff24ab2319d81817f394b2d6042b4061ca4458c9403747f224c679fd87833f96304f0db46b90964a6957708f2c67929f3bbfe18f6df613cd1b4a66db1c11e58c94cf369772821d688f95bdd184ce1e94b3d0f5dd3)
(br 148
(chkN 8 3 [2, 3, 3, 7] 18 0x24ea9681928cb8426324b3a7949be8499dd87c9e52bae09fb51e74c99e815e15ea2aedcf8afe4934b3a9a3ecda132543c135305d8c640c1df9745f33a18b698df44a21d65b6fbd3e464f6b4c212e155034984a65a42625039d00c95f41e61f4bbcd68aaa7a8455f09f4872d308b7a5451af0e26257d73cf574874ea6d061444fc9659f48d296a8794989e919ca4e829ed9a047a5295c93872f7ce10b2fb4a67baf48aa94cf456d116ca98339ac6064425799323e75f08973344784c6c32224d2bc984898d34414af2e72b1e74926da8a09a9d681bedfffd7fb34ef057851f2296a530b4a29e86c45b244c6ba866da6cfb530c76e0a118eb6833c9e139d0774a80a462b047176edd29ca69b24c14af0aea9)
(chkN 9 4 [3, 3, 3, 7] 20 0x498b2ad21299315b3888aa4422428609ce82beb4db38fba784d4c2aa1b214f436748ac67536d067d5fb63aecaa6d293b0b287f69b299be1a4a76ffb6734dce672b5d067278dfca0276fe9e13cdf14fb799d0fec677d8df9b0cdd3433ea09fb9466ee9d280450f4a4ca7f60475ff6eba724f1c5604e4da45bd949feb5ce73ee8186a456d9fc98e5b1265ba76389a2a9fcf19afd932291010eb671be27b9caca615fd9d73609e98aad33d018238fffb09a74a3204667899dfb1c0991fbd2698a08e27a514082619e27a5177461935bc0b9504db48926fb75d6e5f30f10f22025215ae984a69c69b232f5d3c994c1ef584c29fd7a46baed9086dea63af494dce561dffdd3a501bf2794ce5465c34e8a3088dd795142315e959c3c6716fe3fe1098269352b3fb0c2572b4a2ddf9870ef4da3b28d38423e9651ff911851cacc2d2cb0e30a6c89a6a4a71127f34c38aeaa57b137f6ca3bfd0808196421cda3f215d693db3c2b878d294255d1750e7a03b2334f4550f452b3d898fd878ab488bce6117f8dfada23495027849e5b1f44f01fea882a9fec36d21ea3ba0ce07a7cf34128790ee7d25b007cfe6618abcdb443e1a8ee810cf87017d2da1df0f9a43c12d919f4efeefced9a48e7d90cc2d22dfd606445bfeeb59c6701515ded9ef9d43bf6e082359db3ad9f361d8c9b2508edb653393fb9fc96f298a30c3f4b5a007a4c6b7a1fad0076d153403861e40c5d0821eef33f91762530e14d15098cec5210d15de522902946b635d007df3d8c833a7f03f252014389911b)))
(br 147
(br 125
(chkN 7 3 [2, 3, 3, 5] 12 0x87725a31c3401db7df29300588d96639872205dc408d436011ac2d069ddba35630e395d114c9c8ee42471f036798739057d0db77fb0c3aaf91236ed55462651645b9abcd0d4ba1748e13cb0a1c3f8e43172d32d012e50a3e4385ac4f2876c0c1)
(chkN 9 3 [3, 3, 3, 6] 17 0x10eaa529997fa2ef10157b2626b0ad70fc9260a4992fe92785e54817f2d35902002bac2534b6449a1fe8974a2806d345c3221752b4c8ad3790200e2cf277698500765e70e799314b58358a93bd620c69d4b0c76006a588a577740207703b2d362590b90bde37a6cc4226214d33b5d1f765a7869415fb0063781056219c5defc3f38f85dd3112c97421d3593b0c3f7a60b4e94d3e40b8106bde1874a5225d00b081747f2ad43860138902c22e8e67014a4de3b14b5c5626104b876c4ba686e7c63dc8f5ac9b3582b384a8ed26709de826d5bce111c298f09b58f24a9a5d31bda7e4f9c7db58dec23b1a684a43bff669c2e0a15fd34253a95d1f7646155b34e17309774d35280523d253f20569a282e222d27f33f06935eff231f4a19352ea1c3026ba52290a29ab3494c2d2e911916faaf7fe2eb3b491c298e5d0076fd3b0c6fd34a02e900748bbcc9bc3f2c4659906b544c793155ebc626a47df40d051e429a89a8f85cee59218c9cae80199ab3ec4ce4b455f25d069e4b464480600f6c53dde9b39c8dd39aa676906b55dfe06553387fb7c0adfee7109370a5065b71406cb9c94e431513c75f3fd7627cfff82e11f6af396b53279a05d880a84d33b34e9d878431b2d25d6986167a71d91b536def31f2251e51ff5d8e11d495c1bfafefc20184c13d353ca7cdb1c2185f3fcab2527b3fed813c4d4fd7c3d9e4c25bb39e674714957d803f38634cce969cc225933b0fe29d88d3a6670a36c5c4486c98673e40c1))
(br 151
(chkN 9 3 [3, 3, 3, 6] 16 0x1cfe9fa0ea699fbb4240ed39fa9a1fd6b1836e0427aadf61f93fb1d6b0fc84563670b6c6c30214ea58e89e6f416e9df6c71653b586f0b9af9d8803ef15a774d03bbbc0e9c7e81848684653459fa1da75200d7fac9e555282d33d68ae0cf8103e23c810d630ced272c6b24b4ec479a6834037cf9acb1c31ef7e88b5353b1636b870ed8b22f2e190976811f666d6c638ac93c2527c562766994f65cd367116640a6c235beab1a9c7db8cdfa6ed38a1a6a69b45b1b9dac7227e116c7c62928c68b54ef14a1d14944a76e70269035f687636b62ba2934bf52e4584fe3afd1cc383a9733f670ee52ef01a715652ef45514d0ce4fec63f58e2c2e018762010e31714e58c636201a75d01f3f4fac635451ded32cc55d313b22c29d352d96985db276456998e6c724be618c5c02b263a7096cace6fce191)
(br 155
(chkN 8 3 [3, 3, 3, 6] 17 0x21cfa441af6d0e2788c24bd38a7a9ed585094f15d34c23ec9d4fb253f881b362123aa948a174345322ea29fed3423bae863222e24a2192d943961ae2c8b669176f96dc74f2ccedd30cd1fdf1c853736fb8f1c5be2d0ff6184dbf3def93dcf846762f2863fdbf62c46a7a6f6ca78af3bd97435d887b5cd3894dac0fe77b0e5c9869d3c9bcc041430c5e984bcc73d5238502815d4aa493007652614c0c1381aab695e879f42808d381d56145bd04b91d38b7f8f93b0f85c1788d32786814a04e0765e68a661640ca7696147394b0e10fe6879f672a68a679b43349c0ce74a57b1a6b2871ed65a5a64b8a7eca0f10294e2d7b6698ddd36d81612c92e2cdbfc486ac5b1)
(br 159
(chkN 9 3 [4, 3, 3, 7] 20 0xc62ccb0a12f3a7014443f611169b79c5037e2f4c74d342475d09fd745d2805036a2682a1566d55b0e36910da1bd9150946b679ca2f30d00186ab79c2f6d3f906da55d6915b26dc2447eb733e919f056d04e1e690aa7fff0a3f1b4748887e90185b0a46f7d8e15fb4df2250baab4b642d93cc20dc8df6c74df2dfe0e848863ce13364e410eafa8e1f20992ae879c364efa9e236d578d7fe46ea5b2b60987868bb0515f44a29aadf3da796111872c2ddf2554f2ac25b55be2567f2a79ce91288d7415cadb9f58f0f420986f803db4b64120dfe7e16e8261b93749a585b477e1e04d34256c612b77e415f2e7f466d13b56da61293d0f955665bb086263ed285d6c5576ca3209abb205d0fa892eedad112888c06a7d6a97ce537cf10b6064309fa1fe271470b7f7e44a3ce10a2cedd0ce3ef32255db99b288e7c8803b3cfd4528949a11a3e40a11e7c9a176cf3f3c92d10d04a44ba42579367ffdcfcf41d2523f27aef88a78df1961e852fbc714721018894f55d91ef5b37c30d5b2a53957873a38dfab43fce7f16d440e917902f950b08b69a943f80d576ca539098bb4a8413e22c91f2cf4f2655b9eb7a1c7200d5e1cffdd3d56e789a1e73c41353e1e4daca72df65f2332bcc451722db2842ea865bf21bd1456d579abbf326147f5c87ee5b7e0be426feaac661b6f1b6ab19a95d0fb3952ab38d9a781dfb36c54fbb39a17fadf98763)
(br 163
(br 125
(chkN 8 3 [3, 2, 4, 7] 15 0x62317243007660188df6bb2d9980756323f447d60cf897eb599aae9e3581789ae2a3340fee2c00faff464a6232d80bd65b8b5d88f56fba7522b48cc439f4765fac828b66ed96c0c11e083fba31d2119df8bb1dfd6efcdfe8ed215a479bb615696dfde102ff8597618e40675f09c74daf7f8a4525a5b513a873d6bb6dbeeb4f799b84dbdd1dedb030d671c90409dbb0f6d162a878ad035b621cf81ed8afd847c0cb56d1886a9df46d93c2e87bed778e07c88e3ae9dc81a1cf5d3a9711991)
(chkN 9 4 [2, 3, 3, 6] 20 0x9fe65979e943ceb0356df675b2d0fa1e3211e1fab0e5de978837ca9df0bfec31bfaf91c7df38e72b9a0a79d1fcaf2ad3942ae403ff29547c23eb48b55b1851da6bfd6f279848e36f493c0ae1476509afff78217bf295698fc1cbeb74ab4fbf3beef009abfc9eb62af7e6ac2b7aec15aff5bfecefb3f915795b6013d7f6d2aec13abd232c3e8ff8877eac9596bb10fdb8ae8473393d6cd27919c209bcee95b2006c3e76d159630b6fca382727b9539334807ddfc46da1b2395314fbb7bc4f31671d756b13a935865bd867a38ed94c557632a1c30cddbf35e82995b6bd07d8bbcf3026d4a847f9aa7d97cc01f98afda1ec408c5b693155db38da32d58742853db65f31cec4bffbde4d2b87c9b60a312bca7265d1561522e2cd6a72820401721a098741247eab9487f09e1279db8974bbf280634d9239a823a40786ce7bf338f277fd655fde5dd2ac4e1315758bfe098751dcc9804ca1a0ce53286b3fe67eb5b20eabd77adf4739144951ce7343cbbcce8f0475f93aff413b243964c1d626374755b2a911c5fe93559c92833f5a0ffce5f3c2013bb55b4a38b22637f29846fb9935d00985471bec379873e6c3eb16f82e56915fb0c3472b4d9f2c45906e15a934a4141ae5bed7687c9c5a7308485a59268b44ce43139abe22988c4dddf72135326a76b))
(br 131
(br 149
(chkN 6 3 [3, 2, 2, 5] 10 0x1771ee49726f3c26558b226ab4d197bc5bf9d0816819939dcf1363c45329f3ae3ca7ad826e27ef9d7611f6d66fba79ce18f3edacdf73756377889a9)
(br 156
(chkN 7 3 [3, 3, 2, 5] 13 0x39615bc422dea54c29db6bed37dd3c53365bf1bed7a6d6ff2ce3a8136752a2c70559ca58e1557cf11da412e59472f2b220a9b2dbc34dca100d4d3d9cf38e2e33859d3a78b3a64765274a722587851cb66ac3352d961bace2d3650300dcf6113a39c89d39961de06675bfc82e9a2384dfd03521674c4c132753c4772aba75b)
(br 86
(chkN 7 3 [2, 3, 2, 6] 13 0x38a38c2ab23fda6da401fdacc559fc8eb471306761a7ca3099e9e6dd694018522b4d0c11f4c47338188f85169fec2a26f136b4f5e58a7f119d95a7c956f2640fec2674a10e6dc464a665f3970f0cb4bf4e2611fc934c4fd220609b280c1301b2f3e4ddb862470315be4c72ee8261d69c894eba5aa6e95b)
(br 72
(chkN 8 3 [2, 2, 3, 5] 17 0x2396d4efb1484c53e49e34a3851e79d4f16c889b7d96f285b50b20664ab2db943c0d5bc8528a712b2260185c6d81a543df7e40d08aaf4ef7b9e01a930fc9b627ecb9ba03fb42862cb2cb64aab09a1e2ac9ff60653b2bcb4edc277dee856732d4e5b1b685ce0fd6f1379ff4e21f7b38471d16cb5dbb7728cfa4299665f132c894e968f7f8cab7efbf252252939d4f6fed5ef32d565b6d827c9fb3fe29db9879fc43ef67431f7948e143f833cd9cb2eacab0a559919d96a7fb8a14f6c33a953847f3444743ab1b627f9658f254450ca713fb00ca4f7a9d8ee7278fba7434a659284de42e1)
(chkN 9 3 [3, 3, 3, 7] 16 0x3aa9c84a5ce5396d8e5bf9edf99653ef1374ec732de51c28d7a97bcfb73c8f9679253955d3852f34ee79962f9704e24a5d6fbe729df65b3480c53e5cba3857796a430501f7bca7adf88ecba182ebd6dcf087882bc847f2db195b7e68e5f9c2de90e72d564b4469fd87df9cb44f2a24369ade5c53d6c655b0aefa70fe55a1ed301b49c8528fd67de5035e56f88ea4f394b7f2e8872a4a75bfcb0a72c6ba508f4e9a252942878e0a1d74ea55626d4d105e786d3ef9658cbe674f20603bb65536a475a92543c2791da596ac8792b6fed0c295d6579690bcf8410a1b9ea39623a88cb2ce4659d66d0f43e7043190a05a3974f14257111a134c4f5314fe2f30f197c986b34eb60354faf34d48a71de45fe29ca22a9239b043976411b29b53e110eebc94f94768961b081fd9da65c21ffcab278265a819e76e79dd1e40d8ad996077cb2dc40c94f2ab45db807ba23e19b3b5fa5379878567)))))
(chkN 9 5 [3, 3, 4, 6] 17 0x2c828d39605e7ad113de0a7d02e17ec7d2d02a502b2ce50815347dcd82bb68790855345cf32126fbcae0cbf7ce7b2747fb9eb79f7367216fd3f6659b02c3c5c8e185156d95a8ca1475eb7bfcbd779946d93f99b6a364b55bf9b4a813af845c7d1f4af87ce32b485043c281e71722c41216b942b4f6934050236e070bb44dfdb2d56bb26f987e05799a45e85cb6a158a6bc0afba24a09b50b5034739454dc33ae4d4111c0aa394e4095b15896a23ad6c8ae1e71b4542d40c0428a8ca166d88b3a4e584a6144a82e930e5fb0c596ccde180651d213b0e539f3234e00daffb3112e1f8736f07e676573f1c63ba9f76fa09de5e80c46b3969c7ddbc1fb9e00f2bee9d6cfb6bdef03f3ecfb5b2f544041fb7b385b11b39d6efc55a3fd8030fdd66d00716b2472d3d6b18147daac14a94c30b694f9dcf2202e101090ae1ab46d22c4de1644e17e82bb4b20add00b0d9ff3bd972ce1ca15720ad18bce396131234e00d9c1ab9ecea245ef630d))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup36 : ClosedState 218 (0x2000000000000000000800001000200000000000000000000000000, 0x2a0002fff800000000000000000000000000) :=
(br 133
(br 160
(chkN 9 3 [2, 3, 4, 7] 16 0x8ff0cf05af2b3df4da3fa0cf68f19fac53a3dd7960be2e4590b4c42f2d2a7171fa446b8ad75e42ed3bcb0f2c45b5cdba77917116b2d708d3d583e70b72f488dba3df7f42205f910bffe909f73435ff4d2454e7d9d1d7b6aa226b15686139364e7c1ef5aad0c15f3e260f7ad56137d120df06fd947d9ff2c912b210d7faab478236487fd4e90d3818228455ff51e117ed3e9c98227a6d3d84433c8977df3bf79231df88c92240ef17e7cf7efe9be87befa77fb6d239c5f4e0877fc8d908fe7f4cd37d126068aab4e7b79c7047f3e033de9b6c82931396ec432c84684d76d3cd58844c42064bc568184c09ad15e69c9b0bbd817c34ea4c834956a0a4c48a796fa3635c0dd97db4c468b420dcacd785c63aaf623e0851f1b81836fa23ef9e484f204b2a67a111ae2a897d3d5d0876446591265bfac3036d33)
(br 167
(br 151
(chkN 7 4 [3, 3, 2, 6] 12 0x2ea18c82103369f64faef2375a60327f2f10ccb424d313d4e78336a96b05336a955eb4430db654aec51ded322110635a06139b2b54987960bdce2e09815ecc1a912fe6b91b6ae81)
(chkN 9 3 [3, 3, 3, 6] 16 0x63b7ad15bb70429821ff905095830d5f6e9aba3191086b4ba21d0b5864c5e66c44f66523caf0c4d1358661bae1fa5f5a4d8139b657de926c4de96577eda440ae06c55a65a1329187005f41af556f529a4db2bed56d7c88ef6381f5ac15de316f82c327f117a417d31dffd354881ed3d05de410fc3abbd16441efeefc36fab5d13594ca4407ef7ff7e09583bc1fc142f21ff934461eecc26d89047b602ed8e917f60cc304448abb15ac3db17f55976b58229e8387ec2e8a48c470fbe0bbb6a46d8ee137826523d6bb7802a9e35d23c5dc355830e2fbe6ffdb23aac5e013591f9fd8f9638f6d1603791ddeda2c443795e1186f7d076c0813ab8ef520211b2a16b17028f3196469e13db88ba7aefeec8a7ae852bb0653db77632460375214aed3f8c2253c4e0ff452321b9c7d726af4320ada2216a87c7a50d5e739f3cbf4db23c8ed41bcbc5d8dcbd319b637ca36c6e37f43ed7e8e0611fb61b606bdb536fef2ee8ba00f6c441347b526c9b2fd2017b54bf6ff57a04327f3e13b55d36f4e98431ef91dd8ef4797656cbdb1effc6134736c77b6c8f1bc3f3bf15847cec7ca3dfbb13d9fc6f0bb774f1becb69d3c2027ebfb6fb778fb77b5edb47847ebcefcad9c5d17427a61750f75a421aee1086ba9a558abb7e37d74fb1beab6d1b59c8837c88ffcfd0d5eac35767fc3555cdd6d25da48822baeb86e8f3ec269a1fc6d95711e7c8f2308aaf3a157db17ec7fe84509ed593))
(br 83
(br 147
(chkN 6 3 [2, 2, 2, 5] 12 0x1a6234790c6611fa6fb8307a478608c9b0c09bdfc99ee90c847ffb83e719a990e8b1ad4c37e9349ddd926cff34e531e09268f0fce7dafa0c45869305ebbab63)
(br 87
(chkN 7 2 [2, 2, 3, 5] 14 0x16fc208d72d1f49a1864337195c4bfc6364bf264bf0548ab8c848ee2343ab2df84143e352b7f190862fa08648ead6e16ff9686c22c9911a93090dcf88ca6aeda37584c85bc9a9133d4c21257218325747c9a0c95c37579d1c614c65306bedd2fa3dbb5711be89ba4c26867d2d)
(chkN 9 3 [3, 3, 3, 6] 21 0x73b74e76eb6ed619fcfa61af9c8ed3e308e6b69f3dd8e730b3c8cc79423a42cf399d9e63aa20d90476e02911690c8c11238bab19e592227d2f96eeff07ed22669516116ce916ab7d09f99ee7e631cf6b8f9860a9184dffce97a28de73b38dbb5a2fbf77f88a27a445b587e33ea9ea5cd311a6d167d948f4bd19ab157b7699184716974bf8d3b33a39d4fe98fa5325bbfa5bc2bd956b3554450e9b492cc595612c3290571ea18cabfd6fc3d936411dbe2d2e97f36e4b8b29712bd3179b4d2ff3acf097b22cc5bf4469d1f6475647496fcfa9d368c9ba7d21d58fbd36552739e802da69a3e4ec907ad6974bfb3c25ece90fc73f356e9b76b08f29640b18bc6b0bc3ee1012af6e73fa6460cd911ce869e1238b0444cd39d34d16fbfa0cc91111851dd613222dfe20f6ecd0c957c6d7d764614135945e981ee123c3001a7be84c8c644b3c45f1ade0db1646b29d23a436aafb724d6f37fa93eb1b5c73f39f9ae499c8edd17b085eeddadae24b3d7a6ff5bec88c11b5d6f6dd7a0cd489fb1762f73f08fe76b8b077b58e7c36ba5fede26a611fdeb799c6f35926bb5be1c876bf2f2ecec5d9dc50d70a12533dfc9d67b494cf7cdf6f0ec97173dfc9f38fd47ac94c530a6a7dfc77ce8b1fcfb2af261bd4813191eb5e1c532f0a5ae761f805e7112306b99a790ec8d739dc64487a4b2c7563f)))
(br 76
(chkN 9 3 [3, 2, 3, 6] 18 0x1b8c286c23f308d64cc0a19a5acf8df86e0a068311b18d7dad4c3d991e42845eec807e608f0a6466a6930645c32a23b8bedd21b2a0a0c0afac784321881d97980355624300dace3cac608d9050cb15314c06fa33c8ef49b82364178c59678da4c18cae65c647f9311c229865098c35b199e439d18c8ef76e06e20a911e7e6b90d9007b61ae076403231440c658674858c3381a2a98e803db36c659e17b16370fb25aea60281af4fa43cd0a38596933284ca229101ab59e6b29919366789e1856f1a5e9349550324a09f70807c0d852728b326d604c6d1601b3adf84d036ddad4ff441edd96c20e3bb2364b3168608d905a7537cc487df9ac8b1bf02edd340c08ddd9176fb2246f28bab10ad4f29a6b38d268693b61276a8a49a1612221eba48eff22425a2600fca8889d5cf88737027588d6475d91b45a0c8293114979bb9d047861159bb1fadb9123e2ba4f18134d08d0bcc99ee9)
(br 195
(chkN 7 4 [2, 3, 3, 5] 12 0xdd93d89e8b09864339ac32494f3c5023f2f9d09ec1b62d61ecd72515f72f0a536f61370e8f0bd762bdb071a993c73de524dac31defaf558c618116ad526620182613149ba849e6a138c09260305868610c9a0c04030674eba0a4af5e506c31270c09ee9)
(br 132
(chkN 8 4 [3, 3, 3, 6] 13 0x3b04d2f4592dd1151eeb03027ac268e311884d350fbded673e220dffb23d16cb0322c267a1143c31de085df0ecff8a19473583bf32fab28b921df8b84748eb328f06ec11c4a2d1eb26b18f87eccc3ce1819ac79c39215a2fb5b4935082f6181ae922c38feb7c1804e0f6e9a09f59d16ff24211f6f79ab2de7b8443e6b92d209a38b95af526a08126708cc33418ebf54f3835d8662442484a6283bc8b9e2e91cfa4c38a04b22ca3dd6cf693ad1c23c5e272447a5eb79965293ce876b1b)
(chkN 9 4 [3, 3, 3, 6] 19 0x127e56fe1def949c6ceab11d0e9317b5e3eccc0beae4c799799c04ab3de14724c9d1962559ee0c905dc6d7c41978bc3693db25e2ae4dc62f0db5a3c75897f1b38170beb76c0c3ca381aac47d7e111ed6217918a9e2f0f7c7af938f10ef7d4f2380be9e2fb724936bbb0f5b785e4d2f0d8db037daf5c601918bf2936330fbc6611919a4e4b39de1ee483f936768e7191d272f085269fc2397a4e5c7157d630c062e93db24dacdb5de52b017edacc91d8ac63c9311ff80beca74567dad21930064fbc19b2213d94b105326c80f1c1899b3f69b54318239f4292860afd4735cfde9fa4d32c9a7542dddb806ab1d26e3aa6f6a27d260910860843b7668eb04898d5c0321822079a3ae4c25f6e0ff222ef343703b21fa26466c0990f8c2203bb7beb8228455a1f5c3081e68063a3bba8e303559f716db4df21fb368b13e6b937cd119c697faa444dc8a1026464884132201aac46c84407372638d2fe6353e0683f25a1ba442306c830c4dcfde91fd20918ab45916149f2b7097e7d9a97cb25a9b8effaed269753f79db89722fc9279b24e3591778fe4f3268208edc375ee6a68b209b5d1f9ede48a4ba877fd9792d4d7579324ea8fbe31648a0ddb0f2d09e817ff16443cdde110f5c2396832efcc0c16ff977607cf843c62632d7a83f27a0422210f524850ce7c8bc89b4379819d6db23d5c98139b21119ede46c8b2c8da9e34c891b2803c207d260ddcee9)))))))
(br 129
(br 151
(chkN 8 3 [3, 3, 2, 5] 15 0x2cb0cc97430e8c0c3b5264bb0d0a8f2d250fae0db36860cc93e80e0c15c735c99681283e79b5375696f9d01865060375d3756a744d36186ba26f7dcf3180d0c0826a26345bdf6581365e18bcc3027862f31daedfe32e8bae63424465c440909347604c8cda0cd2a3568034de191a24d90d6f31092b68b0c22f9ddf07da30c88d403963ae9b064db9c76a365f6e3f90dff0e35c1286ac6443fed3853e1d2135b2fd09c71fbcfc2d1949a10d5cfdeacbd3b58adfda22df162b6ded6499fb5b458a9)
(br 127
(chkN 8 4 [3, 4, 4, 7] 18 0x6d32ab5bc5ecfef7c3a912165c6a2baae4d13444ec237d84c0e58060c099101cd86f1879637f384de7a33ae67f4dad1966775c2f73f0d65ea468851e10aacb4f5cc24415a34d77849cb5bc5e7786bb2e4c1826f7e6f0cc21537b0c2f187a61c579fcf48b61b6c8ebb0f4de52f7c56cb1d857037cdf39eb2d874e73a5fc22abe1a9d9e3f03aeefd7f06c35bd97ce18c1f3ce7619d80ac3c514dcb77bdf47f21f6fe732f9e1f801cb3391f5af38cf5b570f4c3026775e9fb4e3187afbef2d3a71a90c38be771cd9a5069b29bbc7)
(chkN 9 3 [3, 3, 3, 6] 19 0x1ce928b192130c7bca9378626ba55e4c1529c996f8be782b46421578b27cc35bae855fb4f5d73a8133d45c90a33d49a9d683d75d4c92543d87a132117da4b91f5d24f5d468622e4a4c93858605422ea5ea788d46428614fcab8cf45dc3136d0f453121771c46a34305516b7b8cf44e7456a9986841553109e9750c2ee189be856d93208fad531190e4c55dd7328476a99b59792079610633cee36180c595bf9dd708f0c12833b70dc73626ce0ae64c33b09a8fc55ecf69921d18677d76936483de765c3b70f9dc6264d5dcb0224ef453c314cc7cf0a98e2c6bf1095c361cb19c159b73c57164236e234b90e5a1830f1fadf6aae7cb13222ab5f71913ae2618c8baee3ab22c7a1351e70c68f23c9831b3f18334e47aadc613e72ca2eec18dad1f276f054c62895fb35bad8fab3ec278e472c94d1777cf0c6ce678e7a70bb6fe30dbce5d83158b19c4f6c3d14fc631936ec545d63f3c5fbe126d63517926843f63f3d2a36f643a36f67f5b43547e196b39f0a8d394e7e8f526921ff88b9f1d9fcef63e6b5dcb5208c9964456f24cf54cda29b3c30b184c999e6d71926e35d14cb2c776a419b206708bc359924d0d0a98d75d690d6669f2c6b36eb23243e30154f38670c2cb1bed8fb73eb4b0eee2cbb658b39665ebe61f38428f93330f0233317b6638fd47b2a4e1a0c0f48ab5274823a57439ffbcf5b78c176de2217b5c296b2be71387)))
(br 103
(chkN 9 4 [3, 3, 4, 7] 17 0x4d0da4dbbb6c210e369303670facf2433e6a48e3678b124eccc33b6f24c5f67947ab3ae11bc82a689217de38d36cf6c5e3df793b73d24db8709b0e1b493787e11e66670e3a7bc9d99c334251f27562f0cc3fca3de3786b91c399d502a26928e1b0189a67113ed24cc8b238d9c69247ab63044a663670458cdb27c86775d5c66f20466f99aac331b6304e9c32674386cc6ab5dca26aaeae3821952999f0925a67a31d0cba0a535df6823e16d8dcda53a26104a994e676d153b64f9cb0b5dbe50aa1c97f299588e11054e498e0fe9c61db238040ff6cce8f11ec736c3fcd0cc3af8f1fdf52f53db7921263f8899e503f1b0cb5a8fe67558dec778929a2b99aec3bd746cfb4383bca6068f13c4794feeadb61ea2f53638a6ba3611fa6262ca3ceb118fba6a79659298a796db19884a617bdf8db6c9b59e6db35806f780a487feeb889984405baca3616bda120619ee8b38efd0993e449130ccb236f3959616a07fb5440cb21393b61da06ca863b40c9ece53c25b6336b10cd609b37f43a5d31a8eec999acadd334dda3263b44dacad02c406eecccedcb18d1d35b)
(br 136
(chkN 9 4 [3, 3, 3, 6] 19 0x19cda7d8ec33edd6b19da6365cc5445ab6319948293c713b67dab6c39220d6934ab656df5cca5a33a4a98670300f28dc5e81b6ee84765dd70b9d9d767c23c817ad05b26858ca34bf92e6316877d6f9315b18dac0c33968cbd1817f2a3ad312ead8ebc9bce3926d7ba24d7416bcf6ad8a6d7246c05ff0fbe6d80d272e6775c4d6e83f2d0d8318196bca4e3806d70e01847531675fc94bf66172cc9d598dcda83dd2cc5623f3a7d3681bd9c3c75d868ea784b32690ec4030ba119e32ded9b2ec3258c16c90ef2d65c439297cca93bb6606fae2f4631d57b017e8eb20616c0ca72693961943c4fd6a5aad832f5aef632ce4c7ea5cc68d9cfd0bd7d6351d9b2c33f866198d9e4e487b49d9aa319fab21677ac6fd6d3f56c0c2f6cb196574b3f26dddca1dd241d8bc2e8e19c5eb7e509749a8c5f8e18cdc5ed9f9557b28f2f08a2a35dd3223d9748fe3ed9966ac91f47b2ea4adfdbfb2e86652205fbd6d08ac8c67459ab44b0a10318c276ca3f859034bf5cfb22c631e3a8b3bb431d91b0a85e81d93109067b20618c4edb4fae2744a18b867deac64b86407db662ca698c46abd803b2c3974608767958506b201a0c2ea632d9c3c04d9ed8628f4103166f7243da18b3dd03cac607bcac687d9e38b331e541b0a4b6db401891b624c6590317092f624b2076619ecc1adf9023da4c85e43cf68961b4c2680d18120527e46eb643e7b0dc6587fc80346935b2a30c37671f6d64793795303ba1e1acbf5b45b33b2c8fdcf1cfbd9297d859726875d3d)
(br 127
(br 153
(chkN 9 3 [3, 3, 4, 6] 17 0x499ec3be4c6cc605d89261b630108fd680f69ece7a2ce04f2ccb8da1e24c458e2d353131846895bdace0369ae7ad31189da8c2d56b3feb5016d4f53a459e5d8231667238d88bdb91f8c23899503a43f4fb5724cf418e4d9c33c98dad40c43e4c5e898de9ad04732ce9d19d2606b5696224ff449b2e27a52f893cb81913dee70adafb8ded760bacc6c138781ca51319ce930da3833c8e265445b3c6d27a45bf9305dedcee7a1e19e26178de5dd0c40a0c06011d01409c69d01e94728817a6ab4154d1b893187483d2093e8080d8ee9ba2d749e9f4ad4981fe83d7681a888b0503d26315ba7f6ef6c9319153f488136797b95176fcbd696d18f3c32c98bfc8f86eb409e9220184cb4d449e5633ae19f5f260d44d17ce0d50c6d778e0bbd4c6f64e82a261b433d88632cf80acf6d274cf90d1f0c99f2d1646c86e7020cde93a8fa9f8b4bd024981e5ed0edcbbd026559e59db2f729ec9)
(br 145
(chkN 8 3 [2, 4, 3, 6] 14 0x97a15e8bdcb91046d471daa11deb5ad3d1deb5110861e232f24d6bb6da197ad2177a5e233a197ad77ad465d365e1bf88fd2b50465f4e8e32f5ab5210dc1df4a9db76c0c20e8c519ebb6d44177c9a69ce26d13d80647fb4db239ed6855a55adb08e4d089be90191c206e55570c7e7678cf47813239ba43d215aab76c3b53b6c0f74e7b080ca2d2daa306a2e69ed61ad10db6c2132881a1670ab0c51131451ee7432b4f40d89ce9cf0fd223836c305531451ee308e6e90cf45b40c3cf9f4a1e2a0561b6815e7b228d9fa55b77b60442933f409f5d0b2e0986cfa5b810178133070c19f86dad38e06dc37d519dfd7c20a62fc35ab4bd8b741615a8a62ad28e00e1b4cbcc3db3d06486158f84b0f6c9)
(chkN 9 4 [3, 3, 3, 7] 18 0x375e7b64385d1c8b6d8c2ebeda2c5f866511e2e29d1e2f0cb8bc0da61e4c1782f952433b65461bbd9473f6665e79af656d2a08797ed36db3be4d9c230fbb6caef6bc3e91da59e19db65498beec678de01b380367d7b29943f1b0279413c5e2b9211ef4151e0acc827f816e997e8422f3bc56c287949d21e917acf2dcbd433bf26ccd21571fd9f24570608e2667e56be6c33cab6c8f194accf0aca7248f0a72406b7e15ca670aed990072a49b7064924958ec45afc3862e63e6f5f137a404d1f49a5b6cde619f662cc6eef6be9f8cb302f3b518c3b323a48e05e755a3dfa3d3687d9bcf2865f7de85e63246c4782b47bcca629c921f462e32999bbb7b06ca66324c06f89a3d356e2cf2f0f0223db5e74bc8be321c6d9e3d86d0f47076978bacc3fe9043d28785e8e0d8b3c36d0ed9d1bd245cd8658d9f241b0568f739ce471b5d9669be3d20cfe1b691da4d2872409ce116bfa4652643dafa4d1c4ee941010191c6f74c331a4cb31ec362604c6d0d57a41be4ff1b2cded6fd574e167f4244bfef75a64e1f949b59814f812ffe7766069200ced966f0c0321f062233ce2cf0cc353136b30304d0f48458c6c01a0f4a6f8c21112981a4936cad30f9367c7)))
(chkN 9 4 [3, 3, 3, 6] 16 0x19c0ab39233ae8f36be77e2ace44872e8896873b393fdefca61467b3a320c23665339c7a2ef4dcfcf3f465ee8d0c6bf8e16f6be739d8e5b3d6715747f75f0c05544415c2fd1644177d3b49ac33d2af63ae8617a88abae90b3964d72c9ae7a178d76534a1230e2aee74795787a8d8e2dfefd8eba690fd73f0f427a5d8773dac9226eae5ded2ae15cff5523dafa71fa5dab958b5d2a3b7adc9898ddc321bf5a604e0df47bd21f63de9b347f1303124fa4365cce27d71db64694d28ae803b3da2621c58100601f999633752414fb6c8188f0d693da438e5b1314e86672df5e4c63007266449b4c9127256c4c59e1b4b4cc6f6446c29a1869131b0515a5d6e99631a4e70d993e90dae4cb423d4c33e91321a8d8e7b3d3cc34951331d188f2646ac0303db3e480d1e35f58a890076d2492ba5e9a955245ded8123f6916db6b0a006254d3b66090a68e0afd5918f81d25417465aede358c8a8bc5535d5c5532d22a07b79ced7eac88e446c4c5314c179c4409adfa46c35d93ddd9a6cd0c5b1a82f1abeb0cd60ce6b7a0ed03ad5300d0b5b6c29b594f9d6f5b784c81b84c0c860cde8489a5343ed185250ff42c8d94d0c650864062180f6d6fdb46176a4a18868ce8eaad10d0bef5c3209a9f9d5ae7d0190c21a7446331f817b7b7fa5ca308f532d84eb4a7f2469a1aef68b6bd0574d73ab50c650e934e6955c6443358cc3a13d2d45af584e5e67288268e21b381817a3e119c7ac39214f8e86f7a8e99193cb))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup37 : ClosedState 218 (0x2000000000000000002000001000200000000000000000000000000, 0xaa0002fff800000000000000000000000000) :=
(br 149
(br 99
(chkN 6 3 [2, 2, 2, 5] 13 0x9cd91e5312f528449d3ced0e1269aa7461ce9517f425862a61f9967a476c9d18d90f4e04d34363dd1d5)
(chkN 9 4 [4, 3, 3, 7] 20 0x36d5775b4b88121a2184f882816de04a9a8b8cca68c31ea184c59327357712c8c874669abbcf08f17825b2479af3a5e05f2f3bc5c29e979c51e2250d1787385e26aeb78bfbca2f78ab2547b6f9cea51c710f7d86cbc51b7a9f8bb7f9a50f0faba8f1198e5473f5a28cfb9cba2a8a8fe204d3d64547d47a9c3a139c0ad2bd4d39f0864a89a97f682689a9ff3ae834898a86f3a5e0a6644189aef3876f399176db0615e641e9033644ca81f7a4e8c4189aa7643f536c95064a76419b2565e2ed4fdbe31d4dc73594b2aff6ea29fab2542c81b4fb467424d1ea9f38fdeb11f5fe8a36f64a9fa768ba9fbc6d855580bcecec799af782fe70a7cece7bd1e5708db537bf098f7e8fd30c246cfe4fe6a547dfbf2502f122fef5d3094cdd11e9f39f346dcbc42995713205e55c4a6cfcf931d65d930a7ce546622b3c5585ec00dd6a61aaec9a12c873b3e24b3fa23d764f8c3a90af4e1b74f537bc1aae80c9403fe53525e2cba100c5932d22a02990fe068c08e0cfa97f381464e72b460d377c8f53e77bf150a3537bf357117c9a93b1cf65e600d92a26c3c83d21f6ba0a87b7c0ac7a1f9c4bd9e7bc9b4e943209bdb6424ad1a9aa31f0221ae88a67b41344c0c87a455e606b461a0bd2803a3ed10c95575d22d1116892801fea55145ad08fdd455de2191bad3c49d9709823e1cd4940d0c9894fd39d2863e052aea8cb3edb21752e982bfea88ea84530921ed164571790aec9a90c82fad12a1c31b))
(br 155
(chkN 9 3 [3, 3, 3, 6] 18 0x16406d20ca969c3e4ba04c3ac8674381864748eb39a26bcde846ca164cf797584b3d28b1fb0f89faf48b0e3515c51c3e2b2911021568e1f13f20d48d576c91642309913aefc82733248be30c8053444d7c4708bbc601dda90a1f4849c27718cd85487dc324431bd32ecf2ce338ac158f23e9cc26d855df381bfa74e5bfd7de8e3730f26940db9f90bde2e96ca63ed9c8e0a2f5239fa186c984999bd295bf134b2a4285215e7174639c168cce97f900bccca6cadfa2d85a4168c3482f3a5f465bf20435ea5d714a13895ce253ef16d761b26165268bf7a915dd71486d18320ae33b3ef75c138cf5e97a6d1810b61a06a8cae28d340964154f98ffb43339c2ac995e601290bdad2091505028e7f3eba3709a4692a07b4cb67c8ef0507fb4c0ad34233028074f9c1b15d94a10b89289027ae3559b7edffe7db4885a5ca4837cb7616c0c15a1e9843ebe5bd007d714e6fe500c6aa49429d738fdf8ebc7e33de8e934ae29defc2729de46e98bc23dca8c2f8793171c9f5d72535ea72203fbe8e434948a45084a044a8443932b24c25d319a78965ecb2401bae432593096290a9c88d9e673e13f6e8cb686e598794d28ab1e0bde6bd47f158ad982f5d90eac29c9bcc43192a27ce188fa49a402a9f38ac5cea14c2a9f2468161f75c2e0a764c8cc55a7b68cbd2df85e2e75c37b)
(br 131
(br 163
(chkN 8 4 [3, 3, 4, 5] 15 0x391aa88f42889728bc414dca286baebcd28fc7aab8ba53349cd5c39a23d4d0d1c9345e1e8399791dde8a9bc79e0ca2333864b5a3af2ba81f0974a68b6c307f7591d1fccd17b90d5863d8b4e5693443ffa0d5de87d1d2b1ce2d34465a71a53788b994e5157409234d88b5b670c6c4de10d7898ebaa7229648dfde2c25b31d77281a8197635ba63c5616714cfd2eb8bbc0be373f85d1d48b5121447b2f43d219f05e23df9aae965f70f025126a1fe9f280b81de874a24ba51c28a3c0dcebb218478bb1c974887faffae47bffb3ef1c7a53cffe2875f188e9c8a1b9465e8fc26c88acb4e878ab4a3f0c1c818a73a130665f94faf4557291afbb7de394e970a1)
(br 86
(chkN 9 3 [2, 3, 3, 6] 18 0xe251a499095f53712891da8eb600f9ab0e343a33e125eca7a44db8abe50dccb1a0623c932c3cda23e911d4eb7c8645b1bf04a75560a66ae430cb818b994f7c8063344a7eabb0a50282e0b8482a5ddac35b920b8b3574a3acd586b679a2469c3211d5f59618c3d20bb2d9494ba2d3ae8b5eb04c0c57ca8745a9575874fb16d442835a74aa30312a8e149470cda266280b89f10a206969dcf174950f4d3479220a8268fe41333887969c61beebe48e79533b28cfee74733d3e1136b2b5ca2aece1db8f7fce4d6bc55d9d2479ab8d3ad94ce37a70c99d4c79cae7eed6d09a8ed7c3c0c3efde64c773d0c43a78a538cc11a74a1652dbf0314eb62ea508fed0f4dd40192d683c81acd68bb1c95c504d49225d312e9454d1e4222e068b443359455d08a34ea08add697495e70c7d791f4eea24d5194789a6ba93da36027ae2e75252e91447652757f84ccb566412d25379250314f95240643796d1572517511d717ab9d28895445d1f8d394d4888b2fc951f81adae56986ace4a922e05cd5778a1)
(br 93
(chkN 9 4 [3, 3, 4, 7] 20 0x12e29cef639ea68888a9ab55273d4ee2ba00c542fccf82b6edd4d519d467fa7ad14ea6e284035de7a09ab7b3ba1b00c867708b2e7781f4563d0e90e224a8b739db91c8d0a00c2a91d1decb81a856a8d5d35006fa0eb4f364694eeb2f4525c8ad4235a5392e32e7ae89b29bc9111b36ba0365e8b5a36034469c178d81a86cbf1d0e181d7ea68b5d312f2381b4eca92d4e224068a0a455d14935c6c86b0c8d11d860606b90340fb8b3fe27f97cf6835d234d901bf729c875c0da6b469ca07d6a65dca11200c42e44824136a4746bdfe94d148a7031184e56e91c0ddde8dd23744a7406e47409f22359150ed0352b600d34856ba401a9539781de23d2e807f88f59742217511f0dd69a4883a5a99ffd53a62e212193414e3d97963c2efc9af38e735478a58ea3799b2a2192ae8849a1366f1c2f79878539ab7c8f531564a1a3231e4a1aea53f10c34e5346bc178189f73ac86f926db6ab250326ab7fb6cb8e234cb289ba79fd4d3e1)
(br 128
(chkN 9 4 [3, 2, 3, 7] 17 0x1f60d54b3a9c4243c30a44b0c8626d0d771cb525f4353ee3da5a89b13fd2b44964745aa93abc837b4438a4dbf437768a6a71d1078893b41d7bf92e2483fa9bb60630c4c272ae3450649dc6032192edc9075d604d644b0cfded2c8e8254ec307fb8c63d94ddb0338c662c6887fe88da743d2e2da9d9c21edc90f44fddb1443495ddb879271ddd7b630e9cce2612e86e2fd45b208d914c87a68a757b6928a07ba13aec121776d97e806b2b62d92948638df6cb62f80481f3adbeeae9c59a74ddb72cf68a7031d6d075569b717bf2cadaee51b73636d4e3bac322ca6f1dcf79db14b3951166c06ed957dae9e4e73abceda29b6861ecb8432ed84c57c83d4373de435f3db26be1703db454d09b2f0773d738354d0361ed83543eb04d4397c3e9c05c6e7bf92e07b66bff598ef24b0f43a4e78423d11b2134f4840e5e0953437b3efcd22aeb74e7534f3c17422b48446cfbf29e6f0c0b76a068b67b4b21311ae833b611aebac7459031650f48c974f30f09e147)
(br 191
(chkN 8 3 [3, 3, 3, 5] 16 0x98db1d09b0b0dcf818b207062d9cb09180352e7ce4484afd0319a0624cdc33a390d78bb0c0d959d15853f88bfa25031c5cf819c89e3017421b4a12a3d2110d9d442ba73cef6133fd87a4aa5463cb386cc35a83f86c4fe9cb51ea95b16a84ea27e520eb6ab6ce2b7c827ce97a8c3f91f977e54f2ed4dde2e860cae90c8f85dcd5b108ca43c35db39065e0d73635294e424329057531a18625092bb44fd1b2f171daa4baa375cd287d28b68630a933635d711c6a96ec79ad04b3509a6a45dde2f)
(br 205
(chkN 8 4 [2, 3, 3, 6] 15 0xd2f450894606271916c4c6c2ee184c4d4683fa5a70250db56135423b728d52584ce8aa43ec6b0c6aab0c38394486aa587c84bc5c54d40bfd92fe8d309355d0832f339ab9fbafa4a7c27d929081a4357862ea094f84ea18f65742ea6e90a7fbc7c26a1969fec4a378626b1d8587d737e7d897cb0ca405c979f6ccbf74e0d56c946cbfc298914f565b0d7105bca2557e4338191cd32ff492fff6553da7d96dd71af5b036b6ef29e3fed1770ce77db1c02ff8e7fdad3a55ffd0c0ba35c8e7aeed1b62e942e8692e92ea18e06234aab7d8d2b6ab219dfc9ced79af85d28d7e9ab7da128c24940bd285e745d2d910b606fa0344e242686360fd5bed611a8181f96f29284d7e81b0a3a2a9bb)
(chkN 9 3 [3, 3, 3, 6] 18 0x186ba32d3f174d4cba4a345cabf6864970c6c5d390ca26ae2ec72ae5d110da5a7012331703112299007a601a3a4a54d1a5fa474a092688a35245c114b8ec3f216a2e778905df58621ed2e36a929425711272ba842501a28906a8dca922e057ed478f8419ffd4705cefcbdaa4b2524282220354e17a921c2108951f5c43efa29c2d23eec94ae9fa77cef152e86a57f9f892294e5395de5cff0957a41769e3f638ea5243cfc4e7f9e87a0f5355a82c7123513547a4ba137f4ae19cf21fc5377890ce2748af9fe3ae42cba5e24bafd638bc5c9b592e84b8914e39de29b36fc2d8d853f78ee234d489bc453245c5e2bf68061700da6936fc21b500c6e5b122d4574d4905e8fc6a4743a47ed689ba4dbb71669c3542ba06f4ef7e6d0bb4f9fed3852875fb05e3b9f488fbb7e3b9f44a5773f0bc135684750a62f8955a6e7e9deb40d3a92e2bb9f8843fb9e10d9b7e179146d770d0c0184b91c95c2f14c72b7bb59d2f6dba8fd03147a5c8a6ea03712e5379e10fad82f4a2bc682d89aca3e38c713ed02bd3f27fcaca665178b80622cdc31b02ba5e73384bce2eeb1f62eab34b5f79a5d78018dd9ae2246d0809a2fa40f9f0e7d6c0c469be692586c2fa6bd6f23fc5e13ffc0f5e1be6bacefe49d0904c461238fed3f28468bbb7f40bfe9cff6b1c956cfd530331c39ffa7b1fc505337df78e73e3f0abf4063d2b92e1522e85548888437d779007fa06b9f9094890a71ceaf384f4e773daf210d85d9b5971178afda0f449346a1085e2748b86bfb677df6371a9358536474a2107f73c12369b79c343bb)))))))
(br 101
(chkN 8 3 [3, 3, 2, 6] 18 0x11b3558e735f76c76794cc78780184f3a4ed89794f9c45ec97c3e9c280b2f539b613121184eac4be488d9950a70b2453d992a4868548c7e3df6bf2f21e1fa3f5d85d8e36d4f9c132539c57113bf13d385ec9565325f66551c59130fdb3059782ba69c88542c9a99f668a4b2f0dfb0dba707f85f0aab1ce144811bb97adee70bd19b35e30bef3b1c63a682bf644a2020a1a934fe605195d6bb0a53f98166c882681b28970850289e7007b6b3098e74b640223e61bef0b50a5326f91f6173bf5df904ba7cd94db4e5e7d847d21536f325e8a26897ed3765e625d323ef0e79782a5a70fbdb4a8a255d0951c4a2e97a29cf4e144ba6f342560e72a1be4f39212f59f785d282e92f3e6228bc2e5479d992d3911b)
(chkN 9 4 [2, 3, 3, 6] 19 0x4f9d240499e72a952f456485056df8ada2bdd28b06baf510a52fdf3f2592cdbdcf3bd242a23696559e7015a5aff2e78f30375b9e4e14c28bb53f3e7198536525a4e4ad18f3596b92c38db0a04f46457a83d256d304576d34643a8e28231487d98cfec1e912cc2cc8938a776299df05ce8efbf27dc50a237ca2844e74819dbf28aa7e60a62bca99e7ce6c7bc34d244b30414bb29f38164844a4538ef259e79679e8d0e1107b2226f3f2f7a4814b7ec8445f460cf9e7aa54a29b046df90d1c3387290b5f24e3ca3f3b8c28cff34b2f39de6166444b5a25028b5139c04861b64b7e978e7a35a67eb511f3f2d343a484dc9c8b4d14ae9f0802c3fce30d921e32c9119a7061699127046c82f3d386614f3bde43645cad0e922114a5e0365e63494d92134e48b8d8b22b06df3a5831538f1c3525698dd3a98a0668765e6011284f48831325db0cb9e8b59e50cda567cc2ce91309799517a35d)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup38 : ClosedState 218 (0x2000000000000000008000001000200000000000000000000000000, 0x2aa0002fff800000000000000000000000000) :=
(br 149
(br 136
(chkN 7 4 [3, 3, 3, 6] 16 0x2b375d824afd77fa15c25d520545d5ee7d519529c6cd2508fd522ac98273b7bf13db60fc1389e2ba948a2ab7c93938f013272552b7a625c3388c796d492cdc524a3ff2ded719788abdf813e4f26b7a60364f0d88b63d176d35296c8f687f3)
(br 142
(chkN 6 3 [2, 2, 2, 6] 12 0x2c96c4b248f11534618aaf0085785625d49630af0be616fa54d28c9ec9931e716343e1491ef74654d3491921248a8c80aa588c6f62f3816b123e944aa33dc3)
(chkN 9 4 [3, 4, 4, 6] 19 0xe226818247e81f1610aface9aea921fef0bafa7d8373447918a7f143d9f26a1148e24e69ad81a1e2de073a0901beb128c8602175f50816fea1e53036201d3e18b21a5221e700dd6a60fc9331e209a154d389bb20ab6643ac74a78ee14cb49863ee8e4c0c7dc9a8d8764337ae4c8db41d74f931951d539d5526018c9aa110d380b0c00e4cb40403e2c6f493138b2a52649b1478532f53cc648ba26a9b49c4baaf34e9f9c34e8d4e9a16fedd952290223b15b83035249301b3ffc3ea83f827b34e126061a32c487887c9d5738c33da74230eecb24e21e70261808f52649a9d66859dcf15486c98865874612e194e28ac384e1561aad1a289a8b24c342f60559908cdd3fb2d89323d8b9c0639e4d0a545e225008275d4b64c4154602a532235efff4155fe16634b27bfa62b6c22eda76457a15d932c85c14e7fb51a29552261a588e7d28416f4d55d2b13485df68453d2d512e3cb7c5cf16c63ba7d0fd13c474858439c499fd315c9a09bb195d522eb08affe84d5de792ef7896a8c82509ec983573cce027ed8bf5efcb7c4215786713fd613d937994693d25421119f61311b1616928c0e4de6da698fb93053a727cf4f8a3d349926c51e127f7fa0324d1d6e0dc88604efa0343ea817f12180c768416819b53ae2c64c0fb2547d6b3aa11facaf62a7322da498a4e0c13b4f0d13c9a0c49a563d662543c5cf12bd857934cc3b963)))
(br 153
(br 125
(chkN 8 3 [3, 3, 3, 5] 14 0x1268d51aae1197d384981c6ad44706aaf25884ea755c9baf097e181aed0604097c0a3fbc9d7601318b5589ae5ec01b93d8cf3c59a4b96955a2c1533b70e24d86825d3f586d2ca445ee9b18d0a64a863234c0d89c811ef4abb978d80626806c4e401c99b506335a0df033923918d1c8346517adf5a32f94887f16795ef9f58f24598182b66e5162ccced89d224b940f9)
(br 101
(chkN 7 4 [2, 3, 3, 6] 18 0x25f2528007eeccc821a4a234cfae075a234caec99342d08f652c908c97519349488d88dbd06bae17b2f75c0c1a19e4df52a8c8d519291627bcc79e51a4c01c9bae3612b39e81b9324d9c8d389b13acc1412f2fb325a40c7a432e8881)
(chkN 9 4 [3, 3, 3, 6] 24 0x13fb38d333e7857c68884797a9e94170df59bb2bc130959192785d898b897a50b994c93ef43387f8e248b92a5e86363d0d4338b5ceb535ad7126888456a92d7a50cfd7578fdbb050062fa43ec0d5f927356b7b1a0893d24171c12bd21f0bc69ef912f027c68bc6c491799d6be528f425d7c7ebff805caf27f95bc94c70bb5e371adfe39fed2f02ff29799d1f93c08e6bcfe4f43f845243546a49e86692271708a4abc0b93823ded68191a469106cbddfe0fe0bd2f0d45caf9237ef0eb8f50ff43a1223fcd7a93c8d0e846faa575c7bfa4688db7a5e2e4a9226ed4c9897b5e9525466391da4e431c8c9b3f973cb2a3027d3a65d054ac702097d40d24ba1eb6529eb46ab7912176964d16f3faa4ec106ca9d30506c968c7a91c756a0a59d76c81a22b508a69481871abdaf38354bd0f92f6a8d2916403594b9ab39e85364362e1be521bc7930e7d306793d30503594ac73ba711a920337c53b74076d24cf642782393c0e4d4e499100c18ce67a6067224fa6933b0b2f527c980323a683d20a09e4e19e9b4adfb6c7a93cd3bd6706d0fbd64828334af20bffcb39d8595ec6c982cbd5e23825670fc9e920a09fe415167613e5ea7c702b291cce1215d27915f867e6f99caff349e19b6e92476e813940ef4164c5c7bf4c65a526234ecce97abc19b391da479b3b62e4592e3d180ab215a3798b92bdb1)))
(br 157
(br 155
(chkN 7 3 [3, 3, 3, 7] 16 0x9a955ac29ff93f8bd0547fdf08fe1170abcca60cc56cc14fa5a31a53ecb3ca3ecabe8b810594a6397e90949d1c05c263cad322135ef98c63fe665c3318bf918d2a10058e485414d2d3054ac405b7c69a5273931c5029813379b263033b36fd164e310629aefea7e057a568c1bca85362d3a33d4152a9)
(chkN 9 3 [3, 3, 4, 7] 17 0x4a2a0ad304d2a2400e52a530a134aa92c84749b52863e540b2e928d02fda4a7e6b20a5a3ccaa914b482a5622e2f4a6f3f2434587254946bc8eca948938d3046850c42faaa9442e5e6ec32a522250272390fe79aa3600227cfc94d6611ff2e4ab790559d50958808964ed9908d9a4784dc202036dc10e40127475532392ac41901a39665648c48c3b181b114391f33144d1903696b42681820134d15348859fb239919b4c29d334816345dd7319563464146a28b36bfb9d07cebc29a382a50a90425f7a0815a82d2a87cab425f2b3167e4649c884b064b18637d1e40d9aac1427801274700fdd918f4c152b106d852be4940a5302a562a447c0a9a52235f4892815c8527de1bf27921aac648b182a2263f2006c93a50aa9622e59052f455a60a44b20aaf006c82c120b1d1cbc0a12fca56cc04812a4729b6cb3d213759e52a05532d0239524a9e6af5908e947c5c59897d99693ff945b182705db35f6dfd9956618c0c154cfb59c3d1c22030d90f4c3cd99bacda7a5284bfce919a4413f9c22a59e9470b363154779c914f6c09c0d8f4f5e2cd8cf30fbe637956925ca1665459b193f947871945cb3d305d9c31a687f107e59ff02935e489e79f2fa3c3))
(br 125
(br 151
(chkN 8 4 [3, 4, 3, 6] 14 0xdb03698d3626f22e283f8948632120408e445e34af02e45e409e496ab7f88ff8b6d915dffb6c0aa86ddb0ffe01a38d3fb0ff1722c1a12fda2c0c871ff917566fb7c4d2e80f9110ee4de0a606946f2bc2bd2e98107f09e57aec6f11c6fb7e5f0425e069516519a6052f5549abd1fd1e699a64a22e2f233761a62e941fcbb97a2a18022e19f34587156e4fbdb1c68f4e2fdf3c8f7c8c4e6981a534e8d5651c5e5037edbd50e95163293fcaf4228610f4c25cff125d04f12fa8b22e8c08048edb39650fe650943d5c7)
(chkN 9 4 [3, 3, 3, 6] 19 0x59b348604aeabf88065e82dd359a1c99c814c875bec99c9f633ef84f196be8222c30d124cb6d3c031129e3222c31651da6ca4fcd00cb7f061227822078604ca32c955fd29de938e453f4e4b08d3170bd34092705e1fc088ea7d394f5becb56ed296fcf56be77e57af5063206190d5d83147eb651b413cb42ee7c9408cb56f48766186068ed201e53921892cd9fe59e53b93f92ccb36be008bc9d1c598189ea8092789c8f93cabb349f7947665c706a4b662dabe4642bc2fb3057aef1432566aedcc3c12013e8290c21035bf368da5be430327c984957a4f34c80dc31cf81b88c93c7d024e2ae434e4e8483f93649040aadda50c85e29acc9c544af59308eefced92605e93cd625781957e6a750627aa03ffe6c989e9c4301b0d080b8193c0bf2de8b2950c17bd57a4327f2013c0f352af425b287261e7493c657a4327225e8c554a6f3320ca2f179312b3e214eaa252ddd58c3b61b7edb7e4867d9f7a6c345017fb23c8e52706d1dd7d14c845e4a8d34a1291fb3cd58fb02f3c6ee2c120eae8d41beba446bc2e2db33e94c17c8498be5299c8c832a7c6ac7de99c8c9b7e437d0632452bc4a329a2bcddc5f3c3c81ed90c20d9fd94de68b1662f6c8b24b9791f696aa2abcc84a31eff538bdef0951c5c72ba391cfa59255dbe47c1af42cf6d2bcf0d164e127ac9c255993b955a2c0af33169b1488951629a2c897439eb45c90951fc9e7ceecb3495505bfeb8366411dc48b3324ee5161cc5ed9587))
(br 165
(chkN 9 4 [3, 3, 3, 6] 20 0x1a7a5361d4a25127d04fd893667d291e8abd6b3d233aa8943092f2aa942748a486d2549e12d579128936c742103d2143d10f4a73cf6485a0b86de52becfa4433f905c5ab7eaa1bd0da87a50d297d49e21e946627de8f206521434d9474d8062532e755a2d06144ba62a6f128367993d220edbca9836545c0d74f98fd8817626900614132a53520aa19e8ab851ed502f3c13252327847bf0f7fcf8de9a6ca62e6d8ccdb1312537cd5e990945ef506ef44a15f47bf523d79f0d91faa8604f346625bd19b550c88db523326b9e7b26ba0ab118c98c53f8563f1cf175d2aaf56fc14e7b0a4c5c459562556104a2faa53260de546526c479178ff36df066c5268fa3167a459e987328b81a620c42f98d02daa49e5245c9fc598daec9819cdf6f91e36f34786148501ec98797a0a5be411c161eeff07e94afaa02f9e786d851557bdf94d4c984ba4c49d9c6f910f9300c29c74d289493250a02498bd4b13c94c25d253622ac22e30d97db4b4d7402e97da6c5317f3860a8521a4d6fc251792686c305cd166df82a3e8e5e36d49c892a46caa0ad7c15f6ffd91e0df9ab7eca47db2a8df4f0440d64161f2634c9ebd21808d965260a03ce94c22a1b67fd9707f5a90f191504c5493339a1bb7c1b47d1837874e15e72db520c851a6c78832144593e9ae829db93a729827916bee74182e90db0b273624b4d518a986dc6c9d3d94a1260614053233e21b64d5e33d919ae74ba7c893524af213548c2a7ae35254985255264a339b6f89a57a3e8c0f7f4f8196f9c33b)
(br 133
(br 155
(chkN 8 3 [2, 3, 4, 6] 15 0xda11dd94f279548f7a75b0bec49fdfea2ceb7dde88c289a4526a9ad5262f40e1e4116fd545fb11d3d91b624c246b3147bb64bb498c850442815d0af13e6a0c66006af33021119de8af0a1be26eaf2788f7b26c4054153c4726052cabc4e65af966ee6c299324c3404bb4988206463429e70b99c49aca926bde7bc0866c55e39d0548fd273e91a70ce57a919caf7d0d5d08b62fd333f406e7ef50604d3d1657ddf1d30578153057b103878cf4e5d1250c98afd3c318776a7d2609edf188c73fd466ff931bfef493c3cd0069a13a9c88236a84275d818225f06484dec91490549bcf3e9)
(br 128
(chkN 8 3 [3, 3, 2, 7] 16 0x6917339260dd756a1e41d3a6e3ad1c47b6d8f7d8b843c0d894b39d6db650df75af61e0fc19a6fabc4d65b4235daa6db2b487bfbbfdb118effec0e9e4cdb01bf96358f16199a52abbc985084f4d24f894db426c0d555e659361d381564cdfcaaf10a369d74c80bede18774dcdb9341e97bf0dbc31715f26da6949e211c9af3270f08efb26c9b0c05747be97c980b0d169f9c30a9bd5570dd1a4d171bd0f1540e4dc4088be149b6f486d81b4c9d3893a726809a6935249d55dbb)
(br 134
(chkN 8 4 [3, 4, 3, 5] 17 0x32a4d506b0b0c223d45c2f9308e1a6823840827aa9545c37268411273962338fb4357937a48e2ab393c27126860991b21d16fa93300f38e7bb5bfefc73ac89e90b23626523d278b836579eff9c672f04f9785ec42143088118bee1ae813139be331fa86d2f53d49e2e8ebd3572abf4253469aa873455ab826829a437b262a88dcd17c9bdf06cdec788417ac6b8feb4843a50cd24f02fff5a42f06ed28627e695715f7155d34b5437a498b7d1ff6fe21ee86f65144193420dd6fb3fa38b205179d742204634bb768f2ed279a5ee5052d7ddd9148e976848f043dfe4c6e27f3e1167f506472340417dea28db1a7)
(chkN 9 4 [3, 3, 3, 7] 16 0xb0988979386d77a46db48b86722dbc36d0db1b33e1c3c276d9499d1422c4f7f4beaae837c38e7c30d82f8b2f0f3efc30ded99a8a0d94ed8cb10b7d755f57ec42031112f538419818cb11dfe064308a8d0708ab22c7486e992710fdfb4ae86610c6ed3861b1861b0309e7589a486bb0f470064ebb2e80dfe3faa873393d3e3261186a91c46032708e06db4532555dde8fb53006224f9fe4db7f8ce2f866d9b604dfe379a186271556aa30c4f6d1e13813bbc2295d61976d25d31618bbd7edb38d2bac3978f7f27478209ca76cdb4706e2f3d38063ef291ce6d43ef2939969c8f1a7584e48139b671f67d818920764fb23b7c87f5d51ef0ba6f6c75a4a1eb7f5f19e6d96a8b3b626c6e6d5981d3821fb7eb01d926ef7f01ce8ee328e0bbb7ba7230db40c7395f4f87ed0c87936fb43c879487a38a743f36a887b0e5e43f9c6de5a7378460961cd4973e7da18c39a07d2f49db2352fd2af0375d29c0cd2033b8a703f500d0defe2dfdb553d51e46ce2add7a447bd40f99d2486af11fefc5c9e04f291c05e344f13687e818984eb24f8782608f0f391cc3860dfb7641336acb6c6d9be35c40e9c67fd90062e6711c129fce599201e5d37631235540c0b9ac91098ee995861ebf50603471651e6df70f2480fd0f278af9bca7943d9db419278979b1c64ad77431cb1a49dbae8cb0f4d836aa262311faf49572ae44caba013abdaaae5614269554da7bd93))))
(chkN 8 6 [3, 3, 3, 6] 16 0x29cabf415ef3d75c290a723306625fa37853850c35bd308c85eb97a14e56deac66731a166ad4fac98a75202a9930a64e35743993015486de4ae3ec6fdec21113ca516020ac26f037f27a90179f5622bc3616f9ea68b7c5e3799c89264d111ba33c99d5605ea63649abc935599ebcf7b482a1e45d3c3833d9130f62d770c49832b65e7d8dfef3ccd98661992347aa4e64c0a1bd75af16a8c579754786c73f8572af26424d616189361abcce44c30219f0cc477e42eb38dea70a85dab39931644d274e7aa63f)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup39 : ClosedState 218 (0x2000000000000000080000001000200000000000000000000000000, 0xaaa0002fff800000000000000000000000000) :=
(br 149
(br 99
(chkN 7 2 [2, 3, 2, 6] 16 0x1762d86d2d303a0e9db485fd923b6e15ff9dd9bd17bc4a6d3fa0fd1de367cc195e84d59c74bf419b3e6295973e4189e9ae87981a9e19fa320362941740a0ecb0c6452132a29f369a30b2853653324300ccc39fd917bf42d1f45a8f53d0a51eff9f1772b1e2e832bb7ad3563bc5a5d176ad98abb2b39b9fafbc4b23f78818549c23d2e9a993)
(br 123
(chkN 8 3 [2, 2, 3, 7] 17 0x34da4246301a5688c3adbd2c89320b5341b92836880d4a0b44c952e4dad1862dadab87366f31c88f39b379b286aad5a8b19ed0bded2d0260ded728b0755a95d40c5304ff4c6122f74d275a0e4b70d5a8b25750e48c73fa8b195d7d137fa0d26877d91a77a5a0d0b4e74d684dc3a21ae2d06e9859d32d272cb68c756ba8605ac606dd3ea89a62ab257c7ac5b685b27fa1220d56c6592a7ec98f62467b5484d83033653474971a70601d9ed0da33657409af6e60cdba431929b426864581de81)
(chkN 9 4 [3, 2, 3, 6] 17 0x34d8f5582d63cc97423dcfd872a70ec618ce5a6139d0c65a08fbbd5e17934c323e2b9365e0b7f43f0d0f50fd54361c7b23cec0c69918a62303020773af6537d4a32acdc69419a9b2a2d8c59a571f98ba5efdacf4f8859ab328bfd0a6cc956860a654cb68a632fa29964cc8672062ce6c5db200da68f422655823cad5865ab42335d02d4795a26419fd8ca19fa23190cd4df5661dc19fd891f6a6fa29d9a885a7286062ce6c8446ab3eec898686f6e813eea3ca835c9f56125dca555be2aece5299f61794f34cc55a9fb2b33f5565d5169bed1e27c438d9d3c2bf5f438fdad97a3c2bd1e841af9d9bd2f4787e1696536a7f111cd3330efe3643427590c6ef07e8f43544d0e8498bde1380ff43ec4a6c4fab3749d747eb77888f578afb2da3293aad66c7e910ac88f03878bd2c98647da999b1d141762c3c5b29061d409984d56cab327426819751a6619d9a504bea065d12fe9164ab3dbbb5b6c8c601bfb6f39d752acc2e253b09b767398fec5d1733d3156c7c52a19b6f553be1d5653ecd0ce52cd51743225a6fde74be6710c7abdbfc76b7a1e9f897a3cde23df62bf1e878a2cdde2b9779a13e501f317e857b28f178ed0bca974c78e69ac833eef12ea19e685d19126d31e518ca62b9b7f50c9a9)))
(br 140
(br 157
(chkN 6 3 [3, 2, 3, 6] 13 0x1549ea5e58c958665c2fce1549ef22dbc8bd8856aa87ebb63532f14b4c041fc8e97b4b28554a4f7916c2e2f45b13c92e19105a2f253b05bf7e1bb49a37a5ea71dc9)
(br 153
(chkN 7 2 [2, 3, 4, 6] 15 0x290ef0d93250e496b49a025d11178eb19932531a706754640c54f0e065d635293644a17863870071a969c18d281d9fd06207b6a7823f5b1a49299533f4c4442cd6a90a59c8d38a4bbdb1622d864a93390329ce5f48b2221d16ed63534600d56524a2329c98031993a702f7bd2694af75c4a6ac77685d8f1)
(chkN 9 4 [3, 3, 3, 6] 21 0x14c584986847f293ad37fc3856edc3a4d48ef1cadf0ee3d7f580bc15be21d9f8c0f1e69bb6534dc403336555d18e43be1f88e3031955d90b7f34cd5be1ff0ecab7aefc8ab03599baa15a069781f870eb07fcd136c4f25f44d3bb1a53a01fed994e9fb7c18d765217f3eef0620613fac389303bb00ef6360b9ce25324d463b0bcc5646de969dd8db03538dcd0dba704c391d772600c897b5a520185d8c05e065702f0316d6b126d763493313182fa723863d6033be1e5f9409d8e1c11fcd3e636f821a7f1189080c8d3795ce36c27c98879ad6300d4f62466dcd8c6ce687bf7789bb6536bb541dfd70e22a302e0fc5e35eadf2e30e0bd548867db43588d24462e70d56e182ab181c38072f73a8c253404d9edb49a776bd3b0233a7d270c48db41a52ba0429b12e84681b12eb0f35260dc53c315c1becf3b49dd9654fc530339fd5865b6f64a50d42d9247ce7a22210c3a4a509bdb62bb057624d46af5fab2d20d589345ebbf28b3b1fa1733f15434576233435c6a61c0d235897ff2692e02458c22e48bf68c4446f1d817b324dd652111635d0ec871261db46f1db3c1dd9e9298221a625d63c33ca6c4f1e51a27d14d82698edf953e1d76c64dae8a84e1664edbf22303167e48e91b7054e4c31c590f86170bd2600c3a2ca56f7782e47699c8db0323b4e344dc9d522cef670ec0e68c3cbf38b276c349c9a304d3b06f90047694c631d1225d174c6a40efdb11cffa2bb77fc9916cb837f6ce735ce07e8c0d6afcc9a7c7)))
(br 134
(chkN 9 4 [3, 3, 3, 6] 18 0x17b664d8e7b450f60322ad0694909faeb147f4b453e74a7be8e8c692aa864c2389875ce49428aba33488fa03bd412f40a8b1007fb86941d80a8bd897b1126065d619ed0c590334f11eae5d7fa4f10c24fdf43047dffd00f761e02791fd6ec3c9d4fbd01dfd21932eb0e8a5b3047935b00d1947362da8ca3a7132a31e4c760f7b1a2a3adfa2bd1478693bb2f50c4dc9e1788f4631a5e6f86349fbd6c6725fbfd0ec6f8bbf68435f17aed6d1452036328ca4ec27b1e28f146935b19ecff8e24c5eeccfef7aeef414fea527824fed6d8e866393c3fc632e84b1c95545db1a4cb6a51e01948a3175b338971c5f6431fd8a28ac7a318fec0c31d1f3c5d918fae22529fa1788d3b1f625fac6a345bb1fac7454d3c25ea3523b02ffa44858c39a3c304f4ac5eccc6303ab2069a1f4078618f0eb557076e534635d2d07b01deb18113b7a2ee0ec9da5d56fef1003fb4b89c5b7b073faa78b68d170c3ef8b1ae9474e3b22421654ebac32c9dbdf4724fd538331d08f833b135fab35a2cfe916328dfb1441f6a2aea9016dec8bed4b1a8b18b)
(br 146
(chkN 9 3 [3, 3, 3, 6] 18 0x4991423ca2467d8a833756e4c513207f16275cc3b1b111a64328b513e88d8cab11a0ec8e8c419395314d6775958c08e2d8cb2871574632ac0cd1e22243930cd98af202f935bcb7a71831c5a924fee2811935b296dce517289322e2528bbbfa0a637354443e56daaa2e385c2aeea34cc6fad83eccd1fba14fced87da3ccc478e90a2b93ce50eded8c4810d4e3af405efa137a4313d6e4e49643f52fc5b66dc3a8b1a9c71b2761071554e62d4526ba08b5d191163269263a9b8a18f76a9ef470664f2de8668a29b189a307746510d24f9319462893e526722886c531be80ec5ef7e4fb8a048b19a2bc9e5268a64c613d36ca4644b331a4cb3ca22db046ae2a1e184d919345218ab532cc31b39d3750dec05e758ad88d1d515993f25996d461349a28f2cf9d722ae2c5e9)
(br 142
(chkN 7 5 [2, 3, 3, 6] 15 0x2981bcfe86b8626fb1e57f8aa5e4eb5b0bb5687bd27806ab0e3526fc237aed1c78f63166c6529bcebe763c93c15b4e874d81f92131a216eb4c4efa453451c818c916f53636ebb8a723a0476f47480353dbfb0cb154828d750ca406c6f2176298f0e6c7931d190e62a4c751aeace9c3ccdd99b6f2c651bd9d819638ab37922edb4aafdd9)
(br 138
(chkN 8 5 [2, 3, 3, 5] 14 0x3519b2181df4f44860f9445381cd84c688d0327e54929cf2232f13f037e6c0c37e9e35274936434bc2ed7d0e43c9f5403693f4ef4de54913627f92e94d9c6517d5c7024036db2d1d7defd2f05ea2db21fd8d2c3031beeba7003cbe48f27ad803219d8c3794313d0e057ddee7d1a446205252cbf4826defc81a494b39ea43694915606c449f15d08f499333290950dfac7f3544396c4f339efc94a8f2d9)
(br 144
(chkN 9 4 [3, 4, 3, 6] 16 0x19d7c8e35f12475b338af8a23bacda8784fd213f6c13ef5a475b6c0c64740193dafbac4ad84f02f7ab61287823c7a71fc897e9238c301a56dc19c3bd2785b719380be356fac27ed8e9d67129a7bc89230516d578978feb49768e2ac8c57a352f47f554a671771c9e8f04bdf824060fe27c8f1a11ddec313f978eb124713e35f69f2230300c3bfa75e1ad83387148d0b949e56f1e9c2de95264f24d45e57af7890fdf24f69db24c6393c0fa5e23e9c27d54a250ba9127afbad6c8c47118848e534e7be36302eab526be3dfad9759a12ab2798e1180c9e37a5ed7eec53d6c195b27975477a1496f1e1e4ca305cb6ab09bc93c6349bcdda292f45874705c77b1e4cc68a49d18cd5dc9a9a7b2234de06f23fe899c632471d3dfbf4af0df696d3d788183be883f8694a38a6712626c861918a3b60602958e6c8a043aea957a9da71e4c2ca90b95644cce5e5158c63a33b)
(chkN 9 3 [3, 3, 4, 6] 19 0x8f0c928e8d04f3903630824fbd16c86076405d362f9331aeea8c39797476438a02ff7654ef5115eb649e6351083d6fbb263430efb377a4e338c43b3c0dba73fa4bfb43a5bca600e1fc8a6b347b60069b0e0194a5e4243f91251f682f7bf610a3d6447acfe934aded047a08903f2019108de93c4e818ee43c4f75ee965b6086aa5c9a67c0c53722e00c27ec4f2a84a5e6736f74e45c748e238bb5b6ea4d94dc25d6c4f68392391a3d648ff4509592ec2ed7c0f6c23b1c0c4c1219d9a435b4381807140351ddfbfd29ef7e475913c01a3e2855a7fd88f4719a849fba0989f26f64c9304f7564b204bd9218d1e8c08e46c68f8a08f6bc99676c118972318102347b1c5fb5d00d025d123f48e1d03177ee1c1344037dde803e2f533423bbc5fe062bbd4fb09eec3823f2ee52fb768823d9c0d148e937b262ae6bedeaf29318c7e91d8c0d26049281eea4c389303bdb2c447a2b1c8e0428ffb1275bee2b8c7d89e25fa23ef40d8c13d46a427c949d91d6c6ce2ca3c4ffc729863c72780189b231d8d27fa8617ed9d86473f639238c82301a3edbac26f7e0fd47ad81817f5e2b6c01a9eefdc98630dbad5b934181a4d90e58c01b187e17872c78e8a4f24d64318959fb1658c9e14e4ce7ac23e1c2fdb3bc333))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup40 : ClosedState 218 (0x2000000000000000800000001000200000000000000000000000000, 0x8aaa0002fff800000000000000000000000000) :=
(br 129
(chkN 8 4 [3, 2, 3, 6] 14 0x518c5463151ade663133b2adef324ccce6af88c4c3e7b88662ae4d9fec1488e42131f5aad86f3330e508cf2c38633328cfa4339920e7cccb12df19917b027d3831961a6dd6ab065340dab69c911198449ac335846ada608938d787afb8c66c5293a1c44a8e1c5bf4a2d51810624e95466699de8b3477613788c5b51ad277074c425f7cc7b6191f94786c79ec49f6fa5443f9aed86e34d853c33d8ccad5f9)
(br 149
(chkN 9 4 [3, 3, 2, 6] 17 0x146066486853d5e1a08c368ca78b64a2ea81a275d8072408b24786ade06c942018cb0e9c299f4076f084a6068f857a3cfa23d3868645749ce853727d02c52b9e04267cd898c0d22c098a9e8c19a992c9c38479de4e39056740264fa03620d251c92d3d198c06fbcc6a392f629e1285fc74ab23ebaaf07f73ce7bed36a8660d734356f0cf29961d08669325920b74f3321d1e29f265b00cca563c44399b89ec1dff6660ed58232be8333a7eaf023a79986716db957ed348379873c18cbdc580a66ae8c09fccaf4d174279c29f3aa8504db28baa53d6c11beecf399965af89da338acabca795fef2716ce354cc007d4baa7e3b65a6174344f3c182be464db253df6654609ecb6e7d51a9f07769432b7827ec75627dd915e27c65c48c7d1971a783ab6c4a98db5371d3653ecab91ce33fb03a0764ca2a462ce515e2b3ab0561d1e16ec8b647f3a8d2c9a9)
(br 157
(chkN 8 4 [3, 3, 3, 7] 20 0x474a9fcd1645e9938cc3ed1e249b80676fc6e8ffb12e3c3046cf7d8cf6c29b16e8ee0ba43ed8dcf582b67364a0e448cd66541496ac07232043f10efa2f21e195596905ec61682ab37b6606ec6b2e7175582eb30e6794327221c487dfb23f299db65432dbf0f4e2df89f6c2747530025b66ab055c604482e9f3f23ed66c69b0e70a95675618c88e36359db398b02b7ae2f331163ca298036d1141856680ced85534be61945e67a6799f66dbeb6e234bcced30cf2b1b9caa906333ab0a58f2814e5332bc4ec71622c4ec7a60646794e42981d3e5a6568c45e39daa46fb1e170fae61c2dff5812f5fa7d21c5d19c659332ccad58f78cecc33d8ec6d38b18b4f9966ad2c9)
(br 133
(br 148
(chkN 7 2 [2, 2, 4, 7] 13 0x2cde619fd83356c859ab7ac2c33c89690db63b29bcff430072659322de180666e724d86d216c0c62c79367346dc98ca1801d94731b4de93c38ccf640c193390ecc918e98b18e67b272c3318b3574871ab4f45c93ed9f7629bca4c9a6315e2bf8c13d52293624998de85352f26723e104ec50659bbd25ea4f7429f3f25cd7458ab16842933c6485)
(chkN 9 3 [3, 3, 3, 7] 18 0x12613b8c0d8649b1d2f8725e3c988881c696fea9c64de831f93371b0da5a604937ea9dc50ce211b1d558cb600dbf34c9e43479fa3f74ce78d3c4381a98bd926bebdf29317b26c90da7660bd60694d4eb263fc4035683547e427e779e70a35348247a100c71324681b6c039d6211ee406843229a5eb50346a6b4f3e093db4784799f90304781b153f5391ace6853c99660c0c24c9c07b6fa6104e07b6139be2323df664280618a6975845962449c6df1590a789e36fccc21d88188a4e18134c3ca1e7446dfcd37d24992714e532709cc8cca75929dbf14cce67b4c382732140c313e82a8c0db6f400e4d96991e34d1eaa6779330c751d9032cededf803b26f847529266efcc930072f87807b651a190e6424c0c4ec419c7f21881e684586040193dd83103192736a9f7be736044ccf265c6c6790ac31e6b6c4c2337ebcc140b0631f19478619b0c158ed97a5da9ec7b2c20a18e8546c6ce0678f65af814ced8870c0a67f312e42c648330311296180bfd2ec5464eb66780608feb0a914fd7c9bb0cc212792bb51e3853818dcb7cfa635f8edb98e2336e04c74263b3db7e401b8c8b0d8e90a41475a6bd34e8c00d1d9051c4b76417ed3467b4f0859e3cf883d35253915d1a7c48469818a7fd2253c1939e6645903e3620c4893b8f4d58b))
(br 142
(chkN 8 3 [3, 3, 3, 7] 17 0xbab3051fa42fa0a44045de57d9e511819e5b375aeccf05fb6fa32be8320614547681d92f56415a7ec57877d2c56c3317a5a7569b37daac0b40c3aebfa556ccb764d22df3194c90c2802c60afb8fe40abda0765362be40ae861917a1d9d8c015961f9c7a313415a5da17a06041d73ea700ba9f6482ff902df23a1d4cff6b419d9a685185cae049aba19a104f66458c553ad92c81019cbda4db215d3e4456c3933051e728d303331113ad8ab1e203aed03b233b28e7cc15894c17b8c21c20085f998e9fbd67ed98fe066e71c2f0662a2f6398fc7b602f3347e9a69954ee7a9e47fbcbb151971b38938ea7beda67eb9ef2bb33e522c610fd38dfbb7f4ba650ca3bdbe404c69364547784ec617d318f9ada9)
(br 127
(chkN 9 4 [3, 3, 3, 5] 18 0x8448bfec337d05fb60cfeea86637c33db0cd6647555799fad362099acc5989157dbed581b9184f47fadfc5706643bd019a9d6cc2cd1e17013305d5a0d3505bf02af3349ba890b7f7b6616fef4cd762e5a05e433359a9075bd5785c2799aeeac1728e411bc606db9be722c93dc7562f5f5d7872cc3f282ab262721203943ef28959dd3ed6447ab033317a0cc4b1e55904f933b5889327be867f6067db9b3157949375cc5da637dd9e910e4f1504e06cb661400d1ecc554d6c59b96d8b30393590500d2937d8dc41bfe069ffd994b38634993c176c42b2e20a49e987ca053f27819be8719e5393accace8713b18330ce1f2d9063032765d2650ab60e61e4e6c17a07c4cc2c81af4cd8ce536d20a53abc70cb6fd2f870a58b91cd1aa8038759051864edae7679ea1946bae22c40b7a01fe803cd012d5d73224120abd5df6f139d574e1392612c3db33c8ea609db65ad7e599dc241396f1e9f3)
(chkN 8 4 [3, 3, 3, 7] 15 0x6da1cc78e3df33c9ad8522ac7660fd6d2d98d49fa23219118f8c9e5052e7c52b6f50b99e4e1fcc62b50c2a7b6472c8ae55221ca91338050ee799c447da3cd3235952519490e726753009b7fda951a1d1e519491f5801a114f03b23b837eec8c3f7ae5a17807759f1fa46daa4ebaa90a49d4290303c4b2fb5991cac6146ce233102930c68601b4766ec31ade6fb9e57a8c5e4991c93cb0ea473f52291fa461b264b9104677a6a3f290b91a876229057ed025bf43b1a3e2b6660194f952455e26643012f5b3948ea4e493150892419fa81a9b259cd852dd4933390cf2f1632aa1c668ea90af76f1196ca95b164ccb6f3c7a3ab)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup41 : ClosedState 218 (0x2000000000000000000000001000200000000000000000000000000, 0x88aaa0002fff800000000000000000000000000) :=
(br 159
(br 131
(br 127
(chkN 9 4 [3, 3, 3, 6] 18 0x49f594fd0fc7ae51a9f55e231976d664db2edf48fdaff32e9197edafaac2e9b57b69656611f8f2834cafb0f134fb7980ddb03e71be6daac74f34708c1af7ec9966e9c55acc3412e2b32180c21d9b69574900ecbaef72892cb662389e0679997d0778ce1fac27ca124608feb2ff32bbe4701286adb62e5590d66f30cfad0e9b57fdb1863923325e510b9d58c1fa354e9222598785a9242599105e1fa729d600f3525958d4e65d3e6597592bce6f1c0361d8c04a117599f62790c31fddeaed28287aa14b8e43d8f0f9459e3bec2736ce11a4b283be1d661385da2d0d08624ea7d5116a12a00ef5fa39f4ac91db76d89b0d26ee95198fd510d71492187ba49d0f53a1ae292cf9fa510d55cea92da00eae97e7d027b4b7e0a6a17bbffc9bd3b41ab23b648e9909e4729b62f6b59ff2bfb888e51afe53304d59188e2785c17b1a6c0bd1dce278682536278981f51eb729193627916ff02a24d50f90fd116a35ca945127a9c963f32fa81d4773abca73e89fdbef801fe90d2fb6e239412e4218904cdccfc27a7ddfb5b)
(br 136
(chkN 8 3 [2, 3, 3, 6] 16 0x7d741a0e6b7eda69444e29a75b29ad6f96c7e9adeaaf33a5c35fea68940f936f42bdad56b7dce35adb119ac634d28f5ad76ab34f2803fb5b1123a7801ff7a1c9b444f33b344dbde219ac57a5ff84875a5c5ef3fd1b7e6b7e318bd564694176899f888a1c5ef1fd8a017fea5a205ea7e6725e225237a1fa07e70eb68f1f5cecd49069a517e53a91bf47157812bde26d4a878a21ac68f4201accd601868031565631de4d73b2b58066b068d6941fdefa1d956ca392652db3f11256c7147d2bdf4384b566b030940dc595a6f7c3403e797a8725672d10e548d9)
(br 163
(chkN 7 3 [2, 2, 3, 6] 13 0x33bad2230b446227e88c0c19eb6b8b6caf3e3360eb97e52359807362f0e206e7f3358fdebca1b5c7cd0a3c18f17796ec875a59b59046b677c0311c8d3ab3948f0891e9db30d1974b1c543f6ce6d6c5e1a48f2a1133ccb6ca0aa3d66d68a1513ab31ceb479085b31a3c5ba780da2e337e60c48fad2847abc23f8a6c48242f05aaf9b53ff72b9)
(br 169
(chkN 7 3 [2, 3, 3, 7] 13 0xbc8632b18aa2b902e4f2c9569aac03b3130aaac882dfd06fcd91ea702f07f23f308eac0cf323f9cfb47e11a73be17b2018b766cc6353c8f6daac6537e9c0be9eca14a328df0af3899cb1d141bf4efd4a21a13d)
(br 175
(chkN 5 3 [2, 2, 2, 6] 9 0x61579c84e8bc867356c6c702f2a2616456ac0bba74f131763c0189d9f16b)
(br 181
(chkN 9 4 [3, 3, 4, 6] 17 0x164594347d9ff08f56b32cb1c13479b02d0355ff51e23e625d23179642d043b2d659f7b5eaf1f861abd5d38b20675ac9640dac2308c0d3a9b1959cd00c467d0a1a018b41aed6351243318d786ae6d9f5ef0bc6532143eb5dac350835a5dc8ca1f7697a0b52bb5ad8a486264ca2d314a251283e62d32712c3c43db5d128034bf6234d05a94ab2d93514c76fc24d5a52cada2a182673eab39098bc879a2509fbc5bf165952acc4ce69e2508ffb9bacd944a8d73f6bd58591765151326f570f6bab97a1ff86a5d1674f558ffdac01fe80f957d247d74ad0baafd5c5b248fcd74901a105aab89a6a5a7e29f63452d8945ef7859ddab0194f7d85b56260992991a695570f6b0d6b615fd20346a5511accb6f343589a186f102f799cd58260afe6aaf66ada6ca7daaeb365eb1d79be610e6c26d9ab0eb4c71ebca75f9d3f2f59a0ab37ebcce394b41d42945bf4a2a32738e2ce6de6137fb662638adeacfd72b64409ad9c8ab2ce9e2ecdb5806e75be2db3d)
(chkN 9 5 [2, 3, 3, 6] 20 0xdf470265a3212e713e191d02d1337e6c07c4e216e9e0bf1eb7380c8c2d9198d0f02f27c7ab7ebbe21a00dfa8ee736c44769c05fcb69e08e9e3a1bf4e039d0dbb60dfa7696fff95fc8c09fa49f18c5cd27bc471b4e9c4f87a106fa1e2f29e4f29f7a0a8f0232f0eff498d1c5e0d7d9571911691b61a074e53d4eb2a20465e1dbd31a88bc0be953b2a4a194f77c4b231a380323d8fec01fd84cfbe2ca7da3cfb4e842370d914e97e9171869fec8cb23bf1be4ff179650e6eac1deb7d6478b2d35fe5d31e9810e9ec603b22c8ffe095939c3f6931b5cb3375df1ab14f2323da6558c80ec938abd92caac8f6517809e9f11787b58af887648f0dc55fac3a22b3c422060866b77f135c2ffd29ea21789e1a23875a44f80c1477bcfa180ec8439b29ed6cadbfda7e4916d576435f1479c69c3f817e238b7fd923c6b0d14f5b650d6b68f1796956a780317a3cea92b286cc18dc45fd2fb491c3ac36bfc7a845be7a781af7a2fe20b5602bbeab0ba4d55f6c3dfc376d0f391e9c0bc8ca77ea391e00b3ffbdfdba7e727f3)))))))
(br 149
(chkN 8 4 [2, 3, 3, 7] 13 0xb343e2ad310fabca78e34f8738aea690ef6660365e04fe665354feac0f7178fe70aff3ab0c68b3233878a389898fcc030370976c8e72bfa7a5f0a0d79cc459e7eba67e137cc26d3ec86c18636988e9e7b4582157fece753ca7a686d9334a3f548f457c381bc5bd9168722dec59f32cc5a5e76be4380117d34594aadeca8b2835beca9425bd7bbb01755e96ac56c8f6521363f2500c7537662ccd18e287a789af609aaf535609934eb269ed0facf19642ac4ec98a6990abb34fbb117a67ed93316419b2af2dae8bbc483d236ebb879d28174ca5b2fd0974d5657bd84a65a6f3051ecac5d1c9)
(chkN 9 4 [4, 3, 4, 7] 18 0xb2bb349bfd66494b5c92847149b252d2b36555833a31149f35d1e666e36236977a50ff2597996548713341f9a6da62ac9acf04ff850d57a92cc9625984eca15a40c8519abfcc22f3b514975fa2333de50f3ce9e7c32f116ca15a6f30172aad653620f9fcd7445b8c46c8ab1126bcecdde12ac618b79dd964f38334ef49c55ee99a32ed165db4f9f9a708948441151bcd5f98cc4a7999ee29b1552c65e12a2e0c645d2a26917842a12a6c5aea911fb0acf9f9a78a02e519826c3b491f9925a4cf4a7981ae710e55342be14ea157d23e5141f7ccaa292a9978334ac44d0684b4c22d7d884f46598a547cc0544dbff3099652e1f215b1679e153169dec712aab1569a175d75782a46e2fd4d330ae9a90ba66009778c92120d487149c7c084733190d568a419f5d1b283352321bef87c2c81998c995e69b04f33fd00ec9fabd71a19218d681aad3351a0c654f5c629b08e2fab007569d7ed1819b356b320c67cd4a6a508e66322b4c8cfae3ce1d3447f63b295f24156ff3bf63c3a5ef7e58c69d925eb2f362921c4cd5e32bd82b1645998b92b11a62af30525e76be5969844293d3d1845f385f210fef3d9994e2c8139250a38733eb8afbc1675f0d3dbeccc0199d1a6a909c547b0aacbf75f4bc2921d947339226f9635b)))
(br 149
(br 131
(br 87
(chkN 8 4 [3, 4, 3, 6] 15 0x14466620bb945a2ffb055986677b9c5c145af56b36ff067cef786aaeaf1ce5d6259fbc2ece0f54785dcedfe05ed72685e9f82bdc4c6dfe0fe8f36f64b6de23c3df4f17f1ab8f7e8f317bce22eb5da49af7f382f670d4a3edefd66663dff129aceace22639fec19f1356339b95677e3377abc1d0afe72be32baf78b3ceda49634a55b2928a7a632b95985feb7eac262f63b3a90e6de1deb7897ea9156541327f0fc66c767033e278f399d29e8e44f08f2badb61353d646ff4a3305fe9b99a995729e723311ecadfef7f10642794667a1b6ac665352ef1caca9e338a1d59aa6157213c787)
(chkN 9 5 [4, 2, 3, 6] 17 0x1a78f53ad4db9493ece5b69bab8e429b915c356f25d34ca5688eba2672599ca6f10cc19a69e89a73c61f9e00666a69b1f5c605e5a0d46cd9b70751d0d03099c919b7156647795f96fd3039b01a06473a945b12896ac03131284b94559fb8e5e32b9e77bc324b0e8f04c942bf03b3391f627a74f0cfd6dce8a660359a67ccd4c0bd299c0537cbdce8734fde8ae7cdf1621cfb6a7e996659b6c4eb6262c93b1c8e29d9bdf8b24ef7e53172c89c0bbbdcf4ffb3304bdf88c64b62cf1298e7e3f6660189c8f675611f5672330664edb6be69a3cb28eb633fccd462e3b51e23e288f5b2adde138cf1f2f025666e0254fedde13713e25d192c9c8cdb7288f5929b88cce42654333929e9f387793809d92763d6c6d91eb62e1f6668f88f245fef578118bd4f7ebe964c82ac788ccdfa1772e22cf88a9f62f130c791d948e6e57e14caff9ceffb0554eeeac5989cdf3c2af8819c88cfb6d19077c8fabe73b4ef89811d5f38c227645e54a3b30530de705db3f656d4627a6ce14ddeb22e96f28076601a75fa536d872a6b2132a73f0ea3ff33f0ca6a9866c9666e6623c2ed5d94de50d0cc4dccd57ce2bf4dd6c0354c0f9980f8cdce7395dfc61cb780d47bbc31a3f8a3f95e71173384ec9318d2682bfaaae46cbdef5a83ab50d26a4f11c4c63a59feb68b28f5dbdeba2f3dfdef198674f5587ec6b1592cd3f1649fdeaf0678f23e5e11c1a97c6b3871a78bc3fad84d1236e8f69b2ae857d96d00da2e3656f9d2a9))
(chkN 9 4 [2, 3, 3, 7] 18 0x73b2bcc24f3831980d327b6dacce41ae38334f0d7d88cf6660cbc59bf1cb7af8336dd3419c3eef0cd6fde1eccc19a6bbd5e712d956309cc40469dd8c8972aa4598b1900829b29a1b4bb64a6d2060c06d9c3194a04e0c649d4192a2c67de1952c3671faed831957845f995f066763ce1e8fd8b272c995d90632af2c8670c599de71cf4465489ff73aec4bfa6f98834dd33d1879caf2ca7534f3c3190d4a6196434272bd48abc32bc17f82bcf0eae527acf4e098260319623d29250131254592a12a4698986408654b1e718c2c991552150d4d1495706d14931e73b55e0992e19472e738ea0a2aa7e07f0c4a22c4ce6ae698a86a68b5b2a42682b4c4ca7b4f69dec35e2c31c5bcc94c49cdb828c431816b8c5eef4318b1d09320f626c4941b861e83dfd19d7ca47b618c8c38b799e93d380364a4647b8b1eca6e40f72899cd39587a3))
(br 153
(br 127
(br 77
(chkN 7 2 [3, 3, 3, 6] 15 0xe70c854901423bbc0ecc540559b1d9d5633312cedc939147de5e89f9891ff3b3feb7b3976b3169486f894de485daf4740c1dfd06f87f0dff79deb789b52c8caf49bfd2f6df1b964cad458a9ce2ab35de50060d49cab319c0349cb7b274e02692a3a72ab3a441b32ccc64c1a06be927f61243f13e59d3b1e4dcf415bf290526b7da8f7b3b5e7bad63)
(chkN 9 3 [2, 3, 3, 6] 21 0x1afed828f6b2e3b375aaca254239915ca59fb02a4b28a8574cd8eb95f642bf294c674601b491005a56b1614f495e71166507245c236f4bda7b3014cba5d0fbf44fcc5de0c80cee7d0c7de237a9b806bd3de87623a5bc5bcdf438ea6ff4bd7ed3c68323a6203e0fe27748765d1a13d974686e13cf91bbbb7ca11a3a018907fcae400c46f45565b7007657a3b9401d6949c89b504c4f0dd361d7e8fac412fe989ba249c665bf1d560bc3d765e89e9f29cc904fafdfaf7cc5562a1384ee313d64260613ce9b4474309eb309d584f23c3f29ce9052079432dd0281b11cf95d6758aa68a70be5598efe809958fc4f2509e0d0e98e5d23bc7ee50a4dd97cd196b4ea624d13fa224030dcca4f5dc9db00362b39462260c6ce58fc26c240c3df9bfef5bcb40bfc0cd5ea3a16f3e54a0195a1be7a8e86b6635d7ca7a9643b1ae72aaf0f5e7eb8d427c38b337b3c706f9de43c3ff2aded7803137dd9966cb4e2e5e8658dbd00c6fefc271d09b8df2893367930030fd1da5b60038733472ff003476dc989c23c991c7067ebe034743df41111b1ccf39275d8ce2cb3116c49d2633eb00393470cf1cdb7d5dd58e52446541cdbccc228b275da4c57ec22fb045ef36e9e89a49e59a18031ffdefbd93044463a4ee91269d2633fd0cc48e7e4c677a4e28d9bb1659c8e172a00d7633225995e7e563))
(br 103
(chkN 8 4 [2, 3, 3, 6] 15 0x247eb9e979105f13b4f164bef177a69ac60d32715a70bc5855e66302c42a26c4ce4972994cc01d58594a06c4ba633cc2bf03ab6ea496556262b9a724f00c15a753d67f4a6595d2c890e4a896cd5736866984a33d334f74259bcbfa1291833d3fd0cecaac744699b740765f237ee563443353db66739250b34f1325198919ce4a9b633f30a7ca244f15abbb9329c7e81b6e6211fedbda9ce40198bf4cc353411a38330dfd6dc247fe006c999b6734e0e7ffa67e639a7b780245b14911ed8e65ef7ef6319c664709823c0c09cd95298cff5c8a67203dd00d5389b6c67fa7ed92358e59332846c6c759314bd4e3d5d87)
(chkN 9 5 [3, 3, 4, 6] 17 0x5a934ccbae73cc2e633898c9aed03ef1a6447aab84e3208957d99856ad8c753d88869c5d919ae88b7b6317e79160289873c59902f63db4c7b130bc648813e7a5e33e20bd2936b785eeff47ef7c3b102b2bcc69d904c15a79463ab79dd834d8b381ac8f72586726184c23a79445d929d5817ac9c34e4bd92f39658622034444decc3872b4e04b66332edbc2370c9722671a8e57435da5909a5e221568e95a63308e8735822a39fb11f112a884a6a87ed5970d0fb5799f6a6ebc033a92e5901b0c55e4952c8ae9acc4c4325ceae465ab9d41a2ac347af3a33f46fb9cabe1acae81e81d97e966cd35285bd744ce494b795fa5f250d02e0359133907b26def7c474b5704c9780d2a4b4ce53788c3ca9d7e861918073a9412f879a4372ce11d284f89100cca948665176b7f289a54f4b50191130df79bad562ae2e61e9c324dacb6c9b05eeb936b25a234b8461a0659bea515e5bc76b3cbf2b4c035becc438197b664bc2f4de54a25e9426dd12e5ab0d3f7818f5038733e208d28234a0632d3006ab2309e521ccc8b193)))
(br 157
(br 123
(chkN 8 3 [2, 2, 3, 6] 15 0x8ded9a0ce4a8b392015bfdd728b8b3392a17378544e73f614caace6fc8725ffc13ea52ed2a59fd9673624d98284c6602d9854cf28566c5c30e4b495054d9bc4bf4d2b11da5628529b8b056df14a3d7ff0cd3f88b5aa90ac1f3c4d87054ccaf9788b174dacd564732cbd0e958c4dacd672865bb6361acd56943d79d8b2c50cb294c0d497d329119526cca6c4a2bb6905ed14bb6295a7)
(br 127
(br 167
(chkN 7 2 [2, 2, 3, 6] 15 0x2d79d5643bd172c381ca2f3fdb1fe60c3321a2bf9c3d114cd7f01b45270dda63e6fa36845e762189be4f32c3866efcd48e3a252194c93c384351c3065750dc3870ef6bf0da649a489510dc6c30189c9a6366cc144a79fcd67b6d20349d662211a654b12d7b728536d36cac673aed3618990531e54a6914c9794f0cc5641426f32a57965e7c6bb6525ab)
(chkN 9 3 [3, 4, 3, 7] 18 0xa7b679b285593ce6c6549315e88d98ef870980ac1c2ab269889f67644394950a68abcbd4b841872a578e7412a2445fab387cc17b876659c395106c7cf487217b3d7a13438159fff0b0c4f64bd2f58bf4da53f300d11c2574fd8c3b32988771d9d905332c7ce6c692a056dfc29b09c54c6cf29a52856ac652a03f0d2bd6ae711c3e6165e0b52b95b7e679a98cc2df2a0416b87295f343c942aed76d4f0cd20fa572b6c07fccb4a9f98544cf333620a81490a9cb2e12682a4794fcd89241994ca928fb67860a54caaac0995cab3632f0c409620bfe14bca8574857dff98544e1c5e0451f2f73859e1cbe48c321adf9505ab5d9862ecaf3ab42b276c6de5e6337af1735e034a96609255e0a0a85232f077d99502f2b564a2cc5e0bf6059b166556a2293af7bc33e7bccf3166721a9225ee56a92572a31f4abe1f0c3b586540a456a59cdcbd25ef015dfcf00ff294cac3b1378cb86410688a48afef9d6cad7c6d95c9d56946522a4f316b29d422a5578e11198b372ca229255764be4be93050fb0f6c2a22bbab0fc532f452b397c90bdb393d69b0e4ad5ebcb31981ac79782bf2b66ab2991e7873d75a23c478b3728fb6ca4aaec04e97cdcf59663361aeeac23c9c3172db2a9b18d587e1044b933c9799fd6bb4d8e6af5e1919aec97b6c393327befad36abc78763))
(chkN 4 3 [2, 2, 2, 5] 9 0x539e609efb4d8b5d833f3db22e6c33ab63)))
(chkN 9 5 [3, 3, 3, 6] 19 0x7eb1e38476311fafbde33327de184f06e718c19b1ac818f4162c1dffa660e5b4cd060e5df1cfe9984f06c625eafc231e1b9fcc146309fe332ff34700d66c3f7d67998c0bf9e122e9eec2efcfec31d9c12d71cd7d16b371b19b29c39f2c3610bb9c19b0c5c27a7db1a70d4f77e6088cfcc01e18ced91776c62c9388b7716b39ba304697a3daf51833316311e3b9c08d5ff61904d06f9036319ac78877e39c4c68fdb08f4f9acc25eb377b8f947eb43c114e8986fb6db4d79e86da6c6989b63a31339103032e49d5fe6d9e99c1df8fe4669dd881f9cd823db19ddc981783ec20d2355be4c28400d8cda9ebbd20ef7a83e3bd471ac56a05dde87881d77847fda17bd740bdc7e48f8783aed84e8efb3ec3fbbc07ffb4d8bc42dff4e26d5ec236ab40f20ff5b6abdefcba1b66f4b10efad55e9cb51e55ea7fb16bc7ac77e143263163a8c88daab988eb4db6db7ca4a8f0c79db19bbf308de2c412f7ec2847162c267aec33863bd874ed3e42e5)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup42 : ClosedState 218 (0x2000000000000000000000023000000000000000000000000000000, 0xfffa00000000000000000000000000) :=
(br 164
(chkN 9 4 [3, 3, 3, 7] 18 0x5325e6bf24a07a9d260172fc94a4c0e4a14f97b178a703fad567bd7807f585e767903bfca59294c5e07c39e4944bd78064ffc903e9cf21f7c88c5f9639b5e0e5697407b98dd101b8d524bcc479a9311b0baa4c61c32f4c9a1e9c76a6258a9184b625992c474f9b2898896366dfd9662335c9f2b61cca849134f3125e5436a649310d6a4a64a4b49ce88dec71ce95a5fe531cc8c6259ce88e9e311b9b0eb4a29c76cc2b0f240ef4bd62b25892c1e04d139bb5a4a49249c366599f4a477c8078e88c311d3994fabad5109e3543dd98ba36978a403d29ecd62b252faa2ac1e6b79299d8535b1256eccd62a23931a75e62028131a706297ac541e24a4d8fdbf22373c73c81e73d8e360df10c6a95e17d685ac13a8aec4621a1b7e58a8d68f40ea90c6b46f89e4a451f2621a28f9adc218befc9e46c963107aec38e20976b1f29b1d5545af14d8106d3b98fb75b8ce35bf36a4ec2c13e3a10e0fe30a5b09b8ed57bd293a07b9e2ae6acd29d3893ac21f5e97268ec048da707b1c46ea2cc25e653271509d1d27d8feb7d0c3ad4a2d03a2392fb2604c961967ba097de1169d6033af0df6fbe4f296617bf88c17a5f63fac75beb1c463a09a4f8e8186d8eb085093a9ef4bc5cc1d01b6e29c110653d783c83c66694c1af3860df8def38202dcd26360de2fb5d2b)
(br 139
(chkN 8 4 [3, 2, 3, 7] 16 0x41fe89e448924e37de9c40f791ea4924de717687f5d1b69b26c3fd1c23cd6736050be23fcf6cdb1b627684bf6d1e873c88eecbb43f5e00f2adb55b10541e06ad14b015cd64b1fc718d68c7eb7095a923561318249752ab8f6827078ab6d6603f36349282013ac682cf43be9b274596f89ce6ccb309050482f9ed819da963a2775e02f4e0f1263d988c03c4af4078e88df46be4a4de4c7b3e25ebcb49858f93407244d04fe1f2b50d31e5a890a9ce103442b26c8ca2237d0dd687a31c340f92c49f33927cc7b5a218fd10be482f6383e6387f045171c77502f873586eb4a72ace49e2a9b0b2b56638a543dcaaeab1eb)
(br 159
(chkN 8 4 [2, 3, 3, 6] 15 0x1261be405a436034e7ee1b624daac3ee1b84aacd48f503c16cd0f02bd2a7b6516929612b58cd80b66878276df62959cd9bc0c9b77fe23612914f5c9b151485bbe4905f235f72a7d984e0a1cfdcd967b6060afd5cdbc8296f0b08723f1b241e55c99bc74137b71daad2c9296594f3eb894beecc09b32f4ad135f1afcea9e950f659f7e41e29aadb7053f0a5920f1563d601e17120bd07babbf66ab2d9af9d64f08cc21b369425ab052987d12559659fdd484ecdd987dc4bb5df05ab24950abee0f62f626c0f1b7db9dfb82c6dc148c0aeb9a7b676b46dce426c3926e5a66d8936049d36c4bd60a475b443151ad1d86bbb39231f7a788cad7b5dcea94b)
(br 149
(chkN 6 4 [1, 2, 2, 6] 8 0x3ed9a4fac6ff311e70fd6314b5b29e2312bdb892cac25d689637b17112d4e2b1df58584915bc8e9bc927977c562a3bebc7)
(br 154
(chkN 9 4 [3, 2, 3, 6] 18 0x1364786e21d01a5b038f6972f2d4b617c160e91b6efb87538ad979f7871b0b5c2ad7dfdc61fb859da914adf26acd8f158d34586b61ba1ac23ef867446a71e4c0efdd7700f0c4de2ad4100bc2d30e97a4e8879a9c70deef91f75abccbcdd71411eb0958a434fb8df0bbec1496760c31b535b0d2b6a6f38e2995b8c981097a9edc4611f291189f3ae161bd8f3120615b1de6098223eb3cc2fb6e231492cdcb37514ad8e2a6acf30a79123b244b2efc8ac7dd4c574f0df00f8b0a89e52e0883e5362bfb0d7c3019c60907ef1c0b619483b81b0f6e82018d788d861f9a252e271411d0d5d21c940e9cb4857f981c380bfcc0ce41c616dd870ef6038dfdc2e8f625454ff749c904bfcddf61806ba4395fb845cbfefe44bfef26017dc6f1c45cbcfba4c4ecbeb5e40825cbeb50e9303187f775c95b16a79c30e1e62f870dd68085b1)
(chkN 8 5 [2, 3, 2, 9] 15 0x7dc538779097f70d0c2a7eef2762d7eef22b498fba90d1f78b298ad275a25bee45adb1978a6e20eea6e21d5dd492652e2c3021ee4c13fdc79fdf09de97c38361787bab25fdc34eb0b6202f9b29d13efc425c386d8876162bad0b4fb83cc39b7113627fb8e904ad75c8fb8ed9e7293158537214feea743bcb3ddfc39f67fdc76570ab49c8be1f707bcb3ce4471a1389b07ffdd9e378272b15723a15a4c5b1d81ecfeb03f84aad66520aebc55fde1cfbf3c79134e3ee94ed9e15291da4ce4572f7b9214e1c0bea4ec270a7ee63160b62d1e879e417ee5e2ccaca60afee5b104749c4f17544a4cf47cd8a326622beb721778acd9a231f79b3cf584b16eb3b67c903))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup43 : ClosedState 218 (0x2000000000000000000000803000000000000000000000000000000, 0x20fffa00000000000000000000000000) :=
(br 103
(br 83
(chkN 7 4 [2, 2, 2, 5] 11 0x6392bae0194daceb8573529ade48d775fee16e565300cb601c91865603498ff9d82bdb80fe51ae5bd49dfbc680dcfe36f0c8703c6fdcdb957470af2b79ca14eaed78e0fb770a6bfa8d6db6576e5a1)
(br 95
(chkN 7 3 [2, 3, 4, 6] 11 0x768aed7f38e53086dedca02d206bcbac9614cb7b76e8853db054eff3a12f71451db03846e3d709fb897d1114d67594e4fa4eedc2d510251f6b5c7b28e10f6352acb14519d3e8eec39775)
(chkN 9 4 [4, 4, 3, 7] 24 0x248d01511a82b4237c3007fbfedd1dd24ac06a14e81a55ec478422e1a1510126ac32d51e7892125a6ea8802846f8632e909b5c7056ef450578a754ea8f3c06ddc4610ddcab488f29b688e77ccf8f656771f0b3f02fb484e18a847e902fe1eda28dc468db4256cd3da6f0c743770f6ce5166e0aa9da861958bc21452ac3c7038a6f787ee1bb87c5f72743ac32d11bc43425e35d72370c083a118681d234e846cfdd40e9194dc6488dc7fbe13b085ac8d03b1ab543867949d2095a8d45161a9848dcc39b9863a048a92a203ff3a0dda24fa3fe473f87d0c687d9d6d88e8a3acaea08d4c840e1cb2298685f7518c23adf6afc2f80c742457e77e261f24523037f97081326d6740afe5fe509e105f6184da88c97431a6b807e2985e60a1285a421108be57f84436a2325e37ae0438f1a11a561e143e4ea34d5d4214ae21cfdafeb5c745c2358d10e1869ba6b0cb3a43849761c685653eb849c21d24892b352dab83d8ea1019e6427717702019dd2070f6771e777420ec93a885163479a379fbaec3fbe130c0ed3e14bea006054dc4da1d05b779d3aea267d77dd1f4ebee8eee22417c575153ebb8fa238d275e5d70a68061bd860dc75738dfe1a70d68f669542210ae109690496e3beef91a6341d6d2d984a8eb2a5b695b812ef8de741b89ba3aaca91edccb1471aa3ba2da89dcdd359c83b8d65ad8932f0853cfe1565cb7aa1ed)))
(br 97
(chkN 9 4 [2, 3, 4, 6] 22 0x10f15248465458723e6db5e56771569e07bac07cd8ca771b1582b978741b874ee568c47c73f863d7698d1851c5628d3ffff07fdafe23e9a0c76d5721a3ea3ad213b877171e75a42dd1bb863da30587ab28c1ac74ef867ddaf23f843768d279f08729def6cc2b7d49a773b43b8e80ef4568f4eea3621dced62ab95a1a234ee070c188e9decd6c0ede81d026346b31dca315acc776b8b62d9dc57d1c6815d9f519ebb4d6c3062b6057718e68b69a778a6a23dbaa7c627718b756c43f70f41d42dd23d4fbeeaf9af09a775b14685bbf753f1a1ae9a420267e3acd41a43bafbe689375863bbcc140b84e7c360efeaa31bccfd091a421a0e90a6de81ed1d50062f51d6b11dff42cd35c4eb350936344a503d920262fb8eb0c1e8eb5c922f6480a8c463ac38d1f7c36931374462b25791dad12416f455c364d929586136a2b6cda44926e14a6201a33744abe15055598862a62b3b86a5b518d946f37dfec62dd13166e21ef424bde7869aa9a028a0be84f404a14b9148537eeed00d6d13ee7dcd7dd01fad0c6b54506920dd2fd18183b03e8c2f24a8c0cadc30f55a576a30fee5b1581f025de93461dd25ae3126e26a3ad57c34ade48ee15a4b5c02c293f718a8eb474c292db0ba89cc0bd28af28afe63d704c0f98b58c46ba8fd4f5cafb86a15d)
(br 87
(br 89
(chkN 8 4 [2, 2, 3, 6] 17 0x31c62f303c9635ff9e585ae5adca89d6215c765cbfa3c6df9954afdc3983bcf285117cc4632fe8f08ddb15a3f712258552b4497f700fa2c325e53b8effa9c251ebba54907b6d37c1bebbabcbb9543feceb99faee4bafc6d29a3433eda2aaffcdfa20dfeb5de48246f8628f492abbabf16e04b41cedc49b67731ecceb197d7e2d43e550f008b46e31f2ee744bbbd45a946bfcb7dc0e95c35dc5bc92aebbb1eb863156bda28d3f3ee5a49ab85bb706fd9faae1b1aea0abadf0c1e651507cfb98f861a25f4786e37fd47ec7711b9607b75d)
(chkN 9 5 [3, 3, 4, 6] 20 0x25f92c39a5620719a923d3167c6e97ffa1d9f5330ccd8794d24cb43ca76b1a0c68b3ee624396e9bac349668ef6a2433f2fb17a950259dd9f0509c34904bf3bcbe92cfb1f31b6056aca8d49250efd594c3987e1a89cc4bd4c439125a8498eda484375092b2a3aec56a0af5f31b80a12ea369d41a5bab5ae66863dae5c34970c65f6b99a5b835d4b5ad53fa255c4f12d9f13f0bf1bf24b10a746d445c3311b8da1b98aeeaba5fae1b5974be13f8ac4b451cbf28d9fa1c4fc12ea196ead7e122f95ac307c75234b89d55c5f75c17e1b6b1a28e4b0c6ee192a5fade9ba97f377eecd45399968d16c91afc487224abed8875e7e3a80d14e5bbd73afea28cbe5a3d5cd292f85f1d68b2f1b7a3e8b7c0d2588c688c427efe69a3accf96e030699a77123ee6b493aeab6c491c62161e02d61c3fd8284d5eda14fc5fa23edca2e191c169c23cc68a4badcc5177c1be19884789fb30c8c3ab0f6dba1277052a16813fce8cbf11a6d314bfa255e4bd41c92a29a1ce88aaae977bb7036abd1b3f928f48aea0efe140c22b695299ce5f09873fabbee5f0a89edd8865db65fa225897fcb8486f472ca2c33ed6f688a59a35575de9f0c24c428cfaaf1d69dcfe1b69157718e5795f70af348d1970dd47b24dba4b12a1ebd4c5cc74d7eb5019e64724b580dba73bd079cbfafc6e03270c76ea203fb1472544cac3db8356e11e47ab1530f286cc447b98c5ac1e1ae48c6885a859262a38fe461c939398db07154716e0d6d826ccc72ad6a64692bae65ab5f7c32b5d))
(br 85
(chkN 8 5 [3, 3, 3, 5] 15 0x238aea615d14df700a2f91835dacd6eba8109656230afcac0d6811852b16c0eb788deb078c3234b8232b29f3dd40e9192eab9562307875bd25c0f69cd15712b32ea8e769c04786ae4b95843e5e0fd1fd1b5725c1e2aeb5bd6107f39d3d5186a637d3a2345fb8d76692e2346e0f032401b48dc1a5d0919ad34e27c0f35c2431f4a6869754cb52e848ba979d31e4a4b23a26dd4f051516f825e71fb5c79c57dc341ac5ed5301a774931e0725231ef6b8d734e3c1a35cafafcdbb7ff3a2df6cd95425d7efba8f1c492da20f28944a8548c87cdfdb1)
(br 83
(chkN 8 4 [3, 2, 4, 7] 16 0x7d8d92c37dc00f1d1e894e30e8d1b25f731511df34a21a75c1be3d062580cca4b01e5d119744b6ea13e62927335d69452fc93e65b6e9476e7d06c6f90ae6231a328ba8c60cc38d25f61847c5f44a3475a19606c3a3e4a20fed0271bb15e897447708f27c91a62a20f28af40f5dde56f3a2f49c2789c37db5bf24b58eda2c304ee6db1b8194662ad7dd5f0c5ac93afcdbb52dcb4b51868fbd0ec0c2de198a8938cba2b7475307623bebbff807b78d35c9deb8c7f226ef7341a0bd8ecb47235242407b63c9db5e1958ada261a88ee83289f54c92178afc8dca2fb868a7c9c07adc4ba23bcee1)
(br 79
(chkN 8 5 [3, 3, 3, 6] 17 0x9ab71b806127b1181f6a8a11b11e653623105bb3fa3e4d62b2883c6e0c74d1189ae684951f362515bad4d2573a5a1e71524d7d4fb33ed2035e9471492af86bf5315c91269b536c77ae0359d1dbd690240d3726a2d18d32dcf28ed9b628adfc8494c6e0f6f3b745ba0953cd02afa4600c5fcd2f6b4599f46ecd5312f74ac490decd446fbec460f0763bab4aca3e612620b747d1db0dc30ae368b4cfcc3cb5ad135ca212ea16f0e3453e1a74a71411c5bded2d4078b59dc7738decfc0ddd40677b9f2d7735fb10a28e54a2a69d8a0681e62c3fb846567906d6e1)
(br 75
(chkN 8 4 [3, 3, 3, 6] 15 0xe83ac42bdb51abbde8c5cc26f0ef4773e8bdc31dc6e230f77a3b88e884bec6ee1a98deb74354cc3490069a8b6f43b8656a23770c62c3bd05bb3f7adba2a79a077f334f58a3e6a6075d42dd7e3b9bff9b11b10f744a2e6d222d153bd3495ce9245a53f695e86a1a5ee5cd25b44d65131eb8bd931be453e17e359a79aee29b989df78ddf6c414c5fbd01b7577c312fb9b0c77b4655b98a492f94d1ae7eab82f732316e1782f5347e2b0bb96adfc8dc0aff24f8b68bee2b618683993e39a5ad68a2f6e1)
(br 67
(chkN 7 4 [3, 2, 2, 5] 15 0x18f6a12c3a204fedce7f3a758b54c552d07b0e884b16d175fee14dd5b6f33dc50a69da22da89cdd47bfbb5d88611b477624fb0c638e612da3e447fdf7a31a3d6f44beeac51af2c20db855e97f39452d9ccb7d4cc377a3da35c6bfa7d772d9db1433fa7cb6bbe38634fb1cde5ae68720f45fbd14d)
(chkN 9 4 [3, 3, 3, 6] 22 0xb77be35250f60f8d5e48f92f5c4e84b3f61aa8a66929b34ac4a9ff83cd7ab8cdc33af3bf703712d2c23744d5fc968cd73d3a0fd8ecfd962b99aaa9d4b851cb47fc296cc7b3f22f52e7616a35bd36e69ae236117b37168ebd27589359dab89d078bd5317cab51edcfbf78d00f792d0d51ff25e3447ea511e64a0fce94c4b9a6df900fa6c23f441e531b84a0fcde7e5bedb65c93e64a2bfa815c5b879f9cc25f87d77e7ee42dfbc46b7ccb82af66b44b7caf14a21dd44fabbf3f0ef6fd1f6816b6e7347b4b6fbbd4ed8bf65eb5f8d3ef57fcebede47dcbe51dbf68cfa77d5ae6bf5dcfa01e96a9adf629f13f44afaee2b82b8dfef84463ce4fabb7aec408f1f7a9d0bd9d67ec30a76b9618646da61e6b6e1ee762b1a24901d93afe4bbaea39a18f241e53511b824ebf9b62b5137276e491d5ece968370c301e6deaee6d0079a37eb31d09da57b3b26344adb8b3c751007c6d5d2ce88e2b73d4e37275ec6bf9d13b45ed8e10a714f58d16cdba880ea936a2e6c2299ec6b158ad7b4c32cf098e5aabbd463855130e3cb71be5d43ee245f3101e03d246e4b8ade425f07d175c77b51185f92cc4eba898c5bd093e77a25078aceb89792491be86344db77053d34774a29251078e7ec5f76b8d7f25a2f68c5b84969f51abb8925a49eb9cfc16c9eb8d75f9bff633a03edec6ce88e4bae3a1f6d47700c8e3ba483d77158624a3ec6957b7923bce85aded10eb476e9d231d446cb31f3842ef86a8a7f7a23f872c05b570d10196c3bcf7cfcdffbee2b1ed4d)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup44 : ClosedState 218 (0x2000000000000000000000003000000000000000000000000000000, 0x820fffa00000000000000000000000000) :=
(br 140
(br 95
(br 139
(chkN 8 3 [2, 3, 3, 5] 14 0xf79dc1f35c4bf170626817e74f4d73cfac9114ee920bf3fdc2597dc47a04a3c0f72ed12a9d77c223d16eb83420a6b692c2e2d600edf5ab08d52915ef16fad90b7ffdb5a0396a96794739f153b5cf5877cb5e7a713b2f9cb5d0d10e2a673ce1dc7607b5fd564e8ee6a5b2ee38061af10e7fd75ff55e740beda14a7926d2c0fa20d675b625cd8efb9c070e7a28f5a282e961b1d88f14e748b834dadf6c1)
(chkN 9 4 [3, 3, 4, 7] 19 0x18f6b7d81c2173a286ad4c7ace4bd8a220d390f3a294e1325ec530b1ad74420fb68b2ac63cd9ec16e56fd148a548b5b29d6ac347e927b7bc16495b117241ae70729c9257f0771059c56d776c177d81e139ec1c1797ee0580fe0f4db92918f24fb53fdca4530b2d92ed82ee0fc292f7f91842ff7f72d4a41f29459443f445e018a3b6171e9be0fff72d8a6965e02d1d8e52d70e0aee787451746da2f397675e62c79877b0cbf7399d28f6bccd861bbc39770d1b6d472ba852c3df3a8bee14f42f60ff4d8f73aed722760a893a83925dc0ce51c41b57dc25c3bcefb8112e0b7dc840ce40aa993a2e4ed813f99d53c4be9fc4ed719bca2756bcec70a76fad4ef63a11dbce4216d636697dcda0f7a728367b3695e96070ef85b5f901de5f7b23c07774206db66bf2ba02f29a4e75d9d06cd8969b5b1a7c86cba05cd96fb42dbeef314362dedc58f21607359f75b1ac046f880b9dfbdf94bc13e900f6c6c03b0f6feea75a03453db619dc3ba5e31f253baefb6576517753790579d830efc6293a1207b8d9779012a66a3c89eb8a69d4b6a3da3e137138fc48a2bf692f5d8212c15b03b815a95cc236e74488ff6c10eed609d4dc628593a5b76bc82d9d76c104ea7145b1ae2f100a049c6fbadf6e30bad1284a4e2aeb6da986b9d8b1294d173611cd706eb07c93b))
(br 97
(chkN 8 4 [3, 3, 2, 7] 15 0x6117608d435c3868c30e37f285d531b083f75d0c38ea4ec6da91b24a6a501d5dfbbca0d5a7de0fd882ba1352974ec291bed5b2ae350ba77040f45ab0e6b55d45a207702063ec84bb86a94dce605f4277c21dc0eb5cd41d8181f04211d0d5d0a6394835040361d0a0bc95852baf26b1b1e4bb04ec5d1871d080f02210d086746dcc6103d74c254c20e2ea681a17c0ff52341677f71204eb35aa280d4648508f158949424934b9ae91439428a27ee04c385dcfa6e3ba897421c29bfb32d9f9bd149f7423b94f21d0a3453fef5a35fb3ee0f035c5871da90d0d7e42ea12b00fae91aa7ee3bca2dbc8adf73ee2b794de51bc3)
(br 93
(chkN 8 3 [3, 3, 3, 6] 18 0x3cba8b6186547c3b6c6df6c4a136e77ee659f6c36582e10870dd20f4dc618705db8c30dbd01b2f618934b0c0f01a70c2261d343d86ab7b41afd81e8221f2e19950aef93b40f12435ce876539c30140d86fbae9e4ba42fbde8ab83de5f73cb2df7db1236539ec20ed8961b2a2f90a72bef484bf8de5941ba5869d9b2d55a76b6d86bb169600d1c84dbb4834140a04a3f1d950e118427c8128f4296006a63735c1a6105429a04b83575d028104a117416b7b40dc0dd630cbebd05f6bf7189420f73)
(chkN 9 4 [2, 3, 4, 6] 18 0x7042413ba7d5dc0d5774b5c095d691b904c377235743461d230c3827d21a693b56bd8fbe99b0d314170915340ad656691d04b4b0aece82b0a04d4b83a6762c121eb04246e76116743782097dc206e0612d2ba696b9a483856a30c54d2e86a98ba0496cecbac20b1a00c25851f34b0869a576085d2da0b774d6f68942d3d8905309845624140e9ec482c6a688d4d89610502c5ae815a53622c2b495b58c237052e88d4d05f5e89d8deb12fa0935c1437db8125d075393a7673b58da98dba0b2b4e105cd601e3425d7c75d02e6b120a02e3aefaf911a1504835703e235570a07e9c46850223806245ac27b4d7dc1e85236ae07c692d5a9746c39f58741d1be1534076342817de744385c482f90784b85afc6a35b0890f624b713a9828138e90ef62557c5a2416e90e85078c26b638905f213a3a532d5ec48f23a16f436482b51e48d897ee0ad2634927d1aae8fbc696914774d124b4fbaebd443c54d6bf92340d6341e2d2cd4c96496d14798d3bab434528bdb86194ac55d6e1a79dba929c97ca92f53c93996ac7c63f0fea29a9c3724e6d64b120687797cfa6dd4f07585dfc4f88fa745aeeda21eee43d3c69f70685394ad24a8561b53c310f14d6721deb405f5fc4824b496480d3412f0f9fb41e92a354e531265077ca47873925c307805924e4a07c0770dc61385f70d0252c13242f04ca1209922af8596738601b0c25256e29addb863b6e163465fb91cd7860f5d04387fc5f15fcbedd11f0d1229b9f329dc94dbae877f6d45a5e1dea1))))
(br 146
(br 137
(chkN 9 4 [3, 2, 3, 7] 19 0x13ee23965512e86df725e1897a5bc8af139eca33a82cb01b45c7487ad746214bc23f9c26961aa23dae1c0b28e946809ad85741051e8d19c474317285cc1ecdd9a17d1a5302fde989f423decbe59a7585ad08b355bd274856e3a0d9856fd513968a77bd068fae489016b90135b4b12eaf48427c371a307b53aab11ef0dc68f9e1eca3a48404d6c3a3096e26346e630cee42ba24539ad886296ba17da3be0b5c5266c3b4649ab1752c426939b8c173f5be66bac5a432448639ee8edf18f0eab3bed43bcefa1712f43b9ab7c3dd0e5441a30dd78d1865fbe1b0b8ae873a36bd88a331ca842dfee61a8aaf48a3af28dd5894619e875f9bff08da3bd695b89923ae8c96518b9251a7b54978e4d32fa304f4754a3a7146428ee78e0e0768c5d7590475f7121391da404d61aecc6b23e1438606c49662711c3c92b)
(br 143
(chkN 8 4 [3, 3, 4, 6] 17 0x5dc5b4679028f4addcfca69d6883bcebcaee236207712690d32e0d45c33ad198f7db1ed1462409736939630465f91db8faae2476b6b10eaf42bc3021a72c168b0c05e8e880bd1d13105f6814779d9b14749ce2c56ba1888e758636ddac62c567a02b8a9b8602d15dc4e8976c111b17dc4573068ed862b0202ff345770863558608a8f125da33a793298a1c281b86795d15e10c5cc04390562c3c3668416e1425872f01785f7558720829d9e51661a5e0b42ba439f7b68b1cbd95a9)
(br 95
(chkN 8 4 [2, 3, 4, 6] 16 0x4597dcd4f9170897c2fde85317cee29d589077534d875cea98fbce89c8bd66dd5fc1517d866bdaad0ea645737dcee2436f4fa98eb7751024eaa677334775fff8388a0f17a48a0feb50a6291f1f860f6075305e902b484b58a35328eee23014ee16450582760ed4c161a16d4786ba0b93746a2ab11714842b9f683cbdb0f490a29dc690bf2bf99f3b938a46e2316a27293ae184fdc8b943b859465bf61b49171ea645b7e2c8ad24773db)
(br 89
(chkN 7 4 [3, 2, 2, 6] 16 0x3580ac37b2882b4e588b86d7e40689a286b9235868d70e16a80b8292c345793b196498e0b09b0c8b9411857dc5a93c8f394294df40b6614a98917752040a6771b8630fc8e91d74296b491ac1c175d59fb1f32d9e184a12b24823e28411b89bc748ba5cc3ce3e29f446fb05f11ed9e4374db888f281df8e1ad40d1dd3f7)
(chkN 9 4 [2, 3, 5, 7] 20 0x28d44362b537dca5e47abb7104b4aec2875e79174e14edb285183cd85d672442a34902793466ea907b5fb94e4935febe5ec6dfdcf23ecbd8e23939610fdc3997c5a73f28a29a43b7463742ea6fb84dc0d1cb2f429e6eecd97ae48453b39236075db09531b3cbd868925217047b737f73d96c15963764d9c393753a8d2f2ee14f9e8b8a4719f90befb64bf2a9086f526cc7df747b3657865e8e38eeb8a6f638ee80a094aefeba404e6ee9f4469ca9a2df72d01aa9dd2f4ef1bc429fb810fadd5328e2c263e86c9c33b10af5142d45897a9a6e9125162709cdce5960570e844237678616e5a15e19ea0ac3b170cda8414cb587a4850f8d56bba3d44b2edd7d520dd2b53867349e2d626ec31ea983be19a68848697747fdcfdf6b534a282f1411eba8081b720a841eaf66bc37101094121a313745c33bf214f0c1404a9ee9f4ec0994e8d54160b6a51090d5245512173ed0a6b729334a67dc55d4e6eb7f25ca51676e58a3530509b3f49c45dcee1ba98286b17b606e36bd2965b922cb62b496b1f7799b05ca6e9ad25e6cf0c13a98138d8ad4c176a7305b2753598af0d1c03c90cb251b66526df2f0ce67284c30856e619dc27c83b82f19b1a586b7186a4ee272b1b7860ff698b1d5d)))))
(br 137
(br 95
(br 161
(chkN 6 3 [2, 2, 2, 5] 12 0x12b9c33dafc2d61d1987ceb59273c7ce71d7af73c907f6139d11cc8419f8fa8a59226d2d1d503f936d2cf5bf28d53dfa7fec7ca2eb97ee5528d566ceb51bee762388ee63babc7)
(chkN 9 6 [2, 3, 3, 6] 20 0x1d6767b07e8739887cab33ec74879b1776b494da306d0f447b21e8d441fb5f049b91e3ae49da890a8daf53a1f1c4ead52fe47d572d31f3d15c16e126ecf8685a9a39af415f6840b66d6b249687a25e8efff5cd9d7168ed1d50491dcb54490a8276051b3492fac2e92c91ddf70168e2ffc111e8cd87dccfeded402d2cae69a3ce30d11cfdce7421a1cfdcef3580ae8821677f7c63d8ef1b5bf2381b679ccd85a7634b3fac2d4dbc873c3cae9624e3bee410b3bc23ef5663cdbac92760f87b25b902cec36eb06d4c08031badf5137fe0b26d2c2d1b14ff7f581aa77121fbaa29f73f6118fbbc5ff73ff531f3d92493ae859b460b1ec16776b057a3a1fd623dd73631d1eebab731214e08fbd5bad460ed4c8fa8dec978f885ac51c121eb8aa5afb9add7e361e5c7ddc8773b28c372451bbc1f209f749c7ca3ebe5c24ebf9b0d9affacd2e3f7543d8a7365dd86a23687924b308c38ec392765524aacda2d574694187ec2ced66258bfd8736eb0e42d446f8c51d52580a764be33bf2861423af1e0a4a50971d55c67a1d7552b8e8b9ba851fb0d82de79c0ae73b398e78eaa1d94d6602e090689a6df9b0e7461ce8fdfd62cd2dd6aa6bfb13cf03bf61de6c3ec76aa5007ef9e7dadf66890256ff3f18fd5f78391dc7c5ff3afdbbc3597fe3f98f8dbfdd1a112cfb03e12e7d180f80ae8ea1a38fecc20aeaa33b0b1566c364b28dc805572b0896e74402d1f3b3bc77b280ce68ceb14736961b1db9c1ed))
(br 101
(chkN 8 4 [3, 3, 3, 7] 20 0x2cd451a0ac32428e4e3aef924b2c9b59bec1c51c97bfb936c73d877ff751aef3c599cd5de5f72ad44fbc68f5864d38734e46a8f90d0a76b4d9cb5f461f736e7ee9a3ed56b35dfdde43ef2fd272479b24b34464dcb29de5ae1c1ac9c46eecdd193426f56cbd7947f704d3c93b2cdf709051d81028d7f3bdcea694b76e9660ef21c83fdc6c1cd1bbd2f6106935e47dcee052c1b6121c7dfed7696927dc6d46e4c2721b470e7ec39abbef7a0e577ef6e0b943ec25cadfc97a36b0dd6ba3610ef72965efdfae21dcbec5df2d788e961bcb4210e4b3be50b3d7a3b2c91671afb8134b2d198e92cb17b6687bae2765e5424386187b3424b90fcf016b2b)
(br 93
(chkN 8 4 [2, 2, 4, 6] 16 0x6ea9f4897050361349d406b57b12ed2b561eb1a6d4b6486e8d82da8d4970ebaa4bd2352a98f89eda304b08299fccfd8ff6f90d2f59a3ac0d37464b7914fd6e630d539bc854d1c6961c79a96ddb501a96971464b819344873e3c2519687b55c97fcba318f818344b08eb01add6ae7da044d76b0aa8ae12f0868ed47b5fb9861ed73795187317cdb7a15084df3e8c363b72d365df91e74fd996ab8d8180d97936cd73f3bf92e27ddb6a4bda42fc062414054784b995701811a44e14b1f784e639a35842a15d)
(chkN 9 5 [3, 3, 3, 7] 17 0xe7044a6d8faf7ac76a3da813055f13ac37a30a39c9eae67ab5a1f1284731bb5439f5897dc84168c344a39052b43aa86df7794d0e656f27dce62b122f5a79d8e3b749d96a561da328c16cc080d55f01938284d1946dd1dcac53d18ac25e608ebe9fb8f54aeb8eb818542ba15b5f7938dac0aeaa3b9e6e23c6142134a033be16a8f471be21e714c0c1ef44a1b0ba1d4ea37955836aaa31d38c0d9384d2abe257b157847a30d50dcdcbd6ed1f58cfc152f518aa94ec2ad5d282da89456f7d596e920a8c7935348d65e3b53e38826a945586a742d7a90a98c396b30d9a66c6ef616e426ffdafc6ae7fea21c2d62ae3a57cafc5a29d5f168dc69eb9d213d21c1ff6bf8afa31366fda476f61de6f1d8f5d4940137e6b5e805046e0e90e6fa86fcf62d10b585aaf967d7841b1da9c9714f8e7b75358d14c23dea87b0e3f7a0de9c82bd35003cd21bd04f7aa787e34c7dcfd84a36bfc68d45ad606efac20dcb66e9a2406fea8224148242941273b1cd495ac28e9f1df73d0878c945efa896123fe3b1bc6b12bd612758fa41bfa9a8cd12b54dd7ac2d304e3690921dbc6aec9))))
(br 149
(chkN 9 5 [3, 3, 3, 6] 20 0x26a35ea11f952442b325d3656f3862a9ce2c8aaa9473f076d5f71673db620539d8b71b15e96e4204b339cfb3bee7ea76dd19cfc9a1d3b62bd7939f68530a79b6646cec91dd060e6854d564a0b622429f0db70eaf649da9228d1dcd89e9c65326c6f23ce884962de4e70191cac6542f22bc3146ad9b214924b9c84480c2571c58eb15d02ce67381a4354e73b928ac37906f42470af4253c3012bc216d88e7e871c21c7f217648080d1aad1b18862bbe50e11d746c2d142dd6bca49d92485865386986b4135d3096cba04af88a6108149f571268368750c5010182f936b70c5bbc8216d67a494ea924ec46f12997729a12bc228d0f685de2e8c94adaa0b623bc3ce5f1dce84571775b858175a15ff65ba2cad7549cea31d9c6a9474e24a9bd8f2a43d76c2651f6bad48f58586a796490edad52f26354baa705356b5246c2946a4ad88d53558e77163af6c24f5d3df6c32ea8d280a2629dbbee2cac5dd4a48f2264aba3d1e5254e108b5af20a4aa4bbc4072563945d2b46aeba341d01a37b5154a8c1f6772bf6a0ce773db6e3ad623d0c61c762bc21671316115ac40ce3458e8a363d6e7a43575c03ed22c42948bb636f6949dae7ed7fa5f6c4bb8b34da343a280a8434bb90a2d6b48635ab656aeeb34d95e188b61850e8ad36d27a1178746526951ad9e4c4142c10855256ba45167460a099592bca2e1de86dd750b485d422ee5dad2bc3109174b1c276a8de485860b729a73128dcd0f428f28d0ef66131fc31e95894b)
(br 143
(chkN 9 6 [3, 2, 3, 6] 19 0xc436a27b1454988eca2bac226314a31730a50f65135d8c5976cdb1468e26739b063eb44e89c61787c904ac26fafe8829ad132518c17945ed0e3a204623a0080f6f05babd05eee0aec4775d189ee6c5867cd84b062dd602d2bee8aa6742326d6bc6e7e2768f6c3991a50eead11f698f1b7973a9ee759af21dc0639e1656dda517b496094634ad62c46ca0eee72f8b57336b5fedd8883da0d6bf0ea5bd68f61aedf2b5c209ac3b7e4c5c6ed5a8105bd1b691c47d5de85bdd80c77ffb58f25f79039b0036ddb39c5aed136e9d4189dd24bed337bb8748262d212b1cd28f6b690545da1da71942d75485077aed118858395d135b550104e8c5d31731e8c709b70106ebd75b8d9a831c9dd5fec4fba918d1ce88651b4a285d55d6ec7d05cf1cd8967f68e176aed3bb44a4176090d885f92754482a2412951a743c6e5b7b20b095890dbd6b9839ceda93bb74113bb6b397d8948ba522e94da88377621ccc68f6e111ec78ca5bb691e890ef4c212e147a29c8acc261db6e9cae8db47989c9761e0afd8a8e892bcb989420c6f5cb094601d99481b14454dcb144370f904cea026b60fe77aed125e17b2f4617ae7ee46c2f33600fcdd18720f91b0bd865fb9f759cbc1f65cad8a29f2c2232b0ed97a2bce900ad34f97a2ed8add3b714ee9170c59967217753f66d1dcba1dc48da170b7456e13965c0eedabbe1cb7a1f75d298ff5bd142ecb39184e7ed7adbb7420c46f4514b628f6ae9f7453b0c68869f745d686df38dcda84669dc4636db509581c3)
(br 155
(chkN 7 4 [2, 3, 3, 6] 12 0x67f84dab4d81d922eb095a94a1b07bdb5349cb1171d558852624ff0389e536d8462d2c2925a20e9146dac58453ca7b7c446b6c90305794635418f3d3f6c74d262f716692eed2cb848b5d5530b4b280ec5f6d545622b0c62936130afed151c8bcbc42c29b149613884ec51c628b4913dc631ec76c0c8b04e038b629271db1d73)
(br 161
(chkN 8 5 [3, 3, 3, 6] 16 0x9a28e14224e591a8bdae34609b47da691cd1ff37fef7ad59785eb26ab0c76e51291787246bf922690b8f6b98d821cb86d273075c3424d569cf0958aa94ad8b59b2c22e1b087e5795a930c560af0e2ce616f8f6f909366368b0b60d1b10a4edcb7df5ce28f12128c6d1b98a39263b9b9f2cc323a49ccaf1e9588442e6e7439491a2bd0958e677275c54f15d1e55d)
(br 167
(chkN 8 5 [3, 2, 3, 6] 14 0xad8632fcb3f496a6251310361a48b62bb34702ea986036a6062b188ac8e06cc944b562e98833f4f032106f0c3f82ba79bcf7162906a378797b6056a62c9473a8d25562d8c536cba73a906813c5c56db4aad674606a8ea826c2c9c0d16aa00d9edf9ed14dc471a21b7e68a3b9c6f032be23648f474f5514229a2c5309d1c3bb639e76acdbaa7391c064b36c42ee59144bfa8d5f4582c56a3d2d43a37a2bd4753de220d8a1ed73)
(chkN 9 6 [3, 3, 3, 8] 18 0x4bde56d1494165ac3897a2d964a8c6faa248bb1d8f9ed2f32a512f97e13448b63c94248bdb823282f9c1aade23600c5c598b8daab286f2384d5803219784f09c78776c0f4de3a1eabe3681cdb981792cb05823e3c5ce7db25f57c925e61c41620bc39e72c43b1ab1b78ecb87946ec00a117aa31554be6dcc25aaf214e6ed2a45792f12bc232b4a6e29ad075c2842be5ea7ec0de1eca4a53471c72cd9585616684ac9546cfc535a62f621084ac922b02a3e50f963ed15948e56655b848531485280366bb90857960c5b69f17b6378608548d84f0965e6a9b0943896aa8d8845c5ab8424e5e198916c3b7e417048ab85288e7a453500e6d8b9fa98436f0d4d25172cc5564bd86aa2b614a06c0cf63de5614f6d146f0c25ff657862c9203607b6c46195e1b308e84060191e5e8a5125d1a8b85cd3432adb0e8c8a17012a8df5af783451d694e18d95a3ed6cf6c4cbc3f2510075436136eb5436426f00de3f9c8e27c471d211782c5cfb44de503736e652a3791ce1c6396dcc372f145272cc4a494b6875184bd4e96532cd893668e578611aa5978e924ae7794387d0695e1e15d)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup45 : ClosedState 218 (0x2000000000000000000000009000020000000000000000000000000, 0x2fffa00000000000000000000000000) :=
(br 149
(chkN 9 4 [3, 4, 3, 6] 20 0x1bc761383c9319c1e2981e936ff55c2b5ffd8829e9f54531f6bf83d088f9afb155c73fbf0973f23e843f8eba99eb64b30788fd69eab20786d38a33659d3f7097dc84e1e45037924d137766e721c9512397ddd72507270e427f5168bc9b83a2ed88b0b84c1b3701ee59c697a938d35fe136712f273383c0f37e43d508981685f92559273c853f25a8a4a15072ded85379d2931e74a110d96725e2a653ed923cdb29aca1375779bab114a828b6944d0eeec5a92ae6242fb846298ad2c1a36eae634e0e84aca1673754f0b626af075ea5b3933ed8b549e9b62b25116949a5b8971fefcad3cee9496e45e3c8bdb978274a5e9599ab3bb36451682c95660e79468a9e51a0f1212b11bb2675c1e848b523762d6603d2a69ec389607f2f07ac414f96f6b125c9afb90a3e16b7524969f80fd2c764b934340ef6f48edab2d52168edeafbf9178942d3b35df703f870a4b4acde0b4a6a40ee942a735f4b67128a70d25b31a5293bc80da7799b3ee4b15722cc15f7f5520e18a3fa8a5e4d4a26885e47774fbcd8847afb8e5351a241ef603a4b0bfb564b4edf511435e405f77492d294579ed1e564b4a517771e1de6b8de1a52242d16a0d2d79f7d149b270b5e40c8b0e84a6d4ed9eaab0340d21268bd1749eb2659499a565f71796a52ccb3ba4d92f6c5359792912ce7dcf22372174b49aab9290d99662596ac92d685a4a5379590534ace59b1bab3da33996ca12cbda9071b)
(br 144
(chkN 9 5 [2, 3, 3, 6] 18 0x5ca42d9193252c83c73c88529cab453ad6c964c147bb339156b339079a4140f2b2c85ce56cd65e16c295a9359e788a14ac7b0179eb72f24cb7f7e714a598acb3979cbdf83c6e127c5646c1b5949859c5294eb2f67105fb20ab64983c714a392beb36bfbb5260f59fb12087d3c69c8e65c172d82e35251429660f6be1c7369c8a21e4ef56639fb83d768b7a846c9d5a2d2f8569fb1d06c260dfdc5bf7a14c5cd22d114637ef5a01876ac8b898a6aeb41b270a08c683c1c69e2b8d1b03df76603b570dc8ffb6bee41c03c75646e83ddab3cf6d83a5610c980ff21b2901ef6243eea6c839d926722d9ec0f979efdb62b1b897c8f7266ee890f61fe931ca3c72370cc2b5b0b9ecf2163907e68e9642671720e06ecd129781c39135fe04b9479390e2b0cdddf27292f6248d9c81e0f66545e95067cd07a9c2107defecf20a897b6d80f07b300fbda2d6a4c3d81f6693452b4b0badaad415dc0701c3fda4150ff7b04d6e340ffdb8121fee4768bf01f4b65c03fdd0e54d269fbd9dd1cf8d5dce45ef3d0e5aa58209e1c27fbee8bddd253afb78b078f3efe67b2e5e83cf2250793bad17243c95137dc05670b04c160e36c2e2c94348af927c87478e494c76e8b07d19b)
(br 154
(chkN 8 4 [2, 2, 4, 6] 18 0x334ac36eb7dc030bc5d381b159991f858633302eaf6e25498eacd1c1499d9067669d66590bc9892cc59ab18cad1c3195bef4fa40ae4cc666b31b42f17af85233ab2b42df70a4cdf705b1acc1c2cb18c62fcd34a4db724c4a1967ee374ef16765db6ef279122cfce94b0ac2b691b49457dcfbd58a5241b8b16141991acc73e45605d938aca4eac714dd66dbeea28a6c92e2c8b450bf625863fb8ad663eecd638b3b52f7455a57dcfb98d26164bd222e898a4c674b09db8fbd592d17266c0dd381d260bcb719aa7eef551007c6ff371da91dd662f7411ab20ff729a975d27a4939222f12902bee0bf251377ee364e7d9142fa28702eedc9f7493c9c859af0db3544168705073dcd95)
(br 84
(chkN 9 5 [2, 3, 2, 6] 19 0xfbcd633352c59e683c49d5d91f63a595ac3a88e3265983c977a8e3d823cf21aaee2535621a500f2be4f3f705ebd7be3192f1335c56c4bea7111257907bbcb3099ede442f345ea25fd60bd2ff21bcd3c82ef19b67fdf2e01e45d716885292c2652668d8750b03fc8eaf21786c26f512e8e5d9c21dd4841e2f48c98eb22a65233fee09ca8996647338d8fb83ac9360ff31a3182c932b7dc217927078f22f3cfdc4bf07872b6ba42a155b80ca3d62ac1e4b1bf85a762b664997a0f093ae474995273eef25ea99662c23af55f89cd247a7d179a05eca5c8bed9b80f0a6545e33fee75c380f597976c5cdc912c25af8cd7dc96b3fb0787dc3ffde9f7fb0792c26eb9b06ff370a66fe3bf94c9d377a3ec4e3ffc0bfed44dff341efcde9d87bfcd4dc680f930e55c859ab078472277c4e1b35f339329392f4e5456f89ca7ec2639045ca4ef4a5ea0d94d12a03c6a0e98d4c58118d41bd512dfc2272afca44e2afd74fe68546abd7d863fb524b8b9b95615c98ccc62df3531c59d61345a5d6c5)
(br 129
(chkN 8 4 [2, 4, 3, 6] 16 0x4382c23f5a5b5f091d845e41b11a255dd95087ab078974497ec15a70a98c6c0e29adac88b2a15fb03958bbcd45a55210f565b078edd62f473c8d58a9c83c9ca403d34a62c31ac93958215322299ea5f5c75f908c39e41c73c884d6c76111b0a9a41e1379592b12e62221a98c3476b50b2ad282282bb9522c2aca8a914dc455fdaec765b07b9088a8f40f4b9b8542f4ac8aae0291a79d687565211389599ca4cc00f9791ab87045c50f5633878e3f6120286889517a53212296212b1b93165564e1301b47c9998c609aaec8ab2bcd2cf69090f26160194e56eb05a509a7a4a5209ec8066a13abff71614c6ceb728b4bad)
(br 124
(chkN 8 4 [3, 3, 2, 6] 20 0x3ad2eb09427222d08c3d588f5b166a247d5a383daf849560937a8ef687d984707eb4b0cb83c26074b75803e9646b618e441efb92cc72583d5fd84e19d6e2308e1ccf35f9771b4ba8f3a8f66e37da4368f66f7aab1066e249c1e131df2da58112343aece26765d6b041ff6118ef67f07aeda42c4beb9b0bdb7ef628bd96f9e5e82c0f223bea222bd5bf5b8f62df8be97ef43a245dd254d9aa23b64a5e2f071e41e2eeeab50717a8544499a461c3db1f07bc84c07bc85dd95)
(br 74
(chkN 7 5 [2, 2, 3, 5] 13 0x19e2cab2522d9c8e3388b679b91c1f3608d15e8ee08d584df7525111023466d766e1ae752be8d6691e6c77ebe911b04c60602fd925a381b53d35a1dc75af6ae5e6712f33c3e2d03088f54703daff7aa2fbc993)
(br 69
(chkN 8 5 [3, 3, 3, 6] 18 0xce1687290878867ef48644538598c76fba4ca6ae01cb647ae55c4244cf290d00f757111292dab0bb839501cafc84dd9c3a1f5bf23c07fd82a17e4270f25e19f66474d80f93ab0bb8395f25984de59dec5999c1dcf159de4708e142c6c238ab0b458522d8d482385857deb455b383c534598c69ab079a4eecc1688b8d5866675b16c6e4c0c69ab0cfab23950531807ba9da445b3701cb64733f5c1107807079efc84c67c580e373602dcbeaf348c9c9)
(chkN 9 5 [3, 3, 3, 7] 19 0x757b9a075457b9b2f5d8b33312756144ba2bbcb926121d5e948bd2dad0362b0a054b03d64222b9d56fe4f2ece110381e137908c3c2af9f3ba5045e4a496df86b9123ef22f5dbd85583dc4b697911441ef500fa28e97f6807fbc2f5bf2b10c430bca32fcd7dd2bbcfb9e41e6309859954df94984deca422f273c2c2ec73184c11132881fe5edde04e0ff2ab319e5362b24eadec3f8f663038de5c01e4496b301d9f02cdfd8fab53e4df904e37f75d5bc9584792c1c1649958d8513bd91d6c41e634a11791360f258398c5d7111210994858973a989088bd96617aec6f2ecfa4058b7dc8e0898eac9625893ad5663470941e4b3b0505bb6b3c03fca395b322c961b2521c94545e83fac4a3606cafdc5e918b272adf725258ec531b02be68bee877b45d9cdc03eac26076adda3d1684dec2da3a519c6e4c1b0ab83d2d3c1b2699ed23d19e3a444b4581ece0ced7fb36d49bae230b7bbb366e22e6e931d2d0941f0e0cf2a0e01db48ebb07f99b922514f83c159a479b02acf07092f564c6174b370a9281e1b098079582df74b8f297eba069de6e1e66c1efb8a85fafa467031645f339b4051685befa5375a0aa1512c81a93892b1e4bcac339982c565583c0c4a1b93276a65c1a2d290a4a82a779b8a20fb2f37e4678448ecbbbd9ff0294c56ce36159360fa5014cea407eb40983e2399c981916066451e4c3dbc957580e4a0f19ebb8b9b1f7273ee364b3ad28cc13fc1e44944acf1625939bc9128079399c8f370bbae03c3baef370941fd7d2458180a075a155212a38cc4b264ed65f)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup46 : ClosedState 218 (0x2000000000000000000000009000000000000000000000000000000, 0x2fffa20000000000000000000000000) :=
(br 125
(br 83
(chkN 9 4 [3, 3, 4, 6] 19 0x56a8adc247a226206d07440444c51c258b39e0fe0ff1bc6f87467960f4ad5966ab714592b39c423f9e05b32895cb38d592a3c906db3c424f9f960f72e67441ec5aac0a472be1dcb25927dd2404c4fb8b0a61566881ed80aff57abe225b799ce3b60214c0f8fe0726e5c91f7e2620604f972406632f801e172e4c6832fb495af276e38d58080c031b00e06014d0de5d1aa3efee7ddcf01aaf6ccb6d8aac8cf164b2403137534d9662f6e883315bef562d526ac5694040be8a4e582bf714e88dd511dd28bdf945b44f957741b49512dfaa2263360789d2a9bab1bb540f0541eb28f11998478bcd703d7711f042681411ec9314b0f7f36abb20aaf957008de15332ccbfc4c4b31a3899fa8f4dd31223a20a581e07030a8cb2b65af82b541e0525accd859a23b81e04032f80cf7b356fd5e206fc564b24e032c9979b91c911edb08a09584e079b628ee618b9928af25a21b0ce363980d8e5c4d0d703b799701ed09623ab272c97c4b32f67747393ea012d6b)
(br 95
(chkN 9 4 [3, 3, 3, 6] 19 0x22c4ead95e5222d6ccc16f9e0722535631e2f887dc1f3c6d2a08764148d58ce1e559168322d495538ac339308387c5c7f12f224ef7142cc3893cd8b5602928e157164405a2cf633231524259c29c501827aced01d5d50025677e2c0e12d616bb407aca748811cd2d750ab0e5a566681e05857df8e910e0f1efab33c0fd20a3efeb07aac2f1efeb5b71aa03c03cb7495606ce55856eb872ad26890d1c8d3acb68b03e1f3491c0704ab0196edcd255a2f6ed6942759aea4431fe7d5fad1ae750891a0d24f544755103b2e6ba689d7b3353ae2444ed5c73c090f2e238933f2b00f568b75a5097def97fcdf8e7c6e434ec3cefacdd60865ec838159b91acc535c9b01b8bfa68174dcd9b92e0f137cd5925d67063443ca9ec2aab554d850ab07b28b2580feb4dd1046ac6623e6d66eb14e458f179a1ed1cda0403b5dafb5cc12f67a5b70169eb29badf2182eaf05a6e2ced02a1adf02f12cc1dcc21959ace2b34d82b9a385107416d027cd9ba38174eb694cb7e6e2ca8a621d90ea6ed7d6f82373477d9160cf9dc0a99451ca9988a55b721c3bd1554990ec9a4976dc533d95059d165cc5a39c12759e6c1dd0c14acd221a38a82f1abdb)
(br 86
(chkN 8 4 [3, 3, 3, 6] 16 0x35e0e59cc1a222ac359611ad0896d10f5cda20335ab46c2586dea2d0b59339d5e23d490d389107ccb5114fbb047a4a28f680c7ab9874074e1b22a591096e7aab98546c7ab9c90374ff149893552868b50b5b570abc175e4893370d56964414b255a2d1167e4101d06481e2d56da8730d157673d81f9239f1f5fb80f7bc63fdb96b24ea1f01e13da0371ff53300f1af6c583b92735dc22bbb74cc737a9dcbb8d8effeb783c40965a5144be5fd6b5445833a3df739b84e97dbad3d70f53aeb93766b3f43e10fd39ab2ccfe34452b8cb8bd743e93ed0f6d4f7888f727eb25d43d9a8220f35ceaed8d12b75db040d1108e3e1df501eed01f6665823566d0380f4a4e05251b937bb4f9ea6b5bfc9ab4732ddba6ea59bd14d)
(br 80
(chkN 9 5 [3, 2, 3, 6] 19 0x1259709ff2bb35255763f0f9bb6a00d2ed70e68b03e4aee83350d4035ddbacba5cc7d374d949d80f80b2e6bc999b6a1a5580cafc47ae32ff75dc97f1f0cffdc67c0b1f0587cc7ccf82b9fb531f33e0b9b5a24eeaee220108c94bf73e527dbb126c8ae234bf6b033fc40c5e6b34ddaef9a0ab9a9e7b55873e3b6291b24910a710100ce9f493ba2cc92317da05beeb36d8ccdd0188adeed8b03602c7d2fc578706c2aec01bb91f1600ed404adddcd009ba9727ffefc4b47501ab40403dd3e807da12028399743f774e92fdf465a93e9574a9a35c9c98d11724042b577db41a99d0924925d4049425dafa1662defacd9b24bb19b262c755bb996629105f96e0bf06b259ab724c5f11df77d415f9247f103c46cd24c344993b53a95729148124ba80cd4498171293af6812e6fef49c971f520d3426f9a87ddb2489e84b834469c01a5d4fc6c56b9fdc13716b3a74b8b34ba0fee458b2441a9708fdd2cab835364c1)
(br 77
(chkN 8 4 [3, 3, 3, 6] 18 0x694b54367309bdbf64269f04db2a734928b052df09a33a1570da25249cd45ee801eb688036dd4e696eca9f3abe8d629d105bb831fd36fb344929a7f7689d4b24be8a937639eeb16090b3abbf120c24f9e97d9136ad1495dc1aa9818039266298b39f934a50f95e51d20b09732884ac8d9cf18fe58ec6ee5b48495fde5786726c71cfcb0b288df1025149288680dd6d1ab916ea514d8239e7b35c91d789ba07cea5952e2490a24f433e480d3a6583c1be2450a41e8aec8b1649036455c1e14d480a28f6979614e88d8531a97494e7b01dc526c84e53f5829d736b3d2126c83b2d4b991)
(chkN 9 5 [3, 3, 3, 7] 17 0x16dddc475295de752406ad55af5e27b49dd1b7cd717aab475cde749a444bd6a8a1bf11b72324f7044d63ea7c19aa7b7450604533a9201f4526ee5129288382f74a2e2719d223744524089b914b26c1cb063e1c560aab531d60b142f888f4b2cfdc6cdd0103c4e80c09ba9dad3ac8f115bb61dfab2cedf159877d36b79201f450ebbeb82047adc9c27abb20a09d57676d6628ee8dda2458febf57309b9aa7c1b0d7dc2cd1168690d0653ba9251bb887eb7d911ea46747de49de9784bf1497346c14a105251c93bae64a097b74524cc29eb515992cf54112ff04a45eb788801822fa396166891dadd69465d68b50da236a61af5a0a75b3ab3ea6dac94cf4b54e93acb598d0a696a77dd660997eb25ec56759d6662ee0e59295400cdfadcc25eaef5cb3ac3496883c05edaaa283ddd2a0a407a51403e7c7a040181e79cf750e7d14e81db097f7d5cb0ddebaa946ea89bb6a513502f53a8fbeea8828ef5a221394ce803b6d20300c16d608d843cddbbd61b1eaa28e433741f6c146be8e54a7238a8ceedcf889))))))
(br 95
(br 137
(chkN 9 4 [3, 3, 4, 8] 16 0xef1a5eb890c4f908d6373d1979d0275c051439eb82e09d74d09fe8b8faf9197ecfb0dc7db93b95591c64faccc413d0772ff8ab9ec1f507b05d438cde0c681bbcaae3da23bea27b8233d4f9cc6a6b9855f3466ba91a0cf5c5d731ce7cef9e9de09f3bcd8e2e626344e9ebae32ee7e3d9d4b3ae3a8d03d73db99c05a4e66e0910efbd88d7bf2e789b277bd6fb98459d2a39a2a591444ef8e8ef9cc06929a24a35df73d966e2c121d4192c730a7bf25f6d53c2f88c58131f16b3fee78488a02f62df23ca6a0b9d101ffdeedf39fcdbec73f735befb12d7da168225a86f791a0ce36f5f7556501886c773e211af644399d636f4f3f708d236fdf7090b821ce505b4816ce170171b6a730e63425e4e667e559cc8c18710e731a334521c25ce8924e7ee7da0e11e48cf69eb458d345175433e4ad85e8775feb45aadcce43debe34fdaf41defc0dfec4966434719bf67bef5163b94875e9f6f6598e91c67b4b29cfac39bd8f64f173675c85d69335f0de67932bc57aee532da696825afa4caf15c5bebf68a29a2b91a4e933ad6cf5ad2804b7e8799f89cf096061e22673d234170e10cf473cf40a1ccc8d21a1c35a1db56fc4e5a194ef1a033d4a691c7ec2928118b1a71721dcf6f4071ec3d58e37a26cf49c439e9aca88d3b90f5b995ff3909199281e89728b7a08928ce361c14157599810959c7a1e92a6b9c12b)
(br 141
(chkN 8 4 [3, 2, 4, 6] 15 0x256f89c46ad8e7d74e8308bdb4e1704f94485394ca2e3a1439e24699c051d164c5be370922c188b4e4e057818ed5c98472b650bf61588c2dfad08b9b56efb3e651716f8bf19e4cab2741a38235aa7dd72ae7507b7b20e02e93398d0e64c0f1128480c12cc53b0938bda1b87326d282f7e0a3a22aca1f357afba8838f28e930512547df4a2de4434bfb28502b49502de2e64c41d28d05ab0d296c8e7db466c2d04d104a4cf5dad627446b28339e84f401122d4503d128829afb4128a0d488176c14b)
(chkN 9 5 [4, 3, 4, 7] 19 0x440a56aa05933d2a80ae62a93578ed8f1aa202b988b39853d710f71c1ea5e1476937b0f68c7e9ff07b932a126554ef60513b987a97b615008b505ec498519bcf2a7a5605057cf2bb9c9ae2290bf1652f737b828d75351277a168aa4dec8dc702167dcec8544d107146c9945448f439b2f64960169dcc4ed8936d849e83d73828d7505526f60165ef71a4b23ea1cedf7bdf601da5cd26f24ba21b74ee6141ecac992c08f64b1eecbee2fb628067edf0753db18f27117050d6f8776d9b04f367b47737d8ec8beb0ec5222d6d121af4bd3bf3a0e9b00fdef67c8e0eaa3b4593d58cc1bcb51a0190d151704aca228e92e8cd662b176ee5a0079ad3542b8de201f46f14de5055cdabd23321f2fac9a515a060d7353b262514a5e3dc98ec0f1b14468975c94930af9363929dc0b77350171fd42be344b64e6c70711aad75c47644699c98bf115765160a8a7103da14f16cffa352407734a254bdec8bed1da262e06a1d7317019db142c1136a74a5592c98280326ed7af112604062e7a04bd8a73d793527fc0bda070ee8a025969db1b72f12a1ab1d2696b63da6c560877b1ba11b5573af3a4931099c0773011205a874a5197db997677be14c5fa40e9305a8526947abdb2e276e8916076d824c1d9f2d7b19ff212654b1407149682d03f6f24980bcc52df75c5a4d3aeb68a2b9572697b49d0145fb6499262b7b25c5253d6b)))
(br 97
(br 77
(chkN 9 4 [2, 4, 3, 6] 17 0x1ba5b121b9282ccb0dca837fbb232c088a548f19604d65e67e2a80debc8e976372a80af544cbbb0079d8e1ce2d972f3539ef20ef7abbaa3a1efe2f9e1d1bd90a2542befaac72880e583daa02b611069d406ec483c0e85897dda897637176ea82cd1151066e4344a2c1f4e28e582c12e5356941632fd456ecca7349bdb228d5d76513aaed57aaf21d6f546c8b7eba2275120f072285ebb03825c74ba069d277d47bf2c1604dd3de5d01cb1d7ae929dbdb22579591cf75f784b55e6ec09b7ebb020f03bba6ee512c912edc59d80b03d93483cb25a1d60f0ee90dda7c9773b37a128eec8bc1281f96eb1505e90241f94d2e77616bbbe44a7717361efc0c46c112765a9e5cc03db6549070e60e3a006d28f4e32ccf033b348f7f97365c2381c6838bb1d892e8891a0e03942c01e5801cbd2928e39f96abca00e5b983c34a4d97380e07e4071b01e3b02248ed3ad8b61d46e1d32c4809d8ca36db45d3c50a0973d4e1b229151b574953948502f03e522734b51cf8d2ed5c45242af6fd2b9e07ea99515246ef41d99aaa1edb3289876361cf8bf7aa245650b963928e56d858193)
(br 65
(chkN 8 4 [2, 3, 2, 5] 16 0x1cc39e901b2fb0e6142e0e0831b3575c75f769ecad897dcda44db98ba518e428d419aa89443563b3eeb9575b98eea2750c6838853616ff9f1cd4c755f5c21231bba2befb599768443d69475ee8e665aaf4b2a4839746ee520dcd2474d24a37b25146944c79239cbe10de876341c28a2659cd0e91a508ba7797c39a115e3422047397484ea5ff43e3a834ae28b3f5f74483c3afa56c75ec9656c5c073bc1703ad81f1a11b97a5b6695a9ef8d07a53b02f955524211a8896e0ff8bfee7eebe596c11cb16fbb1a113bd6a1d4bd1a97486a4aa20a013d5d08a1c66108ba89446c7b9607635d71ead8218daba5bd93)
(br 83
(chkN 9 4 [3, 3, 3, 6] 18 0x953cb059779414c092e5a2cca17363ce5b1d54364bf621aece7bccd867f66ec5ad936031ce5f691945ce687c2c6f1a8063522f2b4add38146acb79ffefcd53606b5686b7f64377ef28865621ada6c4964442147a9ccbfb59123ec495dd8223a1d72de44acfdc55dd8b07835d2731779624445600e1f2ac1e01adad5269c28cfe85456fd7659fdc73b3fd9454e19fd89d66240b1a71f1e9224e58bf8438e05daa4927af2f95e141c34d54a0835792d2940bc581eb62563eebe5d90511607d975c0e120a24855bc70083a170dc249ffb207859d9ba00eda9c7607ad8a2072c519785b8b82e3b9663ade91cc762edcc1e5b122eed43551288975c1e5b07050e76a07ac83a3b03c08285952ac2ea21a85ee7038057a430bc5d1fe5839abb39defb9565ae59ce51c8105bcde9db0b0cb022e010b5b0e7280d24f455e4a9c35ef455ef73546d473fab8f6aa593)
(br 131
(chkN 9 4 [2, 3, 3, 6] 16 0x288146a74468bd6801cb3d337aea24b0f897d0808043402caa7e344501812975c1b9a6a3ae0fa280b1275e1f1efdc6a049abef9a05f961aacbef1a87c12161a9e8100cb7038884851d05c10c6a889ba205d7cb45d2234cda28497c6a048d51ad05f3d06fa28fe289075a1d20e9b0730e84482408599add5115b0e6ee6890ea5b50ab0bb63af9a0d468b55a28b6814186dc3e84ee1d12e35259dd229f2dd0c12e8795f73bb348a428d019c8be246e6ea489bdd28c3e00eea89a8350267f3ba401eb15f722543f546e8689703b6289a8ec0f33f8a245109dd0e865d11206d66e146de2de48af1a0905811afd240636ae221ddafe1a01b578d252d007ca92fba13ee1a23d7029e6aef1a9284cb04207962e57a48f408078ba29cfab0062f96131e9252d5c03454bf00d4c43c6d5c8d92366a55ccb1941dd7fcff05d4e1c0b92c6bae1ba5f2deae147372d146d0817f33f97e5355c345a3d1081b5bd)
(chkN 9 5 [3, 4, 4, 6] 15 0x16884ea0a690510d5cea6c2ae65e2c83d3964ec2f5d4ee4157c75cd274a7e877515c45578d32c39ceadfd36732f209d810d277721a243cbad9015d5e74845bd75121d7a57a093316cbc76066e09469a50e56cb9a528bd07924682bc6e90f4844ba8eba10d0abcbc4811b9dffdcfb3453c3aeeaef224d5c430e2bd92f41a22245ea179090a26e0b2f09023a089a8cba20d634282c1ca2eb9b0eab71d42d445bf5c21c157c1a0040f2c330d1977ae71a240542750eb1a57c1a2432e345c43d705adc6e0d437b239eb7144d77437d20ccc7e295f02ab905d41a266e41115085faec7c0112008badc0ddd8d374242c7455750e8497a09aaa21a04c69cd0a54b836a741d0a08a24e51cb4d9cde77451dd15b1c1604d215c879bdd158285a9b28adc5675f7446e3ba9a42c1ef4692b2cee8b3cfa6e0ab71d2ad363a90f5887ec8b65876ca5b5)))))
(br 93
(br 83
(chkN 9 5 [3, 3, 3, 6] 18 0x46c965a7cb6cdd42690509a044449bc7913ea0db9c256504d20a05cfeb2c723da14e1e29e923a6d7abb027736eb2cdaecbb476dd92f45321d2330bb97e9b259db2a6915fb17348aae76497c0c4b332a86947e5dd87397eccb217913e332a39cd8904fa765f1cf34034aa5e91cfab5d8ab2d908b28e6abe704dd855b9e51ff738f5cb2b95773f83da152c84d512da4658189fb2cd5a6f741e1cfd40942aad29b07a50a848bd4796f0a5bcaa988d365bc6bfe901a0d5c4b6591027cdd212259139f99c35cc1e694a0e5392cf2120a29e6c9764594b056bb385befbcdd9cb0abd3d925c126c1c12c8a0a1f673c811e83c2c25edb49e4484b128404f95bb6ec8b38efbee805e4e4365909db0978efbee8eb8dda5284b590087f5763e378f45ed71e4152c6f0259f486773251bc7b67d479db3c895a9a4d213e51623031ae12f4d27f2e75bec8d755d970252c6fb432fa46c9a04f3f5d0e58aba5821120b5773068aba5853d273471b25070a624691206b51d71284ab884480b4ee83dac2c8b8045e4b88cb511ed11ecffa1cb1cf11cb1eaac1e2586fd45bc472c1c26f2c095e16035092e1b26a593)
(br 137
(chkN 9 4 [3, 3, 3, 5] 18 0x1c7365ee884b71577326fceefa865a1071b8f3366686e4ba1494a29f2df7489ba1ba5e65a34abba928a0e7a875f2c1c44950a496a4b4d8687ab3e0e37d21a86a450fad45a83adc970a25df71a41d0c9de8cd020d4e823d706de89d5b8694bbde0734398bf93fef79574b86884cbabc69a887fae1a810092e1b2606a4bf5d08970d25f90c08dc9d3487397d0b752734ab9dc411df492e4b334df8689d1ea1498df512248396e4a06ee844294f2622868229704da453be909df525c8827fd47ab999ac86817feb25a2d5c48c7d2ea7e4ffa1f0b7b3a56a066e1eb648842441cb706a444beea580ddd9b26d28b71b825884d537ea4442b7250976536cdddbd19fb4a1f498c7d2e5b90fc9950c7c08352e1593fb1e59fa4fac9d210a8694fd693ea276e75d9655dd08b766e3d7741cab2af740ecb25931cc281ab242110add5b83365952543ef209f2a724aa729d5cab84e13ebf1cd5c34a623d0827a7d37cd730079666b9c680525e44dcab992a6c23dcccc6e2534f7c5a2590888457a9a6902f6b786d979574d4686e4b13622b773def7de90f6ef85f26900fe94922e7e236cb4d5c0dd1aabd903960f5cbd28d392208e5d5cb272c7de417fab810471bf9110d10f950dc23ea8d33124e803969d11b8eab910efbdeed939c1ed6fe48b7507488397cf015341c4db2add65d6157c7d6ee7e2dc34a8bb7b397bdcfc9c65a6c118fe3bd4cc4b98ab910474f908d38aaa612a739aae934d24d65a50a5ed)
(br 131
(chkN 8 4 [2, 2, 3, 6] 15 0x394d1e7b12ec8f653290a41d09b636d62581c2c594d3df81d0803a1db6ea91b742ad2206aa72f2ca5965340804856435a10747e5801dd06b9ded54f2e6c023d0f684b51bc6aa601298de372cb494c6b9a8df1a10adc7a572ccb0b05302420f509a802a63d4dcb228db58214dcb0d8883890539b960ae5a1e3743e0540e5b6829c6e589ed15a964b89a84426a4946a5e1352eebc5059100e7b8a1a3d88425c52396454386fa853cb053ad8a6b8691f1b32c229a12fb9e80e67dbaed39e1b39199ec8628842cb6f40ee43674aee03b4d3a5)
(br 149
(chkN 9 4 [2, 3, 3, 6] 15 0x14c32fae9af52c8d49acd3baee5b838f25321cb168420e12fa13bb3e6d2dd77f53caca5ed81ba9bc996857700f64a43ae771ba15dfd52853f9764cb8a2d2109c0df206a987743ea6dc9afb4bdd14c84abb2d236e9af54d853f5d29419f8d59f26a980d1b0e73a2d5bb2c28263d675cc05fa3d0e5d90709be42d55790b827f59b10e5d9ddbd063eae37f7e8fc6a12f03cb39c8f47e9785a9a8447b5f2bc4d1b53d20095c792bb9c6e739a82c4bcd273e73bf5de58b536c8239ecb4cbebd21bdeacbb3364d94c554b641426d92173047a1d27b1b1495729b20acbaf72c1c32ded08979dd4c03fa83f3d80155d35df1483e5d91ede564abe5de950b46dadf48e7cb39bdf64b2f2bdfb4bed08a67d4f2c1eecd9732faeaba11e72e2fa884f7b3e1708dcb425386aa9eff3ea19fcb3740773f54db20e7b6840426211b10885cc262d6746c1bf3ea2cbc90e58841d15342827f2ccd5eb77d429bda2852a04d4c36a732dcc731cc847b974bc53ad7901b2fa48dfd449591bbc873cb3de69d7429a3caaf968ba52ccb3984d73e5bcd5c65f901dcc6caba5157f50d196140f689)
(chkN 9 4 [3, 4, 3, 6] 15 0x197ab858a9b26e4ff99f92e3c8108a699f9cfb55b84d537921dd08fb3167e45c9ffdb165cda4c7c14cfacadc42b3bb7a3ae8504d73d873011b908e7e53455c45cc7393ea3ca6bd4de24730a75711792ae77d236eae23644bfaae82e7ecbe3e14eae770e757b224096dc171f33e0a68f733bd9b640f68cb0ae7b743cb96e9a88e906de7cb3de47790efcb2ba459cb0bda085cfd4721167fcb07fdcffb4b2f2534d1314003cecfe748487b17a2f685a58e7d93d8abb992e141095d25aa3452e62963d5b396055e839f3eaf64242c25ca557ab75908cc1615aa6adcd28cb55b33615e4473fb22c91bd730919875d4c9c00f49ed4d36230a5bc84f635fdcd07b46de34e7bb672c67def6dc8e6929ad72df7199b69b26fd4f6e695345973338e46c7312691a59cd75bcd3daa63af25ec460bf05f896dc73bd2aeabdb672c7b0b4b07)))))
(chkN 9 5 [3, 3, 4, 6] 19 0x1bdeae68b07580f2ce62e778cc4839deacb49de256f1a2752e83210386fd6fd0ea77dc26e3ef51acdc483d489acdec806e3e3579137af6025e445ec29bc893be22059b6fc1572b23300febe6ec27110a11058b154499f8c7eed671c141f8092376f7ac8440a2c17d5cc110b8903b1c6385c9c2a2f2fb431f120f1ec3d83c97a4b431fd212cb4b0d2f654960e348d9ed64ec5ee9078012b7ab2f7c9801e7e82737791ffc75a85ed8a397687bbd93028ab8d50fdebb48b747b5d884afca7ab8bdbb059d731efbd5d99a1c483c3d5daaaa69d4b3b41e093d64d0f81e25f6de8ed930903d772cf4658b5df057f224377d49ba473f168d9a427c825e72fb6285389736ea2805fe712960aaa07e59eb59962d1e9ac29ac81cb40f4d2ec43f8ef78abd60927bb1ce2c1e137481eaaf2d7da5504ed25a3d6b165ad1c0783ae807ae90705d717a1bda3b41e01e5ad603def48820f75c49d81bdafb4ba820b575b71b7ed072385cab3bb209c1eb2266c65de8f41aead74b43b3580fabe9934a2d44b4814f2c4a111930d35ad6934d0f64a3b4d820ab86cd5ea7327a504b4cb1b74a5b8adac29e581445539315b6534cb05f509b973ad624f4398e7a5970a00756bb1de6b9f4981bcb0bc0e87c7abe99686ca4c3ed95b6b1ae2d28cb0a4a24f2ec9ef6a9)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup47 : ClosedState 218 (0x2000000000000000000000021000000800000000000000000000000, 0xafffa00000000000000000000000000) :=
(br 151
(br 81
(chkN 8 4 [2, 2, 3, 6] 15 0x5ad6b2e1573a56830e297c9e6e059d25910288b8d6c50b4239a2516ce82b9dab82b47e20ad5a4e16cea0e282d22e216b348f8278da93f00716fba8e5f484df351d2f41845071447038d0ee0501b49163c03f308ab64e03e326e8a4756a0c0624085da2c74392fc8f13fdc2d7585816c6c380896f48656e4f7c6a4b13b560acb8ea1244ac174e9ca0f1c0ac29a8107b3ba3e7538aefdc8b4503df7a20295bb40af7cbbc42dcc15b982b0273270b457055105c4e06b48ae781495cc8ada15befa6744695856043ba8b982e6ccb9e5dadae7b9db)
(br 97
(chkN 7 4 [3, 3, 2, 6] 12 0x1582e869dfee4500b5d028a7701606ee57001ae8b7ee1740858040656770a428b557776b8143bb34abbbc569751975d73e0b6690e8b7df48db0b7dc08cd877dea811cb61c2c01a3d56b39f6696f858140b99c60eed88e0a5a66bac5ad)
(chkN 9 4 [3, 3, 4, 7] 19 0x25edb08f5a0646b92b1ad5a6ba345203dbfb846b92bd795a15ed99e726b0b15afb8914f6c0be3aa22cadd44a6b0104fb7e5a68829edd3e1acee359cc6fdc45e9016bcef39ad0261c1aa36b58f86b9f88747392b0b1c8add43cf9b93581a0bdba3ef80dbb88a0c460ee832b25f936b93a9311ba9564705ad36d160af9e11c77be6b0ac2cb48b29ac9a82b2dd7817f16e68a77711bac68050d535911e180553db4584b8e8c515b144bf918594f593dfdc49c57538c5d638a6aa29187dd481a0cba23b31a2291e188b4f1aea78b0366e8879c3b6c442c128751fb9471fcb38ad0305be4f652cbc68e70c59523515b56fb2d61c501b56fbe38fbb5c5d29c688dbd35a2dbea9161f48baa1cba36f14e48eaa5ac32b3ad8eaa4b9ae451ca2a9a6c34ada7a20e08e699a7535c6fcac6685ad08d16b20ef9a37ea71a14c3689efe18570f029a92d87050b5871445c3ab586937967166b44388d5b6636a81897d5b6f498ac5116a973c592a4e33f8604168129f49b0cee23117e65361a90a7e77703db234442d6dd863a66ce99a66c5a75e6ee79a3a56c4506a1cba5a1065603690884b92d1c8e40754b694068b5cb2e02735d8d0b43be96dd862eb0c5ae4ab7375045d494335d2b839d780aac397514aae7441e6385a12cae97c1ff468b4885327fe88b434a2e7144bfc68d4d718fc5d791544aeb6511ae9b931c80d7451258d73aa1cc988b55ccbaea1172f44f7c5914ced7a8aa85ad154b55a8a4527f2245730bed)))
(br 139
(br 137
(chkN 7 3 [2, 2, 3, 6] 14 0x45208eea20fc278dc74188347b3c2e92c2e87c72a12e0a2bd84d2b54aa8336236a8960a289a83449263dea8d5f5803823ae34eb82940a75de8231a469ee6ba90e3d7141555d2b)
(br 81
(chkN 8 4 [3, 3, 2, 7] 16 0x9d61c7277ee7159ab2584de2f1ca8c78b25a2bd8066ff7bf3601fc71aff70afcebad99162cc1d0e7b2aab3ef370612e2d640a4b9b7fb92fc776c22fb71c2e872a45beeb34503f49452af62f8061bc067b3b99ab305197b333f1133449dcd5063342fa3acb1e834a2cd582acdd4e227ef2835d2b32e137cd3d4a122565d7427c46ed758d2ade65bd0e4aab0ba6cb785f8c8733db90e669580a2a5c126695a2b1c6dd4e17e2f45a28e00a3a892c2bb32bd611f1ad5a88713bd5ba8e356ba08fbe75b31d7e40bf12b5921e0448efc4417e2ff753d0b)
(chkN 9 5 [3, 4, 3, 7] 18 0x6a5a686ba6fdc6b92958568b7dc1406b4578590f822f7c3e4d2b568c7c8fdc16ea06e9d11f3f7913bcfc5e568e7fb7b29d4dbc86800a695e2f33f98cf93a7799ff3f07fc2ffb6756b82f04f8be4c5ff53fcb8468b0b34fcfc5efbfbf44920afe392fb8ac669dc461633c9b5c24e4b3e5cf451230894a8d9288682b230dc1aea1ec083479f3f77f1e94fd9d841eb099ec88f8dae05f27978d0d75245a582fe7b750288c6a524b03e927a1376c11abea99d1744118b2cd128aac14d47b118add636282bcb9ae0fad7fba9067975d4514f64468aea114a14c682bcd4e99a5fe97a0cfb91b5c45d5c50779d11e5cf42a9b0c76bd58d79b18ed72b64ab8a35c4667441c0761097840e87cd7179de65c4d0bf0896ce07a21a80f44934b8a09727150fba8c344ef28c51342b36b463d57640bd2c148c0e1564b17b5c4d3bf49e1144d7cd079baa03916cb08d7619b538a2d7451162dd71e120d7079bb31866c285f689d056b86d85b5c5314175aff7aa97f10e05aeb5cacee0a41a776bddc43acca408076bf0fcf929744d0a0499f05472ee685d0bedad0ab8a775a9cfd6b35770868e8aaf88f3308b9de7e63def5baf1)))
(br 147
(br 157
(chkN 7 3 [2, 3, 3, 6] 14 0xbc04860a8b166066924eaf3486c20a309dc068292051c418555a4e2956eb2bd168fe77e25d7c499dcaacc20e94a01fa3d98121bee4fb6116d7b7defa3443c69af842f21c1c0b15acc249d580d52cc14d9b664e2349a39e7af8db88e0847b36df37ec75a98745ea989308a7052cab9)
(chkN 9 4 [3, 3, 3, 7] 16 0x2396d9becebc473ecc73d1fed74154b1cfb3e212f9e12e2461e758749673e4b5aab424b4ad1dc712d124b030553fc04961a036cc24885401e8e4f664b1041ff6bb0e2bce34353c10cef16f4cd178292f9d1063437ff340db7127481e7ac27589dcaac3849c5cd6115aea97abc2081e6c391a17af5f772442eb2eef4500c435abbd974547349ccbc0321eb57745aa17aea7756e1e3567d849de67f81bd62320fda39e64b6b166e4d67be0b01ecc6f85cba46ad99bf68e4e1052dc8fb72928e3ee1f085b27d30ff255837df7364b29acc8f2f7adc8493d8761218eba78dfd7ccd931266c69829269bb82f739ac24e8e0df13c68f40185438938e8dbdc23ae1d5bc42faa10f1a6f13bdf0bcb6e2d694468198e8dc24916aae3d82087d35ff3d1789dd21681a4d6c02d0cee0a126bfe2f1684eb6c29446fbec21d74a4a09ec3d58252dcd1e81dcde7beee443b901a28774313c87fb895acc2ab0bc473cee1dfec0801fbb305499c94c012d33566cf853031216197b7ee79dca99a26e8f66255d1f68eb610e168e249fced82df22579223d0f79e05e230bed065b1391fcf0179fc628c2d72347af24a6f21f14ade213fadac611682db4020b70a0b6c380adbc47bfafb8d283be11f79b665992a1e74f43bacc016dad03db8b))
(br 159
(chkN 9 4 [3, 3, 3, 6] 16 0xb61c7a6766bb53a33cd81e7d96f535391e9d5902708d7e9eb70e07801d987670ce4653ca607c39e9998f05b77c2f130e2295e789253da249ececd806c9c3d9ab2f58496f31681e03c07f195e2d4985e2f545f787c1e6c8d03d07c9a2178b50e3aa491f8401f24344675d1ecdbdeb14f2316b5859920311c3e036347a0f35ada53ee722a3315a67d621d490e664ad60b5aec7cea8a668576b73f5a19f034bf65d4fad4e516ef57c4492af3258c7a3c5425a3d6d666b04f7989eb331652c1eb0c9eb0f5a406b6943beb39d2f4cf2a1dc3ffd924faeadec920cedea451eb16a5034d7871f7f35581aad66a90ce5a5b35ca61c52670364871e8a3e694fb724611ff0a573c16e1250be1cab2553361b7fb8090e4c1dfd6b1cde1796e1c015b2be5e308bccecb96e49b721b348dec255980377cbb56012bf71c8cc2c935be2f1db)
(br 131
(chkN 8 3 [3, 3, 3, 6] 16 0x55801cdd5a1e7216db7dd9cab3901b488f6736cf2e384f2ce162ac2d475e6105bc8be1c7ddd6e4799cfdf6f1cd2671f7db33bc99aacf219b4edc3ad88a72f216f319a1efb3cad95673360cf3547ac1c29e3df6e28721c5375a59d657c8299ef3cce8722f1ab0f5c78c87297685bf2eb693e4134f71336b0db478cc5ff4685ff70bdeb59ab7dc57921d25171c21cbc0601f969053cd5997d5adbd98e5b1871c0e5ba20396dd469cd513935a4b0c68a2930fd6b8a5)
(br 124
(chkN 8 3 [3, 2, 4, 6] 15 0x5e92fbb387901452292962ac9c97f7c73ac9bfba281ee7838259290c05f755cdc5ea5893ac97b0524a5703fdc962dff7ad6b30c30cdfc80c91252c6d99fdd14343dfdde6b4c7234e25027379eeac47cd8cc97f70ebf39213a6fee53af00f79a58ab27fb86683d2d280f259130a8a91052dd42ac1ff78d3c92e4e38f2d7d2c4dfdc9c54820e1e44c161b0bd8be1c75a5a9df709687953cf581c5212d6fb812fceeeff98494437c817f991edc38798759a594c0efb3fe4470fb75a1390e4b2afb8f30ee792c872d41db5d0b)
(chkN 9 4 [3, 3, 4, 6] 18 0xcd16ce43a3a2914a9e41c01e399e01e0305b4b380f47f2fbcd88f63a1c21c2d1c25d9c9f233eb1154844452208b381ebe92492a96490181600c3f492747f20cff32514cc4bd4bca491c662cccd1635d9d240e1d6ce32bd0e3af1e03052585427eb128b22dcf13f68875b4907f23ed8fe5f70872df2b67945a599b583ae67f6a5bef244bd6c9bf2ebd27d892965bf28e08a5c502c6673c252dc6fbb5c3c3eed2ce45c523910131fd2cfafb88e4b7dece4825d9c945a9e5e0264b3cf25b4735c3bd8962d82d6a5ab8c5457fb82f4b8702f014b43c928bee14c3813d90e7b2d3efc6b44381607ee6b4973c17a5ae80ea3ad805eb30ff7f301fa3beeb69b7593825fd9f9fdcd60e3ce4a590e5300ad950cd472997741517dfccc2ad4151130e03ffee35c0b6e4feba17e4f202e79f62a21f1fcc0ff731dec02e1fcb583dfdde40856f9c394c0d6d144efdd8567245b7dd66534e79a8bee02c0a1a4a599ed80635d6cf656b5b0a892421f891e7b66a2c0d9d2f0b791c78a2b78b58c2a47b29ce8439dcad2d0302f48daba8bc76fee058933ac243c19e812a6a471c9169482e6c9b7b0a56f8a45ad087860914bab067079ed2f6dc9007a3b6e499d6c09f1645e967879cbf1cfb5b09781f983ed9242ddb2dacd56cff71d68b03e480f5b3cc2cc1c4fe61df8bc3b603bce6fef0e30a5ee25dfba4a1dac46ad92f2de9b59edaacc2cff73594d39362ffbee06d13bc63c9750bff5a1ec8e67920f0c3b7f72d023f56d203c7678eb928e0bf6e0a5a5)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup48 : ClosedState 218 (0x2000000000000000000000021000000000800000000000000000000, 0xafffa00800000000000000000000000) :=
(br 81
(chkN 8 3 [3, 2, 3, 6] 14 0x1861544962206de7ee0b01f7900fcbd6a57c5c8174b12838b337255b129d8e3d779870965bf23b197f25671ab471972b2d8b64ae3f738a692cbdab9e7aee411f9fe4472b14c8f817f6f5d2f2e48a3e4f2e436a53ce5c911c20bc16b2ff766a88078fe41a11a585a2ef9716f9069e52cac15c0ce41609ce65ff7e21e70e5bfb8ec9679cb02ff25b1d99a564d5308ff926c6c9db2aef207bb4ed2cd5c6bf9efb85c77972b9978d0032b6395d060e8ae3ba6897f1c56ea6387797c6c25b21373b9bc74b33933fb877e4fbee752ac152f8d85f173)
(br 88
(chkN 8 4 [3, 4, 3, 6] 18 0x1ff50335b0c65a9bc8a42979bbb5c39a6e5c020f8d32d162935ec88c0f79f5924965c45a92c94b5de5871a24a9a0fd40f16fdc00a981ef324eb8088de4230bc0bd36c834f5f2a40f8d3d40fda2daa32f2e6b892d7658cbc935d1f0cac63f0600f1f35e34dd0d7dddbc30b0dba6ed773f1192ecd0dbf5daf645966b5cac0f920b3ae023af24a6a634f433dc765e4618dd4c4d134671ac329c5846cddea57c9b2416fb826bbfa36482dae461af4f85fbedc7ba12d93afe5270784732236f740403ea8efe5597e6ffe13ce185bc3615314fd439e5c05e636488ba9644d8d61668e7ea165aefbbc82c683681b5de7d4592d8dbd5d722cd70bed522dad)
(br 67
(chkN 7 4 [2, 3, 3, 6] 13 0x300c1bfe69bacee976afb3407881bcbb08b203399cfdcaa37d3701932aa6e01c98df1a208dc8ee43a1e67f743efee0bdd11c99541bfb84616e600fa585e18bb8d81dd718feeaeec216a47dd57dd61b095b5c25fc2fc99b261971d33f776681df3baa6342885e100fbb96c46e42cd5331101764b2afb9f175)
(br 137
(chkN 7 4 [2, 2, 3, 6] 12 0x1e42df72ee5b7dc46a2797de370c658135e71833b3894cac73f723f81d8677ff265db711c6c9127ee6185b1c3891472b12e8e10afa8f10cbc392a60d9ca89dce21601e4b088a8c681801fdacce7ee23158234a00767c534cb25118cc1e4d50b283479de3baad11af3bf02f563f95c330746955eae28d41a6c973)
(br 151
(chkN 6 4 [2, 2, 3, 5] 11 0xf5f44ea2b46fd7fecb1b4e6d723077f1fb87ddb51a075479b5ce56c43adbee76b2f5bb71a8d7006465a531ae5b658b7b5c42d49e4cee2db88c28918180b8ed9e5f72db9c3)
(chkN 9 5 [2, 3, 4, 6] 19 0x63c02f537696572984a577983b2be3cefcb2a614f98a66c0d9c614b0189257ca1e49019983301c961cbaa0c7953329c90180ac24e2aa3968e19f2ab231ff3036104fc930b5ff98e853c45bfbeea70a8cdf6c3307a5712d56b94cb62392f2c19a925fa8a47167caff8ddb4bb9ae3a064907548cc3d4b0d79295470b58a5371068f6d89737f35eb9110b647dd7f23d05bf397752697703be606c201bc858f31d4dea9ca98d2486d0367e65e6e0edd92459e33733e8333f21aeea384c2e229619b8e28f76ce3de26ea6ac956b1d45f70aa97264cc2e29a0b6b8d7418a5c51d970efe8d923a293307096e302f4dbb924912534bfc0f5456290bcb730c3b6937724e68ee30ed8ea34f30302ff252f53ecbad4e5b70ceb847daeffea2979447aa6274f52f0967ace5b2ba0cf31a29e934bcf5e49bb9e1235da0abaf1fc0e4d6bb089623e9f2796768232ba3417843cd5498d1eb0e591a5a1b648ddc25b49ab823c28337e02fb47b5ad752669844628e5edfcfc6dd149f24392c8725a516a4ca4db4bfcb5c11eda495e188d3ca34b437ed752a20aea355868314c6c908c5215a575e488a8b0f0e3edc05f91e42d4927c4b61dd264b112b1f75247618532fc0edbe47db9b88f06430ee3cb8b0fcc740a7cfdd47cdb40c7df8b088a8b0dc91811fdde76c79c28e7239cd25fcc26bb751bf708f8d9a007e5371a6bad8ed83ad53b7fb))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup49 : ClosedState 218 (0x2000000000000000000000021000000000000000000000000000000, 0xafffa00800800000000000000000000) :=
(br 103
(br 88
(chkN 9 5 [2, 2, 4, 6] 19 0x35a893d656e6fa8f4f3c304e136d863702a69eac26789d873730d563301aea9384450d1b2a0062fd695a931aeb95a7a6686bc5019df0c6d1b7f755453a9dd2708c23be30dc2fc9761cdcc373f25d348aa228f58ef876e61bd54584c294c31b0db23d41acdad3ee9385860cdebf5ad1e877c24d61a995a0d716b7d59add493d70cebd802dd01da8883728a4d91cfe4ce93bbb862c032a924eb44168b25fb752547ee0b84240be53ad46a893587ebe43b8ea373ce6e462df7302da7fc983eab641a2239b8c24c0c1f5b09611cd6a0d0961ab1a51090b25edd0f5b34416e6ea299ebe428bd56d9a065173b35bda3088c12fea0366353b25771664bd8c327c88d92af8bb235ddd4236ab58f323fb9dc022491a75e7d4f539f6d68250765c44afc9236ee157664ba91bf7059f7559dccb847eaedad8b1d)
(br 151
(chkN 8 4 [2, 3, 3, 5] 17 0xbb87425ba2eea69d20c4fa8031a8ead53726b6e1235f7403555dc068ea0d775b026762fad68bbf980c59838b00df3030eb779d6e8e825eebd875c3eea9892d229350f88a8b1d2d1a81dad19b3ab6690efdfd4886b4713df6b24d6915051ea066e895dcad36f1f451dfb8fb8ee39ba4eb7448fbbd65eb51d26d505a13ba01077b75a3a0e8add3ba9d17cad2300387c74374dc342f899ae7e1dc35ba02fda8106ab477e202e686e71f56de2e8827bb916c9b605eb5140f88ad21c2f8ee8059a069dcd76ed11efaefc4dd1d88e68ad8a6a0308ede2f0cdd275bb5a75639ba1238d68e888584576b625ea647a6c41a99102c5d1ed)
(br 67
(chkN 9 5 [3, 3, 2, 6] 18 0x2ee3add02df7c73eef3fb375a49ac36134d3d4c12e29b28c9f681d0b49b6c0ef9fdc6e89534e9b69d13967dae39b1f7f323d4e309569531c47586539b13757b71ca7a776e24d3c63c3f9a4ca66395b221c2d269b799843bf7fbab3ee466eb08dd12a623016fbfda4b1c11c5fdb1dffccea463a53ca623ed0488e743cfefb6471f703516b004756c11e101d5b26607444cd846e81b082277c753185771d392304586496fb4bb99bba22d3c884612dbbb43a673af60b585771d4dc9a30ddace24c2c6f7dcb40e0b4ed6c76d103b248fae384b92fb8a277116ee388c550591e1db8fb88a89dc538ed6b088cdb6961ddc35bee5aa26b9f7c3bbf7e45b2ee231ac312fa277924570f7ef8d51fb82491c7f2b9268945d415e3fc6d5c23ee15d476e475d93a170985b7098d61b5c61aa222dc9847ee3ecefc0eb7d47df0817b5eea8a4f8a5)
(br 158
(chkN 8 5 [3, 2, 3, 7] 18 0x2b47585c615b57f765b1d1e6ed39baea3ba894403ffcf6fee05ba806b7e403615141d92887aa3c5daf239239a7dcb6cd76bd95a036e88806e23aed3ef841453c0cee2cc225019b461e33ba0c76d1adb2513088a8fdcea7dc2c22b611adf2077031ed908f909cd117ee19fefe45bed23c3491a205d684777362f6e45a0c65b0e1dda93a2bb8968b5a36de61dda9b11498ec2cd40ef9823b722c762acbb4c202f0e59ede51cad0676b85da8b54ad4528bef85dbb62b5da068a3ef2785ac7df6e36ff79bb923)
(chkN 9 5 [3, 3, 4, 6] 18 0x1c53585063a023cdb68947b4ed3b62ca6c24415f0bb40ec6bb60d9aa33a010d75971fb9f70b3eeeb8439a4f4b0e8813f79d05be489dceb05a25377987788f3a586d71a78c5847a28bed04ceee8a2e61b6f35ff358dfcdc79b6e6e54593af370be49fafdc4dcaba9dc4de77b415e1c44b4b27b8415c4f9b5e6798be15deacbb0e38c2d6031ef586ff8387ac25747fd5ff987adc40a3d17eee488df51ea9bc96b0f32792140185cd08dbb7375aa79b342c7a9ea353a0ee8d49f50341ad9ea1295f09ccea032d4b401fad6fdc3efe66633e0a2b160072535872e28e91863e4fac6621e6e0b1dfcceb23dc73626f96541435e17dc1506031d1244f9e8889245063a51c31bfff7b1cc2f3df3f057920ae67f746a893e0764a8a5f08927a1471dcd26938586d7b2023eb2417e9f3a82df7c230f58ebc344a2c3f701eacbcdd51375ae23c7f21a68d905a5b8be461283019859724adcea831d1b81ef188e900c744dcef8421d37f3050ee1230744423c235de6f7cefc97ddf3161d7a4f4062ef4b0e2c23e4f5089dc04118bddc7011e7c9f0bfa69e019184e68c74af24963a882e2cad2480da55a4417cb67a24e881b22bff12e2fc963c77469c616aa4975c213da6bf559afc9356838b05792a283a78d7feff1cc712230089ba6e8b770b49a5ec4df0ab5462cf323308e9bf1668828aeaa61230578d51c728faf91864a6d651611b851649e6a8a3656df79788d49c24624a0caea2ed6e84e3b5824c69109d39b3bb7)))))
(br 131
(chkN 9 5 [3, 3, 3, 6] 18 0x28f6a59e495daa3372d8bd519bbd4099d1ec68f37a5e956d3c8f5ea3afa1e52f2e233eaaeeb9ec23f94b8e258a2cd6b84b6b4b9e81f07dc34fd5497eb957f7146359687d6af531fafe446a509abedc08ef429a5e690e4879f592e23b41f1ba2185ea97271c79f576b0d6c6dc3dcd92560b1f40fa8fdca251f2ab97aa2a7ee7c97de348825c747af57d5132c79a28d491b9e51ac75153c337915fde6e18a2278815159a890778d14e8e18d8f2cda2639f425447d51cb9283db812283639f564bc5cd79613930918cbb2f251791f4ee2dcd0261ac84853cd36a76f4f51d30a88969b298cc54fb7a234a77ab6461190c02a2a788e9f8f3440486233509f2f85ba2c7849294fd5de8be047c80d12f40425466e2cb0f5b8df461bd66a8a5dbc97508aeb4461457553591588aeaabc6856c73085f93d54409440ad135c481e21a28c514628ac6c5ed115868a217eafee23059737dc22f48d10b8faa26a08a5a8ba8facb5b598c2fa1af676e964a6809fbacc959a5523fb511ad0e2d5104abf118d8241ff3b68acc2bfaa94a7a5efb83fbde1b2d0d29eb2479ec56cd29cd49600d6d448cf52f5d4612315a5aae19810d0db5353c8f3dacadbee7dcadc46f0ce7c36ded10452c237b37925e8a7a989119eac34429d109750cc565311cdc87c467b15835142bcd19a25454c112306fa84bbd6be1edc1ede91c245912c31a793cef7d417d84031a9d1d7dad)
(br 101
(br 75
(chkN 7 3 [3, 2, 3, 6] 13 0x21eac00f18729c10e61d248c41db7b007db4a0212edbd88edc7b0688866ebdb825eb92fb873f6662499ed8c2472c8c30a5926b86ecd7d8572989f0dcd7dbc5a58b225f77d88c29e4446a6498b4b3b088939acb01477dc4a0495df6db9851647f7db1f745c3b2e2958230d4581b15af39f8b42c97b4958e47989d3607b6718bf71b)
(br 71
(chkN 7 4 [3, 3, 3, 6] 14 0xcf0a7eab2237122db07d8ab7ed2db8b02055e1872315b60b714ead24405b79623bae2294ac65c50fa0d2205e1a9447241166fe48af341a052c2b00f9baaceab33ec9088a6e7ee2cc0ed8facb8a7615867e932ecb8a5172446c87077b60dd1c707db515f6c44db3bfb822f5ffbb7c364ff29aec82c202d201dd11a395f9)
(chkN 9 5 [3, 3, 4, 6] 17 0xae4bd1abbe9018ce698d6119bbaea163aad99bf7057f579a4baf47ae6a9f5925c0c4744a20f76e46e7e4b81e533efc4a20b7ee4bab3eecdafc7917c55c1fba1d1eaee239be6b908b3b938cb11e6a2c0f614b0776165beed7ba92cac6693b89c99607c6bd46e288dfb87d53591181e35d16567a05fd6e8d610149705872e2203fe0e616bd8e97ebe4cb81bfe691309ea588b3d792b00fcd3b7503b8bcd119c88f8078d07b0f91ed5c139b5bafa08beedcf31bd702fe4309e8b89df453027e1e0f975c444823f07c8f6cdec7d3ee02fadfcbee4dcae8fc113782c236f911b5185f447ae03bcb5e3bab9af793095baa50f4a614c5e23cd03c11dd828234b4109053e928bc0ff22985e7611e9d2f6d95e5c91f77d495114ccfc05b515fc8fa8b596d9c8fbe648872dc27cad6888384979e76fee8a771b888052b416ef911057f2222b107c9dd9f129f1125c0535f203c45e52c2b117dc32e2c4f2f3bf6381f24088d93c59b8d21b6dc894648176e6c113b9272ccb3324f9eb80195a8f909c962b33e299dc9083a62fef6608cddf67dd9b9cd021472ee584b655c519c0f1994ce5672449a72592b6cac7d1103d1a0fc2f05e490bd852cc707d108e4b24c7db0962f12f1dcc119c16e16d80e1c2c2f40ecc0bd1f0a6cafc88a96075a7abbd3d877cda59239f27639082ef4b0ce9607e39842c76612bf2040b1587716fa2e4974d911b0d)))
(br 97
(br 75
(chkN 7 5 [2, 3, 2, 5] 14 0x10e309dc25df01606760e85fb857fee44111dcd08beeea1dd8445241d0a4d517691802e6fbad417d6add4dc9b92eb57312e4449e7b49a11fe7c27f9a2d36d2428ec128a082d0a4af2223a2081914883b03fb883f7ab125111ed02ea22414943aed731b00e9467d841423f564a3a6d84b0fab4fdcfb88d5405cc2d00e16933f092b0f7fa8ec17ee22ed1b0d)
(br 67
(chkN 7 5 [3, 2, 4, 6] 14 0xaa2f5cf1e34b9af6ac4d557decc2680dcc287bd9ffb8efdf733e734d017ef2f9377deae5ebaa5136158f59966fbb9087731292660422a6d5851c74d3ab092ee64402fba481514d4828f86122e692ea392d1559f7bc4529d8e602acdcd240aac613975269cc7535220bd87eabef25295937514d887b4a6e6e4b911b)
(chkN 9 5 [2, 3, 4, 6] 15 0xbd822af68be335da0ff511883a432e3a8f8503a0fb31e5da5735d6aaba59b9da12f6bd55f81f17afba551822512fda2f88f9f1cc254b88297ed75d45ebe40ec1ab9a8770d8d4799bad46a5a89d9ba3e31e6e6ae7042bb48cf815c1e2e25dae6fbd1491f60795c2bf782c04a5e6ebd048de0d99041aadd9a06922f585ce2806fb9686a17d9a923a140803a565c92885883441207b1c092e23730240bc9daae1a8351df2c22d16a0b0447b3024155d269caceba1f0eb2eab80b0984e4b4198bfebf70472d75d102eac2b95bee12f4425dcf939684beae4bd1ed8a5a8d40f92bee4bb98d9102f9591f5aa08ec0a0ff8eb07bde07609580faa945e83e8c90740600ef56af344771257a1d836603c37a0ebd552b9944275cd44d648ee2d8a591bcaf892e7c0ef51584c25a2501491dfb807a505ba4e5256688a25a47c15262914d3ee1b5a8240b042c8b891b59b9825e5f73b0cfb9958c216fb8470b1b026d4abc256bd31ca213646f6be0d5eac38e662f45ed1b51abd5871fac75e957dcc119d80b7a136a4bc5220bd4b568b095567da39d58293a76a88cef5648c31ef5cc65dead428ed3b1d64fe401fd77ac2d35528bf24610789415845f053f8a4e0ff65ef48b48bd72c3e4618af2d3f74d75)))
(br 80
(chkN 9 4 [3, 3, 3, 6] 20 0x41418cd7dd7b07cbb53adb8cd823d2b02fbcb965a74013525c071a8316fc08cb4bbbed078ed223d08e685ba3f90efeb0dff199bba2b0e51f09f2d17667abb47a243cd9f5a0cb38d1e9a8a7124bab08bc92d6c1e668080f3d31e7422245f27411c23bf823bf550787a052c5ee38482f83d1f01e6a094bd8e4b5b0d1e41e1d905da0f46a5e5701a0fbd01e823dcd4a0370af455ef41abba52d91cdc66915e80d17d5ff8ae250633488355726bca5117d76601f4166ace6e1552f4f4a7a3afc81a08e3d99bfa8efc3907ac89598aa0f4126a5ede7c4ef1af47345bb44e12e2e0c8d41cd80383f213f6646a0d69a807a6d66834b94fade7d8447c11ed79820e68fcbe4611ad9af03d282f46a0cd4ab57fc5f096ab7997f011a85f0d9b850458fc23d6c90f88e11e82797f373ce5846745f0fb83a9fbca0a3e20b99a81aaba509d026a9b1a3d43d01f7c3e12bc96e341c9b547bc9aa703c96e62367564ec4625c8f9340496561e95e0726d501a9447cf5be8445788de9bfe09434dfaccae5e8502bc7f0788caf01df444f49a08e69f4370fa47cb6e23f501f011ab9f8f42f8c20f2f61f0d2f537230347af217b41ef77ef41e65a3fbde8b0a00f4bb980777d9b5443e0fe5280d7bc1f665984fc152fdea0efa4d8d75)
(br 77
(chkN 9 4 [3, 3, 3, 7] 17 0x9b91fe33459466c8bb339221c8682a6e7a6dc2be2cf60f020911513bf1194f26e12440f8f497a3f81db81f9601e676bc2f6d91e6c4305098339659ad286a1871c0f92f04114dd3f2311e6775b1c1e9633b1c08462086d1598234b0a31c283c9535cc0210e6c4bb2e0dd2eb80ac845cfb2c6a147b15e0f5912960ce964596b60889ba7f8ec7d2d29d81a01b84ae73f781ac7eb81ea3fc3e2507078c27b0d39d911a5c0cc369e145cd2c1e04510d73e128683d36a8f677ea73bc238bfc72d82465a5896acbc4dec84e398e176e288465e77c1552d8a7a24bc717c3d5071d2d54b61a0efeb6763896d7a517a249546ccbb0aaa2cb3ce5556c1fe403d5e15c31f7387c1e045eb9fedd2857232a88cf4f212c3fb711f5c75c5ff2b97af202617387c5ec3ec20f30c50d75)
(br 74
(chkN 9 5 [2, 3, 4, 6] 16 0xab9b5beaa3cdde5825ccdbb71918222c896e0771d12d82cdc38d2e6e00688f52e6d6fa0cd4594581dc744179f0468ba80e82dd5171a0cda14feba581f55d54f528aa1a3d35dd74113a6655a6d2c4da5b98e754239623fe6884ec6997d645f49d0cb4b2344d7337d5d775044a856280c2846868399ca7ea27526ab5d70f2cfc1c671ad713aea276aa6f1a3d0780f9626dae234ec14b7a06815ea86d3f1ae0df207c758a7ef48b6c56f34b33f2af8df457a9fb9fb2e88b3d72c916e89af345c647c068ae5303d2c06d907cebab8af19f99ba51e54fd2cfaa214233e82966ac25ce92bc9cd1f1ae7b25c46b7feb89d05ab25ab9542badfd46c827dea899a295f0d75c25535bee021df852b2add655c2bfae9e77ed7097acb70d11c9677c6e6581a993a554ec3ca627c0f8d2ef8dc060f3ac75bdb5ceb0d197d64f88e3701f904b4f80e084fbac07ea411b9374ec6e689)
(br 71
(chkN 7 4 [2, 2, 3, 6] 15 0x1ba5a6e06d10aeb3519b023374b2a137734b0a1f72eea01a033783a409785f415448d049b9f47d759d32d3a231b8a2068ab5cd0e64437010eb379d2d4a2079a0f20829f54403d2c0635731f544cc36f4c71ccaa8708babe81b47087b117d5118efa3b7a89bd583dcef6c93a6393a0fab888613b7d11b9a0fbd6917bd7046b8a20f3ea770bae12f745ff7de086a5)
(br 81
(chkN 9 5 [2, 3, 3, 6] 16 0x674b28b12c594b1722c2bbf4b8458bf53ee34b0187c4baca74a7f341e66a1f25cb24e3352e27e25fcf595f82ba5c540f5b81a9780f4ec3fc62451fb837f444597570977b4a3ae88292f908a2c8618f8dfd3f03f372b84e95e6e1457b2f452f09f70450e6ea212e5fb34cda3a459668352c05eca5bd84bc395890161c96ae3e8cd471512b3e6d416e05579d13e00cdfc87bf2d7157017379cd29c4e83c03ecb352e25859b894576ba4d409f2611f5a5854c4dc4c1825cf41a25a45f4b04e7a02c225e5c51f55f015e766e8373e7d4b1f4d43d5b12da5852bd853cd3eacc0c79b98127ba44b8413e6c8dc0d1cc220d4b4b8123d7b349139fdc51c23b7deae5903da408a69b8ae15f34fa5689ce45f11f04c38291baf517df0f9f50cc7a2b0cfc5745aba9f81f010d63417e03d6e6048f4b78705eeb63c0f85f734b29f84e9a8902399f4252dec66803ead75381e9623e57960352f39bef4fd280f5953f018a9d68759b9829cf9bd)
(chkN 9 4 [3, 4, 3, 6] 16 0x875b9faa5c4f86e56e68026b3a56f9146c9ae9bbae167df3b1a056dc20f74f99797e343df5a8d87cf54e8395bd76b8f502373cc06f2da1da8ab47a13fe4407eb9b7a3d488252b92e6f3a3d0ccc3371e808fa8bf4f99f12e6e37fad07a967b456d0f5236a4dece6de9189d17c6b8356707666b62cb9bc88c1e348d116e9b407d6f412c8817c8bae7d4b3b871cf3a417cdacd088233736b09eda8d4137b51ede8444e697adac3ea2af441e91bd288f62c15a4bd26ebd3d6eb0adc43f7a3dcd0f5b451cd6136faba94439c3e8fe220dfd4af1e895e810b5759d010be31f3dbac75339d164068f29f99e6de815dd5467708972cd5cab917dc1b888100f3ab72ae7d01cd131a0f04873bd1bab7012b9a80f6a017e744c3e8a5ebe99a4616c4af4a28a9ff16e1f079e844114b7d23e5ecdc11bd75510ea456e0eef546b453f9b822b3c7750eb3747d4459aa94ae0a2952cae7d6dc20044b4c3e0fbf77925e747d6d31c157a5bbae1eb824ead22cde856256c17e47c5bbaa8e10b52b7a12d71e444d497cb8759d17b3a6ad24b89d12372f446d475c20f8d0a3f72d92c8807ef4256ec22f54c469bb4b0d68f345b47d12c070fb481f50d))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup50 : ClosedState 218 (0x2000000000000000000000201000000000000000000000000000000, 0x2afffa00000000000000000000000000) :=
(br 101
(br 75
(chkN 9 5 [3, 3, 3, 7] 19 0x23a9c172c1638e536f160d6b13ffa2c44a64aa442239629f291eb2532c92d59642c14dd54adf08f6b2e2c28e2a516b229c96b1b046c389a72daacea41368f4c4442548466e213b80dbba08f40be9a44ca29351486a149036b60d43a6f4bd4adec43a91c21422f482a949316b2b094a60d8ff1a45e4a23c3736aee841b7584d4cd2690db6e533175e682aecf9ae91bf0da18b5211669486e73f0dd4e11ed530379afb7184d77439623823f3fbd69eb0972962936d6f05fab9974e14241afed0e0723d0f131c7f796658d8cb1bcb644bec89e590a6af2f6b1ae9c02f5fecd65634e5050742252d81ca44f63c216d1dfee2c310be14d62cd10929439a2915845e952cb4297f704e39f62fba5658ef641cf5b2d4c56967614d92110e53c4962b76fd8c794f176acc112c56fb410d094a78ac8af282df1fb8a44e561ad292ced8f988f2c8abc398f106887e27b5614f0f648414652df10d426cfd847a1dbe58444bd6f2c965618913912febcb5314e533bfcb71069c8a7cbfb00b1db3894d44fb3b998534b5904fb2cd06ea6048d35c6b95fc3f10d4655b658911e9757329942a888f4b0d1b93)
(br 131
(chkN 9 4 [3, 3, 4, 6] 20 0x6512a20aba3dac56a45eb89d91c8f027deabd6c883f85673d1df63b298a56e9e0695e3d43ab04b6b11b2a3c52ab1af1e0a8e2b12d24a2e373b1c0bee52b604e3cb67651145c74ebba1110e7c6ad548896f8824da1b964a94eb671f10215fe6a2f00d38a6ee015b2bfbcb0237a962b1672a5ec7395b15602118511f7b9673f62d9c9db3815be85512d92c4217aaf2b221125b2d9c219df8d59cc3c29c8ca629c902fd38ed094ea4fb21bee579618f3c54b7562c850f4860b5672ce2111a3a42dd5210fd8914cdc13d8b2c84efc76c1af5655c682b8ee2ffdf15108f592378d5911df597180f272bfd77077c4f179e594ee4af25fd8f7f56727602ff1ab65b59c412a736b4e59cf5865d9ab713987a10420f22e24b2928b90d3759ab2426e9091e23e303be5a7a22175b8b90223d57b70e23ca41d9575b8e3cab75c38521297950a627ac0791e3ab61596d0fb60883c2bd0a3c07b881291c56d0fa78512302e2534ff66621f3410a3f352c043a234eedb808779e10817a9aee7acb8ee87177a1511cfcb81ee7ea24fe0401dd218d121cf232f0e92c2ae2256e14d2c7555a8bec97ca697cf6e91aab8971ed0a853178569fdf24acf7fe7dc0ff10551e536b00a851ee30fc7814a72104a980c085342a442b2530d04f3b843ba24a78ef1db0cd97e446a92e23354a138da884335d4296ca5885fc3419d3f857d996fbad812b1b)
(br 145
(chkN 9 4 [2, 2, 3, 6] 16 0xaea61c23e84ade44388a90b6a6d2568e6389a4410fde5ef7c3a9c22361dc434e8796cafec2b03657b687811271b15a382961430e1afcbe9e8743cb6565be97d384d2b1106fcac746fec282bf15914bed77e52453a3cb64396d4e7dfb2bf339e7dcbdcea73ec4852932f739f647ee63df7790b7f1f2f2214c296e48d9509a45e4f3e608892a3e92c93b0fbf2a24a29e7b50f3471e4b242ba9c84370e3df429276d634a1fe5f721e00f94594c8429edc47cfebfc0151f242b70dbe5da459e9168437f4bf96c0b38c7c3fbdf9290b0c1924938c75f4bcd262c47d1e8471a1cd8705e11ff272c215fae852411f9768fa8409d854154b9197723d572f61ed25ea9a10a5088e2c7927fca8cfc59a54c4ff87e68ce09ff17c8c86ae19c8cb7bb8bb91fdf6914b)
(br 68
(chkN 9 6 [3, 3, 4, 6] 17 0x2361daf1bec78544863e694ab4596c2d98f3c1e12c9b21ce0f23f6496b0718ff97e37f4bed2450edb0a36062775923560b1504df297ccec036b60f22117d492489792ca52b0e255575ddef2211716219a77231a0a9dcfa5ad179828104a462f0bef327ee51251e8b71c7ee533ba35248845cfd4457494d011f9a53e8a697e4ab8f5d4f29a1a08fc8e277fba881c217ac5776126f900fbb88c88167a0a910d84d4cab9b43729811cf21edb43868ae03c8a5bee00ffb222a363681e2a0425f90975722a74479dd4912d4c4875a9b48c69d2c1db11149f34ae44395ca235c8bcc0595b5439afc81531058b22e211644adae68cd221ae446d4cb55123e23642b94c37710afe4e253bb88fbee027702bbec1cd08b6b9525ee854bbe68cd3ba9ac912b2ee5ddb4a204d7fb70eb8b343ed2e88bb955371593b86a9)
(br 61
(chkN 8 4 [3, 3, 3, 6] 13 0x1861c069949cf37253893ec3b59943d70b68238727f3594a1b7cda22891531083c249cfab9eb7f90348e14b3c8489c772582addf2e4f26b5914d2d29d8f3241d917508adf4d010ed08b6ab07b5685244295e49cac4a7d3c90ba90e135585e91ab2d9dce21436d949114af24e3ab900f212292c23ce1fcd1fb8792211cd29a58a6875b02ff12173b590e22f791697f71c7ec37e96b23eca839c463e2bb3f23e77216b10b746f23e97fa73cc6fc6a13bb95842d605ef20ff7b504bf2136d8cc35f9c717f164ef8f8962b67e51592129fa86a9)
(chkN 9 5 [2, 3, 3, 7] 17 0x1e5a41df925f9a484f795dd4f5388dd455eac038dfd84a2207bcde8ebd2d7fdb8790dbdfb4b1b6e7f29223e60fbbd0df242fbb5814c8dea584453bd1b012b440ed08874205241e0ec43f711e3e6216b1e50a48f42236e254484381fcd2821ca0b8701f4e07fb150f50d498724be8ee12d61464d5dc403e1c0855f1871523f709be4727a21023e9c885ea956f011e868f7a9b4914b1044929f64a77049d497ee92790903404463fc23e85cfede967604d3a9df89b5083524e79e871fbc38107aeadd1d5c4551a273b912bc23742abbf296fb8c735c4e2d6b2151098bdff71094c26e69aef58b4b2d911ce54d64bc792a4a0e796bfba9ed41ae9e846629acf382b165334d905223634a110a2d1aa7f31085593cd6c46f95945b34f542d6591f7b236e20b79bc83d4210e5e2d76a10a5ac91870dbe705aec0e04f674bf52eed20b87f2b21e7e61d65ced60d2e52cd7e7344b53085af882993857d92c7aa16b0872a094c56c8d8688f11fe6db5da5e2ef4977af94d2f2da58694b1bf35e68701054710bccaf590174cbc45843abeade5179ba52ccd12fcd0af3bb96fec4592f499ab2af117a429656c1c698b10735cf1e85188f6cbce9c3389fc95f8077df3f162efc9e77488b6667ded98f5be09cdfee91c6ca8639a26beb081a8dbb99a8ddd0de8497fdc7a3762c0b595a9))))))
(br 103
(br 131
(br 80
(chkN 8 4 [3, 3, 3, 6] 15 0x312bb2eb506908b20414422315a5fd25ac59352698e69e82b8f5cfdac55b58507a460709a4efe872d4026a3d3ae17b0d5c47a31cd3a858e26a0b1e86b1b9d2d0ab8b4b3456230509336cf5c97eeffaee1d48c77fbb91e1471c2b2b531fb867cd497590201846bbb138da8c53455e93135cd8d107a5241446119772135590b743d71ee11696406cd8d335772eea7239df5)
(chkN 9 5 [4, 4, 3, 6] 18 0xca711e80a2f9f634540395fe50be01c9f86e9b50a3e62fbde0421b4f11d5977fb1f59673db0a2372c5b8519f6b0159f028e25fbe88ccf96e07c6fc33558695c24eaacdadb3988d9da225eb715b75ac2167c6fd64082d6b4e96e15777ff8d429d3ee680890da57f0bf0a37e512ef9ba44217e26d4d43510853be7d06f491c05421b50acfd88434467dc23e8757d0d7ec1b84a8dc4b82afafb05c206e923425646c010579ce9189da26b288113a37a43d124b9f60ab2d2cf9acdc3d0ee7102cf87a14335ae7a75f7835d9f3b8296877cee6d0ef92e77cd0d6ef82818d19f0166e465359a22cd104f3ba882e69ac67d370559028e0f74414d4517bc266a89bdf7187cc56b22d021ef6c56d655893a0dd64145f13e67c0dfc6f996e0435ff6bbd9add7025dcb65f16e9d29b68ab0723c46a11b298e6ca1b17c65ab0d86e91651ea7a74b22f298dfe3546b5c1aec3b6cf9d4b20e22f619fa26b86b10343bb166b483db111e19d9bfa83bfa848293a1236fb0fb85c4245f01bd2a6e20ab21a2ac280aee3b91867f6ca6b215a8bd584aee23db5ca2ea02fcd3b9ac142b818d629a468c777f481bfa84bd8ac14513d01888ee0df458d908f1eaca11594fd4588562734337af49887ad262f73a29f953982ccbcbe4621035ab7b046f642b3962b2a0dc7501cb391472c67eb4e17fcb20628919bf73c3b7))
(br 149
(chkN 9 4 [2, 2, 4, 6] 15 0x368844933f3ff9e81ec9db91ce4b74884e2eb9e9c634db94c5a33ef38d10bcf88a89b511aefb884bc5b1c471b19f23898a28e1ba43d710965a3d67c4813d2f32a691ea34b3476e9a7dbcbee4b0268b7dbdecba59f3cc8715a8e905be58715d947033fb3e74e67edc55d9690ad67ecae112c0ae2351c3679da42df084aa6b7b9f4868247dc4c6a8b9eb406e96243aab31fa4b724579974b6e14d09669d9a7b2d675e44845e967cb224960e09db30896259413f9e95bc3fa8a3a42bb8bae2d38ab5d716887ad8d12a29bda9a5c47a12098d516dd3425aad2a2cfb2b129388b97929177773d510a2d261ce71ea2dcf7b097ee8bdb135272f089d5573befa40d7dc96b549c224a1591255bcd16c79160edb0aeb787f50a06b892de40fbee33fa424d2715a837cf9c4b691e7c436de0daabcc1afb9479c8bb7850492c33fc5f725bcf981be29d0b5a468ebd2f34722de645b4e3df654579ce2b82e2c295b1)
(br 161
(chkN 9 4 [3, 2, 3, 6] 15 0x8ba781eb9b5eac1af56e68e37cb2517df9c0617f99f2b76f16f3e62c9d73d2c96e90903df784d9f51df334cf8b4cd47d2f5513503dd219fd11ef7f82f6e5977cf28ec52c39a8d58f3766b956f7b3e17e4b84faad766ddbc58ac69a212692d0575a7a963cb1090497fb4965451fcd3422f4a131791e5cf6e6951470ab733bfea105cc448527d433f7311dbc580df525e8851ab7347b22cb68dbd9735dda52f086a1ead4445a83a4977a8f32796688b354469af99e6da79fbf8b3cfee33564f52d88b3444f34dd91a3d513dc5a697679d1156c4c7b24b1ce8c5967ef844b5dbd5f7125445d1092cfa92e3502fc1091d1cc4636dcd5605f567b15affff9c55d9439edb7d720856734223030ac0bf05ae2ff1ae063cd0ddc4ef3cde2f09a47ac22c9bf45b0ce8961a5dd3a139a1e95803732302608ea685)
(br 167
(chkN 8 4 [3, 2, 3, 6] 17 0x14de66be958f02a3b9bac16ca36c29178f3cc4ff27982d57b39d656c8b017e752fe532ed94c28d8db4582c28f5a5e656739e7cc2df4a14afec3dfa96a24ea7373c730979e3c3df9ed8cd5795952cbae006d364d424cb4d1cfc6b5ac528c42c92b512735d741ad74848e7b3ea0956a682be6b9ce6c4f4425b99f79b7406a9bcaca68846a53b51678c7373f98734d73c8fdb63452ca277c47621204b1dccc4c7d5f5017d089db8a28bdb0af3db6dcf1ecacb158df1d6e62b75e1ec857ed82ed297ffa917b71b4efb6eb7b212fa892ecc51ca3a52c473cc4babce6925acc3964afec59a2022ad905b2de456138f374252c0d738afecae1)
(chkN 9 5 [3, 3, 3, 7] 18 0x238f09158ab737d8abee15ab6465d145bee278097b877dd55cef27aa0b1c1aefac843e9f559471df4591d9f2c95fb7f30a366abc965ece63d9595117565585ea28e1ce2d45f704fdeae6b622d6d575457e633f9eac8d544530bd44f38b7b0462ce78e558cbc0927edb964743794d668944b4822a1e86e66a8a3a09cf9e68b3406374f5462d07b733516f792e66b3e5a1cf535ba2c9fe2b2ba4d42a7320db441d921087ae3d258263968951f50cbb38e2b4889712591d3d23fd8fbae3d092d01af235db91c79dd2b45340d33db710f56aae620912553082a643ea24cfb4875faa9a8aee8e73c44c7b9fa4561e890595c279b6c25f61b688f4cba08567a9ff28e1db807cf43d6b8a61a63f93ac8f3cd6db6fb77c7351dbfa825442993f3412051c09159e82d44ab14b0272791ed7c6c5473238aed83ac23d51aa03b1ae256fbb0fd823a51b6382bd295fd8e73989d351bb7dec118b0d8df54417b2bc65a1ded1fdef2bd547343a7fddf08c3cdcdee0a9f8188711d7fd2406447b15bee51abcf865e691a4f4de368438e3d75c5ba544d4553d156ac6a5a8222e8edb12c9291e870ae2c54e65de582b57ed9ce42bbd5c29610675ec8b3cc0e1df773845cf5459823d12a8a1cabc755c2230e62b65163a960d8376f25873c76b92e12a586c3445d50dbdb1f511f86e2c45bdb9827e358d12c11e958bbc59afea1e796f61eddf872508d77aa01b9caf0836c23be7a4a31d28d47b04c3d702f62d28fe8a5a685)))))
(br 99
(br 131
(chkN 9 4 [3, 5, 3, 6] 15 0x1ea47f5e2f58bd56c15d5b6ce5969602d58db2d852f40b99a8245e853e9a95b6a0569f5028e99ac5d425d583d4b121ceae6a2b4f4dbf5dd7083d0141b346e1ccd4cb0bd750973e7eb51b97b771d5b42f68cbeb803dcec80f298dc7d25e680a4bbd66ce9e896b25b05ed9b81bed03b1bed669a91f3b40f0dcdf884b55de89c065582a363af56e29a020162a62f0531b47ac8b51b7bc28533d0bc45c5f765ab17c1b32d2c241ea9b8d595c3b46d4ea6b201ea756e3d64bc071b65036a7a453b206d4c0f123aded88f6b2e2575b0f4623d73188116c889ddbac8e6c5ecbde208b8de80848de3e88f62adec718cdee9fa7f86c056b769c8ce5f03df3dac217b35e6836875673d2c018d851da3604d4298935c1bb2298dc0d9aced6807d5a8f12d)
(br 128
(chkN 9 3 [2, 2, 2, 5] 17 0x7a0f4bd4e071d85ad61cc366a1ccf41e071d82dab1eb5dbe511e8743d512983c1b6b2719ffc71682d3538a5274d29cc50407358c69c6c530a66a4eb7849d92fb4030b46a623d714a1073feb7d92ac1ee38e692cb4843a4d56a5af5311eb58078d9285a4b8b39f6c18e2762afb5f74a8b34a5f5c26c11e9b4b781ba24e831eb16dc1b18a3fe4b6713564c60f683993f9aed562762c46c474b7c6fe476dc39d135dd77a8f5049ef66e18f18534799e27b8edf073ab79b1f641cc1c6d4c9c314a76b9aae0c26b581c111bed3b52e2eb41ceac1c4bbb12b583aea64e94e67612d59ccac1df5cef9ae1c87153590e072b8b0abc7731ccac732208d5c3c3c531cede8ff0d657163993b8ede11340f62d2ef4244d2583712d4eeaa37a1d09ed075233b2590f8b15e1cb)
(chkN 9 4 [3, 4, 4, 7] 21 0x4ae655cbd88a2b61d78f7315e1a7067fdfd612f51a5afe5a6267dea77c8e1234f684c7f39830bb7a8de3fc3adca3e91a63fce44e128916a24d73fb71d6827d0d84d4c4794d089cb4b348d7d1fe0c5369cb394b144fb0e514b027cf6d382597f9df82e71ce968e25a6bdec7cc2d4192ab5446daadcc472bc230b98b545346ba6e2ad28dbcf68e612d275b947f000e2f6f663fc260d2ca20bfdcd0e7b79f53d43173b7d85dfe41b0c7f8c6dfb71cc29893e89ef4624ba28fe60e5969073d7e1ba0e3fc32fb47b16eb3b584e688838b392dd29618e2d51d296627d79ad88b4b12c6c09f1c1ecbceac29a0ce43d2b4b798534bab134c5dab624a85a478ac23d4c56258e2ad056fa0d285d93d594d97b409edf53b52ec8840986d4f4b0ac9671cf6542d0e6f6ed29891d7422dd3e612bb507647b2a7dfcc4a16d91525e3b13b3892c3ee18730cdc4ab6134ec84fa8725d59da09c77565a4b0b497372de902b2d4a4b097e0e4d4be6c46169eb9b7614b31096cfdcdd1ba221791872c3b1e4b559a5e6eb0989edb59532eca614f2d2defc23f494e1c65a9e3c25a9d58dc2553795b16c5bf3512a25ac3bf29e91892e74f38430e91a46cc674d30756593121f0855ca5969a50e62319d396110f616917dd6b245a3fc1a5807ab5931107a4c4e52cb66e1e897843a833ccb64b62fa03b1c663b1115bee1ad9e22731b073bb2a13176e6838ff47f4b156efc8442c7513db99849d4277f29ce62f95706372c91ea70e1eca91eb29b855564e04f579deb5b120f)))
(chkN 7 3 [3, 4, 3, 5] 10 0x1765e61db583bc70580f6b59fb075d34ef1c1380d0ab44de7dae1c22875eb495ac7f690e6b04d3a6d12c88a8945ce731287027ebb22a7663a8d39a40f2b7b4139dd8b5ad8d6a7166b43133f649ddf06bf33127473b47df99660a6827f30d8cd89da5))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup51 : ClosedState 218 (0x2000000000000000000000801000000000000000000000000000000, 0x22afffa00000000000000000000000000) :=
(br 101
(br 154
(chkN 9 5 [2, 5, 5, 7] 18 0x1f653f1e0de368f234a64b2118f979995829fbd5f3836e7a23cf3c372405aa4de67530df0f0566f2ac38e3581bf35ae19ba50f114f563d432b02c921d25cf4529e42ee87cc57099c69375a59d1fdae778ad42038433588096b0c6958779bdef99e48a453c23d14cb7ee15bccb343998f35212e71deceff3925791b7019cc7f6eb9e790b54b5b0853ab433cc38c40b383d3da986742e46b51f2614a6f03f298a6e56557ef831539a72ab069288f8858925606afafb2b8fe32becd4fa17d2634d600d3b9ca7b9c2307f59652ffc7f0e78da953b5e47ca75d3dc6fdce70b1975d739f76179210925f5c940a25e87ee920459e706f84969b523d84a6c2e882b2eaee2d4ee85242873d496e168815f7c79f75382fd852849fe9b6bc710b5e09d4dc7ee47f2b32bec2c76810042a1c743cb077cff95fc663e82fa5f8d51a1f9c78f75cbc31ab6e93c2eee94808925e720dccc3ecbf2c53d2fdbb1c483747e35091b53007742f8c4efe01350b65f35cee1ed691a1893cee0df1e136401019dd9fe27530d762ad5dc34ac534bc56298da3c338d9881b9dc09ac01a785804ac0ef2ffbfb94f0a40ab7741d568cd1d093b81c6817e36cb77e200d256fdf7cd3eed6f525f440e8be27975441b9dc0802f66b4b235b)
(br 149
(br 147
(chkN 7 3 [3, 2, 3, 6] 12 0x23f9250c7ca3c3efcdbe26c4f744a8e79432716f898262ec78292f9e3ec3badf16918b8b496d294e9e0ab3a9ec729eb615c798fd66627f0c3f6ba4ffe46619ad9e52e1e14cd7188cc262f47f252d097e4959c16898854e17b)
(chkN 9 5 [3, 3, 4, 7] 18 0x2b948c787e15d4807f6eba97fcb1e5dbeae36234a50cbd1f24a1f8ab3be8f652563f2c714ad7f2912b1f966f12b10ca27ed56c7acced081bfb3d817fd826fb47bbe0fb6f9093884af3be1751478a4365d27891967b2713c2fc629e2f1df85e52150ddbe4e7b1c634bb0fe782bf42b23659db94cdd7d31c7fdc0a6af88084c5e8fe5598b5cf602f5243578e2a44b2f90c9c1afc528abd5ae9cd3c255d296714bd9c4ef47f1bd840f6bfc38f7f13a3c52f68700f8bfe8f67149d8f72d086581d26b80396babb847f2cd72b479c25e1acbf26ea900a580f00f79e7b2f963343ae9e588f25acb1b32d2fe6bfdc6681055c974a624ef1df011e86ccb525ea9bceeb1e871ce333f1c7b5c626fb8e362fbd592f96ee3231ae6238cb634a6ee026a788bbda47fca407c9c40634f2d7dd087b9fe4b4f7e1e88ce13096cfe403f8d8f0961874216092e9c5288f4b5dc3b92894498574abcbe71856e388971abe01bfb2de2cb21ab92fee6be4b76b9df7a206c4b9d4c10cce87ab39e212eacf42eb456b3a1ca3ef1ef8772156cfc6c7b1006deabfb9b7516915d292c0b0efdd377b634dda24aa40794a8ab4c496fb99ad82712ca478baab511685316891732a5196f28f4b17855a547beeef1df660bc941ff587df24b187cbbdf73bf1d62fa798857cef47bee378f1e42817b3b2d2d8f1998f1b59e384b4a6732f9e017be7096cefbadc9))
(br 99
(chkN 8 3 [3, 3, 3, 6] 15 0xcf563d017916647856bdf71b1e736123bc694798e62545e0bfdf0f3eaa28f15b1df7c29605e9791c88b51fdce5e95bef562dfb3856a28efbd9bd9840f2eb485df295e8f0a08ebf8b42f35cbb9a0dd11571b6103ccd2d6d4a31d1d9411cd9958f127d1575d51ab14ce42347791d6065e9628a3d28bc2711c4f362b55a1ee30a08dc8ba87ef961af7a27037b7476931ee4c463c14a99667c4e3b47390ce8ff3252332c05ef6cb132500b9ed32cce4a47366694c8e979581ebdb9239283c2ad9cea9404d2677b09ed2671bb20ac545e07837645792f5e55b)
(br 89
(chkN 8 4 [3, 3, 4, 7] 15 0x458eea8d517921dc5e50855df6cfe4262b39fd6099d8f2ceca730f19dc486b797a44a6acab6e8884bcc078b5c5c855e7fab9575a3b47007c7fab3d0eaadab67870b288c7021440898587937ba95a3804a59c02c37cb90a69602fbd685614f5824a82c87ab0a71d2dc977058eb8e3a95a3801b375296742f675853e5fb19e6c2d44f60177bce76068575e85a8d6865426f1e886b4ad28058e08c08580227cee23750bba9e21b88e3427e38d5d64a6162b46d6804f2eb0594c0dc0e3a3b4965e44796892f145ecba09ab3692b91f7e6ab1592e50a28f178f78e0b251495a3a1cb)
(br 84
(chkN 9 4 [3, 3, 2, 7] 16 0x197640ec6aca8ad8cd8d2b19a3a2785817c26b75a3363564018d2b02788aeb409816685b386af2474bc5bb8d93893e23af5089799d0ac8b727c4bd7b579bb710f6a672ac02426b2f25e679b00886f5f71d0784b63bd96d96a78d721db9660f2517c9799b7a57e477bf84be349d6e713b8ade2a2b243d637a432d1e84b602f759af36b64253c2cf62628a1059288446ace2535b078426a3ed0892d92ca71c525391e8463a3fc95a43da11a25083ca62f833f451eeb2996c8ffc71b2b484f60aa1f22e83c2efda6f9a53dbb90d7f12352ee68a55a4acb0489e16fbd3ccb0589f5157f8a3967d85e6f90b54abd0b99d8e851e439f6165b0890d103a47ee08f6689fb5996c083ce23ec5e29c5e3b96676385dab2507817e69ae07ad9580112b6f225cd027ad89174efda2dd98f7fcb253c9c93fdcd99605a8b1e1c0f3cfd97a42f532e8d5887a76586d6ece5)
(br 79
(chkN 8 3 [2, 3, 3, 6] 12 0x33a99ea1799a5ba417b9087ca7239fb863e79e8812e772d277997ee848d098ccac1e33b8833e3f903f480f71723cfece50f098f344b72858e2033b80fa22300fa2e4158beca07a89c99817eb4ea97853ad66e9017caeb42791e5390470fd11b5b0b6fa4691cee14a146e91c685c87189290542057d9f6ba52127723446b7940d42e525849cd682f99ba4178d432fe45e9612e4d21b5ce5c0f9786d4bc3709a706df6ba8796f2d1cb)
(br 69
(chkN 9 4 [3, 2, 3, 8] 14 0x1695863e41bcacb402e6af4ad9c2117fae90b49b55b38e3e4ab09b3e90459c313bf103bb3f92dca1615795a588ce02e5f27b0985994cb9ae7c148e84d79ec31fce52da20491fb83c031129690c55b4f03ac5eaad4705a22c7486287339129cb563cd9c452f01d032b79e915a56cffbcdefd4eb3946c474bc2bca8fdefc24cd6c3b91c519b1a84e569196ee22d226f2d152238526b94249bd223b28eae805ab81beed35a3ac4827cd2b01617fdff19b4f7fe628de8774a1cb0ab17e92ac0dcbf4adf84cce330cf2ad803677965098584f4bcce73c8f168cf283ca2671465e67d208a1f9ad25b15deabdca15a5ff7cbdb99a317a9379613d360fa218e0fa25a03c512396ba05f4202f2eb4487522ab94ad884baa20883f35c465a1adfbb9)
(chkN 9 5 [3, 3, 3, 6] 15 0x5d11aeece03c1772e770abd00ace07ceeb60a6e7b39dc2dd5f70a5b4ba7686ebb9751e88ca17f34a6d7e97cda05b7b565eb685f6711c19c5e471dcd04f1d51f5067cd2d65bd7dc1fad02c66a11d4367756b2e07bbc216b9c7ea1d4ee5a036a6b75a108bc0f65bef9797803dd42cb618b1dd4750b3b99a523ab8cee4a65d7465dd44b9ada8431ab09d6b399603dc4261b65de5de38adb2ccbcbcbc4a2b0ad6c18a5cee1671ad67cba45ea176a894557796d2890b9ee328f6e690fbd486b4090788d472e0898de8f6cb42fb96c2dcd848b6cb2507eb65e1962f65daf6963a11180d6b8eabd15c9f8130f4226d748c2c75212d85d5b07eb59c368bbf6cbcbb442b88d9c0b4bc11ad9edc41f29d6894253383e1297cbe843fb919a721284cbf705ed7fad26c1fc0339cbbd68817b48ad080c5d69a294a21b47743a406ad15a06425607ffbbd8669a9ca132e8887ee0f389efc07cd84f7f89bcab7e26e884b90fe13c12e595a469ab8715a06d39ace165dc534456fb8bb5a211dc8e5d25f449b4ba442a221cd02dae21750da87eead732fda877de85d779199c07c1b9194eb4f565c67cb4bc0683ecb83d085d23d119cee4bd96f5ad0301b7a238ced74bc3732e750d3b966b4f503c97e599c94cb33a5a1d20ee06096f7480c69a336cfcad2125e670312f420b4db9351080c48e5a46f6a6582d640f089e42d64ea771595f046891847f73ac460aa189f0be7708fdcf223510bcd0946627eb60b166d44fccf975a08f87251983c2f7a88f11f0f19b4e5a1cbb7))))))))
(br 103
(br 145
(chkN 9 4 [3, 3, 3, 6] 19 0x2342113f0b8d4dd1367f47f1a4a11a2f1725cba44aba0dd17ca2f234acb6fb891a61c1409e90216690478917a483577aea104977eed6638931a0ae166ffbccea937701d4bc44aafe6d6ddefd0851deca650b3dfdc0be349217a115c38cbe37ee11e871dac0d42f7b35a17dc6b842466a27e160708c2ef82b235d36e939a6973849a42cf55b61871a59c11e1db6dcd2c3ba69cbf7108165d490a1dfdb65fbb34088dfb8d7f47fe746a12ce3b59e8dde231e6e6d1ed092ff3b71b653c72c898be36defcd4a723c1cdbcde50b5dde25a8dfbd50a6c6c15b247873db8232abbcea6d65a5ec39bdac8bc35cf623351bc166bfde9b439645f4e1d45f11a986ef5c69d46db24b01f90eedd12fb98aedc6dc5f026dc6ada870d126c3d090ae2f55911c63c69b4fa13731b72b8d112fc8c73423ce9c543e8be37e2a371f54c7d4bd95b68e1039f385ecb46c8da230db450e10202e13085f4266b2b1c84733694f0d16bed)
(br 149
(chkN 9 4 [2, 3, 3, 6] 17 0xbb8eb118a6f108c8f6514c5ffa6eef842ee9b80b1e2b6c7003691d1ea05375de218f2fc8c571dfb1e1793966b716fea156dcdff73f7af5e19246825c7634de07d245d09d911ee7ed7fe73eccc12eb97729b76352419d595c3f711ff1267e0967fabbd436c0e9fb813575d39f82f156dcc773596957e697bf0ed5e5377827cdadb67cb7bb81afaf3857f775d957703840765ff357abbd1a2ee76379dfff5c217a50092f6a105be176965a46ff50952c5ac45e6910b4acfabb436f6b1e7077d23b72e2d62b63b72e36d4de748e617f16e136ed3d70e68dedb38e00cc5b7db1094f0acfde88c4ba04fa3b18d175097714fae231a977057dcdd2bc685bddd95f74210abf6f842a67c15a5b731a23ac1f18d10ed0f6859c51fc69e2b676e38570ee4d2b490ae9384712b2d926c9ed296fc78d1edc467f71ee885661236eaee30baf8c6a885875abf0df4bb48d12388902bba13d)
(chkN 9 5 [4, 3, 4, 6] 18 0xf2b203b1c76d7e108f55e1716531cf4f517788f431cefcd564bc284287af10725846d7acb9c5975e3b980ec74bc21b785cfb46103e39cd88c46e89b6bbb480693c42f1e99cacd2ed1a4ac42145d1783ac7882f05f51cc1e83b1f480ec68e686bae9cc118ea76ee11e5fa10a7b64db909fdc23210ecd7731584c09e45dc748411aee3b1a140ab8bb11d8d2118aee6994c4e61d898126c21dbab09867ab1dfbf11890e1e4aedfadf67385f3784a70771a2087091811e398e1a218f1cd0f7ee785c40f69e48d5ae6908ae0afb826046d9cf104c082887ce17684695f2e23153a25a01dc84c0b850e316128beee4076c94c2a78a7876df112cde503b36db75b99e859a465f6dc6ed8d35c188e84c6a4e69ea0ae2e3b3498fac69ae13cf4083107fd55747e3b03f9ec3801a5e34318d75fd40ff70b31a770cbc6352459ed73158ed7ac68bf352994e609f1b8e12fb70f4cb67d41fbc94c79f516e3e97dc5979d236e8d01b2597a85f9e5dbb7eb006c99b9887b2259b79cac688076350e03c48da2c5f738a6ddaa7299e85ad836c8edbe394e4ef3bcfae10bc0bdcd8d131d44a25dd471d27085e1284c25611908e7ee04ff1d08eae604d211ce59f6dc14db2ad384c20e3173a211d8e39851081c2070e84f68c3b64a35dccf4621891ce688ae0afbbce10c2c6acf4b42c33edbb990fbce94d83ab4edb98c4dffda9bb2510eb48a3eac52848ed3d0b5b7b)))
(chkN 9 4 [3, 3, 3, 6] 18 0x3a85dc798ad928ba2e84e5eb403cb06bfbdbff639975b8b64d8505cb60ac41e18ad88a50b7a397da289381e32e4ba3978423b2b1d6c947b25c26703994c587b7ae1ae47d740417f03d964bda56bb424156a4a05e9612310a4acbebe102d5dac5a8509f2dfcb88806b712ccc16f8f5bb20bf13e13ed6cbebd106b4b17b5e37d660a07e1f511ff5a85007fbd6fb5f8cd6d9744fa31ecba207e126cc7615107d9811bded6175cc2c46daba58d1ea960c45e5b6b32bac079a9404315b1856e62d7445b16a17b584631a1996f441e5a76955ea55870dd175caaa31a02f9449f6c7d100f8713fb9ff6c7d5496b108de55ad109d886346b629206d450f95af1945e6b922b61f9c34e5f51dd5271747ad55aa100796b442a2b2631a655535c9e7c92f530d68ecc5b5282beaa4a507194945daf0972ae82e141ac9d2c93287d8bf2b8ca60632b582faf4205ff7d74432a542c782a4f3e5847851aff6c7a3472d21b11c6f818c44f11ef49c75b16d4a2508e96f44abaebe581cac6ed68267a81491a88e4749969228d6bb46a260780646ba6946a68ad693b9745d0a3a51145dfcfe072ffe24c6d5ca21dcb089dde8047686c5c8fad35c48eb8bbb4074068e6d3b877e7cad2d08f952c6b1003598082c6b12500c449a02937a3112311aae95ad8a3cf1748d5a334b433f695cb7f3989fb5c16b5cac168925420b6cd0e5b8d6204f66b62b358e7d6261ac0986b4c403b65dc0fec1dab6771096b173c0a0527d0fa8bceb40a6213a3a51ae6242e786b635abb941772ada88a713e56dfde585f1)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem packetGroup52 : ClosedState 218 (0x2000000000000000000000001000000000000000000000000000000, 0xa2afffa00000000000000000000000000) :=
(br 127
(br 101
(br 147
(chkN 8 4 [3, 3, 4, 5] 16 0x21c14178e7fbca9205a6f2acedb188cdc68f6616a6e378ca15cf1dbef84628fe8d6717076549c35f4b086e8d1a42b694c69cd2aa4c257806bee870984b524292c0fca7046103e29431171bd844b7143c5412f1cc4efa47de9dd4704bd39abb18fe10225cded858b30a529b5914c316bb1f04cef4b0a4b382ac476c743d1c1c6b98934042d9201e21758f80d5d63e842fe6f0bbba31f0a841a8d0bff3c05e7c910f5d25fb91a4277846109fb2527185f6e2878d2342c31cb5c585d78dbb897f840ee2842e8ae4bc691a859bbaa42e819c4748dbd038fbe3f847d857992eee6509ee8674b9336d610ae8ee87916fb49653ed1c1bc0c1fb4eda1e140dae9c5a729a4a6695d47f3cb)
(br 141
(chkN 9 4 [3, 4, 4, 5] 18 0x1e786ec362360adf366dc4dd387e624fe03ffb0d84c75b799bb767d22ed9d961b186ec679b0d8a34f961fa39e62a4fee46165fd86cfb04f36bba773c9679e58946c538e1fa1f9407ff60de1ff981c65fdb9e0fca8ce97b601f0a6c0af6f9bfd80b8448fba7f527df1e07e96d6375778d3bd6a0215c9fcdd0fceace6eb8d1c03e8b74a734675bfa11491ccf53e29f679b14da48f660619e9c1dcb03f65a9f299bca38a37288d434bf5eee88f0813e6fcc25e52ae4885a72b534a385ac39433f37b38a377ed186d44433776d54e5496a435c44b588edd216bf7a4d3b752096ce57727dc170a10a844fa13f66515c44288edb39c78f7e9b2bd982be39891f4b03ce177485d01b39efe356ae42d4bf8e3cf420fceb8438e15d3118575ac9c01eaeba2ec691f3bd86cc4b2ead4bb0a7db299cc4a86695cb485ad481fb4b6c2d5109722af9fcbb8416a584b0d98187055ca34d633a091ff8d19dd43f16fd9c53f98aa92349c036d9df66149699dac061c17a9745c84b6752b5197a262972081e728a1ca2d783f0165ff3d9f88221fcdcf6d39cb6889fc1f9adcf738538dcf4305be612f9fce4b7b57c267fd940610b3f63ec7cb81f5a8e798d3c6b0910d)
(br 135
(chkN 9 4 [2, 3, 3, 6] 17 0x1b31e9b0d9f61bcad3e6b21961c166d4e085cc39d9a46c13f98c7271221f286dc8e7e567fd83c151b055da2c5994954d82ed5d24a854ec65ecc6e5fa4b31db90739ef78e711c22e37a49e6b34e07757d8f94cb266c21656911f9a6d64ec3ceccec4479b99236f6028381e1743f4902644a96bce052504d742bf381e932fd21f777cf03dba218925ca7db9cb043ef893e814b46e95524a5d987cccf81ca723d2f4a4bc941448658bcbd482beeb5fd773bf1841fe589dd72939424dcafa5e4df1cee6dcaf989f637ec7d87e9792f627dc7ae8179b8f513969b014b497086336c2cb13e3e484a4e10e1127d9f4971e1093a93b6b1e70e05cb6396a2129a9fcd242087fe5acc2838a6b2760d92bcd8e3ccee0f3643beda42efdeea4863e0cbc461b7de59514eba12a4da974b70a09c28bb378f0fa14484febaa408edf5dfb3eca4edac39e9c275314e9f365829f3f9cd895ac0879c3ff33b7bdb)
(br 81
(chkN 8 4 [2, 4, 4, 6] 14 0x2112d445f4689c51abe11c867a27775a4a366cab9950f7de390ec7e738d8884eecc01f271c2f02fe798b1d2cb363d8e17909d8380d5bf291cf841b921fd5c7386fa8922f71bb588e5e6079da512c258bfd5cf5a8a2527987e4a1a53e3807fdf3ced63ce1ca597aa2c7b325927a8f3f56d53804a117b9fd4aa34c61c0979d98046d4b4dac81f8e0e6ccaac81fce76f60099ccbb74076ca2e403941d408eb84289a96d79cb3006ccc795d6a4bce52760af2f6bd842dfccf972933ca7db03c72101ea3957479ae97a8f84aae45cd9af0bca85d55e5f3e91f08ff692b68509be5d2c12140c9cb)
(br 69
(chkN 8 4 [3, 3, 3, 5] 16 0x4d1798b1c04ea7d375d670bf1dacc70f571c752a20fcef616b6bc36088ec5ec77b42051f4c2ed0a13b0974fb8f6b18f3ef9bd98e2a07b39225e9a97e9b12f6b16e13e6fcd4467d85ed7edd7463a90979a8bd8e441acbe6389d1f75c17a95d14acced08544bc6fdd8278e0fc2f0a3ed9c9cb007fcf5d26e1d2f1be03ff35bc6ee50d9cf79cdc3ebd24efa27d176c792ca30c942146997a1c6bd8b1d96eb9225f8e8477660f)
(br 63
(chkN 7 5 [3, 4, 3, 5] 13 0xf50d8c276c74225b5e55e4a51cece37b084bf563a6d6648e7f563a131cedec239352f038ec97ce2588896d7ae8bb91f561a235faf5765ba58072331f442fcbb73b1c5f0b272cc7d8e3af8f44bb6528a4b1dc851e78ef9d270995af63f5ce723b1c92da2f79d0e92d7eea8d9a118f662761658e59724eb9083f035270d117cb361639dc55e8b884b92dbd60f)
(br 57
(chkN 7 4 [2, 3, 2, 7] 12 0x6197ade0ce1b0e4daee3811b312f1e5e7782b662213e743bd81fb1f7a8c24b0d11e74a11b1c13b1e6e157eb8bf088bc725cdb585dab99fa5077b5cdcc7d2acc6c79fa8de28a3e2f075dac459a5e3bdc9248615d2585c5ec7396b39cd63cf29de17c3817d5d2d289566361473fe1aebb08ce72dd6149b312d4bda1)
(br 99
(chkN 8 3 [3, 2, 3, 6] 13 0x1081ca929842f33edb1c1170f07d99cf58398731fac1ec794c0f3639cef7983c72c7c722f37f839678e3601fb9d9ffd463d9d8d119dce16b9d89df1fc2a2587e5137826c89588bc30f9b91df37cf1a7cc0f0852ecf1dec169ec5e05e5a3d7ce6e07938c7f3cc7cde3d52c242e33e145f846d63c79e3f1ca736d62e8ba4bbb0112c149796f76b7e881bc7b2cffc0792c02d7f65510a0525518b12a892eef9c176dfd2c75c2a1026962f9efc14cf89f1eebc71f446d7f02b9d4c29dd82ba5e3bbf08bae2dc456bda63c08be3e976bad7f39d2a18fe3589bf9b4849975d4b12d28968e0becd0e9742846133e8298f1b2a2fcb)
(chkN 9 4 [3, 4, 3, 6] 15 0xd22a69078b40948a52805ec5312f4928edf5269eaed67017fb749c81cb02fe90799733f2503d9794880781311df8b49a9799dea57870b307e5e778ce2705e03b339cb8084b6bdcfeb84258bc67876b008e42d0fc5f18e04ee15eb0780f8e76dc26b03c4bb096a50d26c570576b3bf0efaf07e0f250bd84fb47fdb7119972b9975bdafe2232e4795d9a3edadb7c61fe382ba594c0780c2604c79d73b94f0ebf2d748b6515052885ed6712ea892ee80f026381cf3655dd9beae26d0e395af740734faa1fdba904a13ce0f0bdc4650794e3847949525a8b9c97d5c98eca39fed36e936cf3ca69e3358d79bb71cf6a223b0212d6bce1aae9acfb6d82729af745af381eb873e3a5e4bf2e90c7bb51d26bdba91742495ce5834e58bc070b97197b7f07863fa4e425e9a3ce03de78e34a59a4a8bd9c050381f9701ece2e8ede7ba694bdc87f1ef9d8883bd7f63a8b5e0f01ee747f6bc2f02f0df57b03661eff96ba1dc04a4656df2c46ba871789a0481293b7af38f37d84c4807e5292511f3976d40786dc4e5038bdc6bb855e883ca294f31781f9c370a1)))))))))
(br 103
(chkN 9 5 [5, 4, 3, 6] 17 0x1965d038f517d47080ba5f52e8a34fdb943d5752b8a1c4807ed2a8bb078b2d80fd62b4a7b5108d077a8442f178453a55d1760fdaa397642eb089a89c547ec7ddc72d46c8fb85b2c49513a03b20cf05dad365852834ddd9e2c21396762b5340e0b18e0622fdffd9bc13516582d85f64a8e3af95ec2355ed2210726a778877a238d504da35ab7da4914497deebfddea3aff751420af870bf992bef547d9537fcaf0d921f25fe1268ae768588587ae4dd96ed25f52b584b44b58db098263a4f682fa21ea270b1c564ad6047c7d3dab604dda978d726edd5afba22ee8b0d909cb0cb8d48d1410b4b19505f7f3694d9c5e65403872770567ee4b4a0fbfaf9a57b11ad3c416b62351cadf37dc540bc24b256b105a49f1692ac876a58b577d2b6696ba2c473ddb1c82c25641a728bb42f5421c2d255ed33815c681c13b3897643f3d4708de3cf2b108206c5866c31822b66fdea3da4b0b1546ffa57ab3fa3f1a9f6bb88d25ea2ea38451bb4b29d364b5dbed57b442ed710efc2ed8277961b707cc963ef1a2ffa0b88d4e38f96398abf66ffe109692585897f84b4557992d1694d2f7b085f68391a469b53b771282d08440d117ae139ac8488d37fdeae60bcb8212fcbc344c25a3085a89472c0bfb63f6bd88d1d00eb48e2bd0884c68897eaa97f8d1d7b24b920071a57770af8d53f75c8d75def53f97ef542a3847dc93d7c22ba8934b411a111adbc91f78d0bd0e10aa491bc55a5a0e311091f092d442c568589386af6b585)
(br 97
(br 149
(chkN 9 5 [3, 3, 4, 6] 16 0x362300c8e0871d76cc39f724d124c680efba8e382cc35a08c9cc2d3765336819b6f795e1a8382dd5ffee47b2d91746a0726847843fa106a13651784dbb03e385d53e4ecd590b15a3985649203024d00c2fe355d32d686a0d7ccde84059384d1c742826d6e90d426031c60fb2235d0235dfbb1c8e0b1585fb174ca1303d1ca2268d40f09b7574dd1dc742eeede865ad3b80a4977b6c8d29203657a1766d06062c8191d7a3a156cfb2ea48271b7da10bb240f268fb93a6cad331b0ba4607b68c3c7f7645d175242f2dd91649dcf9b474275901a101e8e152851734d18e429a0b7dc1e21c1eb3f6ad2b44287cbaaf02f5a5d0bca176886ece93a1007642f89c0fd68d95a07ac9442908b7eb40f71fd877fdcf876b45cdff13eb62624c70d5e6560b1ae16ff9a385b1e1cf37dc162a3be3c1bfee5a83f85b1ceb91cac28215dd20a052bfb2b4ad0515a381eeb19ad84256ad7dd2b1)
(br 140
(chkN 9 4 [2, 2, 3, 6] 16 0x11b0e7dd88fb9382742769207459f71b0a10852ea345dfb8bb57ec1690e92caea6e4d1cff7db442af479cef2aff72af68873b4dbaf1c42af8357aa17dca2bbba0bedd82241d1ddbad2308be67d2fd0609dd692d0c70934ba92090551ad41cbe4be0ab2d2335b9840661018503c49350be4ee5d201bee3bb7417eb50448fb81a9f85ec49c07c4212b35455ad41b5085881c0f7682acc6f3e0169cc4a7b6aa134c7ee93a47dd882b0e56d4a5e801e74201e84979f27f0a619b839a10a4a77007e385695d04a874fd80b4e1765e8566887706a2f2563a156a08bab243444e580b94ba2cc0c6557fd8a84f9b6db10c4628fc38c48ad443e5719888d05741e2503c5bcae0fdf7555d73b08471b32e103e1e9c622efdd761cb12ede828395aa26251110241315ded0b)
(br 146
(chkN 7 3 [3, 3, 3, 5] 13 0x84c6cd445553f099ce89cf05f7120e81efb873c5c0f5db20a2ea482f6813d2760e8aaba220f051232c6b15b00a845c1703e88fbb3da00fa2844e580523856a03d64c24682ba05f2b2cbbda1588bb41cf49dc4b10b)
(chkN 9 4 [3, 2, 4, 6] 18 0x1b918d584b304bc09744e5aa2cc5b2a8dd89564246c5989eb0375d174745b96f96e3af786fa44f1de2211020187175cc4833f7ad9734d5b07803590db2cb222bd0e9dfbb0782b42eedb62e07e11760f4d1950f165872eec164786c1fda1447059ce0f029642cd20f1b11b94e639d5a32a38eac8503c5d6d882596196abaecd0e0f0168e879da07dd88fb614018d8c366ec8b05db4a238820788c266ee55db2ed3486df7e4d13c0c5d8191c74280107a0ae888042ab448030a4146e562b74e0972f4bacc4c2e345976666d89b20b373421bcb016e6560585d731313c8f15dd88397b6147346a48034d3149b22cc9691cc0cc7db0ab60e074ef813132e289690e95e989119d544215fc76a99c6ba4c4514fe057443845d31b52cc691d00aa8912e1cabb870a3968bd25be0600cbb545d67bb00f61aa03dd0272c36eb472df23ed8a7550b617dc2ef9ebb9656ade5b25e895cfca9b9945785b6076b5840c42da01fa40bc2cb7617ec2bf8d56c470180692ba3396f96eb600f1c38baa23bfd9252e928806cb8b6e6771479eabac415d738589079647d92d90982d2131743bdb4e1d4474af52429c91072575b61214414d09bd6c838490a4a0f7d84ac91a050b25cb840308d03c70781da5640782b480793e17cab623872441ed20eedb642d8cd8e757845d9aea1f1dda2374883d6244726d06ad036515a063a1404fb58ee676d51cc77eb04e5b2b6213100d84284955b645eed92cb481e72aada942b7386a8d25425507807fdab617d9cb3b))))
(chkN 9 6 [4, 3, 4, 6] 16 0x1eff367c25b105a97dac22e05a97a76e03a08b296072d615d053f3621725a38c4174b591e636ba24b22590e6f2d18e12c838baf3822992c4cd8aaf34592d362bc200d74c40db10d17584c5b4b41a92d8a3f61038962446084bbb1e64e36abda147b4d9a424bb547ad53bf17cb3eb188c7dec1caf17fc47080162f647f3da8a58d45113660a312ea5823ee234fc87c5711a218a543c18d024eb62c3445ae92ea505cbac26a30b1518d04acf622df8ebb04b4aa1b654d847bbc2ccde0f1c1fbd44da3d95d633629626d8fe91bd7ac263892ded7b14a3104d1616909cc50c5d69bd0c66e2ecc9b0d857555d86ce75507ec78ffb39eac7318221f376a17b41e095388225a4536db126eca58d2c7654b0c52ca89767b418f1317b24719809cd86f1e96ba41887c2fbac5a268a34598312c5f758f617d1aebf50cf9b91c240ec7b41e05097825d1a86791d8968eb62cfe0ffb41e956c2b40d740ac406ecae8e81564d456ae98a581b75d883f55f482f05eba4b02717befd70df5557f51afc67eb8cd899fa1f2d2c8b4964dabd6e89d7798374adf6cc3b487db2942ed9693495a59d70f3cbd71763c87072507b97fd7514b121afd701bd7b23ae5657aed2c0ebe90b6e4b073de07470b84aa12c482e1250af13255b05a378fda557bc5706fb49584af07b58018969f5027d70d80c25740947210fa230a0e46910883c0aa207b4f3e10c7d6e1296b7ccba3fe145aa596a5d5be145be14496e0f044da27d2eb84a516a170f6811c3fb08ebe117d14b067a507a88274b84442e83d87b42c1cb))))
(br 149
(chkN 9 5 [3, 3, 3, 6] 19 0x78f9dea269fba3476d68ae8d73823f5bdb545d1e9cd08bc73faa48fb21492b8bdafe0acaf1a06df7428d007772b44975f7691750d549f339c651dfb96ad25d0eb0d0835e72b0a3983bcec6e4801d6b48771bebf70063a7aa1ab6442b34789ea1eb8a10967b2416635cfd4bac3fb817a887343f7f5e70ba42adf51eb6789a4f546a8388d39e8ab58634b0f9d0fa8ad9c7aa4a8f39da42a2362d50a5e5d49fb8c7cef427610f384974144249d239e2c2f69dfeb7fb3572c01bad8b9c667df0c46f107f73a8b0c731df5e90ba3a4d0ec46becdd77dac336e7a26ebffb4b0e8d95b1de15ca639cafafe07cef00db3ef7175e37ee1afe764be716aefffce2b84bf86c7feb9663587f7420680de749fb9f77353d11e6c4bab20a1eb482814ed972449d7f01b6637ee3486b2e8813e27a47dfbff64fb8ed96150d509b1a4b0f477b215e4615f1b770a3aeef6bfa35095e1)
(br 152
(chkN 9 5 [3, 3, 3, 5] 18 0x35b01795e6bee8b620acec0af1fd31a6702f2b735d3ee3b9201a4916e6629a06d62e7f71a60a480e2f882e95e96dd24f4ab2a8c52555cf3596bb249cc07aa6317da3ee77e90b3166a122ea6c905ee63de67d22cc98224e9cb313d7a8494112b24159697a93f340966c9bb0cbd3262fb52c4b552d8468eb100ec873625d25c11efdcfb096559bb007d304fbb15518b4f6c5f984dc1dcd2455ed0cd476ba5e91b7737591c96c6895438e9f30e60ee3b3f72a85759694b7a8fbd2b3e7760352c7decb9a4d1188cf399b7aaa36482fba5c5e119ccb25fdcef6bc165b5386de63ef64ec6b99ca61045efbcbd86c95e18465d312c98cbe33588745d31e2a255ac94cbbda38b1411b7065f20e5b68187325f68419dc109aec908f1aad41ad4039213f2f8900c01cbeba1d3b44e52d70c59824eadc03ed0e6affce97447370905d931a2bea82c746ba341aa292db843b5386e66a5fb992fc4f8f41dc2ba08dce6e20ec8efffbfed6ddb85)
(br 155
(chkN 9 4 [2, 3, 3, 7] 18 0x1f7530e68fbb06ffa1c2cd76984098dc67f5e0c5e90c742f60690b098a76088c8201f6f48de3556c59161377e6349cd96855a39aed16755b490f7dcccf8ee708863c6d5818f5f7cb6e65d3b4bb2734670c7cdcdb7690cecfd749bc9fb846a481a384524e7da5759eec39cbc6bfd6a7355684c5bf2f53d9f1706c98e15fb6fb82c6d81b4c6873ed2593648472b978357333c76c915c680353248ae34e7b71fe08c717caf817d2fd4c17f1e0b823df7b11c69046ff86ddc75e5f80dd46dabfbdfa74bbd3cfb5abb4ed79f3f47a10f397d0a7516233aa37d7088d43f64a7e12ac8f10edc136dec2bf4dfb5771ce0c583803fed83654e097fbc17b157054c73f6b0c586ac256ce0ae3442550322e4f68538243872c2842e67a97419a3d88dbf30dd9fb867bcc9c2647807f67dc4dec8b39fe078ec791e2b14d9e29e57f7b6141581a49cf3439ae84b4956c87d8947f3bb0e7dbd273185080c29a56a36e0c939d98be22c959c496b297fdc21b2c37629fa45359db8bc3)
(br 158
(chkN 7 4 [2, 2, 3, 6] 12 0x63c5867b06806461174fd3646711ac944cf97749ec73b3c5a5813d2116c54fc4ad7123f31097ffcaf9748b558185bfa1bb5177fe112c9f66a8d3c4bb697dec92dba723638e56934d90ab07b2a732a3c21d317548d551b0a32b161817e243855433407b6c3564680d851d56c8fbe11052fd22f554b2b)
(br 128
(chkN 9 5 [3, 3, 3, 7] 19 0x7367e71cc978e6de9c4bca22d948f11e6713ceb1c1aa3d5ee60e11ed296096afab730a7a3d2df771ca39a38e6cf7620bb79d445b84197f3d91e68f8b4b7dcc201fa3f9d25ccb2a7fdd160e597dd9c6945a5e58edc2a70a72f03a2c0d8f897d945abe2aec8e9642f246107a21069d758509e6072e98fdf1f6c29e2c2fd4f86ea7b69854cb755bdfc30e3f3f57fc53e3d5a5f94c0c18abdc7568f0e74e61c325dd8d2c21ffd9fe5594c0f6d1cac65116173a4b32cbedb730ca0ee61f8838e4b9786173695383f381782208be12b7b0a68f0af47d584c73d39394e53a74464e13158075d47e500ff7159968a4cbc0313c264796a735df1873e76bc9d251cd2ed2598841f9d915897a3a98185bffbfd392c39a1b53dfe5e2ec6adc07fc4a621a727db1b1455707307b26705e240756aeb5c1ce36d54e1083ae8258822e697ebda4bd1ff0bf8f7f731096e6d2535dd5fc517d04fe72f9884c7b67a3c49c7314dc200f644653ed1370e5849c2dbb4bd4d39696211d23823c217bd9ed5)
(chkN 9 5 [3, 3, 3, 5] 19 0x5f9a2e61a2110bdce71ce88e31e8b9ead17b67b097d5edad83847e398e178c68eda2c8b7ba7186ac10fae12ec583499f77dafa356a789e1dff50bdd83803d1ab199cd1ea8ba8b61b085ddbbb035619760aef351cac08b9d5882a6188e7da8ea76193f340cd751eec6c2ee2f098fdc695d1f72dd5aba2caea6c90bab38e09f9abb12e60e7e6ecd268be9126caebd42d50e92e844bb6421d396f5db8d376cd2ea39e8216b9376e47a259211651e69dbfb84357591e8d367ee2a848dfd482fb763992edbb4d114eda5d398c783a62f08bbb210b9e6bee34d97a9e815d06edf7b3842ec10173582c3a62c7420a98907bdbd9a206e5d4236e27b9d9f50d35764f623167d54c41b2bb9a2e9cc0f64a0edccf9774c5f68dbbd73483f70e7062cc2d3458872d2a61a76f9e2c0f5ae6707c4fd84af0d2c01dcee70554b631d0ab4cb54b62453a1d225855dcd3ff0871eda725e9a22eb4871b3b6d24b55e1fb944a2fb80f6cf52728f58e6aa39d17dcb764c2145cc9ef6239d1460bee515b530e71a1755af597fdf8b1073e1dbfbe18a74b0bb86a91c42b23b847bbff7f29c9c73eb120ef4e0d93baf48db1bc3bb035838439c1ed00d057435feb6d81dcf6e3d45c3d45cbae2e6fbc112c84426a37edf495422337b75856d507db1cd6d89f7c38bf3)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem main_closed : ClosedState 218 (rootR, rootB) :=
(br 107
(br 121
(br 90
packetGroup0
(br 86
packetGroup1
(br 92
packetGroup2
(br 88
packetGroup3
(br 82
packetGroup4
(br 78
packetGroup5
(br 74
packetGroup6
packetGroup7)))))))
(br 137
(br 136
packetGroup8
(br 139
packetGroup9
(br 145
packetGroup10
(br 148
packetGroup11
(br 151
packetGroup12
(br 130
packetGroup13
packetGroup14))))))
(br 139
(br 135
packetGroup15
(br 141
packetGroup16
packetGroup17))
(br 135
(br 145
packetGroup18
packetGroup19)
(br 141
(br 136
packetGroup20
(br 123
packetGroup21
packetGroup22))
(br 143
packetGroup23
(br 145
packetGroup24
(br 149
packetGroup25
(br 153
packetGroup26
packetGroup27)))))))))
(br 105
(br 121
(br 125
packetGroup28
(br 143
packetGroup29
packetGroup30))
(br 137
(br 131
packetGroup31
(br 139
packetGroup32
packetGroup33))
(br 139
packetGroup34
(br 141
packetGroup35
(br 143
packetGroup36
(br 145
packetGroup37
(br 147
packetGroup38
(br 151
packetGroup39
(br 155
packetGroup40
packetGroup41)))))))))
(br 121
(br 125
packetGroup42
(br 131
packetGroup43
packetGroup44))
(br 123
(br 101
packetGroup45
packetGroup46)
(br 125
(br 95
packetGroup47
(br 83
packetGroup48
packetGroup49))
(br 129
packetGroup50
(br 131
packetGroup51
packetGroup52)))))))

end GreenEndpoint120

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1.H2 :=
  GreenEndpoint120.closed_to_H2 GreenEndpoint120.main_closed
