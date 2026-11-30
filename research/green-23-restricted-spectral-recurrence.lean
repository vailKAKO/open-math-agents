import Mathlib

/-!
# Restricted cases of spectral recurrence for Green 23

The source-shaped statements are at the end of this file in
`Green23Research`. In particular, `recurrence_progression_twists` applies
when almost every character agrees with an Archimedean phase on some
progression 1 modulo M. The modulus and phase may vary with the character.
`recurrence_mixed_off_trivial` applies to countably supported,
Archimedean and Rajchman components away from the trivial atom.
The unrestricted recurrence `H2` is recorded as a proposition.
-/


/-!
# Pythagorean pairs in Green's problem 23

The source is FormalConjectures/GreensOpenProblems/23.lean at 9097e2f90e66.
Frantzikinakis, Klurman and Moreira, *Partition regularity of Pythagorean pairs*,
arXiv:2309.10636v5, §2.1 and Theorem 2.2(i), give the correspondence and
recurrence. The local results below concern simultaneous recurrence for
finitely many unitary completely multiplicative functions.

The proof of the finite progression bound uses David Wärn's Hales–Jewett
theorem in Mathlib. The induction following that bound is the elementary
colour-elimination proof of Brauer's theorem, with twice the common
difference required in the same class.
-/

namespace Green23Research

open Finset
open scoped BigOperators

/-- Exact statement of the parent, retained as a proposition for reference. -/
def Target : Prop :=
  ∀ (k : ℕ) (c : ℕ → Fin k),
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ c x = c y ∧ IsSquare (x^2 + y^2)

/-- Both the common difference and the last term have a uniform finite bound. -/
private theorem progression_bound (κ : Type*) [Finite κ] (L : ℕ) :
    ∃ W : ℕ, ∀ C : ℕ → κ, ∃ a d : ℕ, ∃ u : κ,
      0 < a ∧ 0 < d ∧ d ≤ W ∧ a + L * d ≤ W ∧
      ∀ i ≤ L, C (a + i * d) = u := by
  classical
  obtain ⟨ι, inst, lines⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin (L + 1)) κ
  let W := 1 + Fintype.card ι * (L + 1)
  refine ⟨W, fun C => ?_⟩
  let value (w : ι → Fin (L + 1)) := 1 + ∑ i, (w i).val
  obtain ⟨l, u, same⟩ := lines (fun w => C (value w))
  let X := univ.filter fun i => l.idxFun i = none
  let d := X.card
  let a := 1 + ∑ i, ((l.idxFun i).map Fin.val).getD 0
  have expand (j : Fin (L + 1)) : value (l j) = a + j.val * d := by
    have term (i : ι) :
        (l j i).val = ((l.idxFun i).map Fin.val).getD 0 +
          if l.idxFun i = none then j.val else 0 := by
      rw [Combinatorics.Line.coe_apply]
      cases hi : l.idxFun i <;> simp
    simp only [value, term, sum_add_distrib, a, d, X]
    rw [Finset.sum_ite]
    simp [mul_comm, Nat.add_assoc]
  have hd : 0 < d := Finset.card_pos.mpr
    ⟨l.proper.choose, Finset.mem_filter.mpr ⟨mem_univ _, l.proper.choose_spec⟩⟩
  have hcard : d ≤ Fintype.card ι := X.card_le_univ
  have hdW : d ≤ W := by
    have h := Nat.mul_le_mul_left (Fintype.card ι) (show 1 ≤ L + 1 by omega)
    dsimp [W]
    simp only [Nat.mul_one] at h
    omega
  have hvalue (w : ι → Fin (L + 1)) : value w ≤ W := by
    apply Nat.add_le_add_left
    simpa using (sum_le_sum (s := (univ : Finset ι))
      (g := fun _ => L + 1) fun i _ => (w i).isLt.le)
  refine ⟨a, d, u, by dsimp [a]; omega, hd, hdW, ?_, ?_⟩
  · simpa only [expand] using hvalue (l ⟨L, by omega⟩)
  · intro i hi
    simpa only [expand] using same ⟨i, by omega⟩

private def Pattern {κ : Type*} (C : ℕ → κ) (L a d : ℕ) : Prop :=
  0 < a ∧ 0 < d ∧ ∀ i ≤ L, C (a + i * d) = C (2 * d)

/-- A bounded Brauer configuration using at most `k` colours in the interval. -/
private theorem brauer_bound (κ : Type*) [Finite κ] (L k : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset κ) (C : ℕ → κ), S.card ≤ k →
      (∀ x, 0 < x → x ≤ N → C x ∈ S) →
      ∃ a d, Pattern C L a d ∧ a + L * d ≤ N ∧ 2 * d ≤ N := by
  classical
  induction k with
  | zero =>
    refine ⟨1, fun S C hS hC => ?_⟩
    have hs : S = ∅ := card_eq_zero.mp (by omega)
    simpa [hs] using hC 1 (by decide) (by decide)
  | succ k ih =>
    obtain ⟨B, small⟩ := ih
    obtain ⟨W, prog⟩ := progression_bound κ (L * B)
    let N := W + 2 * W * B
    refine ⟨N, fun S C hS hC => ?_⟩
    obtain ⟨a, t, u, ha, ht, htW, haW, same⟩ := prog C
    have hW : W ≤ N := Nat.le_add_right _ _
    have hau : C a = u := by simpa using same 0 (Nat.zero_le _)
    have hu : u ∈ S := hau ▸ hC a ha (by omega)
    have scaledBound (i : ℕ) (hi : i ≤ B) : 2 * t * i ≤ N := by
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 htW) hi).trans (Nat.le_add_left _ _)
    by_cases hit : ∃ j, 0 < j ∧ j ≤ B ∧ C (2 * t * j) = u
    · obtain ⟨j, hj, hjB, hjc⟩ := hit
      have scale (i : ℕ) : i * (t * j) = (i * j) * t := by ring
      refine ⟨a, t * j, ⟨ha, Nat.mul_pos ht hj, ?_⟩, ?_, ?_⟩
      · intro i hi
        rw [scale, ← Nat.mul_assoc]
        exact (same _ (Nat.mul_le_mul hi hjB)).trans hjc.symm
      · rw [scale]
        exact (Nat.add_le_add_left (Nat.mul_le_mul_right t (Nat.mul_le_mul_left L hjB)) a).trans
          (haW.trans hW)
      · simpa [Nat.mul_assoc] using scaledBound j hjB
    · have hsmall (i : ℕ) (hi : 0 < i) (hib : i ≤ B) : C (2 * t * i) ∈ S.erase u := by
        exact mem_erase.mpr ⟨fun h => hit ⟨i, hi, hib, h⟩,
          hC _ (by positivity) (scaledBound i hib)⟩
      obtain ⟨b, d, ⟨hb, hd, good⟩, hbB, hdB⟩ :=
        small (S.erase u) (fun i => C (2 * t * i)) (by rw [card_erase_of_mem hu]; omega) hsmall
      refine ⟨2*t*b, 2*t*d, ⟨by positivity, by positivity, ?_⟩, ?_, ?_⟩
      · intro i hi
        convert good i hi using 1 <;> congr 1 <;> ring
      · convert scaledBound _ hbB using 1
        ring
      · convert scaledBound _ hdB using 1
        ring

/-- All progression terms and twice its difference receive the same colour. -/
theorem brauer_twice {κ : Type*} [Finite κ] (C : ℕ → κ) (L : ℕ) :
    ∃ a d, 0 < a ∧ 0 < d ∧ ∀ i ≤ L, C (a + i * d) = C (2*d) := by
  classical
  let := Fintype.ofFinite κ
  obtain ⟨_, h⟩ := brauer_bound κ L (Fintype.card κ)
  obtain ⟨a,d,hp,_,_⟩ := h univ C (by simp) (by simp)
  exact ⟨a,d,hp⟩

/-- The four positive factors needed in Euclid's parametrization can be
chosen in one colour, with the larger parameter arbitrarily large relative to the smaller. -/
theorem brauer_factors {κ : Type*} [Finite κ] (C : ℕ → κ) (B : ℕ) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ B*n ≤ m ∧
      C (m-n) = C m ∧ C (m+n) = C (2*n) := by
  obtain ⟨a, d, ha, hd, same⟩ := brauer_twice C (B+2)
  let m := a + (B+1)*d
  have h0 := same B (by omega)
  have h1 := same (B+1) (by omega)
  have h2 := same (B+2) (by omega)
  have hlo : m-d = a+B*d := by dsimp [m]; rw [Nat.add_mul]; omega
  have hhi : m+d = a+(B+2)*d := by dsimp [m]; ring
  have hmid : m = a+B*d+d := by dsimp [m]; ring
  exact ⟨m,d,hd,by omega,by omega, hlo ▸ h0.trans h1.symm, hhi ▸ h2⟩

private lemma leg_identity {m n : ℕ} (hnm : n ≤ m) :
    m^2-n^2 = (m-n)*(m+n) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnm
  simp only [Nat.add_sub_cancel_left]
  exact Nat.sub_eq_of_eq_add (by ring)

private lemma euclid_square {m n : ℕ} (h : n ≤ m) :
    IsSquare ((m^2-n^2)^2 + (2*m*n)^2) := by
  refine ⟨m^2+n^2, ?_⟩
  zify [Nat.pow_le_pow_left h 2]
  ring

/-- The exact legs conclusion for any finite colouring on which multiplication
of positive representatives induces an operation on the colours. -/
theorem multiplicative_coloring {κ : Type*} [Finite κ] (c : ℕ → κ)
    (hmul : ∀ a b u v : ℕ, 0 < a → 0 < b → 0 < u → 0 < v →
      c a = c b → c u = c v → c (a*u) = c (b*v)) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ c x = c y ∧ IsSquare (x^2+y^2) := by
  obtain ⟨m,n,hn,hnm,_,hlo,hhi⟩ := brauer_factors c 0
  have hleft : 0 < m^2-n^2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hnm (by decide))
  have hm : 0 < m := hn.trans hnm
  refine ⟨m^2-n^2,2*m*n,hleft,by positivity,?_,euclid_square hnm.le⟩
  rw [leg_identity hnm.le, show 2*m*n = m*(2*n) by ring]
  exact hmul _ _ _ _ (by omega) (by omega) (by omega) (by positivity) hlo hhi

/-- The character condition at the positive coordinates in the registered
spectral reduction. The unused value at zero is unrestricted. -/
def IsCharacter (f : ℕ → ℂ) : Prop :=
  (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
  ∀ r s : ℕ, 0 < r → 0 < s → f (r*s) = f r * f s

private lemma character_palette (S : Finset (ℕ → ℂ))
    (hS : ∀ f ∈ S, IsCharacter f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : Type) (_ : Finite κ) (C : ℕ → κ), ∀ x y, 0 < x → 0 < y → C x = C y →
      ∀ f ∈ S, ‖f x - f y‖ < ε := by
  classical
  let D := Metric.closedBall (0 : ℂ) 1
  obtain ⟨T, _, hT, cover⟩ := (isCompact_closedBall (0 : ℂ) 1).finite_cover_balls
    (show 0 < ε/2 by positivity)
  let : Finite T := hT.to_subtype
  have representative (z : D) : ∃ w : T, dist (z : ℂ) w < ε/2 := by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (cover z.property)
    obtain ⟨hwT, hdist⟩ := Set.mem_iUnion.mp hw
    exact ⟨⟨w, hwT⟩, hdist⟩
  choose label near using representative
  let coord (f : S) (n : ℕ) : D :=
    ⟨f.val (max n 1), by
      rw [Metric.mem_closedBall, dist_zero_right, (hS f f.property).1 _ (by omega)]⟩
  let C (n : ℕ) (f : S) : T := label (coord f n)
  refine ⟨S → T, inferInstance, C, fun x y hx hy hxy f hf => ?_⟩
  let i : S := ⟨f,hf⟩
  have hsame := congrFun hxy i
  change label (coord i x) = label (coord i y) at hsame
  have H₁ := near (coord i x)
  have H₂ := near (coord i y)
  rw [hsame] at H₁
  have h := (dist_triangle_right (coord i x : ℂ) (coord i y : ℂ) (label (coord i y))).trans_lt
    (add_lt_add H₁ H₂)
  simpa [coord, i, max_eq_left (show 1 ≤ x by omega), max_eq_left (show 1 ≤ y by omega), dist_eq_norm, add_halves] using h

/-- The two Euclidean legs have arbitrarily close values for all of a finite
family of characters at once. The aspect ratio of the parameters is unbounded. -/
theorem joint_finite_far (S : Finset (ℕ → ℂ)) (hS : ∀ f ∈ S, IsCharacter f)
    (δ : ℝ) (hδ : 0 < δ) (B : ℕ) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ B*n ≤ m ∧
      ∀ f ∈ S, ‖f (m^2-n^2) - f (2*m*n)‖ < δ := by
  obtain ⟨κ, _, C, small⟩ := character_palette S hS (show 0 < δ/2 by positivity)
  obtain ⟨m,n,hn,hnm,hmB,hlo,hhi⟩ := brauer_factors C B
  refine ⟨m,n,hn,hnm,hmB,fun f hf => ?_⟩
  have F := hS f hf
  have hm : 0 < m := hn.trans hnm
  have hl : 0 < m-n := Nat.sub_pos_of_lt hnm
  have hu : 0 < m+n := by omega
  have ht : 0 < 2*n := by positivity
  have h₁ := small _ _ hl hm hlo f hf
  have h₂ := small _ _ hu ht hhi f hf
  rw [leg_identity hnm.le, show 2*m*n = m*(2*n) by ring, F.2 _ _ hl hu, F.2 _ _ hm ht]
  calc
    _ = ‖(f (m-n) - f m) * f (m+n) + f m * (f (m+n) - f (2*n))‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ < δ := by rw [norm_mul, norm_mul, F.1 _ hu, F.1 _ hm, mul_one, one_mul]; linarith

theorem joint_finite (S : Finset (ℕ → ℂ)) (hS : ∀ f ∈ S, IsCharacter f)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧
      ∀ f ∈ S, ‖f (m^2-n^2) * star (f (2*m*n)) - 1‖ < δ := by
  obtain ⟨m,n,hn,hnm,_,small⟩ := joint_finite_far S hS δ hδ 0
  refine ⟨m,n,hn,hnm,fun f hf => ?_⟩
  have hm : 0 < m := hn.trans hnm
  have hu := (hS f hf).1 (2*m*n) (by positivity)
  have hone : f (2*m*n) * star (f (2*m*n)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  calc
    _ = ‖(f (m^2-n^2)-f (2*m*n)) * star (f (2*m*n))‖ := by
      rw [sub_mul, hone]
    _ = _ := by rw [norm_mul, norm_star, hu, mul_one]
    _ < δ := small f hf

#print axioms brauer_twice
#print axioms brauer_factors
#print axioms multiplicative_coloring
#print axioms joint_finite_far
#print axioms joint_finite

end Green23Research


/-!
# Pythagorean pairs and finitely many valuations

For Green23.green_23 (FormalConjectures/GreensOpenProblems/23.lean,
9097e2f90e66), the two positive legs must have the same colour.

For each positive modulus M and each sufficiently spaced exponent e, choose
m = 6^e / 2. For any prime p dividing M other than 2 and 3, Fermat's theorem
gives 2m = 1 modulo p. Consequently m²−1 cannot vanish modulo p. The two
primes dividing 6 divide m itself, so they cannot divide m²−1 either.
This supplies a family of Pythagorean pairs with controlled prime factors,
for the finite-prime spectral specialization of the recurrence in
Frantzikinakis–Klurman–Moreira, arXiv:2309.10636, Theorem 2.2(i).
-/

namespace Green23FinitePrimes

/-- The second leg is a pure power of six. The first leg is coprime to an
arbitrary prescribed modulus. The exponents fill one arithmetic progression. -/
theorem power_six_pairs (M : ℕ) (hM : 0 < M) :
    ∃ D : ℕ, 0 < D ∧ ∀ j : ℕ, ∃ m : ℕ, 1 < m ∧
      2*m = 6^((j+2)*D) ∧ (m^2-1).Coprime M := by
  let D := M.factorial
  have hD : 0 < D := Nat.factorial_pos M
  refine ⟨D, hD, fun j => ?_⟩
  let e := (j+2)*D
  have he : 2 ≤ e := (by dsimp [e]; nlinarith)
  let t := e-2
  have het : e = t+2 := by dsimp [t]; omega
  let m := 18 * 6^t
  have hpow : 0 < (6:ℕ)^t := by positivity
  have hm : 1 < m := by dsimp [m]; omega
  have hd : 2*m = 6^e := by rw [het, pow_add]; dsimp [m]; ring
  refine ⟨m, hm, hd, ?_⟩
  by_contra bad
  obtain ⟨p, hp, hpx, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  let : Fact p.Prime := ⟨hp⟩
  have hx := (ZMod.natCast_eq_zero_iff (m^2-1) p).2 hpx
  rw [Nat.cast_sub (show 1 ≤ m^2 by nlinarith), Nat.cast_pow, Nat.cast_one,
    sub_eq_zero] at hx
  by_cases hp6 : p ∣ 6
  · have hpm : p ∣ m := dvd_trans hp6 (show 6 ∣ m from ⟨3*6^t, by dsimp [m]; ring⟩)
    rw [(ZMod.natCast_eq_zero_iff _ _).2 hpm] at hx
    simp at hx
  · have hpLe := Nat.le_of_dvd hM hpM
    have hpD : p-1 ∣ D := Nat.dvd_factorial (Nat.sub_pos_of_lt hp.one_lt) (by omega)
    have hpe : p-1 ∣ e := dvd_mul_of_dvd_right hpD _
    have hf : (6 : ZMod p) ^ (p-1) = 1 :=
      ZMod.pow_card_sub_one_eq_one (fun h => hp6 ((ZMod.natCast_eq_zero_iff 6 p).1 h))
    obtain ⟨k, hk⟩ := hpe
    have h6 : (6 : ZMod p)^e = 1 := by rw [hk, pow_mul, hf, one_pow]
    have h2m : (2 : ZMod p) * m = 1 := by
      calc _ = ((2*m : ℕ) : ZMod p) := by push_cast; rfl
           _ = (6 : ZMod p)^e := by rw [hd]; push_cast; rfl
           _ = 1 := h6
    have h4 : ((2:ZMod p)*m)^2 = 1 := by rw [h2m, one_pow]
    have h3 : (3:ZMod p) = 0 := by linear_combination h4 - 4*hx
    exact hp6 (dvd_trans ((ZMod.natCast_eq_zero_iff 3 p).1 h3) (by decide))

/-- Any finite colouring unchanged by multiplication by numbers coprime
to M has two positive monochromatic Pythagorean legs. Inside the M-part,
the colouring is arbitrary. -/
theorem coprime_invariant_coloring {κ : Type*} [Finite κ] (c : ℕ → κ) (M : ℕ)
    (hM : 0 < M)
    (invariant : ∀ u v : ℕ, 0 < u → 0 < v → v.Coprime M → c (u*v) = c u) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ c x = c y ∧ IsSquare (x^2+y^2) := by
  obtain ⟨D,hD,pairs⟩ := power_six_pairs M hM
  let w (i : ℕ) := (6:ℕ)^(2*i*D)
  obtain ⟨i,j,hij,same⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => c (w i)) (fun _ => Set.mem_univ _)
  obtain ⟨m,hm,hy,hcop⟩ := pairs (2*j-2*i-2)
  have hu : 0 < w i := by dsimp [w]; positivity
  have hx : 0 < m^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hm (by decide))
  have hden : w i * (2*m) = w j := by
    rw [hy]
    change 6^(2*i*D) * 6^((2*j-2*i-2+2)*D) = 6^(2*j*D)
    rw [← pow_add, ← Nat.add_mul, show 2*i+(2*j-2*i-2+2)=2*j by omega]
  refine ⟨w i * (m^2-1), w i * (2*m), Nat.mul_pos hu hx, by positivity, ?_, ?_⟩
  · rw [invariant _ _ hu hx hcop, hden]
    exact same
  · refine ⟨w i * (m^2+1), ?_⟩
    zify [show 1 ≤ m^2 by omega]
    ring

#print axioms power_six_pairs
#print axioms coprime_invariant_coloring

end Green23FinitePrimes


/-!
# Pythagorean leg ratios near one with prescribed congruences

This is an arithmetic input for the H2 recurrence in the merged reduction of
`Green23.green_23`. The target is from FormalConjectures/GreensOpenProblems/23.lean
at FC 9097e2f90e66. Frantzikinakis, Klurman and Moreira prove the general
recurrence in Theorem 2.2(i) of arXiv:2309.10636. Here the special sequence
has two entries congruent to 1, and all the remaining powers have a common base.
-/

namespace Green23LocalPairs

open Filter Topology

/-- On each modulus the two legs have ratios approaching one, with first
leg congruent to one and second leg a prescribed power times a unit
congruent to one. -/
theorem local_arch_pairs (M : ℕ) (hM : 0 < M) :
    ∃ m n : ℕ → ℕ,
      (∀ j : ℕ, 0 < n j ∧ n j < m j ∧
        (m j ^ 2 - n j ^ 2 ≡ 1 [MOD M]) ∧ (m j ≡ 1 [MOD M]) ∧
        2 * m j * n j = (2 * M) ^ (j + 2) * m j) ∧
      Tendsto (fun j : ℕ ↦ ((m j ^ 2 - n j ^ 2 : ℕ) : ℝ) /
        ((2 * m j * n j : ℕ) : ℝ)) atTop (𝓝 1) := by
  let c : ℝ := 1 + Real.sqrt 2
  have hs := Real.sq_sqrt (x := (2 : ℝ)) (by norm_num)
  have hc : 2 < c := by dsimp [c]; nlinarith [Real.sqrt_nonneg 2]
  have heq : c ^ 2 - 1 = 2 * c := by dsimp [c]; nlinarith
  let p (j : ℕ) := (2 * M) ^ (j + 1)
  let n (j : ℕ) := M * p j
  let m (j : ℕ) := 1 + M * (⌊c * (p j : ℝ)⌋₊ + 1)
  let x (j : ℕ) := (m j : ℝ) / n j
  have hp (j : ℕ) : 0 < p j := by dsimp [p]; positivity
  have hn (j : ℕ) : 0 < n j := Nat.mul_pos hM (hp j)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hcx (j : ℕ) : c < x j := by
    apply (lt_div_iff₀ (by exact_mod_cast hn j)).2
    simp only [m, n, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    have h := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (c * (p j : ℝ))) hMr
    linarith
  have hnm (j : ℕ) : n j < m j := by
    have hx : 1 < (m j : ℝ) / n j := lt_trans (by linarith : 1 < c) (hcx j)
    rw [one_lt_div (by exact_mod_cast hn j)] at hx
    exact_mod_cast hx
  have hpinf : Tendsto (fun j ↦ (p j : ℝ)) atTop atTop := by
    have hb : (1 : ℝ) < 2 * M := by
      exact_mod_cast (by omega : 1 < 2 * M)
    simpa [p, Function.comp_def] using
      (tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat 1)
  have hx : Tendsto x atTop (𝓝 c) := by
    have hf := (tendsto_nat_floor_mul_div_atTop (by linarith : 0 ≤ c)).comp hpinf
    have hi := (tendsto_inv_atTop_zero.comp hpinf).const_mul ((1 : ℝ) / M + 1)
    have hdecomp (j : ℕ) : x j = (⌊c * (p j : ℝ)⌋₊ : ℝ) / p j +
        ((1 : ℝ) / M + 1) * (p j : ℝ)⁻¹ := by
      simp only [x, m, n, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      field_simp [hMr.ne', (show (0 : ℝ) < p j by exact_mod_cast hp j).ne']
      ring
    change Tendsto (fun j ↦ x j) atTop (𝓝 c)
    simp only [hdecomp]
    simpa only [Function.comp_apply, mul_zero, add_zero] using hf.add hi
  have hformula (j : ℕ) :
      ((m j ^ 2 - n j ^ 2 : ℕ) : ℝ) / ((2 * m j * n j : ℕ) : ℝ) =
        (x j ^ 2 - 1) / (2 * x j) := by
    have hm0 : (m j : ℝ) ≠ 0 := by exact_mod_cast ((hn j).trans (hnm j)).ne'
    have hn0 : (n j : ℝ) ≠ 0 := by exact_mod_cast (hn j).ne'
    simp only [Nat.cast_sub (Nat.pow_le_pow_left (hnm j).le 2), Nat.cast_pow,
      Nat.cast_mul, Nat.cast_ofNat, x]
    field_simp
  refine ⟨m, n, ?_, ?_⟩
  · intro j
    have hm1 : (m j : ZMod M) = 1 := by simp [m]
    have hn0 : (n j : ZMod M) = 0 := by simp [n]
    refine ⟨hn j, hnm j, (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_,
      (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using hm1), ?_⟩
    · simp [Nat.cast_sub (Nat.pow_le_pow_left (hnm j).le 2), hm1, hn0]
    · simp only [n, p, pow_succ (2 * M) (j + 1)]
      ring
  · simp only [hformula]
    have h := ((hx.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).div
      (hx.const_mul 2) (by linarith : 2 * c ≠ 0)
    change Tendsto (fun j ↦ (x j ^ 2 - 1) / (2 * x j)) atTop (𝓝 ((c ^ 2 - 1) / (2 * c))) at h
    simpa only [heq, div_self (by linarith : 2 * c ≠ 0)] using h

#print axioms local_arch_pairs

/-- For a finite colouring invariant under all positive multipliers congruent to
one modulo M, the legs can even be chosen with their real ratio in any
neighbourhood of one. -/
theorem progression_invariant_coloring {κ : Type*} [Finite κ] (color : ℕ → κ)
    (M : ℕ) (hM : 0 < M)
    (invariant : ∀ u v : ℕ, 0 < u → 0 < v → v ≡ 1 [MOD M] → color (u*v) = color u)
    (U : Set ℝ) (hU : U ∈ 𝓝 (1 : ℝ)) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ color x = color y ∧ IsSquare (x^2+y^2) ∧
      (x : ℝ) / y ∈ U := by
  obtain ⟨m,n,hpair,hlim⟩ := local_arch_pairs M hM
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim hU)
  let base := 2 * M
  let w (i : ℕ) := base ^ ((N+2)*i)
  have hw (i : ℕ) : 0 < w i := by dsimp [w, base]; positivity
  obtain ⟨i,j,hij,same⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => color (w i)) (fun _ => Set.mem_univ _)
  let k := (N+2)*(j-i)-2
  have hgap : 0 < j-i := by omega
  have hwide : N + 2 ≤ (N+2)*(j-i) := by nlinarith
  have hk : k + 2 = (N+2)*(j-i) := by dsimp [k]; omega
  have hdiff : i+(j-i) = j := by omega
  have hscale : w i * base ^ (k+2) = w j := by
    change base^((N+2)*i) * base^(k+2) = base^((N+2)*j)
    rw [← pow_add, hk, ← Nat.mul_add, hdiff]
  obtain ⟨hn,hnm,hr,hm,hs⟩ := hpair k
  have hmp := hn.trans hnm
  have hrp := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hnm (by decide : 2 ≠ 0))
  have hsp : 0 < 2 * m k * n k := by positivity
  refine ⟨w i * (m k ^ 2 - n k ^ 2), w i * (2 * m k * n k), Nat.mul_pos (hw i) hrp,
    Nat.mul_pos (hw i) hsp, ?_, ?_, ?_⟩
  · rw [invariant _ _ (hw i) hrp hr, hs, ← Nat.mul_assoc, show 2*M = base from rfl,
      hscale, invariant _ _ (hw j) hmp hm]
    exact same
  · refine ⟨w i * (m k ^ 2 + n k ^ 2), ?_⟩
    zify [Nat.pow_le_pow_left hnm.le 2]
    ring
  · have hwi : (w i : ℝ) ≠ 0 := by exact_mod_cast (hw i).ne'
    rw [Nat.cast_mul (w i), Nat.cast_mul (w i), mul_div_mul_left _ _ hwi]
    exact hN k (by omega)

#print axioms progression_invariant_coloring

end Green23LocalPairs


/-!
# The atomic-majority case of Green23.green_23.R1.H2

The spectral correlation is from Frantzikinakis, Klurman and Moreira,
*Partition regularity of Pythagorean pairs*, §2.1 and Theorem 2.2(i),
arXiv:2309.10636v5. Here a simultaneous finite test gives positivity when
a countable set carries more than half of the total spectral mass.
-/

namespace OMA.Green23Atomic

open MeasureTheory

/-- The positive-coordinate character condition in R1.H2. -/
def IsCharacter (f : ℕ → ℂ) : Prop :=
  (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
    ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s

/-- Simultaneous near-coincidence on the two legs for finitely many characters. -/
def JointFinite : Prop :=
  ∀ (S : Finset (ℕ → ℂ)), (∀ f ∈ S, IsCharacter f) →
    ∀ δ : ℝ, 0 < δ → ∃ m n : ℕ, 0 < n ∧ n < m ∧
      ∀ f ∈ S, ‖f (m ^ 2 - n ^ 2) * star (f (2 * m * n)) - 1‖ < δ

private theorem exists_finset_measureReal_gt {α : Type*} [MeasurableSpace α]
    {σ : Measure α} [IsFiniteMeasure σ] {A : Set α} (hA : A.Countable)
    {t : ℝ} (ht : t < σ.real A) :
    ∃ S : Finset α, (S : Set α) ⊆ A ∧ t < σ.real (S : Set α) := by
  classical
  by_cases ht₀ : 0 ≤ t
  · let _ : Countable A := hA.to_subtype
    let e : A ↪ α := Function.Embedding.subtype (· ∈ A)
    have hsub (S : Finset A) : (S.map e : Set α) ⊆ A := by
      rw [Finset.coe_map]
      rintro _ ⟨a, _, rfl⟩
      exact a.2
    have hunion : (⋃ S : Finset A, (S.map e : Set α)) = A := by
      refine Set.Subset.antisymm (Set.iUnion_subset hsub) ?_
      intro a ha
      exact Set.mem_iUnion.2 ⟨{⟨a, ha⟩}, by simp [e]⟩
    have hmono : Monotone (fun S : Finset A ↦ (S.map e : Set α)) :=
      fun _ _ h ↦ Finset.coe_subset.2 (Finset.map_subset_map.2 h)
    have hlarge : ENNReal.ofReal t < σ A :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht₀ (measure_ne_top σ A)).2 ht
    rw [← hunion, hmono.measure_iUnion] at hlarge
    obtain ⟨S, hS⟩ := lt_iSup_iff.1 hlarge
    exact ⟨S.map e, hsub S, (ENNReal.ofReal_lt_iff_lt_toReal ht₀
      (measure_ne_top σ (S.map e))).1 hS⟩
  · exact ⟨∅, by simp, by simpa using lt_of_not_ge ht₀⟩

/-- A countable set gives a lower bound for the supremum of real correlations.
The bound is its mass minus the mass of its complement. -/
theorem exists_pythagorean_correlation_re_gt_of_countable
    (joint : JointFinite) (σ : Measure (ℕ → ℂ)) [IsFiniteMeasure σ]
    (characters : ∀ᵐ f ∂σ, IsCharacter f)
    {A : Set (ℕ → ℂ)} (hA : A.Countable)
    {b : ℝ} (hb : b < σ.real A - σ.real Aᶜ) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧
      b < (∫ f, f (m ^ 2 - n ^ 2) * star (f (2 * m * n)) ∂σ).re := by
  let C := A ∩ {f | IsCharacter f}
  have hC : C.Countable := hA.mono Set.inter_subset_left
  have hCA : σ.real C = σ.real A := by
    apply measureReal_congr
    filter_upwards [characters] with f hf
    exact propext ⟨And.left, fun h ↦ ⟨h, hf⟩⟩
  have htotal := measureReal_add_measureReal_compl (μ := σ) hA.measurableSet
  obtain ⟨S, hSC, hSlarge⟩ :=
    exists_finset_measureReal_gt (σ := σ) hC (t := (σ.real Set.univ + b) / 2) (by linarith)
  let T : Set (ℕ → ℂ) := S
  have hT : MeasurableSet T := S.finite_toSet.measurableSet
  have hgap : 0 < σ.real T - σ.real Tᶜ - b := by
    change (σ.real Set.univ + b) / 2 < σ.real T at hSlarge
    linarith [measureReal_add_measureReal_compl (μ := σ) hT]
  obtain ⟨δ, hδ, hδgap⟩ := exists_pos_mul_lt hgap (σ.real T)
  obtain ⟨m, n, hn, hnm, hclose⟩ :=
    joint S (fun f hf ↦ (hSC hf).2) δ hδ
  let r := m ^ 2 - n ^ 2
  let s := 2 * m * n
  have hr : 0 < r := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hnm (by decide))
  have hm : 0 < m := hn.trans hnm
  have hs : 0 < s := by dsimp [s]; positivity
  let φ : (ℕ → ℂ) → ℂ := fun f ↦ f r * star (f s)
  have hnorm : ∀ᵐ f ∂σ, ‖φ f‖ = 1 := characters.mono fun f hf ↦ by
    simp [φ, hf.1 r hr, hf.1 s hs]
  have hmeas : Measurable φ := by dsimp [φ]; fun_prop
  have hφ : Integrable φ σ :=
    ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (hnorm.mono fun _ h ↦ h.le)⟩
  have hre : Integrable (fun f ↦ (φ f).re) σ := hφ.re
  have hTbound : (1 - δ) * σ.real T ≤ ∫ f in T, (φ f).re ∂σ := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine integral_mono_ae (integrable_const _) hre.restrict ?_
    refine ae_restrict_of_forall_mem hT fun f hf ↦ ?_
    have hlower := Complex.re_le_norm (1 - φ f)
    rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at hlower
    have hsmall : ‖φ f - 1‖ < δ := hclose f hf
    linarith
  have hcomplbound : -σ.real Tᶜ ≤ ∫ f in Tᶜ, (φ f).re ∂σ := by
    rw [← mul_neg_one, ← smul_eq_mul, ← setIntegral_const]
    refine integral_mono_ae (integrable_const _) hre.restrict ?_
    filter_upwards [ae_restrict_of_ae hnorm (s := Tᶜ)] with f hf
    have hlower := Complex.re_le_norm (-φ f)
    rw [Complex.neg_re, norm_neg, hf] at hlower
    linarith
  refine ⟨m, n, hn, hnm, ?_⟩
  change b < (∫ f, φ f ∂σ).re
  have hre_integral := integral_re hφ
  change (∫ f, (φ f).re ∂σ) = (∫ f, φ f ∂σ).re at hre_integral
  rw [← hre_integral, ← integral_add_compl hT hre]
  rw [sub_mul, one_mul, mul_comm δ] at hTbound
  linarith only [hTbound, hcomplbound, hδgap]

/-- The characters whose singletons have positive mass. -/
def pointAtoms (σ : Measure (ℕ → ℂ)) : Set (ℕ → ℂ) := {f | 0 < σ {f}}

private theorem countable_pointAtoms (σ : Measure (ℕ → ℂ)) [IsFiniteMeasure σ] :
    (pointAtoms σ).Countable := by
  have hd : Pairwise (fun f g : ℕ → ℂ ↦ Disjoint ({f} : Set (ℕ → ℂ)) {g}) := by
    intro f g hfg
    simpa using hfg
  have hsum := tsum_meas_le_meas_iUnion_of_disjoint σ measurableSet_singleton hd
  have hfin : (∑' f : ℕ → ℂ, σ {f}) ≠ ⊤ :=
    ((hsum.trans (measure_mono (Set.subset_univ _))).trans_lt
      (measure_lt_top σ Set.univ)).ne
  simpa [pointAtoms, Function.support, pos_iff_ne_zero] using
    Summable.countable_support_ennreal hfin

/-- R1.H2 with the added hypothesis that the point atoms carry a majority of the mass. -/
theorem h2_of_atomic_majority (joint : JointFinite)
    (σ : Measure (ℕ → ℂ)) (finite : IsFiniteMeasure σ)
    (_atom : 0 < σ {fun _ => (1 : ℂ)})
    (characters : ∀ᵐ f ∂σ, IsCharacter f)
    (majority : σ (pointAtoms σ)ᶜ < σ (pointAtoms σ))
    (K : ℕ → ℕ → ℝ)
    (correlation : ∀ r s : ℕ, 0 < r → 0 < s →
      (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  let _ : IsFiniteMeasure σ := finite
  have hmeasure : σ.real (pointAtoms σ)ᶜ < σ.real (pointAtoms σ) :=
    (ENNReal.toReal_lt_toReal (measure_ne_top σ _) (measure_ne_top σ _)).2 majority
  obtain ⟨m, n, hn, hnm, hpos⟩ := exists_pythagorean_correlation_re_gt_of_countable
    joint σ characters (countable_pointAtoms σ) (b := 0) (sub_pos.2 hmeasure)
  have hr : 0 < m ^ 2 - n ^ 2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hnm (by decide))
  have hm : 0 < m := hn.trans hnm
  have hs : 0 < 2 * m * n := by positivity
  rw [(correlation _ _ hr hs).1, Complex.ofReal_re] at hpos
  exact ⟨m, n, hn, hnm, hpos⟩

/-- R1.H2 for a finite measure supported on its point atoms. -/
theorem h2_of_pure_point (joint : JointFinite)
    (σ : Measure (ℕ → ℂ)) (finite : IsFiniteMeasure σ)
    (atom : 0 < σ {fun _ => (1 : ℂ)})
    (characters : ∀ᵐ f ∂σ, IsCharacter f)
    (purePoint : σ (pointAtoms σ)ᶜ = 0)
    (K : ℕ → ℕ → ℝ)
    (correlation : ∀ r s : ℕ, 0 < r → 0 < s →
      (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  refine h2_of_atomic_majority joint σ finite atom characters ?_ K correlation
  rw [purePoint]
  have hmem : (fun _ : ℕ => (1 : ℂ)) ∈ pointAtoms σ := atom
  exact atom.trans_le (measure_mono (Set.singleton_subset_iff.2 hmem))

end OMA.Green23Atomic

#print axioms OMA.Green23Atomic.exists_pythagorean_correlation_re_gt_of_countable
#print axioms OMA.Green23Atomic.h2_of_atomic_majority
#print axioms OMA.Green23Atomic.h2_of_pure_point


/-!
# Finite prime support in Green23.green_23.R1.H2

The spectral correlation and Pythagorean parameters are those of
Frantzikinakis, Klurman and Moreira, *Partition regularity of Pythagorean
pairs*, §2.1 and Theorem 2.2(i), arXiv:2309.10636v5. On suitable pairs
with second parameter one, a character trivial outside a fixed set of
primes has geometric correlations.
-/

namespace OMA.Green23ValuationSpectrum

open Filter MeasureTheory
open scoped Topology

/-- The positive-coordinate character condition in R1.H2. -/
def IsCharacter (f : ℕ → ℂ) : Prop :=
  (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
    ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s

/-- The character is trivial on positive integers coprime to the modulus. -/
def PrimeSupported (M : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → n.Coprime M → f n = 1

/-- Arithmetic progression of exponents giving coprime Pythagorean numerators. -/
def ArithmeticSpectrum : Prop :=
  ∀ M : ℕ, 0 < M → ∃ D : ℕ, 0 < D ∧ ∀ j : ℕ,
    ∃ m : ℕ, 1 < m ∧ 2 * m = 6 ^ ((j + 2) * D) ∧ (m ^ 2 - 1).Coprime M

private theorem measurableSet_primeSupported (M : ℕ) :
    MeasurableSet {f : ℕ → ℂ | PrimeSupported M f} := by
  have heq : {f : ℕ → ℂ | PrimeSupported M f} =
      ⋂ n : {n : ℕ // 0 < n ∧ n.Coprime M}, {f : ℕ → ℂ | f n = 1} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h n ↦ h n n.2.1 n.2.2, fun h n hn hc ↦ h ⟨n, hn, hc⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    measurableSet_eq_fun (measurable_pi_apply (n : ℕ)) measurable_const

private theorem character_pow {f : ℕ → ℂ} (hf : IsCharacter f) {n : ℕ}
    (hn : 0 < n) (e : ℕ) : f (n ^ e) = f n ^ e := by
  induction e with
  | zero =>
    simp only [pow_zero]
    have hne : f 1 ≠ 0 := by
      intro hzero
      simpa [hzero] using hf.1 1 Nat.one_pos
    have hmul : f 1 * 1 = f 1 * f 1 := by
      simpa using hf.2 1 1 Nat.one_pos Nat.one_pos
    exact (mul_left_cancel₀ hne hmul).symm
  | succ e ih =>
    rw [pow_succ, hf.2 (n ^ e) n (pow_pos hn e) hn, ih, pow_succ]

private noncomputable def complexMean (u : ℕ → ℂ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, u j

private theorem norm_complexMean_le_one {u : ℕ → ℂ} (hu : ∀ j, ‖u j‖ ≤ 1)
    (N : ℕ) : ‖complexMean u N‖ ≤ 1 := by
  rw [complexMean, Complex.norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ j ∈ Finset.range N, u j‖ ≤ (N : ℝ) := calc
    _ ≤ ∑ j ∈ Finset.range N, ‖u j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hu j
    _ = (N : ℝ) := by simp
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  by_cases hN : (N : ℝ) = 0
  · simp [hN]
  · rw [inv_mul_cancel₀ hN]

private theorem tendsto_complexMean_powers (z : ℂ) (hz : ‖z‖ = 1) :
    Tendsto (complexMean fun j ↦ z ^ (j + 2)) atTop (𝓝 (if z = 1 then 1 else 0)) := by
  by_cases hz1 : z = 1
  · subst z
    simp only [if_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [complexMean, hNne]
  · rw [if_neg hz1]
    refine squeeze_zero_norm ?_
      (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖z - 1‖))
    intro N
    have hpow : ‖z ^ N - 1‖ ≤ 2 := calc
      _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [hz, one_add_one_eq_two]
    have hsum :
        (∑ j ∈ Finset.range N, z ^ (j + 2)) = (z ^ N - 1) / (z - 1) * z ^ 2 := by
      simp_rw [pow_add, ← Finset.sum_mul, geom_sum_eq hz1]
    rw [complexMean, hsum, Complex.norm_mul, norm_inv, Complex.norm_natCast,
      Complex.norm_mul, norm_div, Complex.norm_pow, hz, one_pow, mul_one]
    rw [div_eq_mul_inv (2 / ‖z - 1‖), mul_comm ((N : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (norm_nonneg _))
      (by positivity)

private theorem exists_integral_ne_zero_of_geometric_on {α : Type*} [MeasurableSpace α]
    {σ : Measure α} [IsFiniteMeasure σ] {φ : ℕ → α → ℂ}
    (φMeas : ∀ j, Measurable (φ j))
    (φBound : ∀ᵐ x ∂σ, ∀ j, ‖φ j x‖ ≤ 1)
    {B : Set α} (BMeas : MeasurableSet B) {z : α → ℂ} (zMeas : Measurable z)
    (geometric : ∀ᵐ x ∂σ.restrict B, ‖z x‖ = 1 ∧ ∀ j, φ j x = z x ^ (j + 2))
    (small : σ Bᶜ < σ ({x | z x = 1} ∩ B)) :
    ∃ j : ℕ, (∫ x, φ j x ∂σ) ≠ 0 := by
  classical
  let C : Set α := {x | z x = 1}
  let F : ℕ → α → ℂ := fun N x ↦ complexMean (fun j ↦ φ j x) N
  have hC : MeasurableSet C := measurableSet_eq_fun zMeas measurable_const
  have hFm (N : ℕ) : Measurable (F N) := by
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦ φMeas j)
  have hFb (N : ℕ) : ∀ᵐ x ∂σ, ‖F N x‖ ≤ 1 :=
    φBound.mono fun _ hx ↦ norm_complexMean_le_one hx N
  have hφi (j : ℕ) : Integrable (φ j) σ :=
    ⟨(φMeas j).aestronglyMeasurable, .of_bounded (φBound.mono fun _ hx ↦ hx j)⟩
  have hFi (N : ℕ) : Integrable (F N) σ :=
    ⟨(hFm N).aestronglyMeasurable, .of_bounded (hFb N)⟩
  have hpointwise : ∀ᵐ x ∂σ.restrict B,
      Tendsto (fun N ↦ F N x) atTop (𝓝 (C.indicator (fun _ ↦ (1 : ℂ)) x)) := by
    filter_upwards [geometric] with x hx
    have hseq : (fun j ↦ φ j x) = fun j ↦ z x ^ (j + 2) := funext hx.2
    simpa [F, hseq, C, Set.indicator_apply] using tendsto_complexMean_powers (z x) hx.1
  have hlimit : Tendsto (fun N ↦ ∫ x in B, F N x ∂σ) atTop
      (𝓝 ((σ.restrict B).real C • (1 : ℂ))) := by
    rw [← integral_indicator_const (μ := σ.restrict B) (1 : ℂ) hC]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (hFm N).aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ ae_restrict_of_ae (hFb N)) hpointwise
  by_contra! hzero
  have hFzero (N : ℕ) : (∫ x, F N x ∂σ) = 0 := by
    change (∫ x, (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, φ j x ∂σ) = 0
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hφi j]
    simp [hzero]
  have hintegral (N : ℕ) : ‖∫ x in B, F N x ∂σ‖ ≤ σ.real Bᶜ := by
    have hsplit := integral_add_compl BMeas (hFi N)
    rw [hFzero N] at hsplit
    rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
    simpa using norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top σ Bᶜ)
      (ae_restrict_of_ae (hFb N) (s := Bᶜ))
  have hle := le_of_tendsto' hlimit.norm hintegral
  have hlarge : σ.real Bᶜ < σ.real (C ∩ B) :=
    (ENNReal.toReal_lt_toReal (measure_ne_top σ _) (measure_ne_top σ _)).2 small
  simp only [norm_smul, Real.norm_eq_abs, norm_one, mul_one,
    measureReal_restrict_apply hC] at hle
  exact hlarge.not_ge ((le_abs_self _).trans hle)

/-- R1.H2 when the mass outside one fixed set of primes is smaller than the trivial atom. -/
theorem h2_of_small_outside_prime_support (arithmetic : ArithmeticSpectrum)
    {M : ℕ} (hM : 0 < M) (σ : Measure (ℕ → ℂ)) (finite : IsFiniteMeasure σ)
    (characters : ∀ᵐ f ∂σ, IsCharacter f)
    (small : σ {f | PrimeSupported M f}ᶜ < σ {fun _ => (1 : ℂ)})
    (K : ℕ → ℕ → ℝ)
    (correlation : ∀ r s : ℕ, 0 < r → 0 < s →
      (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  classical
  let _ : IsFiniteMeasure σ := finite
  obtain ⟨D, _, hD⟩ := arithmetic M hM
  choose m hm using hD
  let r (j : ℕ) := m j ^ 2 - 1
  let s (j : ℕ) := 2 * m j
  let φ (j : ℕ) (f : ℕ → ℂ) := f (r j) * star (f (s j))
  let z (f : ℕ → ℂ) := star (f 6) ^ D
  let B : Set (ℕ → ℂ) := {f | PrimeSupported M f}
  have hB : MeasurableSet B := measurableSet_primeSupported M
  have hr (j : ℕ) : 0 < r j := by
    exact Nat.sub_pos_of_lt (by simpa using Nat.pow_lt_pow_left (hm j).1 (by decide : 2 ≠ 0))
  have hs (j : ℕ) : 0 < s j := Nat.mul_pos (by decide) (Nat.one_pos.trans (hm j).1)
  have hφMeas (j : ℕ) : Measurable (φ j) := by dsimp [φ]; fun_prop
  have hzMeas : Measurable z := by dsimp [z]; fun_prop
  have hnorm : ∀ᵐ f ∂σ, ∀ j, ‖φ j f‖ ≤ 1 := characters.mono fun f hf j ↦ by
    simp [φ, hf.1 (r j) (hr j), hf.1 (s j) (hs j)]
  have hgeom : ∀ᵐ f ∂σ.restrict B, ‖z f‖ = 1 ∧ ∀ j, φ j f = z f ^ (j + 2) := by
    filter_upwards [ae_restrict_of_ae characters (s := B), ae_restrict_mem hB] with f hf hfb
    refine ⟨by simp [z, hf.1 6 (by decide)], fun j ↦ ?_⟩
    change PrimeSupported M f at hfb
    have heq : s j = 6 ^ ((j + 2) * D) := (hm j).2.1
    dsimp only [φ, z]
    rw [hfb (r j) (hr j) (hm j).2.2, one_mul, heq,
      character_pow hf (by decide : 0 < 6), star_pow, Nat.mul_comm (j + 2) D, pow_mul]
  have hlarge : σ Bᶜ < σ ({f | z f = 1} ∩ B) := by
    refine small.trans_le (measure_mono (Set.singleton_subset_iff.2 ?_))
    exact ⟨by simp [z], fun _ _ _ ↦ rfl⟩
  obtain ⟨j, hj⟩ := exists_integral_ne_zero_of_geometric_on
    hφMeas hnorm hB hzMeas hgeom hlarge
  have hcorr := correlation (r j) (s j) (hr j) (hs j)
  have hpos : 0 < K (r j) (s j) := by
    refine lt_of_le_of_ne hcorr.2 ?_
    intro heq
    apply hj
    change (∫ f, f (r j) * star (f (s j)) ∂σ) = 0
    rw [hcorr.1, ← heq, Complex.ofReal_zero]
  exact ⟨m j, 1, Nat.one_pos, (hm j).1, by simpa [r, s] using hpos⟩

/-- R1.H2 when almost every character is trivial outside a finite set of primes. -/
theorem h2_of_ae_finite_prime_support (arithmetic : ArithmeticSpectrum)
    (σ : Measure (ℕ → ℂ)) (finite : IsFiniteMeasure σ)
    (atom : 0 < σ {fun _ => (1 : ℂ)})
    (characters : ∀ᵐ f ∂σ, IsCharacter f)
    (finiteSupport : ∀ᵐ f ∂σ, ∃ M : ℕ, 0 < M ∧ PrimeSupported M f)
    (K : ℕ → ℕ → ℝ)
    (correlation : ∀ r s : ℕ, 0 < r → 0 < s →
      (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  let _ : IsFiniteMeasure σ := finite
  let B (t : ℕ) : Set (ℕ → ℂ) := {f | PrimeSupported t.factorial f}
  have hanti : Antitone (fun t ↦ (B t)ᶜ) := by
    intro t u htu
    refine Set.compl_subset_compl.2 fun f hf n hn hcop ↦ ?_
    exact hf n hn (hcop.of_dvd_right (Nat.factorial_dvd_factorial htu))
  have hexhaust : (⋃ t, B t) ∈ ae σ := by
    filter_upwards [finiteSupport] with f hf
    obtain ⟨M, hM, hsupport⟩ := hf
    exact Set.mem_iUnion.2 ⟨M, fun n hn hcop ↦
      hsupport n hn (hcop.of_dvd_right (Nat.dvd_factorial hM le_rfl))⟩
  have hinf : (⨅ t, σ (B t)ᶜ) < σ {fun _ => (1 : ℂ)} := by
    rw [← hanti.measure_iInter (fun t ↦ (measurableSet_primeSupported t.factorial).compl.nullMeasurableSet)
      ⟨0, measure_ne_top σ _⟩, ← Set.compl_iUnion, mem_ae_iff.1 hexhaust]
    exact atom
  obtain ⟨t, ht⟩ := iInf_lt_iff.1 hinf
  exact h2_of_small_outside_prime_support arithmetic (Nat.factorial_pos t) σ
    finite characters ht K correlation

end OMA.Green23ValuationSpectrum

#print axioms OMA.Green23ValuationSpectrum.h2_of_small_outside_prime_support
#print axioms OMA.Green23ValuationSpectrum.h2_of_ae_finite_prime_support


/-!
# Agreement on a progression in Green23.green_23.R1.H2

The spectral correlation is from Frantzikinakis, Klurman and Moreira,
*Partition regularity of Pythagorean pairs*, §2.1 and Theorem 2.2(i),
arXiv:2309.10636v5. Exact agreement with an archimedean character on
the progression one modulo a positive modulus yields geometric limits
for the correlations along a suitable sequence of pairs.
-/

namespace OMA.Green23ProgressionSpectrum

open Filter MeasureTheory
open scoped Topology

/-- The positive-coordinate character condition in R1.H2. -/
def IsCharacter (f : ℕ → ℂ) : Prop :=
  (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
    ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s

/-- The unit complex phase of $x^{it}$ for $x > 0$. -/
noncomputable def archimedeanPhase (t x : ℝ) : ℂ :=
  Complex.exp ((↑(Real.log x * t) : ℂ) * Complex.I)

/-- The character agrees with an archimedean phase on one residue class. -/
def AgreesOnProgression (M : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ t : ℝ, ∀ u : ℕ, 0 < u → (u ≡ 1 [MOD M]) → f u = archimedeanPhase t u

/-- Legal pairs with the two prescribed residues and leg ratios converging to one. -/
def ArithmeticSpectrum : Prop :=
  ∀ M : ℕ, 0 < M → ∃ m n : ℕ → ℕ,
    (∀ j : ℕ, 0 < n j ∧ n j < m j ∧
      (m j ^ 2 - n j ^ 2 ≡ 1 [MOD M]) ∧ (m j ≡ 1 [MOD M]) ∧
      2 * m j * n j = (2 * M) ^ (j + 2) * m j) ∧
    Tendsto (fun j : ℕ ↦ ((m j ^ 2 - n j ^ 2 : ℕ) : ℝ) /
      ((2 * m j * n j : ℕ) : ℝ)) atTop (𝓝 1)

private theorem norm_phase (t x : ℝ) : ‖archimedeanPhase t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_mul (t : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    archimedeanPhase t (x * y) = archimedeanPhase t x * archimedeanPhase t y := by
  simp only [archimedeanPhase, Real.log_mul hx hy, add_mul, Complex.ofReal_add, Complex.exp_add]

private theorem phase_pow (t x : ℝ) (k : ℕ) :
    archimedeanPhase t (x ^ k) = archimedeanPhase t x ^ k := by
  simp only [archimedeanPhase, Real.log_pow, mul_assoc, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.exp_nat_mul]

private theorem phase_mul_star (t x : ℝ) :
    archimedeanPhase t x * star (archimedeanPhase t x) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_phase, Complex.ofReal_one, one_pow]

private theorem tendsto_phase_one (t : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun j ↦ archimedeanPhase t (u j)) atTop (𝓝 1) := by
  have hlog : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
  have hcont : ContinuousAt (archimedeanPhase t) 1 := by
    unfold archimedeanPhase
    fun_prop
  simpa [archimedeanPhase, Function.comp_def] using hcont.tendsto.comp hu

private theorem character_pow {f : ℕ → ℂ} (hf : IsCharacter f) {n : ℕ} (hn : 0 < n) (e : ℕ) :
    f (n ^ e) = f n ^ e := by
  induction e with
  | zero =>
    simp only [pow_zero]
    have hne : f 1 ≠ 0 := by
      intro hzero
      simpa [hzero] using hf.1 1 Nat.one_pos
    have hmul : f 1 * 1 = f 1 * f 1 := by
      simpa using hf.2 1 1 Nat.one_pos Nat.one_pos
    exact (mul_left_cancel₀ hne hmul).symm
  | succ e ih =>
    rw [pow_succ, hf.2 (n ^ e) n (pow_pos hn e) hn, ih, pow_succ]

private noncomputable def mean (u : ℕ → ℂ) (N : ℕ) : ℂ :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, u j

private theorem norm_mean_le_one {u : ℕ → ℂ} (hu : ∀ j, ‖u j‖ ≤ 1)
    (N : ℕ) : ‖mean u N‖ ≤ 1 := by
  have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
  rw [mean, norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv]
  have hsum : ‖∑ j ∈ Finset.range N, u j‖ ≤ (N : ℝ) := calc
    _ ≤ ∑ j ∈ Finset.range N, ‖u j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hu j
    _ = (N : ℝ) := by simp
  refine (mul_le_mul_of_nonneg_left hsum hNinv).trans ?_
  by_cases hN : (N : ℝ) = 0
  · simp [hN]
  · rw [inv_mul_cancel₀ hN]

private theorem tendsto_mean_powers (z : ℂ) (hz : ‖z‖ = 1) :
    Tendsto (mean fun j ↦ z ^ (j + 2)) atTop (𝓝 (if z = 1 then 1 else 0)) := by
  by_cases hz1 : z = 1
  · subst z
    simp only [if_true]
    exact (tendsto_const_nhds (x := (1 : ℂ))).cesaro_smul.congr fun N ↦ by
      simp [mean]
  · rw [if_neg hz1]
    refine squeeze_zero_norm ?_
      (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖z - 1‖))
    intro N
    have hpow : ‖z ^ N - 1‖ ≤ 2 := calc
      _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [hz, one_add_one_eq_two]
    have hsum :
        (∑ j ∈ Finset.range N, z ^ (j + 2)) = (z ^ N - 1) / (z - 1) * z ^ 2 := by
      simp_rw [pow_add, ← Finset.sum_mul, geom_sum_eq hz1]
    have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
    rw [mean, hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv,
      Complex.norm_mul, norm_div, Complex.norm_pow, hz, one_pow, mul_one]
    rw [div_eq_mul_inv (2 / ‖z - 1‖), mul_comm ((N : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (norm_nonneg _)) hNinv

private def unitLimitSet {α : Type*} (φ : ℕ → α → ℂ) : Set α :=
  {x | Tendsto (fun N ↦ mean (fun j ↦ φ j x) N) atTop (𝓝 1)}

private def binaryLimitSet {α : Type*} (φ : ℕ → α → ℂ) : Set α :=
  {x | Tendsto (fun N ↦ mean (fun j ↦ φ j x) N) atTop (𝓝 0)} ∪ unitLimitSet φ

private theorem measurable_mean {α : Type*} [MeasurableSpace α] {φ : ℕ → α → ℂ}
    (hφ : ∀ j, Measurable (φ j)) (N : ℕ) :
    Measurable (fun x ↦ mean (fun j ↦ φ j x) N) := by
  change Measurable (fun x ↦ (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, φ j x)
  exact (show Measurable (fun _ : α ↦ (N : ℝ)⁻¹) from measurable_const).smul
    (Finset.measurable_fun_sum (Finset.range N) fun j _ ↦ hφ j)

private theorem measurableSet_unitLimit {α : Type*} [MeasurableSpace α] {φ : ℕ → α → ℂ}
    (hφ : ∀ j, Measurable (φ j)) : MeasurableSet (unitLimitSet φ) :=
  measurableSet_tendsto (𝓝 1) (measurable_mean hφ)

private theorem measurableSet_binaryLimit {α : Type*} [MeasurableSpace α] {φ : ℕ → α → ℂ}
    (hφ : ∀ j, Measurable (φ j)) : MeasurableSet (binaryLimitSet φ) :=
  (measurableSet_tendsto (𝓝 0) (measurable_mean hφ)).union (measurableSet_unitLimit hφ)

private theorem exists_integral_ne_zero_of_binaryLimit {α : Type*} [MeasurableSpace α]
    {σ : Measure α} [IsFiniteMeasure σ] {φ : ℕ → α → ℂ}
    (φMeas : ∀ j, Measurable (φ j))
    (φBound : ∀ᵐ x ∂σ, ∀ j, ‖φ j x‖ ≤ 1)
    (small : σ (binaryLimitSet φ)ᶜ < σ (unitLimitSet φ)) :
    ∃ j : ℕ, (∫ x, φ j x ∂σ) ≠ 0 := by
  classical
  let C := unitLimitSet φ
  let B := binaryLimitSet φ
  let F : ℕ → α → ℂ := fun N x ↦ mean (fun j ↦ φ j x) N
  have hC : MeasurableSet C := measurableSet_unitLimit φMeas
  have hB : MeasurableSet B := measurableSet_binaryLimit φMeas
  have hCB : C ⊆ B := Set.subset_union_right
  have hFb (N : ℕ) : ∀ᵐ x ∂σ, ‖F N x‖ ≤ 1 := φBound.mono fun _ hx ↦ norm_mean_le_one hx N
  have hφi (j : ℕ) : Integrable (φ j) σ :=
    ⟨(φMeas j).aestronglyMeasurable, .of_bounded (φBound.mono fun _ hx ↦ hx j)⟩
  have hFi (N : ℕ) : Integrable (F N) σ :=
    ⟨(measurable_mean φMeas N).aestronglyMeasurable, .of_bounded (hFb N)⟩
  have hpointwise : ∀ᵐ x ∂σ.restrict B,
      Tendsto (fun N ↦ F N x) atTop (𝓝 (C.indicator (fun _ ↦ (1 : ℂ)) x)) := by
    filter_upwards [ae_restrict_mem hB] with x hx
    by_cases hc : x ∈ C
    · rw [Set.indicator_of_mem hc]
      exact hc
    · rw [Set.indicator_of_notMem hc]
      exact ((Set.mem_union x _ _).1 hx).resolve_right hc
  have hlimit : Tendsto (fun N ↦ ∫ x in B, F N x ∂σ) atTop
      (𝓝 ((σ.restrict B).real C • (1 : ℂ))) := by
    rw [← integral_indicator_const (μ := σ.restrict B) (1 : ℂ) hC]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (measurable_mean φMeas N).aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ ae_restrict_of_ae (hFb N)) hpointwise
  by_contra! hzero
  have hFzero (N : ℕ) : (∫ x, F N x ∂σ) = 0 := by
    change (∫ x, (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, φ j x ∂σ) = 0
    rw [integral_smul, integral_finsetSum _ fun j _ ↦ hφi j]
    simp [hzero]
  have hintegral (N : ℕ) : ‖∫ x in B, F N x ∂σ‖ ≤ σ.real Bᶜ := by
    have hsplit := integral_add_compl hB (hFi N)
    rw [hFzero N] at hsplit
    rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
    simpa using norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top σ Bᶜ)
      (ae_restrict_of_ae (hFb N) (s := Bᶜ))
  have hle := le_of_tendsto' hlimit.norm hintegral
  have hlarge : σ.real Bᶜ < σ.real C :=
    (ENNReal.toReal_lt_toReal (measure_ne_top σ _) (measure_ne_top σ _)).2 small
  simp only [norm_smul, Real.norm_eq_abs, norm_one, mul_one, measureReal_restrict_apply hC,
    Set.inter_eq_left.2 hCB] at hle
  exact hlarge.not_ge ((le_abs_self _).trans hle)

private noncomputable def kernel (m n : ℕ → ℕ) (j : ℕ) (f : ℕ → ℂ) : ℂ :=
  f (m j ^ 2 - n j ^ 2) * star (f (2 * m j * n j))

private theorem leg_pos {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    0 < m ^ 2 - n ^ 2 ∧ 0 < 2 * m * n :=
  ⟨Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hnm (by decide)),
    Nat.mul_pos (Nat.mul_pos (by decide) (hn.trans hnm)) hn⟩

private theorem mem_binaryLimitSet_of_agrees {M : ℕ} (hM : 0 < M) {m n : ℕ → ℕ}
    (hdata : ∀ j : ℕ, 0 < n j ∧ n j < m j ∧
      (m j ^ 2 - n j ^ 2 ≡ 1 [MOD M]) ∧ (m j ≡ 1 [MOD M]) ∧
      2 * m j * n j = (2 * M) ^ (j + 2) * m j)
    (hratio : Tendsto (fun j : ℕ ↦ ((m j ^ 2 - n j ^ 2 : ℕ) : ℝ) /
      ((2 * m j * n j : ℕ) : ℝ)) atTop (𝓝 1))
    {f : ℕ → ℂ} (hf : IsCharacter f) (hphase : AgreesOnProgression M f) :
    f ∈ binaryLimitSet (kernel m n) := by
  obtain ⟨t, ht⟩ := hphase
  let b : ℕ := 2 * M
  let x (j : ℕ) := m j ^ 2 - n j ^ 2
  let y (j : ℕ) := 2 * m j * n j
  let ratio (j : ℕ) : ℝ := (x j : ℝ) / (y j : ℝ)
  let z : ℂ := star (f b) * archimedeanPhase t b
  have hb : 0 < b := Nat.mul_pos (by decide) hM
  have hz : ‖z‖ = 1 := by simp [z, hf.1 b hb, norm_phase]
  have hformula (j : ℕ) :
      kernel m n j f = archimedeanPhase t (ratio j) * z ^ (j + 2) := by
    obtain ⟨hn, hnm, hxmod, hmmod, hy⟩ := hdata j
    obtain ⟨hx, hypos⟩ := leg_pos hn hnm
    have hm := hn.trans hnm
    have hxR : 0 < (x j : ℝ) := Nat.cast_pos.2 hx
    have hyR : 0 < (y j : ℝ) := Nat.cast_pos.2 hypos
    have hmR : 0 < (m j : ℝ) := Nat.cast_pos.2 hm
    have hbR : 0 < (b : ℝ) := Nat.cast_pos.2 hb
    have hyNat : y j = b ^ (j + 2) * m j := hy
    have hyEq : (y j : ℝ) = (b : ℝ) ^ (j + 2) * (m j : ℝ) := by exact_mod_cast hyNat
    have hpx : archimedeanPhase t (x j) =
        archimedeanPhase t (ratio j) * archimedeanPhase t (y j) := by
      rw [← phase_mul t (div_pos hxR hyR).ne' hyR.ne']
      rw [show ratio j * (y j : ℝ) = (x j : ℝ) from div_mul_cancel₀ _ hyR.ne']
    have hpy : archimedeanPhase t (y j) =
        archimedeanPhase t b ^ (j + 2) * archimedeanPhase t (m j) := by
      rw [hyEq, phase_mul t (pow_pos hbR _).ne' hmR.ne', phase_pow]
    have hfy : f (y j) = f b ^ (j + 2) * archimedeanPhase t (m j) := by
      rw [hyNat, hf.2 _ _ (pow_pos hb _) hm, character_pow hf hb, ht _ hm hmmod]
    change f (x j) * star (f (y j)) = _
    rw [ht _ hx hxmod, hpx, hpy, hfy, star_mul, star_pow]
    calc
      _ = archimedeanPhase t (ratio j) *
          ((star (f b) ^ (j + 2) * archimedeanPhase t b ^ (j + 2)) *
            (archimedeanPhase t (m j) * star (archimedeanPhase t (m j)))) := by ring
      _ = _ := by rw [phase_mul_star, mul_one, ← mul_pow]
  have hphaseLimit := tendsto_phase_one t (u := ratio) hratio
  have hdiff : Tendsto (fun j ↦ kernel m n j f - z ^ (j + 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j ↦ ‖archimedeanPhase t (ratio j) - 1‖) ?_ ?_
    · intro j
      have heq : kernel m n j f - z ^ (j + 2) =
          (archimedeanPhase t (ratio j) - 1) * z ^ (j + 2) := by
        rw [hformula, sub_mul, one_mul]
      rw [heq, Complex.norm_mul, Complex.norm_pow, hz, one_pow, mul_one]
    · simpa using (hphaseLimit.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
  have hsum :
      Tendsto (mean (fun j ↦ kernel m n j f)) atTop (𝓝 (if z = 1 then 1 else 0)) := by
    have hlim := hdiff.cesaro_smul.add (tendsto_mean_powers z hz)
    rw [zero_add] at hlim
    refine hlim.congr fun N ↦ ?_
    change mean (fun j ↦ kernel m n j f - z ^ (j + 2)) N + mean (fun j ↦ z ^ (j + 2)) N =
      mean (fun j ↦ kernel m n j f) N
    simp only [mean, Finset.sum_sub_distrib, smul_sub, sub_add_cancel]
  by_cases hz1 : z = 1
  · exact Set.mem_union_right _ (by simpa [unitLimitSet, hz1] using hsum)
  · exact Set.mem_union_left _ (by simpa [hz1] using hsum)

private theorem h2_of_small_bad_set {m n : ℕ → ℕ}
    (hlegal : ∀ j, 0 < n j ∧ n j < m j)
    (σ : Measure (ℕ → ℂ)) [IsFiniteMeasure σ]
    (characters : ∀ᵐ f ∂σ, IsCharacter f)
    (small : σ (binaryLimitSet (kernel m n))ᶜ < σ {fun _ => (1 : ℂ)})
    (K : ℕ → ℕ → ℝ)
    (correlation : ∀ r s : ℕ, 0 < r → 0 < s →
      (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  have hφ (j : ℕ) : Measurable (kernel m n j) := by unfold kernel; fun_prop
  have hnorm : ∀ᵐ f ∂σ, ∀ j, ‖kernel m n j f‖ ≤ 1 := characters.mono fun f hf j ↦ by
    obtain ⟨hr, hs⟩ := leg_pos (hlegal j).1 (hlegal j).2
    simp [kernel, hf.1 _ hr, hf.1 _ hs]
  have htrivial : (fun _ : ℕ ↦ (1 : ℂ)) ∈ unitLimitSet (kernel m n) := by
    simpa [unitLimitSet, kernel] using tendsto_mean_powers (1 : ℂ) (by simp)
  obtain ⟨j, hj⟩ := exists_integral_ne_zero_of_binaryLimit hφ hnorm
    (small.trans_le (measure_mono (Set.singleton_subset_iff.2 htrivial)))
  have hl := leg_pos (hlegal j).1 (hlegal j).2
  have hcorr := correlation _ _ hl.1 hl.2
  refine ⟨m j, n j, (hlegal j).1, (hlegal j).2, lt_of_le_of_ne hcorr.2 ?_⟩
  intro hzero
  apply hj
  unfold kernel
  rw [hcorr.1, ← hzero, Complex.ofReal_zero]

/-- R1.H2 when almost every character agrees on one common progression. -/
theorem h2_of_ae_on_fixed_progression (arithmetic : ArithmeticSpectrum)
    {M : ℕ} (hM : 0 < M)
    (σ : Measure (ℕ → ℂ)) (finite : IsFiniteMeasure σ)
    (atom : 0 < σ {fun _ => (1 : ℂ)})
    (characters : ∀ᵐ f ∂σ, IsCharacter f)
    (localAgreement : ∀ᵐ f ∂σ, AgreesOnProgression M f)
    (K : ℕ → ℕ → ℝ)
    (correlation : ∀ r s : ℕ, 0 < r → 0 < s →
      (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  let _ : IsFiniteMeasure σ := finite
  obtain ⟨m, n, hdata, hratio⟩ := arithmetic M hM
  have hevent : binaryLimitSet (kernel m n) ∈ ae σ :=
    (characters.and localAgreement).mono fun _ hf ↦
      mem_binaryLimitSet_of_agrees hM hdata hratio hf.1 hf.2
  refine h2_of_small_bad_set (fun j ↦ ⟨(hdata j).1, (hdata j).2.1⟩) σ characters ?_ K correlation
  rw [mem_ae_iff.1 hevent]
  exact atom

/-- R1.H2 when almost every character agrees with an archimedean phase on a progression.
The modulus and phase parameter may both depend on the character. -/
theorem h2_of_ae_on_some_progression (arithmetic : ArithmeticSpectrum)
    (σ : Measure (ℕ → ℂ)) (finite : IsFiniteMeasure σ)
    (atom : 0 < σ {fun _ => (1 : ℂ)})
    (characters : ∀ᵐ f ∂σ, IsCharacter f)
    (localAgreement : ∀ᵐ f ∂σ, ∃ M : ℕ, 0 < M ∧ AgreesOnProgression M f)
    (K : ℕ → ℕ → ℝ)
    (correlation : ∀ r s : ℕ, 0 < r → 0 < s →
      (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  classical
  let _ : IsFiniteMeasure σ := finite
  choose m n hdata hratio using fun t : ℕ ↦ arithmetic t.factorial (Nat.factorial_pos t)
  let B (t : ℕ) := binaryLimitSet (kernel (m t) (n t))
  have hBMeas (t : ℕ) : MeasurableSet (B t) := by
    apply measurableSet_binaryLimit
    intro j
    unfold kernel
    fun_prop
  have hevent : ∀ᵐ f ∂σ, ∀ᶠ u in atTop, f ∈ (B u)ᶜ ↔ f ∈ (∅ : Set (ℕ → ℂ)) := by
    filter_upwards [characters, localAgreement] with f hf hloc
    obtain ⟨M, hM, t, ht⟩ := hloc
    refine (eventually_ge_atTop M).mono fun u hu ↦ ?_
    have hnew : AgreesOnProgression u.factorial f :=
      ⟨t, fun a ha hmod ↦ ht a ha (hmod.of_dvd (Nat.dvd_factorial hM hu))⟩
    have hmem : f ∈ B u :=
      mem_binaryLimitSet_of_agrees (Nat.factorial_pos u) (hdata u) (hratio u) hf hnew
    simp [hmem]
  have hlimit : Tendsto (fun t ↦ σ (B t)ᶜ) atTop (𝓝 0) := by
    simpa only [measure_empty] using
      tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := σ) atTop
        MeasurableSet.empty (fun t ↦ (hBMeas t).compl) hevent
  obtain ⟨t, hsmall⟩ := (hlimit.eventually (eventually_lt_nhds atom)).exists
  exact h2_of_small_bad_set (m := m t) (n := n t) (fun j ↦ ⟨(hdata t j).1, (hdata t j).2.1⟩)
    σ characters hsmall K correlation

end OMA.Green23ProgressionSpectrum

#print axioms OMA.Green23ProgressionSpectrum.h2_of_ae_on_fixed_progression
#print axioms OMA.Green23ProgressionSpectrum.h2_of_ae_on_some_progression


/-!
Analytic consequences for the recurrence in Frantzikinakis, Klurman and Moreira,
*Partition regularity of Pythagorean pairs*, §2.1, Theorem 2.2(i),
with coefficients 1 and 2 as in Green23.green_23.R1.H2.
-/

namespace Green23MixedSpectrum

open Filter MeasureTheory
open scoped Topology

abbrev Spectrum := ℕ → ℂ

def Character (f : Spectrum) : Prop :=
  (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
    ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s

abbrev leg₁ (m n : ℕ) := m ^ 2 - n ^ 2
abbrev leg₂ (m n : ℕ) := 2 * m * n

noncomputable def coeff (σ : Measure Spectrum) (r s : ℕ) : ℂ :=
  ∫ f, f r * star (f s) ∂σ

/-- Simultaneous recurrence, with a lower bound on the parameter ratio. -/
def EscapingRecurrence : Prop :=
  ∀ (S : Finset Spectrum), (∀ f ∈ S, Character f) →
    ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ m n : ℕ,
      0 < n ∧ n < m ∧ B * n ≤ m ∧
        ∀ f ∈ S, ‖f (leg₁ m n) - f (leg₂ m n)‖ < ε

/-- Decay of Fourier coefficients outside finite subsets of the discrete
positive rationals. Using the quotient makes the condition independent of
common dilation. -/
def Rajchman (ρ : Measure Spectrum) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset ℚ, ∀ r s : ℕ, 0 < r → 0 < s →
    (r : ℚ) / s ∉ F → ‖coeff ρ r s‖ < ε

/-- The weaker decay required by the large-parameter recurrence. -/
def TailDecay (ρ : Measure Spectrum) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ r s : ℕ, 0 < s →
    B * s < r → ‖coeff ρ r s‖ < ε

theorem Rajchman.tailDecay {ρ : Measure Spectrum} (hρ : Rajchman ρ) : TailDecay ρ := by
  intro ε hε
  obtain ⟨F, hF⟩ := hρ ε hε
  obtain ⟨b, hb⟩ := F.finite_toSet.bddAbove
  obtain ⟨B, hB⟩ := exists_nat_gt b
  refine ⟨B, fun r s hs hratio ↦ hF r s (by omega) hs ?_⟩
  intro hmem
  have hlt : (B : ℚ) < (r : ℚ) / s := by
    apply (lt_div_iff₀ (by exact_mod_cast hs)).2
    exact_mod_cast hratio
  exact (not_lt.mpr (hb hmem)) (hB.trans hlt)

private theorem kernel_measurable (r s : ℕ) :
    Measurable (fun f : Spectrum ↦ f r * star (f s)) := by
  fun_prop

private theorem kernel_norm {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {f : Spectrum} (hf : Character f) : ‖f r * star (f s)‖ = 1 := by
  simp [hf.1 r hr, hf.1 s hs]

private theorem kernel_integrable (μ : Measure Spectrum) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ f ∂μ, Character f) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun f : Spectrum ↦ f r * star (f s)) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' (kernel_measurable r s).aestronglyMeasurable
  filter_upwards [hμ] with f hf
  exact (kernel_norm hr hs hf).le

private theorem kernel_error {x y : ℂ} (hy : ‖y‖ = 1) :
    ‖x * star y - 1‖ = ‖x - y‖ := by
  have hyy : y * star y = 1 := by
    change y * (starRingEnd ℂ) y = 1
    rw [Complex.mul_conj', hy]
    norm_num
  calc
    ‖x * star y - 1‖ = ‖(x - y) * star y‖ := by rw [sub_mul, hyy]
    _ = ‖x - y‖ := by simp [hy]

private theorem first_leg_pos {m n : ℕ} (hnm : n < m) : 0 < leg₁ m n :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hnm (by decide))

private theorem leg_ratio_bound {i m n : ℕ} (hn : 0 < n)
    (hnm : n < m) (hm : (2 * i + 2) * n ≤ m) : i * leg₂ m n < leg₁ m n := by
  have hx := Nat.mul_le_mul_right m hm
  have hy := Nat.mul_lt_mul_of_pos_right hnm hn
  dsimp [leg₁, leg₂]
  apply Nat.lt_sub_of_add_lt
  nlinarith

/-- A single sequence of legal pairs which fixes countably many specified
characters pointwise and along which one-sided Fourier decay applies. -/
theorem exists_recurrent_sequence (recurrence : EscapingRecurrence)
    (u : ℕ → Spectrum) (hu : ∀ i, Character (u i)) :
    ∃ m n : ℕ → ℕ, (∀ i, 0 < n i ∧ n i < m i) ∧
      (∀ i, i * leg₂ (m i) (n i) < leg₁ (m i) (n i)) ∧
      ∀ k, Tendsto (fun i ↦ u k (leg₁ (m i) (n i)) * star (u k (leg₂ (m i) (n i))))
        atTop (𝓝 1) := by
  classical
  have choosePairs (i : ℕ) :=
    recurrence ((Finset.range (i + 1)).image u)
      (by rintro f hf; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf; exact hu k)
      (1 / ((i : ℝ) + 1)) (by positivity) (2 * i + 2)
  choose m n hn hnm hlarge hclose using choosePairs
  refine ⟨m, n, fun i ↦ ⟨hn i, hnm i⟩, fun i ↦ leg_ratio_bound (hn i) (hnm i) (hlarge i), ?_⟩
  intro k
  apply tendsto_iff_norm_sub_tendsto_zero.2
  apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop k] with i hi
  have hn' := hn i
  have hm' := hn'.trans (hnm i)
  have hs : 0 < leg₂ (m i) (n i) := by dsimp [leg₂]; positivity
  rw [kernel_error ((hu k).1 _ hs)]
  exact (hclose i (u k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)).le

private theorem tendsto_tail {ρ : Measure Spectrum} (hρ : TailDecay ρ)
    {r s : ℕ → ℕ} (hs : ∀ i, 0 < s i) (h : ∀ i, i * s i < r i) :
    Tendsto (fun i ↦ coeff ρ (r i) (s i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨B, hB⟩ := hρ ε hε
  filter_upwards [eventually_ge_atTop B] with i hi
  simpa only [dist_zero_right] using
    hB (r i) (s i) (hs i) ((Nat.mul_le_mul_right _ hi).trans_lt (h i))

/-- Bounded convergence upgrades pointwise recurrence on a spectral component
to convergence of its coefficients to its total mass. -/
theorem coeff_tendsto_mass {α : Measure Spectrum} [IsFiniteMeasure α]
    (hα : ∀ᵐ f ∂α, Character f) {r s : ℕ → ℕ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (h : ∀ᵐ f ∂α, Tendsto (fun i ↦ f (r i) * star (f (s i))) atTop (𝓝 1)) :
    Tendsto (fun i ↦ coeff α (r i) (s i)) atTop (𝓝 (α.real Set.univ : ℂ)) := by
  have hi := tendsto_integral_of_dominated_convergence (μ := α) (fun _ ↦ (1 : ℝ))
    (F := fun i (f : Spectrum) ↦ f (r i) * star (f (s i)))
    (f := fun _ ↦ (1 : ℂ))
    (fun i ↦ (kernel_measurable _ _).aestronglyMeasurable)
    (integrable_const 1)
    (fun i ↦ hα.mono fun f hf ↦ (kernel_norm (hr i) (hs i) hf).le) h
  simpa [coeff, integral_const] using hi

private theorem exists_pos_on_sequence (α ρ : Measure Spectrum)
    [IsFiniteMeasure α] [IsFiniteMeasure ρ] [NeZero α]
    (hchar : ∀ᵐ f ∂(α + ρ), Character f) (K : ℕ → ℕ → ℝ)
    (hK : ∀ r s : ℕ, 0 < r → 0 < s → coeff (α + ρ) r s = (K r s : ℂ))
    {m n : ℕ → ℕ} (hlegal : ∀ i, 0 < n i ∧ n i < m i)
    (hpoint : ∀ᵐ f ∂α, Tendsto
      (fun i ↦ f (leg₁ (m i) (n i)) * star (f (leg₂ (m i) (n i)))) atTop (𝓝 1))
    (hR : Tendsto (fun i ↦ coeff ρ (leg₁ (m i) (n i)) (leg₂ (m i) (n i))) atTop (𝓝 0)) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  let r i := leg₁ (m i) (n i)
  let s i := leg₂ (m i) (n i)
  have hr (i : ℕ) : 0 < r i := first_leg_pos (hlegal i).2
  have hs (i : ℕ) : 0 < s i := by
    have hn := (hlegal i).1
    have hm := hn.trans (hlegal i).2
    dsimp [s, leg₂]
    positivity
  obtain ⟨hα, hρ⟩ := ae_add_measure_iff.mp hchar
  have hA := coeff_tendsto_mass hα hr hs hpoint
  have htotal : Tendsto (fun i ↦ (K (r i) (s i) : ℂ)) atTop (𝓝 (α.real Set.univ : ℂ)) := by
    have h := hA.add hR
    rw [add_zero] at h
    apply h.congr
    intro i
    rw [← hK _ _ (hr i) (hs i)]
    exact (integral_add_measure (kernel_integrable α hα (hr i) (hs i))
      (kernel_integrable ρ hρ (hr i) (hs i))).symm
  have hreal : Tendsto (fun i ↦ K (r i) (s i)) atTop (𝓝 (α.real Set.univ)) :=
    Complex.continuous_re.continuousAt.tendsto.comp htotal
  obtain ⟨i, hi⟩ := (hreal.eventually (lt_mem_nhds measureReal_univ_pos)).exists
  exact ⟨m i, n i, (hlegal i).1, (hlegal i).2, hi⟩

/-- The H2 conclusion for the sum of a nonzero countably supported component
and a component with one-sided coefficient decay. -/
theorem exists_pos_of_countable_add_tail (recurrence : EscapingRecurrence)
    (α ρ : Measure Spectrum) [IsFiniteMeasure α] [IsFiniteMeasure ρ] [NeZero α]
    (hchar : ∀ᵐ f ∂(α + ρ), Character f)
    (u : ℕ → Spectrum) (hu : ∀ i, Character (u i)) (hsupp : ∀ᵐ f ∂α, f ∈ Set.range u)
    (hdecay : TailDecay ρ) (K : ℕ → ℕ → ℝ)
    (hK : ∀ r s : ℕ, 0 < r → 0 < s → coeff (α + ρ) r s = (K r s : ℂ)) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  obtain ⟨m, n, hlegal, hlarge, hnear⟩ := exists_recurrent_sequence recurrence u hu
  apply exists_pos_on_sequence α ρ hchar K hK hlegal
  · filter_upwards [hsupp] with f hf
    obtain ⟨k, rfl⟩ := hf
    exact hnear k
  · apply tendsto_tail hdecay _ hlarge
    intro i
    have hn := (hlegal i).1
    have hm := hn.trans (hlegal i).2
    dsimp [leg₂]
    positivity

/-- Positive-coordinate Archimedean characters, leaving the unused zero
coordinate as general as it is in R1.H2. -/
def IsArchimedean (f : Spectrum) : Prop :=
  ∃ t : ℝ, ∀ j : ℕ, 0 < j → f j = (Circle.exp (t * Real.log j) : ℂ)

theorem IsArchimedean.character {f : Spectrum} (h : IsArchimedean f) : Character f := by
  obtain ⟨t, ht⟩ := h
  refine ⟨fun r hr ↦ ?_, fun r s hr hs ↦ ?_⟩
  · rw [ht r hr]
    exact Circle.norm_coe _
  · rw [ht (r * s) (Nat.mul_pos hr hs), ht r hr, ht s hs, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), mul_add, Circle.exp_add, Circle.coe_mul]

private theorem arch_kernel {f : Spectrum} {t : ℝ}
    (ht : ∀ j : ℕ, 0 < j → f j = (Circle.exp (t * Real.log j) : ℂ))
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    f r * star (f s) = (Circle.exp (t * Real.log ((r : ℝ) / s)) : ℂ) := by
  rw [ht r hr, ht s hs, Real.log_div (by positivity) (by positivity), mul_sub, Circle.exp_sub]
  change _ * (starRingEnd ℂ) _ = _
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, div_eq_mul_inv]

/-- A common sequence of strict, distinct-leg configurations whose leg
ratios converge to 1 in the real topology while escaping every finite set
of rational ratios. -/
theorem exists_ratios_tendsto_one :
    ∃ m n : ℕ → ℕ, (∀ i, 0 < n i ∧ n i < m i) ∧
      Tendsto (fun i ↦ (leg₁ (m i) (n i) : ℝ) / leg₂ (m i) (n i)) atTop (𝓝 1) ∧
      ∀ F : Finset ℚ, ∀ᶠ i in atTop,
        (leg₁ (m i) (n i) : ℚ) / leg₂ (m i) (n i) ∉ F := by
  let a : ℝ := 1 + Real.sqrt 2
  have hsqrt := Real.sq_sqrt (x := (2 : ℝ)) (by norm_num)
  have ha : 2 < a := by
    dsimp [a]
    nlinarith [Real.sqrt_nonneg 2]
  have haeq : a ^ 2 - 1 = 2 * a := by dsimp [a]; nlinarith
  let n (i : ℕ) := i + 1
  let m (i : ℕ) := ⌊a * (n i : ℝ)⌋₊ + 1
  let x (i : ℕ) : ℝ := (m i : ℝ) / n i
  have hn (i : ℕ) : 0 < n i := Nat.zero_lt_succ _
  have nx (i : ℕ) : a < x i := by
    apply (lt_div_iff₀ (by exact_mod_cast hn i)).2
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (a * n i)
  have deq (i : ℕ) : n i < m i := by
    have hi : (1 : ℝ) < (m i : ℝ) / n i := lt_trans (by linarith : (1 : ℝ) < a) (nx i)
    rw [one_lt_div (by exact_mod_cast hn i)] at hi
    exact_mod_cast hi
  have hninf : Tendsto (fun i ↦ (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hx : Tendsto x atTop (𝓝 a) := by
    have hf := (tendsto_nat_floor_mul_div_atTop (le_of_lt (show 0 < a by linarith))).comp hninf
    have hinv : Tendsto (fun i ↦ (1 : ℝ) / n i) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    simpa [x, m, add_div, Function.comp_def] using hf.add hinv
  have hformula (i : ℕ) :
      (leg₁ (m i) (n i) : ℝ) / leg₂ (m i) (n i) = (x i ^ 2 - 1) / (2 * x i) := by
    have hle := (Nat.pow_le_pow_left (deq i).le 2)
    have hmi : (m i : ℝ) ≠ 0 := by exact_mod_cast (hn i |>.trans (deq i)).ne'
    have hni : (n i : ℝ) ≠ 0 := by exact_mod_cast (hn i).ne'
    simp only [leg₁, leg₂, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, x]
    field_simp
  have hq : Tendsto (fun i ↦ (leg₁ (m i) (n i) : ℝ) / leg₂ (m i) (n i))
      atTop (𝓝 1) := by
    simp only [hformula]
    have h := ((hx.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).div
      (hx.const_mul 2) (by linarith : 2 * a ≠ 0)
    change Tendsto (fun i ↦ (x i ^ 2 - 1) / (2 * x i)) atTop (𝓝 ((a ^ 2 - 1) / (2 * a))) at h
    simpa only [haeq, div_self (by linarith : 2 * a ≠ 0)] using h
  have hgt (i : ℕ) : 1 < (leg₁ (m i) (n i) : ℝ) / leg₂ (m i) (n i) := by
    rw [hformula, one_lt_div (by linarith [nx i] : 0 < 2 * x i)]
    nlinarith [mul_pos (sub_pos.mpr (nx i)) (by linarith [nx i] : 0 < x i + a - 2)]
  refine ⟨m, n, fun i ↦ ⟨hn i, deq i⟩, hq, ?_⟩
  intro F
  have havoid : ∀ᶠ i in atTop, ∀ q ∈ F,
      (leg₁ (m i) (n i) : ℚ) / leg₂ (m i) (n i) ≠ q := by
    apply (eventually_all_finset F).2
    intro q _
    by_cases hq1 : q = 1
    · subst q
      exact .of_forall fun i hi ↦ (hgt i).ne' (by
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
          congrArg (fun z : ℚ ↦ (z : ℝ)) hi)
    · have hq1' : (1 : ℝ) ≠ (q : ℝ) := by exact_mod_cast (Ne.symm hq1)
      filter_upwards [hq.eventually (eventually_ne_nhds hq1')] with i hi
      intro heq
      apply hi
      simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun z : ℚ ↦ (z : ℝ)) heq
  filter_upwards [havoid] with i hi
  exact fun hmem ↦ hi _ hmem rfl

private theorem arch_tendsto_on_ratios {r s : ℕ → ℕ} (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (hq : Tendsto (fun i ↦ (r i : ℝ) / s i) atTop (𝓝 1)) {f : Spectrum}
    (hf : IsArchimedean f) : Tendsto (fun i ↦ f (r i) * star (f (s i))) atTop (𝓝 1) := by
  obtain ⟨t, ht⟩ := hf
  simp only [arch_kernel ht (hr _) (hs _)]
  have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hq
  have h := (continuous_subtype_val.comp Circle.exp.continuous).continuousAt.tendsto.comp
    (hlog.const_mul t)
  change Tendsto (fun i ↦ (Circle.exp (t * Real.log
    ((r i : ℝ) / s i)) : ℂ)) atTop
    (𝓝 (Circle.exp (t * Real.log 1) : ℂ)) at h
  simpa only [Real.log_one, mul_zero, Circle.exp_zero, Circle.coe_one] using h

private theorem rajchman_tendsto_on_ratios {ρ : Measure Spectrum} (hρ : Rajchman ρ)
    {r s : ℕ → ℕ} (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (hescape : ∀ F : Finset ℚ, ∀ᶠ i in atTop, (r i : ℚ) / s i ∉ F) :
    Tendsto (fun i ↦ coeff ρ (r i) (s i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨F, hF⟩ := hρ ε hε
  filter_upwards [hescape F] with i hi
  simpa only [dist_zero_right] using hF _ _ (hr i) (hs i) hi

/-- The H2 conclusion for every nonzero Archimedean spectral component and a
Rajchman remainder. This includes arbitrary singular continuous measures on
the real parameter of the characters. -/
theorem exists_pos_of_archimedean_add_rajchman (α ρ : Measure Spectrum)
    [IsFiniteMeasure α] [IsFiniteMeasure ρ] [NeZero α]
    (hchar : ∀ᵐ f ∂(α + ρ), Character f) (harch : ∀ᵐ f ∂α, IsArchimedean f)
    (hρ : Rajchman ρ) (K : ℕ → ℕ → ℝ)
    (hK : ∀ r s : ℕ, 0 < r → 0 < s → coeff (α + ρ) r s = (K r s : ℂ)) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  obtain ⟨m, n, hlegal, hnear, hescape⟩ := exists_ratios_tendsto_one
  have hr i : 0 < leg₁ (m i) (n i) := first_leg_pos (hlegal i).2
  have hs i : 0 < leg₂ (m i) (n i) := by
    have hn := (hlegal i).1
    have hm := hn.trans (hlegal i).2
    dsimp [leg₂]
    positivity
  apply exists_pos_on_sequence α ρ hchar K hK hlegal
  · filter_upwards [harch] with f hf
    exact arch_tendsto_on_ratios hr hs hnear hf
  · exact rajchman_tendsto_on_ratios hρ hr hs hescape

private theorem coeff_add (μ ν : Measure Spectrum) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : ∀ᵐ f ∂(μ + ν), Character f) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    coeff (μ + ν) r s = coeff μ r s + coeff ν r s := by
  obtain ⟨hμ, hν⟩ := ae_add_measure_iff.mp hμν
  exact integral_add_measure (kernel_integrable μ hμ hr hs) (kernel_integrable ν hν hr hs)

private theorem exists_pos_of_dominating_sequence (μ ν ρ : Measure Spectrum)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hchar : ∀ᵐ f ∂(μ + ν + ρ), Character f) (K : ℕ → ℕ → ℝ)
    (hK : ∀ r s : ℕ, 0 < r → 0 < s → coeff (μ + ν + ρ) r s = (K r s : ℂ))
    (hmass : ν.real Set.univ < μ.real Set.univ)
    {m n : ℕ → ℕ} (hlegal : ∀ i, 0 < n i ∧ n i < m i)
    (hpoint : ∀ᵐ f ∂μ, Tendsto
      (fun i ↦ f (leg₁ (m i) (n i)) * star (f (leg₂ (m i) (n i)))) atTop (𝓝 1))
    (hR : Tendsto (fun i ↦ coeff ρ (leg₁ (m i) (n i)) (leg₂ (m i) (n i))) atTop (𝓝 0)) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  let r i := leg₁ (m i) (n i)
  let s i := leg₂ (m i) (n i)
  have hr (i : ℕ) : 0 < r i := first_leg_pos (hlegal i).2
  have hs (i : ℕ) : 0 < s i := by
    have hn := (hlegal i).1
    have hm := hn.trans (hlegal i).2
    dsimp [s, leg₂]
    positivity
  have hμν := (ae_add_measure_iff.mp hchar).1
  obtain ⟨hμ, hν⟩ := ae_add_measure_iff.mp hμν
  have hA := (coeff_tendsto_mass hμ hr hs hpoint).add hR
  rw [add_zero] at hA
  have hreal : Tendsto (fun i ↦ (coeff μ (r i) (s i) + coeff ρ (r i) (s i)).re)
      atTop (𝓝 (μ.real Set.univ)) := Complex.continuous_re.continuousAt.tendsto.comp hA
  obtain ⟨i, hi⟩ := (hreal.eventually (lt_mem_nhds hmass)).exists
  have hbound : ‖coeff ν (r i) (s i)‖ ≤ ν.real Set.univ := by
    simpa only [one_mul, coeff] using norm_integral_le_of_norm_le_const
      (hν.mono fun f hf ↦ (kernel_norm (hr i) (hs i) hf).le)
  have hlower := (abs_le.mp ((Complex.abs_re_le_norm _).trans hbound)).1
  have h := hK (r i) (s i) (hr i) (hs i)
  rw [coeff_add _ _ hchar (hr i) (hs i), coeff_add _ _ hμν (hr i) (hs i)] at h
  have heq := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re] at hi heq
  exact ⟨m i, n i, (hlegal i).1, (hlegal i).2, by change 0 < K (r i) (s i); linarith⟩

/-- A positive trivial component, a countably supported component, an arbitrary
Archimedean component, and a Rajchman remainder together satisfy the conclusion
of R1.H2. The two possible choices of sequence control opposite components. -/
theorem exists_pos_of_countable_archimedean_rajchman (recurrence : EscapingRecurrence)
    (τ α β ρ : Measure Spectrum)
    [IsFiniteMeasure τ] [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure ρ] [NeZero τ]
    (hchar : ∀ᵐ f ∂(τ + α + β + ρ), Character f)
    (htrivial : ∀ᵐ f ∂τ, ∀ j : ℕ, 0 < j → f j = 1)
    (u : ℕ → Spectrum) (hu : ∀ i, Character (u i)) (hsupp : ∀ᵐ f ∂α, f ∈ Set.range u)
    (harch : ∀ᵐ f ∂β, IsArchimedean f)
    (hρ : Rajchman ρ) (K : ℕ → ℕ → ℝ)
    (hK : ∀ r s : ℕ, 0 < r → 0 < s → coeff (τ + α + β + ρ) r s = (K r s : ℂ)) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  have hfixed (r s : ℕ → ℕ) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) :
      ∀ᵐ f ∂τ, Tendsto (fun i ↦ f (r i) * star (f (s i))) atTop (𝓝 1) := by
    filter_upwards [htrivial] with f hf
    simpa only [hf _ (hr _), hf _ (hs _), star_one, one_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1))
  have hpos {m n : ℕ → ℕ} (hl : ∀ i, 0 < n i ∧ n i < m i) :
      (∀ i, 0 < leg₁ (m i) (n i)) ∧ ∀ i, 0 < leg₂ (m i) (n i) := by
    refine ⟨fun i ↦ first_leg_pos (hl i).2, fun i ↦ ?_⟩
    have hn := (hl i).1
    have hm := hn.trans (hl i).2
    dsimp [leg₂]
    positivity
  have hτ := measureReal_univ_pos (μ := τ)
  rcases le_total (β.real Set.univ) (α.real Set.univ) with hmass | hmass
  · obtain ⟨m, n, hl, hlarge, hnear⟩ := exists_recurrent_sequence recurrence u hu
    obtain ⟨hr, hs⟩ := hpos hl
    refine exists_pos_of_dominating_sequence (τ + α) β ρ hchar K hK ?_ hl ?_ ?_
    · rw [measureReal_add_apply]
      linarith
    · apply ae_add_measure_iff.mpr
      refine ⟨hfixed _ _ hr hs, ?_⟩
      filter_upwards [hsupp] with f hf
      obtain ⟨k, rfl⟩ := hf
      exact hnear k
    · exact tendsto_tail hρ.tailDecay hs hlarge
  · obtain ⟨m, n, hl, hnear, hescape⟩ := exists_ratios_tendsto_one
    obtain ⟨hr, hs⟩ := hpos hl
    have hσ : τ + β + α + ρ = τ + α + β + ρ := by ac_rfl
    refine exists_pos_of_dominating_sequence (τ + β) α ρ (hσ ▸ hchar) K (hσ ▸ hK) ?_ hl ?_ ?_
    · rw [measureReal_add_apply]
      linarith
    · exact ae_add_measure_iff.mpr
        ⟨hfixed _ _ hr hs, harch.mono fun f hf ↦ arch_tendsto_on_ratios hr hs hnear hf⟩
    · exact rajchman_tendsto_on_ratios hρ hr hs hescape

/-- A nonzero Archimedean component never has cofinite decay on the discrete rational frequency group. -/
theorem not_rajchman_of_archimedean {μ : Measure Spectrum} [IsFiniteMeasure μ] [NeZero μ]
    (harch : ∀ᵐ f ∂μ, IsArchimedean f) : ¬ Rajchman μ := by
  intro hμ
  obtain ⟨m, n, hl, hnear, hescape⟩ := exists_ratios_tendsto_one
  have hr i : 0 < leg₁ (m i) (n i) := first_leg_pos (hl i).2
  have hs i : 0 < leg₂ (m i) (n i) := by
    have hn := (hl i).1
    have hm := hn.trans (hl i).2
    dsimp [leg₂]
    positivity
  have hA := coeff_tendsto_mass (harch.mono fun f hf ↦ hf.character) hr hs
    (harch.mono fun f hf ↦ arch_tendsto_on_ratios hr hs hnear hf)
  have hz := tendsto_nhds_unique hA (rajchman_tendsto_on_ratios hμ hr hs hescape)
  exact (measureReal_univ_ne_zero (μ := μ)) (by exact_mod_cast hz)

/-- The residual hypothesis off the exact trivial-coordinate function of
R1.H2. The countable set can be chosen independently of its enumeration. -/
def MixedOffTrivial (σ : Measure Spectrum) : Prop :=
  ∃ α β ρ : Measure Spectrum,
    σ.restrict ({fun _ : ℕ ↦ (1 : ℂ)} : Set Spectrum)ᶜ = α + β + ρ ∧
    (∃ A : Set Spectrum, A.Countable ∧ ∀ᵐ f ∂α, f ∈ A) ∧
    (∀ᵐ f ∂β, IsArchimedean f) ∧ Rajchman ρ

/-- Exact R1.H2 input and output on measures whose complement of the trivial
atom has the preceding decomposition. -/
theorem h2_of_mixedOffTrivial (recurrence : EscapingRecurrence)
    (σ : Measure (ℕ → ℂ)) (finite : IsFiniteMeasure σ) (atom : 0 < σ {fun _ => (1 : ℂ)})
    (characters : ∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s)
    (hmix : MixedOffTrivial σ) (K : ℕ → ℕ → ℝ)
    (correlation : ∀ r s : ℕ, 0 < r → 0 < s →
      (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n) := by
  let oneChar : Spectrum := fun _ ↦ 1
  let τ := σ.restrict {oneChar}
  have hmeas : MeasurableSet ({oneChar} : Set Spectrum) := measurableSet_singleton _
  let : NeZero τ := ⟨fun h ↦ atom.ne' (Measure.restrict_eq_zero.mp h)⟩
  obtain ⟨α, β, ρ, hsplit, ⟨A, hA, hAae⟩, harch, hρ⟩ := hmix
  have htotal : τ + α + β + ρ = σ := by
    calc
      _ = τ + (α + β + ρ) := by ac_rfl
      _ = _ := by rw [← hsplit]; exact Measure.restrict_add_restrict_compl hmeas
  have hσbound : α + β + ρ ≤ σ := by
    rw [← hsplit]
    exact Measure.restrict_le_self
  have hab : α + β ≤ σ := (Measure.le_add_right (ν' := ρ) le_rfl).trans hσbound
  let : IsFiniteMeasure α := isFiniteMeasure_of_le σ ((Measure.le_add_right le_rfl).trans hab)
  let : IsFiniteMeasure β := isFiniteMeasure_of_le σ ((Measure.le_add_left le_rfl).trans hab)
  let : IsFiniteMeasure ρ := isFiniteMeasure_of_le σ ((Measure.le_add_left le_rfl).trans hσbound)
  have hchar : ∀ᵐ f ∂(τ + α + β + ρ), Character f := by rw [htotal]; exact characters
  have ha := (ae_add_measure_iff.mp (ae_add_measure_iff.mp (ae_add_measure_iff.mp hchar).1).1).2
  let A' := insert oneChar (A ∩ {f : Spectrum | Character f})
  have hA' : A'.Countable := (hA.mono Set.inter_subset_left).insert _
  obtain ⟨u, hu⟩ := hA'.exists_eq_range (Set.insert_nonempty _ _)
  have htriv : Character oneChar := ⟨by simp [oneChar], by simp [oneChar]⟩
  have hu' (i : ℕ) : Character (u i) := by
    have hui : u i ∈ A' := hu ▸ Set.mem_range_self i
    rcases Set.mem_insert_iff.mp hui with heq | hi
    · exact heq ▸ htriv
    · exact hi.2
  have hsupport : ∀ᵐ f ∂α, f ∈ Set.range u := by
    rw [← hu]
    exact hAae.and ha |>.mono fun f hf ↦ Set.mem_insert_of_mem _ hf
  have hτ : ∀ᵐ f ∂τ, ∀ j : ℕ, 0 < j → f j = 1 := by
    filter_upwards [ae_restrict_mem (μ := σ) hmeas] with f hf
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact fun _ _ ↦ rfl
  apply exists_pos_of_countable_archimedean_rajchman recurrence τ α β ρ hchar hτ u hu' hsupport
    harch hρ K
  intro r s hr hs
  rw [htotal]
  exact (correlation r s hr hs).1

#print axioms Rajchman.tailDecay
#print axioms exists_recurrent_sequence
#print axioms coeff_tendsto_mass
#print axioms exists_pos_of_countable_add_tail
#print axioms exists_ratios_tendsto_one
#print axioms exists_pos_of_archimedean_add_rajchman
#print axioms exists_pos_of_countable_archimedean_rajchman
#print axioms not_rajchman_of_archimedean
#print axioms IsArchimedean.character
#print axioms h2_of_mixedOffTrivial

end Green23MixedSpectrum

namespace Green23Research

open MeasureTheory

/-- Exact source definition from `reductions/Green23.green_23.R1.lean`,
namespace `OMA.R_Green23_green_23_R1`. -/
def H2 : Prop :=
  ∀ (σ : Measure (ℕ → ℂ)), IsFiniteMeasure σ → 0 < σ {fun _ => (1 : ℂ)} →
    (∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) →
    ∀ K : ℕ → ℕ → ℝ,
      (∀ r s : ℕ, 0 < r → 0 < s →
        (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) →
      ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n)

/-- Green23.green_23.R1.H2 with one additional, explicitly displayed measure hypothesis.
The remaining hypotheses and the conclusion reproduce the merged R1 definition. -/
def RecurrenceOn (P : Measure (ℕ → ℂ) → Prop) : Prop :=
  ∀ (σ : Measure (ℕ → ℂ)), IsFiniteMeasure σ → 0 < σ {fun _ => (1 : ℂ)} →
    (∀ᵐ f ∂σ, (∀ r : ℕ, 0 < r → ‖f r‖ = 1) ∧
      ∀ r s : ℕ, 0 < r → 0 < s → f (r * s) = f r * f s) →
    P σ →
    ∀ K : ℕ → ℕ → ℝ,
      (∀ r s : ℕ, 0 < r → 0 < s →
        (∫ f, f r * star (f s) ∂σ) = (K r s : ℂ) ∧ 0 ≤ K r s) →
      ∃ m n : ℕ, 0 < n ∧ n < m ∧ 0 < K (m ^ 2 - n ^ 2) (2 * m * n)

theorem h2_iff_recurrence_on_true : H2 ↔ RecurrenceOn (fun _ => True) :=
  ⟨fun h σ finite atom characters _ => h σ finite atom characters,
    fun h σ finite atom characters => h σ finite atom characters trivial⟩

theorem recurrence_atomic_majority :
    RecurrenceOn (fun σ => σ (OMA.Green23Atomic.pointAtoms σ)ᶜ <
      σ (OMA.Green23Atomic.pointAtoms σ)) :=
  OMA.Green23Atomic.h2_of_atomic_majority joint_finite

theorem recurrence_pure_point :
    RecurrenceOn (fun σ => σ (OMA.Green23Atomic.pointAtoms σ)ᶜ = 0) :=
  OMA.Green23Atomic.h2_of_pure_point joint_finite

theorem recurrence_finite_primes :
    RecurrenceOn (fun σ => ∀ᵐ f ∂σ, ∃ M : ℕ, 0 < M ∧
      OMA.Green23ValuationSpectrum.PrimeSupported M f) :=
  OMA.Green23ValuationSpectrum.h2_of_ae_finite_prime_support Green23FinitePrimes.power_six_pairs

theorem recurrence_small_exceptional_prime_support (M : ℕ) (hM : 0 < M) :
    RecurrenceOn (fun σ => σ {f | OMA.Green23ValuationSpectrum.PrimeSupported M f}ᶜ <
      σ {fun _ => (1 : ℂ)}) := by
  intro σ finite _ characters small K corr
  exact OMA.Green23ValuationSpectrum.h2_of_small_outside_prime_support
    Green23FinitePrimes.power_six_pairs hM σ finite characters small K corr

theorem escaping_recurrence : Green23MixedSpectrum.EscapingRecurrence :=
  joint_finite_far

theorem recurrence_mixed_off_trivial : RecurrenceOn Green23MixedSpectrum.MixedOffTrivial :=
  Green23MixedSpectrum.h2_of_mixedOffTrivial escaping_recurrence

theorem recurrence_progression_twists :
    RecurrenceOn (fun σ => ∀ᵐ f ∂σ, ∃ M : ℕ, 0 < M ∧
      OMA.Green23ProgressionSpectrum.AgreesOnProgression M f) :=
  OMA.Green23ProgressionSpectrum.h2_of_ae_on_some_progression Green23LocalPairs.local_arch_pairs

#print axioms recurrence_atomic_majority
#print axioms h2_iff_recurrence_on_true
#print axioms recurrence_pure_point
#print axioms recurrence_finite_primes
#print axioms recurrence_small_exceptional_prime_support
#print axioms escaping_recurrence
#print axioms recurrence_mixed_off_trivial
#print axioms recurrence_progression_twists

end Green23Research
