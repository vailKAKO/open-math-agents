import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R1
import Mathlib

/-! A counterexample to hypothesis H2 of the first reduction of the higher-dimensional
variant of Erdős 657. The two-ray construction and the collision encoding were given
by @perturbedmuffin in the parent problem's notes on 2026-11-30 at 07:06 UTC.
The definition of H2 is copied from the merged reduction at main 737b68c2492fc0124772d9ab460be55053e24f32,
source Git blob b4c9f1c865a9bfc5222f84a976ae848b765f517c. -/

namespace Kako.Geometry.Falsification657

open Filter Finset
open scoped EuclideanGeometry Classical

def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ t : ℕ, ∃ N : ℕ, ∀ A : Finset (ℝ^k),
  N ≤ A.card → (A : Set (ℝ^k)).IsIsoscelesFree →
    let F := fun d : ℝ => A.offDiag.filter fun e => dist e.1 e.2 = d
    t * (∑ d ∈ distanceSet A, (((F d) ×ˢ (F d)).filter fun p =>
      ¬ (p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1)).card) ≤ A.card ^ 3

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Edge := Plane × Plane
private abbrev EdgePair := Edge × Edge

private noncomputable def edges (A : Finset Plane) (d : ℝ) : Finset Edge :=
  A.offDiag.filter fun e => dist e.1 e.2 = d

private def differentDirections (p : EdgePair) : Prop :=
  ¬ (p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1)

private noncomputable def collisions (A : Finset Plane) (d : ℝ) : Finset EdgePair :=
  ((edges A d) ×ˢ (edges A d)).filter fun p =>
    ¬ (p.1.1 - p.1.2 = p.2.1 - p.2.2 ∨ p.1.1 - p.1.2 = p.2.2 - p.2.1)

private noncomputable def collisionCount (A : Finset Plane) : ℕ :=
  ∑ d ∈ distanceSet A, (collisions A d).card

private theorem refute_of_family (A : ℕ → Finset Plane)
    (hcard : ∀ m, (A m).card = 4*m)
    (hfree : ∀ m, (A m : Set Plane).IsIsoscelesFree)
    (hcount : ∀ m, m^3 ≤ collisionCount (A m)) : ¬ H2 := by
  intro h
  obtain ⟨N, hN⟩ := h 2 (by decide) 65
  have hn : N ≤ (A (N+1)).card := by rw [hcard]; omega
  have hu := hN (A (N+1)) hn (hfree _)
  change 65 * collisionCount (A (N+1)) ≤ (A (N+1)).card ^ 3 at hu
  rw [hcard, mul_pow] at hu
  have hlow := hcount (N+1)
  have hpos : 0 < (N+1)^3 := by positivity
  norm_num at hu
  omega

private noncomputable def offset (m : ℕ) : ℝ := ((2*m : ℕ) : ℝ) + Real.sqrt 2
private noncomputable def radius (m i : ℕ) : ℝ := Real.sqrt (offset m + i)

private theorem offset_pos (m : ℕ) : 0 < offset m := by
  unfold offset
  positivity

private theorem radius_pos (m i : ℕ) : 0 < radius m i := by
  unfold radius
  have := offset_pos m
  positivity

private theorem radius_sq (m i : ℕ) : radius m i ^ 2 = offset m + i := by
  apply Real.sq_sqrt
  have := offset_pos m
  positivity

private theorem radius_mono (m : ℕ) : Monotone (radius m) := by
  intro i j hij
  apply Real.sqrt_le_sqrt
  gcongr

private theorem radius_eq_iff {m i j : ℕ} : radius m i = radius m j ↔ i = j := by
  refine ⟨fun h => ?_, congrArg (radius m)⟩
  have e := congrArg (fun x : ℝ => x^2) h
  simp only [radius_sq] at e
  exact_mod_cast (add_left_cancel e)

private theorem offset_add_irrational (m i : ℕ) : Irrational (offset m + i) :=
  (irrational_sqrt_two.natCast_add (2*m)).add_natCast i

private theorem midpoint_eq {m i j l : ℕ}
    (hm : radius m j + radius m l = 2 * radius m i) : j = l := by
  have hsq : (radius m j - radius m l)^2 = 2 * ((j : ℝ) + l - 2*i) := by
    nlinarith only [radius_sq m i, radius_sq m j, radius_sq m l,
      congrArg (fun x : ℝ => x^2) hm]
  have hprod : (j : ℝ) - l = 2 * radius m i * (radius m j - radius m l) := by
    calc
      (j : ℝ) - l = radius m j ^ 2 - radius m l ^ 2 := by rw [radius_sq, radius_sq]; ring
      _ = (radius m j + radius m l) * (radius m j - radius m l) := by ring
      _ = _ := by rw [hm]
  have hidentity : ((j : ℝ)-l)^2 = (offset m+i) * (8*((j : ℝ)+l-2*i)) := by
    calc
      ((j : ℝ)-l)^2 = (2*radius m i*(radius m j-radius m l))^2 := congrArg (fun x : ℝ => x^2) hprod
      _ = 4 * radius m i ^ 2 * (radius m j - radius m l)^2 := by ring
      _ = _ := by rw [radius_sq, hsq]; ring
  let d : ℤ := 8*((j : ℤ)+l-2*i)
  let n : ℤ := ((j : ℤ)-l)^2
  have hc : (n : ℝ) = (offset m+i)*(d : ℝ) := by simpa [n, d] using hidentity
  by_cases hd : (d : ℝ) = 0
  · have hn : ((j : ℝ)-l)^2 = 0 := by simpa [n, hd] using hc
    exact_mod_cast (sub_eq_zero.mp (sq_eq_zero_iff.mp hn))
  · exact False.elim ((offset_add_irrational m i).ne_rational n d ((eq_div_iff hd).2 hc.symm))

private theorem same_lt_cross (m i j l : ℕ) (hj : j < 2*m) :
    (radius m i - radius m j)^2 < radius m i ^ 2 + radius m l ^ 2 := by
  have hprod : radius m 0 ^ 2 ≤ radius m i * radius m j := by
    rw [pow_two]
    apply mul_le_mul (radius_mono m (Nat.zero_le i)) (radius_mono m (Nat.zero_le j))
      (radius_pos m 0).le (radius_pos m i).le
  rw [radius_sq] at hprod
  have hbase : ((2*m : ℕ) : ℝ) < offset m := by unfold offset; simp
  have hj' : (j : ℝ) < ((2*m : ℕ) : ℝ) := by exact_mod_cast hj
  nlinarith only [radius_sq m j, radius_sq m l, hprod, hbase, hj', (Nat.cast_nonneg l : (0:ℝ) ≤ l),
    (offset_pos m)]

private noncomputable def pt (m : ℕ) (axis : Bool) (i : ℕ) : Plane :=
  WithLp.toLp 2 (if axis then ![0, radius m i] else ![radius m i, 0])

private theorem pt_eq_iff {m i j : ℕ} {a b : Bool} :
    pt m a i = pt m b j ↔ a = b ∧ i = j := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  cases a <;> cases b <;>
    simp_all [pt, radius_eq_iff, (radius_pos m i).ne']

private theorem pt_dist_sq (m i j : ℕ) (a b : Bool) :
    dist (pt m a i) (pt m b j) ^ 2 =
      if a = b then (radius m i - radius m j)^2 else radius m i^2 + radius m j^2 := by
  cases a <;> cases b <;>
    simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, pt, sq_abs, add_comm]


private theorem pinned (m : ℕ) (a b c : Bool) (i j l : ℕ) (hj : j < 2*m) (hl : l < 2*m)
    (h : dist (pt m a i) (pt m b j) = dist (pt m a i) (pt m c l)) :
    pt m b j = pt m c l := by
  have hs := congrArg (fun d : ℝ => d^2) h
  rw [pt_dist_sq, pt_dist_sq] at hs
  by_cases hab : a = b
  · by_cases hac : a = c
    · rw [if_pos hab, if_pos hac] at hs
      apply pt_eq_iff.2
      refine ⟨hab.symm.trans hac, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
      · exact radius_eq_iff.mp (by linarith only [he] : radius m j = radius m l)
      · exact midpoint_eq (m := m) (i := i) (by linarith only [he])
    · rw [if_pos hab, if_neg hac] at hs
      exact False.elim ((same_lt_cross m i j l hj).ne hs)
  · by_cases hac : a = c
    · rw [if_neg hab, if_pos hac] at hs
      exact False.elim ((same_lt_cross m i l j hl).ne hs.symm)
    · rw [if_neg hab, if_neg hac] at hs
      apply pt_eq_iff.2
      refine ⟨by cases a <;> cases b <;> cases c <;> simp_all, ?_⟩
      simp only [radius_sq] at hs
      exact_mod_cast (show (j : ℝ) = l by linarith only [hs])

private noncomputable def family (m : ℕ) : Finset Plane :=
  ((univ : Finset Bool) ×ˢ range (2*m)).image fun p => pt m p.1 p.2

private theorem family_card (m : ℕ) : (family m).card = 4*m := by
  unfold family
  rw [card_image_of_injective]
  · simp [card_product]
    omega
  · intro x y h
    exact Prod.ext (pt_eq_iff.mp h).1 (pt_eq_iff.mp h).2

private theorem point_mem (m : ℕ) (b : Bool) (i : ℕ) (hi : i < 2*m) :
    pt m b i ∈ family m :=
  mem_image.mpr ⟨(b,i), mem_product.mpr ⟨mem_univ _, mem_range.mpr hi⟩, rfl⟩

private theorem mem_family {m : ℕ} {p : Plane} (hp : p ∈ family m) :
    ∃ b i, i < 2*m ∧ pt m b i = p := by
  obtain ⟨⟨b,i⟩, h, rfl⟩ := mem_image.mp hp
  exact ⟨b, i, mem_range.mp (mem_product.mp h).2, rfl⟩

private theorem family_pinned {m : ℕ} {x y z : Plane}
    (hx : x ∈ family m) (hy : y ∈ family m) (hz : z ∈ family m)
    (h : dist x y = dist x z) : y = z := by
  obtain ⟨a, i, -, rfl⟩ := mem_family hx
  obtain ⟨b, j, hj, rfl⟩ := mem_family hy
  obtain ⟨c, l, hl, rfl⟩ := mem_family hz
  exact pinned m a b c i j l hj hl h

private theorem family_free (m : ℕ) : (family m : Set Plane).IsIsoscelesFree := by
  intro x hx y hy z hz hxy hyz hxz hiso
  rcases hiso with h | h | h
  · exact hxz (family_pinned hy hx hz ((dist_comm y x).trans h))
  · exact hxy (family_pinned hz hy hx ((dist_comm z y).trans h)).symm
  · exact hyz (family_pinned hx hz hy ((dist_comm x z).trans h)).symm


private abbrev Triple (m : ℕ) := Fin m × Fin m × Fin m

private noncomputable def encode (m : ℕ) (q : Triple m) : EdgePair :=
  let k := q.1.val
  let j := q.2.1.val
  let b := q.2.2.val + 1
  ((pt m false (k+b), pt m true j), (pt m false k, pt m true (j+b)))

private theorem encode_injective (m : ℕ) : Function.Injective (encode m) := by
  rintro ⟨k,j,a⟩ ⟨k',j',a'⟩ h
  have hk : pt m false k = pt m false k' := congrArg (fun p : EdgePair => p.2.1) h
  have hj : pt m true j = pt m true j' := congrArg (fun p : EdgePair => p.1.2) h
  have ha : pt m false (k.val+(a.val+1)) = pt m false (k'.val+(a'.val+1)) :=
    congrArg (fun p : EdgePair => p.1.1) h
  have ek := (pt_eq_iff.mp hk).2
  have ej := (pt_eq_iff.mp hj).2
  have ea := (pt_eq_iff.mp ha).2
  apply Prod.ext (Fin.ext ek)
  apply Prod.ext (Fin.ext ej)
  apply Fin.ext
  show a.val = a'.val
  change k.val + (a.val + 1) = k'.val + (a'.val + 1) at ea
  omega

private theorem cross_offDiag {m i j : ℕ} (hi : i < 2*m) (hj : j < 2*m) :
    (pt m false i, pt m true j) ∈ (family m).offDiag :=
  mem_offDiag.mpr ⟨point_mem m false i hi, point_mem m true j hj, by simp [pt_eq_iff]⟩

private theorem cross_equal (m k j b : ℕ) :
    dist (pt m false (k+b)) (pt m true j) = dist (pt m false k) (pt m true (j+b)) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [pt_dist_sq, radius_sq]
  ring

private theorem cross_directions (m k j a : ℕ) :
    differentDirections ((pt m false (k+(a+1)), pt m true j), (pt m false k, pt m true (j+(a+1)))) := by
  rintro (h | h)
  · have hz := congrArg (fun p : Plane => p 0) h
    have hrad : radius m (k+(a+1)) = radius m k := by simpa [pt] using hz
    have := radius_eq_iff.mp hrad
    omega
  · have hz := congrArg (fun p : Plane => p 0) h
    have hrad : radius m (k+(a+1)) = -(radius m k) := by simpa [pt] using hz
    linarith only [hrad, radius_pos m (k+(a+1)), radius_pos m k]

private noncomputable def lengthKey (p : EdgePair) : ℝ := dist p.1.1 p.1.2

private theorem encode_eligible (m : ℕ) (q : Triple m) :
    lengthKey (encode m q) ∈ distanceSet (family m) ∧
    encode m q ∈ collisions (family m) (lengthKey (encode m q)) := by
  obtain ⟨k,j,a⟩ := q
  have hk := k.isLt
  have hj := j.isLt
  have ha := a.isLt
  have h1 := cross_offDiag (m := m) (i := k.val+(a.val+1)) (j := j.val) (by omega) (by omega)
  have h2 := cross_offDiag (m := m) (i := k.val) (j := j.val+(a.val+1)) (by omega) (by omega)
  refine ⟨mem_image.mpr ⟨_, h1, rfl⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h1, rfl⟩,
      mem_filter.mpr ⟨h2, ?_⟩⟩, ?_⟩⟩
  · exact (cross_equal m k j (a.val+1)).symm
  · exact cross_directions m k j a

/-- Distinct supplied objects contribute separately to their eligible fibers. -/
private theorem card_le_sum_fiber_cards {α κ ι : Type*} [Fintype ι] [DecidableEq κ]
    (D : Finset κ) (fiber : κ → Finset α) (key : α → κ) (f : ι → α)
    (hinj : Function.Injective f) (hkey : ∀ i, key (f i) ∈ D)
    (hmem : ∀ i, f i ∈ fiber (key (f i))) :
    Fintype.card ι ≤ ∑ d ∈ D, (fiber d).card := by
  classical
  let s : Finset α := univ.map ⟨f, hinj⟩
  have hd : s.image key ⊆ D := by
    intro d hd
    rcases mem_image.mp hd with ⟨x, hx, rfl⟩
    rcases mem_map.mp hx with ⟨i, _, rfl⟩
    exact hkey i
  calc
    Fintype.card ι = s.card := by simp [s]
    _ = ∑ d ∈ s.image key, (s.filter (fun x => key x = d)).card :=
      Finset.card_eq_sum_card_image key s
    _ ≤ ∑ d ∈ s.image key, (fiber d).card := by
      apply sum_le_sum
      intro d _
      apply card_le_card
      intro x hx
      obtain ⟨hs, he⟩ := mem_filter.mp hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hs
      exact he ▸ hmem i
    _ ≤ ∑ d ∈ D, (fiber d).card := sum_le_sum_of_subset hd


private theorem family_count (m : ℕ) : m^3 ≤ collisionCount (family m) := by
  have h := card_le_sum_fiber_cards (distanceSet (family m)) (collisions (family m))
    lengthKey (encode m) (encode_injective m) (fun q => (encode_eligible m q).1)
    (fun q => (encode_eligible m q).2)
  simpa [Triple, Fintype.card_prod, pow_succ, mul_assoc, collisionCount] using h

/-- The registered small nonparallel-collision bound fails in dimension two. -/
theorem not_H2 : ¬ H2 :=
  refute_of_family family family_card family_free family_count


end Kako.Geometry.Falsification657

theorem OMA.disproof : ¬ (OMA.R_Erdos657_erdos_657_variants_higher_dim_R1.H2) := by
  exact Kako.Geometry.Falsification657.not_H2

#print axioms OMA.disproof
