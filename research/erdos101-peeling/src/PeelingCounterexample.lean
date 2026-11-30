import OMAReductions.R_Erdos101_erdos_101_R37_H2_R2_H2_R1

/-!
# A finite counterexample to four-partite minimum-degree peeling

This witness refutes the precise H1 of the merged Erdos101 R37 peeling reduction.
It uses five disjoint bands of lines. The first four bands force a private
point on each line and the remaining band falls below the required count.
-/

namespace Erdos101Peeling

abbrev Label := Fin 5 × Fin 80 × Fin 80

def ordinate (s : Label) (x : ℕ) : ℕ :=
  100000 * s.1.val + 100 * s.2.2.val + s.2.1.val * x

def track (i : Fin 4) (g : Fin 5) : ℕ :=
  100 * i.val + if g.val = i.val then 1 else 0

theorem track_bounds (i : Fin 4) (g : Fin 5) :
    100 * i.val ≤ track i g ∧ track i g ≤ 100 * i.val + 1 := by
  unfold track
  split <;> omega

theorem track_le (i : Fin 4) (g : Fin 5) : track i g ≤ 301 := by
  have h := (track_bounds i g).2
  omega

theorem ordinate_band (s : Label) {x : ℕ} (hx : x ≤ 301) :
    100000 * s.1.val ≤ ordinate s x ∧ ordinate s x < 100000 * (s.1.val + 1) := by
  have ha : s.2.1.val ≤ 79 := by omega
  have hp := Nat.mul_le_mul ha hx
  unfold ordinate
  constructor <;> omega

theorem band_eq {g g' y : ℕ}
    (hg : 100000 * g ≤ y ∧ y < 100000 * (g + 1))
    (hg' : 100000 * g' ≤ y ∧ y < 100000 * (g' + 1)) : g = g' := by
  omega

theorem line_label_eq_of_private_ordinate {s t : Label} (i : Fin 4)
    (hs : s.1.val = i.val)
    (h : ordinate s (100 * i.val + 1) = ordinate t (100 * i.val + 1)) : s = t := by
  have hx : 100 * i.val + 1 ≤ 301 := by omega
  have hband := ordinate_band s hx
  rw [h, hs] at hband
  have hg : s.1 = t.1 := Fin.ext (hs.trans (band_eq hband (ordinate_band t hx)))
  have slope (u : Label) : ordinate u (100 * i.val + 1) % 100 = u.2.1.val := by
    have hu : u.2.1.val < 100 := by omega
    have e : ordinate u (100 * i.val + 1) =
        100 * (1000 * u.1.val + u.2.2.val + u.2.1.val * i.val) + u.2.1.val := by
      unfold ordinate
      ring
    rw [e]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hu]
  have ha : s.2.1 = t.2.1 :=
    Fin.ext ((slope s).symm.trans ((congrArg (· % 100) h).trans (slope t)))
  have hb : s.2.2 = t.2.2 := by
    apply Fin.ext
    simp only [ordinate, hg, ha] at h
    omega
  exact Prod.ext hg (Prod.ext ha hb)

theorem regular_track_ordinate (s : Label) (i : Fin 4) :
    ∃ k < (320 : ℕ), ordinate s (100 * i.val) = 100000 * s.1.val + 100 * k := by
  refine ⟨s.2.2.val + s.2.1.val * i.val, ?_, ?_⟩
  · have ha : s.2.1.val ≤ 79 := by omega
    have hi : i.val ≤ 3 := by omega
    have hp := Nat.mul_le_mul ha hi
    omega
  · unfold ordinate
    ring

open EuclideanGeometry

def point (x y : ℝ) : ℝ² := !₂[x, y]

@[simp] theorem point_zero (x y : ℝ) : point x y 0 = x := by simp [point]
@[simp] theorem point_one (x y : ℝ) : point x y 1 = y := by simp [point]

noncomputable def graphLine (slope intercept : ℝ) : AffineSubspace ℝ ℝ² :=
  line[ℝ, point 0 intercept, point 1 (intercept + slope)]

theorem mem_graphLine (p : ℝ²) (m b : ℝ) : p ∈ graphLine m b ↔ p 1 = b + m * p 0 := by
  let u := point 0 b
  let v := point 1 (b + m)
  have hcoord (t : ℝ) (i : Fin 2) :
      AffineMap.lineMap u v t i = t * (v i - u i) + u i := by
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  change _ ∈ line[ℝ, u, v] ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    have hx := congrArg (fun q : ℝ² => q 0) ht
    have hy := congrArg (fun q : ℝ² => q 1) ht
    simp [hcoord, u, v] at hx hy
    rw [← hx, ← hy]
    ring
  · intro hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp [hcoord, u, v]
    · simp [hcoord, u, v]
      linarith

theorem graphLine_injective {m b m' b' : ℝ}
    (h : graphLine m b = graphLine m' b') : m = m' ∧ b = b' := by
  have hpoint (x : ℝ) : point x (b + m * x) ∈ graphLine m' b' := by
    rw [← h, mem_graphLine]
    simp
  have h0 := (mem_graphLine _ _ _).mp (hpoint 0)
  have h1 := (mem_graphLine _ _ _).mp (hpoint 1)
  simp at h0 h1
  exact ⟨by linarith, h0⟩

open Finset EuclideanGeometry
open scoped Classical

theorem mergedConsumer
    (hpeel : OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H1)
    (hsparse : OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H2) :
    OMA.R_Erdos101_erdos_101_R37_H2_R2.H2 :=
  OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.main hpeel hsparse

theorem contradiction_of_private_points
    (B : Fin 4 → Finset ℝ²) (A base : Finset (AffineSubspace ℝ ℝ²))
    (hBcard : ∀ i, (B i).card ≤ 7680)
    (hBdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (htrace : ∀ L ∈ A, ∀ i, ((B i).filter (fun p => p ∈ L)).card = 1)
    (hAcard : A.card = 32000) (hbase : base.card ≤ 6400)
    (hprivate : ∀ L ∈ A, L ∉ base → ∃ (i : Fin 4) (p : ℝ²),
      p ∈ B i ∧ p ∈ L ∧ ∀ L' ∈ A, p ∈ L' → L' = L) :
    ¬ OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H1 := by
  classical
  intro hpeel
  obtain ⟨U, A', hU, hsub, hUtrace, hAlarge, _, hdeg⟩ :=
    hpeel (5 / 9216 : ℝ) 7680 B A (by norm_num) (by norm_num)
      (by decide) hBcard hBdisj htrace (by rw [hAcard]; norm_num)
  have hcore : A' ⊆ base := by
    intro L hL
    by_contra hnbase
    obtain ⟨i, p, hpB, hpL, hpunique⟩ := hprivate L (hsub hL) hnbase
    obtain ⟨q, hq⟩ := card_pos.mp (by rw [hUtrace L hL i]; decide :
      0 < ((U i).filter (fun x => x ∈ L)).card)
    have hqB := hU i (mem_filter.mp hq).1
    have hqL := (mem_filter.mp hq).2
    have hpq : p = q := by
      obtain ⟨z, hz⟩ := card_eq_one.mp (htrace L (hsub hL) i)
      have hpz : p ∈ (B i).filter (fun x => x ∈ L) := mem_filter.mpr ⟨hpB, hpL⟩
      have hqz : q ∈ (B i).filter (fun x => x ∈ L) := mem_filter.mpr ⟨hqB, hqL⟩
      rw [hz] at hpz hqz
      exact (mem_singleton.mp hpz).trans (mem_singleton.mp hqz).symm
    have hpU : p ∈ U i := hpq ▸ (mem_filter.mp hq).1
    have hupper : ((A'.filter (fun K => p ∈ K)).card : ℝ) ≤ 1 := by
      exact_mod_cast (show (A'.filter (fun K => p ∈ K)).card ≤ 1 from
        (card_le_card (t := {L}) (fun K hK =>
          mem_singleton.mpr (hpunique K (hsub (mem_filter.mp hK).1) (mem_filter.mp hK).2))).trans_eq
            (card_singleton L))
    have hpdeg := hdeg i p hpU
    norm_num at hpdeg
    linarith
  have hupper : A'.card ≤ 6400 := (card_le_card hcore).trans hbase
  norm_num at hAlarge
  omega

open Finset EuclideanGeometry
open scoped Classical BigOperators

def natPoint (x y : ℕ) : ℝ² := point x y

noncomputable def selectedLine (s : Label) : AffineSubspace ℝ ℝ² :=
  graphLine s.2.1.val (ordinate s 0)

theorem natPoint_mem_selectedLine (s : Label) (x y : ℕ) :
    natPoint x y ∈ selectedLine s ↔ y = ordinate s x := by
  simp only [selectedLine, mem_graphLine, natPoint, point_one, point_zero,
    ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_inj]
  simp [ordinate]

theorem selectedLine_injective : Function.Injective selectedLine := by
  intro s t h
  obtain ⟨hslope, hintercept⟩ := graphLine_injective h
  have ha : s.2.1.val = t.2.1.val := by exact_mod_cast hslope
  have h0 : ordinate s 0 = ordinate t 0 := by exact_mod_cast hintercept
  have hbandT : 100000 * t.1.val ≤ ordinate s 0 ∧
      ordinate s 0 < 100000 * (t.1.val + 1) := by
    rw [h0]
    exact ordinate_band t (by decide)
  have hg := band_eq (ordinate_band s (x := 0) (by decide)) hbandT
  have hb : s.2.2.val = t.2.2.val := by
    simp only [ordinate, hg, Nat.mul_zero, Nat.add_zero] at h0
    omega
  exact Prod.ext (Fin.ext hg) (Prod.ext (Fin.ext ha) (Fin.ext hb))

-- The finite populations are used through image and cardinality lemmas.
@[irreducible] noncomputable def finiteImage {α β : Type} [Fintype α]
    (f : α → β) : Finset β :=
  Finset.univ.image f

theorem mem_finiteImage {α β : Type} [Fintype α] (f : α → β) (b : β) :
    b ∈ finiteImage f ↔ ∃ a : α, f a = b := by
  rw [finiteImage, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

theorem finiteImage_card_le {α β : Type} [Fintype α] (f : α → β) :
    (finiteImage f).card ≤ Fintype.card α := by
  rw [finiteImage, ← Finset.card_univ]
  exact Finset.card_image_le

theorem finiteImage_card_of_injective {α β : Type} [Fintype α] {f : α → β}
    (hf : Function.Injective f) : (finiteImage f).card = Fintype.card α := by
  rw [finiteImage, Finset.card_image_of_injective _ hf, Finset.card_univ]

noncomputable def allLines : Finset (AffineSubspace ℝ ℝ²) :=
  finiteImage selectedLine

noncomputable def baseLines : Finset (AffineSubspace ℝ ℝ²) :=
  finiteImage (fun uv : Fin 80 × Fin 80 => selectedLine (4, uv))

theorem mem_allLines {L : AffineSubspace ℝ ℝ²} :
    L ∈ allLines ↔ ∃ s : Label, selectedLine s = L :=
  mem_finiteImage selectedLine L

theorem baseLine_mem (uv : Fin 80 × Fin 80) : selectedLine (4, uv) ∈ baseLines :=
  (mem_finiteImage (fun v : Fin 80 × Fin 80 => selectedLine (4, v)) _).mpr ⟨uv, rfl⟩

theorem allLines_card : allLines.card = 32000 := by
  have h := finiteImage_card_of_injective selectedLine_injective
  simpa [allLines, Fintype.card_prod] using h

theorem baseLines_card_le : baseLines.card ≤ 6400 := by
  have h := finiteImage_card_le (fun uv : Fin 80 × Fin 80 => selectedLine (4, uv))
  simpa [baseLines, Fintype.card_prod] using h

noncomputable def bandPoints (i : Fin 4) (g : Fin 5) : Finset ℝ² :=
  if g.val = i.val then
    finiteImage (fun uv : Fin 80 × Fin 80 => natPoint (track i g) (ordinate (g, uv) (track i g)))
  else
    (Finset.range 320).image (fun k => natPoint (track i g) (100000 * g.val + 100 * k))

noncomputable def parts (i : Fin 4) : Finset ℝ² :=
  Finset.univ.biUnion (bandPoints i)

theorem mem_private_track {i : Fin 4} {g : Fin 5} {p : ℝ²} (h : g.val = i.val) :
    p ∈ bandPoints i g ↔
      ∃ uv : Fin 80 × Fin 80, natPoint (track i g) (ordinate (g, uv) (track i g)) = p := by
  rw [bandPoints, if_pos h]
  exact mem_finiteImage _ p

theorem bandPoints_mem_ordinate {i : Fin 4} {g : Fin 5} {p : ℝ²}
    (hp : p ∈ bandPoints i g) :
    ∃ y : ℕ, p = natPoint (track i g) y ∧
      100000 * g.val ≤ y ∧ y < 100000 * (g.val + 1) := by
  by_cases h : g.val = i.val
  · obtain ⟨uv, rfl⟩ := (mem_private_track h).mp hp
    exact ⟨_, rfl, ordinate_band (g, uv) (track_le i g)⟩
  · simp only [bandPoints, if_neg h] at hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    have hk' := Finset.mem_range.mp hk
    exact ⟨_, rfl, by omega, by omega⟩

theorem parts_card_le (i : Fin 4) : (parts i).card ≤ 7680 := by
  let g₀ : Fin 5 := ⟨i.val, by have := i.isLt; omega⟩
  have hspecial : (bandPoints i g₀).card ≤ 6400 := by
    rw [bandPoints, if_pos (show g₀.val = i.val from rfl)]
    exact (finiteImage_card_le _).trans_eq (by norm_num [Fintype.card_prod])
  have hregular (g : Fin 5) (hg : g ∈ (Finset.univ : Finset (Fin 5)).erase g₀) :
      (bandPoints i g).card ≤ 320 := by
    have hne : g.val ≠ i.val := fun h => (Finset.mem_erase.mp hg).1 (Fin.ext h)
    rw [bandPoints, if_neg hne]
    exact Finset.card_image_le.trans_eq (Finset.card_range 320)
  unfold parts
  calc
    _ ≤ ∑ g : Fin 5, (bandPoints i g).card := Finset.card_biUnion_le
    _ = (∑ g ∈ (Finset.univ : Finset (Fin 5)).erase g₀, (bandPoints i g).card)
        + (bandPoints i g₀).card :=
      (Finset.sum_erase_add Finset.univ (fun g => (bandPoints i g).card) (Finset.mem_univ g₀)).symm
    _ ≤ (∑ _g ∈ (Finset.univ : Finset (Fin 5)).erase g₀, 320) + 6400 :=
      add_le_add (Finset.sum_le_sum hregular) hspecial
    _ = 7680 := by simp [Finset.card_erase_of_mem (Finset.mem_univ g₀)]

theorem part_abscissa {i : Fin 4} {p : ℝ²} (hp : p ∈ parts i) :
    (100 * i.val : ℕ) ≤ p 0 ∧ p 0 ≤ (100 * i.val + 1 : ℕ) := by
  obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨y, rfl, _⟩ := bandPoints_mem_ordinate hpg
  simpa only [natPoint, point_zero, Nat.cast_le] using
    (show ((100 * i.val : ℕ) : ℝ) ≤ (track i g : ℝ) ∧
      (track i g : ℝ) ≤ ((100 * i.val + 1 : ℕ) : ℝ) by exact_mod_cast track_bounds i g)

theorem parts_ordered (i j : Fin 4) (hij : i < j)
    (p : ℝ²) (hp : p ∈ parts i) (q : ℝ²) (hq : q ∈ parts j) : p 0 < q 0 := by
  have h : 100 * i.val + 1 < 100 * j.val := by
    change i.val < j.val at hij
    omega
  exact (part_abscissa hp).2.trans_lt
    ((show (((100 * i.val + 1 : ℕ) : ℝ)) < ((100 * j.val : ℕ) : ℝ) by exact_mod_cast h).trans_le
      (part_abscissa hq).1)

def intersectionPoint (s : Label) (i : Fin 4) : ℝ² :=
  natPoint (track i s.1) (ordinate s (track i s.1))

theorem intersectionPoint_on_line (s : Label) (i : Fin 4) :
    intersectionPoint s i ∈ selectedLine s :=
  (natPoint_mem_selectedLine _ _ _).mpr rfl

theorem intersectionPoint_in_part (s : Label) (i : Fin 4) :
    intersectionPoint s i ∈ parts i := by
  apply Finset.mem_biUnion.mpr
  refine ⟨s.1, Finset.mem_univ _, ?_⟩
  by_cases h : s.1.val = i.val
  · exact (mem_private_track h).mpr ⟨s.2, rfl⟩
  · rw [bandPoints, if_neg h]
    obtain ⟨k, hk, hy⟩ := regular_track_ordinate s i
    have hx : track i s.1 = 100 * i.val := by simp [track, h]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by
      simp only [intersectionPoint, hx, hy]⟩

theorem part_trace (s : Label) (i : Fin 4) :
    ((parts i).filter (fun p => p ∈ selectedLine s)).card = 1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨intersectionPoint s i, ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨g, _, hpg⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).1
    have hpL := (Finset.mem_filter.mp hp).2
    obtain ⟨y, rfl, hy⟩ := bandPoints_mem_ordinate hpg
    have hyL := (natPoint_mem_selectedLine _ _ _).mp hpL
    have hbandL := ordinate_band s (track_le i g)
    rw [← hyL] at hbandL
    have hg : g = s.1 := Fin.ext (band_eq hy hbandL)
    simpa only [Finset.mem_singleton, intersectionPoint, hg] using
      congrArg (natPoint (track i g)) hyL
  · intro h
    rw [Finset.mem_singleton.mp h]
    exact Finset.mem_filter.mpr ⟨intersectionPoint_in_part s i, intersectionPoint_on_line s i⟩

theorem private_point (L : AffineSubspace ℝ ℝ²) (hL : L ∈ allLines) (hn : L ∉ baseLines) :
    ∃ (i : Fin 4) (p : ℝ²), p ∈ parts i ∧ p ∈ L ∧ ∀ L' ∈ allLines, p ∈ L' → L' = L := by
  obtain ⟨s, hsL⟩ := mem_allLines.mp hL
  rw [← hsL] at hn ⊢
  have hs : s.1.val < 4 := by
    by_contra! h
    have hs4 : s.1 = 4 := Fin.ext (by have := s.1.isLt; omega)
    apply hn
    simpa only [← hs4] using baseLine_mem s.2
  let i : Fin 4 := ⟨s.1.val, hs⟩
  refine ⟨i, intersectionPoint s i, intersectionPoint_in_part s i,
    intersectionPoint_on_line s i, ?_⟩
  intro L' hL' hpL'
  obtain ⟨t, htL⟩ := mem_allLines.mp hL'
  rw [← htL] at hpL' ⊢
  have hy := (natPoint_mem_selectedLine _ _ _).mp hpL'
  have hx : track i s.1 = 100 * i.val + 1 := by simp [track, i]
  rw [hx] at hy
  rw [line_label_eq_of_private_ordinate i rfl hy]

theorem exact_counterexample : ¬ OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.H1 := by
  apply contradiction_of_private_points parts allLines baseLines parts_card_le
    (OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1.blocks_pairwise_disjoint parts_ordered)
    _ allLines_card baseLines_card_le private_point
  intro L hL i
  obtain ⟨s, hsL⟩ := mem_allLines.mp hL
  rw [← hsL]
  exact part_trace s i

end Erdos101Peeling
