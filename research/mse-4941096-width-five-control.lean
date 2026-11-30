/- Self-contained known width-five control. The included exact window bridge is copied from the previously verified file without mutation. -/
import Mathlib

/-!
Exact arbitrary-graph bridge for finite local encodings of MSE 4941096.
The definitions `second` and `exampleGraph` below are copied exactly from
`statements/mse-4941096.lean`, under a research namespace and without the open theorem.
Source: Archr, Math.StackExchange 4941096 (2024), CC BY-SA 4.0.
H2 context: reduction R2, @DavidAGRG.
Prior width-four free-boundary SAT evidence: @vidvudsc.
This file proves a bridge, not a width-four obstruction or the full conjecture.
-/

namespace WidthFourResearch

def second (out : ℤ → Finset ℤ) (v : ℤ) : Finset ℤ :=
  (out v).biUnion out \ out v

def exampleGraph (out : ℤ → Finset ℤ) : Prop :=
  (∀ v, v ∉ out v) ∧ (∀ v w, w ∈ out v → v ∉ out w) ∧
  (∀ v w, Relation.ReflTransGen (fun i j => j ∈ out i) v w) ∧
  (∃ W : ℕ, ∀ v w, w ∈ out v → v-(W : ℤ) ≤ w ∧ w ≤ v+(W : ℤ)) ∧
  (∀ v, (out v).card = (second out v).card)

noncomputable def offsets (W : ℕ) : Finset ℤ := (Finset.Icc (-(W : ℤ)) W).erase 0

def edge (out : ℤ → Finset ℤ) (base v s : ℤ) : Prop :=
  base + v + s ∈ out (base + v)

noncomputable def firstWindow (W : ℕ) (e : ℤ → ℤ → Prop) (v : ℤ) : Finset ℤ := by
  classical
  exact (offsets W).filter (e v)

noncomputable def secondWindow (W : ℕ) (e : ℤ → ℤ → Prop) (v : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-(2 * (W : ℤ))) (2 * (W : ℤ))).filter fun t =>
    ¬ (t ∈ offsets W ∧ e v t) ∧
      ∃ s ∈ offsets W, t - s ∈ offsets W ∧ e v s ∧ e (v + s) (t - s)

lemma mem_offsets (W : ℕ) (s : ℤ) :
    s ∈ offsets W ↔ -(W : ℤ) ≤ s ∧ s ≤ W ∧ s ≠ 0 := by
  simp only [offsets, Finset.mem_erase, Finset.mem_Icc]
  tauto

lemma edge_offset (out : ℤ → Finset ℤ) (W : ℕ)
    (hloop : ∀ v, v ∉ out v)
    (hwidth : ∀ v w, w ∈ out v → v - (W : ℤ) ≤ w ∧ w ≤ v + (W : ℤ))
    (base v s : ℤ) (h : edge out base v s) : s ∈ offsets W := by
  obtain ⟨hl, hu⟩ := hwidth (base + v) (base + v + s) h
  apply (mem_offsets W s).2
  refine ⟨by omega, by omega, ?_⟩
  intro hs
  subst s
  exact hloop (base + v) (by simpa [edge] using h)

lemma mem_firstWindow_iff (out : ℤ → Finset ℤ) (W : ℕ)
    (hloop : ∀ v, v ∉ out v)
    (hwidth : ∀ v w, w ∈ out v → v - (W : ℤ) ≤ w ∧ w ≤ v + (W : ℤ))
    (base v s : ℤ) :
    s ∈ firstWindow W (edge out base) v ↔ base + v + s ∈ out (base + v) := by
  classical
  simp only [firstWindow, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨edge_offset out W hloop hwidth base v s h, h⟩⟩

lemma mem_secondWindow_iff (out : ℤ → Finset ℤ) (W : ℕ)
    (hloop : ∀ v, v ∉ out v)
    (hwidth : ∀ v w, w ∈ out v → v - (W : ℤ) ≤ w ∧ w ≤ v + (W : ℤ))
    (base v t : ℤ) :
    t ∈ secondWindow W (edge out base) v ↔ base + v + t ∈ second out (base + v) := by
  classical
  simp only [secondWindow, Finset.mem_filter, Finset.mem_Icc,
    second, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨_, hn, s, hs, hts, hfirst, hnext⟩
    refine ⟨⟨base + v + s, hfirst, ?_⟩, ?_⟩
    · dsimp only [edge] at hnext
      have e1 : base + (v + s) + (t - s) = base + v + t := by ring
      have e2 : base + (v + s) = base + v + s := by ring
      rwa [e1, e2] at hnext
    · intro hdirect
      exact hn ⟨edge_offset out W hloop hwidth base v t hdirect, hdirect⟩
  · rintro ⟨⟨w, hw, hz⟩, hn⟩
    have hs : edge out base v (w - (base + v)) := by
      simpa [edge] using hw
    have hnext : edge out base (v + (w - (base + v))) (t - (w - (base + v))) := by
      dsimp only [edge]
      have e1 : base + (v + (w - (base + v))) + (t - (w - (base + v))) = base + v + t := by ring
      have e2 : base + (v + (w - (base + v))) = w := by ring
      rwa [e1, e2]
    have hsW := edge_offset out W hloop hwidth base v _ hs
    have htW := edge_offset out W hloop hwidth base (v + (w - (base + v))) _ hnext
    obtain ⟨hsl, hsu, _⟩ := (mem_offsets W _).1 hsW
    obtain ⟨htl, htu, _⟩ := (mem_offsets W _).1 htW
    refine ⟨⟨by omega, by omega⟩, ?_, w - (base + v), hsW, htW, hs, hnext⟩
    exact fun h => hn h.2

theorem firstWindow_card (out : ℤ → Finset ℤ) (W : ℕ)
    (hloop : ∀ v, v ∉ out v)
    (hwidth : ∀ v w, w ∈ out v → v - (W : ℤ) ≤ w ∧ w ≤ v + (W : ℤ))
    (base v : ℤ) :
    (firstWindow W (edge out base) v).card = (out (base + v)).card := by
  classical
  apply Finset.card_bij (fun s _ => base + v + s)
  · intro s hs
    exact (mem_firstWindow_iff out W hloop hwidth base v s).1 hs
  · intro s hs t ht heq
    omega
  · intro w hw
    refine ⟨w - (base + v), ?_, by ring⟩
    apply (mem_firstWindow_iff out W hloop hwidth base v _).2
    simpa using hw

theorem secondWindow_card (out : ℤ → Finset ℤ) (W : ℕ)
    (hloop : ∀ v, v ∉ out v)
    (hwidth : ∀ v w, w ∈ out v → v - (W : ℤ) ≤ w ∧ w ≤ v + (W : ℤ))
    (base v : ℤ) :
    (secondWindow W (edge out base) v).card = (second out (base + v)).card := by
  classical
  apply Finset.card_bij (fun s _ => base + v + s)
  · intro s hs
    exact (mem_secondWindow_iff out W hloop hwidth base v s).1 hs
  · intro s hs t ht heq
    omega
  · intro w hw
    refine ⟨w - (base + v), ?_, by ring⟩
    apply (mem_secondWindow_iff out W hloop hwidth base v _).2
    simpa using hw

def LocalConditions (W : ℕ) (e : ℤ → ℤ → Prop) : Prop :=
  4 ≤ (firstWindow W e 0).card ∧
  (∀ v, (firstWindow W e 0).card ≤ (firstWindow W e v).card) ∧
  (∀ v s, e v s → ¬ e (v + s) (-s)) ∧
  (∀ v, (firstWindow W e v).card = (secondWindow W e v).card) ∧
  (∀ s ∈ offsets W, e 0 s →
    ∃ t ∈ offsets W, e 0 t ∧ t - s ∈ offsets W ∧ e s (t - s))

/-- Every arbitrary width-W graph in the H2 case supplies these exact local data.
No periodicity, boundary closure, or strong-connectivity consequence is assumed. -/
theorem graph_to_localConditions (out : ℤ → Finset ℤ) (W : ℕ)
    (hloop : ∀ v, v ∉ out v)
    (horient : ∀ v w, w ∈ out v → v ∉ out w)
    (hwidth : ∀ v w, w ∈ out v → v - (W : ℤ) ≤ w ∧ w ≤ v + (W : ℤ))
    (htight : ∀ v, (out v).card = (second out v).card)
    (base : ℤ) (hmin : ∀ v, (out base).card ≤ (out v).card)
    (hsink : ∀ w ∈ out base, ∃ u ∈ out base, u ∈ out w)
    (hdegree : 4 ≤ (out base).card) :
    LocalConditions W (edge out base) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [firstWindow_card out W hloop hwidth] using hdegree
  · intro v
    simpa [firstWindow_card out W hloop hwidth] using hmin (base + v)
  · intro v s h hs
    apply horient (base + v) (base + v + s) h
    dsimp only [edge] at hs
    have e1 : base + (v + s) + -s = base + v := by ring
    have e2 : base + (v + s) = base + v + s := by ring
    rwa [e1, e2] at hs
  · intro v
    rw [firstWindow_card out W hloop hwidth,
      secondWindow_card out W hloop hwidth]
    exact htight (base + v)
  · intro s hs h
    have hbs : base + s ∈ out base := by simpa [edge] using h
    obtain ⟨u, hub, hus⟩ := hsink (base + s) hbs
    have hu : edge out base 0 (u - base) := by simpa [edge] using hub
    have hunext : edge out base s (u - base - s) := by
      dsimp only [edge]
      have e1 : base + s + (u - base - s) = u := by ring
      rwa [e1]
    exact ⟨u - base, edge_offset out W hloop hwidth base 0 _ hu,
      hu, edge_offset out W hloop hwidth base s _ hunext, hunext⟩

/-- A separately checked local contradiction suffices for H2 at the same width. -/
theorem h2_at_width_of_local_obstruction (W : ℕ)
    (hlocal : ∀ e : ℤ → ℤ → Prop, ¬ LocalConditions W e)
    (out : ℤ → Finset ℤ) (hG : exampleGraph out)
    (hwidth : ∀ v w, w ∈ out v → v - (W : ℤ) ≤ w ∧ w ≤ v + (W : ℤ))
    (base : ℤ) (hmin : ∀ v, (out base).card ≤ (out v).card)
    (hsink : ∀ w ∈ out base, ∃ u ∈ out base, u ∈ out w) :
    (out base).card ≤ 3 := by
  by_contra hn
  have hd : 4 ≤ (out base).card := by omega
  exact hlocal _ (graph_to_localConditions out W hG.1 hG.2.1 hwidth
    hG.2.2.2.2 base hmin hsink hd)

#print axioms firstWindow_card
#print axioms secondWindow_card
#print axioms graph_to_localConditions
#print axioms h2_at_width_of_local_obstruction

end WidthFourResearch


/-!
Formal positive control for the sharpness of the strong-connectivity-free width-four argument.
This is the known forward chain of directed triangle blocks, already recorded in the
parent `periodic_controls.json` and reduction R2 discussion. It is not a new construction.
The blocks are {3i, 3i+1, 3i+2}; each is a directed triangle, and every vertex points to
all three vertices of the next block. Source context: Archr, MSE 4941096 (2024),
CC BY-SA 4.0; reduction R2 credited to @DavidAGRG.
-/

namespace WidthFiveControl

open WidthFourResearch

def out (v : ℤ) : Finset ℤ :=
  if v % 3 = 0 then {v + 1, v + 3, v + 4, v + 5}
  else if v % 3 = 1 then {v + 1, v + 2, v + 3, v + 4}
  else {v + (-2), v + 1, v + 2, v + 3}

lemma residue_cases (v : ℤ) : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega

theorem loopless (v : ℤ) : v ∉ out v := by
  unfold out
  split_ifs <;> simp

theorem oriented (v w : ℤ) (h : w ∈ out v) : v ∉ out w := by
  intro hb
  rcases residue_cases v with hv | hv | hv <;>
    rcases residue_cases w with hw | hw | hw <;>
    simp [out, hv, hw] at h hb <;> omega

theorem width_five (v w : ℤ) (h : w ∈ out v) :
    v - (5 : ℤ) ≤ w ∧ w ≤ v + (5 : ℤ) := by
  unfold out at h
  split_ifs at h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h <;> omega

theorem uses_length_five : (5 : ℤ) ∈ out 0 := by norm_num [out]

theorem no_width_four :
    ¬ ∀ v w, w ∈ out v → v - (4 : ℤ) ≤ w ∧ w ≤ v + (4 : ℤ) := by
  intro h
  have hb := (h 0 5 uses_length_five).2
  omega

theorem first_degree (v : ℤ) : (out v).card = 4 := by
  unfold out
  split_ifs <;> norm_num

lemma second_zero (v : ℤ) (hv : v % 3 = 0) :
    second out v = {v + 2, v + 6, v + 7, v + 8} := by
  have h1 : (v + 1) % 3 = 1 := by omega
  have h3 : (v + 3) % 3 = 0 := by omega
  have h4 : (v + 4) % 3 = 1 := by omega
  have h5 : (v + 5) % 3 = 2 := by omega
  ext w
  simp [second, out, hv, h1, h3, h4, h5, add_assoc]
  omega

lemma second_one (v : ℤ) (hv : v % 3 = 1) :
    second out v = {v + (-1), v + 5, v + 6, v + 7} := by
  have h1 : (v + 1) % 3 = 2 := by omega
  have h2 : (v + 2) % 3 = 0 := by omega
  have h3 : (v + 3) % 3 = 1 := by omega
  have h4 : (v + 4) % 3 = 2 := by omega
  ext w
  simp [second, out, hv, h1, h2, h3, h4, add_assoc]
  omega

lemma second_two (v : ℤ) (hv : v % 3 = 2) :
    second out v = {v + (-1), v + 4, v + 5, v + 6} := by
  have hm : (v + (-2)) % 3 = 0 := by omega
  have h1 : (v + 1) % 3 = 0 := by omega
  have h2 : (v + 2) % 3 = 1 := by omega
  have h3 : (v + 3) % 3 = 2 := by omega
  ext w
  simp [second, out, hv, hm, h1, h2, h3, add_assoc]
  omega

theorem second_degree (v : ℤ) : (second out v).card = 4 := by
  rcases residue_cases v with hv | hv | hv
  · rw [second_zero v hv]; norm_num
  · rw [second_one v hv]; norm_num
  · rw [second_two v hv]; norm_num

theorem tight (v : ℤ) : (out v).card = (second out v).card := by
  rw [first_degree, second_degree]

theorem minimum_degree (v u : ℤ) : (out v).card ≤ (out u).card := by
  rw [first_degree, first_degree]

theorem sinkfree (v w : ℤ) (hw : w ∈ out v) :
    ∃ u ∈ out v, u ∈ out w := by
  rcases residue_cases v with hv | hv | hv
  · have h1 : (v + 1) % 3 = 1 := by omega
    have h3 : (v + 3) % 3 = 0 := by omega
    have h4 : (v + 4) % 3 = 1 := by omega
    have h5 : (v + 5) % 3 = 2 := by omega
    simp only [out, hv, if_true, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      simp [out, hv, h1, h3, h4, h5, add_assoc]
  · have h1 : (v + 1) % 3 = 2 := by omega
    have h2 : (v + 2) % 3 = 0 := by omega
    have h3 : (v + 3) % 3 = 1 := by omega
    have h4 : (v + 4) % 3 = 2 := by omega
    simp [out, hv] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      simp [out, hv, h1, h2, h3, h4, add_assoc]
  · have hm : (v + (-2)) % 3 = 0 := by omega
    have h1 : (v + 1) % 3 = 0 := by omega
    have h2 : (v + 2) % 3 = 1 := by omega
    have h3 : (v + 3) % 3 = 2 := by omega
    simp [out, hv] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      simp [out, hv, hm, h1, h2, h3, add_assoc]

lemma preserves_nonnegative (v : ℤ) (hv : 0 ≤ v) (w : ℤ) (hw : w ∈ out v) :
    0 ≤ w := by
  rcases residue_cases v with hr | hr | hr <;> simp [out, hr] at hw <;> omega

theorem not_strongly_connected :
    ¬ ∀ v w, Relation.ReflTransGen (fun i j => j ∈ out i) v w := by
  intro hstrong
  have hclosed (w : ℤ) (hpath : Relation.ReflTransGen (fun i j => j ∈ out i) 0 w) : 0 ≤ w := by
    induction hpath with
    | refl => omega
    | @tail b c hpath hbc ih => exact preserves_nonnegative b ih c hbc
  have hnonneg := hclosed (-1) (hstrong 0 (-1))
  omega

/-- Known width-five control: the exact local constraints are satisfiable. -/
theorem local_conditions_five : LocalConditions 5 (edge out 0) := by
  apply graph_to_localConditions out 5 loopless oriented width_five tight 0
  · exact minimum_degree 0
  · exact sinkfree 0
  · rw [first_degree]

theorem no_connectivity_free_obstruction_at_width_five :
    ¬ (∀ e : ℤ → ℤ → Prop, ¬ LocalConditions 5 e) := by
  intro h
  exact h _ local_conditions_five

#print axioms first_degree
#print axioms second_degree
#print axioms no_width_four
#print axioms oriented
#print axioms sinkfree
#print axioms not_strongly_connected
#print axioms local_conditions_five
#print axioms no_connectivity_free_obstruction_at_width_five

end WidthFiveControl
