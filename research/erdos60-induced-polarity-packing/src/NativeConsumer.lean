import Erdos60Packing
import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1

/-! Native registered consumers and path counts on actual induced subtypes. -/

namespace PackingReview

open SimpleGraph Filter Finset Unit11
open scoped Classical
noncomputable section

theorem residualScope : Unit11.Residual ↔
    ∀ᶠ n : ℕ in atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      (cycleGraph 4).Free F → F.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
      ∀ u v : Fin n, u ≠ v → ¬ F.Adj u v → ¬ HasHost F u → ¬ HasHost F v →
        (F.neighborSet u).ncard ≤ (distant F u v).card + 2 →
        (F.neighborSet v).ncard ≤ (distant F v u).card + 2 →
        2 ≤ (paths F u v).card := Iff.rfl

theorem nativeH1 (h : Unit11.Residual) : OMA.R_Erdos60_erdos_60_variants_two_copies_R1.H1 :=
  Unit11.native_of_residual h

theorem literalH1 (h : Unit11.Residual) :
    ∀ᶠ n : ℕ in atTop, ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      (cycleGraph 4).Free F → F.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
      ∀ u v : Fin n, u ≠ v → ¬ F.Adj u v →
        2 ≤ (univ.filter fun p : Fin n × Fin n =>
          F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card :=
  nativeH1 h

theorem nativeParent (h : Unit11.Residual) : type_of% @Erdos60.erdos_60.variants.two_copies :=
  OMA.R_Erdos60_erdos_60_variants_two_copies_R1.main (nativeH1 h) Unit11.merged_close_path

theorem literalParent (h : Unit11.Residual) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
      2 ≤ {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard :=
  Unit11.parent_of_residual h

open Unit11.Polarity

variable {K : Type*} [Field K] [Finite K]
local instance planeFintype : Fintype (Point K) := Fintype.ofFinite _

abbrev Keep (D : Finset (Point K)) := {a : Point K // a ∉ D}
abbrev afterDeletion (D : Finset (Point K)) : SimpleGraph (Keep D) :=
  (P K).induce {a | a ∉ D}

theorem inducedCount (D : Finset (Point K)) (u v : Keep D) :
    (paths (afterDeletion D) u v).card = (retained (P K) Dᶜ u.val v.val).card := by
  let e : afterDeletion D ↪g P K := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) _
  have range_eq : univ.map e.toEmbedding = Dᶜ := by
    ext a
    rw [Finset.mem_map, Finset.mem_compl]
    constructor
    · rintro ⟨w, _, rfl⟩
      exact w.property
    · intro ha
      exact ⟨⟨a, ha⟩, mem_univ _, rfl⟩
  rw [retained_image e, range_eq]
  rfl

theorem inducedLower (D : Finset (Point K)) (u v : Keep D)
    (hne : u ≠ v) (hnon : ¬ (afterDeletion D).Adj u v) :
    Nat.card K - 1 - D.card ≤ (paths (afterDeletion D) u v).card := by
  have two : TwoSteps (P K) := fun _ _ h m => exists_common_neighbor K h m
  have h' : ¬ (P K).Adj u.val v.val := hnon
  have bound := degree_le_retained (P_free K) (fun h => hne (Subtype.ext h)) h' Dᶜ
  rw [distant_eq_empty two h', compl_compl, card_empty] at bound
  have degree := degree_ge K u.val
  rw [inducedCount]
  omega

theorem inducedSharp [CharP K 2] :
    ∃ u v : Point K, u ≠ v ∧ ¬ (P K).Adj u v ∧ ∀ k < Nat.card K,
      ∃ D : Finset (Point K), D.card = k ∧ ∃ (hu : u ∉ D) (hv : v ∉ D),
        (paths (afterDeletion D) ⟨u, hu⟩ ⟨v, hv⟩).card = Nat.card K - 1 - k := by
  obtain ⟨u, v, ne, miss, sharp⟩ := char_two_sharp_deletions K
  refine ⟨u, v, ne, miss, ?_⟩
  intro k hk
  obtain ⟨D, count, hu, hv, h⟩ := sharp k hk
  refine ⟨D, count, hu, hv, ?_⟩
  rw [inducedCount]
  change (retained (P K) Dᶜ u v).card = _
  omega

end
end PackingReview
