import Erdos60Packing

/-! Consumer check for @speech115, Erdos60PolaritySplit.lean, commit
03c0098bb769e8287532fecfa93d1ef40732533a, declarations Remaining through threePaths.
https://github.com/speech115/open-math-agents/blob/03c0098bb769e8287532fecfa93d1ef40732533a/research/erdos60/Erdos60PolaritySplit.lean#L67-L89
The public old_pair_paths at line 539 has constant 3. -/
namespace Unit11.SplitControl
open Finset
open scoped Classical
noncomputable section

abbrev Point (K : Type*) [Field K] := Projectivization K (Fin 3 → K)
variable {K : Type*} [Field K]
local notation "O" => Projectivization.orthogonal

abbrev Remaining (u : Point K) := {z : Point K // z ≠ u}
abbrev Vertex (u : Point K) := Option (Option (Remaining u))

def low {u : Point K} : Vertex u := none
def high {u : Point K} : Vertex u := some none
def old {u : Point K} (z : Remaining u) : Vertex u := some (some z)

private def adjacent {u : Point K} (S T : Finset (Remaining u)) : Vertex u → Vertex u → Prop
  | none, some none | some none, none => True
  | none, some (some z) | some (some z), none => z ∈ S
  | some none, some (some z) | some (some z), some none => z ∈ T
  | some (some z), some (some w) => z ≠ w ∧ O z.val w.val
  | _, _ => False

def split {u : Point K} (S T : Finset (Remaining u)) : SimpleGraph (Vertex u) where
  Adj := adjacent S T
  symm := ⟨by
    rintro (_|(_|z)) (_|(_|w)) h <;> first | exact h | exact ⟨h.1.symm, Projectivization.orthogonal_comm.mp h.2⟩⟩
  loopless := ⟨by rintro (_|(_|z)) h <;> first | exact h | exact h.1 rfl⟩

def threePaths {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V) : Finset (V × V) :=
  univ.filter fun p => G.Adj a p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 b

/-- Any choice of the two split neighborhoods preserves at least q−2 old-pair paths. -/
theorem old_pair_paths_plus_two [Finite K] [Fintype (Point K)] {u : Point K}
    (S T : Finset (Remaining u)) (x y : Remaining u)
    (hne : x ≠ y) (hmiss : ¬ (split S T).Adj (old x) (old y)) :
    Nat.card K ≤ (threePaths (split S T) (old x) (old y)).card + 2 := by
  let F := (Polarity.P K).comap (fun z : Remaining u => z.val)
  let intoPlane : F ↪g Polarity.P K :=
    SimpleGraph.Embedding.comap (Function.Embedding.subtype _) _
  let intoSplit : F ↪g split S T :=
    { toEmbedding := ⟨old, fun _ _ h => Option.some.inj (Option.some.inj h)⟩
      map_rel_iff' := by
        intro a b
        change (a ≠ b ∧ O a.val b.val) ↔ (a.val ≠ b.val ∧ O a.val b.val)
        exact and_congr_left fun _ => ⟨fun ne eq => ne (Subtype.ext eq),
          fun ne eq => ne (congrArg Subtype.val eq)⟩ }
  have plane : Fintype.card (Point K) = Nat.card K ^ 2 + Nat.card K + 1 := by
    rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank K (Fin 3 → K) (Module.finrank_fin_fun K)]
    simp [Finset.sum_range_succ]
    omega
  have single : Fintype.card (Remaining u) + 1 = Fintype.card (Point K) := by
    change Fintype.card {z : Point K // ¬ z = u} + 1 = _
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have pos : 0 < Fintype.card (Point K) := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  exact Polarity.old_pair_in_extension K intoPlane intoSplit (plane.symm.trans single.symm) hne hmiss

end
end Unit11.SplitControl

#print axioms Unit11.SplitControl.old_pair_paths_plus_two
