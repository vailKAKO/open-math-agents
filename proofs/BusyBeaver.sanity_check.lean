/-
SPDX-License-Identifier: Apache-2.0
Original proof: Ian Qvist (@Genbox).
Previous shorter proofs: @MMexicann and @thatoneguy006.
-/
import FormalConjectures.Wikipedia.BusyBeaver

open Turing Turing.BusyBeaver

theorem OMA.solution : type_of% @BusyBeaver.sanity_check := by
  intro n _
  classical
  let S := {k : ℕ | ∃ C : BusyBeaver.Candidate n, C.M.haltingNumber = ↑k}
  let T := {t | ∃ (M : Machine (Fin 2) (Fin n)) (_ : M.IsHalting), M.haltingNumber = t}
  have he : T = (fun k : ℕ => (k : ℕ∞)) '' S := by
    ext t; constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨k, hk⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp hM
      obtain ⟨l, hl, _⟩ := ENat.le_natCast_iff.mp
        (sInf_le ⟨k, hk, rfl⟩ : M.haltingNumber ≤ ↑k)
      exact ⟨l, ⟨⟨Fin 2, Fin n, inferInstance, by simp, inferInstance, inferInstance,
        by simp, inferInstance, M, hM⟩, hl⟩, hl.symm⟩
    · rintro ⟨k, ⟨C, hC⟩, rfl⟩
      have pointed {α : Type} [Fintype α] [Inhabited α] {m : ℕ} [NeZero m]
          (h : Fintype.card α = m) : ∃ e : α ≃ Fin m, e default = default := by
        let e := Fintype.equivFinOfCardEq h
        exact ⟨e.trans (Equiv.swap (e default) default), by simp⟩
      obtain ⟨eΓ, hΓ⟩ := pointed C.Γ_card
      obtain ⟨eΛ, hΛ⟩ := pointed C.Λ_card
      let M' : Machine (Fin 2) (Fin n) := fun q a => (C.M (eΛ.symm q) (eΓ.symm a)).map
        fun (q', s) => (q'.map eΛ, Stmt.write (eΓ s.symbol) s.dir)
      let cfg : Cfg C.Γ C.Λ → Cfg (Fin 2) (Fin n) := fun c => ⟨c.q.map eΛ, c.tape.map ⟨eΓ, hΓ⟩⟩
      have hstep : ∀ c, M'.step (cfg c) = (C.M.step c).map cfg := by
        rintro ⟨_ | q, tape⟩; rfl
        simp only [cfg, Option.map_some, Machine.step, M', Tape.map_fst, Equiv.symm_apply_apply]
        rcases C.M q tape.head with _ | ⟨q', ⟨s, d⟩⟩; rfl
        simp [Tape.map_move, Tape.map_write]
      have runs (m : ℕ) : M'.multiStep (Machine.init []) m =
          (C.M.multiStep (Machine.init []) m).map cfg := by
        induction m with
        | zero => simp [cfg, Machine.init, hΛ, Tape.map_mk₁]
        | succ m ih =>
          simp [Machine.multiStep_succ, ih, Option.bind_map, Option.map_bind, hstep]
      have hhalts (m : ℕ) : M'.HaltsAfter (Machine.init []) m ↔
          C.M.HaltsAfter (Machine.init []) m := by
        simp [Machine.HaltsAfter, runs, hstep]
      refine ⟨M', ?_, ?_⟩
      · simpa [Machine.isHalting_iff_exists_haltsAt, hhalts] using C.M_isHalting
      · simpa [Machine.haltingNumber, hhalts] using hC
  let : Fintype (Stmt (Fin 2)) :=
    ⟨{⟨0, .left⟩, ⟨0, .right⟩, ⟨1, .left⟩, ⟨1, .right⟩},
      by rintro ⟨a, d⟩; fin_cases a <;> cases d <;> simp⟩
  have : Finite (Machine (Fin 2) (Fin n)) := by unfold Machine; infer_instance
  have hfin : T.Finite := (Set.finite_range fun M : Machine (Fin 2) (Fin n) =>
    M.haltingNumber).subset fun _ ⟨M, _, h⟩ => ⟨M, h⟩
  have hbdd : BddAbove S :=
    (Set.Finite.of_finite_image (he ▸ hfin) fun _ _ _ _ h => by exact_mod_cast h).bddAbove
  change (↑(sSup S) : ℕ∞) = sSup T
  rw [he, ENat.natCast_sSup hbdd, sSup_image]
