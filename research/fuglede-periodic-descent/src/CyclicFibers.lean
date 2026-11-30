import FugledePrimePower

/-! Quotient and remainder coordinates on a finite cyclic group. -/

namespace FugledeCyclicFibers

variable {M d : ℕ}

/-- The element with quotient `x` and remainder `r` upon division by `d`. -/
def point (x : ZMod M) (r : ZMod d) : ZMod (M * d) :=
  ((d * x.val + r.val : ℕ) : ZMod (M * d))

theorem point_val [NeZero M] [NeZero d] (x : ZMod M) (r : ZMod d) :
    (point x r).val = d * x.val + r.val := by
  apply ZMod.val_natCast_of_lt
  calc
    d * x.val + r.val < d * x.val + d := Nat.add_lt_add_left r.val_lt _
    _ = (x.val + 1) * d := by ring
    _ ≤ M * d := Nat.mul_le_mul_right d x.val_lt

/-- Every element has unique quotient and remainder coordinates. -/
def pointEquiv (M d : ℕ) [NeZero M] [NeZero d] : (ZMod M × ZMod d) ≃ ZMod (M * d) where
  toFun p := point p.1 p.2
  invFun z := ((z.val / d : ℕ), z.val)
  left_inv := by
    rintro ⟨x, r⟩
    apply Prod.ext
    · change (((point x r).val / d : ℕ) : ZMod M) = x
      rw [point_val, Nat.mul_add_div (NeZero.pos d), Nat.div_eq_of_lt r.val_lt, Nat.add_zero,
        ZMod.natCast_zmod_val]
    · change ((point x r).val : ZMod d) = r
      apply ZMod.val_injective d
      rw [ZMod.val_natCast, point_val, Nat.mul_add_mod, Nat.mod_eq_of_lt r.val_lt]
  right_inv := by
    intro z
    change ((d * (((z.val / d : ℕ) : ZMod M)).val + ((z.val : ZMod d)).val : ℕ) :
      ZMod (M * d)) = z
    rw [ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul (NeZero.pos d)).2 z.val_lt),
      ZMod.val_natCast, Nat.div_add_mod, ZMod.natCast_zmod_val]

@[simp] theorem pointEquiv_apply (M d : ℕ) [NeZero M] [NeZero d] (p : ZMod M × ZMod d) :
    pointEquiv M d p = point p.1 p.2 := rfl

theorem point_eq_iff [NeZero M] [NeZero d] {x y : ZMod M} {r s : ZMod d} :
    point x r = point y s ↔ x = y ∧ r = s := by
  change pointEquiv M d (x, r) = pointEquiv M d (y, s) ↔ _
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

/-- Adding an element in the zero residue translates only the quotient coordinate. -/
theorem point_add_zero [NeZero M] (x c : ZMod M) (r : ZMod d) :
    point x r + point c (0 : ZMod d) = point (x + c) r := by
  have hmod : x.val + c.val ≡ (x + c).val [MOD M] := by
    rw [ZMod.val_add]
    exact (Nat.mod_modEq _ _).symm
  have hscaled := (hmod.mul_left' d).add_right r.val
  rw [Nat.mul_comm d M] at hscaled
  have hsum : d * x.val + r.val + d * c.val = d * (x.val + c.val) + r.val := by ring
  simp only [point, ZMod.val_zero, Nat.add_zero, ← Nat.cast_add, hsum]
  exact (ZMod.natCast_eq_natCast_iff ..).2 hscaled

/-- The quotient coordinates of the points of `W` in residue class `r`. -/
def fiber [NeZero M] (W : Finset (ZMod (M * d))) (r : ZMod d) : Finset (ZMod M) :=
  Finset.univ.filter (fun x => point x r ∈ W)

@[simp] theorem mem_fiber [NeZero M] (W : Finset (ZMod (M * d))) (r : ZMod d) (x : ZMod M) :
    x ∈ fiber W r ↔ point x r ∈ W := by
  simp [fiber]

theorem card_eq_sum_fibers [NeZero M] [NeZero d] (W : Finset (ZMod (M * d))) :
    W.card = ∑ r : ZMod d, (fiber W r).card := by
  calc
    W.card = ∑ r : ZMod d, (W.filter (fun w => ((pointEquiv M d).symm w).2 = r)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ = ∑ r : ZMod d, (fiber W r).card := by
      apply Finset.sum_congr rfl
      intro r _
      symm
      refine Finset.card_bij (fun x _ => point x r) ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_filter.mpr ⟨(mem_fiber W r x).mp hx, ?_⟩
        exact congrArg Prod.snd ((pointEquiv M d).symm_apply_apply (x, r))
      · intro x _ y _ h
        exact (point_eq_iff.mp h).1
      · intro w hw
        obtain ⟨⟨x, s⟩, rfl⟩ := (pointEquiv M d).surjective w
        have hsr : s = r := by
          simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mp hw).2
        subst s
        exact ⟨x, (mem_fiber W r x).mpr (Finset.mem_filter.mp hw).1, rfl⟩

/-- Embed the common complement in the subgroup of multiples of `d`. -/
def liftComplement (C : Finset (ZMod M)) : Finset (ZMod (M * d)) :=
  C.image (fun c => point c (0 : ZMod d))

/-- A fixed complement for every residue fiber tiles the full cyclic set. -/
theorem lift_fiber_tilings [NeZero M] [NeZero d] (W : Finset (ZMod (M * d)))
    (C : Finset (ZMod M)) (h : ∀ r, FugledePrimePower.TilesWith (fiber W r) C) :
    FugledePrimePower.TilesWith W (liftComplement (d := d) C) := by
  intro z
  obtain ⟨⟨y, r⟩, rfl⟩ := (pointEquiv M d).surjective z
  obtain ⟨⟨u, c⟩, hsum, hunique⟩ := h r y
  let w : W := ⟨point u.val r, (mem_fiber W r u.val).mp u.property⟩
  let v : liftComplement (d := d) C :=
    ⟨point c.val (0 : ZMod d), Finset.mem_image.mpr ⟨c.val, c.property, rfl⟩⟩
  refine ⟨(w, v), ?_, ?_⟩
  · change point u.val r + point c.val (0 : ZMod d) = point y r
    rw [point_add_zero]
    exact congrArg (fun t : ZMod M => point t r) hsum
  · rintro ⟨⟨w', hw'⟩, ⟨v', hv'⟩⟩ hsum'
    obtain ⟨⟨x, s⟩, rfl⟩ := (pointEquiv M d).surjective w'
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hv'
    change point x s + point c' (0 : ZMod d) = point y r at hsum'
    rw [point_add_zero] at hsum'
    obtain ⟨hxy, hsr⟩ := point_eq_iff.mp hsum'
    subst s
    let u' : fiber W r := ⟨x, (mem_fiber W r x).mpr hw'⟩
    let c'' : C := ⟨c', hc'⟩
    have hpair := hunique (u', c'') hxy
    have hu : x = u.val := congrArg (fun p : fiber W r × C => p.1.val) hpair
    have hc : c' = c.val := congrArg (fun p : fiber W r × C => p.2.val) hpair
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun t : ZMod M => point t r) hu
    · apply Subtype.ext
      exact congrArg (fun t : ZMod M => point t (0 : ZMod d)) hc

#print axioms point
#print axioms point_val
#print axioms pointEquiv
#print axioms pointEquiv_apply
#print axioms point_eq_iff
#print axioms point_add_zero
#print axioms fiber
#print axioms mem_fiber
#print axioms card_eq_sum_fibers
#print axioms liftComplement
#print axioms lift_fiber_tilings

end FugledeCyclicFibers
