import Mathlib

/-!
# Affine coordinates for primitive solvable permutation groups

This is the primitive-action input to the transitive cover and large-orbit
generator estimates used by Roney-Dougal and Tracey, §§6 and 8, arXiv:2503.05416.
The regular elementary abelian subgroup formulation is the classical affine
case, used in arXiv:2211.16558. The merged H3 proof by @ignacio-rocco
in lefttosolve2/open-math-agents#35557 also uses a regular elementary abelian
subgroup for the Dixon order bound. Here the full action receives a single
affine coordinate equivalence, which also gives a common conjugacy container.
-/

namespace Unit19PrimitiveAffine

variable {G X : Type*} [Group G] [MulAction G X]

private theorem normal_isPretransitive [FaithfulSMul G X] [MulAction.IsQuasiPreprimitive G X]
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : MulAction.IsPretransitive N X := by
  apply MulAction.IsQuasiPreprimitive.isPretransitive_of_normal
  intro hfixed
  apply hN
  apply eq_bot_iff.mpr
  intro g hg
  apply Subgroup.mem_bot.mpr
  apply eq_of_smul_eq_smul (α := X)
  intro x
  rw [one_smul]
  have hx : x ∈ MulAction.fixedPoints N X := hfixed.symm ▸ Set.mem_univ x
  exact (MulAction.mem_fixedPoints.mp hx) ⟨g, hg⟩

private theorem orbitMap_injective [FaithfulSMul G X]
    (N : Subgroup G) [MulAction.IsPretransitive N X] (hcomm : ∀ a b : N, a * b = b * a)
    (x : X) : Function.Injective (fun a : N => a • x) := by
  intro a b h
  change a • x = b • x at h
  apply Subtype.ext
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨t, rfl⟩ := MulAction.exists_smul_eq N x y
  change a • (t • x) = b • (t • x)
  rw [← mul_smul, ← mul_smul, hcomm a t, hcomm b t, mul_smul, mul_smul, h]

private theorem top_ne_bot_of_action [MulAction.IsPretransitive G X] [Nontrivial X] :
    (⊤ : Subgroup G) ≠ ⊥ := by
  intro he
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
  have hmem : g ∈ (⊥ : Subgroup G) := he ▸ Subgroup.mem_top g
  have h1 : g = 1 := Subgroup.mem_bot.mp hmem
  exact hxy (by simpa [h1] using hg)

private theorem exists_last_commutative [Group.IsSolvable G]
    (hG : (⊤ : Subgroup G) ≠ ⊥) :
    ∃ (N : Subgroup G), N ≠ ⊥ ∧ N.Normal ∧ (∀ x y : N, x * y = y * x) := by
  classical
  have hsolv : ∃ k, derivedSeries G k = ⊥ := Group.IsSolvable.solvable
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hsolv = k + 1 := by
    cases h : Nat.find hsolv with
    | zero =>
      have he := Nat.find_spec hsolv
      rw [h, derivedSeries_zero] at he
      exact (hG he).elim
    | succ k => exact ⟨k, rfl⟩
  refine ⟨derivedSeries G k, ?_, derivedSeries_normal G k, ?_⟩
  · intro h
    have hm := Nat.find_min' hsolv h
    omega
  · intro a b
    have hh : ⁅derivedSeries G k, derivedSeries G k⁆ = ⊥ := by
      rw [← derivedSeries_succ, ← hk]
      exact Nat.find_spec hsolv
    have hmem := Subgroup.commutator_mem_commutator a.property b.property
    rw [hh] at hmem
    exact Subtype.ext ((commutatorElement_eq_one_iff_commute.mp (Subgroup.mem_bot.mp hmem)).eq)

/-- A finite, faithful, quasiprimitive solvable action on at least two points
has a regular normal abelian subgroup of prime exponent. -/
theorem regular_prime_exponent [Finite G] [FaithfulSMul G X]
    [MulAction.IsQuasiPreprimitive G X] [Nontrivial X] [Group.IsSolvable G] (x : X) :
    ∃ (N : Subgroup G) (p : ℕ), N.Normal ∧ p.Prime ∧
      (∀ a b : N, a * b = b * a) ∧ (∀ a : N, a ^ p = 1) ∧
      Function.Bijective (fun a : N => a • x) := by
  classical
  obtain ⟨N, hN, hNormal, hcomm⟩ := exists_last_commutative (top_ne_bot_of_action (G := G) (X := X))
  let _ : N.Normal := hNormal
  let _ : MulAction.IsPretransitive N X := normal_isPretransitive N hN
  have hi := orbitMap_injective N hcomm x
  have hs : Function.Surjective (fun a : N => a • x) := fun y => MulAction.exists_smul_eq N x y
  obtain ⟨z, hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
  let _ : Nontrivial N := ⟨⟨z, 1, hz⟩⟩
  let _ : Fintype N := Fintype.ofFinite N
  have hcount : 1 < Nat.card N := by simpa [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := N)
  let p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime (ne_of_gt hcount)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := N) p (Nat.minFac_dvd (Nat.card N))
  let P : Subgroup G :=
    { carrier := {a | a ∈ N ∧ a ^ p = 1}
      one_mem' := ⟨N.one_mem, one_pow p⟩
      mul_mem' := by
        intro a b ha hb
        refine ⟨N.mul_mem ha.1 hb.1, ?_⟩
        have hab : Commute a b := congrArg Subtype.val (hcomm ⟨a, ha.1⟩ ⟨b, hb.1⟩)
        rw [hab.mul_pow, ha.2, hb.2, mul_one]
      inv_mem' := by
        intro a ha
        exact ⟨N.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hPN : P ≤ N := fun _ h => h.1
  let _ : P.Normal := ⟨fun a ha g =>
    ⟨hNormal.conj_mem a ha.1 g, by rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
  have hP : P ≠ ⊥ := by
    apply Subgroup.ne_bot_iff_exists_ne_one.mpr
    have hapow : a ^ p = 1 := by rw [← ha, pow_orderOf_eq_one]
    let ap : P := ⟨a, a.property, congrArg (fun b : N => (b : G)) hapow⟩
    refine ⟨ap, fun h => ?_⟩
    have ha1 : a = 1 := Subtype.ext (congrArg (fun b : P => (b : G)) h)
    exact hp.ne_one (by simpa [ha1] using ha.symm)
  let _ : MulAction.IsPretransitive P X := normal_isPretransitive P hP
  refine ⟨N, p, hNormal, hp, hcomm, ?_, hi, hs⟩
  intro b
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq P x (b • x)
  let v : N := ⟨u, hPN u.property⟩
  have hv : v = b := hi hu
  rw [← hv]
  exact Subtype.ext u.property.2

private theorem exists_fin_coordinates (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] [Finite V] : ∃ d : ℕ, Nonempty (V ≃ₗ[K] (Fin d → K)) := by
  classical
  let I := Module.Basis.ofVectorSpaceIndex K V
  let _ : Fintype I := Fintype.ofFinite I
  exact ⟨Fintype.card I,
    ⟨((Module.Basis.ofVectorSpace K V).reindex (Fintype.equivFin I)).equivFun⟩⟩

/-- Coordinates taking the given faithful solvable action to affine maps.
The coordinate equivalence is the same for every element of the acting group. -/
theorem exists_affine_coordinates [Finite G] [FaithfulSMul G X]
    [MulAction.IsQuasiPreprimitive G X] [Nontrivial X] [Group.IsSolvable G] :
    ∃ p d : ℕ, p.Prime ∧ 0 < d ∧ ∃ e : X ≃ (Fin d → ZMod p),
      ∀ g : G, ∃ b : Fin d → ZMod p, ∃ A : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p),
        ∀ x, e (g • x) = b + A (e x) := by
  classical
  let x₀ : X := Classical.choice inferInstance
  obtain ⟨N, p, hn, hp, hcomm, hexp, hreg⟩ := regular_prime_exponent (G := G) x₀
  let _ : N.Normal := hn
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hcomm }
  let _ : AddCommGroup (Additive N) := inferInstance
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (Additive N) := AddCommGroup.zmodModule fun a => hexp a.toMul
  let _ : Finite (Additive N) := Finite.of_equiv N Additive.ofMul
  obtain ⟨d, ⟨coords⟩⟩ := exists_fin_coordinates (ZMod p) (Additive N)
  let orbit : N ≃ X := Equiv.ofBijective (fun a : N => a • x₀) hreg
  let e : X ≃ (Fin d → ZMod p) := orbit.symm.trans (Additive.ofMul.trans coords.toEquiv)
  have hd : 0 < d := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    by_contra! hz
    apply hxy (e.injective ?_)
    funext i
    have hb := i.isLt
    omega
  have he (a : N) : e (orbit a) = coords.toEquiv (Additive.ofMul a) := by simp [e]
  refine ⟨p, d, hp, hd, e, fun g => ?_⟩
  let t : N := orbit.symm (g • x₀)
  let cg : MulAut N := MulAut.conjNormal (H := N) g
  let ca : Additive N ≃+ Additive N := MulEquiv.toAdditive cg
  let A : Additive N ≃ₗ[ZMod p] Additive N := LinearEquiv.ofBijective
    (ca.toAddMonoidHom.toZModLinearMap p) ca.bijective
  refine ⟨coords.toEquiv (Additive.ofMul t), coords.symm.trans (A.trans coords), ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := orbit.surjective x
  have ht : (t : G) • x₀ = g • x₀ := orbit.apply_symm_apply (g • x₀)
  have hg : g • orbit a = orbit (cg a * t) := by
    change g • ((a : G) • x₀) = ((cg a : G) * (t : G)) • x₀
    rw [mul_smul, ht]
    change g • ((a : G) • x₀) = ((MulAut.conjNormal (H := N) g a : G) • (g • x₀))
    rw [MulAut.conjNormal_apply, ← mul_smul, ← mul_smul]
    congr 1
    group
  rw [hg]
  simp only [he]
  change coords.toEquiv (Additive.ofMul (cg a) + Additive.ofMul t) =
    coords.toEquiv (Additive.ofMul t) +
      coords.toEquiv (A.toEquiv (coords.toEquiv.symm (coords.toEquiv (Additive.ofMul a))))
  rw [Equiv.symm_apply_apply]
  change coords.toEquiv (Additive.ofMul (cg a) + Additive.ofMul t) =
    coords.toEquiv (Additive.ofMul t) + coords.toEquiv (Additive.ofMul (cg a))
  exact (coords.toAddEquiv.map_add _ _).trans (add_comm _ _)

/-- Bound the order by the images of an affine base of `d + 1` points. -/
theorem card_le_pow_of_affine [Finite G] [Finite X] [FaithfulSMul G X]
    {p d : ℕ} (e : X ≃ (Fin d → ZMod p))
    (hAffine : ∀ g : G, ∃ b : Fin d → ZMod p,
      ∃ A : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p), ∀ x, e (g • x) = b + A (e x)) :
    Nat.card G ≤ (Nat.card X) ^ (d + 1) := by
  let B := Pi.basisFun (ZMod p) (Fin d)
  let base : Fin (d + 1) → X := Fin.cases (e.symm 0) (fun i => e.symm (B i))
  let f (g : G) (i : Fin (d + 1)) : X := g • base i
  have hi : Function.Injective f := by
    intro g h heq
    obtain ⟨b, A, hA⟩ := hAffine g
    obtain ⟨c, C, hC⟩ := hAffine h
    have hzero := congrArg e (congrFun heq (0 : Fin (d + 1)))
    change e (g • e.symm 0) = e (h • e.symm 0) at hzero
    have hbc : b = c := by simpa only [hA, hC, Equiv.apply_symm_apply, map_zero, add_zero] using hzero
    subst c
    have hab : A.toLinearMap = C.toLinearMap := by
      apply B.ext
      intro i
      have hsi := congrArg e (congrFun heq i.succ)
      change e (g • e.symm (B i)) = e (h • e.symm (B i)) at hsi
      change A (B i) = C (B i)
      simpa only [hA, hC, Equiv.apply_symm_apply, add_right_inj] using hsi
    apply eq_of_smul_eq_smul (α := X)
    intro x
    apply e.injective
    have hc := LinearMap.congr_fun hab (e x)
    exact (hA x).trans ((congrArg (b + ·) hc).trans (hC x).symm)
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective f hi

theorem card_le_pow_log [Finite G] [Finite X] [FaithfulSMul G X]
    [MulAction.IsQuasiPreprimitive G X] [Nontrivial X] [Group.IsSolvable G] :
    Nat.card G ≤ (Nat.card X) ^ (Nat.log 2 (Nat.card X) + 1) := by
  obtain ⟨p, d, hp, hd, e, he⟩ := exists_affine_coordinates (G := G) (X := X)
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  have hdegree : Nat.card X = p ^ d := by
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  have hlog : d ≤ Nat.log 2 (Nat.card X) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [hdegree]
    exact Nat.pow_le_pow_left hp.two_le d
  have hpos : 0 < Nat.card X := Nat.card_pos
  exact (card_le_pow_of_affine e he).trans (Nat.pow_le_pow_right hpos (Nat.succ_le_succ hlog))

/-- The affine permutations relative to a fixed coordinate equivalence. -/
def affinePermutations {p d : ℕ} (e : X ≃ (Fin d → ZMod p)) : Subgroup (Equiv.Perm X) where
  carrier := {σ | ∃ b : Fin d → ZMod p,
    ∃ A : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p), ∀ x, e (σ x) = b + A (e x)}
  one_mem' := ⟨0, LinearEquiv.refl _ _, by simp⟩
  mul_mem' := by
    rintro σ τ ⟨b, A, hσ⟩ ⟨c, B, hτ⟩
    refine ⟨b + A c, B.trans A, fun x => ?_⟩
    simp only [Equiv.Perm.mul_apply, hσ, hτ, map_add, LinearEquiv.trans_apply, add_assoc]
  inv_mem' := by
    rintro σ ⟨b, A, hσ⟩
    refine ⟨-A.symm b, A.symm, fun x => ?_⟩
    have h := hσ (σ⁻¹ x)
    change e (σ (σ.symm x)) = b + A (e (σ.symm x)) at h
    rw [Equiv.apply_symm_apply] at h
    have h' := congrArg (fun v => A.symm v) h
    simp only [map_add, LinearEquiv.symm_apply_apply] at h'
    change e (σ.symm x) = -A.symm b + A.symm (e x)
    rw [h']
    abel

theorem card_affinePermutations_le [Finite X] {p d : ℕ} (e : X ≃ (Fin d → ZMod p)) :
    Nat.card (affinePermutations e) ≤ (Nat.card X) ^ (d + 1) :=
  card_le_pow_of_affine e (fun σ => σ.property)

private theorem prime_power_coordinates_unique {p q d k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : 0 < d) (h : p ^ d = q ^ k) : p = q ∧ d = k := by
  have hdiv : p ∣ q ^ k := by
    rw [← h]
    exact dvd_pow_self p hd.ne'
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdiv)
  subst q
  exact ⟨rfl, (Nat.pow_right_inj hp.one_lt).mp h⟩

/-- At a fixed prime-power degree a single affine subgroup of the ambient symmetric
group contains a conjugate of every solvable primitive subgroup of that degree. -/
theorem common_affine_container (n p d : ℕ) (hp : p.Prime) (hd : 0 < d) (hn : n = p ^ d) :
    ∃ K : Subgroup (Equiv.Perm (Fin n)), Nat.card K ≤ n ^ (d + 1) ∧
      ∀ D : Subgroup (Equiv.Perm (Fin n)), Group.IsSolvable D → MulAction.IsPreprimitive D (Fin n) →
        ∃ g : Equiv.Perm (Fin n), D.map (MulAut.conj g).toMonoidHom ≤ K := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let e : Fin n ≃ (Fin d → ZMod p) := Fintype.equivOfCardEq (by simp [hn, ZMod.card])
  refine ⟨affinePermutations e, by simpa only [Nat.card_fin] using card_affinePermutations_le e, ?_⟩
  intro D hsolv hprim
  let _ : Group.IsSolvable D := hsolv
  let _ : MulAction.IsPreprimitive D (Fin n) := hprim
  have hlarge : p ≤ n := by simpa [hn] using Nat.pow_le_pow_right hp.pos (show 1 ≤ d from hd)
  have h₂ : 2 ≤ n := hp.two_le.trans hlarge
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩,
    (fun h => by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega)⟩⟩
  obtain ⟨q, k, hq, _, e', haff⟩ := exists_affine_coordinates (G := D) (X := Fin n)
  have hq0 : NeZero q := ⟨hq.ne_zero⟩
  have hqdeg : n = q ^ k := by
    have hcard := Nat.card_congr e'
    rwa [Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card] at hcard
  obtain ⟨rfl, rfl⟩ := prime_power_coordinates_unique hp hq hd (hn.symm.trans hqdeg)
  let g : Equiv.Perm (Fin n) := e'.trans e.symm
  have hg (x : Fin n) : e (g x) = e' x := by simp [g]
  refine ⟨g, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨b, A, hA⟩ := haff ⟨σ, hσ⟩
  refine ⟨b, A, ?_⟩
  intro x
  have hgx : e' (g⁻¹ x) = e x := by
    change e' (g.symm x) = e x
    rw [← hg (g.symm x), Equiv.apply_symm_apply]
  have ht : e' (σ (g⁻¹ x)) = b + A (e' (g⁻¹ x)) := hA (g⁻¹ x)
  rw [hgx] at ht
  simpa [MulAut.conj_apply, Equiv.Perm.mul_apply, hg] using ht

end Unit19PrimitiveAffine

#print axioms Unit19PrimitiveAffine.regular_prime_exponent
#print axioms Unit19PrimitiveAffine.exists_affine_coordinates
#print axioms Unit19PrimitiveAffine.card_le_pow_of_affine
#print axioms Unit19PrimitiveAffine.card_le_pow_log
#print axioms Unit19PrimitiveAffine.card_affinePermutations_le
#print axioms Unit19PrimitiveAffine.common_affine_container
