import Green26AcceptedH3

/-!
# A uniform permanent bound for bases with a common bounded block structure

This uses the nonzero stacked identity and column multilinearity from
N. Alon, N. Linial, and R. Meshulam, *Additive Bases of Vector Spaces over
Prime Fields*, J. Combin. Theory Ser. A 57 (1991), 203–210, §3.
Selecting one column from each reserved basis proves the bound per block.
The common block upper triangular order gives the factorization and permits
reuse of the basis indices across blocks.
-/

open scoped BigOperators

namespace Green26BlockPermanent

/-- The permanent of a block upper triangular matrix is the product of the permanents
of its diagonal blocks, including empty blocks. -/
theorem permanent_blockTriangular {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [LinearOrder α] [CommSemiring R] {M : Matrix ι ι R} {b : ι → α}
    (h : M.BlockTriangular b) :
    M.permanent = ∏ a : α, (M.toSquareBlock b a).permanent := by
  classical
  let glue := fun e : ∀ a, Equiv.Perm {i // b i = a} => Equiv.ofFiberEquiv (f := b) (g := b) e
  have glue_apply (e : ∀ a, Equiv.Perm {i // b i = a}) (a) (i : {i // b i = a}) :
      glue e i = (e a i : ι) := by
    rcases i with ⟨i, rfl⟩
    rfl
  simp only [Matrix.permanent, Fintype.prod_sum]
  symm
  apply Fintype.sum_of_injective glue
  · intro e e' he
    funext a
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact (glue_apply e a i).symm.trans ((Equiv.congr_fun he i).trans (glue_apply e' a i))
  · intro σ hout
    by_contra hprod
    have hle (i : ι) : b (σ i) ≤ b i := by
      by_contra! hgt
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (h hgt))
    have heq (i : ι) : b (σ i) = b i := by
      apply le_antisymm (hle i)
      simpa using Equiv.Perm.perm_symm_on_of_perm_on_finite (f := σ)
        (p := fun j => b j ≤ b (σ i)) (fun j hj => (hle j).trans hj) (x := σ i) (le_refl _)
    apply hout
    refine ⟨fun a => Equiv.Perm.subtypePerm σ (p := fun i => b i = a)
      (fun i => by rw [heq i]), ?_⟩
    ext i
    rfl
  · intro e
    rw [← Fintype.prod_fiberwise b (fun i => M (glue e i) i)]
    apply Finset.prod_congr rfl
    intro a _
    apply Finset.prod_congr rfl
    intro i _
    change M (e a i) i = M (glue e i) i
    rw [glue_apply e a i]

end Green26BlockPermanent

#print axioms Green26BlockPermanent.permanent_blockTriangular

namespace Green26BlockPermanent

open scoped BigOperators

private theorem permanent_column_combinations {ι J R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [CommSemiring R]
    (v : ι → J → ι → R) (a : ι → J → R) :
    (Matrix.of fun i c => ∑ j, a c j * v c j i).permanent =
      ∑ f : ι → J, (∏ c, a c (f c)) * (Matrix.of fun i c => v c (f c) i).permanent := by
  classical
  simp only [Matrix.permanent, Matrix.of_apply]
  calc
    _ = ∑ σ : Equiv.Perm ι, ∑ f : ι → J, ∏ c, a c (f c) * v c (f c) (σ c) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      exact Fintype.prod_sum (fun c j => a c j * v c j (σ c))
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.prod_mul_distrib, Finset.mul_sum]

private def stackedIdentity (p : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix (Fin (p - 1) × ι) (Fin (p - 1) × ι) (ZMod p) :=
  Matrix.of fun r c => if r.2 = c.2 then 1 else 0

private theorem choose_from_reserved_bases {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin (p - 1) × ι → Matrix ι ι (ZMod p)) (hB : ∀ i, IsUnit (B i).det)
    (hseed : (stackedIdentity p ι).permanent ≠ 0) :
    ∃ f : Fin (p - 1) × ι → ι,
      (Matrix.of fun r c : Fin (p - 1) × ι => B c r.2 (f c)).permanent ≠ 0 := by
  classical
  let unitColumn (c : Fin (p - 1) × ι) (i : ι) : ZMod p := if i = c.2 then 1 else 0
  let a (c : Fin (p - 1) × ι) : ι → ZMod p :=
    (B c)⁻¹.mulVec (unitColumn c)
  have hrepr (c : Fin (p - 1) × ι) : (B c).mulVec (a c) = unitColumn c := by
    change (B c).mulVec ((B c)⁻¹.mulVec (unitColumn c)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hB c), Matrix.one_mulVec]
  have hmatrix : stackedIdentity p ι =
      Matrix.of (fun r c : Fin (p - 1) × ι => ∑ j, a c j * B c r.2 j) := by
    ext r c
    change unitColumn c r.2 = ∑ j, a c j * B c r.2 j
    simpa only [Matrix.mulVec, dotProduct, mul_comm] using (congrFun (hrepr c) r.2).symm
  by_contra! h
  apply hseed
  rw [hmatrix, permanent_column_combinations (fun c j r => B c r.2 j) a]
  simp only [h, mul_zero, Finset.sum_const_zero]

end Green26BlockPermanent

namespace Green26BlockPermanent

open scoped BigOperators

private theorem permanent_submatrix_equiv {ι J R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [CommSemiring R] (M : Matrix ι ι R) (e : J ≃ ι) :
    (M.submatrix e e).permanent = M.permanent := by
  simp only [Matrix.permanent]
  apply Fintype.sum_equiv (Equiv.permCongr e)
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp

private theorem stackedIdentity_permanent_ne_zero {p : ℕ} [Fact p.Prime] (ι : Type*)
    [Fintype ι] [DecidableEq ι] : (stackedIdentity p ι).permanent ≠ 0 := by
  classical
  let e := Fintype.equivFin ι
  let b : Fin (p - 1) × ι → Fin (Fintype.card ι) := fun s => e s.2
  have htri : (stackedIdentity p ι).BlockTriangular b := by
    intro r c hlt
    exact if_neg (fun h => (ne_of_lt hlt) (congrArg e h.symm))
  rw [permanent_blockTriangular htri, Finset.prod_ne_zero_iff]
  intro a _
  let T := {s : Fin (p - 1) × ι // b s = a}
  have hcoord (s : T) : s.val.2 = e.symm a := by
    apply e.injective
    exact s.property.trans (e.apply_symm_apply a).symm
  let indices : T ≃ Fin (p - 1) :=
    ⟨fun s => s.val.1, fun k => ⟨(k, e.symm a), e.apply_symm_apply a⟩,
      fun s => Subtype.ext (Prod.ext rfl (hcoord s).symm), fun _ => rfl⟩
  have hcard : Fintype.card T = p - 1 := (Fintype.card_congr indices).trans (Fintype.card_fin _)
  have hones : (stackedIdentity p ι).toSquareBlock b a =
      Matrix.of (fun _ _ : T => (1 : ZMod p)) := by
    ext r c
    change (if r.val.2 = c.val.2 then (1 : ZMod p) else 0) = 1
    rw [if_pos ((hcoord r).trans (hcoord c).symm)]
  have hcount : (Matrix.of (fun _ _ : T => (1 : ZMod p))).permanent =
      (Nat.factorial (p - 1) : ZMod p) := by
    simp [Matrix.permanent, Fintype.card_perm, hcard]
  rw [hones, hcount]
  intro hzero
  have hp : p.Prime := Fact.out
  have hle := hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  exact (not_le_of_gt (Nat.sub_lt hp.pos Nat.one_pos)) hle

/-- With a separate basis reserved for each slot, one can choose one column per
basis and obtain a nonzero permanent after stacking the rows. -/
theorem exists_one_column_per_basis {p : ℕ} [Fact p.Prime] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : Fin (p - 1) × ι → Matrix ι ι (ZMod p))
    (hB : ∀ i, IsUnit (B i).det) :
    ∃ f : Fin (p - 1) × ι → ι,
      (Matrix.of fun r c : Fin (p - 1) × ι => B c r.2 (f c)).permanent ≠ 0 :=
  choose_from_reserved_bases B hB (stackedIdentity_permanent_ne_zero ι)

private def splitByBlock {ι α : Type*} (K : Type*) (b : ι → α) :
    K × ι ≃ Σ a, K × {j : ι // b j = a} where
  toFun s := ⟨b s.2, (s.1, ⟨s.2, rfl⟩)⟩
  invFun s := (s.2.1, s.2.2.val)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a, k, j, hj⟩
    subst a
    rfl

private def blockSlots {ι α : Type*} (K : Type*) (b : ι → α) (a : α) :
    K × {j : ι // b j = a} ≃ {s : K × ι // b s.2 = a} where
  toFun s := ⟨(s.1, s.2.val), s.2.property⟩
  invFun s := (s.val.1, ⟨s.val.2, s.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a common block upper triangular order with blocks of size at most `d`,
`(p-1)*d` input bases suffice independently of the total dimension. The slots
select actual occurrences in the input pool. -/
theorem exists_stacked_columns_of_common_blocks {p : ℕ} [Fact p.Prime] {n r d : ℕ}
    (b : Fin n → Fin r) (hb : ∀ a, Fintype.card {j : Fin n // b j = a} ≤ d)
    (B : Fin ((p - 1) * d) → Matrix (Fin n) (Fin n) (ZMod p))
    (hB : ∀ i, IsUnit (B i).det) (htri : ∀ i, (B i).BlockTriangular b) :
    ∃ σ : Fin (p - 1) × Fin n ↪ Fin ((p - 1) * d) × Fin n,
      (Matrix.of fun u v : Fin (p - 1) × Fin n =>
        B (σ v).1 u.2 (σ v).2).permanent ≠ 0 := by
  classical
  let C := (p - 1) * d
  let I (a : Fin r) := {j : Fin n // b j = a}
  have hreserve (a : Fin r) : Nonempty ((Fin (p - 1) × I a) ↪ Fin C) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_fin, C]
    exact Nat.mul_le_mul_left _ (hb a)
  let reserve (a : Fin r) := Classical.choice (hreserve a)
  let block (a : Fin r) (s : Fin (p - 1) × I a) : Matrix (I a) (I a) (ZMod p) :=
    (B (reserve a s)).toSquareBlock b a
  have hblock (a : Fin r) (s : Fin (p - 1) × I a) : IsUnit (block a s).det := by
    have hd := (hB (reserve a s)).ne_zero
    rw [(htri (reserve a s)).det_fintype] at hd
    exact isUnit_iff_ne_zero.mpr ((Finset.prod_ne_zero_iff.mp hd) a (Finset.mem_univ a))
  have hchoose (a : Fin r) := exists_one_column_per_basis (block a) (hblock a)
  choose column hcolumn using hchoose
  let select (a : Fin r) : Fin (p - 1) × I a ↪ Fin C × I a :=
    ⟨fun s => (reserve a s, column a s),
      fun _ _ he => (reserve a).injective (congrArg Prod.fst he)⟩
  let σ := (splitByBlock (Fin (p - 1)) b).toEmbedding.trans
    (((Function.Embedding.refl (Fin r)).sigmaMap select).trans
      (splitByBlock (Fin C) b).symm.toEmbedding)
  let M : Matrix (Fin (p - 1) × Fin n) (Fin (p - 1) × Fin n) (ZMod p) :=
    Matrix.of fun u v => B (σ v).1 u.2 (σ v).2
  have hpreserve (s : Fin (p - 1) × Fin n) : b (σ s).2 = b s.2 :=
    (column (b s.2) (s.1, ⟨s.2, rfl⟩)).property
  have hM : M.BlockTriangular (fun s => b s.2) := by
    intro u v hlt
    apply htri (σ v).1
    rwa [hpreserve v]
  refine ⟨σ, ?_⟩
  change M.permanent ≠ 0
  rw [permanent_blockTriangular hM, Finset.prod_ne_zero_iff]
  intro a _
  let e := blockSlots (Fin (p - 1)) b a
  have hlocal :
      ((M.toSquareBlock (fun s => b s.2) a).submatrix e e) =
        Matrix.of (fun u v : Fin (p - 1) × I a => block a v u.2 (column a v)) := by
    ext u v
    rcases v with ⟨k, ⟨j, hj⟩⟩
    subst a
    rfl
  rw [← permanent_submatrix_equiv _ e, hlocal]
  exact hcolumn a

#print axioms exists_one_column_per_basis
#print axioms exists_stacked_columns_of_common_blocks

end Green26BlockPermanent

namespace Green26BlockPermanent

open scoped Pointwise

/-- The cube sum from Green26 in the presence of a common block order. Each cube
has a linear representative whose matrix preserves that order. -/
theorem sum_cubes_of_common_blocks {p : ℕ} [Fact p.Prime] {n r d : ℕ}
    (b : Fin n → Fin r) (hb : ∀ a, Fintype.card {j : Fin n // b j = a} ≤ d)
    (A : Fin ((p - 1) * d) → Set (𝔽 p n))
    (hA : ∀ i, ∃ φ : 𝔽 p n ≃ₗ[ZMod p] 𝔽 p n,
      A i = φ '' Green26.StandardCube n ∧
      (LinearMap.toMatrix' (φ : 𝔽 p n →ₗ[ZMod p] 𝔽 p n)).BlockTriangular b) :
    ∑ i, A i = Set.univ := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let C := (p - 1) * d
  choose φ hφ htri using hA
  let B : Fin C → Matrix (Fin n) (Fin n) (ZMod p) :=
    fun i => LinearMap.toMatrix' (φ i : 𝔽 p n →ₗ[ZMod p] 𝔽 p n)
  have hB : ∀ i, IsUnit (B i).det := by
    intro i
    apply Matrix.isUnit_det_of_right_inverse
      (B := LinearMap.toMatrix' ((φ i).symm : 𝔽 p n →ₗ[ZMod p] 𝔽 p n))
    rw [← LinearMap.toMatrix'_comp]
    simp
  obtain ⟨σ, hσ⟩ := exists_stacked_columns_of_common_blocks b hb B hB htri
  have h3 : OMA.R_Green26_green_26_variants_open_R1.H3 := OMA.solution
  -- This application is the tail of LordMike's merged R1.large_prime.
  -- The accepted H3 proof imported here is by @ivillar.
  refine Set.eq_univ_of_forall fun v => ?_
  rw [Set.mem_fintype_sum]
  obtain ⟨x, hx01, hx⟩ := h3 (ZMod p) (Fin (p - 1) × Fin n) _ hσ
    (fun kr => v kr.2 + ((kr.1.val + 1 : ℕ) : ZMod p))
  -- the `p - 1` copies of row `r` force coordinate `r` to equal `v r`
  have hy : ∀ r, ∑ c, B (σ c).1 r (σ c).2 * x c = v r := by
    intro r
    by_contra hne
    have hd0 : ∑ c, B (σ c).1 r (σ c).2 * x c - v r ≠ 0 := sub_ne_zero.mpr hne
    have hval : 0 < (∑ c, B (σ c).1 r (σ c).2 * x c - v r).val := (ZMod.val_pos).mpr hd0
    have hlt : (∑ c, B (σ c).1 r (σ c).2 * x c - v r).val < p := ZMod.val_lt _
    have hk : (∑ c, B (σ c).1 r (σ c).2 * x c - v r).val - 1 < p - 1 := by omega
    apply hx (⟨(∑ c, B (σ c).1 r (σ c).2 * x c - v r).val - 1, hk⟩, r)
    show ∑ c, B (σ c).1 r (σ c).2 * x c
      = v r + (((∑ c, B (σ c).1 r (σ c).2 * x c - v r).val - 1 + 1 : ℕ) : ZMod p)
    rw [Nat.sub_add_cancel hval, ZMod.natCast_zmod_val]
    ring
  -- spread the chosen columns over the `C` cubes
  let w : Fin C × Fin n → ZMod p := fun q => ∑ c, if σ c = q then x c else 0
  have hw01 : ∀ q, w q = 0 ∨ w q = 1 := by
    intro q
    by_cases hq : ∃ c₀, σ c₀ = q
    · obtain ⟨c₀, rfl⟩ := hq
      have hwc : w (σ c₀) = x c₀ := by
        simp only [w, σ.injective.eq_iff]
        simp
      rw [hwc]
      exact hx01 c₀
    · left
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg (fun h => hq ⟨c, h⟩)]
  refine ⟨fun i => φ i (fun j => w (i, j)), fun i => ?_, ?_⟩
  · rw [hφ i]
    exact ⟨fun j => w (i, j), fun j => hw01 (i, j), rfl⟩
  · funext r
    rw [← hy r, Finset.sum_apply]
    have key : ∀ i, φ i (fun j => w (i, j)) r = ∑ j, B i r j * w (i, j) := by
      intro i
      exact (congrFun (LinearMap.toMatrix'_mulVec (φ i : 𝔽 p n →ₗ[ZMod p] 𝔽 p n)
        (fun j => w (i, j))) r).symm
    simp_rw [key]
    rw [← Fintype.sum_prod_type']
    simp only [w, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp

end Green26BlockPermanent

#print axioms OMA.solution
#print axioms Green26BlockPermanent.sum_cubes_of_common_blocks
