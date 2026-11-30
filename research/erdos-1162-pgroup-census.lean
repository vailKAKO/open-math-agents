import Mathlib

/-!
Finite p-group subgroup counts toward
`Erdos1162.erdos_1162.variants.roney_dougal_tracey`.

The target and definition of `f` are from Formal Conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53, `FormalConjectures/ErdosProblems/1162.lean`.
For the role of fixed-order counts, see Roney-Dougal and Tracey,
*Subgroups of symmetric groups: enumeration and asymptotic properties*, Lemma 2.4,
https://arxiv.org/html/2503.05416v1. The tuple-counting approach is also described
in MechaNuggan's 2026-11-28T14:12 note on the exact Left to Solve target.
-/

namespace KnownAlgebra.Erdos1162

open Function

/-- The original count of all subgroups of the symmetric group of degree `n`. -/
noncomputable def f (n : ℕ) : ℕ := Nat.card (Subgroup (Equiv.Perm (Fin n)))

private theorem subgroup_card_le_of_ne_top {G : Type*} [Group G] [Finite G]
    {p k : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ (k + 1))
    (K : Subgroup G) (hK : K ≠ ⊤) : Nat.card K ≤ p ^ k := by
  have hP : IsPGroup p G := IsPGroup.of_card hG
  obtain ⟨e, he⟩ := hP.index K
  have he₀ : e ≠ 0 := by
    intro h
    apply hK
    exact Subgroup.index_eq_one.mp (by simpa [h] using he)
  have hp : Nat.Prime p := Fact.out
  have hle : p ≤ K.index := by
    rw [he]
    exact le_self_pow₀ hp.one_lt.le he₀
  have hmul := K.card_mul_index
  rw [hG, pow_succ] at hmul
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left (Nat.card K) hle).trans_eq hmul) hp.pos

private theorem subgroup_growth {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {K L : Subgroup G} (hKL : K < L) : Nat.card K * p ≤ Nat.card L := by
  let K' := K.subgroupOf L
  have hEq : Nat.card K' = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKL.le).toEquiv
  obtain ⟨e, he⟩ := (hG.to_subgroup L).index K'
  have he₀ : e ≠ 0 := by
    intro h
    have ht : K' = ⊤ := Subgroup.index_eq_one.mp (by simpa [h] using he)
    have hLK : L ≤ K := by
      intro x hx
      have hx' : (⟨x, hx⟩ : L) ∈ K' := ht ▸ Subgroup.mem_top _
      exact hx'
    exact hKL.not_ge hLK
  have hp : Nat.Prime p := Fact.out
  calc
    Nat.card K * p ≤ Nat.card K * K'.index :=
      Nat.mul_le_mul_left _ (he ▸ le_self_pow₀ hp.one_lt.le he₀)
    _ = Nat.card L := hEq ▸ K'.card_mul_index

private noncomputable def generatorTuples {G : Type*} [Group G] {q : ℕ}
    (pick : Subgroup G → Fin q ↪ G) : (n : ℕ) → Subgroup G → (Fin n → Fin q) → Fin n → G
  | 0, _, _ => Fin.elim0
  | n + 1, K, code =>
      let x := pick K (code 0)
      Fin.cons x (generatorTuples pick n (K ⊔ Subgroup.zpowers x) (fun i => code i.succ))

private theorem generatorTuples_injective {G : Type*} [Group G] {q : ℕ}
    (pick : Subgroup G → Fin q ↪ G) (n : ℕ) (K : Subgroup G) :
    Injective (generatorTuples pick n K) := by
  induction n generalizing K with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro a b h
    rw [generatorTuples, generatorTuples, Fin.cons_inj] at h
    obtain ⟨hhead, htail⟩ := h
    have hzero := (pick K).injective hhead
    rw [← hhead] at htail
    have hsu := ih _ htail
    funext i
    refine Fin.cases hzero (fun j => congrFun hsu j) i

private theorem generatorTuples_span {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] (hpG : IsPGroup p G)
    (pick : Subgroup G → Fin q ↪ G)
    (hout : ∀ K : Subgroup G, K ≠ ⊤ → ∀ i, pick K i ∉ K)
    (n : ℕ) (K : Subgroup G) (code : Fin n → Fin q)
    (hc : Nat.card G ≤ Nat.card K * p ^ n) :
    K ⊔ Subgroup.closure (Set.range (generatorTuples pick n K code)) = ⊤ := by
  induction n generalizing K with
  | zero =>
    have hK : K = ⊤ := by
      by_contra h
      have hg := subgroup_growth hpG (lt_top_iff_ne_top.mpr h)
      have hp : Nat.Prime p := Fact.out
      simp only [pow_zero, mul_one] at hc
      simp only [Subgroup.card_top] at hg
      have hk : Nat.card K < Nat.card K * p := by
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt
          (Nat.card_pos (α := K))
      exact (not_lt_of_ge (hg.trans hc)) hk
    simp [hK]
  | succ n ih =>
    by_cases hK : K = ⊤
    · simp [hK]
    let x := pick K (code 0)
    let L := K ⊔ Subgroup.zpowers x
    have hxL : x ∈ L := (show Subgroup.zpowers x ≤ L from le_sup_right) (Subgroup.mem_zpowers x)
    have hKL : K < L := lt_of_le_of_ne le_sup_left (fun h => hout K hK (code 0)
      ((congrArg (fun S : Subgroup G => x ∈ S) h).mpr hxL))
    have hg := subgroup_growth hpG hKL
    have hc' : Nat.card G ≤ Nat.card L * p ^ n := by
      calc
        Nat.card G ≤ Nat.card K * p ^ (n + 1) := hc
        _ = (Nat.card K * p) * p ^ n := by rw [pow_succ]; ac_rfl
        _ ≤ Nat.card L * p ^ n := Nat.mul_le_mul_right _ hg
    have hL := ih L (fun i => code i.succ) hc'
    simpa only [L, x, generatorTuples, Fin.range_cons, ← Set.singleton_union,
      Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, sup_assoc] using hL

private theorem exists_generatingTuples {G : Type*} [Group G] [Finite G]
    {p k : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ (k + 1)) :
    ∃ e : (Fin (k + 1) → Fin (p ^ k)) ↪ (Fin (k + 1) → G),
      ∀ code, Subgroup.closure (Set.range (e code)) = ⊤ := by
  classical
  let := Fintype.ofFinite G
  have hp : Nat.Prime p := Fact.out
  have hcard : Fintype.card G = p ^ k * p := by
    simpa only [Nat.card_eq_fintype_card, pow_succ] using hG
  have hchoices (K : Subgroup G) :
      ∃ e : Fin (p ^ k) ↪ G, K ≠ ⊤ → ∀ i, e i ∉ K := by
    by_cases hK : K = ⊤
    · have hb : Fintype.card (Fin (p ^ k)) ≤ Fintype.card G := by
        rw [Fintype.card_fin, hcard]
        simpa using Nat.mul_le_mul_left (p ^ k) hp.one_lt.le
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hb
      exact ⟨e, fun h => (h hK).elim⟩
    · have hb : Fintype.card (Fin (p ^ k)) ≤ Fintype.card {x : G // x ∉ K} := by
        rw [Fintype.card_fin, Fintype.card_subtype_compl (· ∈ K), hcard]
        have hc : Fintype.card K ≤ p ^ k := by
          simpa only [Nat.card_eq_fintype_card] using subgroup_card_le_of_ne_top hG K hK
        apply Nat.le_sub_of_add_le
        calc
          p ^ k + Fintype.card K ≤ p ^ k + p ^ k := Nat.add_le_add_left hc _
          _ = p ^ k * 2 := (Nat.mul_two _).symm
          _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hp.two_le
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hb
      exact ⟨e.trans (.subtype _), fun _ i => (e i).property⟩
  choose pick hPick using hchoices
  refine ⟨⟨generatorTuples pick (k + 1) ⊥, generatorTuples_injective pick (k + 1) ⊥⟩, ?_⟩
  intro code
  have hbound : Nat.card G ≤ Nat.card (⊥ : Subgroup G) * p ^ (k + 1) := by
    simpa [Nat.card_eq_fintype_card, pow_succ] using le_of_eq hcard
  simpa using generatorTuples_span (IsPGroup.of_card hG) pick hPick (k + 1) ⊥ code hbound

/-- Upper bound for subgroups of order `p^(k+1)` in a group of order `p^l`. -/
theorem card_subgroups_of_order_pow_succ {G : Type*} [Group G] [Finite G]
    {p l k : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ l) (hkl : k ≤ l) :
    Nat.card {H : Subgroup G // Nat.card H = p ^ (k + 1)} ≤ p ^ ((k + 1) * (l - k)) := by
  classical
  let S := {H : Subgroup G // Nat.card H = p ^ (k + 1)}
  choose e he using fun H : S => exists_generatingTuples H.property
  let encode (a : S × (Fin (k + 1) → Fin (p ^ k))) : Fin (k + 1) → G :=
    a.1.val.subtype ∘ e a.1 a.2
  have hdecode (a : S × (Fin (k + 1) → Fin (p ^ k))) :
      Subgroup.closure (Set.range (encode a)) = a.1.val := by
    change Subgroup.closure (Set.range (a.1.val.subtype ∘ e a.1 a.2)) = a.1.val
    rw [Set.range_comp, ← MonoidHom.map_closure, he]
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hinj : Injective encode := by
    rintro ⟨H, a⟩ ⟨K, b⟩ hab
    have hHK : H = K := Subtype.ext ((hdecode (H, a)).symm.trans
      ((congrArg (fun u => Subgroup.closure (Set.range u)) hab).trans (hdecode (K, b))))
    subst K
    congr 1
    apply (e H).injective
    funext i
    exact Subtype.ext (congrFun hab i)
  have h := Nat.card_le_card_of_injective encode hinj
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, hG, ← pow_mul] at h
  change Nat.card S ≤ _
  have hmul :
      Nat.card S * p ^ (k * (k + 1)) ≤
        p ^ ((k + 1) * (l - k)) * p ^ (k * (k + 1)) := calc
    Nat.card S * p ^ (k * (k + 1)) ≤ p ^ (l * (k + 1)) := h
    _ = p ^ ((k + 1) * (l - k)) * p ^ (k * (k + 1)) := by
      rw [← pow_add, Nat.mul_comm (k + 1) (l - k), ← Nat.add_mul, Nat.sub_add_cancel hkl]
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (Fact.out : p.Prime).pos _)

private theorem four_mul_le_sq_add (a b : ℕ) : a * b * 4 ≤ (a + b) ^ 2 := by
  have h : (a : ℤ) * (b : ℤ) * 4 ≤ ((a : ℤ) + (b : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  exact_mod_cast h

/-- Census by possible orders of subgroups of a finite p-group. -/
theorem card_subgroups_of_card_pow {G : Type*} [Group G] [Finite G]
    {p l : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ l) :
    Nat.card (Subgroup G) ≤ (l + 1) * p ^ ((l + 1) ^ 2 / 4) := by
  classical
  have hp : Nat.Prime p := Fact.out
  have hP : IsPGroup p G := IsPGroup.of_card hG
  have horders (H : Subgroup G) : ∃ k : Fin (l + 1), Nat.card H = p ^ (k : ℕ) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hP.to_subgroup H)
    have hle := H.card_le_card_group
    rw [hk, hG] at hle
    exact ⟨⟨k, Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle)⟩, hk⟩
  choose orderExp horder using horders
  let byOrder (k : Fin (l + 1)) := {H : Subgroup G // Nat.card H = p ^ (k : ℕ)}
  let intoCensus (H : Subgroup G) : Sigma byOrder := ⟨orderExp H, ⟨H, horder H⟩⟩
  have hinj : Injective intoCensus := fun _ _ h =>
    congrArg (fun x : Sigma byOrder => x.2.val) h
  have hcard := Nat.card_le_card_of_injective intoCensus hinj
  rw [Nat.card_sigma] at hcard
  refine hcard.trans ?_
  calc
    (∑ k : Fin (l + 1), Nat.card (byOrder k)) ≤
        ∑ _k : Fin (l + 1), p ^ ((l + 1) ^ 2 / 4) := by
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hk : (k : ℕ) ≤ l := Nat.le_of_lt_succ k.isLt
      rcases e : (k : ℕ) with _ | t
      · have hsub : Subsingleton (byOrder k) := ⟨fun H K => by
          have hs (A : byOrder k) : A.val = ⊥ :=
            Subgroup.card_eq_one.mp (by simpa only [e, pow_zero] using A.property)
          exact Subtype.ext ((hs H).trans (hs K).symm)⟩
        exact (Finite.card_le_one_iff_subsingleton.mpr hsub).trans (Nat.one_le_pow _ _ hp.pos)
      · have htl : t ≤ l := by omega
        have hbound := card_subgroups_of_order_pow_succ hG htl
        change Nat.card {H : Subgroup G // Nat.card H = p ^ (k : ℕ)} ≤ _
        rw [e]
        refine hbound.trans (Nat.pow_le_pow_right hp.pos ?_)
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
        have hs : t + 1 + (l - t) = l + 1 := by omega
        simpa only [hs] using four_mul_le_sq_add (t + 1) (l - t)
    _ = (l + 1) * p ^ ((l + 1) ^ 2 / 4) := by simp

/-- Sylow covering and Legendre's estimate give a uniform census of p-subgroups. -/
theorem card_p_subgroups_perm_le_factorial_mul {p n : ℕ} [Fact p.Prime] :
    let l := n / (p - 1)
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsPGroup p H} ≤
      n.factorial * ((l + 1) * p ^ ((l + 1) ^ 2 / 4)) := by
  classical
  intro l
  let G := Equiv.Perm (Fin n)
  have hG : Nat.card G = n.factorial := by
    simp [G, Nat.card_eq_fintype_card, Fintype.card_perm]
  have hp : Nat.Prime p := Fact.out
  have hSylow := Nat.factorization_factorial_le_div_pred hp n
  let P₀ : Sylow p G := default
  have hnum : Nat.card (Sylow p G) ≤ n.factorial := hG ▸
    Nat.card_le_card_of_surjective _ (MulAction.surjective_smul (M := G) P₀)
  let _ := Fintype.ofFinite (Sylow p G)
  let cover (a : Σ P : Sylow p G, Subgroup (P : Subgroup G)) :
      {H : Subgroup G // IsPGroup p H} :=
    ⟨a.2.map a.1.1.subtype, (a.1.isPGroup'.to_subgroup a.2).map _⟩
  have hsurj : Surjective cover := by
    intro H
    obtain ⟨P, hHP⟩ := H.property.exists_le_sylow
    exact ⟨⟨P, H.val.subgroupOf P.1⟩,
      Subtype.ext (Subgroup.map_subgroupOf_eq_of_le hHP)⟩
  refine (Nat.card_le_card_of_surjective cover hsurj).trans ?_
  rw [Nat.card_sigma]
  calc
    (∑ P : Sylow p G, Nat.card (Subgroup (P : Subgroup G))) ≤
        ∑ _P : Sylow p G, (l + 1) * p ^ ((l + 1) ^ 2 / 4) := by
      refine Finset.sum_le_sum (fun P _ => ?_)
      have hP := P.card_eq_multiplicity
      rw [hG] at hP
      refine (card_subgroups_of_card_pow hP).trans ?_
      have hle : n.factorial.factorization p + 1 ≤ l + 1 := Nat.succ_le_succ hSylow
      apply Nat.mul_le_mul hle
      apply Nat.pow_le_pow_right hp.pos
      exact Nat.div_le_div_right (Nat.pow_le_pow_left hle 2)
    _ = Nat.card (Sylow p G) * ((l + 1) * p ^ ((l + 1) ^ 2 / 4)) := by
      simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hnum

/-- The uniform coefficient needed for the nilpotent census when `p ≥ 5`. -/
theorem card_p_subgroups_perm_le_rpow_of_five_le {p n : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hpn : p ≤ n) :
    (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsPGroup p H} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + 3 * n * Real.logb 2 n) := by
  let d := p - 1
  let l := n / d
  let e := (l + 1) ^ 2 / 4
  have hd₄ : 4 ≤ d := by dsimp [d]; omega
  have hdn : d ≤ n := (Nat.sub_le _ _).trans hpn
  have hn₂ : 2 ≤ n := by omega
  have hN : 0 < (n : ℝ) := by positivity
  have hD : 0 ≤ (d : ℝ) := by positivity
  have hL : 0 ≤ (l : ℝ) := by positivity
  have hnlog : 1 ≤ Real.logb 2 (n : ℝ) := by
    have ht : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      using Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) ht
  have hpPow : p ≤ 2 ^ d := by
    have hd : d + 1 = p := by dsimp [d]; omega
    rw [← hd]
    exact Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hfactorial : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hlsmall : ((l : ℝ) + 1) ≤ (n : ℝ) ^ n := by
    have h : l + 1 ≤ n ^ n := by
      calc
        l + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.div_le_self _ _)
        _ ≤ n * n := by
          have htwo := Nat.mul_le_mul_left n hn₂
          omega
        _ = n ^ 2 := (pow_two _).symm
        _ ≤ n ^ n := Nat.pow_le_pow_right (by omega) hn₂
    exact_mod_cast h
  have hlogPow : (n : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 n) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hN]
  have hE : (e : ℝ) * 4 ≤ ((l : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.div_mul_le_self ((l + 1) ^ 2) 4
  have hdl : (d : ℝ) * (l : ℝ) ≤ n := by
    have h := Nat.div_mul_le_self n d
    change l * d ≤ n at h
    exact_mod_cast (by simpa only [mul_comm] using h : d * l ≤ n)
  have h4l : 4 * (l : ℝ) ≤ n := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hd₄) hL).trans hdl
  have hquad : 4 * (d : ℝ) * (l : ℝ) * (l : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    calc
      _ = (4 * (l : ℝ)) * ((d : ℝ) * (l : ℝ)) := by ring
      _ ≤ _ := mul_le_mul h4l hdl (by positivity) hN.le
  have hexp : (d : ℝ) * (e : ℝ) ≤ (n : ℝ) ^ 2 / 16 + n := by
    have hdₙ : (d : ℝ) ≤ n := by exact_mod_cast hdn
    nlinarith only [mul_le_mul_of_nonneg_left hE hD, hquad, hdl, hdₙ, hN.le]
  have hppow : (p : ℝ) ^ e ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + n) := by
    calc
      (p : ℝ) ^ e ≤ ((2 : ℝ) ^ d) ^ e :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpPow) _
      _ = (2 : ℝ) ^ ((d : ℝ) * (e : ℝ)) := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hg :
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsPGroup p H} : ℝ) ≤
        (n.factorial : ℝ) * (((l : ℝ) + 1) * (p : ℝ) ^ e) := by
    exact_mod_cast (card_p_subgroups_perm_le_factorial_mul (p := p) (n := n))
  refine hg.trans ?_
  rw [hlogPow] at hfactorial hlsmall
  calc
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 n) *
          ((2 : ℝ) ^ ((n : ℝ) * Real.logb 2 n) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + n)) := by
      gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left hnlog hN.le]

#print axioms f
#print axioms card_subgroups_of_order_pow_succ
#print axioms card_subgroups_of_card_pow
#print axioms card_p_subgroups_perm_le_factorial_mul
#print axioms card_p_subgroups_perm_le_rpow_of_five_le

end KnownAlgebra.Erdos1162
