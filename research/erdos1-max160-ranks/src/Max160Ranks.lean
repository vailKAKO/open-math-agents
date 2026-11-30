import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1

/-! Four translates of the subset sums of the seven entries below the top pair
force two order-statistic bounds at maximum 160. The cube growth argument
is from the merged proof by @alanglinais7 (blob d8aefe578a8cc8e5a2d4598debf43538bd9de478).
The fixed-pair window argument is adapted from the public maximum-159 work
by @vailKAKO, with a width of 160 and a gap of at most four. -/

namespace OMA.Max160Ranks

open Finset

/-- Carrier of a kernel-decided fact. Facts stated as definitions of this type are
checked one after the other, which keeps memory low. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

abbrev WindowLower (C : Finset ℕ) (w : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ (t : ℤ) (d : ℕ), rank C (t + 160) ≤ rank C t + d →
    f (rank C t) d + rank C t ≤ rank C (t+w)

def UpperCount (i j k l q : ℕ) : ℕ :=
  min (128-i) (160-((q-j)+(i-k)+(j-l)))

def RankTuple (gap cut i j k l q : ℕ) : Prop :=
  i ≤ 128 ∧ j ≤ i ∧ k ≤ j ∧ l ≤ k ∧ i+j+k+l = cut ∧
  i ≤ q ∧ q ≤ 128 ∧ q-i+(j-k) ≤ gap ∧
  expand 7 k ≤ i ∧ expand 7 l ≤ j ∧ expand 7 j ≤ q ∧
  expand 7 i ≤ i+UpperCount i j k l q ∧ q ≤ i+UpperCount i j k l q ∧
    q-j+(i-k)+(j-l) ≤ 160
deriving Decidable

abbrev TupleFloor (gap cut wanted : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j k l q, RankTuple gap cut i j k l q →
    wanted ≤ f i (UpperCount i j k l q) + f j (q-j) + f k (i-k) + f l (j-l)

theorem fixedPairFloor {b cut wanted w : ℕ} {C : Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hb : b < 160) (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (hcut : cut ≤ 512)
    (hf : WindowLower C w f) (hfloor : TupleFloor (160-b) cut wanted f) : wanted ≤ w := by
  let A := insert 160 (insert b C)
  have hbC : b ∉ C := fun h => (lt_irrefl b) (mem_Ico.mp (hsub h)).2
  have htC : 160 ∉ insert b C := by
    intro h
    rcases mem_insert.mp h with he | hx
    · omega
    · have := (mem_Ico.mp (hsub hx)).2
      omega
  have hcA : A.card = 9 := by
    change (insert 160 (insert b C)).card = 9
    rw [card_insert_of_notMem htC, card_insert_of_notMem hbC, hc]
  have hrA (s : ℤ) : rank A s = rank C s + rank C (s-b) + rank C (s-160) + rank C (s-160-b) := by
    change rank (insert 160 (insert b C)) s = _
    rw [rank_insert htC, rank_insert hbC, rank_insert hbC]
    norm_num only [Nat.cast_ofNat]
    omega
  have grow (s : ℤ) : expand 7 (rank C s) ≤ rank C (s+160) := by
    have h := growth C 160 (fun x hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
      (by omega : C.card ≤ 8) s
    simpa only [hc, Nat.cast_ofNat] using h
  have bounded (s : ℤ) : rank C s ≤ 128 := by
    have h := rank_le C s
    rw [hc] at h
    exact h
  obtain ⟨t, ht⟩ := exists_rank hA (m := cut) (by change cut ≤ 2 ^ A.card; rw [hcA]; exact hcut)
  change rank A t = cut at ht
  let i := rank C t
  let j := rank C (t-b)
  let k := rank C (t-160)
  let l := rank C (t-160-b)
  let q := rank C (t+160-b)
  let p := rank C (t+160)
  have ji : j ≤ i := rank_mono C (by omega)
  have kj : k ≤ j := rank_mono C (by omega)
  have lk : l ≤ k := rank_mono C (by omega)
  have iq : i ≤ q := rank_mono C (by omega)
  have qp : q ≤ p := rank_mono C (by omega)
  have gI : expand 7 i ≤ p := grow _
  have gJ : expand 7 j ≤ q := by simpa only [j,q,sub_add_eq_add_sub] using grow (t-b)
  have gK : expand 7 k ≤ i := by simpa [k,i] using grow (t-160)
  have gL : expand 7 l ≤ j := by
    have h := grow (t-160-b)
    rwa [show t-160-b+160 = t-b by ring] at h
  have hsum : i+j+k+l = cut := (hrA t).symm.trans ht
  have hwN := window hA t 160
  change rank A (t+160) ≤ rank A t+160 at hwN
  rw [hrA, show t+160-160 = t by ring, ht] at hwN
  change p + q + i + j ≤ cut + 160 at hwN
  have hgapCast : ((160-b : ℕ) : ℤ) = 160-(b:ℤ) := by omega
  have hg := window hA t (160-b)
  change rank A (t+((160-b:ℕ):ℤ)) ≤ rank A t+(160-b) at hg
  rw [hrA, ht, hgapCast, show t+(160-(b:ℤ)) = t+160-b by ring,
    show t+160-b-160 = t-b by ring] at hg
  have hmonoJ : j ≤ rank C (t+160-b-b) := rank_mono C (by omega)
  have hmonoL : l ≤ rank C (t-b-b) := rank_mono C (by omega)
  change q+rank C (t+160-b-b)+j+rank C (t-b-b) ≤ cut+(160-b) at hg
  have hd : q-i+(j-k) ≤ 160-b := by omega
  have htop : p ≤ i+UpperCount i j k l q := by
    have hp : p ≤ 128 := bounded _
    dsimp [UpperCount]
    omega
  have tuples : RankTuple (160-b) cut i j k l q :=
    ⟨bounded _,ji,kj,lk,hsum,iq,bounded _,hd,gK,gL,gJ,gI.trans htop,qp.trans htop,by omega⟩
  have hcert := hfloor i j k l q tuples
  have fI := hf t (UpperCount i j k l q) htop
  have fJ := hf (t-b) (q-j) (by rw [sub_add_eq_add_sub]; change q ≤ j+(q-j); omega)
  have fK := hf (t-160) (i-k) (by rw [sub_add_cancel]; change i ≤ k+(i-k); omega)
  have fL := hf (t-160-b) (j-l) (by
    rw [show t-160-b+160 = t-b by ring]
    change j ≤ l+(j-l)
    omega)
  have hw := window hA t w
  change rank A (t+w) ≤ rank A t+w at hw
  rw [hrA, ht, show t+w-160-b = t-160-b+w by ring,
    show t+w-b = t-b+w by ring, show t+w-160 = t-160+w by ring] at hw
  change f i _ + i ≤ _ at fI
  change f j _ + j ≤ _ at fJ
  change f k _ + k ≤ _ at fK
  change f l _ + l ≤ _ at fL
  omega

end OMA.Max160Ranks

namespace OMA.Max160Ranks

def between (lo hi : ℕ) (p : ℕ → Bool) : Bool := every (fun n => p (lo+n)) (hi-lo)

theorem between_spec {lo hi a : ℕ} {p : ℕ → Bool} (h : between lo hi p = true)
    (hl : lo ≤ a) (hu : a < hi) : p a = true := by
  have h' := every_spec (p := fun n => p (lo+n)) (show every _ (hi-lo) = true from h)
    (i := a-lo) (by omega)
  have e : lo+(a-lo) = a := by omega
  simpa only [e] using h'

def checkTuple (gap cut wanted : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  between ((cut+3)/4) (min 128 cut+1) fun i =>
    between ((cut-i+2)/3) (min i ((cut-i+gap)/2)+1) fun j =>
      every (fun e => every (fun u =>
    let k := j-e
    let l := cut-(i+j+k)
    let q := i+u
    if RankTuple gap cut i j k l q then
      decide (wanted ≤ f i (UpperCount i j k l q) + f j (q-j) + f k (i-k) + f l (j-l))
    else true) (gap+1)) (gap+1)

theorem checkTuple_sound {gap cut wanted : ℕ} {f : ℕ → ℕ → ℕ} (h : checkTuple gap cut wanted f = true) :
    TupleFloor gap cut wanted f := by
  intro i j k l q admissible
  have domain := admissible
  obtain ⟨hi, hj, hk, hl, hm, hq, _, hdiff, _⟩ := domain
  have u : q-i < gap+1 := by omega
  have e : j-k < gap+1 := by omega
  have h1 := between_spec (p := _) (show between ((cut+3)/4) (min 128 cut+1) _ = true from h)
    (a := i) (by omega) (by omega)
  have h2 := between_spec (p := _) (show between ((cut-i+2)/3) (min i ((cut-i+gap)/2)+1) _ = true from h1)
    (a := j) (by omega) (by omega)
  have h3 := every_spec (p := _) (show every _ (gap+1) = true from h2) e
  have h4 := every_spec (p := _) (show every _ (gap+1) = true from h3) u
  have eqk : j-(j-k) = k := by omega
  have eqL : cut-(i+j+k) = l := by omega
  have eqQ : i+(q-i) = q := by omega
  simpa only [eqk, eqL, eqQ, admissible, if_true, decide_eq_true_eq] using h4

theorem TupleFloor.down {g g' cut w : ℕ} {f : ℕ → ℕ → ℕ} (h : TupleFloor g cut w f) (hg : g' ≤ g) :
    TupleFloor g' cut w f := by
  intro i j k l q H
  obtain ⟨hi, hj, hk, hl, hm, hq, hq', hgap, hks⟩ := H
  exact h i j k l q ⟨hi, hj, hk, hl, hm, hq, hq', hgap.trans hg, hks⟩

end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

def levelSeven (m _ : ℕ) : ℕ := expand 7 m - m

theorem levelSeven_sound {C : Finset ℕ} {w : ℕ} (hc : C.card = 7) (hw : ∀ x ∈ C, x ≤ w) :
    WindowLower C w levelSeven := by
  intro s _ _
  have g := growth C w hw (by omega) s
  rw [hc] at g
  have mono := rank_mono C (show s ≤ s+w by omega)
  dsimp [levelSeven]
  omega

def levelSix (m d : ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let z := expand 6 i - i
    let t := expand 6 j - j
    if z + max (i-j) t ≤ d then z+t else 512) (m-64) (m/2+1-(m-64))

theorem levelSix_sound {C B : Finset ℕ} {w : ℕ}
    (hc : C.card = 7) (hb : B.card = 6) (hB : B ⊆ C)
    (h160 : ∀ x ∈ C, x ≤ 160) (hw : ∀ x ∈ B, x ≤ w) : WindowLower C w levelSix := by
  have hd : (C \ B).card = 1 := by rw [card_sdiff_of_subset hB, hc, hb]
  obtain ⟨a, ha⟩ := card_eq_one.mp hd
  have haz : a ∈ C \ B := by rw [ha]; exact mem_singleton_self _
  have haC := (mem_sdiff.mp haz).1
  have hab := (mem_sdiff.mp haz).2
  have hBC : C = insert a B := by
    have h := sdiff_union_of_subset hB
    rw [ha, singleton_union] at h
    exact h.symm
  intro s d hd
  have hin (t : ℤ) : rank C t = rank B t + rank B (t-a) := by rw [hBC, rank_insert hab]
  let i := rank B s
  let j := rank B (s-a)
  have ji : j ≤ i := rank_mono B (by omega)
  have imax : i ≤ 64 := by have h := rank_le B s; rw [hb] at h; exact h
  have ga (t : ℤ) : expand 6 (rank B t) ≤ rank B (t+160) := by
    have h := growth B 160 (fun x hx => h160 x (hB hx)) (by omega) t
    simpa only [hb, Nat.cast_ofNat] using h
  have oma (t : ℤ) : expand 6 (rank B t) ≤ rank B (t+w) := by
    have h := growth B w hw (by omega) t
    simpa only [hb] using h
  have shortI : i ≤ rank B (s+w) := rank_mono B (by omega)
  have shortJ : j ≤ rank B (s-a+w) := rank_mono B (by omega)
  have longI : i ≤ rank B (s+160) := rank_mono B (by omega)
  have longJ : j ≤ rank B (s-a+160) := rank_mono B (by omega)
  have cross : i ≤ rank B (s-a+160) := rank_mono B (by have := h160 a haC; omega)
  have gI : expand 6 i ≤ rank B (s+160) := ga _
  have gJ : expand 6 j ≤ rank B (s-a+160) := ga _
  rw [hin, hin s, show s+160-a = s-a+160 by ring] at hd
  change rank B (s+160) + rank B (s-a+160) ≤ i+j+d at hd
  have admissible : expand 6 i-i + max (i-j) (expand 6 j-j) ≤ d := by omega
  have hvalue : levelSix (i+j) d ≤ expand 6 i-i+(expand 6 j-j) := by
    unfold levelSix
    have h := minFrom_le (fun j' =>
      let i' := i+j-j'
      let z := expand 6 i'-i'
      let t := expand 6 j'-j'
      if z+max (i'-j') t ≤ d then z+t else 512)
      (i+j-64) ((i+j)/2+1-(i+j-64)) j (by omega) (by omega)
    simpa only [Nat.add_sub_cancel,admissible,if_true] using h
  have fI : expand 6 i ≤ rank B (s+w) := oma _
  have fJ : expand 6 j ≤ rank B (s-a+w) := oma _
  rw [hin s, hin (s+w), show s+w-a = s-a+w by ring]
  change levelSix (i+j) d + (i+j) ≤ _
  omega

end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem sevenCut : checkTuple 4 193 129 levelSeven = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem sixCut : checkTuple 4 184 117 levelSix = true := by decide +kernel

theorem tailSix {b : ℕ} {C B : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 160)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (hB : B ⊆ C)
    (h6 : B.card = 6) (h : B.Nonempty) : 117 ≤ B.max' h :=
  fixedPairFloor hb hc hsub hA (by decide : 184 ≤ 512)
    (levelSix_sound hc h6 hB (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
      (fun x hx => le_max' B x hx)) ((checkTuple_sound sixCut).down (by omega))

theorem tailSeven {b : ℕ} {C : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 160)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (h : C.Nonempty) :
    129 ≤ C.max' h :=
  fixedPairFloor hb hc hsub hA (by decide : 193 ≤ 512)
    (levelSeven_sound hc (fun x hx => le_max' C x hx)) ((checkTuple_sound sevenCut).down (by omega))

end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega


def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))


end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

theorem certifiedTailWindow {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {r : ℕ} {C B : Finset ℕ} {w : ℕ}
    (hv : verifiedLayers st r = true) (hc : C.card = 7) (hr : B.card = r) (hB : B ⊆ C)
    (hCmax : ∀ x ∈ C, x ≤ 160) (hmax : ∀ x ∈ B, x ≤ w) (hw : w ≤ 160) :
    WindowLower C w (certified st r (7-r)) := by
  intro s d hd
  let P := C \ B
  have hU : P ∪ B = C := sdiff_union_of_subset hB
  have hp : P.card = 7-r := by
    change (C \ B).card = _
    rw [card_sdiff_of_subset hB,hc,hr]
  have hb := card_le_card hB
  have e := envelope_sound P B disjoint_sdiff_self_left r w 160 hr (by omega) hmax hw
    (fun x hx => hCmax x (mem_sdiff.mp hx).1) (by rw [hU, hc]; decide) s d (by rwa [hU])
  rw [hU,hp] at e
  exact (Nat.add_le_add_right (certified_le st r (7-r) _ _ (by omega) hv) _).trans e

end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

/-- Bounds propagated through the ordered four ranks at the upper end of the short window. -/
def checkedNext (gap cut wanted i j k l q : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  let di := UpperCount i j k l q
  let L := l + f l (j-l)
  let K := max (k + f k (i-k)) L
  let J := max (j + f j (q-j)) K
  let K' := max K (J-gap)
  let I := max (i + f i di) J
  decide (k < L ∨ i < K' ∨ q < J ∨ i+di < I ∨ cut+wanted ≤ I+J+K'+L)

def checkStrong (gap cut wanted : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  between ((cut+3)/4) (min 128 cut+1) fun i =>
    between ((cut-i+2)/3) (min i ((cut-i+gap)/2)+1) fun j =>
      every (fun e => every (fun u =>
    let k := j-e
    let l := cut-(i+j+k)
    let q := i+u
    if RankTuple gap cut i j k l q then checkedNext gap cut wanted i j k l q f
    else true) (gap+1)) (gap+1)

theorem checkStrong_sound {gap cut wanted : ℕ} {f : ℕ → ℕ → ℕ} (h : checkStrong gap cut wanted f = true) :
    ∀ i j k l q, RankTuple gap cut i j k l q → checkedNext gap cut wanted i j k l q f = true := by
  intro i j k l q admissible
  have domain := admissible
  obtain ⟨hi, hj, hk, hl, hm, hq, _, hdiff, _⟩ := domain
  have u : q-i < gap+1 := by omega
  have e : j-k < gap+1 := by omega
  have h1 := between_spec (p := _) (show between ((cut+3)/4) (min 128 cut+1) _ = true from h)
    (a := i) (by omega) (by omega)
  have h2 := between_spec (p := _) (show between ((cut-i+2)/3) (min i ((cut-i+gap)/2)+1) _ = true from h1)
    (a := j) (by omega) (by omega)
  have h3 := every_spec (p := _) (show every _ (gap+1) = true from h2) e
  have h4 := every_spec (p := _) (show every _ (gap+1) = true from h3) u
  have eqk : j-(j-k) = k := by omega
  have eqL : cut-(i+j+k) = l := by omega
  have eqQ : i+(q-i) = q := by omega
  simpa only [eqk, eqL, eqQ, admissible, if_true] using h4


end OMA.Max160Ranks

namespace OMA.Max160Ranks
open Finset

/-- The four lower bounds after propagation apply simultaneously to the actual upper ranks. -/
theorem checkedNext_sound {gap cut wanted i j k l q I J K L : ℕ} {f : ℕ → ℕ → ℕ}
    (h : checkedNext gap cut wanted i j k l q f = true)
    (fi : f i (UpperCount i j k l q) + i ≤ I) (fj : f j (q-j) + j ≤ J)
    (fk : f k (i-k) + k ≤ K) (fl : f l (j-l) + l ≤ L)
    (ml : L ≤ K) (mk : K ≤ J) (mj : J ≤ I) (mg : J ≤ K+gap)
    (ui : I ≤ i+UpperCount i j k l q) (uj : J ≤ q) (uk : K ≤ i) (ul : L ≤ k) :
    cut + wanted ≤ I + J + K + L := by
  let di := UpperCount i j k l q
  let l0 := l + f l (j-l)
  let k0 := max (k + f k (i-k)) l0
  let j0 := max (j + f j (q-j)) k0
  let k1 := max k0 (j0-gap)
  let i0 := max (i + f i di) j0
  have hl : l0 ≤ L := by simpa only [l0, Nat.add_comm] using fl
  have hk : k0 ≤ K := max_le (by omega) (hl.trans ml)
  have hj : j0 ≤ J := max_le (by omega) (hk.trans mk)
  have hkg : k1 ≤ K := max_le hk (by omega)
  have hi : i0 ≤ I := max_le (by simpa only [di, Nat.add_comm] using fi) (hj.trans mj)
  change decide (k < l0 ∨ i < k1 ∨ q < j0 ∨ i+di < i0 ∨ cut+wanted ≤ i0+j0+k1+l0) = true at h
  have selected := of_decide_eq_true h
  change I ≤ i + di at ui
  omega

theorem fixedPairFloorStrong {b gap cut wanted w : ℕ} {C : Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hb : b < 160) (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (hcut : cut ≤ 512)
    (hf : WindowLower C w f) (hw_le_b : w ≤ b) (hgap : 160-b ≤ gap)
    (hcheck : checkStrong gap cut wanted f = true) : wanted ≤ w := by
  let A := insert 160 (insert b C)
  have hbC : b ∉ C := fun h => (lt_irrefl b) (mem_Ico.mp (hsub h)).2
  have htC : 160 ∉ insert b C := by
    intro h
    rcases mem_insert.mp h with he | hx
    · omega
    · have := (mem_Ico.mp (hsub hx)).2
      omega
  have hcA : A.card = 9 := by
    change (insert 160 (insert b C)).card = 9
    rw [card_insert_of_notMem htC, card_insert_of_notMem hbC, hc]
  have hrA (s : ℤ) : rank A s = rank C s + rank C (s-b) + rank C (s-160) + rank C (s-160-b) := by
    change rank (insert 160 (insert b C)) s = _
    rw [rank_insert htC, rank_insert hbC, rank_insert hbC]
    norm_num only [Nat.cast_ofNat]
    omega
  have grow (s : ℤ) : expand 7 (rank C s) ≤ rank C (s+160) := by
    have h := growth C 160 (fun x hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
      (by omega : C.card ≤ 8) s
    simpa only [hc, Nat.cast_ofNat] using h
  have bounded (s : ℤ) : rank C s ≤ 128 := by
    have h := rank_le C s
    rw [hc] at h
    exact h
  obtain ⟨t, ht⟩ := exists_rank hA (m := cut) (by change cut ≤ 2 ^ A.card; rw [hcA]; exact hcut)
  change rank A t = cut at ht
  let i := rank C t
  let j := rank C (t-b)
  let k := rank C (t-160)
  let l := rank C (t-160-b)
  let q := rank C (t+160-b)
  let p := rank C (t+160)
  have ji : j ≤ i := rank_mono C (by omega)
  have kj : k ≤ j := rank_mono C (by omega)
  have lk : l ≤ k := rank_mono C (by omega)
  have iq : i ≤ q := rank_mono C (by omega)
  have qp : q ≤ p := rank_mono C (by omega)
  have gI : expand 7 i ≤ p := grow _
  have gJ : expand 7 j ≤ q := by simpa only [j,q,sub_add_eq_add_sub] using grow (t-b)
  have gK : expand 7 k ≤ i := by simpa [k,i] using grow (t-160)
  have gL : expand 7 l ≤ j := by
    have h := grow (t-160-b)
    rwa [show t-160-b+160 = t-b by ring] at h
  have hsum : i+j+k+l = cut := (hrA t).symm.trans ht
  have hwN := window hA t 160
  change rank A (t+160) ≤ rank A t+160 at hwN
  rw [hrA, show t+160-160 = t by ring, ht] at hwN
  change p + q + i + j ≤ cut + 160 at hwN
  have hgapCast : ((160-b : ℕ) : ℤ) = 160-(b:ℤ) := by omega
  have hg := window hA t (160-b)
  change rank A (t+((160-b:ℕ):ℤ)) ≤ rank A t+(160-b) at hg
  rw [hrA, ht, hgapCast, show t+(160-(b:ℤ)) = t+160-b by ring,
    show t+160-b-160 = t-b by ring] at hg
  have hmonoJ : j ≤ rank C (t+160-b-b) := rank_mono C (by omega)
  have hmonoL : l ≤ rank C (t-b-b) := rank_mono C (by omega)
  change q+rank C (t+160-b-b)+j+rank C (t-b-b) ≤ cut+(160-b) at hg
  have hd : q-i+(j-k) ≤ 160-b := by omega
  have htop : p ≤ i+UpperCount i j k l q := by
    have hp : p ≤ 128 := bounded _
    dsimp [UpperCount]
    omega
  have tuj : RankTuple gap cut i j k l q :=
    ⟨bounded _,ji,kj,lk,hsum,iq,bounded _,hd.trans hgap,gK,gL,gJ,gI.trans htop,qp.trans htop,by omega⟩
  have ck := checkStrong_sound hcheck i j k l q tuj
  have fi := hf t (UpperCount i j k l q) htop
  have fj := hf (t-b) (q-j) (by rw [sub_add_eq_add_sub]; change q ≤ j+(q-j); omega)
  have fk := hf (t-160) (i-k) (by rw [sub_add_cancel]; change i ≤ k+(i-k); omega)
  have fl := hf (t-160-b) (j-l) (by
    rw [show t-160-b+160 = t-b by ring]
    change j ≤ l+(j-l)
    omega)
  have hCA : C ⊆ A := (subset_insert b C).trans (subset_insert 160 _)
  have hsd : Erdos1.IsSumDistinctSet C 160 := by
    refine ⟨hCA.trans hA.1, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ hs
    apply Subtype.ext
    exact congrArg (fun z : A.powerset => (z : Finset ℕ)) (@hA.2
      ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans hCA)⟩
      ⟨T, mem_powerset.mpr ((mem_powerset.mp hT).trans hCA)⟩ hs)
  have smallgap := window hsd (t-160+w) (160-b)
  rw [hgapCast, show t-160+w+(160-(b:ℤ)) = t-b+w by ring] at smallgap
  have shiftedgap : rank C (t-b+w) ≤ rank C (t-160+w)+gap := smallgap.trans (by omega)
  have upI : rank C (t+w) ≤ i + UpperCount i j k l q :=
    (rank_mono C (show t+w ≤ t+160 by omega)).trans htop
  have bound := checkedNext_sound ck fi fj fk fl
    (rank_mono C (by omega)) (rank_mono C (by omega)) (rank_mono C (by omega)) shiftedgap
    upI (rank_mono C (show t-b+w ≤ t+160-b by omega))
    (rank_mono C (show t-160+w ≤ t by omega))
    (rank_mono C (show t-160-b+w ≤ t-160 by omega))
  have whole := window hA t w
  change rank A (t+w) ≤ rank A t+w at whole
  rw [hrA, ht, show t+w-160-b = t-160-b+w by ring,
    show t+w-b = t-b+w by ring, show t+w-160 = t-160+w by ring] at whole
  omega

end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

def data2 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 5 => (7,88,64,0x50909031e00000205070a041f000203070706051f0000000004020222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e012900000000080e022a000002080e0e042a000407080c0e052b0405070a0705062b020205050804062d000002030306042f00000000000301310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020507031c000002050505041c000000000302021e000000000001011f)
  | 4 => (1,58,104,0x201060000000000000000000004010700000000000000000001050208000000000000000000020502090000000000000000000203020a0000000000000000000408020a0000000000000000000206020b0000000000000000000205020c0000000000000000000206020d0000000000000000020407030d0000000000000000000404020e000000000000000000000000000000000000000000000002010f0000000000000000000000000000000000000000000001050210000000000000000205070a040f000000000000000203070904100000000000000000040507031100000000000000000204070312000000000000000004050603120000000000000000000007011300000000000000000000030114000000000000000000030502140000000000000000000206021500000000000000000204070315000000000000000407080c0414000000000001010405070a0615000000000001020205050906160000000000020303030708061600000000000000010404060417000000000000000203050604170000000000000203050708051600000000000000020305060417000000000000000203050604170000000000000003040606041600000000020304040507090714000000000000020203050705150000000000000000000407021600000000000000010405070416000000000000000202050504170000000000000002030306041700000000000000030404040416000000000000000001020503170000000000000000000203021700000000000000000003030216000000000000000404070804140000000000000000020506031500000000000000010204070415000000000000020205050605140000000000030303050505061201010101030304050505060b0f02010100000101030304040b10000000000000000102020204100000000000000000000003010f0000000000000000010101030d0000000000000000000202020a00000000000000020202020406)
  | 3 => (1,32,104,0x10101000000000000000000000201020000000000000000000002010300000000000000000000000000000000000000000000000101050000000000000000000205020500000000000000000102030306000000000000000000000401070000000000000000010104030800000000000001020202060508000000000000000002030603090000000000000000000204020a0000000000000000010405030a0000000000000000010204030b0000000000000001020202040b0000000000000000000407020a0000000000000001010405040b0000000000000001020205040c0000000000000002030303040c0000000000000000010204030d0000000000000000000204020d0000000000000002020506040c0000000000000000020305030d0000000000000000030305030d0000000001010101030304070c02020202020202030404050b0a0000020002020202020203090b0000000000000000000003010b0000000001010101010101070a0000000002020202020202070800000000000000020202020405)
  | 2 => (1,16,88,0x10101030100000000000001020203020000000000000102020303000000000000000000000000000000000001010403040000000000010202020405000000000000010203030600000000000000030402060000000001010101040507000202020202020204080702020202020202020409060000000000000000030107000001010101010101070700000202020202020207060002020202020202020804)
  | 1 => (1,8,80,0x10101010401000202020202020207020002020202020202070300000000000000030103000101010101010107040002020202020202070402020202020202020803)
  | _ => (0,0,0,0)


abbrev tables2 : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ := fun _ => data2
abbrev floor2 := certified tables2 2 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validRows2 : Holds (verifiedLayers tables2 2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut2Gap4 : Holds (checkStrong 4 170 14 floor2 = true) := ⟨by decide +kernel⟩

end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

def data3 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 4 => (7,100,88,0xb12150315000000000a0b0e0f12051600000004080b0b0c13061700010106060a0a0d130818000000030607070d0b0619000000010700000005061a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f012900000000000810161c042800000000050e10141c0529000000020c0d0e161a062a0000090a0a1014161c072a00060a0a0b0e101111082b0607090b0b0e100d0b092b0606060a0a0b0d0b05092c0000070707070a0c05072e00000000000103070504310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0f11032100000000000b0b0c0c0421000000000008080b050422000000000002050707042400000000000004040403260000000000000000040129000000000000000003012a0000000000000000000000000000000000000001012c)
  | 3 => (1,62,200,0x30103000000000000000000000000000000000000000000030302040000000000000000000000000000000000000000000304020500000000000000000000000000000000000000000104040306000000000000000000000000000000000000000003030603060000000000000000000000000000000000000000000007010700000000000000000000000000000000000000000001070208000000000000000000000000000000000000000000020602090000000000000000000000000000000000000000000003010a0000000000000000000000000000000000000000000408020a0000000000000000000000000000000000000000010508030b0000000000000000000000000000000000000000010506030c0000000000000000000000000000000000000000000106020d0000000000000000000000000000000000000000010507030d0000000000000000000000000000000000000000010509030e0000000000000000000000000000000000000000000206020f000000000000000000000000000000000000000001070a030f00000000000000000000000000000000000000010406090410000000000000000000000000000000000000010306090a0510000000000000000000000000000000000001040a0b0e0f060f00000000000000000000000000000000000105080b0b0c061000000000000000000000000000000000010106060a0a0d0711000000000000000000000000000000000000030707070d05120000000000000000000000000000000002040707080c0f0712000000000000000000000000000000020303060608090f0813000000000000000000000000000000000303030307090d0714000000000000000000000000000000010404040407090f081400000000000000000000000000000101000401030404080915000000000000000000000000000100000000000303060c0a1500000000000000000000000000000000000000060a0c120414000000000000000000000000000000000001010507070a061500000000000000000000000000000000000001020606070516000000000000000000000000000000000000000203070904160000000000000000000000000000000000000000040607031700000000000000000000000000000000000000000507090317000000000000000000000000000000000000000606070a0416000000000000000000000000000000000000000007070a0317000000000000000000000000000000000000000307090a04170000000000000000000000000000000000000607090a0b0516000000000000000000000000000000000707090a0b0f13071400000000000000000000000000000001060707080a0d1008150000000000000000000000000000000000030707090a0d06160000000000000000000000000000000003040707090a0a071600000000000000000000000000000000000405070a0a0b06170000000000000000000000000000000001010607090b0c0717000000000000000000000000000000000606060a0a0c0d07160000000000000000000000000000000003070707070a0d07170000000000000000000000000000000204040707070b0d08170000000000000000000000000000030304060608080b0d09160000000000000000000000000003030307070808080b0d0a1400000000000000000000000000030404040407070707080a1500000000000000000000000004040404040404040407080b1500000000000000000003030303030303030303030505080e14000000000000000000000000000000000003040404070806120101010101010101010101010101010103030506080809170f00000000000000000000000001010102020202040405070b10000000000000000000000000000000010103030303050608100000000000000000000000000000000002020303030303070f00000000000000000000000000010101030303040404040a0d00000000000000000000000002020204040404040404040b0a00000000000000000000030303030303030303030303010d06)
  | 2 => (1,32,168,0x1010100000000000000000000000000000000000102020200000000000000000000000000000000020303030300000000000000000000000000000001030303040400000000000000000000000000000101040404050500000000000000000000000001010104040405070500000000000000000000000101010101030306080600000000000000000000000000000000000006010700000000000000000000000000000001010105040800000000000000000000000000000001020208040800000000000000000000000000000000010306030900000000000000000000000000000000000404020a00000000000000000000000000000001040506040a00000000000000000000000000000001030406040b00000000000000000000000000000003040508040b00000000000000000000000000020406060a0a060a00000000000000000000000000010404070707060b00000000000000000000000000010204070708060c00000000000000000000000002030306060809070c00000000000000000000000000030303030709060d00000000000000000000000003040404040709070d0000000000000000000404040404040404080a0a0c000000000000000303030303030303030305050c0d00000000000000000000000000000000040406030d01010101010101010101010101010101040507130c00000001010101000101010202020204050709100a00000000000000000000000101030303030506080b00000000000000000000000002020303030303070b000000000000000000010101030303040404040a0a000000000000000002020204040404040404040b08000000000000030303030303030303030303030d05)
  | 1 => (1,16,152,0x101010301000000000000000000000000000001020203020000000000000000000000000000020303030300000000000000000000000000010303030404000000000000000000000001030404040406040000000000000000000004040404040405070500000000000000030303030303030303050a06000000000000000000000000000000040602060101010101010101010101010101010104110700000000010101010101010102020202050d07000000000000000000010103030303060608060000000000000000000002020303030303070700000000000000010101030303040404040a0700000000000002020204040404040404040b0600000000030303030303030303030303030d04)
  | _ => (0,0,0,0)


abbrev tables3 : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ := fun _ => data3
abbrev floor3 := certified tables3 3 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validRows3 : Holds (verifiedLayers tables3 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut3Gap4 : Holds (checkTuple 4 206 33 floor3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut3Gap2 : Holds (checkTuple 2 208 34 floor3 = true) := ⟨by decide +kernel⟩

end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

def data4 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 3 => (2,89,104,0x1315021e000000000000061214151b051e00000000000d0d110e1519061f000009090909060600001d091f0a0a0a0000000e151b1d1e0b1e0000000005131314171b1c071f0000000b0c111214151718082000000001090c0c0d120e0708230000000000010a0807050106260000000000000000000203022b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017192624042800000000000000191f2424042900000000000007191d1e20052a00000000000f17191a1e20062a0000000008121317171a1c072b0000000f11131313171818082b000d11120f131314141e230a2a00000d0a0c121214151a1f092b0000070b0f131315161a1b092b00000a0f0e131314141617092c00000000030f1212121415072e000000000000010c0d0c0705300000000000000000000307023300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050d0e13041c000000030a0a0a0f0f13130819000000060606000b0b0b0f081a0000000607060007070701081b0000000007070007070701071d0000000000000000060606031f000000000000000000060702210000000000000000000007012300000000000000000000060124)
  | 2 => (1,61,216,0x4010400000000000000000000000000000000000000000000000404020500000000000000000000000000000000000000000000050505030600000000000000000000000000000000000000000106060606050600000000000000000000000000000000000000000006060607040700000000000000000000000000000000000000020304050708060800000000000000000000000000000000000000000001070708040900000000000000000000000000000000000000000005060609040a0000000000000000000000000000000000000003040607090a060a0000000000000000000000000000000000000000040407080a050b0000000000000000000000000000000000000000000306090b040c0000000000000000000000000000000000000000000404090a040d00000000000000000000000000000000000000000000080a0a030d00000000000000000000000000000000000001010101060a0a070e00000000000000000000000000000000000000000202020a0a050f00000000000000000000000000000000000000000303080a0c050f00000000000000000000000000000000000000000304040a0a0510000000000000000000000000000000000000010403050a0a0e07100000000000000000000000000000000000000405060a0c0e0f070f000000000000000000000000000000000000000607080a0d100610000000000000000000000000000000000000000607070b0c0f0611000000000000000000000000000000000000000207080a0c0f0612000000000000000000000000000000000000000808080d0d11061200000000000000000000000000000000000000040909090911061300000000000000000000000000000000000000020a0a0a0a0f06140000000000000000000000000000000000000106070a0a0b1307140000000000000000000000000000000000000104080a0b0c1107150000000000000000000000000000000000020306090c0c0d1308150000000000000000000000000000000103050a0a0c0d1114140a14000000000000000000000000000000010405090b0d0d0d12120a150000000000000000000000000000000203070b0c0c0d0d0e0e0a160000000000000000000000000000020307070b0b0c0c0e0f140b160000000000000000000000000000030404080a0c0c0d0d0f100b170000000000000000000000000004040404090c0b0d0d0e0f110c17000000000000000000000000050505050a0a0c0c0c0e0f10110d1600000000000000000000000006060506060a0808090c0d0e100d170000000000000000000000060306060400020406080c0d10110e1700000000000000000000040404020000000204070c0f0f12120f160000000000000000050000000000000004070a0d10101214141114000000000000000000000000000000000001060b0d0f10101008150000000000000000000000000000000000000007070b0e101106160000000000000000000000000000000000000008030a0f11120616000000000000000000000000000000000000000103060a0e10061700000000000000000000000000000000000001020206090f10071700000000000000000000000000000000000000020a0c0c101106160000000000000000000000000000000000000000030b0c0f100517000000000000000000000000000000000000000303040b0e0f0617000000000000000000000000000000000002020204050a0e1108160000000000000000000000000000000000020208080b0f12120814000000000000000000000000000000000000000403090c10100615000000000000000000000000000000000000010405090a0c0e07150000000000000000000000000000000001030505060a0a0a0f09140000000000000000000000000000030404060606060b0b0f0f0b12000000000000000000000000060707070707070b0b0b0b0d0d0d0f000000000000000000000007070707070707070707070707090e10000000000000000000000003060606060606060606060606060e1000000000000000000006070707070707070707070707070707100f00000000000707070707070707070707070707070707070707140d06060606060606060606060606060606060606060606060606190a020202020404040404040404030202020202020202040404041906)
  | 1 => (1,32,216,0x1010101040100000000000000000000000000000000000000000001020202040200000000000000000000000000000000000000000000020303030300000000000000000000000000000000000000000000030304030400000000000000000000000000000000000000000000040404030500000000000000000000000000000000000000000005050505040500000000000000000000000000000000000000000606060606050600000000000000000000000000000000000000060606060607060700000000000000000000000000000000000002040405070707070800000000000000000000000000000000000105060607070808080800000000000000000000000000000000000103050506060809080900000000000000000000000000000000000003050606070709070a0000000000000000000000000000000000030306060708080a080a00000000000000000000000000000000000000040406080909060b00000000000000000000000000000000000000040407080a0a060b000000000000000000000000000000000000000508090a0a0a060a00000000000000000000000000000001010101010607080a0b0a0b0000000000000000000000000000000102020202020707090b0a0c00000000000000000000000000000002020303030305070a0b0a0c0000000000000000000000000000000000030303040408080b080d0000000000000000000000000000000104030404040404090c0a0d000000000000000000000000000000000405050505050a0c0c090c00000000000000000000000000000000000506060606060a0a080d0000000000000000000000000000000001060606060606060b090d00000000000000000000000000000002060707070707070b0b0a0c00000000000000000000000707070707070707070707080a0a0e0a000000000000000000000003060606060606060606060606060e0b00000000000000000006070707070707070707070707070707100b00000000000707070707070707070707070707070707070707140a060606060606060606060606060606060606060606060606061908020202020404040404040404040404040404040404040404041905)
  | _ => (0,0,0,0)


abbrev tables4 : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ := fun _ => data4
abbrev floor4 := certified tables4 4 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validRows4 : Holds (verifiedLayers tables4 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut4Gap4 : Holds (checkTuple 4 160 60 floor4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut4Gap2 : Holds (checkStrong 2 173 61 floor4 = true) := ⟨by decide +kernel⟩

end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

def data5 : ℕ → ℕ × ℕ × ℕ × ℕ
  | 2 => (3,88,88,0x1d011e000000000000181b1d031f000000001318191d1d051f08101016161c1e1e1e091e00090b0b0b11151511082100000002030c0c080c0626000000000000000002012a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020200229000000000020202020042a000000181f1d1e2127062a000000181d1b212122062b00000e1d1e20202227072b121c1e1e1e2122261e092a10101a1c1d1f1f211e092c00000b1a1a1b1b1e17072e000000000b0f11191c0530000000000000000a0a023300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001717021c000000000012121216041b000000000d0d0d0d07051c00000000000c0c0c05041e0000000000060a0a0a0420000000000000040b0b032200000000000000040b02240000000000000000040126)
  | 1 => (1,60,200,0x4010500000000000000000000000000000000000000000005050206000000000000000000000000000000000000000606060604060000000000000000000000000000000000000207070707050700000000000000000000000000000000000000020207080408000000000000000000000000000000000000000004070903090000000000000000000000000000000000000004050909040a00000000000000000000000000000000000202080a0a0a060a00000000000000000000000000000000000001020a080b050b0000000000000000000000000000000000000000040b0c030c0000000000000000000000000000000000000000030c0c030d00000000000000000000000000000000000000000c0d0d030d00000000000000000000000000000000000000020b0c0e040e0000000000000000000000000000000000000000040c0e030f00000000000000000000000000000000000000030c0d0f040f00000000000000000000000000000000000000030c0c0e041000000000000000000000000000000000000004090c0e0f05100000000000000000000000000000000102070c0d0f0f0f080f0000000000000000000000000000000000020a0c0c0d100610000000000000000000000000000000000000050b0b0d11051100000000000000000000000000000000000003080c0e110512000000000000000000000000000000000002090c0d111206120000000000000000000000000000000000020a0c0c0f130613000000000000000000000000000000000002080c0c101306140000000000000000000000000000000000020b0c0f121406140000000000000000000000000000000002030c0c0e1113071500000000000000000000000000000000020a0c0e0f13140715000000000000000000000000000002080c0c0f141414140914000000000000000000000000000104040a0b10131415150a1500000000000000000000000000020204071011111315150a160000000000000000000000000003030e0f1112121414160a160000000000000000000000000003090d0d0f10121212150a1700000000000000000000000004050a0a0d0e10111313160b1700000000000000000000050505050b0e0e0f10131416160d1600000000000000000000060606060009090e0e111314140d170000000000000000000007070000060607080f101214150d1700000000000000020800000000000005081010121315151016000000020300000000000000000005091011121414141414140000000200000000000000000000000606090f1212141514150000000000000000000000000000000404060a1010111508160000000000000000000000000000000004070c0e1013160716000000000000000000000000000000000005090d0d111506170000000000000000000000000000000004090a0c0f13160717000000000000000000000000000000080a0a0a1014161608160000000000000000000000000000000608090b0b11141408170000000000000000000000000000060607070a0c0a11150917000000000000000000000000000000050808080c0a1215081600000000000000000000000000000506080d0b121314140914000000000000000000000000000000060607090d0c111108150000000000000000000000000000040406070c0c0c0c120915000000000000000000000000000004070b0b0c0d0d121209140000000000000000000000000509090d0d0d0d0d1111110b12000000000000000004090a0c0c0c0c0c0c0c0c0c0f0f0f0f0f000000000000000000080a0a0a0a0a0a0a0a0a0a0a0a0a0e1000000000000000040b0b0b0b0b0b0b0b0b0b0b0b0b0b0b101000000000040b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b130f04040404040606060606060606060606060a0a0a0a0a0a170d0000000000000303030303030308060308080808080808110a00000000000101010101010505050505050505050505051206)
  | _ => (0,0,0,0)


abbrev tables5 : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ := fun _ => data5
abbrev floor5 := certified tables5 5 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validRows5 : Holds (verifiedLayers tables5 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut5Gap4 : Holds (checkTuple 4 167 87 floor5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def validCut5Gap2 : Holds (checkStrong 2 167 88 floor5 = true) := ⟨by decide +kernel⟩

end OMA.Max160Ranks

namespace OMA.Max160Ranks

open Finset

theorem tailBound2 {b : ℕ} {C B : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 160)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (hB : B ⊆ C)
    (hr : B.card = 2) (h : B.Nonempty) : 14 ≤ B.max' h := by
  have limit : B.max' h ≤ b := (mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le
  have win := certifiedTailWindow validRows2.out hc hr hB
    (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
    (fun x hx => le_max' B x hx) (limit.trans hb.le)

  exact fixedPairFloorStrong hb hc hsub hA (by decide : 170 ≤ 512)
    win limit (by omega : 160-b ≤ 4) validCut2Gap4.out

theorem tailBound3 {b : ℕ} {C B : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 160)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (hB : B ⊆ C)
    (hr : B.card = 3) (h : B.Nonempty) : 33 ≤ B.max' h := by
  have limit : B.max' h ≤ b := (mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le
  have win := certifiedTailWindow validRows3.out hc hr hB
    (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
    (fun x hx => le_max' B x hx) (limit.trans hb.le)

  exact fixedPairFloor hb hc hsub hA (by decide : 206 ≤ 512) win
    ((checkTuple_sound validCut3Gap4.out).down (by omega))

theorem tailBound3GapTwo {b : ℕ} {C B : Finset ℕ} (hb0 : 158 ≤ b) (hb : b < 160)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (hB : B ⊆ C)
    (hr : B.card = 3) (h : B.Nonempty) : 34 ≤ B.max' h := by
  have limit : B.max' h ≤ b := (mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le
  have win := certifiedTailWindow validRows3.out hc hr hB
    (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
    (fun x hx => le_max' B x hx) (limit.trans hb.le)

  exact fixedPairFloor hb hc hsub hA (by decide : 208 ≤ 512) win
    ((checkTuple_sound validCut3Gap2.out).down (by omega))

theorem tailBound4 {b : ℕ} {C B : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 160)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (hB : B ⊆ C)
    (hr : B.card = 4) (h : B.Nonempty) : 60 ≤ B.max' h := by
  have limit : B.max' h ≤ b := (mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le
  have win := certifiedTailWindow validRows4.out hc hr hB
    (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
    (fun x hx => le_max' B x hx) (limit.trans hb.le)

  exact fixedPairFloor hb hc hsub hA (by decide : 160 ≤ 512) win
    ((checkTuple_sound validCut4Gap4.out).down (by omega))

theorem tailBound4GapTwo {b : ℕ} {C B : Finset ℕ} (hb0 : 158 ≤ b) (hb : b < 160)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (hB : B ⊆ C)
    (hr : B.card = 4) (h : B.Nonempty) : 61 ≤ B.max' h := by
  have limit : B.max' h ≤ b := (mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le
  have win := certifiedTailWindow validRows4.out hc hr hB
    (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
    (fun x hx => le_max' B x hx) (limit.trans hb.le)

  exact fixedPairFloorStrong hb hc hsub hA (by decide : 173 ≤ 512)
    win limit (by omega : 160-b ≤ 2) validCut4Gap2.out

theorem tailBound5 {b : ℕ} {C B : Finset ℕ} (hb0 : 156 ≤ b) (hb : b < 160)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (hB : B ⊆ C)
    (hr : B.card = 5) (h : B.Nonempty) : 87 ≤ B.max' h := by
  have limit : B.max' h ≤ b := (mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le
  have win := certifiedTailWindow validRows5.out hc hr hB
    (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
    (fun x hx => le_max' B x hx) (limit.trans hb.le)

  exact fixedPairFloor hb hc hsub hA (by decide : 167 ≤ 512) win
    ((checkTuple_sound validCut5Gap4.out).down (by omega))

theorem tailBound5GapTwo {b : ℕ} {C B : Finset ℕ} (hb0 : 158 ≤ b) (hb : b < 160)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) (hB : B ⊆ C)
    (hr : B.card = 5) (h : B.Nonempty) : 88 ≤ B.max' h := by
  have limit : B.max' h ≤ b := (mem_Ico.mp (hsub (hB (max'_mem B h)))).2.le
  have win := certifiedTailWindow validRows5.out hc hr hB
    (fun _ hx => (mem_Ico.mp (hsub hx)).2.le.trans hb.le)
    (fun x hx => le_max' B x hx) (limit.trans hb.le)

  exact fixedPairFloorStrong hb hc hsub hA (by decide : 167 ≤ 512)
    win limit (by omega : 160-b ≤ 2) validCut5Gap2.out

end OMA.Max160Ranks

namespace OMA.Max160Ranks
open Finset

abbrev Collision (A : Finset ℕ) : Prop := ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Under distinct subset sums, the seven entries below the true second maximum
contain a member at least 129 and at least two members at least 117. -/
theorem largeTail {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (h160 : 160 ∈ A)
    (hex : ∃ y ∈ A.erase 160, 156 ≤ y) (hc : A.card = 9)
    (hn : ¬ Collision A) :
    ∃ b ∈ A.erase 160, 156 ≤ b ∧ b < 160 ∧ (∀ u ∈ A.erase 160, u ≤ b) ∧
      (∃ a ∈ (A.erase 160).erase b, 129 ≤ a) ∧
      2 ≤ (((A.erase 160).erase b).filter (117 ≤ ·)).card := by
  obtain ⟨y,hy,hylo⟩ := hex
  let E := A.erase 160
  have hE : E.Nonempty := ⟨y,hy⟩
  let b := E.max' hE
  have hb : b ∈ E := max'_mem E hE
  have hbHi : b < 160 := lt_of_le_of_ne (mem_Icc.mp (hA (mem_of_mem_erase hb))).2
    (mem_erase.mp hb).1
  have hbLo : 156 ≤ b := hylo.trans (le_max' E y hy)
  let C := E.erase b
  have hC : C.card = 7 := by
    rw [show C.card = E.card - 1 from card_erase_of_mem hb,
      show E.card = A.card - 1 from card_erase_of_mem h160,hc]
  have hSub : C ⊆ Ico 1 b := by
    intro x hx
    obtain ⟨hne, hmem⟩ := mem_erase.mp hx
    exact mem_Ico.mpr ⟨(mem_Icc.mp (hA (mem_of_mem_erase hmem))).1,
      lt_of_le_of_ne (le_max' E x hmem) hne⟩
  have hSD : Erdos1.IsSumDistinctSet A 160 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S,hS⟩ ⟨T,hT⟩ he
    apply Subtype.ext
    by_contra hST
    exact hn ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hST,he⟩
  have hPair : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160 := by
    simpa only [C,insert_erase hb,E,insert_erase h160] using hSD
  have hCN : C.Nonempty := card_pos.mp (by omega)
  let a := C.max' hCN
  have ha : a ∈ C := max'_mem C hCN
  have haLo : 129 ≤ a := tailSeven hbLo hbHi hC hSub hPair hCN
  let B := C.erase a
  have hB : B.card = 6 := by rw [show B.card=C.card-1 from card_erase_of_mem ha,hC]
  have hBN : B.Nonempty := card_pos.mp (by omega)
  let d := B.max' hBN
  have hd : d ∈ B := max'_mem B hBN
  have hdLo : 117 ≤ d := tailSix hbLo hbHi hC hSub hPair (erase_subset a C) hB hBN
  have hdNe : d ≠ a := (mem_erase.mp hd).1
  refine ⟨b,hb,hbLo,hbHi,fun u hu => le_max' E u hu,⟨a,ha,haLo⟩,?_⟩
  change 2 ≤ (C.filter (117 ≤ ·)).card
  have sub : ({d,a} : Finset ℕ) ⊆ C.filter (117 ≤ ·) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_filter.mpr ⟨mem_of_mem_erase hd,hdLo⟩
    · exact mem_filter.mpr ⟨ha,by omega⟩
  simpa [hdNe] using card_le_card sub

/-- Native inputs whose seven-member tail violates either rank bound have a collision. -/
theorem collision_of_small_tail {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (h160 : 160 ∈ A)
    (hex : ∃ y ∈ A.erase 160, 156 ≤ y) (hc : A.card = 9)
    (small : ∀ b ∈ A.erase 160, (∀ u ∈ A.erase 160, u ≤ b) →
      (∀ a ∈ (A.erase 160).erase b, a ≤ 128) ∨
      (((A.erase 160).erase b).filter (117 ≤ ·)).card ≤ 1) : Collision A := by
  by_contra hn
  obtain ⟨b,hb,_,_,hm,⟨a,ha,h129⟩,h117⟩ := largeTail hA h160 hex hc hn
  rcases small b hb hm with ht | ht
  · have := ht a ha
    omega
  · omega

/-- The native H4 now needs only inputs surviving both necessary order statistics. -/
def Remaining : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 160 → 160 ∈ A → (∃ y ∈ A.erase 160, 156 ≤ y) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∀ b ∈ A.erase 160, 156 ≤ b → b < 160 → (∀ u ∈ A.erase 160, u ≤ b) →
      (∃ a ∈ (A.erase 160).erase b, 129 ≤ a) →
      2 ≤ (((A.erase 160).erase b).filter (117 ≤ ·)).card → Collision A

theorem consumer (remaining : Remaining) :
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.H4 := by
  intro A hA h160 hx hc hsq hsum htwo
  by_contra hn
  obtain ⟨b,hb,hl,hu,hm,ha,hd⟩ := largeTail hA h160 hx hc hn
  exact hn (remaining A hA h160 hx hc hsq hsum htwo b hb hl hu hm ha hd)

end OMA.Max160Ranks

namespace OMA.Max160Ranks
open Finset

def tailFloor (b : ℕ) : ℕ → ℕ
  | 1 => 1
  | 2 => 14
  | 3 => if 158 ≤ b then 34 else 33
  | 4 => if 158 ≤ b then 61 else 60
  | 5 => if 158 ≤ b then 88 else 87
  | 6 => 117
  | 7 => 129
  | _ => 0

/-- Every subset of the tail obeys the rank bound at its cardinality. -/
def TailBounds (b : ℕ) (C : Finset ℕ) : Prop :=
  ∀ B ⊆ C, ∀ h : B.Nonempty, tailFloor b B.card ≤ B.max' h

theorem fixed_tail_bounds {b : ℕ} {C : Finset ℕ} (hl : 156 ≤ b) (hu : b < 160)
    (hc : C.card = 7) (hsub : C ⊆ Ico 1 b)
    (hA : Erdos1.IsSumDistinctSet (insert 160 (insert b C)) 160) : TailBounds b C := by
  intro B hB hn
  have hr := card_pos.mpr hn
  have hb := card_le_card hB
  obtain h | h | h | h | h | h | h :
      B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 ∨
      B.card = 5 ∨ B.card = 6 ∨ B.card = 7 := by omega
  · rw [h]
    exact (mem_Ico.mp (hsub (hB (max'_mem B hn)))).1
  · rw [h]
    exact tailBound2 hl hu hc hsub hA hB h hn
  · rw [h]
    by_cases hgap : 158 ≤ b
    · simpa [tailFloor,hgap] using tailBound3GapTwo hgap hu hc hsub hA hB h hn
    · simpa [tailFloor,hgap] using tailBound3 hl hu hc hsub hA hB h hn
  · rw [h]
    by_cases hgap : 158 ≤ b
    · simpa [tailFloor,hgap] using tailBound4GapTwo hgap hu hc hsub hA hB h hn
    · simpa [tailFloor,hgap] using tailBound4 hl hu hc hsub hA hB h hn
  · rw [h]
    by_cases hgap : 158 ≤ b
    · simpa [tailFloor,hgap] using tailBound5GapTwo hgap hu hc hsub hA hB h hn
    · simpa [tailFloor,hgap] using tailBound5 hl hu hc hsub hA hB h hn
  · rw [h]
    exact tailSix hl hu hc hsub hA hB h hn
  · have e := eq_of_subset_of_card_le hB (by omega)
    subst B
    rw [hc]
    exact tailSeven hl hu hc hsub hA hn

/-- The native threshold witness determines a unique second maximum. Under the
no-collision hypothesis its seven-element tail satisfies all seven order statistics. -/
theorem classify_native {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hm : 160 ∈ A)
    (hx : ∃ y ∈ A.erase 160, 156 ≤ y) (hc : A.card = 9) (hn : ¬ Collision A) :
    ∃ b ∈ A.erase 160, 156 ≤ b ∧ b < 160 ∧ (∀ u ∈ A.erase 160, u ≤ b) ∧
      ∃ C : Finset ℕ, C = (A.erase 160).erase b ∧ C.card = 7 ∧ C ⊆ Ico 1 b ∧
        A = insert 160 (insert b C) ∧ TailBounds b C := by
  obtain ⟨b,hb,hl,hu,hmax,_,_⟩ := largeTail hA hm hx hc hn
  let C := (A.erase 160).erase b
  have hC : C.card = 7 := by
    rw [show C.card=(A.erase 160).card-1 from card_erase_of_mem hb,
      card_erase_of_mem hm,hc]
  have hS : C ⊆ Ico 1 b := by
    intro u huC
    obtain ⟨hne,hmem⟩ := mem_erase.mp huC
    exact mem_Ico.mpr ⟨(mem_Icc.mp (hA (mem_of_mem_erase hmem))).1,
      lt_of_le_of_ne (hmax u hmem) hne⟩
  have hEq : insert 160 (insert b C) = A := by
    dsimp only [C]
    rw [insert_erase hb,insert_erase hm]
  have hsd : Erdos1.IsSumDistinctSet A 160 := by
    refine ⟨hA,?_⟩
    rintro ⟨S,hS₁⟩ ⟨T,hT⟩ hst
    apply Subtype.ext
    by_contra hne
    exact hn ⟨S,mem_powerset.mp hS₁,T,mem_powerset.mp hT,hne,hst⟩
  exact ⟨b,hb,hl,hu,hmax,C,rfl,hC,hS,hEq.symm,fixed_tail_bounds hl hu hC hS (hEq ▸ hsd)⟩

/-- Numerical and third-entry witnesses from the native type are unrestricted on the
affirmative side. This theorem supplies an actual collision whenever some tail rank fails. -/
theorem collision_of_rank_failure {A : Finset ℕ} (hA : A ⊆ Icc 1 160) (hm : 160 ∈ A)
    (hx : ∃ y ∈ A.erase 160, 156 ≤ y) (hc : A.card = 9)
    (fail : ∀ b ∈ A.erase 160, (∀ u ∈ A.erase 160, u ≤ b) →
      ¬ TailBounds b ((A.erase 160).erase b)) : Collision A := by
  by_contra hn
  obtain ⟨b,hb,_,_,hm',C,rfl,_,_,_,hc'⟩ := classify_native hA hm hx hc hn
  exact fail b hb hm' hc'

def RankedRemainder : Prop :=
  ∀ b : ℕ, 156 ≤ b → b < 160 → ∀ C : Finset ℕ, C.card = 7 → C ⊆ Ico 1 b →
    TailBounds b C →
    let A := insert 160 (insert b C)
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    Collision A

/-- Literal registered consumer. The remaining four fixed-pair exclusions carry all
three original numerical hypotheses. -/
theorem native_of_ranked_remainder (remaining : RankedRemainder) :
    OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.H4 := by
  intro A hA hm hex hc hs hsum htwo
  by_contra hn
  obtain ⟨b,_,hl,hu,_,C,_,hC,hsub,eqA,hr⟩ := classify_native hA hm hex hc hn
  rw [eqA] at hs hsum htwo hn
  exact hn (remaining b hl hu C hC hsub hr hs hsum htwo)

end OMA.Max160Ranks
