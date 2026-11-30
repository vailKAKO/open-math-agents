import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1

/-! Source definitions for left graph 368064 from merged reduction e1af77cb. The single-clause reverse unit propagation proof and bit-sliced occurrence index are adapted from the independently checked proof for left graph 466056, SHA-256 8d8f55a90a4db90de1bf8525716242ce7e61221d5d7f2daba78b1cfa425df892. The block soundness argument is local to this proof. -/

namespace RamseyCubeCopy

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b

private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc

private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)

private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)

private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)

private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]

private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range 16).flatMap (fun j => (List.range n).map (fun i => (i, j)))

private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0

private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'

private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')

private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'

private def autsL_g0 : List (List Nat) := [
[0,1,2,3,4,5,6],
[0,1,2,3,5,4,6],
[1,0,2,3,4,5,6],
[1,0,2,3,5,4,6]
]

private def autsG_g0 : List (List Nat) := [
[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
[1,5,0,7,2,6,3,4,14,15,11,8,13,10,9,12],
[2,0,4,6,7,1,5,3,11,14,13,10,15,12,8,9],
[3,7,6,0,5,4,2,1,12,10,9,15,8,14,13,11],
[4,2,7,5,3,0,1,6,10,8,12,13,9,15,11,14],
[5,6,1,4,0,3,7,2,9,12,8,14,10,11,15,13],
[6,3,5,2,1,7,4,0,15,13,14,9,11,8,12,10],
[7,4,3,1,6,2,0,5,13,11,15,12,14,9,10,8]
]

private def specs_g0 : List (Nat × Nat × Nat) := [
(0,1,6),(0,2,6),(0,3,6),(0,4,6),(0,5,6),(0,6,6),(0,7,6),(1,0,6),(1,1,6),(1,2,6),(1,3,6),(1,4,6),(1,5,6),(1,6,6),(1,7,6),(2,0,6),
(2,1,6),(2,2,6),(2,3,6),(2,4,6),(2,5,6),(2,6,6),(2,7,6),(3,0,6),(3,1,6),(3,2,6),(3,3,6),(3,4,6),(3,5,6),(3,6,6),(3,7,6)
]

private def baseF : List (Nat × Nat) :=
  ramseyClauses 7 368064 ++ symClausesAux 7 autsL_g0 autsG_g0 specs_g0 (7 * 16)

private def cube0 : List (Nat × Nat) := []

private def cube4 : List (Nat × Nat) := cube0 ++ [(0, 2 ^ 59), (0, 2 ^ 43)]

def H4 : Prop :=
  ∀ a : Nat → Bool,
    (∀ cl ∈ baseF, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) →
    ¬ ∀ cl ∈ cube4, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)

end RamseyCubeCopy

namespace OMA.R45Rup

abbrev Clause := Nat × Nat

def Sat (a : Nat → Bool) (c : Clause) : Prop :=
  ∃ v, (c.1.testBit v = true ∧ a v = true) ∨ (c.2.testBit v = true ∧ a v = false)

/-- The two masks contain variables assigned true and false, respectively. -/
def Extends (a : Nat → Bool) (assignment : Clause) : Prop :=
  (∀ v, assignment.1.testBit v = true → a v = true) ∧
  (∀ v, assignment.2.testBit v = true → a v = false)

private def residual (assignment clause : Clause) : Clause :=
  (Nat.xor clause.1 (Nat.land clause.1 assignment.2),
   Nat.xor clause.2 (Nat.land clause.2 assignment.1))

private theorem residual_sat {a : Nat → Bool} {assignment clause : Clause}
    (h : Extends a assignment) (hs : Sat a clause) : Sat a (residual assignment clause) := by
  obtain ⟨v, hv⟩ := hs
  refine ⟨v, ?_⟩
  rcases hv with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · have hf : assignment.2.testBit v = false := by
      cases he : assignment.2.testBit v
      · rfl
      · have hv := h.2 v he
        simp [ha] at hv
    exact Or.inl ⟨by simp [residual, hp, hf], ha⟩
  · have ht : assignment.1.testBit v = false := by
      cases he : assignment.1.testBit v
      · rfl
      · have hv := h.1 v he
        simp [ha] at hv
    exact Or.inr ⟨by simp [residual, hn, ht], ha⟩

/-- A single pass over a clause either finds a contradiction, forces its sole
    remaining literal, or leaves the partial assignment as it is. -/
def step (assignment clause : Clause) : Option Clause :=
  let p := (residual assignment clause).1
  let n := (residual assignment clause).2
  match Nat.beq p 0, Nat.beq n 0 with
  | true, true => none
  | false, true =>
    match Nat.beq (Nat.land p (p - 1)) 0 with
    | true => some (Nat.lor assignment.1 p, assignment.2)
    | false => some assignment
  | true, false =>
    match Nat.beq (Nat.land n (n - 1)) 0 with
    | true => some (assignment.1, Nat.lor assignment.2 n)
    | false => some assignment
  | false, false => some assignment

theorem empty_unsat (a : Nat → Bool) : ¬ Sat a (0, 0) := by
  simp [Sat]

private theorem unique_bit {mask : Nat} (h₀ : Nat.beq mask 0 = false)
    (h₁ : Nat.beq (Nat.land mask (mask - 1)) 0 = true) : ∃ v, mask = 2 ^ v :=
  (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_beq_eq_false h₀)).mp
    (Nat.eq_of_beq_eq_true h₁)

theorem step_sound {a : Nat → Bool} {assignment clause : Clause}
    (h : Extends a assignment) (hc : Sat a clause) :
    match step assignment clause with
    | none => False
    | some next => Extends a next := by
  have hr := residual_sat h hc
  unfold step
  generalize residual assignment clause = rest at hr ⊢
  rcases rest with ⟨p, n⟩
  dsimp only
  cases hp : Nat.beq p 0 <;> cases hn : Nat.beq n 0 <;> dsimp only
  · exact h
  · cases hbit : Nat.beq (Nat.land p (p - 1)) 0 <;> dsimp only
    · exact h
    · obtain ⟨v, rfl⟩ := unique_bit hp hbit
      have ha : a v = true := by
        simpa [Sat, Nat.eq_of_beq_eq_true hn, Nat.testBit_two_pow] using hr
      refine ⟨fun w hw => ?_, h.2⟩
      simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact h.1 w hw
      · simp [Nat.testBit_two_pow] at hw
        subst w
        exact ha
  · cases hbit : Nat.beq (Nat.land n (n - 1)) 0 <;> dsimp only
    · exact h
    · obtain ⟨v, rfl⟩ := unique_bit hn hbit
      have ha : a v = false := by
        simpa [Sat, Nat.eq_of_beq_eq_true hp, Nat.testBit_two_pow] using hr
      refine ⟨h.1, fun w hw => ?_⟩
      simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with hw | hw
      · exact h.2 w hw
      · simp [Nat.testBit_two_pow] at hw
        subst w
        exact ha
  · exact empty_unsat a (by simpa [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn] using hr)

theorem extends_negated {a : Nat → Bool} {c : Clause} (h : ¬ Sat a c) :
    Extends a (c.2, c.1) := by
  constructor
  · intro v hv
    cases ha : a v
    · exact False.elim (h ⟨v, Or.inr ⟨hv, ha⟩⟩)
    · rfl
  · intro v hv
    cases ha : a v
    · rfl
    · exact False.elim (h ⟨v, Or.inl ⟨hv, ha⟩⟩)

end OMA.R45Rup
namespace OMA.R45
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
end OMA.R45



namespace OMA.R45Rup.Indexed

/-- Each bit position names a clause. The six masks hold its remaining literal count. -/
structure Counts where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat

def Counts.dec (c : Counts) (mask : Nat) : Counts :=
  let b0 := Nat.xor c.b0 mask
  let m1 := Nat.land b0 mask
  let b1 := Nat.xor c.b1 m1
  let m2 := Nat.land b1 m1
  let b2 := Nat.xor c.b2 m2
  let m3 := Nat.land b2 m2
  let b3 := Nat.xor c.b3 m3
  let m4 := Nat.land b3 m3
  let b4 := Nat.xor c.b4 m4
  let m5 := Nat.land b4 m4
  ⟨b0, b1, b2, b3, b4, Nat.xor c.b5 m5⟩

def Counts.moreThanOne (c : Counts) : Nat :=
  Nat.lor c.b1 (Nat.lor c.b2 (Nat.lor c.b3 (Nat.lor c.b4 c.b5)))

def without (x y : Nat) : Nat := Nat.xor x (Nat.land x y)

/-- The highest set-bit index, within a mask of at most `2 ^ widthLog` bits. -/
private def loneVariable (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x4160c2483cd84b85845366e09133d70c5584a7e9ccb9c290149513d9dec6cc3f04ad6d854c941b6a7ee998149cd1d4b5f05df92c1c14002d1c87bd4cda3ac47d384c02babaddcd85c9a66f250efb6f7ba82af768666a242be09d656914253342c0e0063a6ff754ba303afc14e800051b486393dc7c356a9ff3778c76d9c49d3eac6e1cf5831f2c45d5e66b7e639d58861fa4f039a52de69d515977f30dc516f800a8fc95924de2a50f936739d159e0b34fc2729dc572c7ca4d8e87f053b95a313b0b8dc3e706fa5d45dc003eedd74c7ad1bad0f3b1fa3f1517f424500608a492b50443237e55e3badd7cf65ad1caaa68019037fb7c9d41e23db58dc56bceab8fb0818fb2e23ba7c4d613fe40782c90630b4580b0cebbb818733a8e7e8eb3f98691cfe309400208239ae1298087a1513cca51a52cc6be05b263b5dc84e8d5ebe86c01c7a90e7e6bf56f324af1dede954854477f294167b7dd17445bef3e500bf6da9fef1360e6c59e47a2c65cbd5cfb02a5272c92fa2003e32354649cd9d691c6287bb17bdc9127179bd05c0775bd5ac758f8bc44c0a442036bbb73b11b4ce3fd9d3476335cb70fec5da4c7f1dc80b315ae8c1a7d17e08c2f0008b060729b25266ab5ed0255d0d71870bee5bc2f284ef501bd737d13fb5fd6bb123a64ab405372e0048b239c381ebdd11f296fabab1e90d20356dc6b1dd2c5adb604b3b2c973a6fb8b84206641a7675ce2af5de839fdc89dfc6198e012d90e6cf3102d6a884348cf456a4a58e945a053456d7882b8fecc52ccd43f5233e81274804ad207f52b870c89003404a86202948040000 (9 * (x % 523))) 511

private def loneSlot (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x80180200c803e7d00d294804819e7e35f00eedd295688805fcb81a655e7faa136047300f4f7ede024296dd8689728806b6cfcc91081b3fc6566e8e80b09aa25c6361e9547489b010d294f87d6edfa280259db297e62dd961868a55d7292ac807557b6dab3fcdc8091107d81c0c83fdd04657df46e913be81831b0aadfaa36455c75e3362a09e96970475f3589ccd1011a57d2a3774f979a7d7422ee011ba295160267719dcc09298f0fe63aefddaef5619a5e68bebf55e31472ab732ad10a808dd3558f30b6e0e8ab46a0fce4d7c811f59120a607ea3b81d4520c95343fe633d0533c658fe3df5da46ea0ed13c233e82f08832b1ab0b1e6ae0961aa45b764666d5c82185e4f8c363e25a0aba8e97b95971d6a476a78f36b2989dab9cd28c30129d5a58d64d2b3b6378be14fa2be79b86b7d818342348bee11b311c841a2a88a517c420271bb7728d59dd6a5c0ae2d29950ff106c3e6445aaf05ffddbcb8ef6f1761a948a5f85268c839ec003c55f3a3315d3172b2eab742da2aefd310be52809ed9dd4e91559df0f3176db6f0a20e9214ab517f6a1944fcf17b4d8055c824101f6740913f530a724207f4dca3c59c81e7934532620ca578535c943ffb84634b4fd0605933dfa7659bd9fe414bdf6c2fda53bc6eb7ae0ee92813dc86234936e83d23f09e1f833bd3b1bf7eb0c32e1e70fcae141496212daa59cd5b871a64728666e7bc5c92fa219d4a5e51faf8d700364ccae266f9a0b269ba99a6e984a9b966ca972744d6b3ca477b21a794bbf37ca5b2a37e89e4b2abadb3cd39178c430301346e9d65dea59337d65c3dd2c73b3b77b7379f57be28f54fbb8d2bfe0479cead86cf5c7d999d184ce44240ab48c159ee2a021b42f311d58c8428b3a2bcc188bff2518246c431c4028f841bcc5f7732c78d6be79ded416a6a81c0b083e2ee4029a5c0510667f11b496c4fece6527d45b7eeaf14e0600fb5ddc5afcb9ec8ef7546f188fa61b12494934ba60a40853a1268dad883a713ec10d103d0675603253a4e6b3165a0d329f372cb122ebd14b7516c2db5002afe16fd4dc410c822e53b5d80ae7aedaa9edd53f9e92a2555ac7ddf1642f3279776eef2b700e50a36300ea1e3215b92ab63b31808876a24579453a0fd0ded17c40d4d9575056c2cc83bd04112831f7266741ca2914334f54eaa0a85892432c4080b464dd543a3d0ce59d16981f3f67941e04545722635860cb56f5793e953657cc95bc340044ab850d86353ecb50e09d0759305aacb33e539fa827065a076bdaf77fe557f14c990df7f4ac30461da6c983bd49c6ec1ed7af9c00efbc69297a113e04cc87786235403937095e84fc6d2482cf0a44de201ae834176bd49c8b1cb88f7f5aab0d0e032f4451e80db0fdeb2ae2764415a4a96363812e0bbaa65509ced1c5b93ef71b4ea648ed02877f466fb537bdc675ca1022fb08d21ae0cd4b8715e62d11fb4c3f8ed0a701250365722ccb22de275966fa153a0c39a26a0b5baa05d9a7434e99eb74aa044b97ace6cbf61973849745d90d6c3413cbbb0478611b22921a7a53c4bc198f38cafca6af7b2bfab37f74e89fae74b39b8abb273db47decd46ba9182048c565d304cf401429046f6e49d70795df41ea5a69c33895dd66bddc3e5fbd2d76973cc903b8f7a7b89a237ac39f588afbe3fe88f60634fca21b8ec282c0582e0598c79d1aaeae4e686d14ff5d1947da41a99e988185993ce51894258620ac19f48ddfa15ac1dee34f1a03fdd1b5f4d2f499711e3ad58d75e843c338b4952a2ca4fcc206e88c464ff3ce95198ba2476afc44da91c59ad029894f85fa01bdc9bc6018d774a6f2c86068d73c0be8d859df968d42ac36a749fa82429c0cb9f08438fe2f6efe4122229b35a5c1cff5111f0668866f1220fb4a0f76c57b2fed7e9e6663d27e3e445c9c37ef0b0af29584e17596010f2fb643adddb025b0b7dcbabc9ec91a3ef8eff547fbbf1992c8fb77b61c133125bbb94a7a434c491a61d9ba41f3f854141a13f6c68e64fad952e83b04f714dfeec262a0d243f03ec8a0683de5610c03265673a5789e6c15e317a325a1b3bd332389f4e9f72d909b1325b2ec406d15c21b764ce16dde22dc93a50187c2b0aabe171d8fd5098dc5ee710df27823c72e54e87b5ea9380b7ffe7b817edbfc9a9f4f5dd6b6a3fab07e93d27a26e6055b555c7e0c6df282f643a07f33a5579811976ff0def3ebdb71dd10e64d50a4450631fe10ebf061e45b5216e23b93a76ab79d33b42bc1811b18881b96a350d458cb69468373a12e8fd1ed7dee0a017d17940ef514da791576b82057bd7c2d7acc84d21bd132c4129cb2842f81f8cc82674a7742b1fca34b091546c335739f55b8beab99b0a9a0058acbf244f822c5d3f0815beb4727b4de5ad544122a3ead60cf32359eb1016ae14820e783f7c7b7950e31e13b1455deb573bce264332587b440cc3f457056d57a4483ea59153707457df48c961ebbc404a401fc444b174b860de0d976263654e3edeceb51100e0a2cfd0872059439805beb5acc84733f60f53acadfa9ae52716b865b28e07769abdb767f78c37fe6a1f5801a814d418991860df84eff4b3abc31a4d4628b8da7892c99a6d3be96649db9d6ed3581ee20d7b063b9c19560f0b00bc7efd92a1317a2d9913f64d04d628c880be787a302369074044cc938aa9096f25e857fdfc7b68d2555382da53f0bdcf44ef04e219d11af50b835ed517778fbd5d1f9c9cc6b1d46ab899fef805bc5abad4b0ee760e1de93303f24460721e9fc20dc54c0fe71eeb360dae328c765a1d4164eda4b890964356639afe12f64b0bc905aa77fb551dcd9cfed3d1d4685bae743f0fc071c28a4eb3546497f9ed1e722887f77f5ff7670ff9b54a8a7be672c686d15cbffb103e4b2fcb5608eced21ba8ce0df1ed4c7c0872bf25e76742d2dbc1fcc6a4c451df8f6d3d0b1cf7025cd251d53366ffd7232a7ccc10522e8bee28e4d5979316fb2fe154e3ba0db5839b16426b0900b624bbabcef05ec189a821d435f67e9aa8eeb82e34abe0f0456b3b98f20acf9006ccd4ef628de9747c284a9eb746874d91c48d6dbf4342b323cc5e9bb18e347967661230eb232d4922dada7bdbe53d7804bd1fe199389f39c6ccb031dca74c6af81c9b2c51ffac3d5380f9174f9798a06d5ae80354b4d0d9b99b1abc1d1274621db57047dfc50cd55cf6bb70b91925320502d8c6d5565e525305368cf57c7015fff2916854707256e58989d82a907a1385e0cce41fc06a5b10769da3833923095ef89d678c0bde488c3fe2a5fc84fd2ee4f76a94173d599c91fa43b9933f7b12a7b96fd9a33c737b300c3a8f2f591568b01c1be4e3dfe9fb28f7a0f0649f04fdb5aa22eefb8f39dc29c9f2c1166583bc0e0626d98d49979e0921ab5a7eaf0b84e7c6486e24d150431f5ebad19574b7dbcf141b5f899f060989191186c1a99494fce69aa18ad8242621f8637e60ad4371a077848ef69dfb3db15be9cc1e879ee4a904f2e5da04ebafdea731b62e5f4e7a92f54ad998d3c11fe113aeb4158e04775f2cc8446b5c3485d8b5b9a953d96a2df22a50508cc3ad106f60a88d902465351ff46ceceabef51ad508bbe38248f646b08dbc458e0daa3861c69769aec4d02a7c4895c03f8684cfa13c41be9edc9c496c6174818ed7f775876a70d392c9d93607bec8d8c4a3c1d7cbe9d6fd86d729e0bf69698ced43344ac4d896a8b344a0a66a833ce42ad75c0d5ebba0c57085bb33909e3e308e56f0f97e4247b223bf929c67835b0205c2614d0096c5123101f1da0669b258678d1f132d621023eb4b9240f8d466c6daf7b3ce0feea7d7ea347e67dc063e88327f53f3e5ac745d7829c4a467f04bf0b1d8caf32009598ab4e219b75a6ab60238b0f3755fb7f3b43bb37ddec6eb031155b1cb2b7e4a3cbb31fbcaf44ecaca91a4a69ef94c8f009fa548afafbca86f1a1cb92dc148fcb2e77c3d161d521134484126faebbc42d94b3d77a585934d382492d78a62f93d9ccdca42751f40c1085597b14297fa148a2f6d5ee68f6d76507d1adaaea52fba383c0370501467154b6dffc5aec3d0f62bea50d39bb44008803f9b3c8b983069abe3dfbb65621d30c12b73272765683933a662378aa18e6ddb715f9e6318706a338ed5a27e1b3ce33d34c522398a69f5cd7ea08e872e5d190a371b146bd25c6f32ed70d407f71d1691bc22f9ab772554cf73316e207de3e452dd02f93b5f25028c887d47e2b1d57aacd5de186601d9226fd6527099693dc6307ee8bfc10e36af285d6824cf7c7329fe557c9e886dbb5f017a9467b80c00080000be7c29381835eedc687fca654aa04724f6023dd7727b6b90f3fb6e7b085c5e9489ad287d5a279dae6161755c2ab556ab2c7f07c0c7d03df313a830ade6445e2a0896ff34cd0a5637679942111a515770c08f0eaeeef4a5debe313b72109dd2f2f0e769f4d61f40a5a3a45153363233bfe2da30ec232f07b191e59605b666c217f8be24ba7b94d69a77b28ab88c29d4d633b5be02bd86a18248a1b2840889c411ba8d46a4e2c50e6c24595fecb7f1694785183803b3a2d302e92d9fd2e51ed8e90def76c0a121317e94317a05440f73ff522414db59b792261577c93b83b4e058fa6bd814ac2e3bb7ad927c85935d22e1ebd2f7d32d0fb41312c9cc7192857bb2f9d491f96ffcc96f82689a54a86c97433c9b204baca437d4b1db291630246d5dd336c3c73a7b6f568f4b8ce03eacf5b99cce30aa158a012f258b8b2cc0ff12451c3f83c5e2c6be6d40a80082e3f5bf666b48feb27c7ed4dffb45aeec75458f912334aa3fa11ad77120d0066324e6a59f9f2b11d1316b4ffe15dc3821b5ce79a9d3f8a24c7c641796ef10e462f1e2b913b288645639fdec40c574c2bbcf282265ca1333ea95882c3b455420cd1683f51df57158556e3e857bbc24490d73ebe08592aca53826f075f7657e98ff49460c9749b1ec9bfbc57a004b785402094fc582b44c1ad1759c7b875a90df4440daeb1763a496370ba54fd1b3ee4e9ecf7f3b52c6610108ce0b8702d04c2d0924f72122c5951523990b405c433eb6043acdf60848d8f340baf61092053b197caeaf6faa74dae69b72727dd6b920365ccf328f6e307841d69b95cbdc5fa768c8ff799a1c388aefe7062a20c2758198b1a94e514e19341998799218886119edf9c1c4f0fdcf4c9963ac75dc32951a4e06d463ce88b96aeda89ac893f9fc9a18ca6e6053bfd84967ac249e428b9e38e6ee221359cfe1ef86520e0f67b17e863c3e39c20af9577580f1439b01b7cbc81a2efefba92b77a132bba7a3490d9af3e140f6b64e52d04edfd62943ec893dd0bf56678815da31b3a237e9e90825a405c204cdde193987baaa1d7097ee6f26c71e86a927fe816fc84f4b69b06d26e5f5540c582ea06a54118f0cebcdd04d444ffe0f055b4e22a759d22bb1b01b850ccb58362e7ed609f178f50790b81bd67abd2032b9ca2f7cc74a6b1e4af46b738b8a99a9ffcbef81d3e5bd27a5ac121ad5322b0fe13e77c7a0e23b0deabcd331b433f356c447590073f471ea049fc31730dd76154decd0ff2ce71f397eb484660ecacae46b728d699766c36a1e1a741785f4ee3aaa4c8b7891a6c965b9c35720c63a955affefc130d9864c6270bda2f9064cbaa8f247fcb67552a52dcef039d050aed478ed1ecc54699fd5bbad3e75de83f1071fc154b71d60c28ba1c4ec88f355afd64a9047fadcced2467e73fbf2893537f8e717f6ff6ff8a896716d0ffae4ab55ceca8bf1d7bfbf1673dbbc6951c6d21ce5ccd52ffc2a61048bde4c9302fde3ab5716308f24aceec1721cf66a8d2e2e0e6b2f1f8ffd4d8dd7c19ea873c47bf3b315e88e267530d2d3dacdbd77f1fd388c6b31c4c51c851e3d4f909786d4034d0c9b01d0620703c4f5ce70a25202cd545243677c6ffe6847248972a8137ccdc05106a3722ff888bf487e2984ee4e940598fa39321296fc3c62ff8f11551c0e3cfb1a0e9efb59eee39cc9e165bbf26c4980915a60b7c6324c430bac74acf05f705f190c1994e9a9d8121e7e5436777f683dae9b878a8fe5ceb9a722e47a84acd3be10b400462cb6b485cb99d95f21507ad06099013506cdbeed4fe37f638da8df385975c4c7c3c0284b3c39ec495747d7e875d38d92bebc49d7bd6ed71bf58cd343d88b33a653cdd745eac56bb29e28e4f9647abf867701f61396b30fd9fb248d02d523d923d45daecdfa7c346dbf88253eac6781a454bed8b1ff8aa19a6aa38a754f3ab36c6d114cb14a231ef43ca8a684c79f9af9a851cac13b2d3d0520483fad42c3d6858381d77f92cdb750c0f97a97e8a15ed6d67d0ae9ba20361454b5c59d0eea49ba0879b2982abdbb51d22b6275392622a17db69e57058ec7e0e32c518a5cd68e75d03706bc6f270cf7091af99254732206e4402e5f18c747dd56d5c65f225526692306bfb3695d5cf629e7c86da01667a00000a29235d68665347102272690e6e65c48997d49d96162aaab107bd02139add5e196eccf375420514c07aeda5c312108f2e69e1f3a3953233ada2231b1895f66bf8aba6d68b278c1d62bdf86948983fc408d3e2b6c15fdf1585003ad2f2d8e50e8f76b21294205373e24059a260c92b4dfa51493ba926934e1df7c0fa12b7187bad486fe6f79a46c83c84b937cdb13015dcc3b7b58f3e02f5ace21572f18b1ff01c2c5dbe5a7fe3e665fea7ecfb3ec68f8349a10711065e699f1d124fedc2b5ba9ca23640ef062eb9088539e40bc2a281ca0ea82c25411671de5843e7bc10d6e07ac926ef7598e45f49a9be79f78409382a1ac9c65a8443eb0a480b9d1a4e87f2c6508b86f4c124e22b1510b3432042f5fd8ebae91f196af574c9b67dc202cf26e241c95b5f9c8e9a08ad061c2698a4e419298618719dc1bfdb99575c95006cce76ad9abf9e18b604d83ac142738d220cfd8640f57e73e20ae757438b7b1a1fb9779bb948ff3df6a52cdfc43d3dc56515cb39e9d259c1fde087a1d6ee5c70a918154f3b05e5e0c4a05117ebb4d3fdf5b3a742ba1b7cb42e609ef4fb807aa32a2f64a54ae737999cbdd3d279120321e12c793afbccb4256b58ff46048172760ecc2cd396845cab6b6698c351a685e3a98b6a6bb9b20b954efbd97626a2e4caf23b66a51f0250978dcc49fcad2de707054a60ba1b88eafc903dcb466fbe352e70ff5a886cfe49cebf1cbf0dba51b1cdd512a58bc92fe39162249c16f652e16b18fe8dc9e9c46b308e130cdab77e38731b1c73d39770339af61fc4e70902b5237c5683896136c04a36f8748684d93ffa21283c58f01bffb09eeeedc9dbbe4975a5c6242f7495f618f94dd807e47763d9877e5ba717a7d3ab3f2ca85bd9450660834fbede368d9384c4bc013c2494d7dd37bead7ad708ccd87a64d73c559e1f95bf701e96ad9e8cf23cd44cde345881ac5a44d8a8a96a9753b351134a1f42a679f8a84c123cf48242b857d76cdac0e97d5ec7cfba1144c58ea3086981bb42b5391a169e48ebe318a48e636f6f1f6ff98731e435f047cd5b224691bfa5d429d6d967900935c65202190d5c37d3615ab0d01adc96d374513aec311f2d1f2531da1b1766aba5b26d6186883e8d26c0f140392d7e8e21105223f25fb4c148925e1c0f9717d476f66c74b8db05db7b4e01ce12f0fefc5ca7e6647ebec5348710e68d11dc1a9b63f62d88440a280ea75401dd3e60d5ac8f7445e9bd7838299c5442a47d197f108a4c022a0b2041d8d91eaf49b52016e195ac8d8acc254e398519cfda75b06b6acf9d603ac038ccfc0f43e1756b7afb8bb8f3c52b43c564b38258ddf1d5c6f814b040c31164d25b22b9cb309db7f3294a4736cbc278320c78bcb56af45171ecb395caa6971a53a8a6a20aefa6254c9b65f0178c9fbde6549a1aafbdcafbde6fa87e48f1bdb91cc2a492e161c152e08fd9e8b2f30b77d31a3d203261e708522682135a3548593e1278effafeecbbd5a442e5f594c7e33d8e5a7a6b3e85a50534ee35383c00493d36d798cba63c54f9401dd9d23bcdd880a438a8752112f419f7c11481856cd997c7ce143ea29802b4a158ea8a336ef6e7305efd5a6905d36d800865190c7d2aafadb373aebf2c530b16ba4d6083d6bf038e8d05125e147e1b7166f54b75dae002efc5b663ec470fd10a9a62c409ea61dc0d4f739bc828441d1808922904091d9b46e0c8cc24984fd906af9cabfcfb3e0b79bb752a5632571d48130c24d12b809c328735277c775691703946963a7209624b6478bde5a19dc9e6ee47db82a31602df9e730a319031707681a3493d8eeeeb5a35f47e2e59b3d504e34bffd358cac5301c23a87f8a71119f6480cd87cdea12b38e936d72fd595d200790baae372f2bb15d5f6bee8c25de1a6f45d92ee66270ea994081dbf72827d1722891c6dfc23fd8f9bcfab785292568124d009b734c7616f695208b63de4dc8e462a22de30903068093ceea5f3e58503bfe8c901b87e11047f7cc2b236cd58006aadf2ad5ee8be195d8661a981da8262276defd7cf952881109ac75694b62dc72a130867fee9e57bfd01a10f7cb36b005f29e8a5d7a978256ddcf8810c74b612a067ee560197ca004e89a966dc80fb6067d018003a9580e67c00280d001000000 (12 * (x % 4099))) 4095

private def lowOne (x : Nat) : Nat := Nat.xor x (Nat.land x (x-1))

def topBit (log x lo : Nat) : Nat :=
  lo + (if log == 9 then loneVariable (lowOne x) else loneSlot (lowOne x))

/-- A literal occurrence maps a variable to the sets of clauses with each sign. -/
structure Index where
  occurrences : Nat → Clause
  live : Nat
  widths : Counts
  variableLog : Nat
  slotLog : Nat

structure Open where
  live : Nat
  widths : Counts

def Open.assign (s : Open) (occ : Clause) (v : Bool) : Open :=
  let live := without s.live (if v then occ.1 else occ.2)
  let mask := Nat.land live (if v then occ.2 else occ.1)
  ⟨live, s.widths.dec mask⟩

def assignMask (ix : Index) (v : Bool) : Nat → Nat → Open → Open
  | 0, _, s => s
  | fuel + 1, m, s =>
    match Nat.beq m 0 with
    | true => s
    | false =>
      let i := topBit ix.variableLog m 0
      let next := Nat.xor m (Nat.shiftLeft 1 i)
      assignMask ix v fuel next (s.assign (ix.occurrences i) v)

def Open.select (s : Open) : Nat :=
  let candidate := without s.live s.widths.moreThanOne
  let conflict := without candidate s.widths.b0
  match Nat.beq conflict 0 with
  | true => candidate
  | false => conflict

def close (ix : Index) (clauseAt : Nat → Option Clause) : Nat → Clause → Open → Bool
  | 0, _, _ => false
  | fuel + 1, known, s =>
    let mask := s.select
    match Nat.beq mask 0 with
    | true => false
    | false =>
      let i := topBit ix.slotLog mask 0
      match clauseAt i with
      | none => false
      | some c =>
        match step known c with
        | none => true
        | some next =>
          match Nat.beq known.1 next.1, Nat.beq known.2 next.2 with
          | true, true => false
          | true, false =>
            let v := loneVariable (Nat.xor known.2 next.2)
            close ix clauseAt fuel next (s.assign (ix.occurrences v) false)
          | false, _ =>
            let v := loneVariable (Nat.xor known.1 next.1)
            close ix clauseAt fuel next (s.assign (ix.occurrences v) true)

private theorem close_sound (ix : Index) (clauseAt : Nat → Option Clause)
    (a : Nat → Bool) (hc : ∀ i c, clauseAt i = some c → Sat a c) :
    ∀ fuel known s, Extends a known → close ix clauseAt fuel known s = true → False := by
  intro fuel
  induction fuel with
  | zero => intro known s he h; cases h
  | succ fuel ih =>
    intro known s he h
    unfold close at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i c hget
        have hstep := step_sound he (hc _ _ hget)
        split at h
        · rename_i hs
          rw [hs] at hstep
          exact hstep
        · rename_i next hs
          rw [hs] at hstep
          split at h
          · cases h
          · exact ih _ _ hstep h
          · exact ih _ _ hstep h

def check (ix : Index) (clauseAt : Nat → Option Clause) (fuel : Nat) (c : Clause) : Bool :=
  let initial : Open := ⟨ix.live, ix.widths⟩
  let s := assignMask ix true fuel c.2 initial
  let s := assignMask ix false fuel c.1 s
  close ix clauseAt fuel (c.2, c.1) s

theorem check_sound (ix : Index) (clauseAt : Nat → Option Clause) (fuel : Nat) (c : Clause)
    (a : Nat → Bool) (hc : ∀ i d, clauseAt i = some d → Sat a d)
    (h : check ix clauseAt fuel c = true) : Sat a c := by
  apply Classical.byContradiction
  intro hn
  exact close_sound ix clauseAt a hc fuel _ _ (extends_negated hn) h

inductive Tree (α : Type) where
  | leaf (value : α)
  | node (left right : Tree α)

def Tree.fill {α : Type} (zero : α) : Nat → Tree α
  | 0 => .leaf zero
  | depth + 1 => let sub := Tree.fill zero depth; .node sub sub

def Tree.get {α : Type} : Tree α → Nat → α
  | .leaf value, _ => value
  | .node left right, key =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => left.get (Nat.shiftRight key 1)
    | false => right.get (Nat.shiftRight key 1)

def Tree.modify {α : Type} : Tree α → Nat → (α → α) → Tree α
  | .leaf value, _, f => .leaf (f value)
  | .node left right, key, f =>
    match Nat.beq (Nat.land key 1) 0 with
    | true => .node (left.modify (Nat.shiftRight key 1) f) right
    | false => .node left (right.modify (Nat.shiftRight key 1) f)

def Counts.put (c : Counts) (slot width : Nat) : Counts :=
  let set (plane bit : Nat) :=
    match Nat.beq (Nat.land width bit) 0 with
    | true => without plane slot
    | false => Nat.lor plane slot
  ⟨set c.b0 1, set c.b1 2, set c.b2 4, set c.b3 8, set c.b4 16, set c.b5 32⟩

structure Data where
  occurrenceTree : Tree Clause
  live : Nat
  widths : Counts
  variableLog : Nat
  slotLog : Nat

def Data.empty (variableLog slotLog : Nat) : Data :=
  ⟨Tree.fill (0, 0) variableLog, 0, ⟨0, 0, 0, 0, 0, 0⟩, variableLog, slotLog⟩

def Data.view (d : Data) : Index :=
  ⟨d.occurrenceTree.get, d.live, d.widths, d.variableLog, d.slotLog⟩

def toggleOccurrences (variableLog slot : Nat) (sign : Bool) :
    Nat → Nat → Tree Clause → Tree Clause
  | 0, _, tree => tree
  | fuel + 1, m, tree =>
    match Nat.beq m 0 with
    | true => tree
    | false =>
      let v := topBit variableLog m 0
      let remaining := Nat.xor m (Nat.shiftLeft 1 v)
      let next := tree.modify v (fun (p, n) =>
        if sign then (p, Nat.xor n slot) else (Nat.xor p slot, n))
      toggleOccurrences variableLog slot sign fuel remaining next

def popCount : Nat → Nat → Nat → Nat
  | 0, _, count => count
  | fuel + 1, m, count =>
    match Nat.beq m 0 with
    | true => count
    | false => popCount fuel (Nat.land m (m - 1)) (count + 1)

def Data.put (d : Data) (i : Nat) (old new : Clause) : Data :=
  let slot := Nat.shiftLeft 1 i
  let old := match Nat.beq (Nat.land d.live slot) 0 with
    | true => (0, 0)
    | false => old
  let tree := toggleOccurrences d.variableLog slot false 128 (Nat.xor old.1 new.1) d.occurrenceTree
  let tree := toggleOccurrences d.variableLog slot true 128 (Nat.xor old.2 new.2) tree
  let width := popCount 64 (Nat.lor new.1 new.2) 0
  ⟨tree, Nat.lor d.live slot, d.widths.put slot width, d.variableLog, d.slotLog⟩

end OMA.R45Rup.Indexed



namespace OMA.R45Chronology

open R45Rup
open R45 (BTree)

def defaultClause : Clause := (1, 1)

private theorem default_sat (a : Nat → Bool) : Sat a defaultClause := by
  use 0
  cases h : a 0 <;> simp [defaultClause]

def Store := BTree Clause

def Valid (a : Nat → Bool) (t : Store) : Prop := t.All (Sat a)

theorem all_default (a : Nat → Bool) :
    ∀ depth, Valid a (BTree.mkD defaultClause depth)
  | 0 => default_sat a
  | depth + 1 => ⟨all_default a depth, all_default a depth⟩

theorem get_valid {a : Nat → Bool} :
    ∀ t : Store, Valid a t → ∀ i, Sat a (t.get i)
  | .leaf _, h, _ => h
  | .node l r, ⟨hl,hr⟩, i => by
    unfold BTree.get
    cases Nat.beq (Nat.land i 1) 0
    · exact get_valid r hr _
    · exact get_valid l hl _

theorem put_valid {a : Nat → Bool} :
    ∀ t : Store, Valid a t → ∀ i c, Sat a c → Valid a (t.set i c)
  | .leaf _, _, _, _, h => h
  | .node l r, ⟨hl,hr⟩, i, c, h => by
    unfold BTree.set
    cases Nat.beq (Nat.land i 1) 0
    · exact ⟨hl,put_valid r hr _ c h⟩
    · exact ⟨put_valid l hl _ c h,hr⟩

end OMA.R45Chronology

namespace OMA.R45Block
private def unary : Nat → Nat → Nat → Nat × Nat
  | 0, _, acc => (acc, 0)
  | fuel + 1, value, acc =>
    if Nat.beq (Nat.land value 1) 0 then unary fuel (Nat.shiftRight value 1) (acc+1)
    else (acc, Nat.shiftRight value 1)

private def decodeLits : Nat → Nat → Nat → R45Rup.Clause → R45Rup.Clause
  | 0, _, _, c => c
  | fuel + 1, w, prev, c =>
    if Nat.beq w 0 then c else
    let (q, rest) := unary 80 (Nat.shiftRight w 3) 0
    let lit := prev + q*8 + Nat.land w 7
    let mask := Nat.shiftLeft 1 (Nat.shiftRight (lit-1) 1)
    let c' := if Nat.beq (Nat.land lit 1) 1 then (Nat.lor c.1 mask, c.2)
              else (c.1, Nat.lor c.2 mask)
    decodeLits fuel rest lit c'

def unpack (w : Nat) : R45Rup.Clause := decodeLits 64 w 0 (0,0)
end OMA.R45Block

namespace OMA.R45Block

open R45Rup R45Rup.Indexed R45Chronology
open R45 (BTree)

abbrev Satisfies (a : Nat → Bool) (cs : List Clause) := ∀ c ∈ cs, Sat a c

def pick : List Clause → Nat → List Clause
  | [], _ => []
  | c :: cs, mask =>
    if mask == 0 then [] else
    let rest := pick cs (Nat.shiftRight mask 1)
    if Nat.land mask 1 == 1 then c :: rest else rest

theorem pick_sound (a : Nat → Bool) (cs : List Clause) (mask : Nat)
    (h : Satisfies a cs) : Satisfies a (pick cs mask) := by
  induction cs generalizing mask with
  | nil => simp [pick, Satisfies]
  | cons c cs ih =>
    have h' := ih (Nat.shiftRight mask 1) (fun d hd => h d (List.mem_cons_of_mem c hd))
    intro d hd
    simp only [pick] at hd
    split at hd
    · cases hd
    · split at hd
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact h _ List.mem_cons_self
        · exact h' _ hd
      · exact h' _ hd

def loadClauses : List Clause → Nat → Store → Store
  | [], _, t => t
  | c :: cs, i, t => loadClauses cs (i+1) (t.set i c)

theorem loadClauses_sound (a : Nat → Bool) :
    ∀ (cs : List Clause) (i : Nat) (t : Store), Satisfies a cs →
      Valid a t → Valid a (loadClauses cs i t)
  | [], _, _, _, ht => ht
  | c :: cs, i, t, h, ht => loadClauses_sound a cs (i+1) (t.set i c)
        (fun d hd => h d (List.mem_cons_of_mem c hd))
        (put_valid t ht i c (h c List.mem_cons_self))

def indexRows : List Clause → Nat → Data → Data
  | [], _, d => d
  | c :: cs, i, d => indexRows cs (i+1) (d.put i (0,0) c)

def testPrior (d : Data) (live : Nat) (t : Store) (c : Clause) : Bool :=
  Indexed.check {d.view with live := live} (some ∘ t.get) 320 c

theorem testPrior_sound (a : Nat → Bool) (d : Data) (live : Nat) (t : Store) (c : Clause)
    (ht : Valid a t) (h : testPrior d live t c = true) : Sat a c := by
  apply Indexed.check_sound _ _ _ _ a _ h
  intro i e hi
  cases hi
  exact get_valid t ht i

end OMA.R45Block

namespace OMA.R45Rup.Short

def orient (l r : Clause) (pivot : Nat) : Clause :=
  if Nat.beq (Nat.land pivot (pivot - 1)) 0 then
    (Nat.lor (Nat.xor l.1 pivot) r.1, Nat.lor l.2 (Nat.xor r.2 pivot))
  else l

theorem orient_sound {a : Nat → Bool} {l r : Clause} (hl : Sat a l) (hr : Sat a r)
    (pivot : Nat) : Sat a (orient l r pivot) := by
  unfold orient
  split
  next h =>
    by_cases hz : pivot = 0
    · subst pivot
      obtain ⟨w, hw⟩ := hl
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · exact ⟨w, Or.inl ⟨by simp [hp], ha⟩⟩
      · exact ⟨w, Or.inr ⟨by simp [hn], ha⟩⟩
    · obtain ⟨v, rfl⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz).mp
          (Nat.eq_of_beq_eq_true h)
      cases hv : a v with
      | false =>
        obtain ⟨w, hw⟩ := hl
        rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
        · have hne : v ≠ w := by rintro rfl; simp_all
          exact ⟨w, Or.inl ⟨by simp [hp, hne], ha⟩⟩
        · exact ⟨w, Or.inr ⟨by simp [hn], ha⟩⟩
      | true =>
        obtain ⟨w, hw⟩ := hr
        rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
        · exact ⟨w, Or.inl ⟨by simp [hp], ha⟩⟩
        · have hne : v ≠ w := by rintro rfl; simp_all
          exact ⟨w, Or.inr ⟨by simp [hn, hne], ha⟩⟩
  next => exact hl

def merge (l r : Clause) : Clause :=
  let pivot := Nat.land l.1 r.2
  if Nat.beq pivot 0 then orient r l (Nat.land r.1 l.2) else orient l r pivot

theorem merge_sound {a : Nat → Bool} {l r : Clause} (hl : Sat a l) (hr : Sat a r) :
    Sat a (merge l r) := by
  dsimp only [merge]
  split
  · exact orient_sound hr hl _
  · exact orient_sound hl hr _

def foldRefs (get : Nat → Clause) (bits mask : Nat) : Nat → Nat → Clause → Clause
  | 0, _, c => c
  | fuel + 1, word, c =>
    if Nat.beq word 0 then c else
      foldRefs get bits mask fuel (Nat.shiftRight word bits)
        (merge c (get (Nat.land word mask - 1)))

theorem foldRefs_sound {a : Nat → Bool} (get : Nat → Clause) (hall : ∀ i, Sat a (get i))
    (bits mask : Nat) : ∀ fuel word c, Sat a c → Sat a (foldRefs get bits mask fuel word c)
  | 0, _, _, hc => hc
  | fuel + 1, word, c, hc => by
    simp only [foldRefs]
    split
    · exact hc
    · exact foldRefs_sound get hall bits mask fuel _ _ (merge_sound hc (hall _))

def fromRefs (get : Nat → Clause) (bits mask fuel word : Nat) : Clause :=
  foldRefs get bits mask fuel (Nat.shiftRight word bits) (get (Nat.land word mask - 1))

theorem fromRefs_sound {a : Nat → Bool} (get : Nat → Clause) (hall : ∀ i, Sat a (get i))
    (bits mask fuel word : Nat) : Sat a (fromRefs get bits mask fuel word) :=
  foldRefs_sound get hall bits mask fuel _ _ (hall _)

end OMA.R45Rup.Short

namespace OMA.R45Block

open R45Rup R45Rup.Indexed R45Chronology
open R45 (BTree)

def direct (bits : Nat) (t : Store) (w : Nat) (c : Clause) : Bool :=
  Short.fromRefs t.get bits ((Nat.shiftLeft 1 bits) - 1) 12 w == c

private theorem direct_sound (a : Nat → Bool) (bits : Nat) (t : Store) (word : Nat) (c : Clause)
    (ht : Valid a t) (hw : direct bits t word c = true) : Sat a c := by
  have heq := beq_iff_eq.mp hw
  exact heq ▸ Short.fromRefs_sound t.get (get_valid t ht) bits _ 12 word

def mixedRows (d : Data) (bits : Nat) : List Clause → Nat → Store → Nat → List Nat → Bool
  | [], _, _, _, hints => hints.isEmpty
  | c :: cs, i, t, tags, hints =>
    let tail := Nat.shiftRight tags 1
    if Nat.land tags 1 == 0 then
      if testPrior d ((Nat.shiftLeft 1 i) - 1) t c
      then mixedRows d bits cs (i+1) (t.set i c) tail hints
      else false
    else
      match hints with
      | [] => false
      | w :: more =>
        if direct bits t w c then mixedRows d bits cs (i+1) (t.set i c) tail more
        else false

theorem mixedRows_sound (a : Nat → Bool) (d : Data) (bits : Nat) :
    ∀ (cs : List Clause) (i : Nat) (t : Store) (tags : Nat) (hints : List Nat), Valid a t →
      mixedRows d bits cs i t tags hints = true → Satisfies a cs := by
  intro cs
  induction cs with
  | nil => intro i t tags hints ht hc; simp [Satisfies]
  | cons c cs ih =>
    intro i t tags hints ht h
    simp only [mixedRows] at h
    have extend (hc : Sat a c) (tags' : Nat) (hints' : List Nat)
        (hs : mixedRows d bits cs (i+1) (t.set i c) tags' hints' = true) :
        Satisfies a (c :: cs) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hc
      · exact ih (i+1) (t.set i c) tags' hints' (put_valid t ht i c hc) hs e he
    split at h
    · split at h
      next hp => exact extend (testPrior_sound a d _ t c ht hp) _ _ h
      next => cases h
    · split at h
      next => cases h
      next w more =>
        split at h
        next hr => exact extend (direct_sound a bits t w c ht hr) _ _ h
        next => cases h

def mixedBlock (depth : Nat) (cs out : List Clause) (tags : Nat) (hints : List Nat) : Bool :=
  let d := indexRows (cs ++ out) 0 (Data.empty 9 depth)
  let t := loadClauses cs 0 (BTree.mkD defaultClause depth)
  mixedRows d depth out cs.length t tags hints

theorem extendExport (a : Nat → Bool) (depth mask exported : Nat)
    (history learned : List Clause) (tags : Nat) (hints : List Nat)
    (h : Satisfies a history) (hc : mixedBlock depth (pick history mask) learned tags hints = true) :
    Satisfies a (pick learned exported ++ history) := by
  have hs := pick_sound a history mask h
  have out := mixedRows_sound a _ depth learned _ _ tags hints
    (loadClauses_sound a _ 0 _ hs (all_default a depth)) hc
  intro c hm
  rcases List.mem_append.mp hm with hp | hp
  · exact pick_sound a learned exported out c hp
  · exact h c hp

end OMA.R45Block


namespace RamseyCubeCopy
open OMA.R45Block OMA.R45Rup

private def history0 := baseF ++ cube4

private abbrev SeedValid (a : Nat → Bool) := Satisfies a history0

private theorem good0 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history0 := hs

private def words0 : List Nat := [
0x64014cf, 0x1081aa15, 0xe94d2807, 0x109aa105, 0x1528001a5003, 0x214a49003, 0xa644c807, 0x420404207, 0x20808020f, 0x9401d2f, 0x24a42903, 0x12c800099001,
0x941d287, 0x12c899001, 0x21680014d001, 0x1d010ba01, 0xec899005, 0xe94000d2807, 0x16808ad01, 0x21694d001, 0x64dd905, 0x15011aa05, 0x148092903, 0x208082087,
0xb540006a807, 0x809a505, 0x214800249003, 0x640dd95, 0x21021005, 0xa640004c807, 0x268142d1, 0x2027, 0x2a100210005, 0x10100ba1, 0x12c80990001, 0x54016af,
0xc800a591, 0x10101aa5, 0x1081aa105, 0x12812a53, 0x2a1000021005, 0xb546a8007, 0xc8a5901, 0xec8990005, 0xa6404c8007, 0x268142d01, 0x12812a503, 0xec80990005,
0x1d0ba020001, 0x40400427, 0x5416a87, 0x6414c87, 0x640014cf, 0x128012a53, 0x8080ad1, 0x546a807, 0x8081293, 0x20820808007, 0x54016a87, 0x21694d0001,
0xec800099005, 0x94001d2f, 0xc80a591, 0xe94d28007, 0x8081a55, 0x26942d01, 0x248242903, 0x1292a503, 0x1095d4000006, 0xaea95a1000005, 0x765544a800005, 0x9541e1b80002,
0xe85d05a80002, 0x4007d05a8080002, 0x268000082, 0x200000000006a82, 0x400000000000c82, 0x1503056a03, 0x26800082, 0x1043078082, 0x104016a0b, 0x5410eea0aaaccab, 0x8a0001d5043c24, 0x25c940390a8002,
0x26000b50416a2a, 0x5410eea0cacca9a, 0x2b928020da, 0x5c10aea0cacca9a, 0x57c194df006, 0x20d5201aee8002, 0x12432807, 0x2e60202022d46ab, 0x54040404780b, 0x2a080608002, 0x1556aa4935a8d1c1e1a, 0x9672c31e0802,
0x1b682d4081, 0x5416e66, 0x2d0, 0x809, 0xa8d501a3a, 0x1535fc60, 0x12800fd2f, 0x26000000000d04, 0x4001001230697401e0aa, 0x107823d41a0aa, 0x5c075995, 0x201280002cba1d28ee481,
0x4c000000781, 0x26000000581, 0x800000001c084081, 0x295000ea53, 0x955e1b82, 0xc852bf48521, 0x80f25406ba0952, 0x11212a286c5002, 0x20001744aaa, 0x3a1a4ca858100, 0x15087e35421, 0x647d006,
0x11c0d5995, 0x86f590ab25, 0x24824293, 0x129a5003, 0x151aa020005, 0x216814d0001, 0x94d2807, 0x24a49003, 0x644c807, 0x40404207, 0xe940d28007, 0x12c8990001,
0xc80a5901, 0x808020f, 0x214a490003, 0x64014c87, 0x6400dd95, 0xa644c8007, 0xc899001, 0x248024293, 0x14929010003, 0x1010ba01, 0xc899005, 0x15281a50003,
0x9401d287, 0x808ad01, 0x21482490003, 0x2694d001, 0x42042040007, 0xb5406a8007, 0x129a5010005, 0x1011aa05, 0x640dd905, 0x8092903, 0x8082087, 0x168ad010001,
0x1529a50003, 0x2680142d1, 0x540016af, 0x2a10210005, 0x10801aa15, 0xc80a, 0x77c056a83, 0x21854b082e82, 0xf9e304aa38402acaae, 0x3e0fc00035d0, 0x7c06521551c29d00acaae, 0x1340a90a961002,
0x86eb608433f1e8c21, 0x1040d0a961002, 0x206854b0a400e, 0x2764975fc597585, 0x80e, 0x4ec292ebf8a485, 0x25b75fce7704e, 0x640166e, 0xcc800a534, 0x100aebb73c25bbc72e, 0x103dd76e78561704e, 0x944cc9e1002,
0x4365554b0809590, 0x207bac2a58561704e, 0x10d75854b08104e, 0x40024000007945681, 0x80575c9b9e1f6a7c4e, 0x8000000d03dd732a5856107e, 0x10d75854b0804e, 0x26000000000000d0, 0x940076e, 0x12540af206, 0x1d2876e102, 0x15033c02d5400,
0x2607ca42a5856e04e, 0x103e52152c2b3791aaa1a, 0x103e52152c2b9907e, 0x9542a0501d9f2a, 0x20000002c7be905ab606, 0xa42a9d7f6ad972b2a3a, 0x14940be482, 0x290aa75fdab600e, 0x1485457f6fbc8baaa1a, 0x170416a0b, 0x21a0854b0804e, 0x100000782519ed6ba,
0x200000f04a30b6a9a, 0x4a0096f6a9a, 0x81a152c23073ffa9a, 0x80000000012d4494040eb, 0x8000008000396ad69404269a, 0x10342a58460e356a9a, 0x12800e2a, 0x206854b082460a9a, 0x206854b082460ba, 0x400240001f32b25c8c04a9a, 0x9401d45a9a, 0x206854b08241ba,
0x9, 0x3a1843d46b, 0x152c23196b256ab, 0x2577941be1d, 0x42a5843d640ab, 0x92a036de491, 0xa96118b79bb6ab, 0x42a58407363ab, 0x9402c5ab, 0x854528120f, 0x206854b0805ab, 0x492800001944c81,
0x206854b0807b, 0x430a96100850, 0x104d0a961002, 0x1d29ae102, 0x206854b092482, 0x102a42a584b687, 0x10d9bafe3db4551bd, 0x40d0a9610082, 0x40a90a961002, 0x8000000f43b2a0bf80c9a30, 0x40d0a961002, 0x27610aa82fe13befa30,
0x86c2aa3841f414d, 0xac2aa3841f414d, 0x2000000000e665643080d20d, 0x15854b0839d821, 0x4332b21841d6412f, 0x15854c9083e821, 0x15854b083e821, 0x26bd552c2bbd758630, 0x15855470839a1, 0x4b2026452f, 0x15854b0839a1, 0xaca2836d62b,
0x15854b08387, 0x92a5841f5a62, 0x92a5841e552a0b, 0x1d2830c86, 0x42a5841e546b, 0x1d504ee283, 0x1d24b0bd, 0x130fde96d592d, 0x1000000214e96ad3bd, 0x249aefce9973ba3, 0x10000a08006, 0x2195470402ae,
0x29b3d5603d55595, 0x254854b0a7400, 0x403404e929610be8aaab3ba610, 0x854b081aca81, 0x854b083ca81, 0x52154e95a687, 0x42a29567b84, 0x42a9d2920d82, 0x12805940, 0x80fad65843375093270, 0x42a584b3b87, 0x407e521b00fdd7b30,
0x407e521577981fba130, 0x42a584b1d855, 0x101f94ac7ae15d41dd9bd0, 0x42a584b687, 0x10ed41ba52501, 0xa95667775e5d2905b90, 0x2a553b5ddd79749dea86499390, 0x97413d4, 0x5215351ebfa4ef5432dd95, 0x80fca42a9d7f4eea8555a7, 0x833bbafe94925597, 0x854b083836,
0x400016a4eefacb84d82, 0x854b08387, 0x2f6a584f0d615, 0x2f6a584f1a15, 0x42a584f15215, 0x42a584f1a15, 0x854b081615, 0x42a584d1e5, 0x854b080d25, 0x1bf0054efa5551bd, 0xb854b0940e5, 0x1b04f08664f0b554100,
0xb854b08165, 0x854b08165, 0x1000000000b023f7c9e3b4ad, 0x865d214d, 0x4000000002c08fc7cbee9daecad, 0x940000000001ca06cad, 0x10003dab1c0172084, 0x16a854b08ae05, 0x2b3ebf92abf5d3b52ad, 0xa854b09605, 0x15b80c9081, 0xb842419081,
0x4eb6184fc154a5a0b, 0x20000000001cda1696d, 0x83854b08b204, 0x150a92611400, 0x8349403929426, 0x150a9261002, 0x150a961002, 0x14852b1d213, 0x854b09206, 0x2e73ea9fa76495dd54ab, 0x4a90a961002, 0x10000000602600022aa40,
0x8549309c07, 0x742e85b9ceb2a10bae5a13b54d, 0x10125ce3984bb6bf5d3b54d, 0x26d3815dd6ab, 0x1f25214ab, 0x2e73ea9f9fe495dd54ab, 0x10a9261002, 0x10a961002, 0x153c12801, 0xe940, 0x20000f1a89283040, 0x1000001000078d4cfe32808c0,
0x80000000034c6a3af84d940, 0xa8ea10140, 0xaa9611808c0, 0x12557774a78f290aad, 0x208209e303, 0xfaaa74b72d1c6ab1, 0x1b3aaee86640f85c61f, 0x7d553aa108228c0, 0x1f56e94f1a8426a6, 0xaa961018c0, 0xa961018c0, 0xa9610140,
0x235a8ab2a7927954d, 0x47a04f450010, 0xe85d264003e, 0x1044aa800752, 0x255055406b20952, 0x464a84c0809550, 0x20e4155d3029934d52, 0x3eaa9d50840cf23, 0x3eaa9d50840ce7, 0x233aae85a530aafec352, 0x1d095ce283, 0x20000a90aaeeac942a334d52,
0x13545081ad1, 0xaa9610082, 0x5642571e15d934, 0x290aaeeea8477841754, 0x21baaeee9410542ba4d, 0x7557320b61, 0x4955ddd2814a55, 0xaa961002, 0x525590728eb25576, 0x14fbacaeea84273c754, 0x7dd457040e5371, 0x257d51a7784292b,
0x14fbacaeebf814a74, 0x14a9610181, 0x54b080cb4, 0x104305e083, 0x54b080d4, 0x100005974308a682, 0x1590ea82e17e83, 0xa961002, 0x2000800058108001, 0x2eeea1248426b, 0x8b34a68e45000, 0x1000008080001,
0x2faa1248424ab, 0x5323ac01f2104, 0xbec126, 0x100003343ae4481, 0x17007040b2084, 0x57c0194df006, 0x149290247, 0x25240126, 0x4c000380001, 0xa80854df006, 0x8b00e8a00f3a6, 0x565540dd07,
0x14943c1b8004, 0xc8b9901005, 0x100000080001, 0xf94dd90003, 0x124126, 0x2694d0800c0, 0x32094077281, 0x80000000e3414928001, 0xffc807f0, 0x7757e14c6f0, 0x7490fd49e12b, 0x1d704810,
0xdf861485, 0x106c3db, 0x11a0ba087c1002, 0x22dc04aa8050, 0xe83c807, 0x747252487, 0x10815152a281f0, 0x4004aa8050, 0x1506dae2, 0xaa41e9481, 0x41376400bd4, 0x5ea042d41002,
0x19500b2a03e2, 0x10665402e85, 0x32b384d35e2, 0x27703c62, 0x125417206, 0x2680a7202, 0xa55f3b601, 0x20000000000782, 0x155a8f67601, 0x1035a8f67601, 0x1000000007ac2b4a9f874325faccf, 0x83547b3b3d81,
0xd8420709a9d7, 0x106a9bddd75329d7, 0x20a9537bbaea6457, 0x15e82c2681, 0x4152a0bdefdc81, 0x3a56a541da6461b3, 0x1d285556bdea64593, 0x106a8f676081, 0x106a8f67601, 0x4f04a0165d4, 0x2000000000c04948001, 0x15854df024940,
0x800000003c04d28001, 0x4ab20940e404, 0x2b1d676c557324177, 0x4a0b20940e404, 0x263cce001ed4, 0x54caa1a86d905b75d, 0x94ec273947004, 0x674ba000bfed, 0x4b59bb0995470c09b75d, 0x255684caa1a86d905b75d, 0x4caa386d9d242ba2, 0x27d280058250,
0x1097412dbea52ba70806, 0x212e825b733ea5776c27a815955, 0x5ef5d76a806, 0x4ba9552db99c55d3eaece8c757d55, 0x4aa2aee9d403597, 0x3e0ba0400f450, 0xb99c2a15d3eaece9215d77, 0x11a0bad508001, 0x2ef377be32ea92a12d6566404, 0x1243dea9a12d766404, 0x16e941d5d6a84b5959913aba2, 0x3eba0400f450,
0x41525d9dbc77, 0xac7dd120aa8e0, 0x834bb3b782, 0x13e84bb9afee81, 0x4e0086654777, 0x834bb3b4d810, 0x106976761810, 0x10697676030, 0x57f21d950ce76abbaa4cf, 0xaaae44, 0x10000000015af50c0ae5, 0x57f21d950f6cecba6cf,
0x13c7ba6a4af57f, 0x2752faaceb8e955338c0, 0x400000001e524de55aa12c333a06, 0x9f4a03f40ba2, 0x40000000b7de941937247866404, 0x8320a642481e404, 0x40000000b297412aa9b922d756641540, 0x20800022, 0x400000000000b02, 0xe80000050, 0x324, 0x540006c,
0x2a2, 0x2080000022, 0x20e, 0xe8000050, 0x24c, 0x20000000000582, 0x11400001a4, 0xe800050, 0x10000000000160, 0x80000005e, 0x1000000000000b06, 0x124000126,
0x260000000000682, 0x40000000000584, 0x16c, 0x2680000140, 0x6400004e, 0x10000000005c, 0x208000022, 0x26800140]

private def out0 := words0.map unpack

private def export0 : Nat := 0xffffffcfe868a481bf080ffff7f7ffff7a882547e800398892c6a000080111e68200048903040a40d889b027fffffffffffff7f7ffddefffffffffffff125e1b

private def history1 := pick out0 export0 ++ history0

private def mask0 : Nat := 0x300000000000000000000000000000000000bd00bffbadafa007bd6e202ea1953006a007a1f1a10001972000a000a1977000100531f3ab07a52eb02e300007f8e00100000000000055b4410940050373c984308c011006779043084007200636108162910600ebe60400000390012000003081048000000020000000840f8024176d05daf6e09609cb714b9ef820404b414a92a0060000054a9aa00300c347ebdefef06feb7f7fb3a5ff802fa7cff7feb3ef000f7ff3aabfc7000c90645f7bef0400000000001801852008000ef98408f00020008b98209f000000000000000de1000401f004445e1712201f1147c00400000000007c57080451398207f150c0458798207f00000000000000c01200a0408a0f0052100100c0bf630fed7a9cb6e546147f4f8fa0f5feedfefff76ffee4f878d70f15ff

private def hints0 : List Nat := [
0x19b15c, 0x19b16a, 0x19b1e7, 0x19b1b1, 0x19b1f7, 0x19b1ec, 0x19b1e6, 0x19b28b, 0x19b26f, 0x19b15e, 0x19b1ad, 0x19b1f5,
0x19b1a6, 0x19b1e9, 0x19b1f6, 0x19b287, 0x19b1ed, 0x19b1f4, 0x19b282, 0x19b1ea, 0x19b1b0, 0x19b289, 0x19b283, 0x19b280,
0x19b1f2, 0xcd99aa85, 0x19b1f8, 0x19b169, 0xcd99a9ee, 0x19b1f3, 0x19b162, 0xcd99aaa9, 0x19aa2d, 0xcd99aa74, 0x19aa24, 0x19b15b,
0x19a984, 0xcd99aa78, 0x19a9db, 0x19b164, 0x19b1fa, 0x19aa04, 0x19b1a7, 0x19aa0f, 0x19aa21, 0x19a9d4, 0x19a9d6, 0x19aa2b,
0x19aa9a, 0xcd99aa79, 0x19b1a3, 0x19b1a4, 0x19a980, 0x19a989, 0xcd99aa70, 0xcd99a9e5, 0xcd99aa71, 0x19aa94, 0x19a9cc, 0x19aa0b,
0x19b1f9, 0x19a982, 0x19b15f, 0x19aa07, 0xcd99aa73, 0x19b1a9, 0x19a9d7, 0x19b1ab, 0x1582ac53245, 0x48a925240a5, 0x48c911238a4, 0x2604ba41,
0x24c492a1, 0x1422816bb7f, 0x5f03f065b56, 0x2f8046bedab002, 0x2f804abf9ab004, 0x1602ba88, 0x5f03985a356, 0x2f81c62c4872a6, 0xe21d03a976, 0x7c4f80e1, 0x2584bc97242, 0x37c6f1f0,
0x54dc4008, 0x19ab3f6801cc0435c, 0x15c29b8c, 0x33566c834f5918, 0x25a4c098a43, 0x66a1cc3ab39, 0xe21d03aa1b, 0xcd54f0941668d53a90f, 0x4388eb67, 0x1cc409bb, 0x5c09b5a, 0x159806,
0x332658b3568932, 0xd713a809, 0x2c0f13c, 0x20847b74, 0x1742e9, 0x161ae65842b859200, 0x16911a1922b859292, 0xce1a9067, 0x15eac55b870cd604f, 0x15eabf, 0x15aab6, 0x5e0bc8cb2f3,
0x23c44b6c, 0x9c1499e, 0x68929052, 0x19a9082148a5138d1, 0x8490c128, 0x5a4314630fb15c2bc71234, 0x8790e902, 0x9452b84d, 0x66a1a82fb3d, 0xd499c06e, 0x95d2b069, 0x19b166,
0xcd99a9eb, 0x19aa9e, 0x19aa27, 0x19ab39, 0x19ab3c, 0x19ab3d, 0x19ab3e, 0x19aa22, 0x19aa0a, 0x19a9d2, 0x19ab3f, 0x19aa0e,
0x19a9ce, 0x19a98c, 0x19aa06, 0x19ab44, 0x19a98b, 0x19aa97, 0x19ab46, 0x19ab47, 0x19aa28, 0x19a9cf, 0x19ab49, 0x19aa29,
0x19ab4a, 0x19aa9f, 0x19aa1f, 0x19aa98, 0x19ab4c, 0x19a9d9, 0x19ab4d, 0x19ab4e, 0x19aa96, 0x19aa0d, 0x19a987, 0x19a97e,
0x19aa10, 0x19a98e, 0x1d8449bf, 0x3851c4dd9b0117, 0x19a3385d8b522e8c1008b6, 0xcd19c2dc5b230, 0x3db7b8d81028f9, 0x88d10126, 0xf31dc926, 0x3961341719b3801643bbb6, 0x1568046acb7412ade, 0x396724263e2,
0x2ad00803806b5b, 0xd6ddf814, 0xd89dd117, 0x7d42f05b3c0, 0x58abd8c92f7, 0x188b10, 0x2ad00801c02b74, 0xec211cd, 0xf8209ac, 0x5a43e07ba32, 0x4388c3a2a1013ae8, 0x9c149d0,
0x15c29953, 0x58a64c2784a068fb8a0af4, 0x4027b008c15134, 0x5f2f617d3822680a0133c7, 0x1883122e2c4c3bbb7, 0x1201c02b74, 0x81219e00408, 0x320678140080535e, 0x102602023, 0x17c39a, 0x81ee64041832f01f43bbb2, 0x103cbfa625680bd5ab71,
0x103e04bd88090349a02a, 0x207bd56e80200a35e, 0xabd62ab5748ac15b99d, 0x2078b070ad81bb117, 0xd81bb117, 0xf4209ac, 0x1221f4483e42f612408941, 0x81edd12d002, 0x1841e, 0x668cd84f, 0x4409144, 0x392b2,
0x40f15e2c087201, 0x3bf67021c2f276, 0x41d1f282102917, 0x39a7402041e, 0x1782c6e2f1dbd040, 0x6e2f1c14c1e, 0x81e00802417, 0x103c638107b8f50c7878, 0x1d310eedddb060, 0x81e0040a138, 0x1db9df0ae954b6062, 0x19033c5a8b711daf3e7,
0x50d2e83911452cbd811, 0x80bf645841c93359, 0xe822942, 0xc4d83956, 0x1ce3d56ba35, 0x1f4391b6, 0x6d8da888, 0xb214cad307, 0x8b03ac7ac1d, 0x1d830879a08, 0x95527045, 0x4d4a102e,
0xe8224471df, 0xf414204f, 0x40f22a2c08a1ff, 0x81e80cff8af, 0xd81e00ba, 0x92c3e07ca09, 0x2079151607f4fd8ba, 0x660cd848, 0x3d47aae6408338, 0x15102f36c24044175, 0x15c29a7e, 0x1182a3872b95f2c0,
0x7061c03c, 0x5a4b057328d, 0x81e6da3707c116cb4bab2e, 0x48895a95, 0x16a2d6, 0x36d2d045970, 0x3d477a3a, 0x103c040037321602a157, 0x15eba3580f28c886d, 0x3f482394, 0xec9e3129, 0x81eda13b809,
0x81e02001b9911e1c841178, 0x15daba, 0x1c7bd6, 0x36c6c21c, 0x3b0754ee843, 0x1e43d223, 0xd4de2919, 0x1694b6, 0xf4d0609f, 0x2b4b9, 0x81edc8fd8b4, 0x6e0dc848,
0x195a15, 0x2078057321983616c, 0xbc2904406a72c9c851, 0x81e048080057325b0b406a, 0x16c349a2, 0x81ead002b9956a0a81393b, 0x84d0b927, 0x103c858b023646863a34, 0x1f843bb7, 0x1f846281, 0x81e015cca815182043f990, 0xb48864d2,
0x20780100e1381d93b, 0x1021cc3f1ba, 0xdd9e00bd, 0x5a449c94232, 0x9a93481f, 0x38e718e2039, 0x20780101016437954, 0x283f4, 0x13020364, 0x144259b2, 0x103d7cafa, 0x81e214418846f262162ac4,
0x81ed58024e80105aca1022, 0x40f1622f4601fc, 0x65ecc147b31, 0x81e2d072cc0, 0x650a399532b, 0x7f4fe0fa, 0x8550a109, 0x5a42f86a231, 0x3ca22cd81dd07e, 0x6280f979, 0x40f190e0463a3c, 0x1e142c4308fa39,
0x98e7f884120f293a85b, 0x560b6784ef084, 0x9d4c8501, 0x34067a17, 0x42e84d0a8a9, 0x13148b1103f6b5d1b8fa, 0x2e45c1ff, 0x46084efa37083, 0x3e0780d149, 0x103c0100970e54d82303, 0x81e020a30220429ee5e880, 0x40f19032c8e23c,
0x19591e6528ddde8fa, 0xef51d8fa, 0x2078b1, 0x207b14, 0x2078dc, 0x207809, 0x2078ae, 0x207807, 0x2078dd, 0x207803, 0x2078c7, 0x207802,
0x207af9, 0x2078de, 0x2078b0, 0x207af4, 0x207aae, 0x207b2d, 0x2078ca, 0x207afa, 0x207aff, 0x207801, 0x2078e0, 0x2078c6,
0x207adb, 0x2078c8, 0x2078b4]

private def tags0 : Nat := 0xffffffb9608ab78dbe050fbfffdffffff6880143e010110096c68a204909e3c6820004eb295cba50f899bafdffffffffffffffffe7fdffffffffffffffffffff

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid0 : mixedBlock 11 (pick history0 mask0) out0 tags0 hints0 = true := by decide +kernel

private theorem good1 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history1 :=
  extendExport a 11 mask0 export0 history0 out0 tags0 hints0 (good0 a hs) valid0

private def words1 : List Nat := [
0x40000000b2, 0x640004e, 0x10000000000b2, 0x1140001a4, 0x22e, 0x40000000000b6, 0x40000005c, 0x80000000b4, 0x2d0, 0x268000140, 0x5400006c, 0x290,
0x54000006c, 0x114001a4, 0x20000000b0, 0x8000000000b0, 0x800000000000b04, 0x80000000000586, 0x20000000000b4, 0x1240000126, 0x200000000000b00, 0x4000000000001600, 0x322, 0x64000004e,
0x100000000b6, 0x20000000005e, 0x12400126, 0x40000000160, 0x26000b50416a4, 0x2b928020f, 0x5c10aea0caccab, 0x1556aa4935a8d1c1e3, 0xa8d501a5, 0x4001001230697401e0c, 0x107823d41a0c, 0x20001744ac,
0xc82, 0x100000782519ed6d, 0x12800e4, 0x21a8d516ad0006, 0x6caaa6edfacbeb9c80aa4aa11540, 0xafc3aea6ceeef42f, 0xaf57a7d3ee9742f, 0x5d6e3913e58c0, 0x1d1a90c923c333a06, 0x2e2caa07ea806, 0x206664999900001, 0x23e85d92aaf967641a086,
0xee98cc7a7d4d9d97450f, 0xef8cc7a7d4d9d97450f, 0x179597b54ecaabb4b6abba376f, 0x834bb3b287, 0x67cf2ff250a561f, 0x27072ccbbae8365f, 0x131ccbb85d4f721f, 0x2bf37cf3a046e5, 0x520a6a97d53b042f, 0x1069767601, 0x800000003c973a4b6fbba53fecf, 0x800000003c973a95fedf774a759bf,
0x4048000000e49ad4aff6eb3bb3a75cf, 0x24940000000001606cad, 0x8090000001c932bdd2eb3bb3a75cf, 0x4a033607cad, 0x1041e09c0, 0xa494ad740, 0x200000000f2ce9ad2b6f6fbba5db59bf, 0x800000003c3730abe5dedf774a759bf, 0x124285373bb00, 0xbd955e001, 0x2000000000129000, 0x742eea816e15,
0x2480a000000580001, 0x4a00e940a92a805, 0x3e001764b52805, 0x80ac89900f202, 0x745007e1fa9002, 0x74571600f3a006, 0x40004323267d200, 0xc800121901d40, 0xa8540948016100, 0xc8c000755005, 0x560005747d5005, 0x3bae92523,
0x3601c2951, 0x1056a070, 0x1014961c9cc, 0x15001c2a53, 0x80e55242970, 0x405a9c6f6970, 0x9fb2a4cc, 0x2b01c2951, 0x3b2a4cc, 0x2484d2ee3abdd412e9c, 0x15bbb96e4155164552d, 0x490cf9e520ca85,
0x2484dfa0abdd412e9c, 0x56eea7ef72bb5164552d, 0x1b1c02a2c83, 0x400006be3909f864eed7d3b22afbd, 0x193f80352d, 0xbc48f2a4cc, 0x80002d7a97b55aa84b6bd29c, 0x329072d51664293, 0x12d929287, 0x5e0f955dacc, 0x173001d251, 0x4578725c29530,
0xbc1f2a4cc, 0x41f2a4cc, 0xab804095466ac, 0x101b2a4cc, 0xbcaa03554552d, 0x96c92421554552d, 0x1b1c2a2c83, 0x4328160850, 0x3e5524006ad6, 0x403524006add0, 0x8f2a4cc, 0x2000000000b3692377d551652a53,
0x32a4cc, 0x404800002c8c16554293, 0x20135b2a4bb9c, 0x1080ea53, 0x40696a4cc, 0x2a6f68aaa17bd, 0x4500bea4b9c, 0x4013ea4b9c, 0x173c9997b52de, 0x6c50551542e1e9c, 0x800ea4cc, 0x404800068081e5542a53,
0xf80242a53, 0x2b38003f0, 0x40ea4b9c, 0x190b92d, 0x16aac024c83, 0xdde964c83, 0x9bd77e0f327b9c, 0x2a4b9c, 0x2a4cc, 0x21c1f6ee1bb9c, 0x400b6ee1bb9c, 0x40753b4bae,
0x401eee1bcc, 0xbd601e957, 0x4f2d0a1dd1c729c, 0x10e0fb7531ff9c, 0x3629a0b32a6369c, 0x6f4538763fbd, 0x4020b6ee4b9c, 0x96c7841d5451bd, 0x400b6ee4b9c, 0x1901c2d1, 0x1b713360b6ebb251, 0x25b706f327a6dcd30,
0x400b6ee4cc, 0xdf800614d, 0x401eee4b9c, 0x17570bb6148eea52dc, 0x2575375fcc5075d4a51, 0x401eee4cc, 0x5ee03933a957, 0x253d78dd26cea5, 0x10026425c9405c, 0x1f000ba0d5e682, 0x10003d75065746682, 0x800d55df06742c52,
0x4000f5d54155d7d495644, 0x118005d3e5e682, 0x25f03207b573b0fbd, 0x21c1f7a4b9c, 0x4605ab45bd, 0x20000000000e9401d1cea5, 0x10de6aeacac8e77bd, 0x43813a4b9c, 0x5c60f870c31bd, 0x2d7b0aae4726cef0, 0xb83f0fbb6fb9c, 0x401fa4b9c,
0x5a7043937a4cc, 0x25971bc393765cc, 0x11dbc92ba385256fcc, 0x437a6ecd34a51, 0x5a1c3937a4cc, 0x8003ebc833a335644, 0x5a1c1f7a4cc, 0x5490d565e4e85, 0x21c1f7a4cc, 0x4393ae6d4255684930, 0x43813a4cc, 0xb5de5fb05bb6e9cc,
0xb5de5f0fbb6e9cc, 0x476012b4b7a6ac, 0xb400b7a4cc, 0x400b7a4cc, 0x100000000078dc92529685, 0x401fa4cc, 0x80e40f7a4cc, 0x25f78dc13670fbd, 0x15cc9c76e1f76761f0, 0x7c5b8c50c31bd, 0xf857718a1850, 0x97de3bf07bb6fcc,
0x573653bb8c54aa83, 0x21bc60fbd5fcc, 0x40000d46ac80003, 0x55263c00c15006, 0x85e8ae503640c, 0x105520a340c15006, 0x775a0a0255085dd6af3ae10a42cc, 0x81c04aaf66b66aeb579d75d0c842cc, 0x43020fbd5fcc, 0x4aa396c6a6dcf0, 0x400580003d6f3e557b0bb777d7c, 0x86041f7a4cc,
0x4568ec1fa4cc, 0x96c0b3a5929c, 0x4000864b50a81610, 0xb5a063c00d5a00, 0x54000a4a8f400, 0x154e8424480001, 0xaa742002a4940d4504, 0x80015d5a555647a05590, 0xdb8e52aaaabafa015590, 0xaede6e7ed5555462450b9c, 0x3a5396c372a6eca51, 0x564204a42948001,
0x1590800eaa54a016d54, 0x4eb6eb5b575d51bb877a95590, 0x13adbafed5555462450b9c, 0x4b2560b7a4cc, 0x4b241f7a4cc, 0x80c1f7a4cc, 0x20ccc8d60b76761f0, 0x6f576007b61f0, 0x5a38d60b76761f0, 0x5a38e40f7676f0, 0x5a38c1f76761f0, 0x8c1f7a4cc,
0x405d2501bd5fcc, 0x1d285ca0fb759d2c9c, 0x560b7a4cc, 0x41f7a4cc, 0x5638e4fd1cea5, 0x56138c2f9d1cea5, 0xac7183742cc, 0x10000000003cc929e2c2b9c, 0x129409d5fcc, 0xac075125b0, 0x2b9b7383333213783, 0x2bf62821b75352572,
0x20aa40040c15006, 0x2004b94edcab2d15654320aacc, 0x55202a9277453dd95006, 0x46e5d53d9596cb5654320ccc, 0x55416f00c15006, 0x400e4a8c15792d56575641550, 0x75416702c15006, 0x80c09d5fcc, 0x19d29ca0dd7594c9cc, 0xe964beaf69384f73209c, 0xfb80b4252cd, 0x74f5dbeae5f384f73209c,
0xac33a51ccd9c27b5f9b9c, 0x40001ef8674a3919c27b5f9b9c, 0x15854b2404954, 0x4003aa952c92a3d1295590, 0x80d61fa4cc, 0x101813a4cc, 0x11813a4cc, 0x37a5b9a2a86dcc, 0x813a4cc, 0x64758536ca3, 0x665f2bf4aea55416d, 0x6e479252a2c83,
0x472b406c2b9c, 0xcab8024a51, 0x102037a4cc, 0x27aa87500850, 0x4084f0810812, 0x4ab209400e44, 0x191cab669aae6bf0, 0x1017a4cc, 0x27f0fbb6fb9c, 0x95ddce0dbb6fb9c, 0x400ba4cc, 0x1121e957,
0x105bd5fcc, 0x4e7f1363fb9c, 0x1bd5fcc, 0x1340177e0, 0x3a4cc, 0x193a8dbea2adbd, 0x23900c1cc, 0x150e597, 0x5c20f5354a1f0, 0x9dc0f51649f0, 0x4d18055fb9c, 0x2b97486f27664a3,
0x10000020806, 0x5c270c602ab3a1f0, 0x4d18055fcc, 0x809000001eff20c62c9554af0, 0x9a300a4cc, 0x3ae009d9d91, 0x2fabd55d2520aca81, 0x278ec0bb259509c, 0x2300a4cc, 0x941fb2593c, 0x40001e083679787ad6d, 0x40001e09ca10fd99d2c9c,
0x8000000001a49481, 0x9c900a4b9c, 0xdf80614d, 0x100a4b9c, 0x42b5bf3f534b33a5930, 0x100a4cc, 0xca93ba71d401, 0x6dc1ea7aeb50, 0x920edce494a51, 0x195fae876d70ca52cd, 0x7ce00e4b9c, 0xdbd942545d90edd9c,
0x450075dab9c, 0x450075fb9c, 0x8a00e4b9c, 0x10e8c2f0a57bd, 0x100000051e742a9ab3ab50, 0x200e4b9c, 0xcda4e5fb6a9332dd30, 0x11dbc9caf360933295d30, 0x1000000056804, 0x3e70075fcc, 0x7ce00e4cc, 0x8a00e4cc,
0x1000001b323a8d5155564a51, 0x200e4cc, 0x9dcf51649f0, 0x3e00d5fcc, 0x7c01a4cc, 0x2119dc1eb2761f0, 0x80164cc, 0x2133a74054a1f0, 0x24b9c, 0x24cc, 0x259f38c393765cc, 0x67cfe0515549f0,
0xcf9c61c9bb6fcc, 0x1950def8cfd125cc, 0xd96d7361ebb6adcc, 0x158e9243213, 0x15991461ebb6cbcc, 0x19509fc67ee9a49cc, 0xcf9c60fbb6fcc, 0x1953bd636aca9bc3aa32, 0x2e7793ac79a5557, 0xf9c60fbb6fcc, 0x80000000029cdfdc6bbb83b97fcc, 0x1f38c1f63fcc,
0x3a28003f0, 0x32001723cec801, 0x203096c212804, 0x13d5402cd550, 0x3ae0312ea68000e, 0x3a09126aa16cba6766403e, 0xaa5a12242d2000, 0x1f1f54f6805d0, 0x2a190815a1755554368055550, 0x2180a24d57cfd556f7743206cacc, 0x202893550b65d332b3205ace, 0x8000668c21d02,
0x11a000a4a840b52, 0x80a25d7cfd554e5df4eb26e03eaac, 0x191461c9bb6fcc, 0x1b152351981d43, 0x1000012542334d52, 0x40000b19e9d05a46aec, 0x191460fbb6fcc, 0x11460fbb6fcc, 0x1991c171372793c, 0x228c1f63fcc, 0x16f9c0fdb6fcc, 0x27f38c09b6fcc,
0x1f38c09b6fcc, 0xac749677c, 0x4518123fcc, 0x1f2c07b6fcc, 0x45280f26cc, 0xb4252893c2cc, 0x129a947a0ab50, 0x2a24ae51eeb42b2b50, 0x15c8adf0, 0x450163fcc, 0x655da00d8b2df0, 0x325f709a5d0325cc,
0x16f9cd34d6fcc, 0x2df3824d6fcc, 0x5be701056fcc, 0x32b9395c6d02b2b21f0, 0x5dc2f37a5796da895d957, 0x5be70056fcc, 0x3e70056fcc, 0x7ce000fcc, 0xb4250d0325cc, 0x450056fcc, 0x8a000fcc, 0x424ce8304eca3,
0x1d2c80dd45bf59995, 0x9670163fcc, 0x12ce000fcc, 0x37ae07a9a7e9f0, 0x4ee51afd29121f0, 0x84fbfea15dd0c77550, 0x5a13ac7177a1790, 0x27728da29d84b66ccc, 0x85c23b17754b6f5b52, 0x270163fcc, 0x4e000fcc, 0x4a68c09b6fcc,
0x19b91c397a8b3aa197, 0x808c09b6fcc, 0x808483b6fcc, 0x8080bb6fcc, 0x5a329d474b42b21f0, 0x5a32ac74b42b21f0, 0x13a5237081211c, 0x40da29d9e3bccc, 0x11a000ba0843c12, 0x134aa2a81c502, 0x2a50580d41785baa06, 0x40005b21c86642fa68412,
0x40cee3d9e3cbcc, 0x80bb6fcc, 0x15cd94eee35da674a3, 0x12bcd95ae35d82b2a9f0, 0x12b8ca7770abd95955955, 0xb965e96805, 0x94d0056fcc, 0x80ac0b6fcc, 0x10118036fcc, 0x1000002c723297c7082b2b21f0, 0x80824d6fcc, 0x1010056fcc,
0x10056fcc, 0x5a3160597fcc, 0x2000fcc, 0x920005505547a0952, 0x400103c20202784184f082, 0xcacea8081082f406eec, 0x19f39c1a9f65cc, 0x4fe0db1aba5, 0x37a604da8b3aab25, 0x10000000072ab6ef7d49fe8773a3, 0xb40038b6596801, 0x20000d00039dabdbdf54a6b72382,
0x5201e086990801, 0x9320381290010cc, 0x742eaa80b504, 0x19f38aa0a8b765cc, 0x4e105d8fbfa5, 0x8000340004faa094535e94eca3, 0x19f3920a9f65cc, 0x19280ad05543e80d54, 0x419280082aba5ea421015590, 0x546aa8400f0e, 0xce81a1655423d980d0e, 0x19f384a9f65cc,
0x7ede94801, 0x428006ab4bed04, 0x6408992a754d41400acacc, 0x800200080f20c802a754d41400acacc, 0x10b2aaba047a8d0e, 0x8002000836e4100d4caabbae853d6ec2aac, 0x40036555ef655ba76942cc, 0x5a9002d5ed550801, 0x19281a1655421ad80f0e, 0x33e73830765cc, 0x100000009bd379240caa43276ba5, 0x400101e50012ca794b282,
0x554a02b4000754, 0xb4aa00321993571b5d403cccc, 0x1301c2caa85f377206eae, 0x800b29802e554206e4090aac, 0x33e7090765cc, 0x1551b600d541, 0x42ef18519a5cc, 0x2550254fca950007, 0x9540d3f2a956640e5d04, 0x15aa8540d30d4ab321aa525d04, 0x13f4a5c9a5d04, 0xad55754095154ab321aa525d04,
0x197939291765cc, 0x32a0780000acae, 0xa84a95080f400, 0x259016e1764b5524504, 0x172ca940950432b2b0aab74504, 0xb82000a9d9bfb8e358665b5aacaac, 0x259016e1764b924504, 0x2fa155180ea0ae9bac8373ebd4bd43, 0x4615500aaa0a5421b4ba904, 0x17590aa84c0750574dd66439ffdd4bd470, 0x5d5a000a9d9bfb85558665b5aacaac, 0x5ae30145531fbb7c37d494555550,
0xc8405f1f64b68055550, 0x55a9014553b9f7242b14a2aaccc, 0x124aa0c80c504, 0x55a900953b9f7242b504a2aaccc, 0x5d5afe6038aba6eb321b9cbaf525b53aaaaae, 0x67409f1f641c02aaacc, 0x17569c071574dd6649b75a825b5aacaac, 0x32f27240765cc]

private def out1 := words1.map unpack

private def export1 : Nat := 0xe50060718832a30bc02034008080011a0388cf0082041000452092c883aa040552000009fc20c400020003f0222203b0283c051409bffff3a20060ffffffffff

private def history2 := pick out1 export1 ++ history1

private def mask1 : Nat := 0xb880ba02fe80de34da80a88408000000be05fe8546b7ec80c4800080ba00104000800085deaff680f6801800009c8122000c008400aa2c0800000000090118002080649f1806ae0000004400003af8e00000e04003af8600400e84000000000010201034dc2a8dd3e65ec3500000922032408020000001058ad435641f006daac0152d8043ffc800216f5103748ad5a57ffffd2f8251b47af7fc901811807e4108003880b47cca44003ad1813a052c003012838bbd78ce790882202016102800c1f34f49c82cdf4403735746201a30808000400000036e1243f104000a110000039c60828c10201809260054500001831e61c6c90840568180200000800000020000430aac012010119e7ffffe7edbd59e7ffffe7edbd7fbf779d5d40e8b13c06b1c3a52e299e43fff90c3220f3698820e098402a6319d015ec0a9bf4f764ef8d44e50026ef1835977fc2

private def hints1 : List Nat := [
0x29b2d, 0x2993e, 0x29b50, 0x29952, 0x29890, 0x29b61, 0x29b23, 0x29b39, 0x29892, 0x29953, 0x29951, 0x29891,
0x2995e, 0x2993f, 0x29b26, 0x29b4c, 0x29b86, 0x29b73, 0x29b5b, 0x29960, 0x29b77, 0x29b94, 0x29893, 0x2995f,
0x29b42, 0x29b4b, 0x29940, 0x29b43, 0x29822, 0x29823, 0x29824, 0x29826, 0x29829, 0x2982a, 0x2982b, 0x29832,
0x2984c, 0x29851, 0x29852, 0x76cee31d, 0x8385c6442ec54320, 0x1e97f2f8ab5559ba, 0x6f0ddaac, 0x636c698c939, 0x740edabb63872cc4ac1, 0x1c505b, 0x1ba3c078bd5, 0x7e81b0cd,
0x8710a3f07c2e5, 0x288542da, 0xfa22c0e0220dd, 0x1bd0ce, 0x8157d0a4, 0x4f4a0563935, 0x734eaa7c, 0xdc0a182, 0x6acd52bf, 0x70ce22d3, 0x3a2728cba79, 0xa100e16b,
0xb056196f, 0xa080e133, 0x740e8a83, 0x374672e0, 0x301a8e4, 0x3a405034068ade, 0x46017842, 0x1d20287e0bc177120, 0x301a8e3, 0x22445636066a5a, 0x8f92290d, 0x3c86c1fc,
0x480898420823f882bfb, 0x3dc7122c, 0x48089a13, 0x8e906900, 0x9190e81240c7ca5a, 0x875118e1, 0x110080b681e, 0x538a7a98, 0x2aa568adaa3, 0x1a23d194b487e8871c0083, 0x39c71811, 0x1080b120,
0x3a405043885a16, 0x19030c589e9, 0x48485a3e, 0x3507121d, 0x40081215, 0x438311152070250789b, 0x39c7a00c, 0x45481a0f, 0x2384261523e, 0x74a724e5270, 0x718c4007, 0x43e4da9bd3713b,
0x1693a89c5401c6, 0x21f26f4dc5b0c9a71, 0x718c400b, 0x3a4050b9d77103, 0x2c955c43a9, 0x31f40845875839, 0x8849c93896c, 0x3d0760f31b8899358db, 0x7480a2280ec0dabb926903, 0x49a0e47cb8d, 0x77ae90140ea1b81b4182ee, 0x1a2aa9,
0x700e0ad1, 0x286540dc291, 0xd118a468, 0xe90142f05dc32855c01, 0x1ee21c0688d40d08079422, 0x1cd3ac9e93e164, 0x5e0c02b7, 0x1d3f99a, 0x564ae15b929, 0x8ec600bb28a, 0x3ac755412852c65a8cd00b, 0x9723c4752c6210b2273,
0x2009ed1563185ba55, 0x516ad958928, 0x8f8538a6a89, 0xe790a2944fc32, 0x3a4050bb825908, 0x1b482a536022dc7f309, 0xc047f0196122785e2e9, 0x8d46c4d9ab6, 0x8d0a89881c2, 0x6c4d9acc, 0x6c4d9acd, 0x8116b8d7,
0x1b48449e, 0x203421202514d, 0x4752c6210b247d, 0x4608ba12, 0x88040048201a9, 0xa2944950, 0x1aa3506b206, 0x4380d11b0b8743fd, 0x2944f849, 0x18431c659f5, 0x728dd248eb1d43f0832f8, 0x66b25,
0x25700f, 0x47a8d086a6920a1711c0c1, 0x19d3be61233458a24, 0x6d6db5b7217, 0x3a46b9fe, 0xc2d348d9, 0xda1b2811838dc, 0x1a40cc, 0x7480a08f10442c8e91e10c, 0xb801a8ec, 0x4488da1563e45c76039, 0x20f10c,
0x9c13d9c5, 0x3486c0dba8e, 0x2201005e, 0x760738e7c76, 0x14153e9e03911d9379e2, 0xae15b9b2, 0x518d429c, 0x2d0a1017964130, 0x140a83166, 0x32c634cc004, 0x9bd39166, 0xf31b8bf02091d,
0x50d31001004966, 0xa514168ac3d87181, 0x10e2504b4f8, 0x3a40507d0fa8ca, 0xe92600fb04e8e461d21, 0x2f14a02ac5e1f2, 0x51309788aa, 0x642fec778e61fc8201c8eb, 0x11a21c0504b1b84248ea6a, 0x9bd3b968, 0xa614a971, 0xbf17b5946b892a90,
0x3be7740e284334620b426e, 0x1b83aa3286d0722c88baef, 0x47c82a68, 0x11d540166, 0xc455895835ec4d5e942, 0x11c23abc57a0ca, 0xbc5790ca218bd11f102, 0x9d5431c8, 0x9d1369d7, 0x28451cd92bb, 0xa654e172, 0x550b4166bc52b91e,
0x5666b4a6a9b, 0x15a0bc17728ead40f1ad, 0xa494d945, 0x2b51ad0ccb094e145, 0x4307d25d, 0x9c53b192, 0x158eb5066, 0x9c5369d4, 0x2b51b40ccb114e145, 0xacd5b14d, 0xbed7e0f6, 0xa7960926,
0xb005ccbca96, 0xb0269cd42c459e4989ead0, 0x2e65e4daa9a, 0x2c12cc, 0x29a514a32c0, 0xa780f17e, 0x1b436ab414c976, 0x16214f2cc3486dc9e2be, 0x1b55325d8962d0, 0x53cb32c397e2ec4f0d42ca, 0xa3088350ac54c94a, 0xa594c176]

private def tags1 : Nat := 0x515efa11937975a8024f41009000502039dff10880010014546188a82a00cc55e00201dfe23c4102a8033f4228203b00a3f059489bffee3e000f8ffffffffff

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid1 : mixedBlock 11 (pick history1 mask1) out1 tags1 hints1 = true := by decide +kernel

private theorem good2 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history2 :=
  extendExport a 11 mask1 export1 history1 out1 tags1 hints1 (good1 a hs) valid1

private def words2 : List Nat := [
0x32f2701765cc, 0x1fd99d90f6a42cc, 0x5dad00d5999357908d30a2cccc, 0x8e4ddce02a6142cc, 0x75cd2e83, 0x4eb081e482, 0x2d3580a1425b00924acaac, 0x157180a1426a04924aace, 0x552d00dd0ecdaa54ad242cc, 0x25933e90010cc, 0x200993953835f65cc, 0xca6404c801e400,
0x4a5909407206, 0xec8c03d66676642e7d765cc, 0xa9205780add000, 0x193953835f65cc, 0x15856403249590, 0xaa5a02b7743b36ae3fb73924acaac, 0x193d3835f65cc, 0x2ed6800eaa4d5e75450db46aaccc, 0x327a701765cc, 0x554172b07, 0x20099b53835f65cc, 0x5426d80d952a5c,
0x1b053363550a9ac9afab52, 0x4480069cac326587, 0x2b000d04b6d0154, 0x41480697df6304f6dfea5c, 0x20099f3835f65cc, 0x208025eafb3a83541, 0x1040004aa80752, 0xa8195501005, 0x640d032aa534f2450cc, 0x9c0007c807552, 0x19f3835f65cc, 0x401336a701765cc,
0x40133e701765cc, 0x33e701765cc, 0x840352436bcc, 0xc84a101762bcc, 0x854a0bf485, 0x1d703d64a6bf8005, 0x3aefaa03ac150abd7406aeaac, 0xea9bea80082a157a804aeaac, 0x4002f69d1a80b65aac, 0x2f213db0b0ebaa7c, 0x15501ae1d541, 0x1d1413e3ca7dd0010cc,
0x1bd24004212ae8cd506a5accc, 0x1bd2bf8008433abafba0e96a7ccc, 0x1d6c800aaa11eea4090aac, 0x3a5280042ababa61dbf91a6caac, 0x10942c004212804, 0x1096c0004212804, 0x74500c0dd96804, 0x4002f6a5d19c0765aac, 0x8003e7181365cc, 0x15b40592a83, 0x940001d2be400, 0x1d9d50099098d74e70fb7eaac,
0x2b23800000eacc, 0x15902534a0001eacc, 0x92012aa12ae95251765aac, 0x54ba0180d56804, 0x20017b4e95251765aac, 0x1280194f9d29462c3, 0x430a4e10800ce, 0x4030a4e10800ce, 0x190a4094841c, 0x4200210a4e10800ce, 0xa94baa0f0c16a1002, 0x114df540041550e9dc9946a5045aac,
0x8003e701765cc, 0x2b200235542f550090e, 0x1002d53203805548010cc, 0x4006f69d1a80b65aac, 0x159901235542f90090e, 0x401e4c80ee24a1b400aecc, 0x74702d2b755d57b64090aac, 0x4006f6a5d19c0765aac, 0x3e7181365cc, 0x2080794f298d423cea352, 0x400101c190053dd76531a7562eacc, 0xa400e53ca5003,
0x2d0992aa5ec0801, 0x3e701765cc, 0x2000079a82e4af0, 0x20001cb3a7d909d2, 0x3e7254125cc, 0x20027bf06dde4c02cace, 0x54a5d507860f09aa02, 0x4f0010555cea159bfb2a84ecc, 0x8003e7241a5cc, 0x19280ad055423e80d0e, 0x94a92a8005, 0x2931800c9edaabb97a6c82acaae,
0x100019d147a2803, 0x10007ce00a5cc, 0x3e7241a5cc, 0x7ce00a5cc, 0x85540bf905, 0x66645381e5cc, 0x64228cd91e5cc, 0x8003ccc8a00a5cc, 0x8007cc8a00a5cc, 0x11d2012a2a876d7d4230c32ab52, 0x402432ef241a5cc, 0x37b3325a8c339fc3,
0x14943ca482, 0x1753b9992ac619cef3aa3, 0xd8500377b4946ab2e3d92b2b550, 0x1bbfdd500104a3087400aecc, 0x8048645241a5cc, 0x171200679991d5419fc9fd41, 0x802645241a5cc, 0x432ef38c2925cc, 0x432ef38c1a5cc, 0x800e5d930e2ea813f720a4a3aaace, 0x99ea902b2003accac, 0x239c38baa90fd42001aaaaac,
0x432ef241a5cc, 0x8645241a5cc, 0x1002f640dd0a9d05a46aec, 0x200b5dd99550d00cccac874ea42ccaac, 0x21eb2003eacc, 0x8ee435ad07084a04aaaacc, 0x1002b8b2aa1a0193795993c04ccc, 0x645241a5cc, 0x8001ae3708eb7753f339ed43, 0xc8a00a5cc, 0x12543adddf0d7741, 0x106928c325000,
0x20029451a8c1a5cc, 0x16aa9405680001, 0x4748009dd9d533a150986d2abaa773550, 0x138520027648edc5953e4a91c, 0x1528540a69521, 0x23a4004eecea99d0a84d76d2abaa79550, 0x47155407a019550, 0x13dba40514698576e07acc, 0xa4034ba919c1a5cc, 0x8555641ad0072002, 0x46a380e2fabeaa97dcc635d0d4b952, 0x212812d92546109409d50,
0x2ef19c1a5cc, 0x5de30065cc, 0x17527400f732553d006cc, 0x2d9280aa92640fa0952, 0x80694519c1a5cc, 0x76460bd549955e647002acac, 0x94519c1a5cc, 0x361400f73255f0202ccc, 0x574a5015520aacaf45d06caec, 0x574a5015a0aac8e17fd06caec, 0x21400f6ab2519d606cc, 0x200176ab2519d606cc,
0x1b004aa4cb6aa1ecb45aa83, 0x82501d616d00154, 0x6f4006c3d42005acc, 0x6c1280ad32daa9f32fe2d54b54, 0x1180b6c92a3084a04aaaacc, 0x4519c1a5cc, 0x8a30065cc, 0x100034a1b294d7d43072ab52, 0xa4a12a8735cf0, 0x2eea52cea83, 0x2ef241a5cc, 0x45241a5cc,
0x155835f1ecf94abcc, 0x40000001be628e76632ecaa81, 0x5de00a5cc, 0x4725407a01d50, 0xc8000a1590c206, 0x8a00a5cc, 0xb9fd3363550dc9aeb2b550, 0x802dce138d46a69906b2b550, 0x13f45fd96804, 0xc80952c10d32119a2aaaaae, 0x19531802a172006aaace, 0x1990802a2aeecc9dba55044aaaacc,
0x329005455d29b995ba55044aaaaaac, 0x8000000003cd28001, 0x3202495d29bcad86a3506caacc, 0x197006a2a8736001ece, 0x640004c846682, 0x435246add000, 0x6740d39f20166aacc, 0x20f27254125cc, 0xc80012191d400, 0x6fc00065614805, 0x2021e4003cc, 0x41a1e40070cc,
0x21aa41eea1b36080d0cc, 0x20b80d5059d50166aacc, 0x84a00b225c212804, 0xaaec812a9950e6dd5dedca04eacc, 0x327254125cc, 0x8600021f2740f54, 0x8545a4536cb0, 0x800061fd0caecfaee94954, 0x327241a5cc, 0x800200000a8d402cd550, 0x4e3509a1eeb2a790, 0x33652406eb2af0,
0x2f241a5cc, 0x2baa48e42d92aab2a3, 0x80001340005cf6ae31cfcbcd755595b54, 0x1340093b6afd542c2cc, 0x10000680009f54128a6b04eca3, 0xa8d7eaa1765cc, 0x4a71b41f61ccc, 0x7ca00501495e1c5, 0x7ca0052c6dd9d1f65cc, 0x46dd55d1f65cc, 0x4602c94003952, 0x3e02aa40035d0,
0x200006a780000eacc, 0x15192aa1765cc, 0xbf80108baa7ca400acae, 0xb855906aa002, 0x940d50aef55c379b97b19a2aaaaae, 0x2e928012ed655e66fe466a5934555550, 0x22f800cb4250837605caac, 0x100190ede7e552aaf6a3242cc, 0xc80899684ab6805d0, 0x13400937573a9fd4d4242cc, 0xa4a004bb59572646609a2aaaaae, 0x22f800cb425082e2926caac,
0x5d25005dacabf87ea61a2caaaac, 0x2004cd9d7ea61b65cc, 0x231f8008a1284174e926caac, 0x11f54f68015d0, 0x231f800a7425082e2926caac, 0x1531eca81aba2eabfd844c86caec, 0x235192a1f65cc, 0x326ec940e482, 0x217554a0724954, 0x15192a1f65cc, 0x1242070021492482, 0x742eaa800b54,
0xac0b242f21085f40801, 0x802921790842fa195d9f502aee, 0xbfd6421519846a631a924aee, 0x46a3240765cc, 0x2a3240765cc, 0x27192ae1365cc, 0x27192a1f65cc, 0xa890bd806, 0xc86740d283, 0x1192a1f65cc, 0x54bab49e09850, 0x23240765cc,
0x544cd8392aa5c, 0x200d0434c8407d0, 0x233a8aa1f65cc, 0x2000b35777099661a6ccc, 0x119d7ea1f65cc, 0x23392a1f65cc, 0x2492a1f65cc, 0x151801263dc212804, 0x1d392a1f65cc, 0x1392a1f65cc, 0x92a1f65cc, 0x8003f6d8aa19576c926caac,
0x20032de4210b9846a63f502aee, 0x467240765cc, 0x27240765cc, 0x1240765cc, 0x1241a5cc, 0x2b0001085cd0801, 0x200161085f433333ea050e, 0x8301ab2eb210a6dee47502acae, 0x4d501ab21268405c, 0x8c7210cf9d86643e02aac, 0x2339a1f65cc, 0x15800d509d25001,
0x8c0185b9b8b3217122caaaac, 0x1005147737d4ccae8fb5caaaac, 0xc9d2553b1f65cc, 0x13fbf4324a5aaab25, 0xc9cd7b1f65cc, 0x800a9509d25001, 0x13c3c50b737934203acaac, 0x4a00501495e1c5, 0x193d8611f65cc, 0x1000000001aedc207c6c, 0x1939a11f65cc, 0x212ca94a6976523,
0x200000000c2a7eaaa9b709a3759d7c, 0x139a11f65cc, 0x2d5480ad36407a05590, 0x16aa404509990b122aaccc, 0x193a94a1f65cc, 0x193a921f65cc, 0x100703939a1f65cc, 0x2000e1586754ea05d0, 0x1939a1f65cc, 0x2bd04a16d0154, 0x139a1f65cc, 0x179a1f65cc,
0x9a1f65cc, 0x8d500f65cc, 0x40001c0644c8003, 0x200080007d066542c010c, 0x80077481d1f65cc, 0xf80ad00a4a3140aaccc, 0x3fa0228747f3712aa03aaccc, 0x19dd06742e400, 0x5740450eeade4dd4b5755f04aaccc, 0x8056eefb9bca926af27a1450cc, 0x2500a4efb9bcab8aaf7a1450cc, 0x327021765cc,
0x16c8764ae28b9182, 0x42059e5745575d2a80d0c, 0x26300ad95d29fab84aa3c7eab0c, 0x4c601455df73795715478c50cc, 0x200132701765cc, 0x1481ad95d29cdb8aa3c76b0cc, 0x52a55007f264003aac, 0x32701765cc, 0xeb54a16d0154, 0x3af6ff3ae5274179d5b54, 0x40b2426b21085f40801, 0x21d790db85cd72e3b59084acc,
0x200be13590842e76e53801, 0xb461701765cc, 0x7f4250fd0a46c, 0x46701765cc, 0x2701765cc, 0xeca82abae2832d02, 0x230d04a5ab4502, 0x32a0aacab8aad96855d0, 0x2f01765cc, 0x7742a15048a1df54, 0x1f9d5954926c1c, 0x101765cc,
0x5d200a5cc, 0x5e00a5cc, 0x4005684e9296a02, 0x10800c08d4ab32a3d90dd0, 0x400302352accaafec86caae, 0x1f006ad004aa05acaae, 0x200ad33eaab8d52155fd590555550, 0x1f0f50d611865fcefea05acaae, 0x2003023529547b204, 0x9e734125cc, 0x2734125cc, 0x1018085e108002,
0x20000433aa7502eae, 0x200080b080080001, 0x4e00a5cc, 0x200a5cc, 0x1bd99d70909bfa5, 0x1508017bd421, 0x67ce02c2cc, 0x4b250115a1e59004, 0xeec841ba92852350ee806, 0x458527994806, 0x21030a77433eafe1d52ceee82a56eec, 0x100040f00809e06b2a7842cc,
0x210308ba19f57f0eaceceee82a56eec, 0x8100315fa94801, 0x56641429dd0cc84aa3ea40940e, 0x4584aaf94a4500, 0x4206117426557f0bbeeceee82a56ecac, 0x205933e90010cc, 0x107ce02c2cc, 0x7ce02c2cc, 0x7ce007cc, 0x4e007cc, 0x843fa53, 0x9cdc202107c2392fc,
0x8a02c2cc, 0x5de007cc, 0x8a007cc, 0x2a5d3c0a3d7c, 0xa9745b06094230, 0x2007cc, 0x3a5061082, 0x1b3820ce801, 0x10024aafd2be400, 0x80000000000284aa914c96, 0x100010943d2be400, 0x12400124ae8030,
0x248000dbeaa7971c9590, 0x3e3c0c365cc, 0x1d0a406e4a421, 0x801d7606aa7f1c2cc, 0x325b51ea1f65cc, 0x4000d81aaec847b7ecc, 0x2db51ea1f65cc, 0xab9c1f1943541, 0x800009c0556540e982, 0x801297e95f20952, 0x2df1ea1f65cc, 0x400b6af4b3b72a482,
0x57a00bbf79dbf9bcfca922caaae, 0x3ad0801efd6f6fe631e2caaae, 0xeb56402a80007, 0x6d4179bedac9365cc, 0x192da8f9d1f65cc, 0x1575056a631e2eacc, 0xe96565400840007d0, 0x20d4a38402ece, 0x200d4a38402ece, 0xaba8b537d1e2eacc, 0x108101080001, 0x9210202b0bc82bfabb9d049d0,
0x16da8f9d1f65cc, 0x4204054129552db46cccc, 0x325b51e51f65cc, 0x2db51e51f65cc, 0x407e936b24806, 0x5b6a3c0765cc, 0x1bbd37e942a337d41, 0x864901386fd2e7651ec9a4acae, 0x64be3c0765cc, 0x171daaa994b2f874a4eae, 0x8000000002cd28001, 0x5be3c0765cc,
0xb7c00365cc, 0xfbf5de07f2a53, 0x4012aa1b07253e33accc, 0x6d40c13c2cc, 0x6d40c3c2cc, 0x7c0c3c2cc, 0x12da80042cc, 0xda80042cc, 0xf80042cc, 0x400001e09467830, 0x3a4db42873adf0, 0x1f1ead345cc,
0xb7c7a801cc, 0xb7c78203cc, 0xb7c7803cc, 0x106f82141cc, 0x7c7803cc, 0x7c1e03cc, 0xf8002cc, 0x8000000070bee7412e982, 0x8100b68ea94801, 0x10000b0a86aa0154, 0x800b703ba6b776b246c, 0x4915aa1d0426b20a8682,
0x9202a1d0426b20a8682, 0x74219935908554240aae, 0x2486642f082a682, 0x80902d1f6403aaaaae, 0x872008fc0001acae, 0xac00074940b50c, 0x13835647e30b4002acae, 0x1d086820c2cc, 0xced84fb005, 0x86820c2cc, 0x84023926ccc, 0x5d5c238fe4902ba3,
0xad203edecf08429240ce, 0x40002e8543e0d50c, 0x9ba00eeaf616ebf9bad4df3aaaaae, 0x800bdd5d5ebda9bcfe92fb50c, 0x134005af736bd0a9bcade926acac, 0x40020dbd8c2b21f3994922aaaaae, 0x8425643242cc, 0x3a10cc9e842a7282763aae, 0x84254b242cc, 0xa8434b242cc, 0x17708010a41ccc, 0x20005774754b4e482,
0x4b202b4a68c5006, 0x107a5b69d0806, 0x15e9a0f54ae9b2b3922eaaac, 0x1d00b570be93a2e922eaaac, 0x8434b242cc, 0xa843543c2cc, 0x1508680c2cc, 0x4126491c2cc, 0x400085a751576c5050, 0x8462d542c2cc, 0x8462d43c2cc, 0x843543c2cc,
0x2a016554000f0c, 0x1084a80c2cc, 0x1d0816e17421, 0x3a1595925424a684c501a10, 0x10183d4e6ba15de090aac, 0x9642004a684c50482, 0x54200e7d0eedb6641504ace, 0x109a8380c2cc, 0x10000000dd0cccc98b2087e6eac, 0x108680c2cc, 0x554c35d3023359b247550, 0x1042001beb7277ee683,
0x80099b08da6ca936ab5550, 0x8680c2cc, 0x40005a72547aa902, 0x1580006a48c101d0, 0x3aa0b3c4c84c1502482, 0x754024a2c84c1502482, 0x9c3c8795004, 0xcea84c02f4332130552948420ce, 0x644c840782, 0x19503c005406eae, 0x9c00fa13793f3bdb5519caea4214caae, 0x10803c2cc,
0x8e00026572506, 0x2684008654155d3516532d02, 0x268400a54155d3516532d0850, 0x4328580850, 0x8005803c2cc, 0x74003e83595005, 0x803c2cc, 0x100801cc]

private def out2 := words2.map unpack

private def export2 : Nat := 0xc916c0251020021247c0602410444b84ae8402223804204100084004880000000180900001c100007300103000002020000010104000005096704100c2215830

private def history3 := pick out2 export2 ++ history2

private def mask2 : Nat := 0x1b98099000080000000000000000007803f815101fb819100000002800410000000017781fd81b580000000072000004081c0042ad9000808000018a5f000008010258d00a10000000000000ebe102000200000ebe08000018000000000014299143f377fff77f955f000004000a114f024045d049895a6b50c47afb9fddcb56d5fbff9fff000290041108da2b1095f73ff0c18912153f1ff00000400040000000400001c0000000484601c0000000e3c9cba7b72f03aa10a6fa6b6cc800a1cfeffff7aaa30df9986d718000681e00020400000201d8302c718000280000000a69861800000000861861800000000a61c6980487f5bf070ec800010100002400005dff6007cc0c0669ff3fd97b4742717ff5f9d26f4de78bcc06101a20000008708040034798b00040a04006c06000302f98008dce04739b8208f49058bb812000c9c135c43745dad2bef9ffe9ff79e930cc8348278730b002200380095dca7

private def hints2 : List Nat := [
0x3e071a23, 0x1d0be88e, 0x5ccfd04c004e216c967, 0x2ba58ce4a94, 0xb857118b, 0xa594b988, 0x6d0e2ae5, 0xb90e8e2043167, 0x1c4b8b0989912e94d, 0x3646a24d, 0x7790045a9a12f19b, 0x67cbda61,
0x8a3161de1782d9fa, 0x1782d978, 0xa99528aa, 0x5ecbc058, 0x911230d6, 0xa79781ff, 0xc51890dd, 0x360744e32d3, 0x3a8790f52f9, 0x398734d7ad6, 0x8e122906, 0x15d411a9,
0x2da5bcb4af7, 0x1dfabf2ba58cb2acf, 0x1cb35eb556912f, 0x130a6241a82d9ebbd, 0x2be6f4dda9f, 0x3bc5a8eeab5, 0x5c06017a919868dd, 0x6aef15e332d, 0xdd9cb590b1d69128, 0x9272ce62f0, 0x574b1b58664764ed2fa, 0x49398bc174933,
0xc00ddd0a0b1d415c2b3a4, 0x15c2e20b, 0x4aaab5571e4, 0x243b8f81c218c4b805, 0x1a43549fd43979, 0x4248bbc82f27f0bc281, 0xdd98658eb2169128, 0x125649c0, 0x536a843792d, 0x416834f8a71, 0x935278d6, 0x4b0dc,
0x1ab96b2d4b0158169, 0x1c2e9, 0x2ba58cb2a93, 0x1ab9782f6efddc2c1, 0x30745237467249, 0x3986dce8aa1, 0x596b2566132, 0x492c35258d0, 0x1632ca2915018c, 0x2ef5e273099ae9, 0xd5ddc3b75825b4b7ab8, 0x2c9598590c6083,
0x1702f43086082ca94b93b9, 0x416449462a5202ee51b9f1, 0x59ce2aca, 0x1c49861041f, 0x5c4bdc12, 0x3877192c11813ef, 0x87d140ec, 0x1632ca1955018c, 0xa19439a6, 0x3986bce6a99, 0x1793e41316d002, 0x1ab8b2,
0x2f27c9762da0044a495291, 0x9742c196, 0x368714e32a2, 0x5c87416c21968964, 0x1b9429a8, 0x7c8a8a78, 0xb61720185bb27, 0xb61725b4b4b27, 0x6aeee1dbb26, 0x7ccbda75, 0x44887e670ca262, 0x8d104066d35b30a9,
0xc0c238d5, 0xcf93e9aa, 0x5bcb72ab, 0x5b0b6aad, 0x2ba58cb2821, 0x5ecba05054c730d92d8, 0x72ce62a9, 0x22ec34, 0x6645b0ed2b2, 0xb1835, 0xc19ec69, 0xa295197d,
0x8dc59dc428c, 0x2fa6f0e8ac7, 0xa9951967, 0x1ee3f699d63a0c, 0x47387e5ecba275, 0x39c6f0a1, 0x47c8f11f8d1, 0x1701805eb166783f46eb01, 0x5d45a845, 0x41c55ca3445, 0x798e61ea6f0e8c74, 0x7b8fda5f,
0x12421f9744f46a0fe859, 0x97d67808, 0x818fda80, 0x19f0b80c125c2d456, 0x464c1c220d9, 0x103c96, 0x2d456, 0x30445e3546e23e, 0x165acc2ce588c6086, 0x87e7ccbaa74, 0x59cc2a8b, 0x1ac327,
0xba97632e9bc26171, 0xa2c4318b, 0x2e0304b596c59cdcac6, 0x498a3a371c3, 0x1722d8012d85284949e2dd, 0x1abcac6465c0c7aac, 0x103c73, 0xb67105f4c2a99, 0xfe5b1c3, 0x770c72ac, 0x6af330484cd560aa84513d, 0xc451f4c3,
0x40e688fda80, 0x119753f21b9401a4, 0x9ac5cd3a1753f21b93c9a4, 0x2e65e53a2da2ea2d4b02cb, 0x233f2165401a4, 0x6ae7b8fdb2d, 0x87e5d4ba274, 0x6aed39b3b2d, 0x841067dec446bb98, 0xc31890d0, 0x2c965c708f332f, 0x174ad6380708d9a9f,
0x364740e629f, 0xd1da534b0840205aa6a, 0x4248b8b817a186744e9, 0x99d32203, 0x1b2398a6d4f97e, 0x2da5a4f3ab1, 0x19034066a14, 0x64098, 0x94c41103, 0x7f0fd3bd, 0x448dfc5e37d, 0x801053bd,
0x9ed2f0b5, 0xc31240d9, 0xc5a7f0ee, 0x41220206d01a1b42, 0x7f0bc3bd, 0x1de9953f09842f1a9, 0x5beb8167927, 0xb1a88962, 0x2be6ecb2a9d, 0x2de774b52b4, 0x1abb2d, 0x3ae7acf62b7,
0x1bdc38, 0x48070222ec48897, 0x88c43a221c2dc9b6b71, 0x99932202, 0x1a834a15c3217b, 0x22c368733a62b9629db, 0xa7c1d1abb21, 0x3c578d47c5153f, 0x1261d0c528d, 0xbc1732f2a04281f8, 0x2ce14170948, 0x5c4bda6f,
0x4147e172d43, 0x22447850087, 0xaf232cee850e1, 0x5c06077a5c4bda6e, 0x430890fe1e347ea154b, 0x40728071dc87981d40, 0x1954149a132a04, 0xb98369c7, 0x3ca788eaab6, 0x20a3f14093f19b, 0xb396b971, 0xc31898d9,
0x2888b92c6a259c9c7, 0x5570e8a25631c7, 0x762046c530a5, 0x708ee4ba8953319f, 0x7e0cc823, 0x5d4d027e, 0x38e0994417d, 0xae6a2436874, 0x6fce0066, 0x20d44074, 0x37e580b12d7, 0x6a4cf858,
0x1331641b8, 0xaf82e43a065, 0x1721d03a86f, 0xa1942201]

private def tags2 : Nat := 0x2f37cc2d1038a297fb802004105c4b84fc042bbb393c2e45411a42848aa961083183d9811dc902a4f7a51831b108a52c3440101166da167eb6704302e6235ab0

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid2 : mixedBlock 11 (pick history2 mask2) out2 tags2 hints2 = true := by decide +kernel

private theorem good3 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history3 :=
  extendExport a 11 mask2 export2 history2 out2 tags2 hints2 (good2 a hs) valid2

private def words3 : List Nat := [
0x10001cc, 0x7f4253810dcf0, 0x4000856a59dd7592c849d0, 0x80024195d7d349d0, 0x32155556b507, 0x10a86ec6aab95249d0, 0x20005741a9403ce, 0x40000f3a79d09d0, 0x158000e0c803590, 0xac840056552a505543e8d54, 0xaefabb8e54aaaaaaa393455590, 0x155b5543c2cc,
0x2a0002a55747a05d0, 0x21297d554352455590, 0x2e3155540a945cc, 0x20f000215fdaacabdfe2acaae, 0x20080024195d1bfc9d0, 0x20000f2a07acae, 0x2a1d543c2cc, 0x22d543c2cc, 0x544860c2cc, 0x8000bd2a9573bc2cc, 0x5ed95edbc2cc, 0xbd2b2b3bc2cc,
0xbdb2b3bc2cc, 0x1172b3bc2cc, 0x8000784a57d90c7be2acaae, 0x4ab2094e4004, 0x2a1e43c2cc, 0x200000425752c9bae8dd3f6ab950, 0x5f4a63dbf72ad657ea754, 0x17b643c2cc, 0x20000fd2c87776907fa5, 0x2001f84729553bd1d9ab5950, 0x20000042b4aa9bae8df576b5950, 0x2000420d4a05ece,
0x131801c197d584ae2c0aaac, 0xb9de657bb1c0acc, 0x22e43c2cc, 0x8002ef833b7295082, 0x10005df4cceabca4ae9794, 0x323b54caaea9ac9aef990, 0x410007df06746682, 0x158540b24954, 0x80006155ca3c2cc, 0x23d423c2cc, 0x56a494c500154, 0x23d43c2cc,
0x2b2a9529ea55320d54, 0x40724e4aabab32e953ff5d02aaaae, 0xa52529ca006, 0x2a3c23c2cc, 0x8ca0b50f53211c, 0x20037dbbecb8d4d6c6b20155550, 0xc840054553198afd0af5552, 0x40c27242cc, 0x1753bcefb410c6fa5c, 0x203ecea8e15a543d00acaae, 0x40c23c2cc, 0x40c3c2cc,
0x74092af0ccfa5, 0xb74212240003d2, 0x8f2a842e550b42050c, 0x15a82b51406c, 0x22e5a03cc, 0x45c801cc, 0x400240000093c80ac81, 0x81801cc, 0x805543c2cc, 0x10a020c2cc, 0x1d18601c0cc, 0xe8dcc2b80c2cc,
0x46e508ae2577a1f0, 0x400177c19db9684d52, 0x17d7f51942eab9524555550, 0xe81543c2cc, 0x81543c2cc, 0x2a6b97a57687c3, 0x5e68d543c2cc, 0x20090434aa87085d2, 0x10000e08695595d9bd045d50, 0x858d55a0c2cc, 0xb8754804a82aa3596859550, 0x858d543c2cc,
0x3766dea83a15557, 0x2d5555d7d34555550, 0x10000f3a05cace, 0x7d554e2450cc, 0x876801b2a05aaaaae, 0xd8d55a0c2cc, 0x8a2c3f65b33a006, 0xe8d543c2cc, 0x2ad555d75968495550, 0x8d543c2cc, 0x3a92ea954903a5cc, 0x7525d52a854a1842cc,
0x4005770d8e565524e840cc, 0x134ead0765cc, 0x269d5a0c2cc, 0x1007550264a01caaaac, 0x7e543a0c2cc, 0x1012aa2940d4504, 0x1d5908082eb54265080dd2, 0x200951406c, 0x415f5edd4265f3759fd3459550, 0x4bd902c3e7404b952, 0x7e55a0c2cc, 0x2000fe4a7495e1c5,
0x272f640003e8d52, 0x7540f0f6b68fa3bccc, 0x43aa407d172a05caaae, 0x2a90b1de9c5555fd3459550, 0x12f64a07929d3b2ab1c2b55550, 0x9d5a0c2cc, 0x6477d507397543, 0x3e1e0a37bdf3d95954a81010, 0x20303ccac8765655c6a040eaae, 0x2a000525642c2c, 0x215d05655d4604ad0aac, 0x11a0ba0843c102,
0x269d43c2cc, 0x11b9433f61526576df0, 0x10000f33a33459550, 0x207e937b20806, 0x11b94265f3753efaac555550, 0x8002d4155d75968d550, 0x46e1509942ea175934555550, 0x459d43c2cc, 0x7c759006a90000, 0x74d9928298546a13286c3345d2, 0x7e543c2cc, 0x44cb414c2a3509942eb2b345952,
0x9d43c2cc, 0x75b21027fa5, 0x178aaa163fcc, 0x206aa163fcc, 0x320bba9b8ce1faa97543, 0x40d542c2cc, 0x17301e957, 0x268aaa163fcc, 0x9dce9027fa5, 0x574bb1aba5, 0x740002eaa80b54, 0xfb994e19555557d9ab55550,
0x2001864b0caaa80b54, 0x26b655520c2cc, 0x4d155520c2cc, 0x5cfd46e1779553c9be79550, 0x400002aac, 0x3e712076af4ab594899550, 0x20005505546b20952, 0x26b65542c2cc, 0x268aaba3c2cc, 0x4d15542c2cc, 0x749058d76df0, 0x4759006a9000210,
0x115542c2cc, 0x10015a3eaa840b590, 0x1001ee17538cb290632fcc, 0x1095d4383, 0x874dd4283dbccb9b2aaaab2f6042a35590, 0x55520c2cc, 0x106a141c2d16aa79524d52, 0x5542c2cc, 0x20000001637284dc2935b9aeaab2a3, 0x20000000d918dc2935b9aeaaf550, 0x20000001637284dc29348e526fba3, 0x40000001b231b852609aeaaf550,
0x40010000000014fe4ec04c96, 0x9eb36755d30b530d2f52, 0x543c2cc, 0x8dcc528142cc, 0x2a6a6ec2c61cc, 0x23e423a814d52, 0x299590a94f642a0b9efa754, 0x40fad42c2cc, 0x1167d61e7bcc, 0x2e0fd61e7bcc, 0x115c786ab4a73a00150c, 0x26fad42c2cc,
0xfad42c2cc, 0x2a6bba4d7f6843, 0x3a68521e7bcc, 0x448521e7bcc, 0x100175747d5005, 0x4d2542c2cc, 0x12542c2cc, 0x3a630642571af32a53, 0x564723982, 0x8991202b2094d541004, 0x5fe32c8414dee7ceaa7bb5a9a2aaaaae, 0x11801e095e12803,
0x8068f1d42c2cc, 0x8f1d42c2cc, 0x200021095e12803, 0x1494aa142da586756a682, 0x11d42c2cc, 0x542c2cc, 0x921e7bcc, 0x1243c2cc, 0x43c2cc, 0xa855600003aa06, 0x940d2ce8003d2, 0x2af6a501092ceac3e6e7d50dd2,
0x439d52ebcea8084eec, 0x878ad7eba4ceaa6ea3d59055950, 0x478e5404bcc, 0x47ad404bcc, 0x25500131cf0, 0x4668e5407cc, 0x1000000968004, 0x2ea495252a83, 0x478e5407cc, 0x47ad407cc, 0xad407cc, 0x5407cc,
0x801cc, 0x9d40c2c2cc, 0x21bbee6fa6f2f754caca4ec3550, 0x7e41c2c2cc, 0xa5df42935dd8e37acc, 0x1dd5529ca0feac954, 0x9c1c2c2cc, 0x8059c1b495e1cb0, 0x42002784084184f2, 0x32102ce05a80954, 0x80002ec3a8653e101094c, 0x7e540c07cc,
0x7e41c07cc, 0x15db06fe29ba874f0, 0x2d72f94f9b51541, 0xa8c1c07cc, 0x9c1c07cc, 0x15b4592a83, 0x80acadd574dc3570bcaf42b55550, 0x21bbeea1371df55e5d3f6f590, 0x80eadd574dc3570bcaf42b55550, 0x7c3c2c2cc, 0x23e4203c9552, 0x269add87dc0c53f59f54,
0x8342c2cc, 0x4000000cc604aaf74aa83, 0x8340c6cc, 0x2000003d4c604aa2a555aa3, 0x2d0164afd7a55747a05d0, 0x200cbaf0ae804, 0x134a2c95231fa306eacc, 0x20cbaf0ae804, 0x756c3c07cc, 0x56c3c07cc, 0x7c3c07cc, 0x83407cc,
0x8285208e3fcc, 0x2a5b5e9055ccc, 0x13daffb13a1cc, 0x845bd20c2cc, 0x845bc2c2cc, 0x869156c21385, 0x176fb5e90635caac, 0x105b93accc9ab611c21ace, 0x2d7bc2c2cc, 0x5c5818e3fcc, 0x1378daff1afa1cc, 0x45bc2c2cc,
0x5cf4284536ca3, 0x8000000baee51b428c376df0, 0x115ce00d2adbd17e400, 0x3ea931e01060e8ce2c1, 0x6c719c3242cc, 0x82ace856664253285f4595ace, 0x10cab54a54ee9ab5c0eaa02ce, 0x40040002aac, 0x8e4a742e8005, 0x7e44c9800aa904, 0x400568e0c803590, 0x10b8e528abed70472f26c9890cc,
0x4320c841c10006, 0x109a48ab6ad704c32f26c9890aac, 0x105c13b7979d4cc9c50aac, 0x5556002d55006, 0x203d75ab32677972a7566ee, 0x20ca42caaa3aceccefabeac59550, 0x6c719c2c2cc, 0x52f6bd0accade926ccc, 0x85eaa840655026400, 0x8119c3242cc, 0x1971a8b6bd295aacc, 0x819cc242cc,
0x536a1e80f65cc, 0x124d3001bcc, 0xdb8f7b32e509b6aba3, 0x37adfb0276ba5, 0xb5a78d49db5006cace, 0xaa5a02a4acc9a8d904cace, 0x3607a61365cc, 0x10846a03543, 0x202b20a840e40152, 0x4107baedb83e39f904ccaac, 0x190cab5250574d5ae18255504caaae, 0x1589070c94ebb3b23594899550,
0x3295681dcd5ae185550a2caaaac, 0x361e61365cc, 0x6c3cc242cc, 0x3e16612ae5cc, 0x3e1661365cc, 0x2093f1765cc, 0xbea83b32b90b65cc, 0x41261365cc, 0x37adfb027fa5, 0x824c242cc, 0x20490bb6fcc, 0x4094a1765cc,
0x80002c26950ba82982, 0xb9ca9faabb771eca3, 0x8dedd5eec52db9b6af550, 0x1080001d52c200, 0x665f421955775b084e17acae, 0xb520eeaf32fa09baaea95f41f3aaaaae, 0x1f1ca16a91cd6e4aa05ccaac, 0x361ee30765cc, 0x87555ce0a83, 0x755732e05, 0x2fa6091b63acc, 0xfcfb432aab2f08ef54,
0x94121765cc, 0x10c961955775b084e7acae, 0x4121765cc, 0x8242c2cc, 0xb8909554c87c1002, 0x1bd3f1765cc, 0x11a0a4a8400b52, 0x8f0db5d7509d86e176af550, 0x11e6b541509d839b6af52, 0x41d3f1765cc, 0x1d3f1765cc, 0x2b20a840e40152,
0x3a61365cc, 0x261365cc, 0x40274a30c96bb2aab2a3e895590, 0x5ba11765cc, 0x9211765cc, 0x211765cc, 0x15516c375b1b6b2f0, 0x2b20a84e400152, 0x82cb55427200d552, 0x15020142cc, 0x21765cc, 0x42c2cc,
0x8dca1051b257c, 0x40bc06ee5cc, 0x824c062bcc, 0x41261ae5cc, 0x8000033d70e93655aac83, 0x8000001854277adb50d857564b0, 0x824c065cc, 0x8100a6e2bcc, 0x81240a2bcc, 0x832ab5c87, 0x81240a5cc, 0x5cf4093caca81,
0x8dca01bded523, 0x8240a5cc, 0x921ee5cc, 0x1240a5cc, 0x40a5cc, 0x407cc, 0x102020c2cc, 0x10200c2cc, 0x200000000dc7f99550dfe82773aa1, 0x20000000d714332aa19f536ca3, 0x1000c2cc, 0x2000d0042cc,
0x864155d3029934d52, 0x22c2cc, 0x42cc, 0xcc, 0x1265c21583, 0x842927a18a13b3c, 0x3764aced, 0x4aa4c92167fc, 0x5468ec2c6c, 0xcaab81cc9bd3f4ed, 0x21f92167fc, 0x5654ba00601900a12ec,
0x12c794000e4152, 0x2b2b2d03c61f2a00452, 0xfaccbaaf9d42d4e1c, 0xa437915422d61c, 0x155680864948f5934200, 0xe8ae0000033a2c, 0x745060300039d2aec, 0x56433aa002a907ba0d9d2aec, 0xa4375515422c6c, 0x4000e47d737b3aaeaf9abef2, 0x1d5d37d500154973ba0d9d2aec, 0x150400c0012a0c,
0xa437915422f40c, 0x2ba507004e834a2c, 0xa437915422c6c, 0x3a17407b9d93c, 0x1342a0494000e4152, 0x525d5501a0007210aec, 0x202000033a2c, 0xb9740177400b9d50aec, 0x17e94001fa552, 0x14942a68000164, 0x2372eaa80d08479d5081a4, 0x11656540084000c4c,
0x2bd51a525541e41002, 0xecae400006400, 0x1d0941c00004a2c, 0x8610213c21002, 0x12459c, 0x46fa6faaa580c2116a148f5fe5c, 0x46fa6faaa035564229d4272e943360c, 0x3b3aa354f0c22d429d7d341, 0x118e4260634213c21002, 0x20c84cf0800001, 0x5f4df4015564229d4272e9426eea0c, 0x574a0e00730224a2c,
0x4001003808d2ca794b282, 0x200081ca16808d5593dca531afbeaec5, 0x2ba570003981133a2c, 0x100040fd37d0055590bde7d42770b66ee2c, 0x41f8613c21002, 0x239cf1f7cfa1157e635f7d285, 0x55430bcf95c22f410c, 0x11c0143950cce95cc2955210c, 0x40143950cb9e95ce15490c, 0x11c12aaad6faa9ec3e7363d4aa14, 0x25caabcf95c22cd0c, 0xa43792422c6c,
0x32aa00fb99593c, 0x210afbf1b613b3c, 0x13ac7d55, 0x1f50bc93e354e1c, 0xa4379242d61c, 0x521bc9216f7c, 0xaa85e4155d1eb3aa10c, 0x8001e6840ca92, 0x83f668084000e4210c, 0x200081f4be00e00073aa10c, 0x75a551a01ed004, 0xa80e750001d26,
0x20cba000f0aec, 0x400103e97c003d42b8959d50aec, 0x235404680001, 0x100040338009555a9b6f4d4dd59d50aec, 0x1553aa85e6d6ba6354aa10c, 0x193cd29c, 0x470abc93a6352a10c, 0xa4379242c6c, 0x2a000d7756c155db9d0564152, 0x14cacea800182a0d9d50aec, 0x2b590ad82aba3d6410c, 0x800d57e95f20a92,
0x2b590ad82aba3d490c, 0x802d6b2bab7a537db936e41, 0x80356bbab7a537db936e41, 0xb9754037400b9d50aec, 0x29d37d50019498e1319bea75ef360c, 0x57656657541a0cc843548414e924, 0x25800ca4f42b7e39d1eb20bdc, 0x29d9d5007c3086df348f52ff60c, 0x465502e95a3553b2b73a0c1, 0x4b009529e856fc73a3d6410c, 0x1009529e856fc73a3d6410c, 0x1529e856fc73a3d6410c,
0xa43f242d44c, 0x1d5d555d06e8060a8412d4, 0x80eac93ba0003, 0x754fd54c0703ba39d4aaa8412d4, 0x10b405b015a1002, 0x10b42a68000782, 0x7552a1500e808f08042d4, 0x2e72802eeabcaacadfacb9be9cb99baa594, 0xea642a036521b4255b2546594, 0xea642003290ec6119ad92bea594, 0x9c00257764ae3d1d20, 0x109fe85402b24aec8f5d9d55934326,
0x231c840257643b1ae8cd564dd59d94, 0x9600a91aacad8fcdfd75c7d59d94, 0x401521f9216f7c, 0x10004073baaac80d2ca79cd9aa833ba94c, 0x95d3a59486d559002, 0x3aa159f71eea50655421b5565a0b250c, 0x1010ea02d6400, 0x3aa1599770ff0655421b556642a0b250c, 0x3aa159f71ef0655421b5564aaa0b250c, 0x3aa15997706832aa10d2aab33aaa0b250c, 0x417557701aaaabab6554af9cd9aa85d59d90c, 0x82eaae006aaabab6554af9cd9aa85d59d90c,
0x521f9216f7c, 0x1006ad642b6d59d1f725c, 0x86564df55406cc84352afcefde98c35ad, 0xb5a063c0d5a000, 0x10642a02684000b52, 0x83215011a0017a552, 0xe9656540084007d00, 0x1bd937d5501b3210d2bf3b2f7a77213d50df, 0x2020e90d52002, 0x213b9909ba451bab323edc76aa506, 0x76e642603e556643548476aa506, 0x4170800cccc877e39db5bf18610c,
0x2772553c759f7acc9ad7795932c872e2c, 0x366eb321534595f3a435c63da14, 0x43802a43f242c6c, 0x802a43f242c6c, 0xa43f242c6c, 0x2f4802421ed20af67, 0x192c03d722fc9c02a7723, 0x4a00d0de49d1ef7c]

private def out3 := words3.map unpack

private def export3 : Nat := 0x90108000034000825684011316b48820759000a00000040208000080008000000000400120050400910021008000740000800020000000003004480000000000

private def history4 := pick out3 export3 ++ history3

private def mask3 : Nat := 0x8020801900358000000000000000003b80358bd90bff00000000002e819410000000017f8bfd81bd80000000072040410000124001edea6000040229447eb8088400275800a10000000000000ebe280000300000a9e0020080d0000d77ee1127f1fff74af63f6feb7ff1d44001c66593880020100040eb7800200886590f62310d417cb9fff000290040101924a5491a9bfe41d2b12d47fdff000e00601c000000060028040000000cb4405fe000000c107461aff8aa0ee2e98d62f00b0b8e2e989eee0060badc8712d4f88006cdf0898461880000d91002c0188002c4280406d718798042c0606d618318042c0206d618318065aedc787408408e1b59a148800000c953c10a00c02712cfff9eb6e1669bb5ed1bb2d4de78dcc56101a2200d32870a940034d9cb00043010086c44040383f101810800221db8781f619bef301c000694033c6237d629644af804042108e258fff77fa5d1763110009804ad7cafdbfeb7bb6fe33d77aa1530923

private def hints3 : List Nat := [
0x9590083814a7e906acc, 0x1b4059c9, 0xe0d4c117, 0x4ac954e3ad7, 0x20c412294489c9, 0x724e82d9, 0x5ba1c9011a8112b8971973, 0x2dd5be72506891, 0x48802ecd493b0, 0x392740e42d4, 0xb8971a2a, 0xa0dd4850b056048de1bc5,
0x4ac71ce6ad7, 0x4027f833ac5, 0x43212a6c39873433ac4, 0x33ac5, 0xaa004764d40c9, 0x6a110ae3, 0x8583a572a1e, 0x2f864a28, 0x405bbc2c2b2b91889a5, 0x4ac71ce6adf64c834e4b36, 0x10e21edd54910d, 0xc498c9a5,
0x1e2254f19e1860874cf2ea, 0x1dc84909aea, 0x3ed78434145923, 0x804e6428, 0x212141d6aaa27c46c89a8d, 0x20039ab7d6ea5b, 0x90ecdd829289a08805a5b, 0x20139a211a00ed, 0xa113f4ec9c430111, 0x1004e61cd5887e876894, 0x38e730e6ad6, 0x4be97925053,
0x200a01398211628ed, 0x71ce61cd58811876b1c, 0x3cb720794ef2e3, 0x75a3c486d6d9d1b7, 0x79611116a2e1dc84909b06, 0x730e6c545acd5dd524d, 0x9452f014, 0x730ffb57, 0x730e69c75a83b527340, 0x730e6c566aeeaa3494f, 0x3ae6f6488a6aa8, 0xb61671c5,
0xbc97b9e9, 0xe61cd5887e876894, 0x4868c9212fa, 0x1cc402b14420ed, 0x9452835e, 0xda54210a, 0x15c47024a4f09f298, 0x5009f276, 0x50094c83, 0xda5b5921, 0xb796e1d0, 0x115b9c69918728e686d,
0x918979302df, 0x7961107b8f01e43b81fb02, 0x1da944031cc408ceda11b7, 0x104220c, 0x8605008a1f041aaf, 0xe547e, 0x1289c9918b444e187, 0x46890a87, 0x128a603f2011a2a0c, 0x870d203a, 0x6ef0c2170aa, 0x1553ad2364889f29b,
0x128855, 0x4288b283, 0x1065d121f, 0x92d2dad1, 0x1304bd, 0x910187e92d345, 0x1f43e0d61ae97d, 0xbed7e1b7, 0x240c8cc79909051c33e, 0x4515adc9ba11d, 0xa1bd4, 0xe0551152,
0x1ff15c100de95d423, 0x10d5aab302ef0c3c3c5, 0x3b524814, 0x6a10bb11, 0x29099c4e0a9b84, 0x47c903ac75a5649e384, 0xa0548128, 0x6a0d203a, 0xa31401147a4f4d534d0, 0x1b94ef, 0x10298a259, 0x4708bd1a2f9,
0x42885d0eae9, 0x11b222e09bf955, 0xb490625c4b429968a3c, 0x1357581a96420a, 0x29a2f9ca1e43ca6cc28b3a, 0xfc770f208c3b426b1c, 0x30dca176, 0x775879f2, 0x20325a, 0xced9d25b, 0x4488851130d, 0x12fa0c4b8d71a7988,
0x120e4592a, 0xd09a5348c017622b, 0x5225c279115b01, 0x53ca6b7b, 0xea36c3a5c69a4, 0x730e6806926979302da, 0x124a6b0f21540fe86d28, 0x1b4c8321448495295, 0xa04a4928de500ed1d83b3, 0xb784e206, 0xa0143910, 0x4708ca99,
0x2f234d399187410308e, 0x2f85e26011baf5, 0xbc97a1b6, 0x1e5d26, 0x48e394b6429202, 0x797066a41a448ae35799b6, 0x2a42455e66e8db2f0, 0x7fc2b478d45ab03e47d856, 0xa3bc854cf1890293, 0xa4d4590e, 0x19e43d3c8d4, 0x6c0db,
0x47088a84, 0x99133112, 0x3b823b2364089cd3b25, 0x1e59b6372bf97f9af, 0xd3b1a44e894b6339, 0x1cc8c547c8e8f6b5a, 0x382708d934d, 0x1c360cdc1b9afcd34cf3cc, 0x797612c2b3a32a8ed1d354, 0x1dc13823b23, 0x1ae340c8591a20, 0xf2d9e57e,
0xf2dd1d8e3406a4d2320, 0x6c8e11c135c680d7b07, 0x36c6e0dcb0c, 0xcf1aa841, 0x313622680b4b1e, 0x30060cf9b5c, 0x1ae340c9190971, 0x8d91bb97, 0x285751ec42885a63, 0xce99d981, 0x78895b176604e20c, 0x10d599,
0x1e2254860f60f8dc9b810b, 0x44088a6f, 0x96738eaac3, 0xcfda2239, 0x3d4543a9, 0x3606ecdb305, 0x1e5ba3, 0x788951ec4708f266, 0x7392a006, 0xeb16418d416b3d97209, 0x19b07642ccd5951aa, 0x18ae65ce184,
0x8910cb33, 0xcf1ab0a8, 0x175d1b09e150d119f9bc, 0x297408b31649d3, 0x444f2d1b2357314557e97d, 0x1e33c47ccfa39d, 0x790f2de3, 0x8ad11319, 0xf2dcf3116246d8b7aff, 0xc44131da, 0x24647e89115b98, 0x9326c185609cf,
0x4d83090239e9fd6c262]

private def tags3 : Nat := 0x60158150476100825c85010a1eb72c73851001210984850b091019b81097cc0200ba4262b00d0e0cb1206004ac71f5212ca55ae81475a204f2454d89080313dc

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid3 : mixedBlock 11 (pick history3 mask3) out3 tags3 hints3 = true := by decide +kernel

private theorem good4 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history4 :=
  extendExport a 11 mask3 export3 history3 out3 tags3 hints3 (good3 a hs) valid3

private def words4 : List Nat := [
0x270048407740b0c, 0xae9c004b1c, 0x2a00011bc326c1c, 0x100061bcdbc2c6c, 0x21feb42c6c, 0x43f242c6c, 0x239d4c321801, 0xe94046f929c, 0x4a00a92649d1ef7c, 0x4a00a3566dfa3c6c, 0x12c0001d2808d4a2c, 0x940146ac833a3da0c,
0x46a8f7a3c6c, 0x9401524c93a3c6c, 0x9c01473acdbf40b0c, 0xbba8010a4255b4, 0x12674b22476593c, 0x4e00a553face94a68cb1c, 0x11bf87a59d3937291c, 0x401524c93a3c6c, 0x12a9fcef4a151f657c, 0x8016d5e966546a482, 0x218016d5e966546682, 0x12802a40833a3c6c,
0x291edf7a3ec1c, 0x291edf7a3c6c, 0x10000002460014fcec9951f61ab9e, 0x802d23d93a7246c, 0x46e3d9228f6569c, 0x291ec9d48ef7c, 0x801ea3d833a91c691c, 0x292b74af0ba79c, 0x14800614d, 0x802d23d93a3c59c, 0x46e37833b614b1c, 0x802a4093a3c6c,
0xa4948b75503c, 0x1002dabd2c9e400, 0x10054810642c6c, 0x11a0ba08403c12, 0x20aaaa084d41450412, 0x2000925a0c, 0x1005481242ec1c, 0x1005481242c6c, 0x4b9f2643a1121c, 0xa4990643246c, 0x4b1acd9e7405c, 0x5233c833a3c6c,
0x2304ae283, 0xa4990642c6c, 0xa499242c6c, 0x14810643246c, 0x12a810642c6c, 0x14810642c6c, 0x1481242c6c, 0x49924324d0c, 0x499242cd0c, 0x40bec2c6c, 0x81242c6c, 0x2526c1c,
0x400101aa5a002006ad0644, 0xa541ef000d5a00, 0x404301e082, 0x2a1546a86494817a2424, 0xa955a03dd2a01aeeab56424, 0x104a0b1c002c214, 0x521d8b3a3d61c, 0x154c95406aa4f482ba24214, 0xae8aa00a9f55986a135482b3aa10c, 0x4002e9eaaf34d52, 0x1908009325c, 0xa4349e46246c,
0x7450c00dd96804, 0xc84aa0809291c22b801, 0x3e000d743ca805, 0xa4349e42c6c, 0x2a992800aa4f482ba064214, 0x401524a986a13512d0aec, 0x8d5550a06a3644, 0xab5400c12080a0c, 0x15550a06a3644, 0xa459e42c6c, 0x1480642c6c, 0x80642c6c,
0x9b66ce9c, 0x655a50100f6a6404, 0x20000d6ac, 0xaa554a00216914504, 0x152cec80805aacce6aa0a450ac, 0x665210a133c2006aa2452c, 0x200087cca420a02006aa0a452c, 0x2e002000d6ac, 0x2d50a33c200069d0ac, 0x4001012005aadab47e353342a59ec, 0x4001012005aafb47e353342a59ec, 0xc825d01420007210aec,
0x200081d3250010035683210aec, 0x2a0e5cab451fa274d0aec, 0x200081cab250054a8fd4aa5742b210aec, 0x200081f764a002a93d20a8d9d50aec, 0x1904a6940000e44, 0xe940d380034152, 0x4001039564a00a952cbad483a0aec, 0x85aa020821e681424, 0x85aa02021e681424, 0x100785aa0021e681424, 0x400103ccaaccaa802859baa9164210c, 0xa7c2c2c6c,
0x194c94d2800001, 0x8250494a9d90003, 0x14c94085290a56640e0890aec, 0x7ec1e17f67994806, 0x8002074c940524a56640e0890aec, 0x23b9564a160896e, 0x8476a0d5064ab32f56ee84200, 0x94dd901c200, 0x800202400e555d7975a240ec, 0x148242c6c, 0x7cb03b924cec, 0x19557039937e3fc,
0x40000001eb957d0b324279ec, 0x8242c6c, 0x64be73ac2c65c, 0x292a4ea70a4cec, 0x64be69d42c0ec, 0x258d6419d4a81d57c, 0x5be69d42c0ec, 0x840393725c, 0x64be6ac2c0ec, 0x5be6ac2c0ec, 0x259e74b3a68c92c, 0x43e58f26c1c,
0x100007a81dd298c6e382, 0x5be6ac2c6c, 0x4b3c833a3c92c, 0x2b316a083, 0x967906451c92c, 0x5c36a0192ba957, 0x5be3e42c65c, 0x5be3e42c6c, 0xb7c1c2c6c, 0x25283f003, 0x12c1c2c6c, 0x100003e82153af8ee382,
0x3224632, 0xb458e42c0ec, 0xb43642c0ec, 0x20000000000c948001, 0x5a1b3a7246c, 0xb458e42c6c, 0xb43643246c, 0xb43642c6c, 0x168142c6c, 0x7425467d01957c, 0x102642c6c, 0x20042c6c,
0x814324d0c, 0x6d409d5613a51ec, 0x3e4a8d542c6c, 0x4002800017aa9dd2946e382, 0x458e42c6c, 0x3ef0642c59c, 0x3ef0642c6c, 0x4001e48b3a6346c, 0x3e49e42c6c, 0x3e3e42c6c, 0x100000000e3bc51cd0c, 0x43642c6c,
0x1015040c6c, 0x8142c6c, 0x3e36c1c, 0x642c6c, 0x42c6c, 0x4b3eb4b246c, 0x2ff392285f612fc, 0x3e48d4b246c, 0x1950b2a024809c, 0x8000ea7d6a84668412, 0xa540e01a954804, 0x8532020820f482424,
0x6c2a5550035a961552c80420c, 0x853202020f482424, 0x100785320020f482424, 0x332a591c025428645d04252, 0x2b554b753a9500ea002, 0x3732a555006abcaa42aaa9174ba12ec, 0x8ab22640003c52, 0x292806004325000, 0x212aaa80b42ea8b54824252, 0x1dd280e0802a5000, 0x1dd28e08002a5000, 0x292860004325000,
0x16fc82b361874baa0ec, 0x8006aa55436aa551412, 0x55322640416a9000, 0x23952aabc30d48e1552c804, 0x11caa85541040416aaa1000, 0x11caaaacaa8086a470aaa864d504, 0x15552c8f0305b4d05a4, 0x3372a55500d4daa42b249654a1d2ec, 0xdccafbaa80868554e552155508551412, 0x6542aaad505a02a3d4a9551ba52, 0x6e654aaa021a15539548555429552a943a52, 0x1b995f791e04ea5ee546821d2ec,
0x16fc82b361874a15bec, 0x4001655aa1f6a6452, 0x210003a9c95001, 0x49978600f482424, 0x65554aaa0200b55282424, 0x67555647040015282424, 0xceaaac843d87b48f528550424, 0x75e574dd540252fa90aa80ca97420c, 0xb7e4159b0c3affa2ec, 0x239550a8284a95470ac86401d2c, 0x5be4a8c0679d9c, 0x52578600003dd6,
0x7d666dd414254aa385643205dd2c, 0x5be4a8c53c0cac, 0x478006aa5543ea928412, 0x801dbe4a8c7940cac, 0x66542aaad15a02a3d4a9551ba52, 0x5be4a8c0679ec, 0x20005557b554372682, 0x805aeecaac3005aa409d2c, 0x239550ac8d0954ba642b21fedd2c, 0xeaaeeac17005a9409d6, 0x4619d900554ba642b3618467a1dd2c, 0x803aaacecbc3005aa952a03a0c,
0x472aa15050954ba642b24a87e1dd2c, 0x3aaba382000a9409d6, 0x7555a907da47a80a9d2c, 0x230ce806aaa85c0a8c067ac9c, 0x1186764015642e08546f0a1d3dc, 0x57765e186a470aa96401d6, 0xaeec8086a470aa96401d6, 0x11ccdba8284a95470ac86401d2c, 0x20051ccdba806a95470ac86401d2c, 0x5af24a8c067fc, 0x20012b553cb55423d4674, 0xb8000b503ea682,
0x85001d55ed550801, 0x159952cb45680a8f5282424, 0x2b32a5968080a8f5282424, 0x2b32a59006a96155282424, 0xb5e495180c0ec, 0xb5e495180c6c, 0x10001d4e4a846682, 0x11aaaa8554040416aaa1000, 0x4038641a801dd6, 0x11aaaa854504274327ac85a06c, 0x873b200ba193d66de1426c, 0xea5ba90dc01,
0x8e556dd4504256432f0ac85a06c, 0xb7c95180c6c, 0x17ac0244c, 0x7c95180c6c, 0x875180c6c, 0x54d7860001eba4, 0xae820202001eba4, 0x3a1534a02000fd0e, 0x2d52ce0000fd0e, 0xaa8406702d2000, 0x17a4d29c, 0x16ab4d36d143a000c24,
0xe83c301e082, 0xaa84095000030e, 0x5612643d21000, 0xb554a2dc0091b801, 0x64a06980005d0e, 0x1506524b800004, 0x429556986d143a000c24, 0x42555568ad143a000c24, 0x83504ff56e07, 0x408e1005, 0x10e08756e07, 0x15057756e07,
0x24ac2804, 0x8e67757756f2281, 0x2750c077281, 0x11ccb75dcd2e681, 0x5d6e582, 0x32b175dcd2e07, 0x427476991fcb80, 0x42137925dcd2ee04, 0x9656e903, 0x98610425d495e753, 0x100000000058d74ff804, 0x2b9175dcd2e07,
0x218baee6e37b387, 0x473babbae57b3e81, 0x218baee697b387, 0x100000000058d7ff804, 0x43175dcd2e087, 0x43175dcd2e07, 0x1175dcd2e07, 0x840849257ca6, 0x1d0941ce2b, 0x25186b332765d6ae980, 0x174c9436c82820, 0x400000000301080001,
0x20090434aa8075d2, 0x4b3eaf69f35739b25746e72, 0x8204d5cd2e07, 0x5a084d92a491, 0x2e3026ae69768e6, 0x857aef00, 0x23026ae69768e6, 0x43b02594a64a4af, 0x4604d5cd2e066, 0x8632e8771ca8e5, 0x4604d5cd2eb02, 0x10140000000342742760ab74ce5,
0x4604d5cd2e087, 0x4604d5cd2e07, 0x158c0b6e681, 0x204d5cd2e07, 0x1164efb33be392a855, 0x100000000058b325d0acfbec9574d3, 0x2102ee7bae087, 0x4205dcd2e087, 0x80000006cd976764a505c2b3, 0x205dcd2e087, 0x205dcd2e07, 0x97608743aaab00,
0x36975b6c0a1f, 0x3a14821593f59d3a640, 0x20965003, 0x108565003, 0x12eeef42b27eb3a7040, 0x3bb736550932a6e6500, 0x2dfb2a86742b2a6e700, 0x4bb02ee7ebb2700, 0xac2585ce17f05, 0x16fd95a6ae1d57f05, 0x19d552dd97dda061f, 0x33abf77659776abfac1f,
0x2001657f577640ea6, 0xece805ba5a3a65a9040, 0x4aa1628c2da002, 0x4d0c893075286a901644, 0x41d0056baaddac86d4dce52aa5040, 0x1d0056baaddac86d4dce52aa5040, 0x4bb02ee7ebaf00, 0x97605dcfc2f00, 0x9a4cc9a505, 0x1b0b9284361181, 0x1b2c19284323500, 0x4d9066743aaf00,
0x23680f4081, 0x10a05dcfc2f00, 0x10a05dcdef00, 0x4a0000000007d26775ed4ee16e8c0, 0x851eddcf46a05, 0x10a05dcf46a05, 0x400000000056804, 0x9ee01495ea6, 0x4f72e8542a15d125, 0x20000000000f06407c256, 0xafc121782, 0x22c00000001ba48ffe708956ab,
0x10a05dcf4607, 0x6c572e85433aba01, 0x10a05dcdfa01, 0x195571974b25db3e980, 0xe9205dcde07, 0x10a05dcde07, 0x205dcde07, 0x41010, 0xd86f6ab, 0x20d4016a6, 0x8080e4, 0x2039ab9806,
0x2a0800270, 0xb5400f63, 0xe967ec103, 0x10002ba3ea9ed00, 0xa85401c014c8a100, 0x4003d4fd551c200, 0x75a5051a001ed4, 0x2020c1e41002, 0x8329fd06, 0x200000000005d87b97, 0x10000000024292825d53907d, 0x134b63,
0x8485c306ba37, 0x3e0076a860c807, 0x100017b25c85d594, 0x1000ba3ea9ed0420, 0x11b41eed00, 0xea82c3f0, 0xcb8615505, 0x332a165ed, 0x3200026556286, 0x151aab1da7, 0x1d558100, 0xbcef85a6df31d2195,
0xafc1d9bdf3096e, 0x260000b2e81c00, 0xb540e3b82, 0xeb540e3a83, 0x80000000a91b3a60fcd8c3e, 0x200120000d3745b78764fd43e, 0x3ba0952d43e, 0x12e800631, 0x12e800530, 0x5ceb6d5b5b39fd1dc81, 0x74073b0543e, 0x1495ddaa779d8266bbe,
0x1495ddab79d8266bbe, 0x477549bfabcdbe67de, 0x75c1b990faf85e157ede, 0x10846a01c50e, 0x3bb617d9955f579d8fdc2e, 0x953b2101ea9d6, 0x16a95459096ad6b456, 0x2353b29d0425a92904a0, 0x80e534ae242456, 0x742bbba99d5325655774325dd956, 0xbda03d541a4, 0x238052900fdd6,
0x13aceecea99d65d655766ee4ba556, 0x3a7c813b042be, 0x743813b042be, 0x4000000000ddd674baa1d5403a52, 0x8206f04de3, 0x8000000004bebb95dd52795519af2ce, 0x200080007ace95dd52a3b49d8215b6e, 0x3aee577507c33b04c0ce, 0x94baeb29a083, 0x20bddef04ce7, 0x75dcaeea0813b04c0ce, 0x774aeea0813b04c0ce,
0x7f4e0813b045e, 0x42a5d50426fd04c4e, 0x4fa70426fd04c4e, 0x82294904ce7, 0x1000000002dbaa4a9baa557f546763f3ff6bb, 0x74e0813b045e, 0x5754a9484c165ac, 0x743813b045e, 0x46beeee60c2134c6c, 0x1043d06083, 0x75a2b92e15ec, 0x3abeeef3aee50aeeb54c6c,
0x1d5ac66fd04c4e, 0x3a1466fd04c4e, 0x7428c1d04c4e, 0x74073b045e, 0x3a142f53543e, 0x3a14f53543e, 0x5f4385a045bb, 0x5f4385a0543e, 0x7dc6e49e802, 0x741c132c5e, 0x675dcdfb1754a7, 0x128023c,
0x57a04a8e7552a0b, 0x12802e4, 0x15ebcd69bf45e, 0x57a16e732c5e, 0x3a16d32c5e, 0x57a01a9aad5bb, 0x26ea86daf5429bb, 0x46e5d50d5351d429bb, 0x8e740732c5bb, 0xaf40732c5bb, 0x205a8140ac, 0x11ac20ba04a0f,
0x2aab5ac83cfbaa4f, 0x4baa7aeaf9c87aa1cac, 0x5cba01532d40a9e, 0xaf40a332c5e, 0xaf40732c5e, 0x740732c5e, 0x20000000006372ea9dbe3ce7, 0x3a0432bf4eacea5, 0x100000000033574cebf4eacea5, 0x100000000034956552bf4eacea5, 0x20000000006372ea83f4acacea5, 0x54a5d50670acc84cea5,
0x74092c5e, 0x525d50a2acc84ce7, 0x80000000015614effa566467d2f, 0x100000000035f72ea83f4acc8ce66, 0xa94aa6ea7caa810adcbefcb, 0x3eba5d1ebaa09a4, 0xaaae975754b559505fe4, 0x815d4a400c56, 0x525d50f52cce2d, 0x36b9f4efad, 0x29f7d50f52d22d, 0xe80aa583,
0x11ce81259c0, 0x20000e92e8e3a932aba190ab, 0x10000757b52bb86ae8aad92ab, 0x24bfafef87, 0x10d80d555, 0x40001d33ba1aaa7f955dd552ab, 0x100007494a780c7, 0x40001d42b3a073e4947, 0x2a00006680641481, 0x10000750a9743555df2ad92ab, 0x15e81259c0, 0x13f80352d,
0x15a82f054126, 0x416a97401692, 0x13d4559b0a994a452, 0x200f5494801faa6, 0x101652a8e41002, 0x2ebaa5db2423306e7c0, 0x2ebaa5d06119973e3d, 0xa412150ad]

private def out4 := words4.map unpack

private def export4 : Nat := 0xcfdd8a81080c02d00208210c2018f7ffffffc06c1104004004028d881152bf7f49000000008040008c041100000922800008133008d10740680100a100000040

private def history5 := pick out4 export4 ++ history4

private def mask4 : Nat := 0x1c36fe00fe2afe00aa001800ba000000bc05d600ec07ee00000000001800104000054600fe07f60000007800003d818020445000026b922f0000000016a13ae0200400075486828820000002001af8400000f3d801a610220687448038603e043f6edf0d741c1db85d1c180401000a48cdc20081000103a1d005a0282d47a028c484006ef0bffa00a0401103feda9580793fbb6d9ad5347b5ef9c47a00a17edd7c0012d03435de40003ac4b17dff5c00100091a39d23821e841d8148dc86c0e862d810a98aac7f302a491670401b37422485c18000a340425a3d08000a12c8061ff800c2016582a41800142010182a59c8014201127050048000910341a0338f30100000000d1520501c4bdffe7edac49c7afffe7edbc7fffff7fffdff8b11ecee143a5002f9d5f4000009a411f170120d180c02009122e5d5d2e1b58f7400637040d606b475d1dd5f79f008e00580e9080b44006049a44288a013805c15fcf2fc610b01c64cb042c108425f40787f8c0beb3609140

private def hints4 : List Nat := [
0x15f2d62f17c182, 0xf1114048312ca, 0x3c4450f03ce048132ca, 0x88312222447, 0x1cd2e42085d4bcaab, 0x2264501b2b8, 0x44e28abd04c87d2d889, 0xc2865, 0x1ee3c44abb51fa3f8a1a82, 0x264b6c5444a1f, 0xcbd991ca, 0x4634a4ccd97201,
0x7e811c219fc1da128f5b42, 0x292520a28d0, 0x58f7228458a1a7b, 0x7e81a1f3c0067475506368, 0x7e8fb360, 0x1ea144280fd894, 0x3c317a74505368, 0x6f8e2b47, 0x1fa0718fa7e8fc47b, 0x8412a820, 0x7888a1eee6dcd144, 0x49c8fd27b71,
0x16b61409011bc0, 0x9852c314, 0x3f48fe75506368, 0x3f477675506333, 0xed094d3da622b, 0x914718fd31f, 0x2c7b80c2509cd3912c, 0x17416d9db1a4a, 0x7e811c218f91da12820b3f, 0x710507c91a347, 0x790491da12820b4c, 0x3f42b8f19203c24c897,
0x8fafd1e3b6338c061a41b7, 0x1e222924818128810f6bd1, 0xd91b19d5, 0x6f4dd35b, 0x34c7988b0e8bcd, 0x2519c579a7452136a, 0x1faca4, 0x6c6d89b21a9, 0x1a38dd, 0x115a3846c0c1ab25f, 0xf9e004aa, 0x4a082cb1939f6,
0x305959f5, 0x2e63dc8b01273440482863, 0x7b8f116e3f88080e, 0x1e22284ac6a1fae314193b, 0x5a4a6abc, 0x1ee3c40588011444e364c2, 0x1842ecab56c971, 0x2c857969, 0x3fc83062, 0x1fa0ea, 0x3d77425747ea97, 0x1e22288b91311caf078012,
0x788951faee1db81a, 0x764202184125d, 0x47c9011fb7b, 0x798910e8b6c, 0x9de8b4e2b4e, 0x1facf1, 0x3607a26d926b70, 0xdb1b59cb, 0x45c8e51b359, 0x23545ad61ac992, 0x24449adddbb19b, 0x49c91528377,
0x7907e864eeb0a, 0x7948b51734f, 0x7ea3705104a3d4d61a7a2e, 0xf27a4ef305, 0x2184125d, 0x910e8b6c, 0xa16da9b824e48adb1bb19f, 0x488934e8b766ea668d2b7a, 0x730e836f, 0x793640a5851dd, 0x282a4449adb1bb209, 0x21043ec1c3d261,
0x10d221cc9fc3b5f9bc6, 0x12224d398dd9b299a, 0x12224d398dd9bd19a, 0x6e1e1a35380d79ae991, 0x2283a50a139468863d8, 0x8410f30b, 0x1e983a61, 0x9e342e7cbc1, 0x14b67d3c145a7167cb4e, 0x13de7dd2e, 0x50a420c2182a5d, 0x14027f244,
0x49a730e8337, 0xee1d9138, 0x1ee3f47f063, 0x744e8372, 0x53d798714e2351, 0x796700dcb4c, 0x724e636a, 0x468d75aa194, 0xb1ee9d539928, 0x744d0bc4682714ca34c, 0x288f5094, 0xd75aa1b9,
0x90d26340, 0x30947cd99b1199, 0x700dcb55, 0xdd5bc199, 0x746a1b6c, 0x1529b6b6a798678e2bc4, 0x600bd888, 0x538a58b2, 0x630c48df, 0xa7d4f2dd550c2d53, 0x2584f92a, 0x28b5421642d,
0x14529b0b05942d, 0x54051222e953d108, 0xa194490c, 0x226446c9d931c3, 0x3f486cce21bc38, 0x1db3b4c618d264, 0x114110763974fa4889087e, 0x4a89307e, 0x1243a49689e, 0x883c4760a52dc33551051, 0x618c10af, 0x5bcc08af,
0x614c089e15e4d0ad884, 0x4a63e12a84e120c39891b1, 0x1f689511b586bc7b0cb327, 0x8dccb352, 0x46e7191d81c78af01b09a4, 0x1f8420e7, 0x4bc960bf13c5fc748b1, 0x5b8bfad6, 0x14fb324989587e, 0xa2c14, 0x2b8e85c8284b82d9, 0x4f01638a0c913,
0x15c89a69, 0x110788a80a2a6151173, 0x3b0240b5, 0x2a005a9f, 0x3c422299, 0xb156512b, 0x2ea12, 0x8951185c, 0x84c21fd8ba1a, 0xd21a51bf, 0x118a3a7e892128b39, 0x494992c5,
0x883c6d64170989d93491a, 0x8bc175621309a2e4, 0x883c48bdac, 0x8910d222f5d4a95d, 0x98d30b15, 0x1e0438c5cf207f, 0x25a424c64481e4, 0x45095d98, 0x2a081295, 0xb356595d, 0xa2946103, 0xc5044a11,
0xec05adab, 0x256498942cc, 0xac7c044c8badc, 0x44c8bad8, 0xb656c140, 0x3b87ba9d, 0x12005a9d, 0x43480007, 0x7c700e0b2a, 0xfd1dd1cd406cbd9da47, 0x197b3248e7fce7344, 0x904e6bbd,
0x1fa04347a8f11133f, 0x730e8330, 0x7aae44a34e8, 0xeb57f14e, 0x5e428c3b824080, 0x4e87223b824080, 0x2f06285c43d5bd02022c07, 0x58ca53ad, 0xae2083f1c7477, 0x15528c2e17f188, 0x5b63d49313985cb1c4e966, 0x3dc05880,
0x3025c0c4a9f1460296892b, 0x3b824080, 0x2d17204ac7fa6b, 0x1ee110780fe20225455955, 0x5985a230dfc042, 0xb69901252f2b6d55177, 0x30c0bc84107ae80c3, 0x185b0c97fc2e558ac2cf, 0x252226447bcf8325, 0xc718f1c1, 0x8610921a9f139123, 0xb1edc14b,
0x5a0b2a94, 0x17836df0946, 0xc5c568ab94e602ec4a33e1, 0x7bef846d2b0, 0x578a828d, 0xa689911324, 0xc91911bb, 0x7dcf609137ac8594229, 0x139fa1e6790750e90b0, 0x2484a2cd8d1b35, 0x51aa2d47156]

private def tags4 : Nat := 0x9f9d82a0601c43d00708310de818e7fffff78044530f10d004029d885252fffe49cfc062d483e046ed6f01000209238020cbb3b2c8f1d76af80103b10060a4c0

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid4 : mixedBlock 11 (pick history4 mask4) out4 tags4 hints4 = true := by decide +kernel

private theorem good5 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history5 :=
  extendExport a 11 mask4 export4 history4 out4 tags4 hints4 (good4 a hs) valid4

private def words5 : List Nat := [
0x23a8d5016a900, 0x2a052566c2804, 0x2ebaa5d0319973e3d, 0x2ebaa5d029973e3d, 0xe81259c0, 0x5c2fa0496fe54b, 0x1505ae0802, 0x816b2a2f4dd0292, 0x4c07840b9d06, 0x2002b2a51d299d06, 0x85656740eaa1eca9daaead, 0x67402a61caccdbbfad,
0x2e17d026572fe57, 0x54ba05d04a14d, 0x1748614d, 0x80325406168a92, 0x1241252a80e900, 0x5603ac8f092900, 0x8325406168a92, 0x22dc0aea940fb204252, 0x4040aea940fb204252, 0x5c2fa0496fe57, 0xd9a9fa4d, 0xb86b3a52d,
0x4efa09b507542a17, 0x9df40350856542a17, 0x2a0b08d403, 0xa8a9492a28152d, 0x5c2fa04cbb4a57, 0x8000000035d754ba293727d9d53b52d, 0x8000000035d754ba293727d9d5d52d, 0x2191f4081, 0x85952542ba4d, 0x2000000003ea83691e55abaaba4d, 0x2000000001aea97431d555abaaba4d, 0x2a080062,
0x9df4092ca57, 0x2b21857ea81, 0x4ea5d0c2bf54a7, 0x1d0ce86af9f54be0, 0x2142c293, 0xe815d52acfa82b2a954942c, 0x254854ba01614ec, 0xa42a55903ca4a14ec, 0x5754ab3e77ddaa9cc676a29c, 0x13be8125941, 0x1524306a14a0f, 0x175d4e86aa9aaf2e3c,
0x8565640126aea5, 0x8565640126ae7, 0x170a94c00e6ae7, 0x2ebaa5d0d55346e29c, 0x2ba9502ab9fee7, 0x2e17d07ab9f6ae4b, 0x9df41eae583, 0x9df41f6583, 0x1bd5f7d0b5732c6e2d, 0x20000000006c25d008552aa5d2ad, 0x40e1853f2e7, 0x2ebaa53b00a8642abee2d,
0x8000000003a54016e0f, 0x2ebaa5d00a846eabee0ad, 0x2ebaa5d00a86eabee0ad, 0x2ebaa5d00a92abee0ad, 0x2a080070, 0x13be812583, 0x54ba071d4c5d, 0x129401ed4, 0x54ba025540ed, 0x97403d183, 0x257d00d7546eabee2d, 0x2b2a94a07d5524a6,
0x200000001d2672953a07552a8520c, 0x80000000702550acee8e9dd552a84aa0c, 0x4b5d020007b26, 0x46ae85d03c200, 0xa854a6ea053557fb5dd4ed, 0x23c3201aa94dd6, 0x232d647e92902, 0x94aa52e8003, 0x4000000001a85764ec0a6aaf2f6a977d, 0x810095542aef4d, 0x81c30a5aa53, 0x40f4940355294a6,
0x40742ac81f3200, 0x27a94a07d55294a6, 0xa854a760153557fb5dd4ed, 0x10b0caa5d1f752104aa4, 0x400002d46a8003, 0x563ac01f2104, 0x5406aca474804, 0x20000001e06a85676547d5554cccc84aa4, 0x1254b3b2a0e4dd02, 0x542a5d00a9c856d46e2d, 0x20000000125a85674dd4c0aab666643b2a0c, 0x5c014cbc,
0x13c2eee0af74fa8c2, 0x4a9d0a03a37d2f, 0x85ddc0374fa8c2, 0x85f40374fa8c2, 0x257d00d74eeabee2d, 0x560e9401f2a02, 0x2a1529d8054e5436a94ed, 0xbf436bd54b54f596c93b22c, 0x542a5d00a9c8ced46e2d, 0x5bab584ab3ba13ee8de66cfb2a33, 0x75d57a1b5caa9a1e65b204, 0x400000003acb50ac9de84eb32baef336f6fb2a0c,
0x8000000070550ac9de84eb32baef336f6fb2a0c, 0x139c02a4a83, 0x10555d52e8f1a9c8f546e61d, 0x4000000001c0e03acecf, 0x1254b3b2a3ec806, 0x10be806e3a8c2, 0x10be8123a8c2, 0xbe8123a8c2, 0x4637d029abee7, 0x4219d0d3dc6e66, 0x4219d0d3dc6e7, 0x29d0072e952cf,
0x254e8054771bacecad, 0x80b294f20803a4, 0x740840849fadabec923ccca94a16, 0xbe81258c2, 0x4d0ae8105d2403c86, 0x8b020aa6f2b6afb263db6665674a12c, 0x19064a800007, 0x4359a50b6aac91c200, 0x150afbe84ee4eb390caad1, 0x12814ab3ba3a424a6, 0x32100f603cc806, 0x325008564ce3a75c083,
0xa9452542b3ba3ec83202, 0x10100132a500, 0x4758f52e81e556be17d, 0x460aa1593bd1f6577655fe17d, 0x2a15f7d140996556cd, 0x2a15f7d02996556cd, 0x2a08610802, 0x12542a5950721a54ec, 0x23402dd3b1fc0d4144c, 0x8d00b6575f3ea3d4144c, 0xcac124a80007, 0x101001321900,
0x54190810800001, 0x5552aaa10ba095403c806, 0xa9210a519d67cb2b27aabcc8a100, 0x10e4052ce80003, 0x4cb014b2b25ac8c9003, 0x8d071e42f9f5b92554144c, 0x11a069b85f3ea306554144c, 0x8d6102b8e42e55556c8fd5554508452c, 0x42fa1862fb741c, 0x11a01b79db6aae2410c924, 0x16e954b2ae241a92, 0x42fa1862fb47c,
0x41aa7f550b542be0, 0x85f4145f683, 0xa96c3505aa0a431d, 0x15b3ca559f504595294a0c, 0xa854ba305727af9d55dd, 0x150a97460867af9d55dd, 0x150a9741867af9d55dd, 0x15d52ac85ec87faa52, 0xa8953542a55550721d94844c, 0x542b76b20e43b2af79d52ec, 0xabdadde8fb2bbb2af79d52d9c, 0x150a974af0cf5e555dd,
0xa855d6e541c86cd555ee54ec, 0x1580d50401ca2c, 0x10be828a583, 0x10be812583, 0xbe812583, 0x8dc0395d50ad, 0x1d0654b4af9bd64aa2d, 0x3a1820f52a53, 0x22ce9763b1754a7, 0x5f7766542b2adafefac12, 0x17ddd995086b551646e7, 0x4c2fefaa0132d22d,
0x13adab72, 0x3a36457e83, 0xa94baa3c97cdbe555dd, 0xafb9754792f9b7caa2d, 0x9b6a2accad, 0x15d055e11a565294cf, 0xaae82a3c8d2aaa554eecad, 0x57dcbaa3c97cdbe676cd, 0x2e00eecf, 0xe8610a85bea65ed, 0xa5cd2ad, 0x4d75577ecad,
0x4d06932e3f1f, 0x54ca30aa6d36bad95f76acb, 0x746c9425851, 0x746c942583, 0x2000000000692e9727f2d2b2, 0xa4106de904ce7, 0x746c8a583, 0x7469a583, 0x3b67706d32d212ab, 0xceddea99ead32c6e2d, 0xfbddea9a4ead32d22d, 0x1f72ea9a7e4132d22d,
0x3ee5d531e4132d22d, 0x2bee5d5264132d22d, 0x224244c, 0x200120000dd3f4f2d42f, 0x3a938692ca5c, 0x75270d25941, 0x1d3d64f2d7c12, 0xe9eaaa796be7b, 0x107823d41a4, 0x4256fba5d5312a2e832a4, 0x8001e0208208003, 0x3a93abd2580b,
0x3a93abd2583, 0x3a95bd2583, 0x1480614d, 0x1529400592dc, 0x2feeb6683, 0x752b0e583, 0x1140e3c, 0x40000f72ebcbe532d27, 0x525d749752063c, 0xafb9754d3efae132d27, 0xea402583, 0xe8114a580b,
0xe8112580b, 0xe81052583, 0x15f72eca47ae132d229c, 0x292eca439663ce9c, 0x1d067d2965ddc, 0x1d0f64196a0fbf, 0x740292c7c, 0x15f72eaaa746732cce2ab, 0x8080860, 0x3a2ce92c7f1, 0x132c2a4ab, 0xe805258e0,
0x2372ea92e1996a630ecab, 0xe8052583, 0xe812583, 0x2a49f84c94ee5d5d1, 0x54107e607d2f, 0xa9f40653030ecd, 0xaf40653030ecd, 0x100006a083f2926b592cb, 0x15e80ca6061d1, 0xe80ca6061d1, 0x1d05f2981efbf, 0x3a0be53035bf,
0x7417ca60617, 0x741f4ef030, 0x33a04e9906dca0f, 0x8a07d2f, 0x2a000069f72ce19b3cba1, 0x3a2d955ea132475b2, 0xe80ca60617, 0x3a0fa7b127, 0x7406a3b127, 0x1b305f3b24256af, 0x174b54104d4481b, 0x674067b28a0f,
0xa820fcc0e0f, 0x84f0da55a63d5d1, 0x26b83be09772cb, 0xe80ce0610f, 0xe80ce0617, 0x252a4949741c484, 0x254929d9d7eb42484, 0x22aa7675fad093ab256, 0x8790ce8f74d25a92, 0x1f7d013dbd237, 0xaf469dc2037, 0x864481214d,
0x9a38324217b4d, 0x15e80dc2037, 0x150000335ddce7e59592b42150aab, 0xa800018eeeef3ecac95a17b50aab, 0x12542b3ba3e81292, 0x15e80ce037, 0x40003f45797c0a152d, 0x6f457866037b50aab, 0xe80ce037, 0x6f53af0c02a12aab, 0xacba01e91cb, 0xdea9740402a6b,
0x1598f4041435b, 0xbe80ce342, 0x54107e52dc2aa5, 0x5f417ce2c51, 0x7df417ce2c3, 0x14e9c024cb, 0xfbe80ce2c3, 0x26802d20, 0xbe80ce067, 0x204a856746a0021dd2, 0x12542b3ba00bdd2, 0x40401d54b9bf00,
0xf83f001793f92faea12f, 0x4001a5a85675613864edbd9ebf, 0x17d019c00, 0x95f546ed9e1efb, 0x1d39fe76484ad1, 0xac96a3b02, 0x14c840204ad1, 0x11bfbeab4138ec7aa0eb, 0x8d614acd8ad7791eecf, 0x1d019c00, 0x2ee1096b4ad1, 0xce9c3020f1,
0xe9c302d031, 0xe9c06d031, 0xe9c060f1, 0x10b2aa041e4002, 0x4a0549741c484, 0x177861480005, 0x25ecaece8c12864333255d6, 0x15801820a264a6, 0x10384a0e264a16, 0x21742ea4a0e26456, 0xecaece8c12864333255d6, 0x87015e824321431,
0x24a4949820a264a6, 0x57a2e4fe6f011, 0x4b01d95d9d1822c83255d6, 0x8036ce059064a16, 0x10101d95d9d1822c83255d6, 0x10384a07264a16, 0xaf45c8f27011, 0xa4a4ac899d300, 0xaf459ef011, 0x15e81327011, 0x15e812f011, 0x2551aaabf28d692f,
0xfae5fd5d694d, 0x405766b01f38fb1, 0x572ab4b42a3543, 0xaecd603e7091, 0x473a72b9d5702, 0x57ad1fe7091, 0xaf417e7091, 0x4772657ebfb239dd0aad, 0x15e8120f1, 0xa5522b4c74d, 0x742aca8003d6, 0x1010ef59528e9505d95d6,
0x2354606b291d213b2a4, 0x10109d59528e9505d95d6, 0xe8120f1, 0x37abefa2beede5ecfb, 0x5e394d86a02aee0b, 0x64a2c0990a802, 0x5e069740f2084, 0x5a68d59dd1d2925a92, 0x81eb3ba3a41085a92, 0x40374a0591a6, 0x214a490001c0, 0x40795959d19536706c6732,
0x94a0590ce8003, 0x148402b219d19642a1ba192, 0x14802b219d19642a1ba192, 0x149e3d6523a52aa1900, 0x3e5c94034a802, 0x16ba983702056, 0x16ba98902056, 0x16ba9812056, 0x574aa92ba6d6de4e1aa9ff, 0x12402b219592f412d6, 0xd8164016d92, 0xd80164016d92,
0x20f839322c29242d92, 0xf8ab21e543452, 0x1012b219591a5429242d92, 0x2e3777d1cf695536, 0x16d9812056, 0x2db302400, 0x152d63d1d44aabbad, 0xa9566d6f1d46abdab, 0x2dd02400, 0x1551409d7d54ab376d52d, 0x6746e4c9d7d54ab377a152d, 0x19d5f7d1e9242d92,
0x19d5f7d1e924d92, 0x27ea5d14a635505aa71d, 0x10000753f52e879f24ba4ab, 0x80003a9fa97453aadaa9566c6a71ab, 0x9f4037906a71d, 0xa822bc162b, 0x41d4ba07905a92, 0x3ba02ae5f929ef41, 0x6cc0992456, 0x74037906b1d, 0x27a95b0ba4f, 0x7403716b1d,
0x740916b1d, 0x12afbe8f4dbc2d92, 0x9a05670a9a157, 0x8082128657c500292, 0xe812056, 0x40409574df5dd2a2afd831bfb, 0x1010255f7d77aed556ef471bfb, 0x2fea727935bc0b2b, 0x12bcaadafb51a0bfb, 0x80822a540368a92, 0x20204afa1d6aeaab77b67bfb, 0xbe813204,
0x17d02400, 0xe93e09416a53, 0x8000000001fbba155056b6555082a153, 0x16a801c0, 0x1d02400, 0x980000000000181, 0x9c07c8755002, 0x40402aaa802, 0x12ca1a097404380, 0x4002aaa802, 0x26940, 0x954902a8b5004,
0x1590542a3e404, 0x5c04c847550082, 0x10eaa01e5404e, 0x407c847550082, 0x47c847550082, 0xea95ce15, 0x8094d28001, 0x10aca1a09741c080, 0x17786a487, 0x179b6cad57ef01, 0x200e423ccc802, 0xbbdaef06,
0x13529555baa426cecb, 0x82a4a52574e6, 0x2364ff531942baee3, 0x8d94942a6384e6, 0x1054942a67084e6, 0x1054942a6384e6, 0x3601c29501, 0x1000000004800c802, 0xa80a8d59003c20, 0xb9a52801c292, 0x8565eb9007, 0x921641a7fa1,
0x135426a84b50002, 0x261d5403ac8002, 0x7c00054a8392426, 0x6401b32aa486556da06e6, 0x10810ca5c2305, 0x200005858a171e8ca2, 0x216bb0ea4957, 0xb470b74081, 0x5e6943eb281, 0x12e816a2c83, 0x200000340003e7741007a2, 0xb6c9281,
0x219545ac8022, 0x24c86754903c50, 0x4607aa8b5d000, 0x451ccab1dcdddcb2b2975d, 0x940a9280f400, 0x119e300001d4, 0x1060216c228002, 0x109401a15, 0x1d1e4ab, 0x8ea15d6ab, 0x4039640f937420, 0xf9295000f420,
0xb803c8035906, 0x4000f016a80003, 0x149401632f, 0x100000002476, 0x32a50d554682495, 0x6543c8018795, 0x20ae5557402495, 0x20eadcaab800b5, 0x2086e66403fd4c0, 0x410e478b0495, 0x1750c2b2b21d6f0c2370ab, 0x1750c2aaab205c4ba8aa370ab,
0x75ea3541, 0x5d432943da49060, 0xe85d06, 0x855544aa981614d, 0x5d430aaae81734abd5d533ab, 0x2a5344d8461d54d, 0x8b254955740b527420, 0x521597b0aaaac8355599b1ac9a11f, 0x5d536155559026d6acac7e60, 0xbaa6c2aaab204da0cac7e60, 0x4159f5000d5, 0x82b3e00015,
0xd9c4aa8007, 0x10a8083c0, 0x10000001a0d94aa49c8f928c0, 0xdcacb3a6dd81ae0, 0x1b557ade43ca84214d, 0x194dbcdaae83121420, 0xfdaae839355f43aa14d, 0xea6ca3c3c133d, 0x20dfdaae830035, 0x82b2000f5, 0xceac480995, 0x1795472803e1,
0x11552382c375, 0x492a94a015dd6ab, 0x92a0355a4ab, 0x139d5800195, 0x6448e04b556b, 0x800037b95085270763d5d54ab, 0x5ee57541ee8f6975d50cab, 0x8655654058395]

private def out5 := words5.map unpack

private def export5 : Nat := 0x9fa0326f80ffffdfffe3f7df7a004060102c104716010200280400a0400801008000500054504001d1102008000b4024500020208500842d000001088cc36243

private def history6 := pick out5 export5 ++ history5

private def mask5 : Nat := 0xc602ba0002001e35b804b8001a000000fe00fe0528022c0000000000180654c0d8000a00ea02b20012001800003df7800000000000008d2a120010002d60faeb00140003d02707804010823dc0308084048823dc02a184790082080000000100000521c000510000a188d0200a16c02fae38c191683ff905fa81a1689ffc0018c40000000000380080601d0be0b085a1003ff379ba54b161a401eff240b062bf7c003a45347bf044003ac13577f65c00001118960820005a81808529a71e65c81803479a31e67c00084401140000264444485980d200444c44e718052200e00000400000014f926cd500060004f907cdda006200880050c00100000402f1800a00000457d3000203051e6f33fc7a4b51967fffbe7edbd7fd73f5f7b5af8b91fdef182a5002dbe5560210c88080225036cf901aa64831220157e769fcffd501e152505602d761537bce433000000400000b1b100002018c47c0000811dc35fda2f4200400001000000000080000002094202a5020800dfefaffbbc50b277864012020002c202012

private def hints5 : List Nat := [
0x7c0f8b7b, 0xc057aa24, 0x500a22c9, 0x22d388c19841f6, 0x7e4fb083, 0x7d2c217da23, 0x2b256a48497251, 0x48497251, 0x3f47c4e2301, 0xc05819f0, 0x7c115308, 0x3d4778d82e5,
0x7a4f5b7b5ce73cd937d, 0x4949f253, 0x48c94c9c808, 0x538a6b6f, 0xd91b7835, 0x278ff1ff0872d253cb426a, 0x28a5a4b4294, 0x51a9a948157, 0x1001f3bc6802528b3b63, 0x804d91b795b, 0x1e21687d27d, 0x51ca50a8,
0xdd739ab, 0x8167a4ee88a, 0x15c8b20b050de5bca, 0xc521ea2543107, 0x411214a184310f, 0x5dcbac12, 0x15c80e18703c85087, 0x10e22a21c358e6, 0x590c3796428a1887, 0x161e541d80906a0e126, 0x28812, 0x8430108e2b256a4b88ca4d,
0x21a41887286, 0x10860224d4984b099ab2, 0x4b099ab2, 0x1ea37eb9c499e9, 0x428852bb16fa0a, 0x740e930f, 0x2a5bd1f7, 0x1e936a310581e1, 0x78509aec, 0x5d0b9d6e18d, 0x4a03b47fb42, 0x21c358e6,
0x1f43a4c10551f9, 0xbb2161e9, 0xf0c28, 0x3a674edcdd43a9, 0x7e4fa8de, 0xc217da23, 0x86077d06ae2, 0xa43d156, 0x11e2edaf90a29221c3e155, 0x5ecb7180564ad61392e, 0x7e4fc31a, 0xab95b972,
0x870d61f1e5943, 0x86083509ae2, 0x2fe6095a0f77ae2186290a, 0xc31586284f768acd58921, 0x39c8b91ab03, 0xc01949ef, 0x34e690d4b2d, 0x23f4780103fa02, 0x10ed821d2, 0x8350731d, 0x21dafe6125c8fd2b6, 0x21820d426bb18b9e8,
0x1e73d2774f8446, 0x39e148de46684a71cda30b, 0xad3e7, 0x378606b106ae3, 0xd620463eb9190a3e, 0x8dab596c176, 0x690d4b24, 0x774f843a, 0x194844, 0x48e2898ce315, 0xc8d931a3, 0x23a23c4741fd911a3,
0x87507c6e, 0x8350a46e, 0x3ba148f22d6418c7d90a3e, 0xdd71a0c, 0x7a8a17762395194a, 0xe348636f6645c887a82, 0x2330521cefc57c1c1, 0x2a57d9fc384fc57fa26, 0x748e12fb, 0x7c074548a7272, 0x50035b5f, 0xbb6be528a8828,
0x41c85045, 0x8200c94244, 0x4c568ad87a586550ac2a4, 0x49a65e534a72c5, 0x1f03d156, 0xad8ca0043fc90803, 0x4b890a4d, 0x1265220ff, 0x1cc7fa47, 0x36b6c0544a4825, 0xe08a482a4ec1b0b92b7, 0x958b356394a,
0x5dcad, 0x1f44007f872, 0x1d184d43c14902375, 0x1d3375, 0xad077, 0x30943100, 0x764d8ae295, 0x510a1029, 0x257cbf184e502581d, 0x61238ac9b5803, 0x91925924, 0x46b0f8508a1ac9,
0x510a107c, 0xd3d6305240ab5d719dc, 0x2024d5, 0x1582a6d464e90d, 0xdf17c1ee, 0x4ee4622157b9ed, 0x8610dade3b6310581b0, 0x2d440cbb, 0xe4976a305d969, 0x8606c109aec, 0x39497651165035, 0x2885087203a69ab280494d,
0x3524f2588bacf4, 0x44c842784f45d487886, 0x4fc3ca10c049fcb2563cbb, 0x544b1260, 0x89873, 0x1e1d146cc21821c3, 0x8606bcd82ec, 0x49a332a1, 0x12c83b931b0345eb8f7, 0x600b717b0413995317f, 0x4ec982a4, 0x10caa9eb8f7,
0x15597f10caa5eb8f7, 0xc3988235, 0xc117c1ee, 0x678cd318, 0x7b8e909e, 0x37e6e0ee2dd, 0x6fc7b8e52fa, 0x29037c, 0x16d39474870083, 0xa4ec11be22e3d2df849a14, 0x1bf3703116e9db, 0xaed5212b,
0x971216700699794e, 0x5fc3cb4b, 0x2985386581a, 0xa659791f, 0xbb1749b5, 0x2e1bd856c3e1d9ce, 0x12d69e53d5c0b756f996, 0x1e49fdc618229ad2d34916, 0x41481104b0a, 0x7e4f6af8, 0x1b9db414301761b0, 0x1ec3eabe21d9c4,
0xa7f34cbd96e300382a19c4, 0x6363f5d1b0c, 0x5f4be44299f, 0x4703ba37a1d9f1, 0x87911b0a, 0xa928a4e4af6, 0x6c8db0b0, 0x724e2885, 0x20440cb696c9b2, 0x284544a927466c4308f8d2, 0xff1fd94a176e380d11f, 0x27d1e00a843943,
0x7a4ed837, 0x1a50e123e590a42a3, 0x508b115d4d6051eb054, 0x33666e520ac0bb, 0x114244d80c4152868cd8bc, 0x8a1226c0f88a9, 0xa514729c22566168, 0x78013, 0x1e13c3, 0x8bd16085, 0x81902a044408790fb11, 0xbc5c61d4,
0x1d1d80, 0x78018, 0x2f45ba16, 0x1762b1d18ea1d684916370, 0x45f5fd77098, 0x4408787db11, 0x116586, 0x8490b04a, 0x969240ff, 0x1d1b71, 0xbc6c09fb, 0x544b1a9d,
0x43e89d132ee, 0x49c9ad8d, 0x2a34e047e84247, 0x2304b97c, 0x102bc9, 0xbb0549b9, 0x6c0df2e7, 0xb3d68169, 0x2005b10c, 0xdfdc023b, 0x8e11bb2c, 0x75d01ad4,
0x27ada14891b, 0x480c, 0x9d1575f4c3aa8, 0x614b7866, 0x292500a3290, 0x40a818772e1, 0x5c8ab08e840d6aea, 0x8a515305, 0x2bd811fc, 0xee7466cce330b, 0x74690d1cb81, 0x3153d8f3,
0x27e48092a46, 0x9166793b, 0x3a672cfcb09, 0x6e4e02eb, 0x7d8fc08d, 0x3a674ec49d43a9, 0xa104a117, 0xb613dda39e, 0x78cf1347, 0x3b9a3b881ee81dec3d9, 0x560acb3a, 0x3856c86bd0cae7,
0x1342a0574b1016, 0x2ce59e538b4268, 0x7792e7a42f9aacbb, 0x603783a672cfc307, 0x2d04518e, 0x2ac480d6, 0x1038d677cb354715e, 0x35559a6bd0caed, 0xf440ca026696a, 0x306621ab049, 0x13704b7262e9b25b1, 0xae0495b1,
0x192e29c412e]

private def tags5 : Nat := 0x1648f06f22fff7b97fc1dfffea20c4e020ae197f36150b93b8478ea0ed196540801040815c507121f711a210d67bfc7ed251a032973eeebd34174d0fcccfe3c3

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid5 : mixedBlock 11 (pick history5 mask5) out5 tags5 hints5 = true := by decide +kernel

private theorem good6 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history6 :=
  extendExport a 11 mask5 export5 history5 out5 tags5 hints5 (good5 a hs) valid5

private def words6 : List Nat := [
0x10372ab2a29a37287e60, 0xbdcaea8ab72f51aa14d, 0x3678ff40a76d, 0x1252480824ab, 0x206e55654016983e60, 0x12dee5565403587e60, 0x25865565400d95, 0x655555664aa377417754ab, 0x4a1e50b2f, 0x22e555665be05eff31f, 0x1172ab2b2d00995, 0x4591d400d95,
0x36b2b23830ee842190d, 0x2555d1c21ffe84214d, 0xcfa947058195, 0x148614d, 0x36b2b2389043d533d, 0x2000000000759590f60ce92ba0b, 0xcfa94700b95, 0x1000000006b2b2481dea7e1, 0x1000000026d65649f06154c0, 0x9ec1e96d, 0x2b217ed2ab7b6d5d6d, 0x6d642f8659123,
0x1167d4a1ec7551da420, 0x4591c04128d95, 0x4591c012aa4195, 0x2b217e43bd1d41, 0x4591c012b4195, 0x1724614d, 0x8b238020195, 0x4000008bb6aaab2487d13e60, 0x8b23800195, 0x42bb24f932065, 0x10caac98fe4c8d7573ab, 0x847015f940,
0x32195590e4c8b95d0ab, 0x267955907c8b95d0ab, 0x26f55907c8b95d0ab, 0x19d589005, 0x4950761492195d0ab, 0x4952e4192195d0ab, 0x3e5757b5995bb6e921fb0d, 0x21cfdaaca8be4d89fb0d, 0x22ceac1e0690d, 0x800000000038543081a70ab, 0x32195590e4d9295d0ab, 0x7d3e35d,
0x4591c1e0690d, 0xccc89005, 0x40000096195591d21c8995d0ab, 0x100002dcb0caac8e93ac9cb3b770ab, 0x8000012c32ab23a4301fb0d, 0x295591c360b8c9f570d, 0x9c21bf1b8bf53d, 0x194aac98b6f60b961f570d, 0x13c64ab, 0x3295591c360b8b3d570d, 0x10e432ab238b01fb0d, 0x200000001a57493db1cbd5f5d,
0xa554063ab424ab, 0x219559f5a4101fb0d, 0x407554df03420, 0x2000073b8ba1d5951ca65412eab420, 0x20000768ba1d5951ca65412eab420, 0x4000009619559f5a8c30195d0ab, 0x459f4800290d, 0x54a2afda76c75d6d, 0xa54a4bcabf4dcc75f5d, 0x14a94953006, 0xa54a4bcabfdcc75f5d, 0x149565906,
0x2d032aaa0f40dd4, 0x4b4aacaa83e59cb3d570d, 0x10b2a9480001, 0x82d521695006, 0x21cb8d565541b52ffcc613d51f, 0x87295595507cb013d570d, 0x439fb559517cb01f570d, 0x29559907cb015b750d, 0x25a5555554b5283773613d750d, 0x4394aacaa83e3a8d5f750d, 0x542c1a8b5d000, 0x1003aa80655506,
0x4394aacaa83e58d5f750d, 0xaa82e404, 0x4b4aaaaaa83ed0da13d750d, 0x87295595507cb01f750d, 0x26000000000001006, 0x980000000000804, 0x439fb559517cb01fb0d, 0x82ab2ba709604292b, 0x10e8f4081, 0x56b697807, 0x8b23800290d, 0x4f6ab2a184b03aa92b,
0x8002e7ed5654309af99d595d2b, 0x12545506a0ea3, 0xb9f545fd2ca1d5555d50b, 0x4000f2955950059d5555d2b, 0x8b23800295, 0x22ceac03cb5, 0xea800f615, 0xdb4772d, 0x5a0793ed7, 0xcffa8fd794b32d50d, 0x10000000001e2aa47d2d9aa95952b, 0xa6655416a3084191,
0xb85590006aa02, 0x10252aba7ae97400, 0x80969559550fd38427750d, 0x263cc00727470dd, 0x98cd318000da2, 0xf800a9e104200, 0x43d4fd504200, 0x22c8e07d1d675, 0x4591c031d675, 0x8b238060275, 0x16ea9eba198372777, 0x4685e54ea0e2,
0x545aac04555, 0x5e097401ea102, 0x10000025fdaaca9eba187727755, 0x8000012fed5654f5d95a9ada5212b, 0x10e7ed5654f549d4199bdb5, 0x8213f6ab2a7aca94106, 0x10e7ed5654f53cd9bd755, 0x8b23800675, 0x16ea813d05e1dd594b, 0x55ff7429dd0d97, 0x8e684000da12, 0x1010c000da12,
0x202ed02a14b8415951a12, 0x204a55754b5d000, 0x80862aca852faa0ac94d7572, 0x10e7ed5654afd3d9ef7572, 0xa877143aa0b, 0x540a4a80f400, 0x439fb559507a1e5b755, 0x873f6ab2a0c165b755, 0x8b2380095, 0x524a4d2520ccb, 0x4000b51aa080003, 0x15a8d516a28002,
0x6452c9400591e, 0x1dd4ec92a139d2ae8004, 0x6452c9400597, 0x1d50ee1462, 0x115dcc165b77, 0x12864802, 0x54aa4cea84a73aa10004, 0x10002dc5bbc01ea02, 0x158ad1562a8002, 0x128b25154ca2a8002, 0x190932107e01, 0x1501378631,
0x54aa52954fca73aa10004, 0xa98f64aa7e539d50aea8002, 0xd943b91, 0x10003ca6b800ee804, 0x2929a63080001, 0x643219990cb4e420004, 0x10000001a19fbdaa85c550e6022, 0x1378631, 0x129608022, 0x179500a2, 0x15502ef251552fb5, 0x52abaa0e9ac05e2,
0x2a18007b5, 0xc9e0e9ac05e2, 0x32aad3424a5215, 0x2684f2181, 0x1556adcec22b5e2, 0x573617abde2, 0xc9e69ac05e2, 0x54aff5802, 0xc9e6982de2, 0xc8955002c20, 0x1039559592f41596a420, 0xc819955d92f41596a420,
0x2abe9f5cb89b0ea0, 0x52a50eaca8c103420, 0x961d595183a2c85d5d2, 0x10caacfc8ff4d01556, 0x219559f91f8901556, 0x643e54c7aa5e2, 0x865564f57ee29eda3b5, 0x12774c2106, 0x49dd5ac75d, 0x8655649f2402a0, 0x921955938e5c4b9adea0, 0x643e54c7b5e2,
0xc87e9a40de2, 0x7564c00bde2, 0x12c816a307, 0x94a36540e53d, 0xc82cd206f96, 0x8640fb02191, 0x430aaaac9c21f29dcdc7b7f1, 0x19059a40de2, 0x2955973cd62b5e2, 0x1905982de2, 0x494aacae86a35d2fb91, 0x467aa8b5d000,
0x33ab0e35d2fb5, 0x80009d2860f0016, 0x10000028000793f6aba7ae81056, 0x200000500003c5548001, 0x361ed20cc80a505, 0x1b0eea255654f08170e2, 0x1000072f6ca4aa8005, 0x656c0a4a8007, 0xae80183011a2, 0x1912e1292aa5ae811a2, 0x151a736654f08170e2, 0x1929a62d4a90b80f373,
0x841cc80a505, 0x6cdc7eb7b59bdbccaddc840dc13b9bed, 0xb800078080003, 0x1b371faded66f6f32aaf7332e35cba77373, 0xebbb9ee7e533aacaab8e65c6b87736, 0x656ca4a8007, 0x5c2533aacaabae4d46b87736, 0xae8183011a2, 0xb4002775e6022, 0x4e533aacaabae4d46b87736, 0xcf9634a6654551250e2, 0x376a498c324a8007,
0x19f7ebe8dcc755055c0caa8d77, 0xcfbf5f46e63aae955c20ea8d77, 0x179058ea287b03736, 0xbac8dcc75506d740b87736, 0x67561c6ba5e2, 0x67561c6bde2, 0x100004e862ea8fd000, 0x1b3d9e99559d1d745d705, 0xbae95ad4eacac8003, 0x22414caacac8ebb2dd70e2, 0x2a301ab23a491a2, 0x10e7d2a7aa4570e2,
0x4c4b85ddc72ab2b203b81d7, 0x224e31caacac8ebb24b8777, 0x5f4b39b32b23864970e2, 0x74b39aab2b23864970e2, 0x4e31caacac8ebb24b8777, 0x1093f1545ae81d02, 0x8aabe9516d740b8777, 0x4a70caaca9eba2eb8777, 0xcc80a6305, 0x2000006a50eaca83d000, 0xc8e1c6bde2, 0xb8b0972aae5ab815d70e2,
0xb8b0972aae72ab85d70e2, 0x11a1729f9baabbdae4d4f318796, 0x21729f9baabbdae4d40eb8796, 0x1fb383f1655755332e5bc8f97, 0x3f6717422caaeaa665cb718777, 0x15196728655755332e6aeb8777, 0x11a729fcaabbd8aa94eb8777, 0x24a55754b5d000, 0xb8b1932aba7aa4e630e2, 0x5c2b8c9d516bb2d97862, 0x2e15c64caa8b5d94aeb8777, 0x2e2c5caabb9ea94eb8777,
0x8000014000039fcaabb9ea94eb8777, 0x10000240ad55dd55b696dce87, 0x200004815aabbaa8ebaaaa91e8523, 0x200005d87955d91d765b202, 0x20042abaa5aea82540, 0x4f1caaeaa8ea94cd8796, 0x15515c1812de2, 0x8b2a10374754, 0x4b0caaaca85e1fa9f6, 0x100007027e1773d7655336dfd91d, 0x10aa809905, 0x10a8540094d,
0x9bc85dc182d431ab, 0x9bc85dc182d42ab, 0x12a80009c, 0x95401e1d, 0x9f85dc183c31d, 0x27e177140dfd5d, 0x158eb00001d4, 0x27e17716c00edead, 0x52abaa0e982de2, 0x4fc2ee280bd3ad, 0x808000add4, 0xfc8121550005,
0x3633c62, 0x15e82aa0d40197f6, 0x2e02b656470c804, 0x80a75b2b23a412e5, 0x3ad55591d5420197f6, 0xe855565a0025, 0xfe855565a0072, 0x20000058000fd6aa84004b4, 0x1dd0aaeaa9458970dabaab, 0x54ba07345d, 0x7656402e83, 0x203e74b5080152,
0x3209055640e48452, 0x2506867401692, 0x3af6aab2d01a4b, 0x15f013d45a92484, 0x800ebe027aaa83502081b, 0x8c05ebaaab2d0161cb, 0x10175ed5565a002b, 0x7456ad9c016ab, 0x1307e9401fa92, 0x82025dd0ac8a00e40, 0x20e5dd0ac8a00e40, 0x75ed5565a002b,
0x203e855565a002b, 0xe855565a002b, 0x104a42aab2d01e2c, 0x2b250e005, 0x80fbaaaab2d003ec, 0x80e77aaabad003ec, 0x41eb2aabad003ec, 0x277aaabad003ec, 0x400035c00390a802, 0x2506867416902, 0x5c12baa16db4126, 0x2aa060156406c,
0x5544c9b3a5cc806, 0x4ef55575a001c, 0x104018542d3f400, 0x155cfad5df742a192c99e1481c, 0x6cc66fbee952f00a2c, 0x8177876558a3d01791c66, 0xea81d50ee05, 0x8e17876558a3d01791c66, 0x3e700ea842df006, 0x23875573f61577d3b0abdc964cf70f43c, 0x3aa3939e5df4ec2a7e6e5930a02c, 0x1fb0cc85ec1092ad2aab01,
0x3f61990bd820ab3abf1ad42137f, 0x3aab38afa76baa7e6b932802c, 0x4e539dff75492ab9c0e6c, 0x4b096e0007b22c, 0x42b16fa76b2aa16db406c, 0x290ca0d21, 0x5eaaabae3a8495c2d555812ad, 0x1d08173f421, 0x5eaaa171d4154aa61054fd7b2f, 0xaaad24af, 0x4000b34a4a80003, 0x80e684da108002,
0x199033205e40002, 0x10eaa01d64006c, 0xeec801a53, 0x97400ef1, 0x2501ee4, 0x2501e3c, 0x9af6ab, 0x11dc2120a5427, 0x170000077fabddd8a6ed, 0x12861bf502ab, 0x200000a49406950dfed, 0x40000149280d2a14ed,
0x1001c2a53, 0x800355953d55554e286, 0x5555554a35595553e86476ab, 0x4aa49549001a802, 0x169575a550016a1ad6, 0x150400c12a0a802, 0xc874dcdd54e006caca82a12ad6, 0x2a90b0e0016956, 0xa43806bba01a956, 0x52a9d0a020016956, 0x2129bab490ddb5dd4a82a1a956, 0x802f6d56655656463550ca8642a5553b,
0x85800d92aea087c32db, 0xa800c8692af6c86, 0x2001764b528e102, 0x5b2ba023434957b64a95d0, 0x4b6ab2aaaa526ee4d39aaebab, 0x3aa5d01924a073aa15002, 0x364940c90804, 0x1d5318405b96199d50ae804, 0x134270034a90802, 0x745680aa073a9002, 0x209560004212802, 0x2a0005155406ab,
0x25500131d62, 0x5d2351aa15251, 0x94017365, 0xa986952805, 0xa8a9550805, 0xa9473e01, 0x4000000000064a77c3d2a3, 0x87eba94801, 0x16a5e7536ba955d952e9e, 0x956df5e1d743326770eac, 0x2a7faf2cad742131aecceb, 0x17802e71,
0x9564df5e35736d0ee, 0xe940104267536bb, 0x13f801ccea61b, 0x857fa719a3bf2b, 0x4b7608335661b, 0x126540284d4e15, 0x4b268335661b, 0x4b658335661b, 0x9428335661b, 0x200000000064ec9d6eea358c761b, 0x327676014fccea61b, 0x4ba0b35661b,
0x940735661b, 0xd8641e195, 0x52783213c2df5, 0x14e86a14164, 0x52348cab163bf1c, 0x1ddfd0dfd648da4, 0x1d0941ce283, 0xa7f430ea80a4, 0x3a12ca5a0ed7d, 0x14fe8600a4, 0x6d6c5682781, 0x6d6c502d64,
0x3e9000611b, 0x7d293bc2da4, 0x76ce15d6a83, 0xf9546e70825a4, 0x100000004ccaa9400da4, 0x14f9e00a4, 0x2bad907d02ae37d, 0x22bf49bd02d0fd, 0xae98e6652d91ed6e, 0x14ebf75b23da4, 0x541da7c02195, 0x148d025a4,
0x291a00a4, 0x1242340564, 0x941dd90003, 0x5abbb321b4ab2a06, 0x100003c10eaa65601424, 0x450200a4, 0x7575665600a4, 0x1ddbb4fba5aea4, 0x56533bb7692a5aea4, 0x800001c0001fa549a1587bf5, 0x10000000005504013924, 0x7565542b681214,
0xe8170bc77d, 0x92ab97f, 0x2684f202, 0xb967786a4, 0xaca40eea03, 0xeacaa840ee05, 0x7565542b68124, 0x2000006684ed00, 0x10a801a64, 0x3631200a4, 0xc89786a4, 0x743cc819453d6,
0x9c06da33, 0x1001841faa106, 0x412e1a94b292ad06, 0x10492ab32aa196dead24a0, 0x20ab0d5756431a093a4, 0x1b0b014b8e1b, 0x195535e8217b0bf8e0c, 0x1b0b014b8e4, 0x400000007b363b80ad4abe4, 0x1b0b0178e4, 0x3616020a4, 0x80000000000ac202bd6,
0x1b0b06924, 0x1b0b025a4, 0x361600a4, 0x20502d64, 0x10f7049a71, 0x1028b792a52, 0x40ad7bcd7d, 0x9216b5e124652, 0x815af79a4, 0xac816b6302, 0x205049a4, 0x205172064,
0x20516164, 0x40a00a4, 0xad40f0f5e4, 0x5f6d7d, 0x13f4a0fd9d04, 0x4b59ba80601d6, 0x4000a7e84fedd09470c804, 0x200051612a9542043ca02, 0x191f52d2754a3aea6400, 0x27eabba84333bbaa51d7642aab202, 0x924ea9ec21773bd5bb1d7642aab202, 0x2a1c1a128003,
0x4500eaea85a005, 0x85aa7b1dceddd5d6cc559595d5559184e92, 0x572a03872afd6, 0x24cbd8217b05e450000, 0x1164a5947681, 0x25c81381908420421958ea4, 0x7c7539ab217570595d5991960c, 0x9aa11aa5528546aa15d59a95, 0x26ae540350e55e4, 0x201377e54070e55e4, 0x1377e54070e55e4, 0x26ae54070e55e4,
0xae54070e55e4, 0xaf4070e55e4, 0x26b42aceaa85a195400, 0x10000003c9550d59d550b56aaa1551695, 0x2f5550b6565e4155935421958ea0c, 0xbb5e42fe530f4984fe0361, 0x26af4070f5e0c, 0x43f75842eb3c8a7493e0361]

private def out6 := words6.map unpack

private def export6 : Nat := 0xea03b81e20000011e00641504b0208fffd4029a7fea0862d0a982621e6ccc0080500040004088a2c1802a13defaef32c0385b0d2330404604102818828b0810c

private def history7 := pick out6 export6 ++ history6

private def mask6 : Nat := 0x6dfc0474005401fc0b74037001700020003c002c0a700edc0000000000340ca080040c68637c05ec0024001000003bdb01710002500553bc4a604009c2f41715f6c008008080dd047000201a10001544dc2b906958075f04108c3c21000001284022860b0000200012583a20022b28b6efffc5a92a11ffe80ce5a96a1b3d402d80800213012800700120283807c575a92a17bfc0edd00362fe405717e5ab62bbafe800242900f4fa380004aa6a7dfff80031040013d4c085ea1e22116b2c38d801020305a2c38db8084c00042080000dc7ab88e00c3000ecb8b88e24f75000020200040000007f63bced0020400dc67b98c0e2c400001004a0038103b7e6f39bca10061382e383db5d1224d9dd7c75a2ab1cefbf9ce8b7afffefffefebff1727bbde3870a00737cfec000831328000f51058001d0c10488616cf9d5bfde674038e82c0a80be7fa9abfd90e2080400800800250000004005a0a120d0003886bbaeda800080540810451c0003041218020080110040401010101900c300000b08804400180508010417b2fdafee23180a9cc00a40d338a0002b302c

private def hints6 : List Nat := [
0x3d819836656690c10cd, 0x375ed82d, 0x588a7bba, 0x1956, 0x61cba2c1, 0x414638604d28cd, 0x2b60d419b2c, 0x2109e2aa, 0x598ab3141065901a8d2, 0x1a2783746d17f, 0x93c674d5106, 0x34c6a46d86f,
0xf9167284b60ee, 0xef0711a8b646b, 0x1b62806b97f, 0x10841d4d8bd, 0xc5d8d02d2ba5606d025, 0x668fd3f2d35a5268, 0x744c9ca2833, 0xcad93974, 0x97d2f41995b, 0x2c656caaafa, 0x40c68a62, 0x4326e6dd9ba9d9,
0x8649f53f372, 0x98931bf5, 0x49491d22368, 0xb005f, 0x235c6c, 0x228451, 0x2ee5b0bcaea, 0x2cc6097f, 0x590833ac, 0xb8073932, 0x11a21ea6954940, 0x50ca03c5,
0x3bc5b05502530d, 0x92524388, 0x14827, 0x498f920754e7f90a387, 0x7f90a387, 0x9d5230df, 0x46298c55265, 0xfe43cb61697582f06d159, 0x11ae38c6a8e045c3f3c0, 0x9012437c, 0x3285ea69074ad5, 0x86485103b6e,
0x7c8ff4fb, 0x276c8341b01cc, 0x9f843cb13ae294f0275cfd, 0xeb151965, 0xd886fa50, 0xa062cc670f9, 0x2ad53a4fc9f3e1, 0x219b7e, 0xa2144c0c, 0x5c6d11a81ef, 0x864ff149a9151ee69c5a8b, 0x16ad09,
0x7f21eeb1d7965, 0x5b8b60ce, 0x2e296531031c5294, 0x8c924507, 0xa2542c04, 0x5110b8a5945c04, 0xf85f0168, 0x8d07f21ea7dd6154, 0xe1e879bd, 0x11a0fea814f154, 0x4bc99619b7c, 0x804326dc6c619b7c,
0x8d07f21ea7d51154, 0x11a0fe43e870ee, 0x8d07f21e604b7aba, 0x11a0fe650d52ce, 0x5c0f088ac4a62e550b12e6, 0x550b12e6, 0x5b8b5327, 0x2ada61f9, 0x3451549a8fcb4d, 0x8ccf952e4c4399a69f9, 0x51cac2f0, 0x8d10f5e04f8aca9a,
0xfe2a03941523443c8349b, 0x5a0b231c, 0x49003abd, 0xf09de154, 0x98931b4c, 0x9a8fc4308304751d0a2, 0x47585f1da1833a, 0x2190e11a490115b6c, 0x216fd6a4cea4f08fd03c10, 0x744eb362, 0x4f081e0823f, 0x9d6a6bf19d43846922b,
0xd85f82613dcca1699a4, 0x3846922b, 0x21a435, 0x6ecdfb45, 0x3e48a932c10, 0x21e8512588a, 0xd8a8c9da, 0x28042c3f90fabaeb28e4fd, 0x21f050d235f1588151f4e0, 0x10c9b4b743a637dac1c7, 0x9c2a6b56, 0x4e153dab0ad4f08fd230dd,
0x26286532db623f, 0x38469154, 0xd1455563, 0x2a2062, 0x98d2f4337d819d24827, 0x138d06c086939b6a, 0x1d096c2383035186149, 0x70863, 0x5acb496a124, 0x4682cad2, 0x30c3fad2, 0x10b23882cfa371,
0x14825f51d, 0x7f90a593, 0xda1b51db, 0x11a0fe588a12a3, 0x2706b09d4e9357, 0xe907211afd60045c3446a, 0x2109c806, 0x608c1d8314a, 0x40c9bd3db58, 0x3631588251e356, 0xd61ad208, 0x8f11101b,
0x113883c1cb503485b14a, 0xc995b173, 0x82104b67, 0x2262a2db5a6b6e672cfdb3, 0x4e09be19815, 0xd61ad241, 0x21c9692cb78, 0x6f09853033c, 0x50c502454a0c207e24d, 0x58924bb180c7fd4740a, 0xf95f1165, 0xf0dc2,
0x6ba3f1ae1e0, 0x14044c292742f02a2e25c0, 0x2d0591262f9704980db36d, 0xf6808, 0x588b3bab, 0xec5d5162, 0x5a0a72ac, 0x1bcc36, 0x520a5543b89, 0x1005ffa97, 0x3c022, 0x162b756f133,
0x43489acd, 0x5e8c5053, 0x5e8c5052, 0x9e84b, 0x1c83d22f90c, 0x83831e0faf95ec604252bd, 0x318628bd08c5f6128b8ab5, 0x628bd5df14826c45875, 0x2880b88e, 0x4e080a3d45330, 0xffa01a58, 0x5e43ef00202a58,
0x4b89612db91, 0x7dcfdb8c, 0x839090c0, 0x2f4400, 0xcd04f2513cce35c7a24, 0x129887, 0x2190896e29f13bb99, 0x8649bd38b71, 0x97d2edf3be4a28f2b8b, 0x5069b93cb94, 0x4da9f140395, 0x2b756acb997a1c,
0x7f21ef19e3962, 0x1925b867cd03e6, 0x4e0978b1, 0xc9d95997, 0x6ddfc, 0x520afaf1, 0x11ba383d058f1d0b5c73, 0xc898f999, 0xee14c5317f, 0xee43ccc8b7326ed9da13a, 0x21187b0c274530a581d, 0x5d8c1ac6,
0xc2d8415c, 0x43c8692c25c35567993, 0xbb177173, 0x176c24b187b989, 0x80b4b, 0x315a6446ed206b239, 0x868a2c60c298d940, 0x21a2883b87d8b24e49d30a, 0x4ac9b2ac, 0x29213c, 0xc298d940, 0x6391fc594a030b,
0x27453e0e2e6, 0x21a2c47392c, 0x21a2889c87713410cb7b9f, 0x49a941228a3, 0x23045efe1fda7f, 0xc86d38301fa, 0x578ab31b, 0x7721e2109e2a6, 0x4688cd16b4b, 0x97931bee124764e835a, 0x2a9bee86c77525381, 0x764eea4f6b532dc19d0,
0x20197f301b2cc2d75baa4c, 0x788ed35a, 0x281ad5c5, 0x814a394bb9d816740e2376, 0x17f86d0f51a233467, 0x280668fdc568e12ebed, 0x102788ef6686da8cd003ab]

private def tags6 : Nat := 0x84019bd820000f1b650c4050420248ffde63bbbffea8be5b8019be85d4cc980803245069a5dba82c38628d39dfefeb6e0387b9c2332c0de8510222ca28a0810a

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid6 : mixedBlock 11 (pick history6 mask6) out6 tags6 hints6 = true := by decide +kernel

private theorem good7 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history7 :=
  extendExport a 11 mask6 export6 history6 out6 tags6 hints6 (good6 a hs) valid6

private def words7 : List Nat := [
0x26af4070f5e4, 0xaf4070f5e4, 0x158030f5e4, 0x15d8120d64, 0x42e8542d072484, 0x3609ec7908420421959c2a4, 0x94a9fb084f608496c25590dac24, 0x15864161964, 0x26ef84c21aa1964, 0x26ac20f57a964, 0x11d60619d2d6554056635, 0xb961703210aeda49f01bf2,
0x17dcb961748de4f2fa2cac806, 0x4d584037a964, 0x21775542d16484, 0x2b08061964, 0x2b0061964, 0x200000005aa405681, 0x1f0c9400da4, 0xa7cc1e590e4, 0x15854d01d26, 0x24eaceaa9521d400, 0x4fd52aa947515400, 0x840ea9554a3aae95400,
0xa80eaceaa8552705400, 0xc92d7d, 0x14da8384205a4, 0x14da838205a4, 0x14da83821a4, 0x1fd0accb572bb20a6, 0x6dab32a0d541d64, 0x12eb54a3a82d06, 0x2380e1964, 0x8700e9421f214254, 0x406574a150e42bb214254, 0xab765555dd419d1e64a34a4,
0x100d0fda4, 0x11ea009a1964, 0x9a2acbbdfe4d49df, 0x2a01a1964, 0x201a1964, 0x129973a3c1964, 0x400079cdc59d6817da4, 0x9b8b3a3c1964, 0x9cc579b7a987964, 0x82eb2a800e4, 0x1398af36f500964, 0x8e64020cc8003,
0xa9320017df, 0x4300ab664603424, 0x100000f0aca86640a2c24, 0x406424c84f08006, 0x10a98ae6f6f502164, 0x8e6840da108002, 0x4d3bf98ae6f6f502164, 0x100007ea84d50ee05, 0x13bf98ae6f6f502164, 0x197f5084de40a164, 0x1298ae6f6f502164, 0x1315e42c1964,
0x75755565a09081, 0x5cbaeb2a8dee28214, 0x25dd9d28025bf0ab, 0x20000e25abab326f20576924, 0x10002470d5d5993793c2776924, 0x800079e1875664b508024, 0x137166c041964, 0x37761d8261aacdbc9357d24, 0x892997362b41964, 0x36a92ca56cd59614, 0x2532e6c041964, 0x132e6c041964,
0x132e42c1964, 0x2aaab7c80003, 0x92d7d, 0x80960007b26, 0x154b65536724a3aaaac804, 0x83254003694292, 0x5c20fd2bca002, 0x10801d502c200, 0x921babaa16db4126, 0x250c37d, 0x119e32c000e92, 0x23d0207a2e8002,
0x42eeaa84b50804, 0x6400fd0873c761, 0x290cd001, 0x21c0523ee8002, 0xe967741000003, 0x11d4e1a0001, 0x2b1860bd2f, 0x13477318a66, 0x20000000000582, 0x20000000000782, 0x2000000d040, 0x800000000d040,
0x100000000a484, 0x20000129000, 0x200000ad000, 0x20000000000ad000, 0x1000000000020806, 0x4000000020806, 0x1000000000a08006, 0x200012d0000, 0x400000000968004, 0x20001a90000, 0x40009000010, 0x80c,
0x800000686, 0x200000000686, 0x80000000000786, 0x80000680001, 0xa82, 0x80005800002, 0x80007800002, 0x100000000684, 0x400000684, 0x20000000000684, 0x40000000000784, 0x200200004292,
0x320002674e484, 0x95401c012ac802, 0x1095409481c5000, 0x155021a141e4002, 0x1d6954b1800001, 0x1d020fc00f45000, 0x4219900f61e10c806, 0x4616542cb, 0x47aa05dd63b, 0x108f540b823b, 0x8f540b823b, 0x533a968426b,
0xb85fa2841281, 0x746902523, 0x170bc8610157, 0x2d96c941c504, 0x54a4a80f400, 0x2a499ca53000, 0x1340a92807204, 0x1295ed004, 0x13b9fa283, 0x210a675426b, 0x2b2a040422e83489d06, 0x15555082021754f48959086,
0x2001200000020000292, 0x2286a487, 0x104bd903, 0x1503c1281, 0x6ef740a0d961, 0x2a1155541a82454, 0x401e40b95906, 0x7c4c8172a02, 0x76fec017e1, 0x82f6ab, 0x944cc81e102, 0x1081d5002c20,
0x23dcaaae80e1420, 0x83d2d3c3a9d06, 0xc96a550aa920021, 0xa4949643c806, 0x10749542da2810, 0x2d52a855490a1a1, 0x2909552054fd5000, 0x3a971c9542a92831b7230, 0x96a550aa920021, 0x2a550aa93f23fd5630, 0x129553aba28fe7d6650, 0xa95a0ae8c2caa3,
0x2a52aa8baf271fc9262, 0x157b547e81, 0x965eb3c804, 0x4000003ef8a70, 0x1305e70, 0x1013f265643e, 0x179b013bd, 0x404ca5387, 0x1013f59d643e, 0x2027e933ac81, 0x2b31e70, 0x190c14d081,
0x5d4a4ac83, 0x36635099e5aa0b, 0x3f3a0b20ce81, 0x366351ed8aa0b, 0x404c939d81, 0x32027ad3ca81, 0x6404c93ca81, 0x4f212655a0b, 0x6d5c29d91dacb5547e530, 0x404c93ca81, 0x2000000952f2495a70, 0x40000800000539faaab675a70,
0x404c93e81, 0x9c04b3bb81, 0x13aaca9cefc8aa0b, 0x54eab5c87, 0x404b3bb81, 0xa5544c820b, 0xbec0aa4c83, 0x4a025fce81, 0x2000000b5b202, 0x9404b3e81, 0x206cebd5a70, 0x404933e81,
0x8eba5dadd932b6bb2, 0x492afefc83, 0x404b3e81, 0x404b387, 0x8096082, 0x20000000027e74f74e8aa77f, 0x3f235521378a1, 0x3f202909bd66, 0x4e02909bd66, 0x940000000002a9e142ad, 0x202909bd66, 0x10000000000d3edcdead4aab,
0x1000000000abd04a90a7bf, 0x405213783, 0x5a385373bb00, 0x2734a49bda5, 0x4e69493783, 0x9e410414aab, 0x10000004e10c97414aab, 0x40493783, 0x4a0000000002f402aab, 0xb42c9281, 0x80000000093ca825b73427bf, 0x2500e7202,
0x560657b53b684e6, 0x9723acde5901, 0x9ec32babbdc95ec2f, 0x40000000053c8a50bdc95ec2f, 0x279093426b33cb, 0x9ceb61681555, 0x216c2903, 0x4e694f72602, 0x133cf9e6542168457, 0x133cf9ca10c9436b2d, 0x8cf22523f302, 0x119cd2832602,
0x9cd2832602, 0x94f2129142cb, 0x9cd292602, 0x138092602, 0x5e501b7487dc2f, 0x16ec8aa9995284a7b2f, 0x74c36ef69806, 0x2501b7487dc2f, 0x2a4967d1dbdcc1f, 0x554a501d54bdc2f, 0x94f329142cb, 0x24bdc93abaa9281,
0x2928add54bdc2f, 0x8092602, 0x1d73eacab4ad90aab, 0x25019079db2f, 0x20b32b22be9ad00, 0x25f0615b7c5, 0x15fca85eb5276157, 0x529b31952ab7b654b, 0x5c10554a02f59684, 0x250f795c03740, 0x4156d9d54af208c39246, 0x17072809602,
0x4be0c2b684, 0x45a8d5016aa02, 0x546aa94204239246, 0x250af4726852a0b, 0x4a158e4a852a0b, 0x175512ab6f480327740, 0x10000000312ab693cecb95a4aaa557740, 0x2a364a0211cb746, 0x4f49404b246, 0x4a0211cb746, 0x8039405fa02, 0x5473c942042572426,
0x64a1021294a96f, 0x2364a0215b746, 0x64a0215b746, 0x4a0215b746, 0x4aba0424942f, 0x942042b165, 0x94042b684, 0x4a1356665533abb2f, 0x9425bccea542bb2f, 0x12840856061, 0xc946a856061, 0x19280856061,
0x1280856022, 0x128085602, 0xc9cd2849281, 0x6c04fd602, 0x3a55537d0c92a28152ab, 0x2a30e5556773f421, 0x2a0757542df5080640, 0x6520c801e40, 0x474946950804, 0x1595d5991d8c2b354a640, 0xdea864dc529adcc9a9cc6ee7e1, 0x1075433207554c8640,
0x36d50416a900, 0x208322640e484, 0x15953f99334237554a5cc0, 0x93a1590ce83fb554c84, 0x40759006b2100, 0xeaeacccc9e1fb551b95640, 0x1077664036a640, 0x4180856061, 0x2480856061, 0x80856061, 0x8085602, 0x5b201d0944aab,
0x25285f74e8aef2ad, 0x4a50beff63141ad, 0xb9cd29602, 0x75cc02d2a96d, 0xaa4afe6b, 0xec867b2, 0xcfc9a54aceaa8542f, 0x9cd29602, 0x20000000016672ce959095422f, 0x9dc53a41281, 0x13809602, 0x2f201d0944aab,
0x365014ac9daa8542f, 0x192a8d4eeaa844f, 0xa94a095495c21f, 0x46a904aa92acb, 0x85fa503, 0x5565a9252b205, 0x809602, 0xa97dccbea70dac95ec4f, 0x7d65e04b92d, 0x13856741849494292, 0x1038564784949426, 0x2924aa4800d640,
0x2bb36ea7f5386d64feec4f, 0x11800000000aa528f2bac84ab7f, 0x292825675542d92f, 0xa96ecca26d6d6efc2f, 0x15294ca26d6d6efc2f, 0x237080d251, 0xa4a7f51ed7ed5c76f, 0x15294e26d6d6efc2f, 0x1000000000ea528f2bac84ab7ad, 0x800000000a928a38cdff92ad, 0x2502ecbe59e, 0xb740696d,
0x2496e43b2b6333ad, 0x2a529c4dadada42f, 0x17d00ba5083, 0x5ca53921bd0a8542ad, 0x250fb1d869e, 0x94fd2a5251, 0x4e5921b1f8135d, 0x2b29c4dafda942f, 0x129c4dadada42f, 0x10000000001490d42ddd6d, 0x1000000000d253921a84be72ad, 0x2082929400f3a2,
0x80900040000180001, 0x178785647c855c92801, 0x20006664b90801, 0x2d528aaad5900007, 0x5a91555ab23e42ae495c086, 0x5e00090a4faa02, 0x2383a4a94a0391aaba2, 0x1340aa52801ca2, 0x6c0012149c2102, 0x12c8d0bf298dd5cf365359d50c95422, 0x129c4dfada42f, 0x4ee1a992d,
0xbe6dc0d50d, 0x320b7fe, 0x4a6c840950ad, 0x7cc06a487, 0x1240aa0cc83, 0x4e55189b1f84ad, 0xa54a33be80d251, 0x13954626c7f3a4ecb, 0x66448ba503, 0x94e25d47f3a4ecb, 0x128000bc, 0xa93e2ff,
0xa83295ff, 0x40000000014bc081, 0x20403fe, 0x13f8352805, 0x410376400bd4, 0xd800c94162b420, 0x5a1a992805820, 0x8bee1ea487, 0x9aaddc500173ad, 0x20a8679192fd3ad, 0x42c2a6f92aa06, 0x40942aa4faa94a06,
0x15512aa35c0, 0x1900c204, 0x3ba0ce8005820, 0x4074946950804, 0x808001bb26, 0x8a01d5d28003, 0xfe8055950005, 0x150010a9a005, 0xeec81a503, 0x400000000000c77653c96, 0xe825d05f4c, 0x151f47bd2524f,
0x12e964c83, 0x14861485, 0x139a801fa2b, 0x40000000f6e1c3a85fef63, 0x40000000f321c3a85ef2eea3, 0x4617bc9e2643, 0x80000001f5541b812bde5c0, 0x3faaa0c395fee56, 0x3aaa0c395fee56, 0x42a0c395fee56, 0x421c395fee56, 0x21c395fee56,
0xa8db380fd4c0, 0xf81a52801e4102, 0x4d0a9a152c2006, 0x151aa03d02, 0xf8001ea042ca2, 0x8600175e948030, 0x1005d283d5aa52173a50, 0x12756a9528fd55dd90, 0x228e09479410, 0x320d8aa002, 0x4fa005866f4a150bf777, 0x9461bd,
0x43253490c8d501ca902, 0x10ccee822646a8e08254e84, 0x2a0562f404fd5342240, 0x400000060ac840400c15006, 0x40430007a2, 0x27f7ae01eb51f6ec135ddd2e2, 0x27f7ae01eb51f6cb35ddd2e2, 0xde8055993, 0x3e000739af80fa2, 0xe8012f1, 0x4a001ab3aaa5f90ad6, 0x80002b3aaa5f03b256,
0x3f3b260de33dd4, 0x7e765ed405e31, 0x6755665405e2, 0x1d995b9b7e5, 0x3aabaa00e0484d083a2, 0x92000001eaace98005592664d083a2, 0x402480000030ca8008006100, 0x2012400000355555d950005e8d083a2, 0xac8093e800a100, 0x219680864948f59006, 0x15d993f01ef535dd54ac81ba2, 0x400240010000780001,
0x200000f0aacea80f7a98756c727b5dd083a2, 0x1002bfcab6393fee841dd4, 0x56e1fbfb062, 0x1000ba1941fa2, 0x4100037640bd4, 0x55ddb224ab24a40b28aa9d4, 0x9b224aaaa4a5daf5377eca84a9d4, 0x5ad912012951caa00, 0x1b4bb6d6fe1bf09a2, 0x491d6efbfb062, 0x74164a85e2, 0x2a7f05d02f77,
0x1680f4081, 0x1bf05d02f77, 0x22644807aa74aea9caa00, 0x43d6efbfb062, 0x92507860006dd4, 0x92578600006dd4, 0xc809949ead2baa72a82a9d4, 0x1f021480001d454, 0x43524a00006dd4, 0x14800184e950807, 0xa66caaea55993baf8d70f, 0x56efbfb062,
0x214bca1d02f77, 0x4183299fb062, 0x12e8022, 0x11ec007d55, 0x14dfaa4fe0f755, 0x20000000000506b77fd94cc862, 0x41adc9fb062, 0x1046a3fb062, 0x74164947a2, 0x410410612, 0x543b066de55a57bccad, 0x200021919766403d4,
0x40000000b680080001, 0x1240038460cc803, 0x29000708f766656d00, 0x12ac8494800001, 0x202f48e9d006, 0x25590800aa47ddd9002, 0xaeaac840152a1eeec80ba2, 0xbcc0001ecac206, 0x2600018656561901d4, 0x20034275d95991864d9dd4, 0xa84ab203d720794c9aaba2, 0x210aac802994a83d2c82aa500,
0x5d2009553d5a9ebbb9bda554a955dd4, 0x1533802554e54ba3790a554a955dd4, 0x1025771bcaaa5e577, 0x5a08022, 0x1592aaa840400c5006, 0x4030007a2, 0x5b2a10101f4e95d53f4aa9d4, 0x19283e30085205ec86]

private def out7 := words7.map unpack

private def export7 : Nat := 0xfce9ffddb3381870fbc0fbf807ffffffe0fda4024b2095c0388571b400001224c480160b20002140001c4724bffffffcfffdffdeeffff70010298100c0120800

private def history8 := pick out7 export7 ++ history7

private def mask7 : Nat := 0x1aef006f001f1ead02ad18dc02ed0008005f02ef03b502630001000d0001020ae00002ab03ff00590249006d00011ef1404c46000030241b578000012919caf5310000a0026081569c000b012c400950518830423401d4c00d0000068009b94219400bffbad5648d4013547c80289da45efdf8489a9c1f31031868da90bf207304021a8a4b70773c00d00a0c00e2054ada883db1fff84ada986ef3dff960da926f32001d6adabef7fe0010029abefffe00040101015f30c31e025bd6b5ff0c3004041d2b4d70c37f63ce08050e008415fa6b6838eb4c013f3e07830ebec013a1805b210000013f99216610021013798216a20001008085802480000035cf0fe0209042b5880c7142d8620f3fffff3f6deacf3fffff3f6debffeb7efdfbf7c589faf78e1c2801dffeff0000009404902bce020046ec4c102100a3af71effff900e321182a23faefdfccfe937000100000000090000002009f0100148752a20efed7fa0800005000010c100004000020048000048100000450404400308390703221a000000b90000108401e201400a820331408025c7032412af617ffb87ae1040009b7c7ec934181211810900003d6320

private def hints7 : List Nat := [
0xd026496939bb1, 0x4dea3122a3207d1fe402ef, 0x3fc681320669695b3ae, 0x1b54c1, 0x1a02c079132, 0x3fc681320669c95b3aa, 0x1393ac7548095b3a8, 0xc2038, 0x340582a754a4c9d6a73, 0x255461752b3934c62, 0x24547cf2489290, 0xf146e21d,
0xcb99d155, 0x11f23d2e3, 0x5d4bb96fc0d, 0x45b3305cdc049a, 0x3407a460a0, 0x28234c524340d30ce2e180, 0x6698c4ad3b, 0xf91f09f9, 0xb8038, 0x4632a827233, 0x4fc9151d3ed, 0xb6107bd3,
0x351ea286, 0x1083a, 0xa4286614caafd, 0x9548a11d3d9, 0x5bcb9973c15, 0x66ad955bae, 0xa3122025, 0x7b8f1113, 0x954b7972476, 0x81f07610209, 0x12aa55cad95c820f90df, 0x3461d87f8f8,
0x568f706a6542cb5e, 0x147, 0x2af14e, 0x96492, 0x964b4, 0xb7cb0, 0xcf493, 0xcfc93, 0xcfce0, 0xcecd8, 0xcecb3, 0xe4cda,
0xe5c94, 0xe44d4, 0xe5494, 0xa4c95, 0x2a451869d62, 0x5948d, 0x594b1, 0x150478594d7, 0x2554ac, 0x2af8f1, 0x2554ab, 0x15ce554ad,
0x2b94b0, 0x2b948c, 0x2b6ccf, 0x29f5cab6cd1, 0x9505524c1608c9143f5, 0x331cda94, 0x550a9d533fc, 0xffdfe2b2, 0xfe5fc2bf, 0x105608210, 0xb2564415, 0x12a956c75584b3166c1b,
0x125e730fa1373957993f, 0x62636a7914c, 0x1e43bee25b41c8, 0x764ec450, 0x352229ab91e, 0xea1d5a67, 0xed86ca74, 0x11371a6b4ec10e, 0x405e928a, 0x3686f8deb8d, 0x694e2b54, 0x684be25306d,
0x101e3eabc5071ca12ad5, 0x1612e43ca28, 0xe0863, 0x3686d4dcb5f, 0x3d07bce6368, 0x23c2c9b41cb668dea6f0ab, 0x766acd163b6, 0x14506a, 0x9b9350db, 0x9e3c41c19a969, 0x1655c8b8af1, 0x36c83a64,
0x471df22d, 0x586a1541bcd, 0xed5ddaad, 0x9b513893, 0x1ee3dd58ab2d0c115, 0xcda2809e34c32227959, 0x6bcd3391, 0x8f1455c8b92f9, 0x2fc2fd8115c, 0x8f1445dccaaf9, 0x78cf8366, 0xd39ac9a3,
0xbe4c4db6350d3dae1a3, 0xde9b49f1, 0x634ba5b7, 0xd3cdc1c369cc465a89c, 0x11e288e19c56286764eb47, 0x6f0e188e, 0xd358611e, 0xdc5be1cf, 0x3386941ac97, 0x1a7889, 0x7e907740b8dae, 0x2e887e2e24b2d7109,
0x680de1c324ad1a768a7, 0x738e88b7, 0x178d7061709e6c1a0, 0x5df3386964b8ed, 0x13626930b, 0x390738e8b69, 0x7c4f213c, 0x1909e876, 0x2083f46d07f, 0x2b4b60f365d6d4f784b, 0x1a9350c98769a4, 0x68cd30cb,
0xfd218dfdee1145b0b0b08, 0xbc25d0bbdd2be27c49e8ee, 0x7c4f21ef65adfa7213f, 0xe79e61a06a8d4b8c, 0x6e0e19c561cd7a7213f, 0x82b47696748df38c, 0xd02642693190d, 0x39e758e943b884590f0b3d, 0x4d483249, 0x5ffba29a9310eb, 0xa2144c6f, 0x1b3378d118a00d,
0x68c1ad1c06920, 0x2494ef1b9f31f5, 0x2ffdd1514a213e906, 0x1cd0ce7c1b493d, 0x78249d6, 0x25910690f0b90, 0x1327608d155bbc, 0x435dba34, 0x556ad95c3af, 0x6006762ac5298d31628, 0x314a634c4ec08d25a, 0x98d313b0,
0x119473a77, 0x18b8bae2f8b49f53f04f, 0x4fa9f93e3d5, 0xcf14a63, 0x658dcdba9d5, 0x62e6a0d3b5490e1d8b6b20, 0x1952ef8e80c96c, 0xbe17d967, 0x578b1309, 0x720e71046d06ccf20e5, 0xcb31c9d3, 0xa363e2dc1b19d16c,
0xc38d119c34ad19919c3, 0x3666e0dbb60, 0x7191762f1c6, 0xc68431a9, 0x4c4ac0333bf, 0x2c54fa119eb245, 0x3b946a39e36a48, 0xca98dcaada1c01c9, 0x6bcdb323, 0x9e2ae5607480e, 0x3526b4d631c, 0xdd5c01cf,
0x17713d97074819, 0xc9470ce2b23, 0x32e8c9acc6c4d931d, 0xeb1ce8b92446d, 0x12aa74ceb953321ebcec, 0xb7170ae0817029caa25, 0x5c4b7571b92, 0x41783087d1040a, 0x66d5c39adff260, 0xa794dba1, 0x24752237de8a41, 0xf41e8a41,
0xa654c3a1, 0xc718d1af, 0x1b235ec65938ad, 0x278ab8ea, 0x334222230eb06c, 0x758eab7c, 0x1bd5c8, 0x16793332334, 0x6b003657, 0x4448764a, 0x518a80e9, 0x59cb4307,
0xc1d82964, 0x6c0cf0fc, 0x14513c6b4d90c8, 0x750f138a, 0x4186e23c, 0x9e91fbcb, 0xf2de6a40, 0x7b0e937c, 0x7946b818, 0x9bd39132, 0x1324e23a0852b3, 0x10ca1816e,
0x33063cca117, 0xfa1f4a40, 0x59cb01e3ad0, 0x2a68b0, 0x78cf21e4a17, 0xf51eaa17, 0x35068130, 0x6fe379c0192, 0x15c8d899f6a53d8a64f3, 0x2ac34a1895f, 0x7bce64898706a4ee02d, 0x609c2,
0xdb938, 0x7bce8b32, 0xa8d4cc03, 0x11be382db, 0x620c3c5e, 0x948a2398, 0xb90a0396, 0x3556ab8025452b398, 0xec9233a24acf804c, 0xd01c33781cdc21c9, 0x949ca24e5c0c91cd1af, 0x23c520b2ae40157898e,
0x4049029954746f, 0x16ba8b5b437e0a0a3, 0x31206cec, 0x13e2a828ca98df, 0xc91951bd, 0x3d0738ef82a, 0xe51c9a51448e586c2a0, 0x698782d429d924ed, 0x15427d0205e2ae, 0x5bcb77614d69c6fe9fdaad, 0x7d130c0a, 0x2389145aeb450e424,
0x12aa51cc09fef6a80501, 0x2885456f0cd, 0x34466a4e, 0x49ca752987180a8f11646e, 0x3a7826a7543c16, 0x2a02b4a18f33d178eda84b, 0x2b4a184b680740ed36e, 0xef07b, 0xda2ba572ba2, 0x8bd153f6, 0x9091e410, 0x96128421,
0x93929c10, 0xe9dd22e5, 0x1e83cc2e0816d7, 0x15015a50ccf920, 0x778edb3e, 0x2b4a1ee570e6c4d732a, 0xd77b527213f, 0x574b0c2a, 0x2e15cae6b67224, 0x4aa9ff4023bd01, 0xe8dcd2e0, 0x6ef52ee99cf2e0,
0x82303209211, 0x2d35a2ae95cc71, 0x2556f1de4fddfa2b5, 0x1bccaa13ed6d02378ef2, 0x88550ba6, 0x6f574e9394e3a6, 0x1bd972ece4ace95d1a21, 0x15015a50ce2120, 0xde214569d7e, 0x2556b6, 0x27f4f1039e6210]

private def tags7 : Nat := 0xb83ffb1d3b5cb8b3869df7e007fffdffd7f9ffa34c30f3ca3385bbf400043aa50c43273b6421a16848fc5485afff7ff8ffffffffffffee00d0a98002a2724030

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid7 : mixedBlock 11 (pick history7 mask7) out7 tags7 hints7 = true := by decide +kernel

private theorem good8 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history8 :=
  extendExport a 11 mask7 export7 history7 out7 tags7 hints7 (good7 a hs) valid7

private def words8 : List Nat := [
0x800000ebb3a140075d2a802, 0x192808042e3b7a9bac97b3aa9d4, 0x20024274a84069d4, 0xadc67fb062, 0x24800249280c0, 0x74e32a9fc1e50, 0x4e32a9fc1e50, 0x20003a9c95080c0, 0xadc9fb062, 0x3ea7950415d370a3, 0x5e1c3af5d3705, 0x11bec2ea7e5f1a2,
0x206c2ea7e5f1a2, 0x1731d25001, 0x52a2954fe5d31a2, 0x2056ea7e5f1a2, 0x200000000000351405e2, 0x400160000003492a85fca162, 0x2056efe5f1a2, 0x2000002000026dc50e4ef5d, 0xb8059415d, 0x56efe5f1a2, 0x22a42fa702bf3, 0xfa4a5003,
0xc842fa70bf3, 0xaddc3f1a2, 0x1000000000023933670bd4, 0x471b866ce70a2, 0x4790866ce70a2, 0xdea8407df3, 0x2000000000036c219b349df3, 0x80000000000db0866ce70a2, 0x10416a0b, 0x10000000000070866ce70a2, 0x800000000001c57e855d, 0x400000000001c2bb3a5d1e2,
0x1000000000038ad1405a3, 0xc80a772d, 0x158679f2801, 0x1000000000049e10c8270a2, 0x1000000000059baa7e52c9d77, 0xabbe421556ae9b4177, 0x4000014084320fc8577, 0x400000400000dc3641db0a2, 0x86dc9f1a2, 0x200000000000029215b, 0x29036796a9d9be923, 0x7f564a02bdd42aa39564b2559682,
0x2a5d0c006ab5a902, 0x20000d639291c2804, 0xa9741040016902, 0x24802caaaeabbb3ab2592acca8421d4, 0x2000695750eb9d9acbfc9765425dd4, 0x4320dc00fdd006, 0xa4a16003292804, 0x432f5800f29006, 0x2191248095479d59006, 0x11656e4fb41b5, 0x1356e4fb41b5, 0x3b3b2b21800d50809d0,
0x76741d000007d0, 0x964fb7800004, 0x6756674c004cb5666412a5d0, 0x2000801c161a556f94b2822, 0x16a9b804153fb2b7eb2e7214a5d954, 0x1380016a142ca2, 0x55676520b2d48e0ac9a2940, 0x55674b07a474aaac9a2940, 0x55563802daa000, 0x2ab3a2ca4003d0140, 0xb81c153733b7eb2e7214a5d736, 0x460007c83c10,
0x742aa9010548e95550a2822, 0x1356efbf6822, 0xa55a060002ad1a2, 0x2196808b748f590a282, 0xcaacaaa9546a80a41caaaa859d08540, 0x1000a6adc9f6822, 0x92000f993e8030, 0x2d537d501095d5027ab2f3f7ebb7bb5bd, 0x2a6faa0212baa04f565e7efc376e55bd, 0x74df4c02c2aa69eacbcbcd92b5d7f0, 0x26adc9f6822, 0x10000000003acfd7f94a9e5d77,
0xadc9f6822, 0xa408e5c9f1962, 0x40adc9f19650, 0xadc9f19650, 0x1d0a31, 0x400000400000c1833a5db0a2, 0xadc9f1962, 0x10000000000071afc8742fbecaaf, 0xadc9f1a2, 0x12ec82170a31, 0x2f6eeaecc8b7970, 0x10275529bb5add5ff3,
0x12bbc8270a2, 0x10640b0bf, 0x86829cfbbc1, 0x5a6a854ba14ab541, 0x6caaf28aa062, 0x42542b32aee1482be2, 0x2d3c62, 0x42543b367482be2, 0x13d7a5906de6cebe2, 0x1000109fb20fd594, 0x8d51a7034a4802, 0xaeffcb5a0a975dd52aea4157420,
0xaa5b2241775527d0254e820, 0x2a135dc008527dd02086, 0x3bb2ff20376554d75dd765753bb29d5dd594, 0x5c580613a5421ea9d4, 0x15d500210002c20, 0x23dff9120a975dd52aea4157420, 0x1092bbc82609c6a0, 0x16ae6caef2ea174d92a0, 0xe8657777b36170c9594, 0x291491d4f54ef, 0x8ee4e95007, 0x2d5790bd6b3435b,
0x104c015d, 0x5abe15abce16a0, 0xfbbf8270a2, 0x2a2afbaace70aa0, 0x5abe7ad4e16a0, 0xb546ad4e16a0, 0x2af74aa4ce70aa0, 0xa5cc7293bbb86a0, 0xb5642bce16a0, 0x103bbf826092a0, 0x84a9525e2, 0x5361572939f06a10,
0xa6c0ca6739f06a0, 0x4065426733833f, 0x152eecb8b121e2e814a2, 0x102000159147206, 0x1b580e014500640, 0x1376766521ca2, 0x17040ef1, 0x10024274a8469684, 0x8251d600016d54, 0x1b4aee82559591, 0xda55dcd2acaceb, 0x1255eba7eeccab,
0x1b4afebd251, 0x24a97de414cecd, 0xf86d4b7291ecacaccab, 0x190877291ecacecab, 0x5fe5524296d, 0xbed4b764ecacaccab, 0x3210ec1ecacecab, 0xf86d4b60c2d1, 0xc843b12fe2, 0x20000e432cc86, 0x250002567407d4, 0x3a536cbd2d,
0x56d214d, 0xa9c0ce2ad, 0x89928b2025001e4, 0x57675a191800002, 0x150437b, 0xb64a2b40001c54, 0x128036af, 0x2592d400, 0x2a003c274aae80c16, 0x4000754e4a8f400, 0x94000555286a02, 0xcc890404aa5,
0x1001e13a543a02e996, 0x542cd9ed6d, 0x44cba8f2d6d, 0x832118f21d6ab, 0x1254161af, 0x26ecbc00, 0x15021bc02d4a000, 0x7655404a80005, 0xa8163516a6806, 0xaa8d1aaa1e4002, 0x192855404aa8755d92806, 0x25514fa0b505c802,
0x2dd4b7404000ed4, 0xbb8400692f, 0x42c2a6f812aa6, 0xac2a6f81aa6, 0x21024a947004, 0xb44ca83d000, 0x985cca830340, 0x7ec1e9481, 0x100759dd1d29905a92, 0x202d6523a5aaa02, 0x99c1212ad, 0xdac832b32fe1cb832a12f,
0x400000001aacb65664a0957b2f, 0x400000001aab42a131825421, 0x564d094d0212f, 0x6433a1fe12f, 0x54000a4a80f40, 0x10d4cce86104820, 0x80e921af3d, 0xc861f05, 0x99666fab, 0x52abaa498402dd4, 0x457a854c9092a155595ddd4, 0x4ee4280a0cf,
0xcca8502c0, 0x4000147504016a900, 0x4a054854006af, 0x1781af6a011cf82af, 0x3a2874042a6f9a484, 0x82ccaaa8a02c0, 0x6416686, 0x664176505, 0x5732507b3522b, 0x9e3001321740, 0x402d515554f5d000, 0x418b2a0f54b20363,
0x10164a8e415000, 0x1164a8e415000, 0x6433a01fe12f, 0x4000000121ce852f14f7d3f, 0x14940d2b4c0, 0x21ac5b1b462, 0xa6749040faa0, 0x1000000001a952da1956ab, 0x2aae021d6ab, 0x299d15ea5d0cfaa0, 0x4de42aaef7fb6ba5985d51f, 0x299d25693cfaa0,
0x533a4ac1cfaa0, 0x5d6ee9d00a33ad, 0xba9655553b263923b7d3f, 0x5d32aaa4ac6530baa0, 0x100000599e5554597957adfa87aa0, 0x133caaa8bfaa3985d51f, 0x292520204c0, 0x133cca8bfaa387d51f, 0x133cca8bfaa0dd51f, 0xac06a9efa2, 0x479d38b20d41, 0xa4217d559fb706175,
0x6d67532f2aab29706175, 0x137ca8bfaa0dd51f, 0x46a0b77121f, 0x16801fa2b, 0x2e995552ac7f70faa0, 0x2f95552ac7f70faa0, 0x5f2aaa50d8b0faa0, 0xbe5554a1050faa0, 0xbe55545050faa0, 0xda82a09b0ea2cb, 0xf8665460170faa0, 0x2f995283cbc92fa2,
0xbe6545050faa0, 0x24840e0d81, 0x250c1002, 0x10a96c0aa3cc0, 0x2670855556409864159340, 0x2e1555594aa8491efb4c0, 0x170aa84c48aee704c0, 0x4000000000787e846ea02, 0x42aaaa3dcc77d340, 0x2e15509806e704c0, 0x2e9993d0ecb7d035, 0x209bf531cd9fda2,
0x29993d0ecb7d035, 0x8d360bbf03, 0x1993d0ecb7d035, 0xccc80a505, 0x3327a1d96e04, 0x3327a696e04, 0x4000000000d1aac9b9a60140, 0x8555a099692bc0, 0x4da3947ab61, 0x1484f5d365f59d29a1, 0x854a69f929062, 0x664f40ee04,
0xb8f052ea02, 0x1300000000000806, 0x4a63ece28357f, 0x155d31db674bba456ab, 0x33a6329daaf06d65, 0x2000073a6329c17e96d65, 0x33a63b41496f3db, 0x4a63b41496f3db, 0x2500000158a681, 0x4c76829093db, 0x4eaf7928a25caea0b, 0x40000caa2a8dcbaa16de70,
0x128fd287, 0x496829093db, 0x800015bea3584a0d82, 0x16829093db, 0x5ca1cb, 0x13badd200cb, 0x4391b4909cfa843aa1, 0xb4ba90565a0b, 0x27518d2a516fd4fda3, 0xa9c2afe90294675, 0x855400bf95, 0x20000000004e7e933a85ff28c0,
0x152acceb556b1dde2, 0x5333600e8d47a2, 0x106400b0bf, 0x5333600b2cad, 0x43d91fa05dd4, 0x101f4b201b52d54, 0x152accdac6dbd5e2, 0x4ab33607d0525, 0x105865643caa43202, 0x80352940616a4a2, 0x21002bb2b32784125d4, 0x9401d2803e40,
0x8000786aecacc8aaf21b0d94dd4, 0x56de195d277c7f7af, 0x3e5155541ac80454, 0x8349541f2500, 0x22b8020c8007, 0x10c54a803d522, 0x401d2baa78402a91af, 0x1074a854b0805522, 0x101532da9a5d2e184e7dcd1af, 0x1132254cb6a63d2da83352ceeeebaf, 0x15b79675cb51252af, 0x5ea6e358d35e2,
0xbd4dc60735e2, 0x2a5599d02d86f3f, 0x2a5599d029af3f, 0xbd4dc0935e2, 0x400030d4c942d200, 0x10cdc0935e2, 0x549914a10a540abdf, 0xb5cdca053525, 0x20b0016a6, 0x800000000a6c9f61d54852f, 0x400000003f6c599090fd9412f, 0x13000000000003801,
0x80000001042ec25995050fbcf61, 0x100000006d01cb3206703b57, 0x20100002000205daeeccca85dfbcf61, 0x10000000001f2d9280801, 0x3ad9b14a7684e6, 0x3a2b54f721684157, 0x427361684157, 0x800000000ad14aaaad70e35b57, 0x4000000001c04568001, 0x800000000abba9d6bcebbdb427b57, 0x1000000006caeeccca85dfbcf61, 0x2018000001e01d77666540a0761,
0x4020000400002aeeccca85dfbcf61, 0x8000000102ec25995029e87cf61, 0x80400008000055dd999502fbcf61, 0x2fea7f57, 0x16b9b940a681, 0x1dd9901ecbba152d, 0xacccc824fe4ae1b57, 0x15d50cc8ed1aecc842f61, 0x15d59999049fb4f61, 0x2bab3332090b4f61, 0x40000000000fb204a927f7, 0x4000000000f59990206eaaccf,
0x2a4cea4c60ff812f, 0x2bab33320939cf61, 0x5755323caf57fc2baf61, 0x16b9b812681, 0x2a5599355c09f2f, 0x10ac8991806, 0x115f52d0841, 0x15d9599695cb34f61, 0x15d9295d36ef6812f, 0x1d92f4b6a87, 0x4a030b47a12ad, 0x2bb2b3205cb34f61,
0x576566408134f61, 0xcec9f649aba2f, 0x253dae13d847, 0x9ed75ead23, 0x2bb253e4b39cf61, 0xa925acac2d0841, 0x57656640134f61, 0x4070641ac82640, 0x6424ce874b21c2d6a640, 0xaecacc8026821, 0x416a559927e43495321, 0x82d4ab320d64335321,
0x2050cdc15ac86681, 0x152acaa8b327219aad2f, 0x269e96681, 0x152acaaeb74e4334f61, 0x866e34e4334e6, 0x8000003f9c878421, 0x416a553790a7219a992f, 0x2050cdc17c86681, 0x1fb280826821, 0x4000000006808538e150f, 0x549304e681, 0xa9566520926821,
0x6ca6d96738421, 0x14a8016be1, 0x27e96681, 0x10f33a1caae8140, 0x219b8212681, 0xa95664e0966821, 0x97554e70a73821, 0x219b812681, 0x85641275181, 0x6ef66412738421, 0x4b2b6867381, 0x21d545aa8050,
0x12a9765407d0640, 0x10075066401e490, 0xa976640926821, 0x25d99694904bf3, 0xa97664092681, 0x22b8092681, 0xb65d4053de81, 0x40000000002521a7ec772b51, 0x5490355ecd550d, 0xeb86f1, 0x40000035e7d0476, 0xb65c093de8130,
0x7d21a9c1b82e7a2, 0xaacbfcc9e585ef42f, 0x5565d2e7c8d776dd742150f, 0xaacbadcc9e59ef42f, 0xb65c093de81, 0x200000000024e93a8f3e1, 0x1000000001554d56fcbdfdcf73e1, 0xdaed8e55bf2185e7ece1, 0x10000000000c9f604ff50f, 0x15dbb9952cb0bcf821, 0x15d50cc83e3a85ce7b57, 0x15d75b993cb0bcf821,
0x26b23f7dd1, 0x100000000014aab6da8ffc0, 0x15d7557993cb0bcf81, 0x11adcc81be8e4e3d3f, 0x100000000001baabc9af39a9957, 0x400000000035d2cca814f43f7b61, 0x100000000356a9978a097cb, 0x100000000356a1990334957f, 0xc9ae104, 0x4a08b63ef93e1, 0x15d75579916cb3cf81, 0x16cb8127381,
0x10000000017ad90f561342f, 0x10000000017ad9055b213412f, 0x4e59459cc63f57, 0x20000000000096e4aaf7d035b57, 0x200000000006baeaaf26fb32aab57d53584157, 0x2baa1937d99555debac3f57, 0x15d7557996afc8692821, 0x1519e753761d54a8412f, 0x2baeaaf320f9692821, 0x8000240001fa0c801e40, 0x10000000015564b3aaa5b50b4eff73a2, 0x10000000015564b3b25b50b4eff73a2,
0x4d2a6742eea040f, 0x40000000055592ceb56c21b496ca2, 0x2baeaaf320f969281, 0x16cb812681, 0x1d99784b342f, 0x40000b19e9d3d741a92, 0x2a53579916cb39c2f, 0x2a5357993cb39c2f, 0x24c87a5bfc2f, 0x10000000017ad9055a6e1342f, 0x9ee65aa71ef8c3d3f, 0x470641ac82640,
0x20e964036a640, 0x103aba0aac8a72ab2a3702ae7e1, 0xaec9dcc9e5bfc2f, 0x2a5357993cb342f, 0x22b812681, 0xa64126830, 0x2b2090742f, 0x4a1b46684214d, 0x1309fa4d, 0x800000001cd7a41e6b, 0x5eb720907457, 0x57554b21c37cb821,
0x20000000039644800cb, 0xa854b2097cb821, 0x542b772097f821, 0x526e01e53cb, 0x54502bb5d7518157, 0xc8754ab21e11a92, 0x9635400f2d2, 0x203bb2baa559182a909ab2d2, 0x834001000016baa5592e577755c6379ff2, 0x15d5bb5904bed4f2, 0x2bbeb721bae381, 0x1000000000ea14a4fb3f314ee6,
0x229c12681, 0x42aaa1154e1bc6bf, 0x2000000001485752a5dbb7c7e1, 0x542aaeeae0b341f2, 0x542aaeeae0b34f2, 0x230d69700, 0xa85575401685e31, 0x542aaeeae18935e2, 0x54aa6aeae0b35e2, 0x25a87b29281, 0x942a38b58dd61, 0xa8555dd5c16b1821,
0x646b7b2a149fdf57, 0x191abd546f506b50f, 0xa954d5d5c16681, 0x5656448d416a14d, 0x40000000b09436c8238421, 0x332aaa124a61e3f3f1, 0xaaa84552986d021, 0xaacaaa84938668260]

private def out8 := words8.map unpack

private def export8 : Nat := 0x8442104c5f1a0000018800062090640038c27000816090043e925df901680aa0f00e4433c74f3bfc7bffffefff109fd721f08657110008ba79670061018021d5

private def history9 := pick out8 export8 ++ history8

private def mask8 : Nat := 0xdbe80b78a9f802e8dbe803c01ec0000002f814a8a8a01ef80000000000001041000817c0baf81fd8014000000000f7961800000002a00c0a3c200000002409a148000000000106beb0245002720063e2805780052006ba50020a1782009d232244260b3f5700002332189104210002560ced2050d4de410818e040c43021910801401434c0097ce0068040600d3eeb06d008818ffba006c480019f1feb06d4fffff000c956d5ffeff000cb0441ffff700000004008618208220a9edaaedc4a8422696d8a69e69a7828180a0003ea008b17c001072a00008438130e782630980416d00800000dc0c92d910800009d8c10dc10000000002002008000000285281004c2410000c00086a50479bffff9fb675679fffff9fb6f5ffffffffbffe40c4f95847000000ccd937a081414e594014ac0300074f860a10820157ebe6dfda807040181413d1c3cfc91eb3f00008000000044000281900618080420399510c75e3b5000000200800020000124000100408000800000002380000000000820bd1058000010200001096baae90580008001ac108084440000481580a00000008d2008cc5030c5a07cc96e65842509b9f03f761cfdfcf40ca10c204295324069183a83a068022a082a010a53f81000000

private def hints8 : List Nat := [
0x228adc63886ef5de2b4, 0x92125041, 0xd9482977, 0x1c43964b1f9, 0x495172b10bbb62, 0x4249f9f52944e43099b, 0x7fd05b5e, 0x7116f90f22180c89, 0x4b094a0b, 0x2ec388b7aeb5fc704c2afd, 0xa31be, 0x243c8891322dfcc8c,
0x7116f602bcd811c8, 0x1e13a84b1a91fb, 0x212358aeca527e2ae41174, 0x1ac612438371cc030a9ac8, 0x2a5574ef5df26c, 0x886a9945c0e, 0xef5df26c, 0xad15e3c8, 0x544a6545ba9, 0xaf95abc8, 0x4c699103a0829d, 0x55eae9debc4438f05e1a36,
0xf09e3a36, 0x86d0e3ca, 0xa78b58cb, 0x5c127368, 0xad15b04e9a6a794ec11, 0xae55dbc6, 0xf19573bc76686cbbbc7, 0x5dcb6907, 0x3d47c11f4a45ac1d0f9, 0x2dc7b16b, 0x47d2903a, 0x750f18d2,
0xbb16f35062ccfacd, 0xa94bc, 0xfb875808fde00a06, 0x5f4bf2f8, 0x1b234667451c22, 0x1464420082e, 0xe22de3b0913ea, 0xd987f, 0xb0d2683c, 0xa2150c15, 0x772eed1fa684e2e29c5abc, 0x2b4578f25c5267,
0x124d2323c080ee020a51, 0xec5d7a2d, 0x1b17a4670cc3e6, 0x818fb35f, 0xbb0e22debad721ba, 0xebcf1, 0x10930a770ebd03, 0xbb0e25d43f640174, 0xda9b4a82, 0x93cbb979466e91d3297, 0x6b1712dcb91749c4, 0x9dd3c041,
0x8f51cbb7, 0x170adf3302b4092fc, 0xa3c635682ce3302b4092fc, 0x3302b4092fc, 0x2d8324cc16e99e, 0x332024770e32f5, 0x1e547e90522, 0x4f89e53d101, 0xdadb6248, 0xf3dea992, 0x67cd02d9, 0x500d17cb95719cb,
0x1052080db, 0xf15dfa18, 0x5bc712d0, 0xee5db23c, 0x72ce910a, 0x3686b8dc336, 0x105b8a4c, 0xb0d628f7, 0xdb1b6a81, 0x2884dc55c3b, 0x2ae1dd352e0d9db324c, 0xcac791af2e6ca22d45b,
0x6d0d73285b116cb9c5a, 0x4297b989, 0x4ac9689f, 0xae15bbba, 0x758eadd3a10, 0xa3d47413, 0x104e092a2, 0x541a84a71503ad, 0x8848654311e81e83d073ac, 0x105a0c22b, 0x7d0f9319, 0x8c119159,
0x38cbc959, 0x2764c88c293, 0x4c086290, 0x58d4a42a4388ca90, 0x79cfc33d, 0x1389c91c096, 0x9bd38096, 0xbbd7a1cb, 0x1fe5b84219d36cf482c9b1, 0x1eb3d1338674cd34f, 0xbe580183, 0x411b7250,
0x2f564e21c3a3f, 0x4497b184, 0x6c4da903, 0x1cc22165181, 0x26e19c3d87e, 0x4dc9a954, 0x9a935868, 0x12f286c5dc7244, 0x565cf255, 0x1574acd4b, 0x32e650c9931, 0x4c49f9a4,
0xac85d0d648025c834f730a, 0x11a2652f29d52239a, 0x57cac15638c, 0x52aa894937a, 0xc658f983, 0xd62e24e5a38a7, 0x4b3dce791a, 0x1c480418400, 0xd62e24da028a7, 0xda1b513ef6e541d1, 0x3da83105b0d, 0x60efb4f7163,
0x648cb338, 0x758e8929, 0x628d94809044fa419bc, 0x3dc7acb2111, 0x3c90b, 0x7a2ce17426d66cc5480, 0x358b70d9310b50a700b, 0x232c64, 0x8480285049489805, 0x73cf0902, 0x1ac030a9ac8, 0x7dc83548672116208e4,
0xc7d8e984, 0x5f8beb18, 0x219879e6, 0x5e543960, 0x23d472e35c8a6b, 0x1572ad7209c139b92, 0x9cd35828, 0x28554e41c923a, 0x4e1c8a43, 0x2dcf65ee1b131301d8ba01, 0x28a310a37a, 0x98d2d0cf,
0x8890eb8d, 0x8bd1ab7e, 0x24648357dc92aa, 0x45f73867a91, 0x3175f6804e9c07, 0x874e09c0a6d, 0x2210da2ea5e47192a, 0x2804cc7019a8d377943c6a, 0x23d47c, 0x468e09ca5fe43640174, 0x91d02a47c90, 0x678849791c77849526b,
0x6b1712dcb256b9a8, 0x5ae6c4d4346064674cf2db, 0x7ecfe63d1d937676812d53, 0xd85b01c8, 0x1092e2760ed80f, 0x719ae1ca39c4689f055, 0xe81332726a0c58cd, 0xaa6756d996, 0x2125b8a09393986ecd43d9, 0x25350730ddbd9, 0x740df91abfe730f135c, 0x2b155243dc6a43,
0x1da37623e1e8ab, 0x212358a08b11c03d2340aa, 0x610c4b20, 0xece13, 0x149a946e45e543934, 0x2e4a1543374, 0x33c10a5e, 0x11ba4571ae3dc221a, 0x2de5ae69cca348, 0x1712dc62cd42cd, 0xd715714e1e103, 0x1ac5b8d31995b0b7570992,
0x1ac5b805996b4ccd57a9c1, 0x3b463bef, 0x6a0d3103, 0x11be1c021, 0xcae728eeb5c, 0x21235812bf4206624ca2db, 0x144a9388703205a38, 0x21235b27509, 0xa5948021, 0x214b4509bea33, 0x8497122ec1a228d5, 0xd273c4c325,
0x658db2db, 0x39a6edf945e, 0x4adf78be, 0x1285f8f7b06, 0x848d63506c40d893, 0x321bb264, 0x8cd1410c, 0x38006c8e19e, 0x187cf0327, 0x986c072ce9c01]

private def tags8 : Nat := 0x82200793c1a21a0014300070380e1200ac76082a140d104fef3c61110211a0862084420373f73fcfffff7fffe337d860561b65e83004dbab9e72871208124d5

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid8 : mixedBlock 11 (pick history8 mask8) out8 tags8 hints8 = true := by decide +kernel

private theorem good9 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history9 :=
  extendExport a 11 mask8 export8 history8 out8 tags8 hints8 (good8 a hs) valid8

private def words9 : List Nat := [
0x22873866821, 0xa84a1b94c371c3e2, 0x2abaab6e494c3343e2, 0x42ab65a8d43343e2, 0x2abaab6e49c3343e2, 0x259002d40, 0x2287386681, 0x66c0057d7, 0x557556ddb7e9283af3f, 0x29bbb0d47, 0x228686681, 0x7556c018de14d,
0x2281e681, 0xac6e0079773f, 0x8ce11ba4cb, 0x4a7d548a3d3f, 0x4e148a3773f, 0x17940413525, 0x2ff73079a9995, 0x6fdd42009a0cef, 0x10100000000037ee5004d4ccef, 0x20200000000052e5004d4ccef, 0x3279d30fc3dd846ee2, 0x1000000f28b25154ca28004,
0x200000000064e50047be96f, 0xafbaaea93ea01ff3f, 0x4000000003afba84cdd57a8d7ab2e2, 0x20000000005e50047be96f, 0x4739e55c3776ffb5, 0x533a12d8339bb5afdef, 0x1000000000ea555d3512196c2773f, 0x965b21031e4262, 0x552ba195d03bb1fbeacaf, 0x4254aaba2abaecd86fdc6e3af, 0x100000000036529a82dfe973f, 0x10000000003652983dfe973f,
0x800000068096a555d3c21bc6573f, 0x20000000006ca5005fe973f, 0x640a8d283aa13, 0x10000000002f2a982dfe6773f, 0xc9ce04f2a5e2, 0x10000000003270aa4b7952973f, 0x404b697743dfc6f2ee2, 0x404b4aa875556540dfc7eee2, 0x4de098673aafeea6a2aacaad9f9cfb8d62, 0x404c7b33aa7e539d50aea8002, 0x426f5d09b5ce7542baa6ae804, 0x2f0c339d57f7575abaac8cde6fdc6573f,
0x20000000005e5005fe973f, 0x200000000064e5005fe96f, 0x14ce8656471a95a592f, 0x150628ea3, 0x8000000001752ce8f7a95a592f, 0x20000000005d25005fe96f, 0x20000000005e5005fe96f, 0x4500e84a01ed6, 0x41376557647559954c9b256, 0x13d642501ccb42d6, 0x1380c8007256, 0xc9219001d40,
0x4b6aa76ef5f9d042fa3773f, 0x5f2090742f, 0x12e4a0585405484, 0xbd575dea7d3aa54573f, 0x1010752abaa5ae8b2022, 0x124126, 0x13000000000001004, 0x4c000000780001, 0x13000000000900004, 0x13000000000058001, 0x13000000000050004, 0x1300001800003,
0x26000000000d04, 0x4c000000000000d2, 0x980000000000181, 0x13000000000000181, 0x98000000000000d4, 0x2600000000181, 0x9800000181, 0x26000000000000381, 0x1300000000005801, 0x1300000000000381, 0x1300000000078001, 0x1300000000028006,
0x9800000000001801, 0x9800000000001002, 0x4c00000000000781, 0x4c000001000, 0x26000007801, 0x9800000000581, 0x980000780003, 0x26000000580001, 0x26000000000050006, 0x26000000000078001, 0x26000000000001006, 0x4c000000000180001,
0x26000000000900006, 0x4c000000d02, 0x130000003801, 0x130000001004, 0x2600000000000581, 0x98000000000381, 0x4c000000000d06, 0x98000000001006, 0x9800000000580001, 0x9800000000900002, 0x2600000000804, 0x98000000000002000,
0x4c000000000000581, 0x26000000001801, 0x26000000001002, 0x13000000000d02, 0x13000000000781, 0x26000000038001, 0x26000000050002, 0x980006800004, 0x98000001002, 0x98000001801, 0x4c00000000001000, 0x2600000000007801,
0x98000050002, 0x98000038001, 0x130000050004, 0x130000058001, 0x1300000000480006, 0x2600000000180001, 0x13000000001000, 0x9800000007801, 0x4c000000003801, 0x4c000000001004, 0x4c000000050004, 0x13000000381,
0x13000000806, 0x13000000380001, 0x130000000000581, 0x130000000001a00, 0x130000000d06, 0x4c00000000050000, 0x4c00000000018001, 0x4c00000000380001, 0x4c00000000900000, 0x9800000804, 0x980000000780001, 0x980000000480004,
0x98000000000380001, 0x98000000001200000, 0x98000000000018001, 0x980000000000a0000, 0x260000000018001, 0x2600000000a0000, 0x98000000050006, 0x26000009000002, 0x260000012000000, 0x260000000380001, 0x4c000009000004, 0x260000050006,
0x260000078001, 0x4c0000180001, 0x260000900006, 0x9800780001, 0x260000000002000, 0x130000000180001, 0x9800000180001, 0x4c00000028006, 0x4c00000078001, 0x4c00000000806, 0x4c00000000381, 0x2600000780001,
0x2600000028004, 0x260000001006, 0x130000900004, 0x13000028006, 0x13000078001, 0x9800028004, 0x98000000005801, 0x260000005801, 0x26000000000005801, 0x130000000007801, 0x4c000000000007801, 0x4c00000005801,
0x13000005801, 0x980000000003801, 0x2600000003801, 0x9800003801, 0x13000000000780001, 0x98000580001, 0x1300000080004, 0x130000780001, 0x4c0000000000001a0, 0x980000000028004, 0x980000000058001, 0x130000000000000d6,
0x9800000000038001, 0x9800000000050002, 0x4c000050000, 0x4c000018001, 0x1000008080001, 0x98000000d04, 0x130000000181, 0x4c000000000181, 0x13000000018001, 0x13000000050000, 0x10000000005808001, 0x12803c,
0x11406c, 0x1280e4, 0x128003c, 0x4a002c, 0x4a00a4, 0x2d03c62, 0x9402c5d, 0x26802d20, 0x2240244c, 0x40301e082, 0x95401e6, 0x2a0009b5,
0x2a0862, 0x190c204, 0x64166e, 0x566050, 0x1780e71, 0x12802e42, 0x54e1a0001, 0x4a1cb, 0x40000000001c568001, 0xe92f1, 0x41041280001, 0x20217428001,
0x9743d4, 0x40408408001, 0x14929480001, 0x2a354080001, 0x20226448001, 0x168ad680001, 0x80a4948001, 0x2080c9081, 0x10108108001, 0xc899080001, 0x2694d080001, 0x24a49080001,
0x80b4568001, 0xc899280001, 0xa8d5480001, 0x1d05a8080002, 0x9541e480002, 0x94d01280001, 0x226404480001, 0xb4501680001, 0x217404280001, 0xa4901480001, 0x408404080001, 0x15e82c681,
0x955e482, 0x24a49280001, 0x20235468001, 0x3a174080001, 0x3a506102, 0x2a0d862, 0x2a354280001, 0x1480614d, 0x11201e957, 0x25069287, 0xa5e94801, 0xe832e83,
0xaa82e404, 0x14800614d, 0x10955e001, 0x2047d55, 0x2002000d6ac, 0x1095d406, 0x10647d06, 0x25902d400, 0xb540e682, 0x57e97807, 0xb41eed00, 0x2a0860802,
0x2286a487, 0x205ab72, 0x2280352d, 0x5c04cbc, 0x200000500003c948001, 0x97403d04, 0x9af6ab, 0x177b4506, 0x1d505810, 0x10100015a12, 0x2000000000b1af6804, 0x190064a80007,
0x204007d55, 0x1527c56, 0x1255726, 0xa41e9481, 0x1d90c12, 0x54006128003, 0x1901cd081, 0x169fa283, 0x228352805, 0x24840e086, 0x109fa4d, 0xa55f3a06,
0x15010a9a005, 0x7c1800015d0, 0x54040404783, 0x9670d1e0802, 0x965e96805, 0x16a8164c83, 0x106542c87, 0x56472482, 0x24cb84200, 0x15040c162b, 0x1277c2106, 0x2a35405a7,
0x5fdd6c01, 0xc8121550005, 0x2750097281, 0x99a6fab, 0x1790b3bd, 0x155064af, 0x114a1ea487, 0x21024a94007, 0x1701786a4, 0x40003400990a802, 0x8641e195, 0x158679f003,
0xac816ad02, 0x233c60000292, 0x10aa800995, 0x54b04e681, 0x407a0400f450, 0xbde176a806, 0x47a0400f450, 0x7557320a6, 0xa400065614805, 0x239dc321801, 0x808613c21002, 0xa820fcc0e7,
0x32126420201, 0x497f1ef87, 0x11aaa041e4002, 0x4fd020007b26, 0x201d2900fdd6, 0x1d04ba034c, 0x9251efc83, 0x15854d016a6, 0x4a1e0dc03740, 0x925780000add4, 0x925078000add4, 0x4724a00006dd4,
0xbcd2849281, 0x22b8ad0841, 0xb40f51649f0, 0xb4f51649f0, 0x80000000000284aa91c96, 0x13546a84b50002, 0x80eaa9a02c20, 0x9a0d265c7e0, 0x541da41e195, 0x19913205e40002, 0x76402d2a96d, 0x25019079d7f,
0x85854d00eaa6, 0x27f05d02f77, 0x2b720907457, 0x4e148a3d3f, 0x5cc0404045a80b, 0x26d385dd6ab, 0x4480069c9726587, 0x742a0202000fd0e, 0x54ba05d04a4d, 0x2501b7487c5f, 0x9547283a6dcf0, 0x4f6a0192ba957,
0x40010000000014fe4ec0c96, 0xfaffd5d694d, 0xb82575423b4126, 0x249552054fd5000, 0xaa4d5d5c16681, 0x410aea0caccab, 0x12437575423b4126, 0x6dab32a1d41d64, 0x118e420a34213c21002, 0xee8542a09143a34, 0x24cbd817b05e450000, 0x234e06b291d213b2a4,
0x426f5d09b667542baa6ae804, 0x100000080001, 0x129a50011, 0x40024000000780001, 0x8090000000180001, 0x20000b080080001, 0x292814382, 0x9406c7851, 0x1531eb54c339d50aea8002, 0x17dcb8b748de4f2fa2ec806, 0x20850, 0x400000145c,
0x804b8080001, 0x800000243e, 0x2004f8080001, 0x800918080001, 0x80049cb00004, 0x1000938080001, 0x2000958080001, 0x10004ac700006, 0x400035c680005, 0x8000681980004, 0x80c, 0x100000000145c,
0x100003c5b80001, 0x80e, 0x200000000243e, 0x400000c3d80001, 0x800001c1f80001, 0x1000002cf180001, 0x10000048cf00002, 0x2000003cb380001, 0x20000049cb00004, 0x8000000c7580001, 0x1000000978600000, 0x10000001c3780001,
0xa82, 0x80000004b8080001, 0x400000025c580004, 0x800000026c380006, 0x100000004d8080001, 0x200000004f8080001, 0x200000004f8300000, 0x80000000918080001, 0x4000000048cf00002, 0x8000000049cb00004, 0x100000000938080001, 0x200000000958080001,
0x1000000004ac700006, 0x400000000978080001, 0x400000000978600000, 0x400000c1c5c, 0x4000024045c, 0x800000c2c3e, 0x8000034043e, 0x20000006830, 0x4000000f012, 0x400000004f2, 0x8000000f014, 0x800000014b4,
0x10000000f016, 0x100000000c1c5c, 0x5c045c, 0x1000000024045c, 0x200000000c2c3e, 0x6c043e, 0x2000000034043e, 0x8000000006830, 0x1000000000f012, 0x100000000004f2, 0x2000000000f014, 0x200000000014b4,
0x40000000002476, 0x4000000000f016, 0x100000000006860, 0x10000000001e020, 0x400000000007b81, 0x800000000007d81, 0x1000000000007f81, 0xf830, 0x8cf2, 0x400000000000f012, 0x400000000000f181, 0x9cb4,
0x800000000000f381, 0x800000000000f014, 0x1000000000000f581, 0xac76, 0x1000000000000f016, 0x2000000000000f781, 0x17860, 0x4000000000001e020, 0x8000162dc58004, 0x400025c6a80003, 0x40002547980004, 0x80000000000786,
0x40000000000784, 0x8000481a80003, 0x8048380001, 0x20048780001, 0x80090180001, 0x100090380001, 0x200090580001, 0x4000004d80001, 0x8000004f80001, 0x20000009180001, 0x40000009380001, 0x80000009580001,
0x100000009780001, 0x800000048380001, 0x1000000048580001, 0x2000000048780001, 0x8000000090180001, 0x10000000090380001, 0x20000000090580001, 0x40000000090780001, 0x10000015c58004, 0x4a1f, 0x1d05a800002, 0x1680ad00,
0x5c04fc, 0x400000a00007808001, 0x22b4506, 0x4000254780005, 0x80800015d0, 0x5400404783, 0x2f200bd, 0xbde76a806]

private def out9 := words9.map unpack

private def export9 : Nat := 0xffffffff8fffcffffffd34d5424907fffffffffffffffdffefff9ffff67bfffffff7ffff7ffffe0f6027fa19186c0607cff6688c71bd0065ffc80440008852a0

private def history10 := pick out9 export9 ++ history9

private def mask9 : Nat := 0x7ffc7ffc7f7c7ffc7ff47fb47fb400007ffc6bfc7bfc7ffc6ff46ff06bf00ff080007fec7ffc6fec47e007f06bf0390401000002000483f00000000100007e9000000000000001451000240801001014440040200002540000000008000000000012000400200001000002a00200001207ff80000000a400001400000220800000000000000000500000200000002000200000006c000200000000086180681185d800200208401a8000002a00541e780021000012900084b8000000030820008000000070430c000000000000008000018000400000000018000420010000000000000000000060108000000007060908000000000020b000000000340420000400101000610001102a1cdbed0c1db723388ef7fc78378bfdbce3fced5f0723c04828200007b7cfac005802902000a1820080010430028020402c0b0c8642098213000282a4488c409004000040080000262400001002500202001802823fbe6fe800000140200100008000006480219000320013000041018104460200a0080900188012020106c1013072c0100480042809208c210408ca41401212904820001a981801683ce794deda9aa02c7009080000c760000080403388c501a65402568a3c4000080000ffc1f242a00056dea821f91015284083249103805c000020000000430000b00

private def hints9 : List Nat := [
0x2b85d0bca43, 0xfd2b88f1211c9, 0x68278314620c5a4b, 0x1fa584ae1757147191a82c, 0x1160c334841918b5d, 0x42332, 0x248584279a52fc1e91218b, 0xca6538066, 0x2414ea624c401b, 0x9bd15866, 0x765c79ca02c254e0248, 0x628c5a6f,
0x9512a9f9, 0x1fc400940791f1, 0x7dcf8927, 0x49d291f6, 0x920fd2c28d0141c9, 0x4248590226b, 0x2583e95a40080ca887f, 0xa71a1, 0x1b0b60, 0x18a312, 0x1b3365, 0x1b2362,
0x1b1b62, 0x16eadb, 0x185b0a, 0x1a8b50, 0x197b2e, 0x1afb5d, 0x1af35d, 0x16f843, 0x14d844, 0x1b5b69, 0x19e33b, 0x19d339,
0x19fb3d, 0x19f33d, 0x1aab53, 0x1aa3d7, 0x1a9350, 0x1562ab, 0x156bda, 0x179af2, 0x16d2d8, 0x184306, 0x1b836f, 0x1b8b6f,
0x1b6b6c, 0x1ba372, 0x1b9be2, 0x159935, 0x1612c0, 0x160ac0, 0x1a2946, 0x18c316, 0x18bb16, 0x18d319, 0x1adb59, 0x1ad359,
0x170ae0, 0x1bd379, 0x1bc376, 0x181300, 0x180bf0, 0x17f2fd, 0x17fafd, 0x182b03, 0x1823f4, 0x16cbdd, 0x15aab4, 0x15b3f7,
0x1a3b46, 0x1a43f9, 0x15c2b7, 0x15cbfb, 0x1622c3, 0x162ac3, 0x1a0b40, 0x1a13ff, 0x17aaf4, 0x17b2f4, 0x187b0d, 0x18730d,
0x188b10, 0x15203d, 0x1532a5, 0x17dafa, 0x191b21, 0x191321, 0x165aca, 0x1a5349, 0x1a5c0c, 0x1a734c, 0x1a6c0e, 0x14ea9c,
0x19bb35, 0x19b411, 0x1c0b7f, 0x1c0413, 0x1bf37c, 0x1beb7c, 0x194b27, 0x194417, 0x18eb1c, 0x183bde, 0x195b2a, 0x19632a,
0x189bc6, 0x1682cf, 0x168acf, 0x16a2d2, 0x169c20, 0x1512a1, 0x192b24, 0x18fb1e, 0x1782ef, 0x176aec, 0x1772ec, 0x1752e9,
0x17403e, 0x1732e5, 0x1722e3, 0x166acc, 0x163ac6, 0x154aa8, 0x1552a8, 0x15029f, 0x18dbea, 0x16742c, 0x1b7076, 0x193423,
0x1bdb79, 0x175ae9, 0x153aa5, 0x198b30, 0x1712e0, 0x14f29c, 0x1b3bc7, 0x15daba, 0x16e2db, 0x16442d, 0x1bbb76, 0x199b32,
0x19a332, 0x1b53d2, 0x1ac356, 0x1abc43, 0x157aae, 0x158445, 0x16b840, 0x15f2bd, 0x15fabd, 0x18630a, 0x17caf7, 0x17c44b,
0x7cb62, 0x71961, 0x5c161, 0x7215c, 0x2f8eb, 0x51161, 0x5095c, 0xaa1bc, 0xa3c51, 0x8d975, 0x6a9c7, 0x68ad6,
0x4b95f, 0x459d8, 0x3968, 0x6194, 0x2f16d, 0x25903, 0x5215c, 0x51977, 0x1b1e5, 0xb911, 0xead6, 0x1298d,
0x12dad6, 0x1442d6, 0xa515d, 0x143ad6, 0x12f2d6, 0x1302d6, 0x144ad6, 0x12fad6, 0x142ad6, 0xa59c9, 0x1422d6, 0x12bad6,
0x12cad6, 0x12c2d6, 0x1432d6, 0x12d2d6, 0x12ead6, 0x98042, 0x979de, 0x1462d6, 0x148ad6, 0x1472d6, 0x1482d6, 0x146ad6,
0x147ad6, 0xab0bf, 0x9b911, 0x12e2d6, 0x1452d6, 0x130ad6, 0xa418e, 0xa990b, 0x1312d6, 0x8f1b4, 0x8c1c7, 0x8b1bc,
0x909cb, 0x789b1, 0x79997, 0x8c9d0, 0x899c2, 0x7798c, 0x6910c, 0x73981, 0x6e994, 0x47996, 0x70911, 0x3c1c1,
0x6f1cd, 0x561a3, 0x601ba, 0x5a98c, 0x731b5, 0x59961, 0x4937c, 0x5897e, 0x6d97d, 0x60995, 0x6f96f, 0x3e15a,
0x6c9a4, 0x5a1ee, 0x379cc, 0x3016e, 0x53901, 0x59cb, 0x2b970, 0x551e6, 0x261c3, 0x239bc, 0x309d1, 0xa911,
0x1499e, 0xaa999, 0xa8123, 0xa2962, 0x99102, 0x99ad6, 0x901d7, 0x8b9c7, 0x75129, 0x74841, 0x7617f, 0x5f496,
0x46995, 0x70124, 0x5b981, 0x4d128, 0x6c1c2, 0x6841, 0x2519c, 0x4f190, 0x311cc, 0x513b, 0x54152, 0x4da0d,
0x529b9, 0x19a3, 0x5499b, 0x1a10f, 0xc13e, 0x119a2, 0xac160, 0xab9b0, 0xac962, 0xa690b, 0x7a9ed, 0x679bf,
0x7720c, 0x5c8b0, 0x4293f, 0x72994, 0x5d2d6, 0x59166, 0x710fc, 0x33961, 0x26994, 0x4923, 0x299c7, 0x3616b,
0x3595a, 0x3695e, 0x2a13a, 0xf1a5, 0x8e1db, 0x8f9bc, 0x7b841, 0x612d6, 0x3a123, 0x5b16f, 0x531a0, 0x4fad6,
0x2b1da, 0x29176, 0x4123, 0x3486a, 0x151d4, 0x1c990b, 0x98969, 0xa6073, 0x7a1b6, 0x6b0d7, 0x568af, 0x28041,
0x8d1bc, 0x699ce, 0x74041, 0x5d990, 0x4e3c4, 0x242d6, 0x179c4, 0x881a3, 0x19bc4, 0x190dc, 0x768f0, 0x7b0c8,
0x55ad6, 0x5e1f5, 0x1d89dd, 0x16b447, 0x4a8ae27d, 0x6feb5a09b82624f198ac74, 0x63cb5a123206b2fadae470, 0x2d67bcc25830f8, 0x1510fe77cf0087, 0x3ac809030825f0bda25, 0x1e88ff, 0x2112a3,
0x203164, 0xa7ab1, 0x21e2bc, 0x216ac9, 0x21f2c9, 0x2102d5, 0x210ad5, 0x1e52de, 0x21eade, 0x2196a, 0x1e816a, 0x2152e7,
0x1f10e, 0x21490e, 0x212af1, 0x2042fc, 0x1ef309, 0x20d309, 0x1e3315, 0x20eb15, 0x212320, 0x20db2d, 0x20e32d, 0x22837,
0x208b38, 0x209338, 0x1ffb43, 0x200343, 0x20734f, 0x207b4f, 0x1f5b5c, 0x1f635c, 0x1e3b68, 0x21db68, 0x1f1375, 0x1f1b75,
0x209b82, 0x20a382, 0x20850e, 0x21d50e, 0x203d10, 0x21bd10, 0x9b104, 0x1f20fa, 0x9a8fa, 0x224100, 0x224900, 0x20590d,
0x1f6d1a, 0x17051a, 0x21cd1a, 0x21451d, 0x174d1d, 0x21b51d, 0x1ee105, 0x1f90fb, 0x1f98fb, 0x1e5908, 0x225108, 0x1f40fe,
0x1f48fe, 0x204963, 0x205163, 0x1e6967, 0x1ea107, 0x1f3909, 0x1a2109, 0x1a815b, 0x1e615b, 0x1ec95b, 0x1ae906, 0x1e7106,
0x1e7906, 0x1e9165, 0x1b4965, 0x221165, 0x1f790a, 0x1bb10a, 0x21f90a, 0x28dc2b, 0x28bbdd, 0x28c3f6, 0x2a8111, 0x2a7d27,
0x2b02d8, 0x287ad6, 0x288ad6, 0x2892d6, 0x28a2d6, 0x28aad6, 0x28f2d6, 0x28fad6, 0x2902d6, 0x2912d6, 0x2922d6, 0x2932d6,
0x2942d6, 0x295ad6, 0x2962d6, 0x2972d6, 0x298ad6, 0x2992d6, 0x29a2d6, 0x2afad6, 0x231161, 0x23b2d6, 0x24a98b, 0x24d0eb,
0x24dacf, 0x24f1ba, 0x2b0d64, 0x258160, 0x258ad6, 0x25f903, 0x2661af]

private def tags9 : Nat := 0xfffffffffffffffffffffffffffffd3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6e880141908068a0

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid9 : mixedBlock 11 (pick history9 mask9) out9 tags9 hints9 = true := by decide +kernel

private theorem good10 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history10 :=
  extendExport a 11 mask9 export9 history9 out9 tags9 hints9 (good9 a hs) valid9

private def words10 : List Nat := [
0x239dc32002, 0x92fe3d06, 0x124a3d383, 0x4084f081012, 0x546a41e195, 0x228e0947940, 0x4a0320f3a6, 0x4e1487d3f, 0x640404045a80b, 0x82a0192ba957, 0x420027840840cf2, 0x800200000000299cec0c96,
0xa4d5d5c16681, 0xee8542a09143a5, 0x17dcb8b748de5efa2ec806, 0x5c584, 0x400000000024584, 0x800000000018084, 0x6c386, 0x800000000034386, 0x1000000000018086, 0x207e8a0b9684a2, 0xbe809323ccca802, 0x2633c19bcb3f,
0x43566557642a355991dc9cf256, 0x9e56de41209ca2, 0x4084de109877a335f2e64294a84, 0x4e02554b0801d0, 0x204214255d551d7542d729c10, 0x8de11877bea6af20baca8cd3e9f7d970, 0x81085095755475d5d51c77d970, 0xbd6de41209ca2, 0x8000780953aaa5ea82450, 0x277b9d5d685b69450, 0x20433aa7ea82540, 0x27012aa5ea806,
0x46e8ee5de412087, 0x44abee5de412087, 0xabee5de412087, 0xbee5de412087, 0x4b7ef259e0c83, 0x6e5de41c6087, 0x6e5de412087, 0x6fde412087, 0x65fd5412087, 0x19d1438761830, 0x65fe412087, 0x21581000,
0x2b325968d0456f, 0x5664b2d1a080f, 0x97de412080f, 0x97de412087, 0x7de412087, 0x955412087, 0x96412087, 0x665740a08f0, 0x200007add43f95ca67422f, 0x6e654c1e087, 0xaea424d85f5e2, 0x800000000592a0d692426e5,
0x1f31a8d50ba63d1, 0x8ef201ba6f1, 0x96e4edc3f9d042ef773f, 0xdcca802080f, 0xceaea542adfda50, 0x332aa0d05be50, 0x665541a0b430, 0x20030a816105410, 0xdcca802087, 0x5ed541a08f0, 0x5ed541a087, 0x1b0a802080f,
0x1b0a802087, 0x10a802087, 0x129630be65f42cb, 0x2ff770f524d52d, 0x6674015687, 0xb4aba14065ad, 0x95a04cef7baf70cb, 0xc94015687, 0x2d7f01f9bcd50f, 0x2d7f01f9bcd57, 0x7c032a2aac20, 0x12c9406f2087,
0x4fc2ee280bd96, 0x64a037904b77, 0x5c032a2aac20, 0xc9406f2087, 0x64a09904d57, 0x2fe0559379a60, 0xc9413209a1, 0x4fc2ee3c3c7aa10, 0x667413209e0, 0x7e5d4195f5929d6ad, 0xc9413209e0, 0xfcb805566c6ba9d7,
0xc94132087, 0x217771230c8af77, 0x13bb806ce4faf77, 0x81fb58746e5, 0x1ff00bd843bba5, 0x40caa81f21420, 0x4352a84ed95000, 0x435d955d072a34a5faa0, 0x199017002, 0x1928020962, 0xcce80209e0, 0x19280209e0,
0xccbf80208741, 0xcccbf802080f, 0x1021ed9f0, 0xcbf802087, 0x192802087, 0x10002c1caaf26aee4acaaab5547df5d, 0x426f5d098673aa15d525565402d6, 0x452ee552ba7acaa84086, 0x43b269ba842b6aeabb6284a04a596, 0x17ce8536f0b5426f36, 0x2f9d0a6de10426f36, 0x84de109872a49faaa73b7398612b,
0x8000001637846f53909742c8aa02, 0x2f578a550abbdc9e6556eecd4e76a577550b, 0x20823a5e4ec2f50adcc9bc3be2, 0x2f9d0a6de10426f7, 0x5eaf14a33577b550fc8cae7d55b77755, 0x5f3a14dbc2084155, 0x410474bc9d864ea5b37931e962, 0x10e2e85d080001, 0x2b50416a0a8002, 0x108209b7d6d5d575d45555555d924a596, 0x5f3a14dbc208417, 0x4ae395dea6514045186f1,
0x40454bc9d8776cb6107da2, 0x5f3a14babc20817, 0x10a8b3e07a37d7, 0xbe74292420817, 0xca7543160e81, 0x17ce80420817, 0x2b0219a9d7, 0xa8b3e07a37d7, 0xc81219001d40, 0x200433aa7ea82540, 0x1316a480e40450, 0x1010b2aa12a543b9c73ea17b,
0x964bf0002e4a00, 0x12c9210211401e4a00, 0x25907ec04c351a42eca81540, 0xac89308005d002, 0x15fb9770a9546169c3e37, 0x16ce8020817, 0x40000000000c568001, 0xc84deab2130ce7542baa6ae804, 0x499093211400d64a00, 0xce8020817, 0x259d1f36753bc20, 0x20000003433f7b550b8db0c9f95e2,
0x20609be74019487, 0x8096955d514e59e93aa0, 0x2019be74019487, 0x157ce802087, 0xa967429a087, 0x1b2ce802087, 0x806e6755d53f43de2, 0x25914fbaeee2, 0x17ce802087, 0xce802087, 0x292fba64d08524f, 0xa4a14d087da2,
0x32a0d0742f, 0x4a14d05be2, 0x9aa084d04a6f, 0x1494509a0962, 0xe8aaf681e81, 0x149429a087, 0x9429a087, 0x12802087, 0x5255d2fe8607, 0x5255d2f9e07, 0xa4aa0f9e07, 0x1494f450340,
0x9ddd557ba31, 0x200000000292a2cad0af8c0, 0xaa4a2f9e07, 0x832a619ca3b2f81, 0xa42a2f9e07, 0xa4a2f9e07, 0x15241f9806, 0x1524230f8074c0, 0xa94a187c5161f, 0x149419e07, 0x4aa79e07, 0x434ee65de47559954c9b3e1,
0xfb95fb2b3f2c2, 0x1973e845d16e157, 0xfb95fb2b3f07, 0xbfc94a9d5bb05, 0x13f450fd9684, 0x3ee50fe86505, 0x3ee50fe8607, 0x3ee2fe8607, 0x3ee2f9e07, 0x94309e07, 0x4706401a82dd00, 0x9419e07,
0x10a80207, 0x5fc5586306, 0x2ef22ac83aa07, 0x4abee2a80fe12ad, 0x2b3abefe75dbd7db0e2ad, 0x5fc558607, 0x94558607, 0x67451a07, 0xd9451a07, 0x95411a07, 0x8d509aa1002ca2, 0x85e8080173a2,
0x400053b805dd4, 0x4000523267d2100, 0x109fa4800005, 0x2597973d38743683a2, 0x9451a07, 0x5772baa17f81, 0x2755d14f1caaf, 0x2b53b17c11eaf, 0x1280207, 0x10006ab325aaaac80c0, 0x14b757fb2698c4d, 0x5c50c00dd9682a02,
0x42760054daeeaeccfb82a02, 0x816b2155080bc1521d992804, 0xa851d600ead006, 0x12aaba953275b35417af, 0x10f275b1bc7af, 0x21e4eb63781f, 0x32f1765a4af, 0x100000160429481, 0x13c0600025540, 0x3a000baeac32b2a0355d954, 0x204332ab63781f, 0x26aaaab237b55537575027355d954,
0x4003e0201ae8b6aa6a1502955d954, 0x100e66fcc60201e9248140, 0x104a78c02c15002, 0x102e54b3ba1400e48140, 0x10060e80807addbb57b55495aba2, 0x55a5d0a0001ed4, 0x816ad28143400b55dd4, 0x21c7ab63781f, 0xa9de71d55755ab7d1, 0x21deb63781f, 0x92a0b97f, 0x1126b92c8c0,
0x1127e52c8c20, 0x21dfe3781f, 0xbcde080f, 0x5ffb2aa2ca84c0, 0x2b250cc80f, 0x2b259c2ad, 0x233c8556555200af, 0x815642a080f, 0x7452f95541955d9dd1, 0x10e5754aa83320eaf, 0x2ed29333e37, 0x190d8700b141ad6,
0x40000005840e00290802, 0x19080a42e973aaf2e154a9aaa56, 0x642150a49485d51e42150802, 0x4202901f595d9d57b575754a9aaa56, 0x100004274a87d5202, 0x1000000384a13c60584210aea802, 0x8000000c908080733210855dd5552022, 0x8000000b0810080001, 0x10000003caa85420290184210aea8140, 0x800038640355d96, 0x21dffea00f, 0x655a080f,
0x2e000b09e433aa72d1fc0, 0x2900035d3c86754c2fc0, 0x5541509e300c2725403baf, 0x5541509e300c270ec03baf, 0x890100d76410dabab4ef4df, 0x15c8001219005, 0x56000faab0cea805, 0x15000292a0f7af, 0x4c0007ac8aa71c3e1f, 0xbb5542020006b21081d4, 0x1370eaa84043754657f50ddae84efd3f, 0x4ba78c01e15002,
0x40b04a9295202000e40, 0x43bfc600f, 0x67c76050, 0x21b341b3f0d8cee15, 0x2e6802406ceaba64af85c0, 0x2e001d643ca805, 0x55643210100d3aba1284502, 0x134003baa7a4cfcbcbed5eee15, 0xa920095d036fff0f96490, 0x4000abe49e5e46780, 0xb800280d9d574c60c8470, 0x10410,
0x170002afbecf3e326643, 0x124003ac9d5aaab21ea94, 0x40017eb3e6f6755d3f0be3f0, 0x29bf25201aee84a000, 0x401f647ac00007a2, 0xac9600032b2000, 0x76403000019d96, 0x192aa974990850f2a40dd0, 0x657555767499080195209d9d0, 0x32baaaaef20009aee842a5570b9d9d0, 0x3255528e7050f2a402dd0, 0x565540d0a81f2002,
0x1d595509499484201cb402d6, 0x16b4c5580018200, 0xcaacaaaeca86709dd0732a994c9325d0, 0xcaacaaabbc80835d774332a5594c9325d0, 0x65565557647483ee839954ca675b25d0, 0x3ab2aaaef200d535dd0cca9567edfdb25d0, 0xcaacaaabbc8082bd774332a997a4725590, 0x2e00055f7d9e5e4607, 0x2000024a84b5140, 0x4000abe49e5e4607, 0x15f6e9e5e4607, 0x13f4001b0ecf3f36145,
0x840dbcaaa281f0, 0x200075f7d9e7c6780, 0x1081b795540c10, 0x40016faa39b3aae9bcbfe7c10, 0x17f9c20, 0x2be49e5e4607, 0xb8025db1870, 0x439e5e4607, 0x2a5e8e9db5050, 0x1700029c73679953f7f9c10, 0xb800157d4736755953f0f8a3f0, 0x170002afa8e6ceab2a7e1f1410,
0xa832969e707e874a06, 0x2bea39b3aaca9bed4fe3f0, 0x2be49e7c607, 0xb8025db090, 0x439e7c607, 0x159c728f2410, 0xa4ff3427090, 0x74b3a5b387, 0x1000e1182ab3e2b640, 0x1064200067ae8030, 0x27001aafd2bc502, 0x20400e1a96f4aab2b60aaec10,
0x800d57e95fa902, 0x2d3d50debfaaeab6d7ce3f0, 0x1d02e943866f4b32a037777, 0x103e94001fa50, 0x2be5955754201f0, 0x2a900025fd429283, 0x1559d5010548e9555900940, 0x15537d50105528e9508c2b2940, 0x574b2b2a03a02b327842dd4849d0, 0x40000c639080e8599086b210b4502, 0x1d01e6866f4b32a03d7f0, 0x21d99d5001086d2a37f31d82ad97777,
0x5776656540356647dbffbb8dc3b3a50, 0x22c8400840c5006, 0x2ba00b2b2ab69bd7f37d2d45d7f0, 0x67f5642020a9f49cd7cc61597640, 0x43593f01054fa6f4d7cc61597640, 0x4201ab2aa7321bd7f37d2d45d7f0, 0x86418005d59006, 0x3aaaaab3a990a8df7548e959006, 0x10a43800210c806, 0x80003eaaaaace8215b07548e959006, 0xe9402c000ba50, 0x80003eaaaaace825b07548e959006,
0x100007d555559d04a01548e95902902, 0x1d559d79c00b59006, 0x1d555559d0a0154fa4efe632d457d7, 0xaaaaa9baa804aa7d277f39b2d457d7, 0x150aece825000001, 0x292815c00042502, 0x42aab26fa14032a1cefef0854157d7, 0x954b2a10aace84ca876aa82baa1502, 0x2bea1bd7f37d56da8a3f0, 0x1908f7a5379997923f0, 0xa40ac84aaa39c6e5, 0x77e437a53f556db8463f0,
0x20000000e9000e6437a153795b70c854e3f0, 0x8006ab21bd0a9bcadb86fd4e3f0, 0x4bb2ba01aab4debf9be933a35d7f0, 0x208580001410, 0x3ba00df550debcb9bedb86dfca3f0, 0x55416002d55006, 0xba855d7c0153ea539acb956282, 0x20b01e4940, 0x2e55bf01054ada96f4d65cc61597640, 0x10a0012a095c504, 0x5200d5b550debf9bedb86dfca3f0, 0x200d5b550debf9bedb86dfca3f0,
0xeaaaaace8282a474aaaca424940, 0x295537d303054ae54efe7210e7c2a3f0, 0x52d3c01a9d0806, 0x85a2e850d0da1002, 0xa8393ea003e40, 0x5755765677c72015d0695550a11540, 0x150316a002d540, 0x866765e3707a836aacc94205540, 0x2baab2b2aaba036541a555664a0975540, 0x15d55d9d355469402c3200, 0x1000035955595995341207c943200, 0x15bbf8182caeadeca9dfce6ecf6ffaaa3f0,
0x2b6a596754201f0, 0x2be596754201f0, 0x2be59675420f0, 0x57cb2c8420f0, 0x52531ca5509cf7e5, 0xa892c8420f0, 0x237f2c84200f, 0x2a6b5595012ebdcb2610c8466eed5502d4, 0xa82a1356c1c2c5002, 0xaaae80264c3333e633776aa815dd4, 0x7ca00784e950a805, 0x32ba01ab3261999f319bbdebaa85dd4,
0xafb7cb2f6105d7, 0x15f6f965ec2017, 0xcaa80d55, 0x54bf2c842017, 0x12936102, 0x76cef60, 0x540000caa9f202, 0x10017a5caac8f21420, 0x1f29e555555d692860, 0x15f6f9555ec207, 0x15f6f965ec207, 0x460003541e1d2,
0x150a63c00d54004, 0x2bedf2c84207, 0x54bf2c84207, 0x5452cec84207, 0x4001e11e96656d00, 0x5e5fa155594bc3ef, 0x1f2deccaaa8200f, 0x5207664b21bd142, 0x544c9bac84207, 0x5204b2b2109c6ff, 0xa8665564084052a0f4b20aa952596, 0xa866556404052a0f4b20aa952596,
0x200152adaa9d76564dc3af3efe3d736, 0x74242e7d0fa37, 0x1000a956d5437b2b26ef7af3eff36336, 0x544ccac842017, 0x544ccac84207, 0x541615bce8e675, 0x64aa00b400b484, 0x1d959590a96300fd95006, 0xaccb433e4948e9d006, 0x9641eb01c100546, 0x42ab2a6e1012c93ba3eeca83546, 0x10854dced40177543b3d957b0557de5cd740,
0x42baa6e1012c93ba3eeca83546, 0x85754df54015557543b3d957b38ffdcd740, 0x3b206b8a0dd006, 0x4b6d14637, 0x5ec2a6e76a00aaabaa1d9ecabd833ef2e6ba37, 0x52be5c9daa842017, 0x295132b32f6138b7, 0x2551ad74aaa1d03d70f, 0x2001d56a0aa80d640, 0x800001d7565675400401c206, 0x4104d283a502c284, 0x15d5959d500955d797742ab36f20cc0,
0x1734a675, 0x1002d4ba03670407a004, 0x20000075d59d3b0055d3eeaeee835454, 0x2594822655a280f684, 0x2bab3a76012aabaafb2abbba1551bc8aba94, 0xeaacacea8d04150fdd04206, 0x800000d76674ec0147dd5ddd0842d00, 0x295f2e7555ec2017, 0x2a0c840040c5014152, 0x4b3a68997dace81616546, 0x42b3ba0899256754070cb6546, 0x520bf480e9684,
0x52be5ceaa842017, 0x2be5ceaa842017, 0x15133b2f610ad7, 0xaf973b2f610b77, 0xa4000d2c86d00, 0x1000001a832100103d4cc806, 0x200000350aecea804cea87bbb32ab219684, 0x219d32ca01d6412d00, 0x8000d4d55555556cecdddcdcd4ef3efe6ab294, 0x218005957eecc86d00, 0x1040001d2c86d00, 0x15f2e765ec2017,
0x2a242f0c9370074b65544, 0x2a0c840040f533214b65544, 0xa8576754080162802, 0x2ba50c006e819684, 0x10a3fa4074b7740, 0x150aecea804c843ddd99990cb655640, 0x1f2decbb9b9bc84d75fd7, 0x2be5cec842017, 0x155b55aeca812ee5, 0x2be5cec84207, 0x544cec84207, 0x2a25db613457,
0x14a8190ac8425025, 0x92000001e4200203cc806, 0x49000007aecc8401aa6ab32ab7af2e6e6e0357777, 0x248000001c80280001, 0x15f2eee43aa0ae2, 0x9656ee04, 0x544ddc8420ae2, 0x544ddc8420a5]

private def out10 := words10.map unpack

private def export10 : Nat := 0xaad1c49000910c1620348f452005ca800305624091f80101020788268e4a90c6d4643c53e7c000120408010000c11001000041200000000020008004001fefbe

private def history11 := pick out10 export10 ++ history10

private def mask10 : Nat := 0x1240004010401240124010401240000000400240100002400040000000000041000010401240004000400000000076060a0220244041200ebe008018018a00a000000000000000965800107d2200e3e600058111b006b8e00210053800fd4727f26e4fdff56e22b07d2a854000108005d00008000102da100040008102d100402b50d503490b5d200281d0d00a00880281505107d1800280805113dfeb46d5ff73d000c356d5ebebb000031415bdfff0000000002d71871b7e0e32f2fe1c6390606ea90fe187337e36fc2a5b740830e1cba237b4c0a20234fe68ce540b30de0c12d558000009c0c02cd6880000ce0c12942880000f4fb8e397880004012d7f241da8002841791597670600773e79f9434679dffff9fb6f5671beffd9fb600c47a5ac70000008809a6808000004344900401000240000800000007b96096d8800004084027d2c1bca816edb00020000000000050282100008d0046420111044003100000000e0a00000004120700026400000002801a0200000400003402018544c880010088038003a00e0e3c040c0008402408000005304048020000000012510000008c1e4d0411fc188232834b41613fe0010bd06f30200c4006352ce400019030f0b042022401036e06400000203841e8c070000450807e09c20400200a12b09e39df798e2855d748c76fdd7a02a0360d8f988d0e4a40e130c2040028e19c258eb1f66a87978c039cc476f120bc7b9bfffe

private def hints10 : List Nat := [
0x31a3e, 0x32a21, 0x33221, 0xdc08e, 0x35a4d, 0x8c8a2, 0x361a4, 0x370a2, 0x378a7, 0x38a74, 0xc908e, 0x39249,
0x39a7a, 0x3abe2, 0x3e271, 0x278098, 0x17898, 0x9c098, 0x279897, 0xa897, 0x6c897, 0x646b798943c, 0xd99b38602c81de18349, 0x3460d4454ed8032f40600d,
0xb51b5438, 0x23846686dd651d, 0x579a8431980b19b64bf, 0x21a5f2788b727f, 0x1ed45a8434, 0xdb1b5438, 0x929279c4, 0x68d011ff9f139499974, 0xd19ff9ba9edec159, 0x1a33fef85eda7b, 0x23c3460d534010, 0x2e05aa7acf1b19,
0x2684d301d35bd7, 0xf525a214, 0xd19f042727a5026c, 0x346544a7a06, 0xd19f042727a5026b, 0x1a31068207714f, 0x127a5027d0ba6a289a3b, 0x3f0a4b0a, 0x4a6954cec16, 0x79ce2254, 0x127a4c34820de48ed, 0xd41a7afb0850d9b7937,
0x120d12b5, 0x706e1dc3474, 0xee808ffce8282019ce512, 0x1a33ff2c1e48ff, 0x12624a49e709e4094, 0x1a33fef25dd8ff, 0x1100e62e0, 0xb1adb1b543e, 0xb1988436, 0xca190489, 0x59107ec4183464, 0xdbd52c88,
0x1e026, 0x1700ed35e6838a, 0x9aed199dd92, 0x13f96c20679e0b145, 0xa513e, 0x1c6346795e9890, 0x718d1c9e9428810f9bb, 0x49e9387fc13, 0x12525c4ba5d60a26b, 0x868d30bb28484d073ac, 0x719132223d8790785b6, 0x91923c14,
0xb7668cffbbd77c96d31414, 0x84d3b2757c63a80630a, 0x4b99329d9083e3, 0x30a6f601217, 0x616c297cc32, 0x62add18fc47, 0x7bc1490a9a8, 0x131a662de, 0xb856f1cd, 0x3fe809211a676a9657491e, 0x712cbd9d41f, 0x55cb0d6147b,
0x434bdc2272105ce0a04, 0x4129b497d0ebed, 0x19137c6d05e63a2c1, 0xde1bbc6f, 0x3e5313bf, 0x272bef, 0x1792f140ab456844c, 0x722ad8be07d134815a5c5d, 0xdcdb7469, 0x7607d134815a5c5d, 0x11a636adb, 0x4befb5d83fab244d046,
0x1068ca, 0x3468090908b7313bd0dbf0, 0x68d011ff9fa31849906, 0x120245dc4fb, 0x19456a6ea71, 0x1a33feef5dd916, 0xdcd6ec65, 0x696d584f9a2, 0x17ccac48170332e64362, 0xcfda3125, 0x17cc4f882710d29a3c50, 0x27d1a2,
0xc1c5630820569517669b53, 0xbb1771ae, 0xe30a2346ee0e7890, 0x346cfc92c27482ac5df1ae, 0x68c92c27482e35df1ae, 0x77f095c717c192b715246f, 0x30bdf36dd0a0be38e, 0x74a16ac4, 0xc34e35c6423, 0x1df8cc, 0x347235df21691ecb9a2424, 0xdd5b7472,
0x234ae13be814234e4, 0xe2dc8422, 0x179e32928638e2637999, 0xf908d, 0x2136265d47060ea04, 0x76e35b7a, 0x9b0fc814fec60, 0x6f4df5bfc88, 0x5a2b3565c60, 0xce34c6b911225ac5, 0xb516e99cc68d7165c4b, 0x117e30b5e,
0x18e165c4469b18a2aa89, 0xaa990c6c, 0xa8667060dfa04, 0x7e5fba62, 0xc5937b22a13, 0x68d01212426e61d0a1d, 0x3506b511a29b0f, 0x2f08f2c960683f883, 0x24ccd9791c1, 0x67e0ba5d, 0xe419b42a, 0x19ae5b,
0x1013b624c46e2caf2, 0x4087f900459, 0xfd20da52, 0x5858d31c0c932cd0af7, 0x13b04e07407c65d8e467, 0x1a440a80cfee5f, 0x4bc3fa027e922b19e65, 0x112a24b5b, 0x1bd8ae, 0x9011fceb929096d8142c5f, 0x6e0da5b9479, 0xb10ee27274670,
0x40a80cfec59, 0x3394ec, 0x56e74, 0x1bdb768e320e42298, 0x1202409d7, 0xc0586c5b, 0x4047fdda1831292a5f7a30, 0x273a0134a81501cd2, 0x1b01b7, 0x2739a56228157b9df, 0x107a0d338, 0x6f2dd9b547a,
0xcb1cd, 0xb4543cce, 0xb45684cc, 0xcf31fe38b255300f822307, 0x1dc231a29d0a11ac44d, 0x49611ab0, 0xf21e39a6, 0x89d159d6, 0x10b215b3d, 0xd56e45769be, 0xbb5731c1, 0xe05c146f,
0x12666308615388, 0x38c808ff8e507b2a506983, 0x38c288ff8901caf0254a10, 0x1194d12dd69e12496acd, 0x35db696e51b63cade, 0x858c54ab, 0x90cdcebd, 0x115a272f8, 0x9446e6eca99bd488, 0x1bb12999518630295, 0xd7569c64, 0xda6c7570ae762928,
0xa09ad460, 0xd19ffa273f9d3095, 0xcc721098e2af2, 0x6d67930e8a914629a93, 0x134264b13, 0x1a3404e61cf21e, 0x8a114e68292514df44cc42, 0x9a0c48589cd, 0x1df6b4d008edd9939d8, 0x9cf9a8b0ac7590b656b03e, 0x5f516a324c950aa3d71995, 0xdbd14f6c30a,
0xbe57d4c7, 0x714de331, 0x4738e2c594e16a, 0x3917210a613331, 0x109a15331, 0x5f2be8b184707eb8d69194, 0x5873cb65, 0x3236251d239b76, 0x5f3b80e6ae2, 0x808ffbd197899d3bc16, 0xee5804ecf29ee2784cc41, 0x9d9e53dc4f4cf,
0xc1230]

private def tags10 : Nat := 0x2a11d690f2b70d3c6e918d450025c2a8433fc372d709015103cfa8619efbb5c6946e1c4e07c0841a8c98150409cb7c4980084160285428087800800f497fffff

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid10 : mixedBlock 11 (pick history10 mask10) out10 tags10 hints10 = true := by decide +kernel

private theorem good11 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history11 :=
  extendExport a 11 mask10 export10 history10 out10 tags10 hints10 (good10 a hs) valid10

private def words11 : List Nat := [
0x1797e855565200f, 0x19949bca90af, 0x1f7edbacccea87d7f, 0x1d955b57ebaafcceb8b357f, 0x33abeb55f52adcb9bf57, 0xeadaad46a392b8955f0f, 0x15f2eee43aa07, 0x81a94714637, 0x544ddc84207, 0x214806a4f5faef333210573f, 0x77557541ba0006100, 0x57cb0ac8420a5,
0x575564260002d90340, 0x6c2a6e01efbaa3d54acbaacadb81fddf, 0x15d559080f748e9590340, 0x216854d00000c0, 0x7542b213018686d990140, 0x2ea159080f74a86959900540, 0x1b6e8264c1748ed09dc0463, 0x1bd5595550496e91d2b333ee90a463, 0xac9540104c005484, 0x1000004d854df4c0e5ba546b2a95999f7dd0c8463, 0x15a9be801beea8e652ae6f32aaeeed4cfddf, 0x57cb2c8420a5,
0x1086cc954de5f7f, 0x4000005ea98e5654042642e48423394f37e1, 0x4000523d7799955d6b821f, 0x100042391ebbaa9bcaaebb4157f, 0x12ac8409480001, 0x400002c04280001, 0x361c6aa8791211326, 0x203a05564f91211326, 0xac75ac000754, 0x574c72b2a023ac213c21002, 0x190420278c211e421002, 0x320840404211e421002,
0x17f595d010199086b210c820d21, 0xeea84015977eca8eb2112b2100, 0x3a7eb2b2a0255977ecaa86b21092b2100, 0x74fd6565404ab22ecaa86b21092b2100, 0x13f59595012ac8ab32aa1ac8424ab8ce952d, 0x4fd65640256655436dbcb9a5a7755f7, 0x23b55375d010199086b210c820d21, 0x77d4dd640256655436babcb9beb8ece72a6, 0x1d531cea8080cc84354dbf81c0, 0x1098cdd6414066421aa6dfca06a6, 0x574b2b2a0251a13c21002, 0x754c72b2a025d486423edfd60d21,
0x2be585643aa07, 0x57cb0ac84207, 0x1d5242ff32904d2f, 0x80055f2caababaa145, 0x20000e96436a640, 0x248000026c2a6e1005dd50d2ae73376e07e1, 0x80055792cb3abaa145, 0x80055f2cb3abaa145, 0xe93faa6, 0x15f2cb3abaa07, 0x2be59643aa07, 0x57cb2c84207,
0x4d7aef321d5056f, 0x2ab6e485a13645, 0xadb92fb5d534e6, 0x5449643aa07, 0xa892c84207, 0x10965003, 0x46cec8420f0, 0xa98b280ee5, 0xc87c874081, 0x546cec84207, 0x46cec84207, 0x8d2c8420f0,
0x54c5bf92681, 0x8d2c84207, 0x159e43ca2830, 0x57c1ec8420f0, 0x13c82080f, 0x52001e87590801, 0x10004e55425bd93b7494f61f, 0x800272aa12decebdf94f61f, 0x8005d92d67407d4, 0x46aaaf6020207200aa554, 0x21559555d5010108432a42d5021954, 0x32bb2baa69437825ea49901d4,
0x2eb2eea0010873aa5d54aa815d954, 0x8542aa1494a020722802a554, 0x10a855429240774b9d4802a554, 0x2150aa8404374b9d48402a554, 0xe8403566439d57953d54aa815d954, 0x2100d599399999d579537754aa815d954, 0x953aa340540ca90802, 0x400000d1ea8001cea97552aa02, 0x20006baa390aaea805, 0x10806acc9ccccceabca9bbac8554ad5dd4, 0x20000032a7540040ca90802, 0x10806acaa9ccccceabca9bbab9864ad5dd4,
0x46100dd93995d9db9537b0d55d954, 0x4000017aa5d500039d52ea802, 0x8000000b080080001, 0x3200017b20b5dd4, 0x2100d59553990ceabca9bbab9a4ad577d4, 0x200595d5399096e566df7ca7b76f, 0x52a72aa12dec877ca7b76f, 0x41bbb7f8e37, 0x13955db4acaa9d83f7dd0bf, 0xacc8f3e4948e9d006, 0xaacaacea80f748e9d0340, 0x10003f542b210128148e9d006,
0x2555b55d52dec9afca15d7d0f, 0x472c800a40035ddd4, 0x4c7209156427a0d67777c9ddd4, 0xa56d5425bd90ef9417d0f, 0x208c124cb, 0x52b6a0f643aa0a5, 0x52be0f643aa0a5, 0x76e4213431f, 0x2be0f643aa0a5, 0x2be0f643aa07, 0x11a8af1565a376f, 0x57c1ec84207,
0x159c0f3a31410, 0x547fc84207, 0xaa86c8420f0, 0xbcc143acb, 0xa543643aa0a5, 0x543643aa0a5, 0x543643aa07, 0xa86c8420f0, 0x14a86c84207, 0xa86c84207, 0x9a39e13d87, 0x56600050,
0x100c8420f0, 0x8493c8200f, 0x2900c84207, 0x100c84207, 0xc81a72850, 0x80000005df852e9c8d7525, 0x6526c820f0, 0x20000000a1b215d92a893, 0x1bf297215d955093, 0xb7cb2c84207, 0x5d56c07a0457, 0x7cb2c842087,
0x7cb2c84207, 0x2f324953aa00f, 0x892c84207, 0xfa41e3d81, 0x3e90915fd6c6ee31, 0x86c84207, 0x12c8420f0, 0x940000000778273830, 0xc8425850, 0xc8420f0, 0x12c84207, 0xc84207,
0x4a5000dd2942e40, 0x24800eaafd0aa842e40, 0x1003547aa83c10, 0x56abb73a5553b3f73de410, 0x2b55db9d2ce9fb8d2beb70, 0x100000000002abb37a1555953a5b3a50, 0x1f549f80f7a9aaccaa9cd65ca173a2, 0x2f23d54d6a54830, 0xc83f0332948c0, 0x2f23e5aa54830, 0x151a7b96a9f9f817, 0x3e3e5aa6830,
0x7c7c826830, 0xad5775f5fd54f7dd3f2f23f0, 0x3fa02b3eb3, 0x2b55dd7d7f5535a98f2ebf0, 0x49001d43590a942d540, 0x3a585e8173a06, 0x10806efbe5642a539d2a875540, 0x100254f0ac8649410, 0x54a1c00aec806, 0xe9656540080007d0, 0x15b948dfe412dc9530, 0x21928a0495479d592804,
0x7c7aa820f0, 0x8c00b57e94a74b640, 0x2500059d294ca1640, 0x65767540401126b67a5aaba2, 0x2aaa9908094684790841b3a2, 0x4d6e656540403323c8432b250aaba2, 0x400007b3a0000079d9d0, 0x80007eaccea8080664c33a335f373d2a5aaba50, 0x8082555e54a37f373d2a85415dd90, 0x1006afa84efe6ed0dbf9410, 0x2af2a3bf9b9efbdd94a990, 0x13421bc000c1d02,
0x10000318e422834213c2128200, 0x10000fd599d5000caa98477b7bb2a43aaba50, 0x10007c7c82b050, 0x7c7c82b050, 0xae975404ba027ea87402aba2, 0x4ba0180d50e804, 0x40003f56675404013092b6fa0155d9d0, 0x10007c7c820f0, 0x7c7c820f0, 0x4b29c7602, 0x94e6f3780f, 0x1092cecee94e5f,
0x7c7c82606, 0xb7dce6e9506f, 0x8000000002da990f60961ed, 0x1000000000053dc549bb8f6cf6b26, 0x7c7c8207, 0x26aca002, 0x292802c662, 0x86c8265830, 0x5c034a4294d, 0x86c8260d0, 0x86c820f0, 0x961c82606,
0x961c8207, 0x86c8260c5, 0x94c0123377, 0xa86c82606, 0x86c82606, 0x100000000001ec10412ad, 0x292d8be73cc86aaa6, 0xa86c83a01, 0x86c83a01, 0x86c8207, 0x129fa5fc793a50, 0xa8b7f2801,
0x128eff3efb2410, 0xc820f0, 0xcec83a01, 0x2000000000145bf80fa2, 0x2ff6582379593, 0x200000000007364ec10412ad, 0x8da012d835b2f, 0x469641db04, 0x197794a92cb, 0x14a42cbbecf2950cb, 0x9641db04, 0x12c83a01,
0x13c82704, 0x13c8207, 0xc8207, 0x4ee57a4ad597, 0xefaa9e5642aa139b397542, 0x100254f0a964940, 0x7c040b7f30b59f7d93, 0x44949db0a50, 0x44949db090, 0x8b2a4273830, 0x8e52a420f0, 0x8b2a427090,
0x6749db3830, 0x6749db090, 0x949db090, 0x4ee57dae419f0, 0x401e5fddb592bffc93aaa94, 0xbfa429070, 0x2b6a72bfb87def4657d7, 0xaadb9af42ad4a4ea3f0, 0xdac07597, 0xaadb9af4ae74a4ea3f0, 0x2368f40801, 0x56e4657f70fbde8e3f0,
0x2b7239d2bf9ecd9ea3f0, 0xa84ab2a04200e54c80452, 0xaa7420300036740, 0x2a1d9d50210072a64264550, 0x16b4f1974047ae82740, 0x64e576ca6bee1d9b0c23f0, 0xa4a52540a5296a002, 0x16c9404154a529d56dc02ba990, 0x8321021054940bd06, 0x1b5d48082a56deeca6beea05a1dd90, 0x20bbaaeaf77b26beed9b354c10, 0xadc8cafee12de8e3f0,
0x452949d05f0, 0x44949d05f0, 0x27195eec072ee5, 0x4e32b94072ee5, 0x13b81fa2b, 0x1080001d502c20, 0x82ea643e094506, 0x5e6c77b53ba5df2a6e5, 0x89293a030, 0xd85099dbb7750df7a8c12, 0x8035accca9c7a1810, 0x1196749d05f0,
0x11e749d05f0, 0x6749d05f0, 0xee92780f41, 0x8dca76a929290e10, 0x8dcbaa929290e10, 0x1293a030, 0x1d2766749d125, 0x9e461e829d7, 0x33a4e89d7, 0x40001d2529e19d877f, 0x1f731964619d87f0f, 0x27196749d057,
0x178c3d04157, 0x6749d057, 0x75dcc7294937541, 0x271e749d125, 0x136749d125, 0x6749d125, 0xa4e32ce93a01, 0x4e32ce93a01, 0x4e3ce93a01, 0x23ce93a01, 0x4ce12949124f, 0x46ce93a01,
0xce93a01, 0x1d0ba94996e74f21f, 0x1f55194a4e89d7, 0x52531ecb940176f, 0x1f9194a4e89d7, 0x4e3bf8146f60, 0xb8ca5003, 0x4e32949d125, 0x5249e19d877f, 0x178c03d04157, 0x149c65293a01, 0xa8c65293a01,
0x2709dfc9056f, 0xfddaee4b57f, 0x56c10412ad, 0x42002d2fd52803, 0x20016aa11eeaa87d200, 0xb5be0c01e404a00, 0x192aa94200403ca00, 0x5ca59081054a550816ba04, 0x49480ce55016a5286, 0x65fd57642045295421e842ab3abb200, 0x32fea190112550da956421559d5d9286, 0x65c6190112909caa856421559d5d9286,
0x80b080080001, 0x15021bc002d4a00, 0x2000007a94b22816402d4a00, 0x400000b92964048204b23aec8baa6, 0x42155901321e10aa806, 0x10000006e39559011321087a10aa806, 0x800000371840133272aa1df30aeeaec943aa6, 0xc95a102b41e4002, 0x19296404495423c841d5d9286, 0x32e79590112909e956421559d5d92a84, 0x10000006eb5590113207a10aa806, 0x10000000017272ab33b6a7e6bbab2bfe1d5f55,
0x65cf2b20225213dd55590855675767d4ec2cb, 0x10000000017272ab2abb6a7e6bbab2bfa61d5f0f, 0x32155556b57, 0x20016aa11eeaa843e40, 0x192b420041e404a00, 0x10a94094801ca00, 0x32fe59011216b210aac84a00, 0x3272ab33b6525de743f7, 0x40029d5423dd5508e040, 0x9210f600e4c806, 0x177ac8991e0ba12ac802, 0x17dd242f45000,
0x321995d1c7209542d64215000, 0x56532113209542f4215000, 0x321995d13209542d64215000, 0x32eb5d010085c3ab210aac802, 0x2000d6654680a8016100, 0xaadaab6ca4ec8d7, 0x4002d5423dd550803, 0x100252e0202a5cac81a100, 0x1977e85d0ab21aaacaeda5e5c70c84, 0x1000001f2efd01010d556576fede5c70c84, 0x52e069543c8006, 0x177a80b564aa0960456b540,
0x5215d0ab20954070a4284, 0x5a7714d60585405484, 0x2002e556d543f2e5286e4b5f0f, 0x1010c0da1002, 0x5d36020321e95a104a00, 0xac006a84e92803, 0xc87566448e1a5476841953426, 0x4d0000ac84a390ad6, 0xc8565664480ca54768419591426, 0x13420f0c0da1002, 0x1d6a8546800001, 0x10000013f3a1226642aa7a5548419591426,
0x10000013f3a12121553d2aa42ab219591426, 0x155b551ca4ec8d7, 0x269752681, 0x3210592d5d54bf57, 0x129401eaa6, 0x1597584044a42fabab210aac802, 0x155b91ca4ec8d7, 0x40e177da3, 0x2ff32a03a56aca4b59140baa54, 0x32ff2a6f20a1647d0000, 0x5fe740742ca56159140baa552, 0x2e001d427ce803,
0xbfce8080cc86461590940baa552, 0xe80003b3afd06, 0x4000001bfce800cc86461590940baa552, 0x8aaaa0354003c552, 0x2000000dc3001064e666564233d6e843aa54, 0x2f691323ae40d64215000, 0x5ed22640640d64215000, 0x1000002e5c39011321086b210aa806, 0xcb961ecab25506d5555424c82108454, 0x5c000e4e555567425594ae843aa54, 0x1970c244a426aa1959f3b9f0eca9aa6, 0x1000393955559d0fbe8657421d5f7,
0x2aa7323949d057, 0x2ab723949d057, 0x200000364a1ec52d, 0x2b723949d057, 0x5463949d057, 0x80000172f699010084359085742740, 0x2aa159d90332f0c0da1002, 0x1000003eed674006525b42ad903aba0, 0x100000129b00dd955394b42ba1903aba0, 0x400000b975cc80899085f43a10aa806, 0x9210f6550103c8208740, 0xaa8c7293a01,
0xa8c7293a01, 0x22c94a1d81, 0x9c7293a01, 0xac7293a01, 0x20000000002d294b943c6e5, 0x43294b943d280f, 0x47293a01, 0x1293a01, 0x15f75501a5ca9b21000, 0x54106b80d56804, 0xa5e0194c001ba50, 0xa8332f00014a4204,
0xacca95540682aeaaa4acf9a94204, 0x20078208180d56804, 0x152eea80b0d45aa9554213a50, 0x174a4001575550a55542ab3213a50, 0x224002555321f05ad6, 0xaa404554806a002, 0xca95540682aa6aaa4aaa8554ba1450, 0x802caad300e602a96413a50, 0x4759006b21000, 0x4aa5930edfb483596ab4ba04, 0x957dd544b75557c39395241482d9d96, 0x8000555d645555b7559345d73d0,
0x89000f56dd0801, 0x4aaa0254076804, 0x8397ae4001e4204, 0x80156a55501a995530aaa55594977e530, 0x9c006aa8b9001, 0x954b2603fb483596a964ba04, 0x3b2aab00016a806, 0x954b26d0e948423596a964ba04, 0x8000555d64555f7559345d73d0, 0x29d955682fd2a2d54add0a9d0, 0x555d64555f75d50dc5d7f0, 0x65740d9dc3467a2,
0x555d64555f75d1dc5d7f0, 0xba4aaad01041570aaaa199485fbb30, 0x85001d55ed550801, 0x23c0356aaf54aa84cd02, 0x8015ca19968081528e552cca6d56d7f0, 0x5c5d53580899570aaaa1990d5d9b30, 0x2e2ea9805ccaa8e155f77b1dc15d7f0, 0x3baaa1378bb3fa94b0b4251ba50, 0xeeaa84de364a630a96101ba50, 0x3baaa13782fd42a58555433251ba50, 0x9c2a13013ea152c2aaa1990d561d7f0, 0x4faaa13013eaab2a585554332548ba50,
0x295180654a8400b55d9590, 0xac80780ab21000, 0xa8201809556804, 0xa984032a5426a8d0c15d9590, 0xea98039556da155f77b1dc5d7f0, 0x4a1d5300e03a96413a50, 0xaabac8aabee11dc5d7f0, 0x556c08c9d90e50, 0x3b2a03540007d4, 0x155528a02e7e81a94133a2, 0x1d555280099f4f0aa94133a2, 0x5200955753557dc2ea0fa330,
0xacca8ceaa39d41c10, 0xb675c04ae554650aaa85a02ba50, 0x1557591557dc229ba50, 0x1480264dcda155f768d55dd90, 0x401a5559391557dcea08fa50, 0x556c08c9d1e50, 0x57554b20d9280c284204, 0x554b250781a5501a2, 0x401faa0b400a475d9684204, 0x2aa1d95554c829928a001c50, 0x1550ecaaaa6414c899003d410, 0x576765555202042aa3aecb4210aba50,
0x1550956522aa64a29ea5681540, 0xaa856656524a404f52aa40aba50, 0x412a405c34a9e534204, 0x74aa1eb280007, 0x576765640242aa62aeca86420aba50, 0x4e003aa8b90801, 0x37b2559004aa9aaaa57655ee420aba50, 0x8001d55d543bafb611ecada50, 0x210a524a42edaaab5c6f21fdd0454, 0x4333a1a09b555d595d73b5793533a37, 0xa765556000325000, 0x2ba568a000fd06,
0x149430161790a66edb206, 0x149541e00325000, 0x56552915521754f48641d06, 0x8667752482955d541d9bb99d95d06, 0x4aaaea0bd49d1e50, 0x2aa19252b1bb9ad5, 0xea82d14003c204, 0x10000d0f48e96804]

private def out11 := words11.map unpack

private def export11 : Nat := 0xf6c3c16100600c8131029a200004aa956a845ca0009100d34000120407000450000402080416022000090000601843080801264c5d09241201100009b0000000

private def history12 := pick out11 export11 ++ history11

private def mask11 : Nat := 0x9000100080001004900080048000000010008004800090009000000000001000000090008004100090000000001c81802940004df4c802af8000000000002800000000000003a41208000884003af840010020400001002104038bc0014a7e54bbc3ffffea5d5ed94ffdd00001c4c20400001180100102a1400000400000002094004057a3f6d8000010300124380080500401e1b8000011144066da4184762d480032d5354bfffc003ac1117f8bfc00000000831861861f81bd201f7d2ac038c3d241f7d3acff0f9da48e12a04c00f9fa45514ba8010b9b84040c024c376304974620000376104128600000254104360a2000011fead2c1da820053a98605f3420000cb841df278541c0b9bfe7edbc11e707cfe7ec3d59e7ffbfe76d80311e1631400000220249a02000031058040100400040040200000001e29904ee000000000503f0206938049cec002800000098001000086000200003329504411200c4000002038200000400041104009801000000000400a02000008080098069e126b1003c0000a0800002020041044002100080208040c10147018008000020cc2030000000000100100000000000e11040689246f6ee26c80100000848210004402000080180af6800198040000000061200001800018686000000800148021c3130b07227bb5f0410f2091bf55f81b8019281c200000010c0083200200fbaa18d4925ec9231a1c100252009370cfd1b012007ff6effe373b6bff238b40eb86bc228af134

private def hints11 : List Nat := [
0x34a604eb9ac2910cdb19ea, 0x3ab1c821a11, 0x201c0b322b192c40e, 0x33e6730c495983, 0x7682149d240c8d8f40b, 0x104e17183, 0x33e6720d495983, 0xc65279757eeb0180446, 0x4294702cc8b10, 0x101fc250, 0x7dcfbdf4a5f, 0x30241876,
0xaa1758e9, 0x257c5d, 0xa914b876, 0x14613e26d2e17d, 0x9b63704840341, 0x25997f7d4cdd93080, 0x12d9489461365f60325c, 0x25bc0581626d48946, 0x4433e2c09af4b8, 0x96a27d4532365103a0225e, 0x1e689f2ed2820db37, 0xa309b2fb01a02a5c,
0x118242be, 0x432f1426a8a94527e212fe, 0x3027a0f3b62, 0x91d221b6, 0x1d73aa6d9c7233, 0x248934dd081, 0x19246a8dc5ebb6, 0xd81d, 0xefde1b4e, 0xd39a48e3, 0x4e2739da61701e06a97, 0x1388c4c6992beb,
0xf926, 0x30643ceb, 0x9bc8727263d9b17f, 0x6201c, 0xaf541923, 0x302754eb90845410dcfa08, 0x19c841, 0x3b410a7d12b36460d33431, 0x95b3925904e028a5, 0x84d15370, 0x12199228736c120a6, 0x42c839b7805,
0x3766a4781f9, 0x9351b143, 0x120a2f1204945d899, 0x24145e241d71ef, 0xf08ceabe, 0xa5ad35a83bf, 0x1d93a835cd134d, 0x4737407a114c75, 0x1813af0c9bda14, 0x1a50454b0d5d3a, 0x52d6a0f10d32bd, 0xb4d6945d,
0x1d91aebb8d3350, 0x632c3d8c3e4, 0x5f8be9d8, 0x698d2, 0xd357ad2d, 0x14b464303, 0x25a1463a6cdc07c1a, 0x1183095caad538d5, 0xb916e413, 0x9f18120d6607b, 0x1f0699bb3f55507cd532a, 0x640c6586bf7,
0x7980891b0fdc81e6, 0x8b5129c1, 0x77cf3397, 0x110e1fa3b, 0x159e961f8412074df55b, 0x185ac690d2039b, 0x10191ad8b4, 0x4947206622d, 0xf3add236451ba, 0x314c09f8418520b3879, 0x10cdb21ed, 0x2be9f33eaeb1b4a03,
0x52cafe6b0d81f8, 0x10e21e428e8dc421f, 0x1d95dc674d3350, 0x383a76cb19a541, 0x1986ed25514, 0x3056104f204, 0x8750fb88, 0x30461eca21b, 0x8c1213b9, 0x4126565620fb30, 0x6d14f995, 0x51acd2b1,
0x3356686aa0caac, 0x10adeeb3b, 0x8225cd703de, 0x5a7436728c3a43, 0x8b50a376, 0xf4cd32b8, 0x1cc5c2f59ec337, 0x474515ed3d94d2a8d743db, 0x1150e521f, 0x21c43c685c30bb, 0x614dd96f3f0830f3b64, 0x21c43c685c28bb,
0x6d8dca43, 0x173ee49a5b6c316e75cd, 0x5448070dcc0bb, 0x9120205a35b, 0xf31e9b48, 0x5d86a0f45e92fb, 0xd0571419, 0x5e8402ca, 0x2ca59717a33ad9, 0x2fe3c97f, 0xb8d7141a, 0xc28c8b2965bf1,
0x5e3fcbfb19, 0x30af2a9120227e31b17, 0x201f8326, 0x185795489018c6c598bc00, 0xd9a1d9e1, 0x5d86a0f48ceabe, 0x202f42ca, 0xff5ffaca, 0x1766f8474, 0xcb197412, 0x183b081fd18d48901, 0xcc999be5,
0x202519f1b35, 0xbf30460c337, 0x1917f518d290be, 0x2ec3507a2f48cea8e, 0x34d69cd25435fd, 0xd25433fb, 0x7f718d48b335b709cdbaaa, 0x101162c6a7c0cd56ac12, 0x15e0ca73, 0x323632cf99a87a, 0xd39435f2c1109a12ae2, 0xd1da83cd,
0x381e6ab7, 0x305df2, 0xc6591beb, 0x209900, 0xd29d73aa701b90b5, 0x302d78f8c433d17be21202, 0x3aa7a0f0396, 0x17da5a5fc610c26fd34b, 0x1687c8c6472, 0x1a5a842f5001f5a5f, 0xd1da83ca, 0xf29e5af8,
0x6161d, 0x7f4a694b401, 0xc443fe32bff508cf8b6427, 0x4b4184a1817e23, 0x10171bd0ab, 0x1857ada5a8413f8398bdfa, 0x32c5b1048dbaac, 0x75cea8cd91c525dc595, 0x1a6b4e1d0c5189bfe, 0xc8186bf8, 0x3a80b20225b, 0x660ba4af41d,
0x640c363ec61, 0x3c8780add7b3c4, 0x11963333b, 0x7531fb0dc851f598460, 0x65ecc198be8, 0xf15e034e, 0xfd1fdb0d, 0xc1174c1d, 0xd41a699f, 0x14190b25330, 0xcb5989b3, 0x67794974458,
0x442452d99e6, 0xf08cd350, 0x48b96d45b04788efe2b2f6, 0x628c5589c0f, 0x190e3e, 0x8e915b32af6, 0x750eb1d906028074648, 0xfedfd298, 0x640a7237c5d660ced55c2a, 0xad159cdd00e0225b, 0x40461cfd9fc2d0, 0xe9b22332fc5f6263,
0xbc1551a1086112e9, 0x19107e7d8ba53145a, 0x100dfda5b, 0xd41a6bbf, 0x3316786ce15a6c, 0x108210ae0, 0x32162afee02259, 0x694e191189e81a251e8, 0x1086112e9, 0x6551f46830d]

private def tags11 : Nat := 0xe2c2c1c072e00c8f71b2f106040ceabc7bbcd6f3c4b717c2c000128427815e708468b60824964031856bbc107008400c09010e8e5481341a013055cff01dd482

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid11 : mixedBlock 11 (pick history11 mask11) out11 tags11 hints11 = true := by decide +kernel

private theorem good12 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history12 :=
  extendExport a 11 mask11 export11 history11 out11 tags11 hints11 (good11 a hs) valid11

private def words12 : List Nat := [
0x4aab63d49d1e50, 0x15d552cb4040a475d96842090, 0x84a2809291c212804, 0x2bb2ffa00955355d0aeca86420aba50, 0x152401802add000, 0x2bb25d004aa9aab576557520aba50, 0x5764a002aa9aa96576557520aba50, 0x55f4000a475d992804, 0x5e5001555d4bbae73a11c157d75b0, 0x5e5001555d4bbae72ee11c57d75b0, 0x5764ba003a875d5c2fee1eba50, 0x5764a006ba8565ee65dd20aba50,
0x170a001aad2801, 0x9556c0c9d90e50, 0x2109540041c212804, 0x2e7f33ba021babed5d955d9341ddd90, 0x5c333ba021babed5d955d9341ddd90, 0xb86674013aab6595d955d9341ddd90, 0x155080c004aa000, 0xa6774041372b233d95081454, 0x9556c0c9d1e50, 0x556c0c9d1e50, 0x1dd24f004210, 0x86418000a81dd06,
0xee95409280007, 0x76555755401aa585554325dd06, 0xa94160021003a94, 0x1069280c325000, 0x12aad81193a030, 0x29029918f4dcae7995, 0x14955e000325000, 0xa554329010bb6aaad7fb90801, 0x14aa841010ba0caa000, 0xa55408080daaaccebbb9da947940, 0x295095200061000, 0x775575490003081740,
0x5432b2aa3ac0070b4a00, 0x5257860003dd06, 0x20029556c7a93a030, 0x2a1da12b, 0x15d0eea49481eadd000, 0x1d5d5d954801e10ec8090, 0x10caaee8086e8c3abb2abb21ba990, 0x170ca87404377d43abb2abb21ba990, 0xb865421a1bbebaab2bb2abb21ba990, 0x174a87404136aab233d95081454, 0x170ca8434136aab2abbae6abb21ba9550, 0x74948a05a846ad2801,
0x540012adae82e72ee1b6c9f410, 0x11d602002c0, 0x2f550003eab2ab2bb2aba1b0eba990, 0xa5577401372b233d95081454, 0x2f5500036aab2abbb2aba1b0eba990, 0x2a96a404046af04a3e5640, 0xaaeaaaacaae85001c2dd9506, 0x8ab261e403ac8002, 0x150aaaacc9d85ded365656b32d5d6ecab6490, 0x150aaaacc9ac569b2b2b5996aeb7655aab2990, 0x40052aad8193a030, 0x55333a7b012523aee840ba94,
0x577576540252eaa95d957b92ee83a94, 0x57757640352eaa95d73b57935c73a37, 0x5aaa51603848dc782, 0x2a99955538e01fbb6e2f7c1d, 0xaeeaeaaa8002eaaddd755392eeb8e41d, 0x150cccaa8a55249481a43740, 0xa866655576024a43e8643740, 0xaeeaeaa8a024a5d55bbaeaa726b8e740, 0x74500d49ca8747aa71e86f5f0, 0x9323801290c804, 0x10ea545680eaa486edc1c54, 0x178602000c0,
0x10af8c501252eaa4bddd804, 0xe8a01a93950e8c271e86f5f0, 0xaebb8654007554bd9d6dd62850, 0x2ba500c04cb41d06, 0xa86665556164a43ca8643740, 0x6e555aa01a9b54875ec23d305e30, 0xaeacccaaac18d548e195080556410, 0xeaeaecb4080f0eaec804, 0xea820180996804, 0x54ab180001fa94, 0xacaacccaa804aa470ca8402ab2990, 0x12aad8193a030,
0xaad8193a030, 0x7524925850, 0x168f40801, 0xa543a00a95b037de9c6777, 0x1492bf2e9327d3f, 0x168740152b6064eb4377, 0x255da9546175, 0xaeb654053203aecaaec804, 0x26e802a56c0c9d6862, 0x209520e2d4fd93420a2, 0x209b994bbe877413741b741aba12, 0xa549507b3543aee9b206,
0x101aec8fc041642eab255d955d90e8ca7db72, 0x44802a56c0c9d6862, 0x159592aa8005aecaaec804, 0x432a968081e954804, 0x22b405cb48e9680a2, 0x7433a6b019905235990ccec804, 0x563ea80b5d000, 0x54bb2aa25c0002686, 0x4006a56c0c9d6862, 0x546ab4bbe381, 0x23c034b6af54aa84d2381, 0x2af92c9d21f,
0x40013952557dc22521f, 0xb9756448c0, 0x3ba5900990ad9b3e1dd7053f, 0x4006a56c0c9d1e2, 0x802c96c08c9d905, 0x802a56c08c9d68a1, 0x299097674ddc1f, 0x533ab201bb6aaa95d9bb000, 0xaeaaab4e1c6a9475d950c8240, 0x542b21900dd935554aecabdc8240, 0x2240152b63d49d683, 0x155820821,
0x44802a56c0c9d683, 0xd8d5452fd81, 0x86543200161950c804, 0x4006a56c08c9d683, 0x52abaa005d07b2a1000, 0x200352b63d49d683, 0x4006a56c0c9d683, 0x800d4ad8193a01, 0x522d57c92433f, 0x10400034c84a5481, 0x4a012a551636ee8f3f, 0x4aaf0001928a086,
0x400000fd0ec89301a470cc9426922, 0x2000007ecc94c3815235990cc9426922, 0xa56c0c9d1e2, 0x14ad8193a01, 0xad8193a01, 0x752492582, 0x9d55405482d3b5, 0xa8693a01, 0x8693a01, 0x402534f2, 0x4f57a04a07, 0x10093a01,
0x41253476, 0x93a081, 0x171cc3d90ca2, 0x93a01, 0x12a8d294a50e2, 0xa7e47294a50e2, 0x14ad8194a50e2, 0x1294a3122, 0x14ad8194a162, 0x1294c607, 0xa7cf294a5121, 0x1485430002169a102,
0xbc00559d57d4eebdfeebd94ef21, 0x920000007aaaa34345a8002, 0xa81c7516a9000, 0x10000001ee85540683a8021140, 0x24800000af48026555d66577565edce108ab61, 0x92000005acaaaeaaa82d177c0a5403640, 0x94b2a096403c2804, 0x12400000b0a96549f1f7fc1c2804, 0x92000002deca40132aa6ab32b21b37b732ea85b3e1, 0x54a1cb00c3b2bb2a1000, 0xa675400bb6aaa95d957930040, 0xa6420053aaaaecaecdaa84a505,
0x2000d42a0b54105407092a02, 0x8000016bb2a159480920ea550c82a02, 0x1000002d767dd4124137bab2bb36ab6e57f0c4, 0x49000003f67555402652b595d950c804, 0x5767654aeed096541d1a425a02, 0x4006a56c7a94a505, 0xc800099080c0, 0x4aa1914d281690c804, 0xa56c7a94a505, 0x2b2a1d0c000ae87403aaa6, 0x152418002add000, 0x2b2a1d0001ae87403aaa6,
0x552a924120ea95006, 0x2b2a10486a8d776577574032aaa6, 0x80000000301480001, 0xace955e334ad7ea42d0b433b32a6, 0x40000006bb2900d2daaaaecaedbebdb433b2aaa6, 0x2bb2002b5d64abb6fbe6d142b61, 0x2000005aec890810a6526a15d5d954804, 0x1000002d764a281bb326abababb2abb32d16640, 0x57640056bac95743be6d142b61, 0x80000000c04480001, 0x19599d904a8e1add000, 0x1df000021481d40,
0x14ad8194a505, 0x640090810c817e1, 0x155952655bb32ba48c0, 0x1752cbd80057554e5576576543ef90b40, 0x42b202b5eb97, 0x1752c84002baaa72abbbb2be7f2790b40, 0x20000000b480080001, 0x2aa55015c06a41d086, 0xa56d6494a07, 0x10d54ab50c195, 0x210e5eec0ff95, 0x84085540bf95,
0x14ad8194a07, 0x16d8194a07, 0xae8292505, 0xbe4e43d8075, 0xd8194a07, 0x8694a07, 0xe81ca681, 0x94a07, 0xa957c7926122, 0x40000caa9f21420, 0x4255078091459486, 0x4002d4046a80003,
0x2a14070d80001, 0xa9a0fc03d41002, 0x200000b507540042d41002, 0x777555401c02e8140, 0xcbaaa86547a6ba990be1, 0x2a1ecf1d9ffe1, 0xa64204a43c1002, 0x1554c840065278fc1a776, 0x10955404ab8045000, 0x6433a06ce80e4002, 0xc8665643cbb09901ad6, 0x2aa199595014b55d721ac82aa0c9b256,
0x3e395900d0aa87a3f5d71c9b3e1, 0x553210101079041ad6, 0x2300042abeb33a3f5d71c9b3e1, 0x2aa12e803f51eb2282640, 0x1000c3b2a48f3a81c5000, 0xc8765641e7d4a9722a82aa02, 0x190ecac805d4a9722a82aa02, 0x1550ecac800a9547591541553640, 0x6400fd00a33c66, 0x1550accac800a9547d18d41553640, 0x3b2aa2404064c806, 0x1000c3b2a03540e28aaa02,
0x3a5524a524207c806, 0x1d02e2c00d64002, 0x361d95087603a0f20aa82aa02, 0x42a6f2b20202aa151f6e74d541553640, 0xa4bef000d4d000, 0x40fe49dd1d64002, 0x1550a874104b2670ee8fa3182640, 0x1f379500d59951f47a6bae391ae40, 0x2a5254a6d9ffe1, 0x7655400c02ac802, 0x965d5411e98e606, 0xcbfaee8080a556d4ab210aa82aa02,
0xa84d5081b1aa6, 0x32e348080a554e54ab210aa82aa02, 0x197b9dd011e0ab210aac802, 0xe8108ba095a10d642002, 0x32e30002aa72aa1590857532140, 0x15f1c840084210d6421002, 0x1f18034aaa72aa15908575c72140, 0x920f60e4c806, 0x3a12ac809372d4ba10aa806, 0x1d7b4840486aaabaab210aacdfac33e6, 0x10d80201aaaa856421559fb584e6, 0xcb85e74040576554359085541553640,
0x14bf805be9dab212ac802, 0x1495409280c0806, 0x965d541798e606, 0x3f7ea039b2c7e1, 0x200176d552599c22c61, 0x1000ab32ea9f699c21a1, 0x2a02f7da9deab61, 0x7e7424242abf3aa9f35590ca8e46f31d, 0x80167840840ce92, 0xfc814242abf3aa9f35590ca8e46f31d, 0x852020ca4150072aa02, 0x3ff204ac95415b084994caa9cf2a192,
0xb6d4792505, 0x16d8192505, 0x94000dd901c20, 0xb9e540252ae9d95aa8a305a0, 0x170007d595574792426, 0x754d55411aaaa8a3161, 0x65fd556640054ab7a1590cd41553640, 0x65fe56640054ab7a1590cd41553640, 0xeb5420203290d52002, 0x2ff2a101015599557d5d5908cd415591640, 0x55aaaa101010350e4172d2, 0x125420f0c0da002,
0x1497c0005525000, 0x1f9002aaccaabeaeac8466a0aac8b2a92, 0xcbacff4280fa1595c82e40, 0x32f610e851efbb7a15908cf491640, 0x21b0d80293a6dc9ac802, 0xa55d4579207, 0x14aba819207, 0x14ad819207, 0xe8652692606, 0x16d819207, 0xd819207, 0x819207,
0x92606, 0x839207, 0x9207, 0x12fa94067601, 0x46d0e07, 0x12a9e82c3c0, 0x12ada4067601, 0x80000140000180001, 0x2d95505bc0384b2086, 0x255b50bcdcaeea135f0e2, 0x10a001ab32595d3993ad410, 0x2a074294106b321097d4a2c50,
0x255b53cdcbaa135f02e2, 0x100b280080001, 0x3b2baa50100f7667cded7553202, 0x32b2a9956820a07205ad00, 0x4ba78010ae804, 0xca64a020207210aea802, 0x14cca8740a977a07210ae92100, 0x29995559d02a17774b908575ba100, 0x7654de6564040774b90857552b2100, 0x7fe4340536aab2b33e6ffaae7e6aa022, 0x4ba078010ae804, 0x32b2a9951a0a072105aa900,
0xf9c340536aab2b33e6ffaae7e6aa022, 0x200079458010ae804, 0x1d5379d901010390857552086, 0xe9b9ba804b382c2ba2dbd231, 0x2fa6e6f2a1203ba70ac842baa0da5d22, 0x1d37990d01ddf99959f375ab84e6d569f3, 0x74fe4340536aab2aab3e6eb5709cdaad22, 0x32b2a075400007d0, 0xacb65740a800001, 0x5654ab2a35402c25002, 0x4000a65d57667cdcaeae1355b0e2, 0xaa89551b606,
0x3a5924ba08261a10ae804, 0xacbbcce808f748f210aea802, 0x156a8020980002, 0xaccaae99faad5b28c22cbab75539c2, 0x956655564c7b56c67eb321c84bab7559c2, 0x2b332a502108426b5016b2100, 0x2b332b760421084ff5412af59380d, 0x149416301e45002, 0x4ab32aab263daad3f59550e42577df355783, 0x964006e555750c9cdfddd4e6a0a2, 0xb4006e555750c9cdfddd4e6a0a2, 0x1000a55b50bcdcaeae135f0e2,
0xea9bce848081c84baae13383f3, 0x124a02dc0c90804, 0x106555646ae8babba0c15002, 0xa66555646ab415dd2e4215002, 0xa66555646a8d5dd2e4215002, 0x26f321a03bbe1d9f37fd5709cf83f3, 0x4fe4340536aab2b33e6ffaae139f062, 0xd840000caa9f202, 0x19dd99d011e1a10aea802, 0x9566555640eab56c66eaab2aa1a4aeeb3557843, 0x1066564ff5d027fa0c15002, 0x9566555646ab55a6eaab2aa1a4aeeb3557843,
0x255b50bcdcaeae135f0e2, 0x124a0e2c0d45004, 0x128140654ebaab33e6e590c9cd8796, 0x2000e15867540ea5d0, 0x5754d54333e6e593f9318796, 0x552d912a1023c102640, 0x2a9928094d51ead061c4, 0x33b3a0202af50acabe9b964c2e6094a2, 0x33a5010157aeaacabe9b964c2e6094a2, 0x1d28080abd755655f4dcb2617304a596, 0x20007ac8a399684a2, 0x74a0202af55955d7d372c9bdb99caae596,
0x2003542790947206, 0x2b2e85007759146e6144, 0x4ab6a79b942135f02e2, 0x85201bc00faa02, 0x8521bc000faa02, 0x20008426abaa3d372ccdb9aa8ee776, 0x10003d64251ccb42d6, 0x5fd66549047b96477597bcdb9cfc85d42, 0x4ab6a79b942135f025, 0x52fae71a42cb, 0x7c00a955755d99f375dcc9beada2, 0x1dbd01011d57667cded75b202,
0x1000d2aaeabb33e6ebb09beada2, 0x4abaa50100f7667cded7553202, 0x2032916df4af6e1f, 0x4aa10a808f15665667cded7553202, 0x15fcca808f15665667cded7553202, 0x2b3ca808f155565667cded7553202, 0xaabaaeccf9b942137d580, 0x956d4f37284263025, 0xa80bc95502aa6, 0x10000000f549dc04be18e1555683f4844, 0x41f834a15002, 0xa64a694002d200,
0x40000000750682e85d42aa973d73995bf484e1, 0x956d4f3728426305, 0x956d4f3728426a0a2, 0x956d4f3728426122, 0x956d4f372842606, 0x24cc92af7af, 0x956d4f37142606, 0x56741fa421358e6, 0xceaf97f54db586a6, 0xa974015b80003, 0x1000030a405271940e4004, 0x80400100c2aa1555500508439515b2aa02,
0x956d4f9142606, 0x956d4f342606, 0xca82e701, 0x57e6301010f4b210aea802, 0xa8d18c10416a15002, 0x12a8542925a0aee973aa15002, 0xa9f8140776e54b3aa5d570a765e2, 0x4a12aa4d24a064842456, 0x40301ddb555d552a82ae1355b08e2, 0x3299280b4ba1e10aea802, 0x956d420836135f1c22, 0x21a8f57d77da5e2,
0x17f0a80b7039d2ae804, 0x84215011aa1610aea802, 0x2a7e150101039d50aea802, 0x54fca0203bb7a59d50aea802, 0xa98f5405b96199d50ae804, 0x15300c0776d557667542ba2da5e2, 0x542501eb935995f30badbbbac9b9cdac8d22, 0x19dd928d54a821e10aea802, 0x12a9bc946aa541079d50aea802, 0x255379280a541079d50aea802, 0x84006b93599599d52edc9b9cdac8d22, 0x956d420836135f0e2,
0xbfcca8501d039d2ae804, 0xa9f94040776d65666754bab1fe81, 0x10da0012d54801, 0x4ea7e105282f6b23d53984baea13395e2, 0x46d009016aa47340, 0x2a7e105282f6b23d53984baea130b95e2, 0x56642a0164edfaa31db4a306, 0x2a108285b7591acaa9754baea130b95e2, 0x1508147bac8d655543aa5d750985e75e2, 0x15081415666d655543aa5db0985e75e2, 0x40000000c32101343aea756ef5ca0e81, 0x12ada84106c26a0a2,
0x17553b9590501f65aa51aeab8f4dde50, 0x292852033ee973aa15002, 0x27ea001dd1a6754a170a765e2, 0x327eaa009d1a6754a170a765e50, 0x149416026425002, 0x12ada8412c26a0a2, 0x1909321007e1, 0x4000c2790aae8c12540, 0x2a15d51a082584a10bf802, 0x4aa15d51aa35470ecea9fce2c2, 0x7654baa0d0540ca006, 0x33a2a8d5d020f3a4802,
0x12a97546a8d51d5676754fe71eb42, 0x800000cae3d501011d5676754fe71eb42, 0x2571ea8082956d56566754f6b1ec942, 0x12ada8413942606, 0x801aa7d5d790cea815c0, 0x150ef233815c0, 0xac203010e54b210ae866022, 0x95de0a021caeccea8574330de2, 0x257080c78b2add50ae866022, 0x75da508c0, 0x2577828255e5766754bab9319e2, 0x8000000000d0810ca5c2581,
0xabfaac8280ee8d33aa50b9fda9ce5a50, 0x172cac802eaccbaa6754a73f3954c810, 0x200d55755d99d529c26e380, 0x155755d99d529c26e380, 0x12ada8412c2606, 0x12ada812c2606, 0x1590bc95efe19501f3cb, 0x6654aeea0a50a9354a4210f9caa65544, 0x3aaa1068ea0484d484, 0x200f0cd55666fdd42a61f35515544, 0xa821bc0016aa02, 0x12ada8a1c2606,
0x46001764792805, 0x17f5d50101039d2aea802, 0xeaecea808b7039d2ae804, 0x1d5d9d50101039d2ae804, 0x13429346ee973a9002, 0x54c7aa0203bbea99d2aea802, 0xa98c20203bbea99d2aea802, 0xea741a6b92f53a9002, 0x54c7aa021bbeb219d2aea802, 0x12ada82c2606, 0x57dd6da52c2606, 0x57dfda52c2606,
0xafbad812c2606, 0x14da812c2606, 0xafbad82c26a04, 0x14da82c2606, 0x57c08bd287, 0x1481290ca6, 0xaa809c3ae90fc1, 0x150aad8246606, 0x12ada816606, 0x14da8116606, 0x57dd6c19ba7601, 0x14da816606,
0x2155d32a4fd91cb32, 0x4cfa9684f2, 0x6d2d939addd4cd2, 0x12aab852c2606, 0x10a983482b6e3840, 0x12ad852c27601, 0x12ad852c2606, 0x1000001240002a8c184195b7e8c0]

private def out12 := words12.map unpack

private def export12 : Nat := 0xc48e01d150020005001600c8042205002010081020849824128dc011904142489133d40041e408c6e064c000c80164001080204c004309a0408280854d045090

private def history13 := pick out12 export12 ++ history12

private def mask12 : Nat := 0x20802480048020000480240024000000008000000000048000800000000000820000248024800080008000000000e40c191a70039127e01d7c00000000000140000000000008152c100000342001c7d0000003120000100008000e3201feedf8b7ff7f7ffffdf6afdffd7e46868ca4da00000000000000000000000200000001522480ccbf07a6c00402808008004000000091180c040100002213b6d08001c3404000962901dcffe0010620a87effe00000000010c30c30fc69f8d5f7bd7725c69f8d4e7f8f77f875f5e0404134200156c2110f58200015642010e1d621bf182c3f7100000bd103529b100000b9000d902000001eff73370e3c1813b4dd3f9ffa8086a1c37fd1e04ea040195ff1f4de28f177dff2f6c68cf3beffb3f6c0188f0b18a00000110124901000010800804080000060000000000000734c8253000008010a81b8501495020b76000400000048000800040000100204f94c82208900620000000140000000000600e020648001000000000000080000000004402024c158801a0110100000014100079300810800000040202000290040000400001f9008000000000000088204000401720820520d2124910a68048000417410800202800006011055f02041c02000200000084c029c0006c20200000000022441101de70540000084003b581a8fbbed405c31c08321000000060004080002064686c02402f79d08d0600032b8069c2f5d99808001a0681006c41300100164012d2040025f8807ffffed5fefd3bf5ef2200f07c493

private def hints12 : List Nat := [
0x17607e0f8591ca, 0x5d4ba465, 0x14a44ed85ae042, 0x191973, 0x28e4fc5d8adca6, 0xee9df28c, 0x5d4ba09a, 0xaf9609672a02bc7b, 0x194161, 0x758e7017, 0x698ba577c3c, 0x201041,
0x656a894e408, 0x67ad35a8bdc, 0x33a724d03693da7f4c2c4f, 0x33d69b0ca15262, 0x96d1a5a734a87d0b21ca61, 0x10ca1f33c, 0x13195a431876cf130c2c, 0x19e2ea35508612a60, 0xba577c25, 0x7f4fbb69, 0x12a02bc7b, 0x5d4ba1a9964cece5478,
0x99cd85468ec6950760baab, 0x96ed85468ec6950760baab, 0x9205f4e61b1, 0x9aaee9af814362acd5a41d, 0x132264c40, 0x2a90861025f, 0x2c623e481ab, 0x67b07a10b394b2d2a228ec, 0x67b39531465866a89319a2, 0x678ccda5421, 0x7641a6c2d7cbabb9, 0x9205f4e61a2,
0x6c2d7e533cb, 0x327620fd5fa2d8, 0x1a6ce6, 0x2ea6a59dc7862cc658bc0c, 0x327620fd5fb255, 0xad155c37, 0x5637a6c80722f, 0x11a013, 0x724eb0c36d5254fa39f, 0xaf2a27495b7c0c9187bf6, 0x71993840, 0x32b5bd04235324,
0xaf472622c4187c10, 0x1c66202ca3904b, 0x1ac47b94cced9a4db, 0xced9e3e1, 0x6a8b22e2, 0x1189d01f4, 0x236a1ac188f038, 0x2f6724e3b7b1d082463b9e, 0x22801079a0744784f63a0, 0x580afd07, 0x11a614c4, 0x681d12f7,
0x67ad3570c2a, 0x1710d58427199a4a6, 0x1abb58a510a8aa334, 0x6746ccf9, 0x17f11ae71d80cf, 0x18e300dc493, 0x198568ce48d, 0x33d6a30ba192e7, 0x1aa028d5356, 0xc618cc66, 0x12f16b9797fcd58e600a, 0x107e1a335,
0x2c0d35a8b5e6b10fa0eb4a, 0x520a2ed80e5998, 0x42a8e64ed8bbfb, 0xee0cc1cb, 0x4e98f8c3d8bbf1, 0x676d21a4c33, 0x270c9b23, 0x35a4e094, 0x35a4e096, 0x207b16644fc600a3c, 0xb21413c9, 0x22d98c,
0xe72269d9, 0x35e5089c, 0x2d25b0fedf730f, 0x7ccfcba073e87c67b8e, 0x43e5b62d9d6, 0x116dc71d6, 0x33a4991ad31, 0x6702ab097f9a5, 0xb6d69908, 0x6846d, 0x915223ec, 0xd0da2428,
0x3524bd7d8dec7d8f3ea, 0xe630a978ffdff24c, 0x90c75cbda0532318ced0ab, 0xf8df4b1e, 0x2c129d212fb22e29e, 0xfb48423c, 0x100a0732d, 0x29db0a8f1283f2, 0x16094ebea1365b156419, 0x1fc2411a11ce16b3e, 0xb1a42201315, 0x2c5d8e,
0xb1581c54, 0x835e7d8f, 0x3bcd531362acdd9d3db, 0x421fc58c5b69057693b, 0x4318549919b896, 0xd55a9c1c, 0xcfdaac32, 0xcbd96970, 0x17b8b918ced0ab, 0xc29848ef, 0x5ece3c5d8c6768ec8ab, 0xc2d84b0a20e9fc10022,
0x2cac1c69ef723232d, 0x2c5f232f, 0xc4d8a896, 0xf9086beca520be8, 0xfe601315, 0x11192a4547f088bac, 0x5eceb0a48c47a0fe0a8, 0x5f8262bb, 0x4007fcc097c3a76cdb6af5, 0x8e8ff08aadd, 0xf30cb2c2, 0x58c555e5b60,
0x141727d6f95f424d, 0x652f95f424c, 0x1a7d98, 0x1aea8533165564c1d, 0x2804fa41ccc35d, 0x44c278a50d9, 0x174cdb5d4, 0xd894634e47897, 0x2de5a6fbdfc30e, 0xe95df0e656eb217919a, 0x123069099, 0x640c398e3d3,
0x288168aeb32bc0fa1973e7, 0x640c398e3f3, 0xbbed4172c21, 0xc3af0491, 0x104e102a4, 0x84309e0da68, 0xbe0d11a8423, 0x118a319fc, 0x2f03d363f00204a3f, 0xfb9faa3d, 0x1287f0f491e947, 0xbf3110e53f87a48f534c69,
0xcb98fc05, 0x391748ce97bbc37a962370, 0xc49873e8, 0x19ccfa8f, 0xc31841440b4576fa332, 0xcbd90be8, 0x318ad9ae3c6, 0x41d834acda59ba, 0xb0d790e6, 0x3596c2095e1b03, 0xba4675648e682e9f5a3c1d, 0xb696ebfc,
0xbb177c2d, 0x2ff5e4f0c732c0, 0x744134f490c, 0x43885f03dde, 0x308619896fb35c, 0x2fe7bcfcdb2, 0x1748ceb2517584438347, 0x18e32168cd1da03de, 0x105a0baeb, 0x5ece4b736ca76826b7c, 0xfcdfaa42, 0x40a13e95daa002,
0x68cd01e5, 0xd81445e1, 0x3466811fde9b1d, 0x2de50156c24, 0x1440b4575e9b32, 0x165244a205a8e3781953e7, 0x2cb24491c92a5144006, 0xa205ac8b7818fc09, 0x193d44142bf6f55eb350, 0xca0cd999418, 0x16592237491, 0xeeddea8e,
0x3bb77ab297d487, 0x640c72fd97a7cad1196469, 0xba4677311cc394ff9ffb1c, 0x1955fb, 0x11722d9da, 0x4acc62fa, 0x42f8e638bee288d7140998, 0x3f57e6cb128beb, 0x629fb0e0, 0x1a925f362923159acb7b2e, 0x5ece4a03438df2301da, 0xe435f5758fc9e84d,
0xe49c79121345eb68, 0x55c440cb, 0x1150e19d84588dc05938, 0x23c59d035fdb14, 0xbb576426, 0xd81adbc8, 0x16592248806528168c497a, 0x2cb43491286625a146f, 0xb7be56a8c758fc69, 0xc4bf67e094daebf4, 0x5fcecc4f, 0x1041483ec7e22f9c5]

private def tags12 : Nat := 0x6009b540a62dda01538629c620f0a25b42a1830e5b82c325e001591474a1ad333fd27efe40ed2e054c164e801263a160026f8ac6399e4c0e22bbd6dc5509e

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid12 : mixedBlock 11 (pick history12 mask12) out12 tags12 hints12 = true := by decide +kernel

private theorem good13 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history13 :=
  extendExport a 11 mask12 export12 history12 out12 tags12 hints12 (good12 a hs) valid12

private def words13 : List Nat := [
0x2e2c94390804, 0x10b2a09401c54, 0xca8664b61901454, 0x2abaa135f538e6eb2303b0, 0xa856e4d16606, 0x10000000009298c033a681, 0x150a9cba9743299d1f87, 0x9cd804a3581, 0x150ad8516606, 0x12ad8516606, 0x4759006b2100, 0x100002000380ac8f2ab364a80f40,
0x40fa149c193e8a1fa92, 0x405508fd3854ab2b549740, 0x150aab83c27601, 0xa855463498f5cb60c0, 0x150aab81e7601, 0x25508131c276180, 0x12aab81e7601, 0x248126aa02, 0x36e51cc0, 0x150ad8b142606, 0xa493c33b0e6, 0x200014f2b548b2a4ca8c0,
0xa856ded0a606, 0x150ad8b0a606, 0x150ad81e606, 0x9543b2d5143a01, 0x4aa6bd49c33b287, 0x954ff4550a606, 0x12ad81e606, 0x4b6b58391af85, 0xa6c28b3bd03, 0x96ec2b07261504, 0x14d85167601, 0x14d8516606,
0x54a11754599d485, 0x2539b0aa46b5b2c6e5, 0x1140b229401c54, 0x106a355c0015a2, 0xa96ded0a606, 0xc8210ccaa83e158c0, 0x152d8b0a606, 0x2373fdd49d7261c81, 0x400000000008dc3ba950a6581, 0x5254aa8495f7b2940, 0x5254aec86ea5242a3, 0x1497c000055250,
0x407742b32a5c8482, 0x404000055250, 0x1f021aa07404380, 0x5ad96b656d0000, 0x170ca87dc3a19b0ca864d50804, 0x8000000000130b852950a606, 0x49db5a85355e980, 0x75bb26b50a6a3980, 0x14d8b0a606, 0x9ab30e07, 0x14d81e606, 0x3238bd287,
0x2185167601, 0x218516606, 0x8000008000019d2cacb549dd2e81, 0x97ded0a7601, 0x2a4e9bcd9db381, 0x32b79d379b3a081, 0x32b79d379b3a01, 0x218b0a7601, 0x33ad30e087, 0x2181e7601, 0x2181e606, 0x15294af628d42,
0x1007d282c250640, 0x195d2941c250640, 0x81e606, 0x12af9430a76081, 0x12af940e76081, 0x10940e07, 0x14f940e76081, 0x23940e76081, 0xac99c0ba081, 0x14f81676081, 0x2381676081, 0x23940e7601,
0x2f0e0f0, 0x8e421b48608b2, 0x42120c8401c16, 0x19d0e035640dd2, 0x4a2c840c54940, 0xac19096aaaaa12d592, 0x21800f40ba50, 0xa4baa053b7812, 0x238167601, 0x3af5a9219935a87, 0x7520dd4bf40, 0x239430a606,
0x23940e606, 0x19061004, 0x65639a07, 0x23816606, 0x1fd51402760841, 0xd940e7601, 0x940e7601, 0xc99c0ba01, 0x8167601, 0xace72d8f6584c10, 0x8424a16a87, 0x332abe0cf5f2606,
0x12ada830a606, 0xada830a606, 0xd940e606, 0x940e606, 0x2e55080ae701, 0x15ac9b80ad081, 0xad816606, 0x6c4f8a606, 0x6fe544cdad6547a31, 0x1000000000cdbcbafcaaeaf92aa140, 0x1000000000cdbcbafcaaeaf932140, 0x14da830a606,
0x6dd56ec27408c0, 0x800009ab25b7aa82ababeb51, 0x80000ccc9566754555055746b51, 0xda830a606, 0xdb80a606, 0xd816606, 0x816606, 0x95404cbd3b2e81, 0x4000001279595d05957642b32d2, 0x805acc80633b2d42, 0x85acc80633b0e542, 0x100003c04d080001,
0xb5e073bf02, 0x100003c04680001, 0x13b5e073b3c2, 0x404d0acacaacabf646e92ad2, 0x207e94b90e1c4, 0xb5e073b3c2, 0x16bc0e7601, 0xb95466a85b7940, 0xbc0e7601, 0x100a7601, 0x3f2b2ab7294152a40af, 0xac8016ad2,
0x27597ad20f76f, 0x10bc308a606, 0x1959b0defb53bd40, 0x10bc30a606, 0xbc308a606, 0xbc30a6242, 0x13aaadacabefb166e5, 0xa5eed0a606, 0x5eed0a606, 0xbc30a606, 0xbc0e606, 0x15500a606,
0x25900a606, 0x641cf351e5, 0x19010a6a04, 0x190108a606, 0x137555739491b8a9597, 0x1f0aaa4210e58c20, 0x19010a606, 0x1900a606, 0x100a606, 0x96dad708a606, 0x96c7484a1351a6, 0x12db4308a606,
0x574a2cb8e066, 0x1281908a1351a6, 0x128e1f8e606, 0x128ed70a606, 0x956640bec2066, 0x251c30a606, 0x8ed70a606, 0x26c9a6a04, 0x12941eaa6, 0xdb430942606, 0x11c30942606, 0x49b76863352f41,
0x11c308a606, 0xdb430a6242, 0xdb430a606, 0x8e18537ac2, 0xc9bb20756566fca3dd6acfbd40, 0x1d4865de5972de5efa2ec806, 0xc89483323d600f, 0xbe561f5de5f6e427b2ad573d40, 0x85c5b96f2024206, 0x24866425d0bd9405c806, 0x11c30a6242, 0x11c30a7601,
0x191c30a606, 0x2a2d5653457, 0x470c29bfdc5, 0x57a18537945, 0xd87b1e425d7d08a3036e6, 0x3a12ea8ecba7a10ae8002, 0xaf430a606, 0x11c30a606, 0x11c0e606, 0x12d89708a606, 0x85cba8453b3c2, 0x5ef0bd845d287,
0x5ef3acba1f81, 0xa8284531365, 0x2f0db853b287, 0x40000007b42d618c0, 0x2e78e7202, 0x96c4bf8e7601, 0xa828531365, 0x9e0c94eb33ab3b2a282, 0x807827d4c84c506, 0x416175643b8c3316394, 0x547b8453b28a5, 0x547b8453b125,
0xa8f708a6065, 0x5ef3d845d287, 0xbde7b08a7601, 0xa453ba85d29e0, 0x150508a6065, 0xa8f70a6065, 0x29779dd7c73b2b41, 0x29779dd7c73b6941, 0x15050a6065, 0x103708a6026, 0x40a6aa181, 0x12a81c33b0e6,
0x2550150a606, 0x40000000028148453b2866, 0x150508a606, 0xa82c9a606, 0x4000000000d087b2861d, 0x15050a606, 0x467b85d287, 0x1281b8453b125, 0x81b8453b125, 0x103708a6065, 0x81b853b125, 0x10370a6065,
0x128484c33b0525, 0x424229d97525, 0xe95a5508ca0c2a3, 0x743dfe860ab0, 0x8105d4a40c506, 0x2b0524a3aa4506, 0x2095154a3aa4506, 0x15854d1e4940, 0x1015154a3aa4506, 0x1d2801cee12, 0x4a03235c9bec725, 0x12848453b28a5,
0x5a02775e49f0, 0x848453b28a5, 0x12848453b125, 0x13b2c94aa1503fadff, 0x848453b125, 0x674146ab9329d25, 0x1284853b0525, 0x3a3429d97525, 0x42429d97525, 0x84853b0525, 0x1302aad54edebd7, 0x2b0d04a3a802d6,
0x1284853b125, 0x84853b125, 0x11ad127202, 0x1090a6065, 0x4000000000f01a6026, 0x1069766703, 0x848453b287, 0x214b567cb6066, 0x1bd3f4b542e575d0e6, 0x10908a7601, 0x4708429dec866, 0x4000000000825fc70d2f,
0x83fdc10a92f, 0x1090a7601, 0x10908a606, 0xacf0a606, 0x1090a606, 0x101a606, 0x108a606, 0x6fec33787, 0x4164d37e81, 0xca866a1381, 0x1fb01fa92973ef, 0x41429bf525,
0x8d2ac9a65381, 0x429bf525, 0x8536f81, 0x10a6581, 0xc87d6aa1495c0, 0x292a42abe57529eae5, 0x11652b2955096a52eb6416, 0x82c9a606, 0x1050a606, 0x133eb8d54333a35955285f4eba2, 0x32ae356ccaed9d4114c10, 0xc9a606,
0x10a606, 0x2606, 0xbe838a07, 0x3226529599498d2e2, 0x200f0004d6554721559551c2d55dd90, 0x877decde554a30bad410, 0x10004e556375d96adaa1d90, 0x212ea837c6a09610150c95540, 0x84a102c6ad53908422cfbaaec9542, 0x4263d5d0ad5699210541594aec86, 0x2180000a82d410, 0x1f1840b3d54e7566420acfbaaec95422,
0x7c6102eeec836199082b750b5422, 0x1502033c002d540, 0x1f1840d31836199082b750c95422, 0x109420ff50aa7c3321041534a2, 0xf8c2069552b6199082b750c95422, 0x3e308029554e7566420acfbaaec95422, 0x4014abea6b84a7e0ac250, 0x4014abea6b84a7e09650, 0x802957d4d7094209650, 0x10064631ae491, 0x472954c69d7, 0x1950420201aaeaedb8e65a553ffff6,
0x654108082b4d757d64155b5485aaa56, 0x860f0c00da102, 0x57c3001043912d082ba2, 0x100569cacab55c23b94cac250, 0x957d42d708a09650, 0x957d42d708a08f0, 0x128d42d70a82080f, 0x56429ce12832b653f, 0x1000000382aab202550157ac95c26f63b0b542, 0x957d42d708a087, 0x957d42d708a07, 0x957cad708a07,
0xacccfacaabb994987e2, 0x417a4fd4257, 0x2b32abe7acc942162, 0x2b32abe7acc8a162, 0x5664163972bd421, 0x666435acc8ae0e1, 0x2f2a4a9d7, 0x1d6bf80806bba12ca4506, 0x400000007f18026d555565efd4df55d4630d0, 0xaaa87e025501b5ddd59d0450740, 0x80000000708026d775d4d65dde56d45056410, 0x400000001c01372b32eebea6f2aaea35b44,
0x1000b4854b0a7410, 0x100d180264e5665efd4df55d46b02, 0xaaa742a034000d46, 0x2aaa09f80826d7775675aa2b5740, 0x2aaa09f8026d7775675aa2b5740, 0x15f50bd6657c61a1, 0x2171207, 0x957d421cc8a07, 0x3761d9495e2, 0x25519f76d9495e2, 0x8000000023004c9aaaccbdfaa5d4639280, 0xa857d42ed08a07,
0x6552a501003d4a82644, 0x4012185524a49697b210806, 0x9e55ed40c06c321ec84212aaa7740, 0x93ea03ec326aab32ba90bdfbaa8665492, 0xe800694ab2f49740, 0x42b6aa155abd85420b21, 0x42b6aa155abd85421a1, 0x15b41637, 0x10eff5fb0b5, 0x150afa84308a07, 0x12afa84308a07, 0x12af94308a07,
0x65463022df9a53, 0x957d4d708a07, 0x12af81708a07, 0x57d46d508a07, 0x12af8708a07, 0x2518708a07, 0x20000000146014f5553995d6ee4c61d422, 0x40200006817a0174708006, 0x10d77429414e9ea28e2c2, 0x810005d4a4c506, 0x8000000c201bb270abdc6631aed4250, 0x10052dcaa4aea1dd9f1a2,
0x10c015642ac95525b50c7, 0x863d0a504f555538dd5d6cdde402, 0x1f1aee850a0d479a8c2d4250, 0x8300096b5e4a00, 0x86001aaaac6ff66e57695422, 0x218f429413d5554e375757537f06f96, 0x131aee852820d5e3b75d779d924a2, 0x217f0e8500d54208575fca00, 0x8006aabbe37f7537f77f0ca2, 0x4261180826e5765cc2eb7ae51f87, 0x940200006807010ba1aeac8002, 0x6e57555c6feeee576922,
0x6e57555c6fefa576922, 0x1000d5577c6feea6e57f0ca2, 0x94000000000180001, 0x25b95d56b974ae0a2, 0x4b72baad704ae0a2, 0x430012c040efd4, 0x1142024c84750415002, 0x80834a15002, 0xca6404c8001e40, 0x3218c04043959f3296da1d450, 0x45080e851d410541ad6, 0x8a101011d410541ad6,
0x190a02021aaacf9a84b6d0ea9d0, 0x190c602504f959f3296da2c50, 0x32a0874297405d427495da0540, 0x8026e577542fefe30ea196, 0x8c003953995d6eec61d4250, 0x2000dd786740eaba2, 0x4a000c2b0cea81d40, 0x1950420203aeadbbcd6d5c506, 0x361ae809414e9ea28e1d42, 0xc986ba0217777d5aa294631542, 0xc84a101b0e3a8210a94506, 0xa8184b501ea02,
0x3a00295f5495fdfc62c22, 0x453f0101d6556dcf2f6ae3b92450, 0x802957d5257282162, 0x3218c0403959f396cd61d450, 0x15550cae8085d03a41aaa5d0, 0x2aaa195d010103a41aaa5d0, 0x322ae8080ea9d77d7d2e990ea9d0, 0x9293075928a0c5005410, 0x11577429564b2d184228e1d450, 0x191574035665d756d47d5f91619d0, 0x54ab21d00a0016d6, 0x10052dcaeda8dd6bf22c22,
0x800002d65b2a00208016aba50, 0x564b32ba1400b0804, 0x157597799d0010560257b570d4250, 0x754de67400776e5765c65d5799bf0c250, 0x754de67407864fa9754e1ca2, 0x11be8026e5765c6ffabf290c250, 0x1569742c9f605aa6402, 0x800002d77575540a6821e99775494a2, 0x955204a403ca00, 0x9a005dcaeaab8dff54ee14250, 0x194c940d280001, 0x67764a0200750aea802,
0x4000002ae10eaa800821e99775495422, 0x400e5b95d5b1bad6e1422, 0x4ba780010ae804, 0x41940c90804, 0x1d0caca8d05057eb6977d90d86aba50, 0x2b22ae81528d6a3ca02540, 0x7576754682ab4d32eb6977d9775570d4250, 0x754ab2a34054125491ceaa4aaba2, 0x2b2b2b3aa340555a1944eaa92aba2, 0x13c200a5b95df1bad4ee1422, 0x42baa0020b0ae804, 0x190854202021a410ae804,
0xa8b2ba0540003c50, 0xa4abf1a0b219526a9b3a2, 0x1342072c0ca9002, 0xcae94290253219526a9aaba2, 0x190942780c0e425002, 0xc8c61001ddb95d9719754eea0422, 0x4abea16bad62c22, 0x190c964085a50a80e93f2fe00, 0x6540e84a1694207236402, 0x19502d29a50821c8d91aaba2, 0x542ebdc20420016d6, 0x33b2002ba135578dfdd54cee05422,
0x14801faf0cea81d40, 0xa5be170002c086, 0x8c014abea6bb4ce2c22, 0x2000faab0cea81d40, 0xaca8656574280aee8f2128355410, 0x32aa772a6ea0202bbb6a084a73f496d4250, 0xd8c6100595955bd14be73f60422, 0x4d002c2b4eaa81c0, 0x32a0840404355d53ddd55207, 0x3212aca8080ab5d74152bcdfdfa5c33, 0x32131840055a6abaad52bcdfdfbd422, 0xca821d0a55914b3613dfccf6042,
0x957d42d70a2c22, 0x800692f8e2c008574ba04, 0x1010380173a2, 0x6d67666540041257caee577924a2, 0x32550f68009570ca2, 0x6d65667554004170d7caee5775570ca2, 0x150ccbbaae85011f7401570ca2, 0xb423000d556655fd4baa177534a2, 0xa9741040169002, 0x154a4363800001, 0x1686009b959957197542eea022, 0x6431808072a4abdaea802,
0x154c8774a5494a95007b200, 0x65776429280952aa19520eaa933a2, 0xac614812955b4b8caee57b34a2, 0x957d42d70a162, 0x129554204fe1, 0x957d42d70a07, 0x4abefe1c9a162, 0x9556dc0c9a1a1, 0x957cad70a07, 0x10a12aa041e402, 0x100a180173a2, 0x12af8170a162,
0x8d460cb8e1a1, 0x12af8170a07, 0x1480b4073a2, 0x12af870a162, 0x12af870a07, 0x251870a07, 0x94f70a162, 0xce848425d125]

private def out13 := words13.map unpack

private def export13 : Nat := 0xe4410304008405c0cc024008a01a400028008014504000200240601000000080037004000a0010203a010000000080200100000241302000001700c000000403

private def history14 := pick out13 export13 ++ history13

private def mask13 : Nat := 0x24802480048004800480240024000000000000000080248000000000000000820000248004800000040000000000e40c04800003d027600974000000249401400000000000000d2c5000007030019541048003c0401c6c20008418320040840540fa1fae20ed3f805a5ffb0425cdaea8e00080000001281df780840018161c71000d0ba4ee0b88c0050281801f8040010200861fb440050a8122190496ac0bd2eac001d20c8be5ffe00092a9abbfdfe00140000015fb8d71c878410fac2143488485807ac21e37e401250010c8040147d7d3418895201475753578e954613808042a3000001bb180daeb1000019f18253fb10000014242830a0c000a4bbad40204100991e2d4a2c00004e3fffff3f4de2cd17c5ee2e2c68cf2bfeff3a6c0188f0b18a00000190120d012800188409e0880800040020100000012bbcedb42000000018280d85a1799024fe0080008000000200d00050000101000814082208900620100000100008000000000001404a000010000010040000000000000050400400000004110000020054100001249618800000440202000a90008000100511ab00932099000010022800004040040282012200320110e8c04e000452c1018c080c100f410504c00205dc07c384020007b0c42240b5af6c200000154801440005c014180000190202b18929ffb8b8064084041644400124608010c500ad67e12802ccbdeddf850e10132b88690265d7f8c180360200201441008023305e5a82249765fc00000000021648001a0628075054041ff45ffb39fff0218832421f6c402800

private def hints13 : List Nat := [
0xce59d406, 0x101e05ac6, 0x269b47695052032c6, 0x3a884d090071daed1ea264, 0x5f4be57dc13, 0x3e65d8fc27444e5436a, 0x6eaba5b52ea895121fdab0, 0x226db595b2c8aafea01ab1, 0x90d1e9e2, 0x1b64268b513b7b, 0xdb84b, 0x6d909bdc19615c71b79,
0x644f1, 0x2a0cd2c6, 0xb7d0842a, 0x1ea0f24741de59a21, 0x6b23a846, 0x594b455f432, 0xcf29aa70f2c0a, 0x5ccb516fd01, 0x12d20e2e5, 0x129253b6f, 0xa108d119bdb, 0x2cf711e1d04b49452f3ed,
0xc958c924, 0x14685430261901cfe2cf, 0xa0932864, 0xa3c9a133064, 0x28fd20, 0x58ea2134249292d91d, 0x105a0aadd, 0x678d015fc2b, 0x6d502b04, 0xcbd286a2d516ad29, 0x12f0dc34d42c85d0a431, 0x44b20a43a20,
0x9652d9f3, 0xb5333e6982859d3, 0x784ee05a, 0x322754f07503d916, 0x1098c40883c910bb5, 0x1f3a9669c6119f, 0x2600ad, 0x7d555, 0x163a8d75ac924, 0x4248850ebc6, 0x426849db3c64d8888cf041, 0x36c84910bc67746e80aa6e,
0x223c17889150f476, 0x2a851c3a44b5171ee, 0x4248950ebaa, 0x2b249a842ce98e8a9, 0x6c3640a6048572a4, 0x58ea21376654a4c339, 0xc31928d8, 0x4328aea39a8c2d, 0x4174, 0x1361732a94a980, 0x8e1cd3ec9253dbe7, 0x7513d7b69ed3a1dd,
0x53c528e7, 0x1ca65cfd5f8b75, 0x1674e6a54, 0xea5ab4008d119d9e, 0x3a8470e6a02492864c98ff, 0x2bb5502a09091ebd6, 0x14702d4e8, 0x36e6e8c938545a16461ba5, 0x592e259a1a7345e248, 0x17e7548710d3c2, 0x106e0eb1b, 0xc6dac419,
0x154d1182408, 0x85d798ca, 0x2e3dc8, 0x88d0d3c2, 0x8e91b8d6, 0x7753d98143cea5d521c, 0xd616e418, 0xaa0788df243, 0x58ea1b64b26fcd53a2, 0x58ea1b6744ea4d525a, 0x84dbeb8f0ac894a03b5, 0xf38af24e,
0x109225443401d7a58, 0x41b4a19331e6a866a1aaf3, 0xb9d771d1, 0xb3d67440, 0xea2edc16bf57b60a, 0x2c751098f2480e6e5aa4b, 0x32d662c257ec39, 0x17fc0b4b799e3947a391, 0x6da1c8d731b, 0x21542244ce7b2d, 0x714d7ad1, 0x6dcdb43931bc6085d9c62b,
0x631978d399c002, 0x2c750db21342492d28397, 0x1ae348d71adc5b, 0xfe089b2b, 0xdb213424e5dd224c, 0xea2134521c0009b7, 0x70fc1f1315b5ca8, 0xfd5f9b2e, 0xcbd993f4, 0x2816e794c86cb5, 0x1fc3f7269e8, 0xfe9a23f6670b0,
0xe55d622c0e092, 0x3690e033376, 0x1a3027, 0x113a26acf, 0x2d1ab86c368dd9a043b, 0xcd0b1da1e64, 0x5b33e69, 0x2684e8bac85711db, 0x2ed5de704e7b6d, 0x705fe36b, 0x4af0002684e6d61998dc56, 0x34a68714732304,
0xc1d4a49e, 0x2c95cea36d5ce70738b31, 0xcf4af15ec3e, 0x5a6b8a564313d2d0d5242f, 0xf05a2c7, 0x116410b4f, 0x11645a45d6a8a31938ae, 0x10fa1eb05, 0x8770ea1e29a, 0x1d4664ae705e89, 0x1a786f, 0x1ba6125eb3b,
0x2d22ec65532b89b09f7, 0x7b480b1, 0x1a61b3e8c34ad01aa1b4, 0x1176302d3, 0xb8c311e960ed09a5c51, 0xd09a5c39, 0x1a70b7e0bd367a62eae2, 0xc1ab8b4, 0x2d22eb4c64f1061a30e, 0xb7e0bd44d8831176, 0xb48beb1d530ac, 0x705fe36d,
0xc5157c67, 0x7073836d, 0x1b642661dfcb6b, 0x19c81f97ac8954c63, 0xb3d64862, 0x10e2c751aa60ba879, 0x5a4598bfad95313a, 0x118632356, 0x11762daa9, 0x36ce89e5871, 0x10720f327, 0x85d08062,
0x44488f20a02]

private def tags13 : Nat := 0x461035608b71fc2d5424a2ce5de442828019105d0c00022064000704018208093f4050c0e10982237018001000581280501040647d0e301008fc2c200d83c27

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid13 : mixedBlock 11 (pick history13 mask13) out13 tags13 hints13 = true := by decide +kernel

private theorem good14 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history14 :=
  extendExport a 11 mask13 export13 history13 out13 tags13 hints13 (good13 a hs) valid13

private def words14 : List Nat := [
0xcea82bce162, 0x19d5050a162, 0x255050a162, 0x17d0a2, 0x250908a162, 0xa75ca70a2, 0x25090a162, 0x1281b85d125, 0x8f39a6, 0x12a8285d782, 0x255050ba01, 0x250904ba01,
0x25090ba01, 0x25090a07, 0x2714120a5, 0x27700e07, 0x15050a07, 0x1090a07, 0xc80539ee2, 0x1900c60ae2, 0x2501a0ae2, 0x81633525, 0x128c0bd125, 0x1280dd125,
0x2501ba01, 0x2501a07, 0x80d3525, 0x101a0a5, 0x101a07, 0x290121ca2, 0x5b604e2d8b7f3, 0x258a5495253, 0xa4044d8b7f3, 0x1902a5b5a4d7f3, 0x13cb549aecfd7f3, 0xb6c3845352e2,
0x1680845352e2, 0xb45b85352e2, 0x2d90aaf389d7f3, 0x2000000000e5d4ee855432060bfd40, 0x13bc93aed3fbd562, 0xb6c385352e2, 0x258a549525, 0x656057d7, 0x168085352e2, 0xde9e5, 0x45b82535321, 0x810aa9ce6821,
0x36a70c1a4b21d7, 0xb45b853525, 0x5d41a8535321, 0x56c1a8535321, 0x2f2144a4a99593, 0x6c1a8535321, 0x80003cd28001, 0x6db3a135ec80003, 0xa55c5853525, 0x554548505957, 0xa45bf8a681, 0x14a80853525,
0x13f80e1a1, 0x9a6bf8a681, 0x1680853525, 0x168053525, 0xac358b39de2, 0x8e3cd4952e2, 0x1038bd052e2, 0x1038b352e2, 0x1038b39d25, 0x2b01c29281, 0x5c31ee95321, 0x261692a4b7f21,
0x13d1e751a4a9957, 0x940394ab7e5, 0x26ad2000, 0x1038b3525, 0x807b0ed9d25, 0x11c8d777, 0x1164aaf1aeca4c56, 0x23281d55, 0x291554aaf1aeca476, 0x10009ce9777, 0x52150b5d2752a43b3, 0x520f5ed9d360,
0x100000000e450b5d3230b9f541, 0x200139d2e2, 0x478a6349525, 0x520276529777, 0xa404e829777, 0x65aaa1d52d566dde532af4, 0x3fe9952941779481, 0x1000e829777, 0xac03df95e2, 0x1682f51eaaa9525, 0x2658751bbca95360, 0x14809352e2,
0x2001352e2, 0x2002139d25, 0xa4049ce9d7, 0x3e70e865194ce9957, 0x55ea31a9e5, 0x10009ce9d7, 0x104c0ae5, 0x200139d25, 0x520276529d7, 0x32130c0a37281, 0x4f41fa681, 0xa404e829d7,
0x1000e829d7, 0x36d30cd7b207ae804, 0x86079a9d7, 0x13a75542d1acaa8c26f32bed4, 0x100085a9d7, 0x10009a9d7, 0x14809d0525, 0x11d9fa5, 0x20013525, 0x40e07, 0x400607, 0x11aaa04a07,
0x87bda39467282, 0x139e5, 0x420a5, 0x927160a5, 0x478b05d7, 0x101125025, 0x820905d7, 0x1527c000055490, 0x80905d7, 0x10120a5, 0x1281d7, 0x234a0a5,
0x20305d7, 0x105d7, 0x20a5, 0xea986d7, 0x8bd057, 0x8b28d7, 0x11ca3703, 0x116017, 0x5d65d057, 0x9a9282ee01, 0x4142ec8d7, 0x1196a484207,
0x4a0ec8d7, 0x1f1b642608fdcf4f7, 0x260f64f4f7, 0xa8074c986, 0x42ece817, 0x42ec8d7, 0x8285d057, 0x4106eebf893, 0x85d057, 0x130e07, 0x2712505, 0x2beb49b2903,
0x13f81607, 0x12a85290a07, 0x80000000058108001, 0x153ea94395559b9b3f80, 0xa80528d7, 0x9e816017, 0x152fa439555551d9fe542, 0x206640cc9f20002, 0x2f2a597487aaaaa3b1644, 0x1023c7294d5, 0xa97d25aaaaadcdde87, 0x80928d7,
0x40dbb304, 0x4000000001eb79e017, 0x21bbcf0cf7, 0x326f05375877, 0x400000000039568bb90add1, 0x80528d7, 0xf8243602, 0x128d7, 0x150142017, 0x12a8092b207, 0x1500a017, 0x100a017,
0x961e017, 0x8091677, 0x1012017, 0x2017, 0xa921a07, 0x809d905, 0x1012505, 0x1500a07, 0x21e055, 0x116055, 0x101207, 0x100a505,
0x169e07, 0x42505, 0x1005d905, 0x1d905, 0x2505, 0x100a07, 0x207, 0x20000000003555565cd72aaa76e1a4c3a50, 0x405e502ca104, 0x1900cf2502c2a1502, 0x118554ad28a1ca825142a50540, 0x2000032ac2504,
0x2240b3c95e55325142a150540, 0x224b38087a99295745502, 0x14a4d58e5079d6a81450, 0x8901016baaaa6767d4d742a1505410, 0x11259c48675e5642aa514a1502, 0x8a00d4a5ec8006, 0x44c809542aa12a9ec9576461faba50, 0x11e825054a5cac8006, 0x11268f2d8556d642abb233559154baba50, 0x119a5495b239590aaecdd842a502, 0x4a4aa84d501e04, 0x224d295542d9957d90aaecdd842a502,
0x40032aaf32155d9b93559154baba50, 0x44c89010f53252a81412, 0x20200324a804, 0x8e308010f532503412, 0x22404043d4c97d4d40aad50, 0x4030a43c8024212, 0x44c89085290fc8024212, 0x22640aa550cea9ec85576461faba150, 0x9557d2a17954c964cfeba50, 0x40162405c077a9929574290540, 0x238c2244872a0ddd9690540, 0x11202029bd4c96d54d742905410,
0x10000554b0aa9c206, 0x8e391213239590aaecdd82a502, 0x11202ff26ccabec855766ed742a502, 0x89901d952a866557e42abb3726294baba50, 0x11201332abf2155d9b9355924baba50, 0x200bb2aaf2955d9754c9654beba50, 0x173941c5a94b5912112a990, 0x2e72800a94b59121482a990, 0x6c003845c9e00, 0xb7432240003d02, 0x408082956f42aabb6ab236d86ba50, 0x448006554e19b9375b5b32bf8ba50,
0x20019551e6e4dd56148ba50, 0x12aafa542f2a93bd8aba50, 0x471c8909551ec85575cdfc5d06, 0x640c8e0349f22422540, 0x46aa8d501e04, 0xa7e540caa8f2242a04, 0x22640066557e42abae6ff3210b43a50, 0x17980016500d40, 0xc95a112243ca000, 0x4718554215d00aabcaa956eeed5402ba50, 0x20019551e6e4dd561b07a50, 0x44c800ccaafc85575cdfc2158c3a50,
0x2a0a81ad54486ad50ba2, 0x20019551e6e4dd5611ba50, 0x8000d54e50aa8ca06, 0x5540d801c7901b3a2, 0x6cf00047901aaba2, 0x40006aaa3ccaaa807, 0x150201bc2d4a000, 0xae82b2d0687aa555d91807, 0x4950b061f26804, 0x1509a02a13c2004, 0x157daaca8c37592ab55519aad8541362bd, 0x54955d0ae00aace5fe1765d,
0x15d6aac86852abaaa9556ce5d41eaba50, 0x92a1600324a804, 0xb8639132264af2afd29e104, 0x5d40cc819132507b2000, 0x1752556404c955f4b3b37e0155df70, 0x1752556404b55d556565cece5d4f02aba50, 0x54955d0ae00ab65fe1765d, 0xbaeb556434255d5565666ce5d4f02aba50, 0x205ec7b01d65423c807, 0x56d75666cdcdd5a0eba50, 0xad85666cdcdd5a0eba50, 0xc99f2240642a34cdd817a5,
0x85d08ba1000da2, 0x7f45d08f20215522, 0xb81007095943da50, 0x1933e403baaaeada9ce75f54076a7a50, 0x26e63ccc81703550eabb37e194ab5d, 0xaa81938601eb54a000, 0x13733e640b81aa8755d9bf2c9eb5d, 0x64cf990eb255427a955d9bf69f2a7a2, 0xc99f3201255427a955d9bf69f2a7a2, 0x64cf90dd255427a955d9bf69f2a7a2, 0x10aaa80a905e2, 0x4e4f990212aa1d5766c132a71d,
0x3267cc810495509ea55766c132a71d, 0x640c802acaafa66e4dd4b0ea7a50, 0x5de56e4003f2bd, 0x44c804caafa66e4dd4b0ea7a50, 0xc99ee2c255654b9b937d0fb5f2bd, 0x32678499010f52abb2000, 0x4c28083a85391ecbb6ca195f5d, 0x26e63c95d0e0f7b3604a595f5d, 0x1707af6ca4a7aacca8002, 0x1930b64ae9b7ea1395955d5d7375971dd9432a7a2, 0xc98503d2a1395955955d7375976d9432a7a2, 0xb98f27ec4aa8531c132a71d,
0x267bd95a164ed546bab2e2aaac86dfab2a71d, 0x133dc1f9f6eaaa135d599552baccade1953d96, 0x4dccf7b2421ed542eabbd9b2cf953d96, 0x4cf7572b412dbaaa84d7565c555590dbc32a656, 0xc8000caaf8666e4dd4b0efa50, 0x100000b680080001, 0x9643038613252aa802, 0x10003320e74784, 0x8004caaf8666e4dd4b0efa50, 0xaa8100047901b3a2, 0x2a676c8902d4bbb003, 0x864b3aa05ec0ea85d410c8125d4,
0x1b3dc05ea85d5aabae772e394f3a2, 0x367800ea85d553366e772e394f3a2, 0x14b5dd40840ea9d414812d6, 0x552d71603aa3559599552812dd0, 0x4004ea84e5655666cdcdd42973a50, 0x11b5dc5acd50bab5546772e394f3a2, 0x259014c00432000, 0x1b3ddc0a6a85d5aabae772e394f3a2, 0x1b3dc04fa86d533ae6eb2e394f3a2, 0x114000cc839d2b9fa52d, 0x3f2548713ea1750eaaecba85ca14a2, 0x2ff252a81fea1750eaaecba85ca14a2,
0x8004caaf8666e4dd4b1ba50, 0xa4a4df81e2, 0x24a85802b2a197cb804, 0xae82b20202a153d52aaec8c0f3a2, 0x5d40c899132579579d9cd9e104, 0xbaeb556400542a6ab259b3975971facf3a2, 0x2a1c001a12803, 0xcaeb54212dd743fd02ca06, 0x2b001f547ac803, 0xcaec95564017554e554aabb373e50b3a2, 0x4dd4b63954b4064af2a973b29e104, 0x175d6aac802eaa9aeeccddbacfddaacf3a2,
0xcaabe66e4dd4b1ba50, 0x810104ade966e5554b0e6ba50, 0x64999d0353faabb37b32f3b207420, 0x32632cc9c37583acaaec9e65c329e2, 0x1d4a4204000c506, 0x13733e4480655d654b372aaab6d0efa50, 0x2aa064a028eb2a155d1cb804, 0xaaae4e01, 0x2aa636c80155d555575576e65c3287a2, 0x1933e4026557d3372aabed0efa50, 0x2a0032d41, 0x765405c8fbe2,
0x4003d55546ff2aab21d943faa0, 0x1319642a2aa825eafd93ec875f5d, 0xc81000caafa66e5554b0efa50, 0x40002e566416ba50, 0x89000caafa66e5554b0efa50, 0x80001e4039d96, 0x154e8644800001, 0x1120019551e6e5554b0b3a50, 0x1120019551e6e5554b1ba50, 0x1000b9551c72aab21bc32a7a2, 0x20019551e6e5554b0efa50, 0x65764b210201616e8200,
0x2a064a680a854b5d0033a2, 0x1b33c024ab6d55b375559769ef3a2, 0x23a8016b29f9555995e8cbd4, 0xca94b20203a83f2aaa5c9aa1954, 0x3667804954e5b366eaab21bc2eaba2, 0x4003d55553f2aab219e4bd4, 0xd81000caa8f372aab21bc2f3a2, 0xcaabe66e654b1ba50, 0x55542e8db06a197, 0xab5400c1a0a802, 0x3259d9990264000d4d0, 0x19d6c840897092b96c155250,
0x6764b3326a89061d2b95d4155250, 0xc8542a04a43c0806, 0x9bec966540a86ad66755ede74d542155250, 0x49000dd0a42da2, 0x9bec9664486ad66755edcdf5d42155250, 0x19000070c8e15a2, 0x74ab215948641403484810, 0x26e632c8086ad556755edcdf5d42155250, 0xaa5b22402d2000, 0x2aa52cbb9aaa03aae9c33eaa19354d0, 0x400000793196404152eab32b2af6e6faea19355250, 0x800001e2ac87554b201081e415a50,
0x102ab204241c0a804, 0x2aa0aaaac80484750c954a143a50, 0x326000f754e42b2af6e6e369b6fa50, 0x64c007caabe4726ea59b6fa50, 0x15995b2e6c29f2fa2, 0x20003594fc9bac807, 0x3a59493bba5, 0x19557c8e4dd4b0efa50, 0x3a117421cffb97, 0xa810100d56646b332b323682d6, 0x19557c8e4dd4b1ba50, 0xaaa847b995552cf97d77,
0xeca97732aa79ffaa0, 0x1502050d7509d250f55dd4, 0x19557c8e654b1ba50, 0x19557c8e74b1ba50, 0x20006641c8386, 0x5567f432aaaa7275a50, 0x8001c3fa195951fadd90, 0x656f57f432b2af343a50, 0x195517432b2af1ba50, 0x2aaba4e9c0877b97, 0x1d08ba102e06, 0x32aa31e85dcb343a50,
0x19557caf4b1ba50, 0x32aa3af4d17a50, 0x654fe9281c3a50, 0x2aa0434281, 0x199550533279ffa50, 0x655471ce80fa50, 0x655475e80fa50, 0x55471ce80fa50, 0x55475e80fa50, 0x12c9664484aa8755d92806, 0x131cec8084aacdcac855764aba1293a2, 0xaa99f2264042aa7a955bb02c62,
0xc984f2020955359550aadddc9a80c62, 0x131e40356554d65542ab77726ba286fa2, 0x54c6b210104abea556ce52b211b63, 0x2a6f0c800ccaa9ea556edb20efa2, 0x98b601332aa6b3332ab76feba0efa2, 0x133c0032aa6bab2e6ab76eb26ba0efa2, 0x32b269542cb, 0x1903320041e4002, 0x9bec85664038e556db3ad55909a1dd4, 0xc86b320132ab6a99d6aac84dd5dd4, 0x86b320132aaf2aa155b2c9aac8dd5dd4, 0x197f9d9092112001e1d4,
0x86b2001955359550aadeaac9aac8dd5d954, 0x155043200332aa3ce8b2112ba2, 0x6555ee6ab732b26b061d77, 0x1277c2703, 0x155012aa35c0, 0x6555ee6ab732b2d061d77, 0x64c65991320332aa7a955bb281c62, 0x92b6000324a804, 0x6555ee6ab732b21e1d77, 0x1d9526742b2097d70f, 0x5aa023541e2802, 0x800000004800a802,
0x2723aac8912a0f94a802, 0x1b1e644945514f52a192a808a2, 0x1b1e4044a8a7a950c954a68a2, 0xcaabdcc732b21e1d77, 0x15196412370ad, 0x19551c732b21e1d77, 0x10150b2591c32000, 0x203f429f92435a2, 0x40fb92c86a192806, 0x2d501b22c1054684, 0xa521529ca000, 0x2b3aaf2955d92cdaa5ef3ea0,
0x40000bb1b4003aa6b27355d92aafd8753d3f, 0x9e00ab3aae5b355b397f3d9a1d51f, 0x1931a5640282aeaaaabaabb7326aaf287a2, 0x98d2a03415b595d55d755593557946bba2, 0x100d5d5b5dd55b37555933d9a1d51f, 0x80b4c9461686820, 0x4003ab61b355b3795933d9a1d51f, 0x80000eae34a808d1d42155d92aa802, 0x7d40682b6b2baab66eaab272971c3aa0, 0x800756c366ab66f2b2609a1d51f, 0x6424aab, 0x200000702ab201541c0806,
0x800001e4a9591234b9550d867e42015d2, 0x3252aaa98751aa5aa55c33e90ad5d2, 0x3634ab8751aa3aac855c33e90aa95d2, 0x40000012d4015b6aaa157b79f550855dd5d2, 0x400000ed2aac8059d0dadf8190b521d5d2, 0x800756c366be6f2b2609a1d51f, 0x45a5b7216806, 0x4286894c94616c82820, 0x405a5b7216806, 0x800756c3abe6f2b2609a1d51f, 0x94d2860, 0xaae81a02aba3,
0x2a0160d41, 0x2003d7479555957fc83d4, 0x200007d8db224b24ca847552802b7e2, 0x16862cba2800f5dd594, 0x2012abab6b35f37959579a1d594, 0xb5b21aa4a64792859143aa0, 0x5cad0101b6c8014554, 0x2568080db65aa5004554, 0x360aae0e555201a8add4, 0x805c94036b420, 0x362c809bf979dd55d94aa652b21d5554, 0x102c732a53942ca5ba2,
0x1000caa8ebf32b21ef7a2, 0x32a39c4caf, 0xa4195559578dd594, 0x20019551d7e65643c3a2, 0x4009d3e741fa2, 0x1912163b5559d9b3737593507e5d6421971, 0xc890b1adaeeb9d9bcac9affaa556421971, 0x5f56c3afa6f2b260a921d51f, 0x4c6d00fbc896d, 0x32aa38e65643c3a2, 0x655471cca81c3a2, 0x800d21595665407d4,
0xa841e3f49f9481075740, 0x10aaaa564042e954258a9549a2, 0x5f54d543a33777f69a1dd71, 0x807e595283e53ad594, 0x6555c11ce81c3a2, 0x4df5dc630642b2086f1, 0x814925555283e53add4, 0x8070aa83d0aa02]

private def out14 := words14.map unpack

private def export14 : Nat := 0xf8d16b03dc04a5615e980c430c43137112a320a68cd09061426e012042190a2e41983010660a09400000000840000000800020400000040000c0080000000008

private def history15 := pick out14 export14 ++ history14

private def mask14 : Nat := 0x4800480248024800400000024000000248004000000000000000000000000800000048024800000000000000001ec081404611606aa201d3c000000140001c04200000000001d2c000000700001d3400020070400013c20005710400000c081da80bff5f0048bebe0fff6bee1704296e001000403a00005e2800403f000000012a0229e952010400100a0001d0140040280001fb4c200281ee7005b928c2bfb65400196ada3f7ff6000d6a18aafdf600000048c18c30c301c0c0ca00c1c5301c0c0c810c0c522e3f3423030430801bf731bc6c410801af1751c2483202038183d253100001bc193db5b200001a81914b42300001b4f93860c0c0000fa5bf55b74400811ea71d3540084609ddef3f6d40c53fc7af3f2d69fffffbff7ffc0188f0b08e00000118126901284000820ca0080400048000000000000134e535b000000010a80d85205b9029b6608000000004000490004000030100488407230890022000000020000000001000010000080000100000238400000000065834060310100802041004000000147001802096b08000000c000200089800000040000200000000002000008008000000800502020140001601500080081800c241080400000004e301c4448004dc020000000000908000a0002c0200006010085f00002040103200000041008cc188fbba900542461406000000420a000001581435f120ca0cade13ea40c0013a28994056b76fd410116001108b40000018220000482060501e80100000a00130a0442240800900040104010004200109050371000cc400800fac82003d3a7e047e60

private def hints14 : List Nat := [
0x6f4ec886, 0xccba95533834e300c6, 0x9065d4aa1a70786e909b61, 0x231a8ba9a7895210f1330, 0x67142430bd, 0x15434ed4da29ea, 0x44ba9aa34e6f4ecb23, 0x3362912d, 0x3bd77c9291bbbf, 0x4403bc221f0, 0x9065d5098ff, 0x110ca9f0,
0x4b181, 0x7fd04195, 0x897534e2199a9c0, 0x8975354c89991c0, 0xcdcb5, 0x120cb79ce148e0dc9a29, 0x4ac3c835c7ec84, 0xaa1aa34ecdd9f1ea, 0xbf181c9e, 0x8975354790e0b24, 0x90683106853, 0x90687514053,
0x4dc906e41c7229, 0x4f89f5383c6, 0x13b4ab9752a8ca59a1c7, 0x110668040b16c, 0x4832ea85d07927, 0x117c6888f, 0x111222b1b, 0x2ae558b0d62c34, 0x52d5ceb8d6e16d, 0x62ac4130be4, 0xc529c3f3, 0xa5af2219acc,
0x828c453ca7ab3d60bf1, 0xc057f30b5f2bc176bbc, 0x3155321044aaf5, 0xa80c2ea0d42026f444aa71, 0x530c414cbe6, 0x5447e2a0d41431, 0x116a8a9c57cd39, 0x628b6d8a96d7aea897a895, 0x52d5ceb8c2396d, 0xa5ac4d6f174, 0xfc5fbac0, 0x2969541a84a4ebd47,
0xa5a62619acc, 0x17cab6ab694127431, 0xa893116d, 0xf5c4aaf5, 0x6a0d71a65d0564be2ca, 0x27411cb6ae4, 0x700f0f7, 0x459512a3accfe9fc30b, 0x11cb69746245b8bfa60, 0xbd57b3d8, 0xbe576bdd, 0x10d21c2f8,
0x2b5af0, 0xf8d6e, 0x301488fd89bb12, 0x10c61ba8e, 0xa5abe53ed7b5a25f0cb28e, 0xd31ab542a5dce031, 0x1fd0dc49efddf8b15, 0x52d4b8758f2d7f, 0x157350da9c58cb, 0x586b010c6192f9, 0x55cd422042ada9b11b1, 0x1864b4945f5187,
0xa5ab992e15187e6d578343, 0x116467893, 0xa5ac45880f6, 0x116accfe9fc30b, 0x7f4fdd8424d7e2c51313a3, 0x86cbd93a88a7aa9458bbf3, 0xbe17b3f0, 0xa5ab62cd120, 0x2d4da586cbdd7abf0, 0x35855cd403c9626559f9f0, 0x5f2bb6b856b45cf7989137, 0x4586e56a03cfe2b6309,
0x99936399, 0xf85163e888e8a968435, 0xc5589b97, 0x2b8894126be51ebd9, 0xfd9fcac8, 0xa5a780eeb7c, 0xa5a77cf041d, 0x52d3c647a0f1e5, 0xab9b8544a59a7112, 0x546a814e17f, 0x7f4fc5fba4d, 0x1fc3f9614c0164c01,
0x2b64340380797bbd8, 0xad0448f9962626dd96b8db, 0x52d83e5a4f442d, 0xbad74034, 0x2ebafafe5f3802, 0x176859892bb2bb58702d, 0x62f99f2231, 0xe81cfaa1, 0xf8dde7eec217eddd, 0xa5aa8532952, 0x5401c0934e08f1763bd, 0xfe9fbb08,
0x598925dabc22ac39, 0x2792c4ffd68, 0xd3dbd8c5, 0x14b61444f37878cb4c2b, 0x22c10c2a81c03cf4d39852, 0x52d5b0c458816e, 0xa5b7deef2e527411d4bb9b, 0x10ae169e3, 0xa5ae1dc29e9, 0x7eec21838e0, 0x157af5600d3432, 0xce1b90c3,
0x254492f9, 0x720f4379, 0x10760f9bc, 0x1101572b58230526b, 0x616bf980bfc, 0x7b80b5758b3, 0x17445b, 0x2684d6fdf10afd, 0x132c21853b9, 0x30b602ed5dba8e, 0xbc177e29, 0x4b10388868621,
0xe9dd4af5, 0xb7e9ad2e570124bad74bdc, 0xc298010b, 0xa5ac7d8e1c9, 0xb31243417802d, 0x5f0be977baa, 0x18d09e894, 0x614c31803b6, 0x18032db7457, 0xa5b06ca89e6, 0xa5a794f341d, 0x14b5bc0db5b0b5c89162,
0x524a51439961609f53bbee, 0xc9b5a46e093, 0x11d564ed6ada45, 0x14b56610a, 0x1ae34d8b4b02a7, 0x1026069ca, 0x1ad3525fcb8312, 0x38c82c880e238a, 0x6db13634e85ce29a, 0xbe57a27b4fafb5d5aa7, 0x108220830e280389d, 0x1a82aeda9d5662,
0xc15650ab]

private def tags14 : Nat := 0xe1912b8bdc0c247c1cd80c0a0843216117bb21868c905cea446a090546714237d1b23014fcca0900000000085400008080e820401401a42034c02c0120000108

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid14 : mixedBlock 11 (pick history14 mask14) out14 tags14 hints14 = true := by decide +kernel

private theorem good15 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history15 :=
  extendExport a 11 mask14 export14 history14 out14 tags14 hints14 (good14 a hs) valid14

private def words15 : List Nat := [
0x655471ce81c3a2, 0x802a964ecebe6f3f299143aa0, 0x1fb35eccaca57cf53d51f, 0x2aa38e65643c3a2, 0x55471cca81c3a2, 0x55471ce81c3a2, 0x81872a30a97e1cb, 0x74b59005d5535dd99bb759fbf033a2, 0x4b59005d5535dd955bb759fbf033a2, 0xe976000324a804, 0xcaa8ebf26eb26289d77, 0xcaa8ebf32b26289d77,
0xd8f2022493ddd50c9554268a2, 0x1b19664484aa8755d92806, 0xcaa8ebf32b260dd77, 0xe804caa98b3726eb2e3f033a2, 0x19551c726eb26289d77, 0x8e1d7d955590cf79d77, 0x19551c732b260dd77, 0x400007b1a54003aa6b33e6abb25568753d3f, 0x11d55ed219127a80ad04, 0x54a5557b4864075054a000, 0x32aa38e4dd64c1ba2, 0x32aa38e6564c1ba2,
0x2aa38e6565417a2, 0x2aa38e65641fa2, 0x32aa38e75c01d77, 0x655471cca80fa2, 0x6d6ec0142b70ad, 0x55471cca80fa2, 0x55471ce80fa2, 0x40001e8527275a2, 0x19917432b2a50ed3ad, 0x1551d72b20fd77, 0xcaa8ba195950a7ff3ad, 0x10000f59d1edd594,
0x2aa3ae5641fa2, 0x499d252e1cb, 0x2aa3ae5407d77, 0x55475ca80fa2, 0x1d0a779529297b4f, 0x1d08ba1023462, 0x1551d7b2097d77, 0x1551d7b20fd77, 0x542de54ef062, 0x205ae4392990ba2, 0x3aa14800961d084a1ba94, 0x1f00002481d454,
0x3aa001a4c0d486191, 0x3a5fb2802cd874212aa6521ddd4, 0x4aaa3af641fa2, 0x4000811a54aa1b75a2, 0x4218024f73ee189903, 0x97eca00b2bb7a10bfa8de5c3753dd4, 0x2aa3af641fa2, 0x55475e80fa2, 0x10007014943dce50, 0x159d90e80816ab35d7318c206, 0xeec96403785aec95427450, 0x2b3b2a1929a0291ab5764aba1497450,
0x159d950c940164e5742bb255590954baba50, 0xeeca86421c585aec95427450, 0x159d950c8c03aaea96bb25559293aba50, 0xaceca864a00b272ba15d97f5590953aba330, 0x200000016a592c94602ec20b554143a2, 0x159d950c80085aec95427450, 0x2b3b2a191c0b955b592aecbfaac84dd5d7970, 0xa95a28342d4a000, 0x56ee57ec75826e565575765c6b2112a75, 0xaa9f732b26b061d7f0, 0xaa9f732b261a1d7f0, 0x134000a90a8c1212,
0x19959680ad0fd914206, 0x2592cfa5601fb2000, 0x332b2d08010fd914206, 0x66564b23ac3545aec9664206, 0x5272f35b3795935b8735d70f, 0x5272f35b3795935b877d70f, 0x1d9535742b21e1d70f, 0xaa9f732b261a1d77, 0x21266665652284da50, 0x1d0926f33aaad1a370f, 0x1551332b261a1d77, 0x55295005699292765b2bbaa0,
0x4f005549cbcfe655417343aa0, 0x1552fe6564c343a2, 0x2aa266564c343a2, 0x564aaaa19012001ed4, 0x2125755939f9bcac9adcf97d7f0, 0xa8554949e1d62, 0x4aa72f09bcac9adcf97d77, 0x402806aaaa73f99555184ffd77, 0x1599552524f9ffa2, 0x806aaaa73f99593084f79d77, 0x37a594932a9d7, 0x1551332b260dd77,
0x2aa266564c1ba2, 0x2b555539edcaaaea8f7bd77, 0x4f009016aa435340, 0x2d00096aa5c106, 0x10092bad99cdeaaba24afa2, 0x2d000f56d5550801, 0x95d74e7b72aaba70cafa2, 0x1d0a41249462, 0xa98ff72aaba70cafa2, 0xa98ff72aaba70d7a2, 0xa98ff72aabae0d7a2, 0x55406564c1ba2,
0x12a98ebb3aadb0efa2, 0xaa9bb3aaa0fd77, 0x152a98ebb3a6e1877d77, 0x155133b260dd77, 0xaadbd7642a0fd594, 0x1f5530f3a6e0fd594, 0x2aa26764c1ba2, 0x5540764c1ba2, 0x5bb2be11ba2, 0x1013f9d5557895d77, 0x155133aaa0fd77, 0x4aa72f3f37d37578dd77,
0x155133b20fd77, 0x2aa2675541fa2, 0x1552fe7641fa2, 0x2aa267641fa2, 0x8aaaa03327d4, 0x53aaabe1ba2, 0x2155252152f8dd77, 0x25b09ccfaaaa0956e372d, 0x19d90101f52737595b6a42b294, 0x15d5959d5701e0350542740, 0x9640403555595b3d57375555394ac842b294, 0x4000754e4a80f40,
0x84806aaab2b67aae76aaa09a92b3a2, 0x21552cfaaa0fd77, 0x42aa03aaa0fd77, 0x46392a55b04eef1, 0x1552cfaaa0fd77, 0x16eaabd21fbaccd, 0x2aa03aaa0fd77, 0x1552cfb230dd77, 0x2aa03b230dd77, 0x1552cfb20fd77, 0x6655d3eaa2541c0, 0x2aa03b20fd77,
0x566554948a03be2, 0x21eeade7475d, 0xbfd84e67d5551c9dd5734, 0x42aa649f5541fa2, 0xbfd84e67d5551c9dd594, 0x2aa649f5541fa2, 0x53aaaa105d2ed, 0x555de4a68d9011ab9bae9ab5ab2a9594, 0x64a5346c87a31ab9baaaa9ab5ab2a9594, 0x4bb32aa0022c10540ca84, 0x9c0015355b32ecbcdab4b2ba9d4, 0x250029553876ced55776da1dd594,
0x42aa59f5541fa2, 0x2aa59f5541fa2, 0xe9dade7475d, 0x42aa63f5541fa2, 0xb742020af0b852a1173aa9594, 0x2aa63f5541fa2, 0x25002d53199655cdd555436acaeeacdf, 0x210f0c0078420, 0x16aa94a00552a00f5dd594, 0x8000f240eba94, 0x2d929400aa54f45ca8fd5dd594, 0x8004a9c95018420,
0x15959955005d0acb2b2a556ab65aa0, 0x12cac9baa8082ecaaa94f2b2a556ab65aa0, 0x10000c0952854a72802dd4, 0xa8554075541fa2, 0x5b250103d17425b951faad94, 0x10074a803d52a0, 0x5ad51a07a2edbcab9dcabd52baa9594, 0x8554075541fa2, 0x554075541fa2, 0x42aa03b20fdf3, 0x42aa63f641fa2, 0x855407641fa2,
0x4aa11332a380fed, 0x55407641fa2, 0x94d2ca1ba2, 0x41c2a387b97, 0xa81f4165, 0x42a7a4273861f5d, 0x10aa9291803a2, 0xaa80e80fa2, 0x1d08e1b020b62, 0x5f4eaa7e34c67, 0x2d30c77b23709b5d, 0x2d30b677230fb72d,
0x10000d54e2aa84782, 0x10007014943da50, 0x96e401b3f, 0x10001d4e33ab800e, 0x2aaa59530f00d77754a000, 0x3a63970002bbaeebb37a6b2282ce, 0x564fd74c3c035ddd5281a10ce, 0x200d05404e, 0x1d31f80015555d775d9bd3594e8a14e, 0x2aa9928080293be282ce, 0x42aa2b4ee460977, 0x1042c3e,
0x1db99292aa5b4e, 0x20c800bdd506d576c5084250, 0x800155d65755dcb6abaea166422, 0x419004ee9f55d76abaeba14822, 0x5400b3ad49db153eab0, 0x4000aafabaaee5b55d7133f62, 0x124003aeeabaed575d45084250, 0x4175003dd566555dc6773aeba90822, 0x820025d566555dc676abaeba48422, 0x1000e1f505566d4502, 0x855404ee460977, 0x5228ef64c624c762,
0x42aa29acee540772d, 0xd86a9d5550a9679b5d, 0x42aa2b4ee540772d, 0x400055d5865654e15a50, 0x11320c1c1c2804, 0xaaac855420201a755292c9aa90aae, 0x4035995b357b73b5553c9aa92ae, 0x1552ac840401c1006, 0x54508eb015d0e08356412, 0xa6424a40003c12, 0x80f05d0baaa6c3b2a70ab210aae, 0x1359db3bb73b5553c966a92ae,
0x4b001ab3e4e805, 0x2b6f080a546ad87f5efec6a174212, 0x2a484052a355d757cc36766ea70ea5a2, 0x40007e85216b214e, 0x544808255d6557cc36766ea70e9cda2, 0x215514d67721af77, 0x544808256d567c77a76350e9cf422, 0x215515a7721af77, 0x15b04625a3, 0xa92aba0772d, 0x655433a85, 0x42aa027721af77,
0x855404ee40b77, 0x15cead3ef036a0, 0x129abb95f165b53d, 0x12654064be10, 0x2d3b95f165b52e, 0x42a73cee462cb6a0, 0x24a814362, 0x55401b3f, 0x10aa809dc8c122, 0x119e5424b6a10, 0x54919cec2bb9462, 0x2000204fd951fadd4,
0x85581bbfcfec9741ba556, 0x81010377b5555b9ddbecabe53ba1594, 0x400045172a3d2d4, 0x200295054783, 0x215514d67721a7a15d, 0x1500629a2, 0x42aa29acee434da2, 0x22800343b2a3c9d4, 0x83c83d0aa02, 0x10e6856430acace804, 0x5400caa81f202, 0x80a416075f43b2a3c9954,
0x42aa29acee435e2, 0x42aa2b4ee435e2, 0x208c3daa0, 0xa832aba7387, 0x855404ee435e2, 0x10aa809dc8162, 0x552618ef64c2cb62, 0x2001690a8c12150, 0xb4d5ae95955d13263b5d, 0x2b09d2aaaabae2cb631, 0x1584e955555d7072a1b5d, 0x168007ab6ca85c504,
0x150b84e959553b716a1b5d, 0x85540764c2de2, 0xe856657c122, 0x155595b3bb7955553c9a3b7f0, 0xaaf9cd6b2aaa16d7f0, 0x20035470c8e1d04, 0x5652aa10103c04066d0aae, 0x1559fdb79537539726d7f0, 0x2aaaabfb6eaaa6ea7066d7f0, 0x42aa29af6434da50, 0x54919cdd42e9462, 0x15530cd7b2a14ed3f,
0x100007a159d1fadd4, 0x6c0007240edd4, 0x7460078cf9005, 0x2baa2e8085d06d006, 0x3abaa9dd0355754a75d0c85a4820, 0x401542aaaeb353e9ba9ab553ad594, 0x170ac1986a14c762, 0x42aa29af6434da2, 0x42aa29af6435e2, 0x10007caa8d46eb2aaa62e852ae, 0x42aa2b764165e50, 0x42aa2b764165e2,
0x42aa2b76435e2, 0x1f1834035d3a5655547d14250, 0x2100035593d556403ce, 0x2a003c274a8543c0e, 0x2000a5755555d2dacaaa98ba7d1badae, 0x101a09575955d2daaa9bafa74ef75b0, 0x1f03c035d0ba54fc6a5d14250, 0x74000c274a8543c0e, 0x80d090abaeae96d64dd7d3a7d1badae, 0x15fa85263a540e972119b807, 0x560186eabae84bf26ea13e9cd5250, 0x4000c274a8543c0e,
0x42ae10bd6654064c7650, 0x134207034a90802, 0x85540764164da2, 0x4aa0bb2a357562, 0x553a10129a903c206, 0x566eb20104c97aa5d590ca8d954, 0x52508086e973aa50802, 0x85540764165e2, 0x96aa5509bb91, 0x8554076434da2, 0x3265597acaaa8556d437fb5d, 0x8554076435e2,
0x200020233d800e, 0x4003d53b555575c06, 0x2004a494aae8c0c5, 0x1000fa706575c482, 0x9a8695595d7127bb5, 0x400032858250, 0x4003d53b65575c504, 0x200a9709d532abaa6a3f090, 0x10aa80ec8162, 0x5540764c2de2, 0xaa80ec98122, 0x8ca706e5424b62,
0x253bd6555429362, 0x158cf21550805, 0x255531d5425687edf, 0x554076435e2, 0xaa80ec8162, 0x80000080000d706c04b62, 0x12a6cd001, 0x361c95001, 0x804ba54d573b53f712ad5d2, 0x2f6b62ced4ca0dcf62, 0x10aa80ed8122, 0x216c9003,
0x554c55ea805e2, 0x55475ea805e2, 0x1000480000e, 0x8005a40125acaaaafdab9dbbcfb52a94e, 0x1000b00025acaaaafdab9dbbcfb52a94e, 0x20016900496aaaaa0ab9dbbde9b2a94e, 0x24a860004295000, 0xaec942070021494a06, 0x4000001d406c80001, 0x101d6a564f0b5b20642, 0x2559dd06a803e94484, 0x1000001a8433aa09240e9002,
0x10aacace8347f593c2b3aa195917642, 0x2155d959680aa8bb2aa07aa1d365a2, 0x5546559d815e2, 0x554759d815e2, 0x20002bb2e0cec81820, 0x55475e815e2, 0x955494ea81e2, 0x12aa80e815e2, 0xaa80e815e2, 0x77542a02a2554070805a12, 0x567542b202641d75643212a90ce, 0x54df7dd640043d4aeac8402a90ce,
0xaa5a002169005642, 0x9210f60000e4ce, 0xeeeaaaa8d00545aa406ce, 0x2a6fbb2b2002957d4aeac8402a90ce, 0xa542a4a800f08140e, 0x1506647002521000, 0x2a6fbb2b200957d4aee843555212, 0x3baa15340078402a90ce, 0x54df765400157d0caee843555212, 0x15bd5086f54dc1d5a2, 0x200256f542f6afa6ae70aa90ce, 0x2b238000eac804,
0x541908ad054a001e90ce, 0x541908a354a001e90ce, 0x2a0c8450bb02f41290ce, 0x124201c00024ce, 0x57676565400173ab212a90ce, 0x2ba5908603502f54355a2, 0x2a4840084000d46, 0x15501d0062, 0x80ca654b3671840, 0x320038a790ce807, 0x1001e53a790ce807, 0xb406036d,
0xece8581, 0x44f972d6d, 0x4b22ca654b25d1840, 0x86538b1aa501fadd4, 0x22d410028649754c84, 0x561abde0000f5d2, 0x10800209f666427875a2, 0x43aaa0ed5d, 0x3e000d9f52967ca04, 0xe800080ce807, 0x10000000b280080001, 0x97a2eaa8b52a7420642,
0x192f831848abba12b45a80b, 0x94000aa5280d46, 0xc9554a0021e59004, 0x852597a287a952d9486, 0x1d51a33e85d01e086, 0x75a5780016825a2, 0x10000728ea500, 0x12541651f, 0x54aaa02b5ebbaa0, 0x42f950943d413e85278565a2, 0x84016b365, 0x1550d57add83ad,
0x854a00e01280d4e, 0x156b4040400d5a00, 0x9564b2d791820acaaea806a9525540, 0x19d599d9680b2abaa2c21954a92aba2, 0x2ab2d50fc3562, 0x194c940041ca15002, 0xa65402cd80002, 0x85297800010c86, 0x42aaa2a4b61cd2d20040, 0x85555421916c3a56554b59d12a1140, 0x33a14defc934b48d0cb40, 0x2aa2aa75555215a1,
0x5545548555215a1, 0x203ad478ad12a6, 0xaa5a00953c32d69baa6, 0x195559f2d6b50f, 0x1680a55500ea02, 0xaabbd46faaadb2cd61, 0x1551546faaadb2cd61, 0x8095801faa6, 0xaa5b2240309cfe6657dce02, 0x10101801faa6, 0x2a140137aa73f9995f693aa6, 0xaabbd53aaadd24d61,
0x32611cea41f1f421, 0x12aa8b3a5507c7dd54d, 0xad555d6ba5924bdb52cb, 0x2aa2a8df555a14d61, 0x554554ec81521, 0x2aa2aa7555a15a1, 0x554551b855a14d61, 0x10aaaab97e118c6e5d5bf2, 0x7f4251ea1b2a16, 0x21f3207c9b256, 0x268508554a34a8402d6, 0xaaf9caab767230c66bf2,
0x554554855a14d61, 0x554554855a15a1, 0x4b259012feb20d765a13aa6, 0x87a80801faa6, 0x64a72c00fb2000, 0x555dea90a804d61, 0x12aa8aaa50a805a1, 0xac8a4aac02, 0xaa8aa90a805a1, 0x5575ceaa0224bd52aaecfa9c802, 0x95545685472cd61, 0x5545685472cd61,
0x2e3803facadaca85576466aa13aa6, 0xb8ca0132ab27aaec9403aa6, 0x1000003dc7002acadaca85576466aa13aa6, 0xb8003cd9f2aab3e0a1b50f, 0x43b2e7144cb, 0x200000147002acaade84ae5b5055db2f, 0x12aa8ad0a804d61, 0xaa8ad0a804d61, 0x20001aacfea555542cad40, 0x65e67cd732ab692da1, 0x6db20225ed5469d55d92aa802, 0x2ae32c8080caa8755d92a804,
0x2e32c8080caa8755d92a804, 0x5edb202242aa355955d55d919aa802, 0x16f84f0cb740c08a04, 0x171c005dcaa595aaaa9902a6, 0xadf9642064496a0b39cc67a154, 0x2ebe59716025aa6495f39cc67a154, 0xadfb644808eb2a155d5b804, 0x5d5db32064065436b2a155d59ac8200, 0x12aabcc84af32a7a93e421, 0x10daee835406f52abb2f2eae16aaa54, 0xa4aa1600a075a500, 0x11e10203d406,
0x2000caaebabe73bf2a7669502a5b, 0x23803bcacab8b3bfeaaa73184e5b, 0x54edb202032aa355955d55d919aa802, 0x4c7090195aaaaaaeaaec8cd55a240, 0x131c034aaa6b3219d79d39549e957, 0xaaa64203dcaa5aaec955552a0540, 0x255577d8e65472da1, 0x810005d4a4fc081, 0x5be11f2dd68e0752a02, 0xd8e743205ad0aa8b48290ce1cb, 0x47007795955314bfeaaa9502a5b, 0xc9467800c32000,
0x43259121216192806, 0x13b7380a80e10000, 0x176eca9d93224000ed4, 0x172ceca98391201605ad4, 0x5f64b2a60d54483092994a95ad4, 0x1900070810cac1e1, 0x8fe2c065543733aaf6e6feb290a32cb, 0x2192cc8099516a192806]

private def out15 := words15.map unpack

private def export15 : Nat := 0xe3ec9f0379019831129a0fbffffffccc9b61101448f206f05280000e0008045202c03092900008872dc020a800000008200000a8408002880000322080002200

private def history16 := pick out15 export15 ++ history15

private def mask15 : Nat := 0x400040104000400040000012000000004000000000024000001000000000410000004000400040000010000000f734044000000322100ebe000000080000e861025004a0000a960001003a0000eb860046830100060080c729e78b00fa08c5f769ffbf76ae48f52e2d5600108a32653000e3000040000000c00200106000002956d1de008dfc60020150200c00eb56c1e4420f220b10d55f99d5bfc90680d01020000b54d5ffdaf0000240850cddf00000004e4e79a69856160654547609b041e0672147609b39f9f1ed5961f640dd979481840a600d31b9041961b620bc0c94db9842000bd88be9ad8c2000b9089291d042000df7adcfc70680040db794a0f14c0405622c60981c9000243870e9400609d733e9f9434df78dc75f16ba084f249470e0000dc08b2800080000100100400000048000000000180184000dc00000000440e0b0c6025ecad0400900000024002004839110180000442401104c0031210200002081000400a10030000a5000000081010000000000016381b02010c1a0401000822000000aa500000120010080008040001480548000000a00033128841200010000740440020004000035183b201030400006356080021400404000000000800522401000e016080000000002000280000010100000a3023bf781f80035920000026c004c0046ddf4986b102222b000201020300805204080819e46410cbf02206c0005095499c0100a48c0040010228c163211100054504027a420008bc5000201560082000001014000fd9f10800060562820048002a080a001116340d68120c1008080200a7fffef7efd7fffe7f7eef7878bf0413

private def hints15 : List Nat := [
0x17b9719e405c15ab3, 0xa915d83d, 0x82290200d6, 0xac1cab9, 0x234c6227aa29c5471, 0x8d1998029, 0x8bc998132, 0x87202422f144e79d1a28, 0x12f25c128, 0x42ed35069d2, 0x36b7c0de385bb874, 0xbe9781e8,
0xe099717c, 0xcbe8c519, 0x11a1330832e157ac14, 0x2706ff2d4f2a5c, 0x8bd5749c1, 0x2928e5882d793e44d, 0x25c4368f693c8d, 0x52588438a94373, 0x68e2, 0x876a0e2ea, 0x11087130e6e716c72b5e, 0x3756e71ce31a8f,
0x14cc72b5c, 0x72e6ad142789910f3b8, 0x35c21870a85, 0x448c924c34b9, 0x97335c10a28, 0x4a2032a32f7, 0x3e17aa45d273b8, 0x104233d, 0x103a0833b, 0x13622605aae, 0xfc9fa128, 0x11743cf65d9914,
0xe1dc1943, 0x461239f04d04508dd394a3, 0x221341e8c097487, 0x125ecd74e48a0a34d5, 0x2a24a4, 0xf6cbd264, 0x2bea21, 0x148358200435ff0fa2327c, 0xf6cbd24e, 0xb1563204, 0x2e24cd6ed8e28e6f902217, 0x17c51a,
0x86cec7b82, 0xbc9799a2, 0x88474bf42b, 0x21b3266dcd6e94b, 0x5bab7972c2e, 0x165d7741c662cc8a58b5, 0x9a26c91f186, 0x432d34c6024b, 0x931259ce, 0x2664ca7ca8a227, 0x4344ca44fc0d, 0x2f5a46ba57d41c,
0x4d0f1a1e, 0x86892510d65302a06b86, 0x1c137b16826015a9b, 0x1374a8b6338ed31a519b, 0x96c893348b60e199bdb1, 0x416342b998d024, 0x12510d, 0x5b67a4f4c8a5ad, 0xe199b1f35e104a0ea0e, 0x8990ebdb8818e0d9b1da, 0x8768b6336, 0x45eaba4e019f,
0x2003866f350, 0x90b6b72, 0x118a2e2d4, 0xe19bfc16, 0xb9d7c829, 0x892adb139, 0x1109a0f3aae85f19aa, 0xf65e922c, 0x21aa43af64fe917, 0x7a8fea1e, 0x78cf721e, 0x8750e5debc24152ebb2,
0x23855ea5a20a330, 0x16d3716e452e182dc, 0x8e11779b3, 0x9ba485b236369ad31a5435, 0x21cb41e9191bc9f, 0x2168366cc177418, 0x11ac957, 0x10b61631f, 0x42689d0e894, 0x8f8eeca32, 0x220e4214c8f3348, 0x17f08aa1e7928f52039b,
0x102c4db39, 0x8cddc51c0, 0x2f2bd9, 0x46600a4992b3, 0xbb97a9e8, 0x808fb382, 0x4c46b51662ba86, 0x89ce5a6d2fa81a52a23, 0x9c82ab99c01e4, 0x5a60bae7, 0x79b0d383, 0xc35879c18ba,
0x1a6867, 0x7b2f691f186, 0x10121db64cc8d871ff, 0x61712085988de5b7c5e, 0x4bc47dcd50ed, 0x4a080d00dae, 0x109b550, 0x12042002d2705a460d, 0x86fced382, 0x441cca5081e6, 0x109b5fe, 0x2023109b137405,
0x872d07e39c7c8ac7349f, 0x9a138a03, 0x80501a70, 0x9a533a01, 0x26c9c7, 0x4b4967252105eb03608b38, 0x6d8db9bbc77, 0xd85abb0f87d14a2a279, 0x20047a72079, 0x1311b63776450f262acb, 0x4498b6bf9ab453, 0x26e91e9c864a64b6e,
0x38a701058efaf3, 0x6e8623c5b5472, 0x9ba78015acc596b95720e7, 0xb3966c5d, 0x7e9b5b6c0ea4f8e22bc, 0x1c2392ce, 0x6d4dd0d246b, 0x198c7886e6a71322d2bd, 0x6d4db5b346a, 0x32598169c38, 0xcd68550b438, 0xd596066c,
0x57aaf0e3c3e, 0xcdd9ab369c46a914e292cc, 0x10fa1facc, 0x9aef80e8234, 0x16308e0e384, 0xce8e09c6c1c, 0x891d19497, 0x112493a, 0x200673, 0x8bd56b2ee1f87c613b01, 0x11a3e7654cfd9f46d, 0xba96945e,
0x11c42ab052cc1971f0, 0x213396e99d0a1b, 0x23486850660f37f, 0x800f360d, 0x482740e0, 0x6e8dcdb343698ac8d65cc7, 0x1bdb821402d231a8f, 0x107e0f2fa, 0x1374df35c1cadc1b9c5f, 0xdd1b9b6686cc7d8b474, 0x62d3123da8e, 0x8596f1b8,
0x4684cf9989e6, 0x9e21f, 0x88d14206, 0x230475215fda34, 0x1c741b1322735c, 0x1d9372c7594463, 0x4dd0cc685ac082, 0x112a28276, 0xc558c474, 0x42e735a600b, 0x7746d110c8b, 0x10c21731e,
0x1cd42eb81719ff, 0x158242d26d19a3e0, 0x2e35c0b29641ff, 0x9bd3714d9b0715224ba, 0x9b190901bc138a911354ba, 0x958ed72318e, 0x10b9cd694816132c4, 0xc5592b1185a05, 0x1602b03d86ead8, 0xb81719ff, 0xdd5b9c73, 0x8925232411f0ffdf0237,
0x17c2142913e0f06a4, 0xf5a41235, 0x3d93440cd7b41a, 0xd31a54456faa867c015, 0x7827c005, 0xd94aec9ed2e, 0x236953d32d02321, 0x37800bb3d50cf4, 0x126c66048dd95681f, 0xc118607b, 0x8c9994204, 0xd984f406ecb6a4a7c6f03d,
0x1e7863, 0x8da766ccb618c858f1f1, 0xdd9ba473, 0x3710e36bed7626b51, 0x14fb838d31a233a91, 0x1408eca5d58c62, 0x1b954cc5f8c2a4199c6f, 0x9b99be468990645a7c4d, 0x4d23d8d0558877, 0x1b8db413f1c6d7daec4d]

private def tags15 : Nat := 0xbf984c65d1209871339a0e3cffffef5f8b7210fd48d206f15a88c04f420c8c5adac8709298251b9f119074f842134288100000ac7282078aa11be22880203300

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid15 : mixedBlock 11 (pick history15 mask15) out15 tags15 hints15 = true := by decide +kernel

private theorem good16 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history16 :=
  extendExport a 11 mask15 export15 history15 out15 tags15 hints15 (good15 a hs) valid15

private def words16 : List Nat := [
0x1060e0ed4804, 0x153b6cc890195384aa192a804, 0x11c24065543733aaf6e6feaaa90a32cb, 0x15d0ec89913216100ad4, 0x4700d2aabcc86ede74e5521461, 0x32a94840800001, 0x32a94804080001, 0x255577b665472da1, 0x95dfc4854d, 0x95545685472da1, 0x5545685472da1, 0x955453594925521,
0xaa8ad0a805a1, 0x2ab32e2aaaac818410, 0x232c80f795953d6565ad25740, 0x465900595953d6565ad25740, 0x4aaaef51bccaa860e1, 0x1065ec02760b, 0x5aa00260d6c802, 0x432555001610c9554684, 0x2159dd00130c58a9552ca40, 0x4aaae1f51bcca8e0e1, 0x1971eaa6654ed60e1, 0x2d4ea8de6543fc21,
0x4aaaef51bcca8e0e1, 0xaaccbbde55652538410, 0x800380ce8ea02, 0x2000af2752a85542de1, 0x1534bb2e1abb60b, 0x4aaaef54cca8e0e1, 0x4aaaef51bbdaa40a1, 0x5feef235b4c0, 0x2b011e48140, 0xaeaaae9ef3a5064b24aa50543ea7e4ab, 0x2bab2ef203ec2aebbbab3aaa1559a84aab20db, 0x155799f52abda8e0e1,
0x2a6a8561abb60b, 0x9555dea90a8e0e1, 0x4aab2d54eaa81a1, 0x556412a943d561, 0x1000000048c002854b0a9435540, 0x2b0a961528140, 0x12aa8aa90a8e0e1, 0xaa8aa370a8e0e1, 0xaa8aa90a8e0e1, 0xaa64a02016901454, 0xa64a69402d2000, 0x2a192c809ba85aa5acc854a000,
0xc96ea6f6806ab32b692807, 0x15719654269baccb55b6ab32b66a33186d00, 0xb4592ab, 0x458060a802, 0x232800bb96d56656cd75cc6ea96855640, 0xecaabaac8d332b7e11d561, 0x800016e3280036bb2babb25554b67740, 0x40016ab270caaac8721420, 0x4aaaef54cca80d61, 0x95545549491dd21, 0x9555dea90a81a1, 0x12aa8aa90a81a1,
0xaa8aa90a81a1, 0x3a001a4ca85810, 0x1040c01a0a802, 0x841909206e0e105416640, 0x2a194a80281aaeca54155640, 0x1352d995c2aaf525561, 0x150a01c02a6c802, 0x11e102003d740, 0xaa82b2a02254ddfad52943556410, 0xd801b23555555d9d919aafab4eab20db, 0xdb401ed546ab2abb3b23355fb3be40, 0x55edb20212aa355955d55d919aa802,
0xddb400323555555d9d919aaa5467f36fb, 0xaa52ef6b64a1f24806, 0x6f4a010b5654a5aaec9554155640, 0x5433a10168613252aa802, 0x1bd9d0013750ab84b3b233556a8aab2d2, 0xd82002aafd52aaec8cd54155640, 0xaa74202020f24a804, 0x2aaef3b85473561, 0x8742aa03d6ae16eb98d4d52aa28410, 0x5432b32aa0020ea194a802, 0x17b9599550010755d94a802, 0x2aaef3b855430f321,
0x5c7009991aaaaaaeaaec8cd55a240, 0x6da0019d7555555d9d975553554a8d472e65b, 0x1554a406c63b2f52aa52806, 0x55774aa02d1da8fa955d92806, 0x2af7b3aa034d6afaa59d975553554aa8d6f5, 0x155dd2a808087aa555d919c802, 0x155779df55470f321, 0x66406a3543, 0xac4c94616806, 0x2aaef3b85470f321, 0x15dd0aa80255d5555433ae772a6ad5142eb0, 0x200356f57ccae6eaaaa1a8b2aaeb0,
0x2aae1f3b8554303f21, 0xdb400a1759555d9d97953554a8d56aa75, 0x2af7b2101eb57d59d9d97953554aa9af5, 0x2aae1f3b854703f21, 0x2aa76000755d5555575576466ab211b63, 0x6db203ed5469d55d92aa802, 0x326002f555d5642abae53990a8f9555, 0x3276000755d5555575576466ab2151363, 0x15d6c809734210b55402d4, 0x15d0ec808990b0b412d4, 0xaaeb6400b0eaaeb55402d4, 0xaa52e2ca5ad4b92556420e3,
0x155dd9d501f6152d575aab211b63, 0x552958e01fa004, 0x157b001ab6aaaabaabaeaba6ab21902a94, 0x52550075a8f1642aa5040, 0x1005c8542a161c152c082aa500, 0x2aae1f3b85471f21, 0x1b6803daa8e43b3b23355fb3be40, 0x153b6c800ca9c2555d92a804, 0x2aaef3b85471f21, 0x36d901f6ab2ae2aaec9554126, 0x5edb20212baae12aaec9554126, 0x55ef67540478ba955d92aa802,
0xbd8a02095759550aaec8cd54602e1ab, 0x9abc202020f24a804, 0x1b68002aeaaaaa19d979535568d472e6a3b, 0x55ef64203d6afaa59d97953554aa9ba35, 0x1b001aaeaaaaa19d97953556a8b2e6a3b, 0x4d6db202d69556a955d92806, 0xa850f600ea6806, 0xa8158e016ba004, 0x17b6803baaacafaa55764b2d242a6, 0x4d6db202020ea192806, 0x840007547ac803, 0x17b92806aaacafaa55764b2d242a6,
0x450003320e74a024ab, 0x555c3e770a8e1c21, 0x555de770a8e1c21, 0x2000eaebabe73beaaa76b502a5b, 0x2af7b21011eb57d4aaec9554126, 0x2f600355d757cd5765e54c5502aa3b, 0x555c3e770a8e04e1, 0x13b68015655d655575576466aad12a6, 0x1d6c80f5aba41755f55693aaa16, 0x2abad901010755d6c802, 0xbb9552020200aa82c56, 0x8521bc00fa02a02,
0x675542a2b4043c08aa02, 0x2b3aaa150109dd3d575a2a8bb26, 0x44870b9516a6a804, 0xc854568080072100, 0x33b2159120320f3a032100, 0x4df64b22640777d64aabaeaab612aa843b216, 0x2380156555e642abae57592a43b361, 0x2af7b26b405d6a59415693aaa6, 0x2aae1fbd70a8e0e1, 0x555c3e770a8e0e1, 0x86c3a01aaab2aa7a99df975734a95aaa6, 0x360049554d47a73bf2eaeb502aa3b,
0xbdb4002ab2ae19d55d79f55693aab61, 0x36d00d5559551bfaaebcfaab49d9b6b, 0x40742aaa3a8a7af, 0xd800d557d7d355d79975049d9b6b, 0x42066555602f2cb, 0x11c241555655473aaf6e6feaaa90a32cb, 0x2186e92017b26, 0xaa5a0202a0e905406, 0x2d01d4aa42d2a02, 0x555de770a8e0e1, 0x11d40c16aaeb2a19d5ba8140, 0xa96a00aaaa1d57652b6a1d740,
0x2abad556803aaca85575cc6a6a99155640, 0x4104d0f652ca0a802, 0x153b2caa808255d555542abae635354c8abae5, 0x2a69f90104adaaaa85575cc6a6a99157410, 0x14fc808256d55542abae63535b5b9157410, 0x2aaef3bccaa8121, 0x1bb6986d6ab, 0x5d47090d51aacaaeaaec8cd56d41c0, 0x15531e4044bdaa8755d92aa802, 0x2aa63c80890aa8755d92aa802, 0x11c0132b6aaaa155dfd397528e1753db, 0x200d6aa802,
0x1351c247bcaad52abaf3f20abbe1, 0x26a3806aaaad52abaf2b6aa0abbe1, 0x151c0355556a955d795b55b16bbe1, 0xc8542b2d6ca4175a9650553202, 0xa98e000aab87dd75e5555da0561, 0x11c0015570fbaebcaaa940321, 0x4b21809099d92aa802, 0x15353c00b54b9ecddaa802, 0xaa95b2240b579dddc807, 0xa932e2dad50b92542546, 0x2ae3c80977baaaa95cf66e4d541546, 0x11c0015570fdebcaaa940321,
0x27016ab, 0x2aaef3bcaaa81a1, 0x2aaef3bcca80b21, 0x2aaef3bcca81a1, 0x9e00955799f39d77f750777556410, 0x555de770a81a1, 0xaa8a770a81a1, 0x2aaef6caaaa8121, 0x10d8741aa696f52aab97b369432aaa54, 0x107501000eaa6, 0x2aa14ccc8100f52aa52806, 0x36004956c3e72b557b5a8a15756b,
0xddc97c180b8d6d9295546026b, 0x43b2ed03cb, 0xacbcfafe6b, 0x15b0001aa55978e7fa0b, 0x135b6c808056a955f7b553968e7fa0b, 0xc9db7c180b8d6d9295546026b, 0x3276d091e309caa554a5556a9ae65b, 0x64a5914b2243e4a000, 0x3276d090084e554aaa5f5396a9ae65b, 0xd9db4d05f94d56466abefeeaad514a6, 0x410006a97416e0b, 0xdb42434a6ba3355f7b55396a8be6ae0b,
0x54d5d76754040b54c96ed54126, 0x7574a0060354126, 0x564255716a10207203640, 0x36b0b050c3e73eeeaaf23072e6a3b, 0x2aae1fb1caaa83421, 0x1b73800a98a10000, 0x54edb22647f94d56466abefeeaad514a6, 0xbdb401ff64d56466abe57556a8baaa6, 0xa98f202020eaa52a804, 0x1b6f828749f3f235d1baaa6, 0xbdb400197595f355f599755693b361, 0xcec97ec0f343b252aa802,
0x11c940d297b3e9296a02, 0xcec96420436daaac3aaa52aa802, 0x4df64b203c72aeab2ab66abeb32eaad517540, 0x64ad70160f252a804, 0xc95a02020f252a804, 0x1d02e02d27c891baaa6, 0xdb40132aaeb2be6abeb32eaad27461, 0x55dd76403fd66e4bbeaf5f51eaa6, 0x154a5ded14b20f24806, 0x2aa92a80899075529540ad4, 0x1595d2ab8b0079374206, 0x2aae1fb1caaa81a1,
0x4361d06a9aaab2afb7eaab97b34a943aaa6, 0x360049554d47a6aab557575a8baaa3b, 0x555490655455061f50cb, 0x17b6800326ab23355f7f7556a8baaa6, 0x6da0099935599b355f7f7556a8baaa6, 0x2aaefb1caaa81a1, 0x5eda00ebb0a5255554a8baaa6, 0x15529644c8992c3aa94804, 0x1553b6c808087333aa92aa802, 0x5495509aa0166806, 0xa92aa3526a9419a1b2aaa6, 0x17b6806aaacdcc955255554a8baaa6,
0x1b6802665d6466afab32ea0925b6b, 0x5600b0bccfeeacc8c1e1, 0x2aaef6caaa81a1, 0x2aaef6cca81a1, 0x20000f75536954a540, 0x555ded0a81a1, 0xaa8ad0a81a1, 0xb8c66963821, 0x5f6a498f3bab, 0xc8a590aa8121, 0xc8ad0aa8121, 0xc8ad0a81a1,
0x8ad0a81a1, 0x4a6b65ec70611bd, 0x32ef6cea860e1, 0x32fa7531fad41421, 0x32ef54ce8e1c21, 0x32ef54ce8e0e1, 0x5541733e1, 0x32efb1ce8e1c21, 0x32ef6ce8e1c21, 0x32efb1ce8e0e1, 0x255b7ce8518e96d, 0x74229baccce8ea02,
0x32ef6ce8e0e1, 0x65deae328e0e1, 0x65df6328e0e1, 0x5c3fbf0061, 0x65dea928e1c21, 0x65dea928e0e1, 0x65ded28e0e1, 0x96456cea82421, 0x32ef571ce81a1, 0x37f6f9d2b4a602, 0x1977aa4a1ef76, 0x32ef54ce83421,
0x65dea9282c61, 0x65dea9281a1, 0x33aaaef9d9551402a1, 0x255577c98e5d650baa1, 0x32ef6ce83421, 0x956c1256506b6a1, 0x65ded281a1, 0xaa8aae328e1c21, 0xc8ab2128e1c21, 0xc8aa928e1c21, 0xc8ad28e1c21, 0x1538f7469b02fdb,
0xc8aa928e0e1, 0xc8ad28e0e1, 0xaa9fd432b32912dd3, 0x1553fa8656640d76, 0xc8aae3283421, 0xc8aa9283421, 0xc8aa9281a1, 0xade5d20a7e1, 0xc8ad281a1, 0x5ec07c334a16b, 0x6c94fb8e0e1, 0xbd80fac2421,
0x6c94fb81a1, 0x1305fec103, 0xd80fb8e0e1, 0x8ad281a1, 0x251cd001, 0x4d53385475034d, 0x101c80e1900, 0x1001c80e1900, 0x3ae17b34208dde6b3, 0x5c7571cca98a95f3b35ed, 0x4d53385470e14d, 0x8dc79d4adb54665b3b6ab,
0x6f42af6d5b50aa5525db9b2, 0x4d5485470e14d, 0x4d6854750614d, 0x4d685470e14d, 0xeb80d035bb, 0x9aa90a8e0e1, 0x5c732d47503e0b, 0x3a69af65a10414d, 0x9ad0a8e0e1, 0x1bd770242830, 0x3a6b765213034d, 0x46592a55186d3db,
0x2e518eed09f95ce0b, 0x4d54855230614d, 0x4d54854b0614d, 0xfadc6242760b, 0x3ae38e1842fef7a0b, 0x75ca3851fd2a10b, 0x152952515523, 0x5635485520a14d, 0x10003c104d0b8268407426, 0x4300ac9667c2100640, 0x4d5485520a14d, 0x4d548541a14d,
0x21b00214d, 0x255001309d0, 0x2e2c32b2098fb1ab, 0x21e8f4787dd6d, 0x158f666764150214d, 0xeb84fb2292d0ededb, 0xcefb98d744875aba4d, 0x4d68541a14d, 0x5c73549302abb, 0x476ec8c2c30, 0x3a6aa4a4aa52ab21, 0x9ad0a83421,
0x465a42a5396e34d, 0x4d6854b031bd, 0x4d6854b034d, 0x4d68540d1bd, 0x4d68540d4d, 0x9ad0a81a1, 0x2d0a81a1, 0xe82aa5294631421, 0x4d694750614d, 0x2e5a7dc750234d, 0x5c924d50231bd, 0x4d69475034d,
0x2e5a7dc77014d, 0x26b7647074d, 0x2ff7b92952d, 0x4d6947074d, 0x9ad28e0e1, 0x1524a5302bd, 0x26aa4adf0614d, 0x1728d5565a553f2ec1, 0x4d5494b0614d, 0x4d5494b034d, 0x4d694b0614d, 0x936f594cb7f51bd,
0x4d694b034d, 0x5fdc58c19296d, 0x95c79596aed49d3b4ad, 0x4d54940d4d, 0x4d6941a14d, 0x936f594d7f51bd, 0x4d6940d4d, 0x9ad281a1, 0x11612b40421, 0xec963bfde8a3f51bab, 0x14941632f, 0x1d92c774af81f51bab,
0x1d92c77fb03f51bab, 0x154947074d, 0x269752fef0c634d, 0x41edf6b81, 0x16947074d, 0x15494b0614d, 0x333376b142b612f, 0x154941a14d, 0x16941a14d, 0xa7dc90634d, 0x22d3b25d30c6b, 0x6400f987fe70,
0x64186764130fc61, 0x10cbfec841ff54d, 0x2b26c32eb283f51bd, 0x16940d4d, 0x325a4ab0bdf0, 0x191d4a376da9c2fbb, 0x323a957dc704ae, 0x83dba6050, 0x2d281a1, 0x10cb55eee39047f30bd, 0x322aa754b5031bd, 0x645571caaa4631421,
0xdad5c6eead1f8a150ad, 0xb45254b06a14d, 0xbed6ad37531aaa6532154d, 0x66cf501d6c21, 0x101e5547e8b250420, 0x101b0f23d46a40, 0x322ab8f54b50614d, 0x322ab8f54b5034d, 0x20643aa64873f4d, 0x20bc9003, 0x101e5545ae8b202, 0x10b0f21e546a40,
0x20000e02696403684, 0x322aa754b5034d, 0x23ad54b21e55aa140, 0x800016d1554b20b552c84, 0x19b5ab8e64b506152d, 0x19b5aa664b506152d, 0x467aa965abf3a9552ca40, 0x191c7325918ba992ca40, 0x10000000072dd955992c8c5164aabab256, 0x82a05764a01c92b2a6, 0xb85d14078640, 0x322ab8e64b506152d,
0xcbba775458d76176, 0x322aa664b506152d, 0x4beb576b9920d41, 0x36b54c9b94e0d421, 0x219d4aa574b182a14d, 0x32ee957184a718a133d, 0x1042ff7641f40aa552, 0x2082ad4eec8016552, 0x10410433ab3207a8a5d952, 0x85c94036b420, 0x80000005820819d59907d6a8a15dd2, 0x203ac8f08aa900,
0x10412d73a0fa991292, 0x4104de12ac8035514ba0, 0x322aa664b50614d, 0x322aa664b5034d, 0x336b57184b506152d, 0x16bca5001, 0x336b5484b506152d, 0x2b2294fa48f5b1ab, 0x336b5484b50352d, 0x64557184b506152d, 0x9432fdb8d403, 0x52a0aa5edc50e152d,
0x6455484b506152d, 0xacccb742e054f3f952d, 0x6455484b50352d, 0x203caa8fd3adcf8e156, 0xcdad5a7664a85f33d, 0x1b99954827664a85f33d, 0x3250ca9001, 0x5e520c831c043, 0xb9ca134a0d33d, 0x64557184b5034d, 0x6455484b5034d, 0x13553325a833f52d,
0x149420ff30ff, 0x26aa664b506152d, 0x5f5421957b557572c82f95b57, 0x26aa425a833f52d, 0xea843376aaf63a8753b52d, 0x1f70d42a5001, 0x2b504016a0c, 0x42eacc8401e10c, 0x13816481e0214, 0x40067566420f24aa10c, 0x8a1d50403c24, 0x8a01d70403424,
0x149437800c3202, 0x42eacc84f080424, 0x290e06b320b0aa83ccad, 0xa5ab2bcb2a51d564a191a10c, 0x21770556b664a8b2e52d, 0x41df56643a57557b5059d792d, 0x10ca942d6c8e3ca5ac920210c, 0x4d5484b506152d, 0x4d5484b50352d, 0x2682d20, 0x2a6e9259daf4, 0xa832a7f261ac80bddfab,
0x4d5484b5034d, 0xaf81ea6a81, 0x435485aa1042152d, 0x6c35484b0752d, 0x13546e0420821, 0x7744a8d6a1042152d, 0x5495484b0752d, 0x4d5484b0752d]

private def out16 := words16.map unpack

private def export16 : Nat := 0xb7203241072023e00785e1a30200850202500002f0480000d38000240084400930864c0020406a010000401c40080000400022001800000c2004621006060061

private def history17 := pick out16 export16 ++ history16

private def mask16 : Nat := 0x92000000020000009000100000000000100000000000100000000000000002080000020002000000000010000007b9101a8002001ae88055e0000000c250074060008400000034b38000404310055c111600086800717082191842100000030f332b7ed4340505a7effcd8000215a407000600068e074000041200852f0800020a228659200007001400030040061294886ec879c05ab6ac5c9425a75a9087fb890007483287d4fd000750940fbfab8004000008470c30c39070311404f04d81030317410f04db8e0d88084b08300488d80904b8e200488d881043083000f00040588000006fe04d7388800006fe04c7290000404e3c4e3c30340002e521090cc2020247af2703d20a138db7dfcfda289003b8cd4f821a6f385a3af0b580607db9438000004406a700400000010208620001002a8000000020c80e65206c4100024c2801082f3913359620000000000100010100100000c20000201800c20010880000000400002100000000000002800000000808014820000009140d9100860c0200900000000900450c00000a100c600200021808a1028481000014000100202090400000040000000000112000a0004800840010002108001000b0423f8801040008604b9100808300a0442000011010001020000048000107f0236a3401000100000000904008600236ce840194401900a1100013102900310015117c683087697d05236c482c080846408853621001000103008800000000a00021210000445a0000100080049001002080099000008400240000010024400d440400000a00019002001a800013001000a51c4cdea899c4132babfd64d2507fffffff0c00022018000780001023808b0283

private def hints16 : List Nat := [
0x77b068cabcd790c3, 0x27589c51602f69eba8f, 0x7f0fe5fb270, 0x7b4f6dec262, 0xe513a1d454d1870181, 0x26c842b2, 0x392dc6584b910, 0xbb577bde, 0x72ba172814, 0x1f93f466e40216, 0x1ca134245b84f095, 0x18207a,
0x725b8cb1f93f466cb980c, 0x11ecd701901e7d4fd368, 0x7a04e14e5e0748e8af9, 0x1e95e0748e8af9, 0x57218a9188bf4, 0xfd1f9b11, 0x6f93726f37efe5d6a76, 0x72cc9931fd, 0x23212d606bbd76174, 0x7e29ac8973083, 0x5cc9b8b72a64a86e, 0xea5d3ab2,
0x119096b035debb232c4c, 0x3d2bbd761d0898a6d89c4e, 0x5eabb57a3dc, 0xabd589d0, 0x258826, 0x62ac243bbd0, 0x2984c, 0x14cd103c, 0x4ad980a2489003, 0x2322343d009416284, 0x224bfd2e4b8092fe9e7b08, 0x4ba58912084c0421cb8,
0x8d11b428, 0xc057a3b8, 0xbb651024, 0x3d08d91d4d34f13523202c, 0x11c84eb08, 0x96328a6bcd8632114310c8, 0x189077, 0x3d2bbc6313a07e5796cc08, 0xacb1161a5127457881c01, 0x23223a04b1c13a862, 0xc64d4, 0x23a9c938812a84,
0x12c577aec974f89424c6, 0xa25424bd, 0xc64d1, 0xc2184bfa, 0xc4989bf8, 0x512a1276832, 0x13a851, 0xf41219df3c001912, 0x72b7826b27, 0x1ca0c4725b9b702b, 0x18c5df39a5d31a, 0x7a11c97d48a4867202c,
0x276cee9624ba28b01, 0xec13f88729ea4553192, 0xc496ac04, 0x15a28ac3, 0x3bd8430919044d79903, 0x4038a2b395f44f, 0x1409892cf19623e27a56, 0x1ca1319d178361f4, 0x8b47f8d71960fa628fa068, 0xd71222fb16818471, 0xaa9563c4, 0x7215cd2ada5b6b21649d0,
0x3c3886b5d61c42, 0x72ae974a8750818657ab9, 0x2ef5d913223307, 0x9764d284fe069, 0x72914f42e950e1865b2b9, 0x9dc44a76d1f25c10980bd0, 0x1192512ed, 0x1cae9a48ae575061, 0x17784c, 0x727fd01326, 0xaa9569c6, 0x13b424c04,
0x840ff020, 0x1ca13424dc4a1203, 0x72d087e53d5bae95d3280, 0x18a9da75, 0x3f78a0c557f452, 0x684e95d32b3, 0xccaec7ccf95f1a61, 0x315378fe0e82ae, 0x27563cf79eea4f, 0x176aeca9844aa2542, 0x108890c94ea114310c3, 0x1f52c3074fa5d7286,
0x5525fefdc8a311, 0xc541e040, 0xaac181fbb10, 0xc565c0cb7ec97d370c5, 0x31560eb643bbff, 0x94ab83d0486a754f, 0x13b658d664ea0cc2c307, 0xfe1fe308, 0x1168d731c6361f1d72e7, 0xe5742de570eadd52e7, 0x32e341a545c4488406bc60, 0x7dcfa350,
0x4606c28411ac3b, 0x35c6590d0d08587e91b432, 0x2bb9ae32d169a3578, 0x1c830033922b97, 0x2c49c74728e2541f5, 0xd71968b56062f57d, 0x88d12983, 0x90d261cf, 0x3958cb055f1ca, 0x395b0b4d679b2, 0xe4b61971125649b0fd, 0x725b0cb98137ade9c3208,
0x188590e480, 0x725b0de9598b88e903389, 0xdf9a78fc, 0x18731324a481e0a6c, 0x87915b4a, 0xc81ea, 0xe51c36186c8d91d0d4, 0x10d9201497103f51b35d, 0x722e05c8d669b6f8f59a1, 0x5aabb8909259cf, 0x7284d090d56e87f4ffb3b, 0x393022f5be907,
0x12545b6c28991a9ab, 0x827174a1a3d, 0x699a69fa, 0x72604f58d56fa7fd0a5f8, 0x50cff14c, 0xb93f246453226, 0x50eff14c6e62f502409, 0x72838cb9eb17acf06ea0a, 0x725b2fa1f33f472cd51ea, 0x2863c05e94c, 0x1cf01ed8035234, 0xfa9f933691922368,
0x30a5a0034d6aa7, 0x727a57613f, 0x915249c8, 0xc298580d, 0x177618, 0x39326aed5e1bb, 0xf4aee5d86edd9ac3, 0x1ce1f2bcb19619bb, 0x1cf2f1c424f877e22, 0xe3c778cab96b1c6, 0x72af14cbb4, 0x3d2bb8cc95c38ca2d4fbd2,
0x15c38ca2d4fbd2, 0x39524af5633b8, 0x727dd062138418c719c6a, 0xafad0, 0x5dc664e899e38c9654fbd2, 0x72a5d621d02c6aa1563c8, 0x48e9191fba1, 0x307e3a43f8f31dc31, 0xe509a12878d64a21f4, 0x129480580e7956, 0xfbb0ac2e034a3a9d, 0x900ab1cf,
0x1179dd2fd, 0x1cf8c08d0f635b, 0x1f93e26d4db17c, 0x1925203a1, 0x3c6660ccbb3, 0x2b8a39453b3, 0x72b61511ce, 0x739594be5788ea39631c9, 0xecdda294, 0x458705e02a9, 0xb1d623d3, 0x5732caf1,
0x728090641e65c50436e5b, 0x3ee7e0f71ac, 0xe41c4a2c]

private def tags16 : Nat := 0x2207fe11c84e3ec064de3a084c4950202404104b268a000d200000468844201230851b1664ae601044ac29f401de99ecae9a6a01a544a8ce88d635194062169

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid16 : mixedBlock 11 (pick history16 mask16) out16 tags16 hints16 = true := by decide +kernel

private theorem good17 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history17 :=
  extendExport a 11 mask16 export16 history16 out16 tags16 hints16 (good16 a hs) valid16

private def words17 : List Nat := [
0xa46f0a9a14d, 0x4d5484b074d, 0x20cbd804c0, 0x82086494cc95610282, 0x1003ea80b04a16, 0x1029b3ab2aa55844b5456, 0x33ab2aa55844b54a16, 0x2d096c941c504, 0x15a8d50016a4, 0x40aeacc96c33333a29aa4, 0x10000000000abab325bd59992dacd5d6, 0xaeacc96c33333a29aa4,
0x4d51b85a306152d, 0x15294d30a32d, 0x3a50046102, 0x42eeaa8b51200, 0x67747729bdbd38336761, 0x2b0150016a4, 0x84aa64b6914504, 0x20b50016a4, 0xa5ad0bab2aafdd999d4e81d6, 0x3ab22956e5575f54c5f5d52d, 0x74d5485a306152d, 0x4d5485a306152d,
0x4d5484f06152d, 0xa416835f52d, 0x2e3a8e7cd61302e131d, 0x4d51b84f0352d, 0x2b0d04b6d5004, 0x19592955674a6b59506e0f, 0x19d599bb3eccceb8d65255d6, 0x425532595bdc504, 0x19d596c956e675f54c5d7d52d, 0x129412ed4, 0x4d5485a30352d, 0x4d5484f0352d,
0xc8664203f33d, 0x5c7d043a1306be0, 0xfb6f40801, 0x2b2e3e8152a96542a33d, 0x6d4934959483, 0x26e842169835d351d, 0xb8eb37f21d09817f51d, 0x4d51b84f034d, 0x26aa42785f4d, 0x5c75295a1306be0, 0x292ac6602, 0xf9c75907,
0x4d5484f034d, 0x2104102152d, 0x9aa37080152d, 0x9aa37080214d, 0x9aa3708014d, 0x4d5485aa02152d, 0x4d5485a0a152d, 0x270152d, 0x270e3d, 0x4f1ee93ba03, 0x9aa9080152d, 0x740a46b2f86133d,
0x2b0214d, 0x4d5295c6152ecc0, 0x135fe6346ffe0, 0xa9a8b3a86a083, 0x369003ff4c, 0x9aa9080214d, 0x75ca34a8d42e151ac10b, 0x2e52cea1aa8fc12ad, 0x54c79d4359483, 0xcac855fd53f2a579504d26, 0xeb9469f950afaa8c5b2ad, 0x9aa908014d,
0x2a05604, 0x26aae9b92a30376, 0x4d51b9a30614d, 0x26aae9b8a143776, 0x4d51b8f0614d, 0xaca5c6b074d, 0x4d51b92a30352d, 0x75c7901d15236, 0x6d4206ac94ee10ad, 0x20b001d26, 0x4baaaa12d42b54a16, 0x57540d51a5,
0x6ed755425a96aed5d71ff, 0x4d51b9a30352d, 0x4d51b8f0352d, 0xa404356, 0xeb8eb2971ee82a91fad, 0x5c7594b8f7544fadaad, 0x2e51ea52959483, 0x4d51b8f034d, 0xd85555641aaaaeb55753aa6, 0x872c80791740, 0xe941959055641ae82640, 0x8072c80791740,
0x200000000b085555641aaaaeb55752b2a16, 0x2924bb0aaaa8b559d6a93aa6, 0x7e6d6a9b2acd4d73f52d, 0xf9b2b33228cd7d54d, 0x7d5752957550acd47773f52d, 0x2555d5533eabacaa9f4d5efe63d, 0x401e55541aaa92a02, 0x1160214002e40, 0xea494b6d20000, 0x9554ec10bacaa9f4d45f3f4d, 0x13a800d550d, 0x15515526e9a833f52d,
0x1b93ec15b0ca5403640, 0x10f62abf9cdaa8b6aab24ff8640, 0x5fcdceda5575551cd4b373f52d, 0x10ea14001d640, 0x21ec5515554fc35595875735b4d, 0x5fcdf52a9753cd4d73f52d, 0x1915526e9a833f52d, 0x320919d20caf, 0x8001e05ec92aeaa93f320b33a92, 0x7d575a55f525463973f52d, 0x20350aea6c8002, 0x7cdf4769f525457373f52d,
0x7e75a55f519d463973f52d, 0x17d55954967e7d57d46373735b57, 0xaaea5526fa833f52d, 0xcea5526fa833f52d, 0x336b5995502e2c21, 0x1915526fa833f52d, 0x14a8d5b453f4d, 0x8128554a502ca6, 0x202abb19aa1aff9fcc0, 0x12bdc94aaeb21ff506675, 0x1f35526fa833f52d, 0x4601f755425a87d7ce3797f52b,
0x135526fa833f52d, 0x2b66e27e540ab2a6, 0x10000000027e4d0dca87e54c9b3f4d, 0x11d4e3cbc92aa285a29740, 0x8012855545f9002, 0x1f915526eb833f52d, 0x20200015640, 0x3f22aa4d1833f52d, 0xdccac8bf209597d55, 0x10404aa875002, 0x10024aa87502810, 0x322aa4d1833f52d,
0x26aa4d1833f52d, 0x20ebb2b20f1a92, 0x832a9dcaa756e554335146b2, 0xb9292800ca92, 0x832a9dcaa756e55455146b2, 0xdda9dc96755d6554550e55, 0x56354aaaa00e54dd, 0x1928f56c7f517c1, 0x124aa55550721a54dd, 0x9542aaaa0e4524661d, 0x20cab3b2a0e4524a6, 0x3e6aa4df506152d,
0x2300e76baabadf508fce3f7f50d, 0x800136d14dd5955991d566476a303, 0x4e58cb5247a9a04, 0x4678cb54847a9a04, 0x4760afad827b6a76eba2ae8aa900, 0x476d55f5b07ed4edd7455555556a9d24af, 0x15033c02d402, 0x3a0001406, 0x420000200, 0x2a0003402, 0x320000204, 0x228000086,
0x320002404, 0x248000084, 0x1000000060260002aa40, 0x3a001406, 0x32002404, 0x3a04, 0x4204, 0x2282, 0x2686, 0x4086, 0x20007b5638006084, 0x2480000084,
0x5200, 0x1d505a283, 0x32000204, 0x42000200, 0x2a003402, 0x22800086, 0x24800084, 0x190a4948521, 0x755721a6, 0x4a00, 0x6402, 0x22d862,
0x4284, 0x1484, 0x4200000200, 0x3200000204, 0x2280000086, 0x3200002404, 0x3a00001406, 0x2a00003402, 0x2680000082, 0x116597, 0x15501a35541, 0x20392d,
0x640004c84782, 0x149425500dcf0, 0x23000ba7c8582, 0xca6404c801c04, 0x54000a4a8c06, 0x10a9409485, 0x940001d2bc04, 0xc80012191c02, 0x9400a02928145, 0x3e001741a8582, 0x19dd06742c04, 0x23056283,
0x8e0002656d06, 0x10c82aba605214d52, 0x75573e05, 0x404632, 0x1002dabd2c9c04, 0xecae40000404, 0x24cb8200, 0x1080001d51600, 0x1254550616a3, 0x10384a03e4a16, 0x1d51a1462, 0x25902c02,
0x16a80182, 0x41d4ba0f05a92, 0x2f36d95aacd01, 0x1010, 0x1342a4ab, 0x2020002a500, 0xb4772d, 0xeb5406a83, 0x2a15d6ab, 0xa8d143aa0b, 0x43d4fd50200, 0x8072c80737420,
0x320002654786, 0x10252aba7ae9406, 0x4003d4fd550e00, 0x1d0004, 0xac1d2800ea02, 0x540a4a80c06, 0x940, 0xa97400c5d, 0x2f6ab, 0x2164ab, 0x26ec807, 0x9e6fab,
0xa85912d6d, 0x44cb972d6d, 0x12800d661b, 0x1528ce01, 0x2e04bd, 0x19064af, 0x10801d501600, 0x42c2a6f93206, 0xf899006a02, 0x54a4a80c06, 0x250c29502ab, 0x83211321d6ab,
0x2592c02, 0x4000754e4a8c06, 0x320002674784, 0x20000e43cc86, 0xea81d51a05, 0xaca41aa03, 0x803c8035906, 0x208322640784, 0x15902c102, 0x1340a9281604, 0x479d39a0d41, 0x4760a84ec13db53b75d17545548355,
0x3af606d5555557ed545977f2d, 0x3a0095641e900, 0x7542ab23caaeff8df666, 0x832ac9deeaf64524a6, 0x13b5b75d955caaacff8cf3666, 0x217bb213c2133a6, 0x540eacc84f0804, 0x808dc554847a9a04, 0x5e2f564de64795d54aa433a6, 0x421033ab26f323c8476a90fbfbfd, 0xeac9bcceae5577ed46a39753f2d, 0x24ceacc84795d56933a6,
0x755a159d5948f2156933a6, 0x26aa4df506152d, 0x81d9da8577436aa151e8f2ea50d, 0x8ec15f5b04f6dc2ba4e8ad00, 0x460234c0e8002, 0x8edaabeb609edb85745555596ad24af, 0x4760a8ec13d0857412d00, 0x11db5547609edb85745555596ad24af, 0x549549a306152d, 0x12ef5eed7a3004, 0x4d549a306152d, 0x27531a576e4af37d993fbb2d,
0x3b6a76e5dcaacaa65f4695f, 0x549548f06152d, 0x8554291a80526, 0x80f595baae96a70b652dbc, 0xce955753eaa70aea95bc, 0x94ce94da9cd9bfb72ad, 0x1b05565574355b343235f, 0x4ce55529fcd9bfb72ad, 0xe8534bb64, 0x400000055b5d774e349433a0f, 0x4056742a6fbaa753f5fea0f, 0x674fd4c7ab233f56bea0f,
0x25f735c852ece8641, 0x33a6331caac8c1282bea0f, 0x20000002ce98cc6aaab2bf2928bea0f, 0x64a02b4b4, 0x4d548f06152d, 0x643e68353f4d, 0x801c33a03e4a192, 0x1550955ed57c366d421, 0x21a467913216d, 0x5545548f0614d, 0x20200017420, 0x3e6faaa2c9ea817420,
0x137d54957d4d06133d, 0x1007280ea500, 0x200078700096a84, 0xa491aa2cacfaa65496a84, 0xa9490c9403684, 0xae866567d532a2aa955641592, 0x3b3332a1571fae6d5a39aff, 0x6425548f0614d, 0x1f5a7cd06a14d, 0x56cdfc1dca921420, 0x645548f0614d, 0x5c755d518106613d,
0x171e767cd0eba60, 0x2a63aaaca809837d3d, 0xe9532b214260c60, 0x742a4b3ba4d, 0x4d548f0614d, 0x17f9d550967c0b2aaa6, 0x20657490a42a0e5755a0640, 0x42c342a68172aaa6, 0x957554a5bdd56932aaa6, 0x13d7655754dcbd555554a8b2aaa1d, 0x7402ee9643c8a04, 0x2bb2abaa6fafd55556a8b2aaa1d,
0x3b2abaa6fafd55556a8b2aaa1d, 0xfaaea52a7a6a8b2a34d, 0x5cbaaa09f1a8e391, 0x15a800d550d, 0x11aaea52a7a6a8b2a34d, 0x11aaea52a7a6a9aa34d, 0x9fc351aa06f1, 0x2bb3a3f0b9280eaa8aa102, 0x400b0576741d2926abefe0f555415094a6, 0x4df40cce8aa73e5072baaa95284a6, 0x33a2cce8aa6abefeeb6d3955951da855e4ca6, 0x1537dd04ba2a954a1e5545514a16,
0x2a63d04ba2a954a1e5545514a16, 0x47a2cce8aa736bb2eb6f5555951da8cde4cab1, 0x4d56d5655542d3d59592a943aaa6, 0x13d4ab2aa3d4d904a16, 0x43ce8aa736bb2fef55559592a8cc3aaa6, 0x2ab6ab32569eee954a1d9b4d, 0x556d542569eee954a1d9b4d, 0x3ba1749dd5080d2a102, 0x1d0ba4ecaa840695094a6, 0x43c320b68baa56, 0x8fd2765542034a84baaa6, 0x400942aa4fc814a6,
0x76556554a59f2a56d7aaa6, 0x1080148545a9a04, 0x20765575674b9d4a8baaa54, 0x800ee85641ac8a1540, 0x46aa12a54f52550234d, 0x5545548b5034d, 0x98e7554259f7fa8b2aaa6, 0x47b93b0742a5aad98ed54590804, 0x2000000000064278b481, 0x8127366f2aa555d93d7fa8baaa6, 0x98f33c002e40, 0x1b9d52aa45a89b4d,
0x8f33c002d540, 0x8d02bb27eaa4fc80326, 0x47810c9bcaa9200d540, 0x8d02f727eaa4fc80323b, 0x1bb1de745086641eecb6d7aaf1, 0xdd9b2762ae86641eecb6d7aaf1, 0x1bb1de74508645a8565a0540, 0x19d52aa45a89b4d, 0x4b32aaa2cf835540, 0x95dde4120854d, 0xcd9bea813d5167dea34d, 0x8cdf54ad3d267dea34d,
0x8f72760ece96ab663b55165655aaa02, 0x433a0175525, 0x1355b37d5b2565555642aa0540, 0x33aa5548b5034d, 0xcd9be99d2a7a107de752d, 0x13f800352d, 0x33a9548b5034d, 0x766667676640f87e7b, 0x56400723b, 0x645548b5034d, 0x645548f034d, 0x3e15992d5740c630ad,
0x942aa148d4a3c6a6, 0x155592d5740c61ad, 0x46e32a46bad502a3d, 0x4001bb6d29aba89595297aa0aecb26, 0x36d29ad829595297aa0a9d6aaa6, 0x23a854cbf08547a395d54aa8ecb26, 0x26aa45a85f4d, 0x5ce023042ba4f, 0x177594aa85ad82a4f, 0xdbdc9555640d4bd6af, 0x667400e72d, 0x66dc6550a8cd502e2d,
0x6caa51a5495034d, 0x36e32a946a4a817d4d, 0x7ee401354ad1, 0x3a02a0c9542b20d65412644, 0x819926664a1b400b26, 0x55e5c77659f9556a8173b4d, 0x4b005aa0f686, 0x75a2b536d0006, 0x7f42eac8e9000aa4, 0xacccc8467d8cd56f47959505bb3aa4, 0x546812954a03ca6, 0x101bf755bd97aaacaaaa553b3ab1,
0x472a1d516aad1a6, 0x14ecaaec8b5034d, 0x292aaec8b5034d, 0x52550c8b5034d, 0x525548b5034d, 0x2f605ec179097424206, 0x124217b2b5ecba07c806, 0xbd817b000e086, 0x36f6e7528d6415025d, 0x9e4dd200eae2d, 0x6dc27528d49502e2d, 0x4d548b5034d,
0x12809b63d, 0x1537d31957d4f30321d, 0x2b3a5548f034d, 0x54a5548f034d, 0x54016e66, 0x4ad28cf0760d, 0x3a5006102, 0xc84008476, 0x5ee42a5380526, 0x525548f034d, 0x20227cc2baeb3a391cbb98df26, 0xb54f0001d50200,
0x3322640cb9ed40ea95a00, 0x89976fc9647ae82424, 0xb8b72e54323d74a193424, 0x20227cc2baeb3aeb2aa0b98d2f26, 0x54c2750a8d4b3025d, 0x549548f034d, 0x75db72b227de9969c, 0x42eeaa85a30804, 0x74a150d1bcf4, 0x3ae1aa854679816fd, 0x9faa042d402, 0x65642afeb3abf2a3982bb26,
0x4000000d597bb9752a8d547302e66, 0x74054653a98c6f0aad, 0x20000003daebba77d4953a0f, 0x20000006acbddcba9546a598173b4d, 0x65642afeb2b2bf2be9302e66, 0xacbddfacaca9d435302e66, 0x20000000027d202c8d22aaad, 0x1597bbf52a8d5435302e66, 0x8000000000035d326, 0x4d50c8f034d, 0x4d548f034d, 0x80000000006fb8e91ae8c299f5f4d,
0x1b5319542afab2ad02aaa1d, 0x6dc6552beacab5d23555b4d, 0x40000000003f5c068f594b, 0xebbaec2aa72aaaa0b985aa3d, 0x26aa4589f4d, 0x82954ee7d76b216f95ca6, 0x42fddd6b5b90b7c2afb21d, 0x8000000030bf71cab7216f8546e2d, 0x276b2aabad0076d1, 0x2000000003f5c6550a8e5410ae7, 0x19167645dd06647550804, 0x32ef2cbbf5e42ffa2cac8406,
0x6459d977ecbf84d74595555d5d8a3529c, 0x64b26ec8765283caa4a104, 0x6645d991765fce065774a114a0, 0x75edc365b5555095cf9b4d, 0xb82ea5b955095cf7d4d, 0x4d548b074d, 0x8c6ba15aaacbd54d3f2ad, 0x98dfd7657ca383a6a6, 0xeccea465b69ea1d, 0x171d42a3551d541d35b4d, 0x9d46a83f0a14d, 0xea565b271a47fd2ad,
0x1399c99b591a543f3b4d, 0x1bdd9287d8290dfab, 0xa54990942a58434254, 0x65564a150e42baa24254, 0x44c94a950a162b424, 0x6f4a6f2a9b955548c7b53b4d, 0x4d50aa8017b4d, 0x1000000007855508ceb3a0200ed]

private def out17 := words17.map unpack

private def export17 : Nat := 0xc05219005004800f1000085402126301508000028000017c6800800000275ffffffffffffffffffffffffffc00807500404015c8048b01d81382c1420008c095

private def history18 := pick out17 export17 ++ history17

private def mask17 : Nat := 0x2400200004002401240020000000000024002000000020000000000000000410000024000400040000000000200f704097330013105200c2a800861203200eb8000000005000e9610000008000008800a02197c900e3600010058c00008006202fd780940004b1530080ac8026c63fd400080401504f5a93cc21410697676940000004000000060000080600f404250108cfa8b3de8460184946fc58b50947f979000680200c0a00000c00404ff23f000a00c6602986031f0000422a6d861800000422e65861871d11108009106409d1b13b596184001d1b109896186040c80200000000005fc01ae510010005fc01ae1500100000026888020010a0ed1c2430400000691820714800059f2b8f8eb4510000039a870034de70ccf5e16ba0c0fd738700940088850e00043004200000c4020020584004002000f03cc24cb8020040841480116e5346eb00000000000000000220001011010000000001110408390810000000000006400a4010c0400401440338200002200000011400080a01000840080100000514102a7c4000102b1ec9c4d20c304046a508000405a8a4200028a138cf0000880008040c09482008400000000000000047e2802020000498800200054cc05b0040008c20426e3400030007002440000082104c0064415c60480000000000010180018000efdd081ba24212016620809400404432b022806070c02ff3e467e65080084004808295aa1660820000000000000000000000000000c288f28000000000000000200100030000000000400080000000000001000000020000000000000407c10028000820000040000000000000800d0400000010c00000000040050000200001000001ffe020bf6000c810000c008888

private def hints17 : List Nat := [
0x15af27687a502b2b, 0x710e3001, 0x3e735ab34cd368, 0x569ad330dc, 0x41b8385f12c876, 0xda1b5a94, 0x720bb3e6, 0x7c4f7b42, 0x1591f57a6c9b2280, 0x101e0f97a, 0x41e59edb1b4a94, 0x101e1417c,
0x20c42384862a16808, 0xb3167369, 0x1a4c29, 0x744ebafc, 0x20c4328727e4f9328, 0x76e0cafa, 0x84105b48, 0xd119d023, 0x7e4f9328, 0x81d02b2c, 0x15bb45f47d822af0, 0x567a0fbaf0,
0x710e3005, 0xf5ded219, 0x567f4f4af2, 0x56710e3140014024ef3fd, 0x29c5540b310800ef18d, 0x1fe3d567448c5ba0b, 0xb31cc396648c9a18, 0x104542000b4f5607a0d, 0x1a2456, 0x2b3f4788fdb1c, 0x3ff67676508192, 0x2f168875d0b993,
0x2039c833466cbe1a2, 0x41b8d0d9db52c9, 0x913c8, 0x46a3a91a4d8a17, 0xb016429d8cc0b, 0x7d674d121ea17, 0x2b500a112e366, 0xe0c332c528c9b51d18b, 0x2b5369b94bb7a, 0x56209cbe026364b195eb88, 0x17e9873b288910807, 0xad4da9827a640c8ac5,
0x72539872, 0x1c4392e0, 0xc2d89a13, 0x9b93687a, 0xbd1e29ea, 0x5b0b456bb91, 0x3fe22c88006bcd, 0x56500e320b1df034dc047, 0x21445259, 0xd093d3203f0d5a38, 0x4b872a4325b, 0xc50a420f43727c63ca1,
0x640d72c9, 0x4a44be68d649ab, 0x2b3c42a88713a, 0x96527b62, 0x567d0f118d9512a4779f8, 0x2ee57d8024c, 0x774ad, 0xad420ee4b2d6db2a27, 0x56778f10d842e44e4d149, 0x56a6cd5ac94781b83ba2f, 0x13486c0a27a2180e1c5242, 0x159b3,
0x15a9f, 0x15a97, 0x15a9d, 0x15a9b, 0x15a8b, 0x15a9e, 0x15a89, 0x159b7, 0x15a88, 0x15a87, 0x159fa, 0x159fb,
0x159e2, 0x159e8, 0x159e9, 0x159b5, 0x15aa3, 0x159f7, 0x159b4, 0x15a84, 0x15a80, 0x15a86, 0x15a78, 0x15a76,
0x159a0, 0x1588e, 0x159f6, 0x159fd, 0x15879, 0x159e6, 0x159e4, 0x15aa8, 0x15aaa, 0x15aa4, 0x15aad, 0x15aae,
0x15aac, 0x15aa1, 0x15985, 0x1596d, 0x15980, 0x15970, 0x1596f, 0x15982, 0x1596b, 0x15983, 0x1596c, 0x1596e,
0x15971, 0x15972, 0x15981, 0x15974, 0x15953, 0x15975, 0x15965, 0x15963, 0x15954, 0x15952, 0x15968, 0x15887,
0x15962, 0x15903, 0x15933, 0x15909, 0x1587e, 0x1587f, 0x1593a, 0x15944, 0x15959, 0x15930, 0x1592c, 0x15904,
0x1595e, 0x1594a, 0x15907, 0x15906, 0x1594b, 0x1595c, 0x15905, 0x1595b, 0x1593c, 0x1592a, 0x15908, 0x15940,
0x1590d, 0x15882, 0x15949, 0x158c0, 0x15888, 0x158bd, 0x158be, 0x1591c, 0x1591b, 0x158b6, 0x15889, 0x158dc,
0x158f7, 0x158eb, 0x158e6, 0x15919, 0x158bf, 0x158bb, 0x158bc, 0x158e2, 0x158b9, 0x15915, 0x15921, 0x158ea,
0x158f2, 0x1588c, 0x158e7, 0x158ca, 0xdb9b828c, 0x2594ba47dae2b2, 0x47dadab2, 0x1f3cb5, 0x14c29897c1354c8459bc, 0xb696916a, 0x14ed3d28d070fbd1d8d7, 0xc3d0a420861a58dd,
0x1871a8504a1143, 0x388649dc8d6, 0xcf9a0a14437001ff4d5, 0x1980ac, 0x1316621c6a20be87c202, 0x26b4cc62487cc0, 0x2fb802809123ff, 0x12e1ca4aa99d3706b, 0x97aa61461a5, 0x99b3466814c, 0x63dad275, 0x3141eeaa2082b0c3418212,
0x7ff095ec1dd3a67e2a5af5, 0x2a5af3, 0x14a164aca3564d936b7c, 0x24049a6b4de3f034a6c, 0x14a1bb2c3, 0x62680850f53c5, 0xc2d89a14, 0x11020e7b24ec8c212, 0x266c1b99cd952cd32, 0x628edd84426c2c31217, 0x5287cea3d41be5, 0xb0c9ad4d3e67ca9653e362,
0x9514184e, 0x12f536587, 0x1a127a3f0d5a6b, 0x14a0d5ac9, 0x15c6c626c, 0xea1f4ad876612d75, 0xc0cb8298ab, 0x96d36869, 0x136595, 0xfc93e9a506067, 0x26cb2e19c63a0c, 0xd48c793e7292d597,
0x221428d01844fe, 0x5219b8b0, 0x8490e30b, 0x7b40b8f2bfd67075058303, 0x5dcea301, 0xad71c8c51c43bf6b227bb6, 0x671871200a81cd93, 0xa1482cb08ef660290f62e9, 0xc31849d7, 0x18c2642c105b39, 0x3b9f325d97ae04d52c1, 0x3f17e4b5938b92,
0x12f65f36d, 0x1c839add, 0x1c72f6e6dfcae0, 0x228d1259, 0x55eac0be3576ac8c2669af, 0x6ca7169898, 0x101c1ba3570cad11538f, 0x9dd45386, 0x2144476e4c91dd, 0x71227bb6, 0x5dcea1b1, 0xf9425,
0x5832e, 0x14285c545, 0x58cb2a5dbaa, 0x15b2b745ad9881256, 0xc38dd, 0x676785988ac, 0x130e67b53, 0x4215319297e, 0x3c34605408407ebd1761f3, 0xa1432d015f0, 0x2fd32054083, 0x98b31a8519c66305856311,
0x31844cec304, 0x2b9058e1dceaca, 0xa1a7110c8e47a22410c124, 0xa1a5dea9124666c1c48214, 0x7f8f546b100, 0x26a0fdaa42ea878d6, 0xd7a525641a9ef26a, 0x6d8a453438b, 0xa14d55aea1013cc289f36a]

private def tags17 : Nat := 0x965821041c45829d12e15dc4815a230754afc804c4cc1165691042508e27fffffffffffffffffffffffffffd555a7500d04885cae49f8119f382c15a908ec1dd

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid17 : mixedBlock 11 (pick history17 mask17) out17 tags17 hints17 = true := by decide +kernel

private theorem good18 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history18 :=
  extendExport a 11 mask17 export17 history17 out17 tags17 hints17 (good17 a hs) valid17

private def words18 : List Nat := [
0x9aa15500214d, 0x168a02a19001c320, 0x20202a19001c320, 0x2e0ba8546aa13a9e34d, 0xfb8e552ce03, 0x2a12a54e59dae0ad, 0xabb4004b4, 0x4d5c3ab3aa7d93a853b49c, 0x424caac94a0ea0b254, 0x5a4caac942a0ea0b250c, 0x82caac942a0ea0b250c, 0x65564a150e42b2a0b250c,
0x12c8a591400726, 0x5cfaa551aacc9d4f73b4d, 0xb9f54aa35509d4f73b4d, 0x9aa1550014d, 0x40fdf83014d, 0x292841fe616, 0x9aa900214d, 0x9aa90014d, 0x136565564a1833f4d, 0x11e564fef50676, 0x17056a0803, 0x1531caa082602,
0x4a92aaf810612ad, 0x20000000381fd554dc1f5c6abe70adfdd, 0x36aaee92a94ecdd4ef2e1b75b4d, 0x372ee92a94ecdd4ef2e1b75b4d, 0x953b2bb27618335b71d, 0x209416a02, 0x25495547837b4d, 0x1015041a5, 0x2777e85d07b52d, 0xb8c00f5f2f, 0x19d49554785f4d, 0x2549554785f4d,
0x3e50a4af5096, 0x4a92aa8f034d, 0x254964785f4d, 0x1d095da02, 0x9641e9685, 0x171e5642557acf6, 0xa52b0d6, 0x54c584aa950c96, 0xc8408476, 0x17f49433aad3096, 0x171f642f2eaf096, 0x25974ea4321ee611d,
0x4a92c8f034d, 0x254b4785f4d, 0x17f48dcee1a87d4d, 0x4be933b65a602, 0x1585de1952ee2d, 0x24800024a500000068640d, 0x16a82182, 0x1256c06, 0x17f4985ce6817d4d, 0x252800024a50000003640d, 0x80000080007f7f49d932d302e31d, 0x1d7f49db8aed302e7,
0x400000400000a992432f6, 0x4a968f034d, 0x1f1af65574f0e14d, 0x3fea7ac81a14d, 0x6c67ac80a92f, 0x25292d2536f1, 0x40f4940b24a92, 0x40008475906a900, 0x100021b2943e4a6, 0x1007eba61b2aaace9aa554aab2e92f, 0x7d74d776aba766b7eaa555974bff, 0x8000006199591a6545552aa84,
0xf84d776aba766b7eaa555974bff, 0x3e695556ad50614d, 0x7cd2aab430614d, 0x7cd2aa8b50614d, 0xfab92a00d40, 0x15294aa100d40, 0x137094b76698cb2e352ab, 0x40001c0599d92f45552aa84, 0x7cd2aa8b5034d, 0x7cd2c8b5034d, 0x1d1acc6ba6f55f0616b, 0x152bbd26a8d2abff,
0x575545d9559046a0c21, 0x2a577a5554151a92f, 0xe8d663559046a0c21, 0x4d2aa8b50614d, 0x200001eb9c0b0c804, 0x8000d54e50aa80ca6, 0x26ecaa9c55034d, 0x4d2aa9c55034d, 0x74086741e83540, 0x20007805d59d92f4954a9540, 0x40386741e92a0540, 0x159559d0e9dddcc1502ab61,
0x200200025540, 0x2f3cb5394aa3685432aaa6, 0x23a529950a0a968605540, 0x40074a1d4e4a8da500, 0x89554eaa8574d4e6a3b759b4a9432aaa6, 0x8994eaa8574d4e6a3bb9394a9432aaa6, 0x1480eaa8574d66af2aaf7272952865540, 0x11e0204003d40, 0x4387aaa15d353982ea352a95aaa6, 0x1d68006eeaa6da02, 0x42c5693bab2f3e6afaaf66f6a552b540, 0x53a594853a6b3e6afaaeea6f6a552b540,
0x10000000180ab3aba7be772aaf66e7295287540, 0x400a133e6afaaf66f6952a5540, 0xf9cf595b35795577537b4a9432aaa6, 0x400a133e6afaaf66f6a552b540, 0x1000000018133aba7be772aaf66e7295287540, 0x4074a01d4e4a8da500, 0x15d69555c2aac94d, 0x8100acae9400726, 0x159559b19d8d4b67502ab61, 0x20039df53202d0ceacbc128a10540, 0x6742e9a14219bdd6e83540, 0x119f47232b,
0x676df40e7cceacdecab764150c95540, 0x3a28367c8b215d7aa54a13b26, 0x6e5ba0899155665565ea95d99684baaa6, 0x6e76dc02571c137bd956e92a02, 0x4677d00555995537bd954aecca553b2aaa6, 0x2bad2aab855034d, 0x81e33e55733e6afaaf66f6952b540, 0x1d19fa1b559f3b95577537b4a943aaa54, 0x40f010d6557cd5f55f5ed2a0540, 0x801ab3ab6b2be772aaf66e1aacea3d, 0xecc8a50000e102, 0x6766740e7ca8b54a9450b5540,
0x32a129679a0f6552bb213b26, 0x2a12526952001f26, 0xa5492aab855034d, 0x11e04070f9abeab8ed2a0540, 0x4352406add000, 0x32b32632a533aa38a1dd4aec804, 0x5492aab855034d, 0x15937992964d5cf18634d, 0x81e0f6137d09a8dd75cc15685540, 0x8700096aa40, 0x2700933edd000, 0x201590ecfb741b26,
0x1d30a9cc6aeb66e60a8baab61, 0x4d2aab855034d, 0x4d2aa8b5034d, 0x4d2c8b5034d, 0x170cc95d279ab2952d, 0x3e6eccb89034d, 0x26eccb89034d, 0x8f3a0f4d684, 0x36549469d000, 0x100000c59284b2314d684, 0x4d2cb89034d, 0x4d2c8f034d,
0x33a0958f3333337b2ba1d994a8b2aaa6, 0xbc709e1d000, 0x8000001f4161e19990f43a168b2aaa6, 0x92000007cac80033333372b2ba1d994a8b2aaa6, 0x1240000051800599b7399595dd5d994a8b2aaa6, 0x2000000004d3e5543aeea9402aaa6, 0x2000001b72a02cf9553e9577576402aaa6, 0x1000000db950f3cd1f4aba1d000, 0x1b06954738ebbb2a95d000, 0x1d010b2a02000e40, 0x1000000d1801b2ab3fb2b2bbabb2132aaa6, 0xdac040074aadd000,
0x1b950f3d43f4aadd000, 0x292817554d0a961692a02, 0xe940171401aa02, 0xdcac8148109ec2b6b250b64153640, 0x4d6b89034d, 0x4d68f034d, 0xbfb8fb2f7055549d6ab, 0x49d00a5479f71d, 0x66de5fb361570554d3f71d, 0x23502d4281, 0x41ded470e56, 0x6cd2c8013f4d,
0x336f2fd97bb564d5f51d, 0x1080ccdabea55a09afad, 0xd9a5900214d, 0x4d2c8013f4d, 0x40666d5f42aabfe09afad, 0x9a5900214d, 0x3332514975f4d, 0x10c837076, 0x11333376283e34d, 0x9a590014d, 0x9ad0014d, 0x467b015b453f4d,
0x154caaaae8eb2484aab2990, 0x20d4155552d5554142b294, 0x2a995555dd1aaaaaafe6642ae6990, 0xaa65555774eaaaa2ac9660bd, 0xc8499d52b, 0x1d4e85d40a833f90d, 0x1dbd4e8eb0eae1531ab, 0x1d4e85c2a833f4d, 0x6ca06a7013f2ad, 0x152a94295f99187b3f4d, 0x22e85c2a833f4d, 0x7665c2a833f4d,
0xa42aa0a80983d54ab, 0x2087faa32986d6ab, 0x1b4a65546983d54ab, 0x23518424e181, 0x7665c4833f4d, 0x4908e3a9aa7ea50ab, 0x1919767f545506a2d, 0xa9c6bb2babeaaa398bea2ab, 0x3236a80e98653aec, 0x155d3d4684d52, 0x54e35d52daea86a1afefad9c, 0x9eaa3f404d52,
0x1255423aa804d52, 0x233aa9d8eaaaaaa02a90aec, 0xfc8d4fdeab2aa1982a90aec, 0x54555595950deaac895f0c9aec, 0x9eaa03f4d52, 0x43eccb890614d, 0x1791aa83eaaab21f30ca0f, 0x1916a0261830, 0x646670a9a530cc723, 0x6de464faaaac87cc337d6eb, 0x5a95ddfb9991d56655a30980, 0xdbc8c9f555590f9866fa4b,
0x43df54d8730d212b, 0x1b79194bfab21f30ca4b, 0x1003d6aaac96aba1174e0f, 0x1792bec86d5693585, 0xae815d2ec3, 0x2ab323aacc8082, 0x1297eca5d0b5421cacaa8402, 0x1b79194bfab21f30e2ab, 0x179194bfab21f306a2ab, 0x1901d6181, 0x45a807ee655475599f3f054c655, 0x179194bfab21f30ca3c,
0x2007ad55592d574204e0ad, 0x259284b2551d60f046c, 0x25c9403480010c, 0x85a50b4bed0006, 0xeccb890614d, 0x1b18b7ea79187b3f4d, 0x25914c04, 0x462d8dc20b3f4d, 0x22d8dc20b3f4d, 0x22d8dc4833f4d, 0xc8cb76005, 0x12cb890614d,
0x16a7765547833f4d, 0x3e1080ce181, 0x1176647833f4d, 0x5a29647833f4d, 0x229647833f4d, 0xae815d2c56, 0x9647833f4d, 0x490566656d2d5421, 0x864f50a969541, 0x2be74cac8e4e1504aa36, 0x12c8f0614d, 0xe8755541a95be7d5f4d,
0x4175eced4df5e15953bf86a3d, 0x20aeef7ab3af5595953b815f4d, 0x26b097665c485f4d, 0x2d097665c485f4d, 0x2d17665c485f4d, 0x12d81a06be1, 0xa9806952d, 0x22965c485f4d, 0x4175aaab23aaaea9f52faa70d, 0x10000000069318d4c840fc081, 0x6479dfddb3b96a3d, 0x965c485f4d,
0x2b097664785f4d, 0x492a92551ca0000, 0x11d46a8b590a87a5003, 0x20328629acddbc9566654f550655410, 0x248020a9acddbb566654e45550655410, 0x47860a9acddbb566654e45550655410, 0x860a9acddbb566654e45550655410, 0x1000d4016ad50, 0x214052a1550eab2d535412, 0x410546a8f90fa5003, 0x2f7aecaae9e755573b76721b32d2, 0x23097664e485f4d,
0x3a114dd6556455f1e3, 0x1097664785f4d, 0x117664785f4d, 0x22964785f4d, 0xeb55564b55593cfaa3d, 0x20000001a3cc635321257e0495, 0x17b4047c8086, 0x5404ec63b0cc94e1906a0540, 0x404a555390b9c961935950553baaa6, 0x964785f4d, 0x4ced55b5d99015955968b3a6, 0x10148567418a04,
0x82aecc80aaaaaaab4fa655cab, 0x47965c71965552d, 0x47965c7196554d, 0x47965c718f54d, 0x432386b2aabfeaedf77b2d, 0x20ba95508ea9f03ee55, 0x10c8e5fd584c3f777ab, 0x1000000000030c8e5fd58c3f77b2d, 0x13cec6b2b, 0x5e1bc095d2ef532afa3aab, 0xbc378006a315ce15, 0x36054ec0c9a96765c759d56ca46c,
0x3e55484aa9f480d046c, 0x1b0a7624d4aab672e3aaaacab415db0bec, 0x23c355a5d51af480, 0x11e6066a555b3f1d555655a3f5735db3c, 0x1011542694b5002, 0x173f96e865a05421aaa805a4, 0x47965c7196952d, 0x47965c719694d, 0x10c8e5fd58c3f753f0ab, 0x8f2cb8e3034d, 0xbcacba1b58c39537d2ad, 0x8f2c9a3034d,
0x116a042d4082, 0x8f2c8f034d, 0x138d4ec0efd4fbee55, 0x2a71ae860dfa8672ae2d, 0x1538d75234dfa867ae2d, 0x554016e0f, 0x7e4e28c318bae2d, 0x921949ba599531eecad, 0x80000080005970355f78c33d7d4d, 0x2b3e3ace8cf21685, 0x2b3baaa150d52a242ee71, 0xa9be9cd854799555127ed,
0xace98c2aaab3fbbe3042e2d, 0xacf8c2aaab3fbbe3042e2d, 0x567c615d9fddf18217d4d, 0x12c9a3034d, 0x12c8f034d, 0x4568f034d, 0x24800024900004c80681, 0x168f034d, 0x3a0cc836aab21823f2ad, 0x105d0556742b6af281d51bd, 0x47b4d0a3f4d, 0x8f68023f4d,
0x84846b2821d52ad, 0x1f9003084150ad, 0x7c5846b2823f2ad, 0x490a5693823f4d, 0x12c8023f4d, 0x1055641b5559f31825d2ad, 0x3bba15991d55565753fa6a7ad, 0x2000000000550152a2aab, 0x41655aa1d51af480, 0x8f2c9a14212ad, 0x1dd31cca7d65656d4209ebaaeeaab, 0xb8b7007accaa82fbe70eaab,
0x207ba59906e55557c209ebbbcead, 0x42eee85674007, 0x43ddda0cdaaacfa8413d7d2ad, 0x9c92c9a1412ad, 0x8f2c9a1412ad, 0x11e5900412ad, 0x82ef8e655ea5841f7d550d, 0x11e5900414d, 0x1242199b959413f5d2ad, 0x12c9a1412ad, 0x25900412ad, 0x13c154a150872a6cbcd46,
0x49082dd42caaaed, 0x2525a6907f7d1bd, 0x25900414d, 0x420d54225546eafe14d, 0x4d1a864d50cf4d, 0x4d1a864d1cf4d, 0x6c9fb2403d406, 0x201e1beaa4b70f4234d, 0x11e590012ad, 0x25900212ad, 0x159f1855577f756d647f3d1acd, 0x850559d0abdaa96da343a71,
0x25902012ad, 0x2590012ad, 0x2590014d, 0x2d0014d, 0x47964dd15412f, 0x84ccfaaf45537fb9e, 0x4a13541d8a9d2f, 0x964dd15412f, 0x2591e1821, 0x5c71af0caa5, 0x135423404a0f, 0x2d1e1821,
0x425900412f, 0x1901ec181, 0x108e2d5a726e, 0x1d2c9a60c12f, 0x6764dd2412f, 0x17096e10484759955782726e, 0x207ba63991d655556d5ecba7a329bb, 0x1d2c9a1412f, 0xb5d32ab60b85325d2f, 0x3a5900412f, 0x25900412f, 0x846755d2d65540cc0ae,
0x4b200821, 0x5a00821, 0x2d99f55ac8aef29e, 0x425903e061, 0x816a725642a9e, 0x5eaf7a803c506, 0x255484aa95b0e0f046c, 0x12c9d7e061, 0x567c699d6ddacac955ce15, 0x1f1e755a55907e, 0x2b2099e7556d5eed654177cfe, 0x25903e061,
0x270ceace7044e, 0x54758283a04216ca44e, 0x1572c8a639d9b52cec8004, 0x19550ca654b3b36a592921000, 0x4ecb293b2cbd4b3b24caaca84082, 0x25939c6061, 0x259392061, 0x42591e061, 0x2591e061, 0x80b7c3f3d421, 0xda82e2aee, 0x12a542d1e061,
0x7cd6df82121, 0x12a4ad1e061, 0x134ad1e061, 0x4ad1e061, 0xac27d029504f4, 0x810eb656d000, 0x2000f2c34c96d2000, 0x2d1e061, 0x12a4ad12121, 0x4e956844cbc33e, 0xa4ad12121, 0x2a12cbdca121,
0xa8952aaf8d4a121, 0xab422555aef70e, 0x5425912121, 0x4a5914a121, 0x56ebbaa0ae84b6bb2a0000, 0xd81d51499fd950c8004, 0x472964e1e8d95, 0xaec8cc6f5d55955595d456, 0x520ab3baaa150daa242ee4, 0x8e52c819d1a1, 0xda5a76904d476ef2e3aaacaa9c5752ffe, 0x36969da41356ecbca6d56554f2d74bcfe,
0x11ca59032121, 0x4a59032121, 0x4a5912121, 0x4ad12121, 0x2782aa82a105d564690de1, 0x19b5a85a7fd28d95, 0xcab55775eaf79542e, 0x15024ba96eb, 0x336b50b4fe08d95, 0x6e46a950a91c50e, 0x13542555141a1, 0x11ad42d0012f,
0x26a84aaa0021, 0x26a84b20021, 0x8da36f9c6161, 0x40cd5de556daa3559595b57b50cbafececb, 0x81bbeddb5666e5657ddd542aae35992b, 0x81bbeddb5666e5657ddd4aaae35992b, 0x103d6a853eaaab2bb3659755ce9e, 0x1494a5900195, 0x134a5900195, 0x2694b20021, 0xa4bef70e, 0x8000000001ae3aa85b2155cea12b,
0x2695a0021, 0x105ec0852ddb4, 0x95a0021, 0x1016f80395, 0x4ad2941ed4, 0x202d00195, 0x1d77080617d7575df54, 0x405a0021, 0x16890995, 0xafa9eb5801, 0x2d00195, 0x43e57bf18297b4ddf,
0x2077a5379551e8475ebaaefadf, 0x2d12121, 0x47494006950c, 0x6520c81c04, 0x1685c368a17d75753bf54, 0x5a0021, 0x10966a02, 0xaf8f35ac0, 0x1184b7d240, 0x23096e140, 0x26852090ee80173a92, 0x9a14824b3b213c14c8b32a92,
0x4a929566855b95, 0x9525283855b95, 0x952528385f95, 0x1096e140, 0x4ef5901313e1, 0x20005bc359997a96741aaa54, 0x100d00040b281a09419355dd2ce825540, 0x4000000fb20680ecc9aacaca9676402aaa54]

private def out18 := words18.map unpack

private def export18 : Nat := 0x9ccf82104000000000100000008024000000000800400200001008100000000224402300002080021c028df503802304108000014300b09d80c01d92a0400040

private def history19 := pick out18 export18 ++ history18

private def mask18 : Nat := 0x4800480008020802480240004000000040000000000048000802000000000820000048020800080008000000401ee89500370008017001d6100008176c601d70100000006101d2c0000003080014304002120f5001d7c91508034d2012e03dc058e1590e8c2c400c211095ef1efedfaa00110000381b2977f80852342e3500080880180000000c0000300c01da184a92953ebd7efd2ac03e9fccd6292258afe8fc000d20001a1fc6001c6ada83effe001030dcc50430d70e02088c14df0d70802808c14db0531f001610002c10011861310812c020018617138138024189c0000820000101bd81908e30023019d8190de200210001244006c10000a1976052814400d13e6c81212326cf3efb7f3e69ea000497b53e08e28c31f9ab004541c0fee30e1d28011002980108400804090008060442900040000083b0f1a41930800088102908265cc2ccd700408000000000020050000100000000c88403b609107234000000100000145000040000004400080448c1110c000180282000000040002080020c00001008005c001000209e9c80000404408008881000000840440400810308000000000000200000004042800100000000001084c400042080880400042028858006400205dc220041000000004000420000012020800048000100000000000000024000070088ffea54bf54c46c060440004b0030468d0005b5e1745a5d0703b6d4a13115a32d01a72b5e7cc10420400000006000000000000090000133ea020000020002010040060404000000200000000000000000001f400a40082100000400000300081aa00094401182802000000000018006fc011000000000000000001e0000000a010800208867f1fe62a6129f5c1a115003bfeffed3717c89dadf62579806005bfb7bdfdfdd0dffbf1ca

private def hints18 : List Nat := [
0x4d288cbf188cd8, 0x285b0f9b0bf97e431, 0x2bc57d30261284, 0x9d33013318d4405be8090b, 0x4a0bc5cc1599c, 0xa2408d1eaf25f532a64b12, 0xa26bfc92b1261b1011b821, 0x560a5514, 0x132665312, 0x9d01294513392648814c9c, 0x549fa, 0x941305b7c09a539ca2,
0xa794d416, 0x4c082ca09514c2, 0x4e0993fbf3, 0x4349492abb1, 0x15caa598af18902aa, 0x750c5aaa, 0xa0939a47, 0x578af952c06, 0x4a09dea977, 0x10a95e2a500283a9a, 0xbbbd2, 0x3b545d33,
0x2c65bcb21742cce65cf029, 0x810af3d8, 0x660d014bd9, 0xb953f, 0xb196fa6ce7a7d16c, 0x94ad152a01836f20902aa, 0x252b656f06de5aaa, 0x12b0dc0b3, 0xc4d8505a, 0x700d11a2c20, 0x37905484d0931c, 0x568ad5008e7,
0x2011ce98c599b8, 0x4d3a9f513c1742349a069, 0x3006113cd519223f, 0x962f2d3499a, 0x10c252962f2c4719a, 0x6aad467b9d32f711e242dd, 0x1d0848edb1c, 0x3ed13354, 0x61acccb5911c4, 0x1f6783cd19368, 0x12b0f5, 0x4ac0dd8eb1e8f31a60eaf0,
0x3b6d29a346e, 0x9598e930, 0x10760e34a, 0x6b95dcedb1c63e84a36379, 0x3b6d29a3485, 0x6ae20b12, 0x79b686e321497378, 0x4c6501c9a74, 0x6e4dc43f4d38fed74d523f, 0x122e44338, 0x49a3a2ff, 0x6d0dc9b8c5c,
0x95c30958, 0xda1b8c3d, 0xb310fa1fb12, 0x4f05d18e268531ff977, 0x306448990eb54, 0xd51abc25, 0x9ee27a6536c, 0xd51ab23f, 0x6e4371b035d8e8dfd780da, 0xd71aa1dc456352352e9, 0x138d18315, 0xdfd780da,
0x2d8c746bad51ae592, 0x601ae6d6dd59e486, 0xcb561c6e, 0x1291789112ca2d28bb3, 0x26c4d2ea1e2a65, 0xaf14f3f9, 0x262529d22b943012, 0x4a09df6177, 0x1312aa9b326fd077a44, 0xd0182926797a189, 0x12b81805e614ceb55, 0x2e54a2b96524cf32b,
0xe59d3835, 0x903c393a1153d1d7, 0x13696aafd56dd6, 0x16edf8a7b, 0x9e691f89762e04110cd07, 0xb8d031d28a5a7246, 0x8a5a7246, 0x7a0e61cf, 0x8a590246, 0xfd1fb243274a1a7a, 0xa0eaa0824c22eca0939b95, 0xaf4254c2808aa13c044,
0x128e5026e, 0xe81cc39a73e6634d, 0x15ea9f09450dfa278, 0x81253df0, 0x490373423f937e6e384, 0x3f8c65bd477, 0x13666e384, 0x9815bef, 0x4a57a6051c294, 0x2e4136bfd8110c603, 0x29b252a953dbf9, 0x134df2,
0x141a2ea620cceeca3, 0x15eaa757f01a5cabc, 0xee5da28d, 0x3f6864cacafa33, 0x137a70b86, 0x3847053920fb8b, 0x628c2185a3a, 0x13920fb8b, 0x139f0db3a, 0xd981023c, 0x470524cf82d, 0x10cbf61a234985c32,
0x9d49db93, 0x71ccdd9363ec16d0599c5b, 0xa05a0b3339cced96465, 0x3423f938a6e387, 0x988338e4b39, 0x4b0e7b6d, 0x114874, 0x8f910261, 0xf9662cc25160cd5e4c6, 0x65a57931263033, 0x1632de5d0b34aa, 0x562a7ca1bf1052e69cea76,
0xecc638ec, 0x128644, 0x4628e14a41929267e15ad5, 0x39d74c5153eba4, 0xd0599c5c, 0x680d167ecf684e, 0x25066f7a6098f, 0x4708fa7d16c, 0x15ea9f09450dfa279, 0x2414a341cbb104, 0xe45cf1e2, 0xce995c61,
0x4b721016, 0xf8ce70ba50331260abc, 0x660c92a25d4c8ea9cba59, 0x109e12356, 0x2b70da1ab73, 0x3f28602525eca68824deb8, 0x89d3816cb8971922672b87, 0x1bdb8a7131aa45380, 0x941a0c334639621c30b, 0x5287e67666e4b73d91f20e, 0x8f9ca1fb, 0x9752f3a0,
0x9366b530a22, 0x91004, 0x53c9160aa98, 0x5e4be17d425, 0x8d216024, 0x993f9a5, 0x262722460fcb24f1, 0x1bf37f1a50500af7e99b, 0xfb467618c0181cd5, 0x14beff]

private def tags18 : Nat := 0x874c2124000c01320604001700064440410021820422210157208602862401a2c4f239091a2d0178806c7b82390e12402ca428d7328f01f92e05d83a0e31e76

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid18 : mixedBlock 11 (pick history18 mask18) out18 tags18 hints18 = true := by decide +kernel

private theorem good19 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history19 :=
  extendExport a 11 mask18 export18 history18 out18 tags18 hints18 (good18 a hs) valid18

private def words19 : List Nat := [
0x1070c865902540, 0x858085550aac9aacacafdabbcca553b2aaa6, 0x10070c865902540, 0xdcac814a67564b62cccaefdabbc804, 0x1716a040003d40, 0x20006a15593559595f755d994a8b2aaa6, 0xe85165421475555555fbb82640, 0x24800000b7a04e85949aaaaaaacafbaaec80640, 0x372b2040eca8e2aaccacafdabbc804, 0x100b12a193555555595f755d9968b2aaa6, 0x92000002d8090eca47d2ab742d486, 0x2b2017647a9e5003,
0x20006a155b5555595f755d994a8b2aaa6, 0x2353ec855427e0c2a6, 0xe80015599930eafbc940aaa54, 0x100d00040781a14755559d2cbc81e40, 0x1d0aa040b55d5955416a94, 0x806800205ec81a24b2eaaab3bef2f3e77165540, 0x200006803c004b50002, 0x12aa8bb2a34d4d9f95, 0xb841fa503, 0x25339add28fe1, 0x7e4902a815599930eafbc940aaa54, 0x2552765469a85f95,
0x253765469a85f95, 0x170f800be1, 0x5554eeb6a15d793e6a6, 0x1056da9dd6d4a5a8335b555, 0x7cfe34e30f, 0x4000d556664c3aab6eaa59b18baaa54, 0x4034001004000cb2eaaab3bef2f3e77165540, 0x20006abaab6ab2a1b5396deb8baa355, 0x80032aa9abcd5572ea0a8baab61, 0xae85de404035ddd5281ad4, 0x4a695469a85f555, 0x4a695469a85f95,
0x85fc005f2f, 0x674a959faa602, 0x4b229546b85f95, 0x4a69546b85f95, 0x94d280b85f95, 0xbdeaa25541, 0x40001d4baf052a6, 0x405406741e9b202, 0x2ff3e5b899143e1, 0xa800a9550d, 0x109fe7a30db5b95, 0x155eae841504ad08f2109a0640,
0x2002e556d755ce6ded4d7eaad9995f55, 0x336baae736539055459735b555, 0x4005caadaeab9cdbda992aad9995f55, 0xecda85eed464aa8a1f555, 0x4b229547a85f555, 0x4b229547a85f95, 0x96452a8185f95, 0x275132140, 0x94d28385f95, 0x19b72542864bf95, 0x4b212954789f95, 0x964252a807f95,
0x4b22957c089f95, 0x2b322954266b83f95, 0x19b53954269b83f95, 0x2df39542a3ab835b95, 0x4b22954789f95, 0x80a9e830e75, 0x96452a807f95, 0x336b2980b83f95, 0x2db728d687f95, 0x3ba4c815697aa6, 0x1d0dae74e36a83f95, 0x3ba4c82569766a6,
0x964528093f95, 0x9645280bf95, 0x94d280bf95, 0x11b97540675, 0x15d5559d07f950192d665521ba94, 0xaeaaace83fc895993e65520a93a94, 0x852f2400332002, 0x4b22a47a833f95, 0xb8b010d0006aaa6, 0x100070cc9ac8432abb20a84b2aab61, 0x2000e199359086554a0a84b2aab61, 0x43b810a9611416b40,
0x3a50207408575e1141d09640, 0x2000e15593590865520a84b2aab61, 0x2000001aea001beab2156bacc997abeaaa6, 0x40000036f40587553e9577576402aaa6, 0x124000005001f2ab326ab255d955d905bb2aaa6, 0x55fc0812a80daeecaecaae825540, 0x2e01aa3daacabaac9432abb20a8b2aaa6, 0x2e01a5daacabaac9432abb20a8b2aaa6, 0x490000014001d56554d564a1955d90553b2aaa6, 0x201a00080f0060555559d2cbc81e40, 0x801aaab27aaa82c0, 0x400056543ca805,
0x1000000d00075d55355555086554a0a8b2aaa6, 0x24800000000580001, 0xe8ba93740a475d96804, 0x80038556d6421954f8d45d55b95, 0x1502ab332f5d9902540, 0x19f38dc7a8155b95, 0x80786416d92540, 0x5216f480e9d06, 0x77564169592540, 0x800500007aa80a142caa000, 0xaaccb8f5e6652538410, 0x1bd9555006540aecad5cd7655c73e2d540,
0x96d542005d07b2a1000, 0x1b2ace803daec8e55cd76543329d095540, 0xb4513ae3d4a806959086, 0xb41bae3d4a806959086, 0x4b22a47a85f95, 0x964503a85f95, 0x168a3161027e1, 0x54228dc0a849bf555, 0x96450389f95, 0xb451b80853f95, 0x964505833f95, 0x96450585f95,
0x20012000000580001, 0xa854095000f504, 0x964500d3f95, 0x964500ff95, 0x94d00ff95, 0x19b0f54723193e171d, 0x96452c2d0e7e1, 0x6ee451cad5067e1, 0x7664516d5067e1, 0x964516d5067e1, 0x202a6956640f0a42ba0, 0x40840965641e824ba0,
0x4040965641e824ba0, 0x4b228ee5b87e6b61, 0x964516d0e7e1, 0x964516d50be1, 0x964516d13e1, 0x322556329beea1, 0x25914aa7ba3aa83a6b3, 0x12c8a2c067e1, 0x12c8a2c0be1, 0x1f3b33804c0, 0x10df7e769d5fb514c0, 0x21bec369df5b24c0,
0x296ceaa49d6ab, 0x5a2d83086521d552ab, 0x12c8a070e7e1, 0x87b53d01540, 0x96452a8f50be1, 0x96452a8f13e1, 0x964548f13e1, 0x12c8a50313e1, 0x12c8a0713e1, 0x21bceab9928adb1d, 0x437ac3928adb1ab, 0x52d9928adb1d,
0x12c8a01fe1, 0x675c2074ad13e1, 0x100000058499081, 0x129a01fe1, 0xabc9f6a04979d590d, 0x834c94036e820, 0x9555e4b53d1bce3f77592b, 0x12aaf81d2b49f59595, 0x2555f03a569239595, 0x1b51bcf55d6ab, 0x11aa4a840000b52, 0x201d543aaa8002,
0x10ee6ceaaaaabaa8b2a6aa8a50cec, 0x4041c9daaca9aaa942aaa6aa94250cec, 0x1002599537d4d914a6, 0x204b32a6bca824a6, 0x1373b551aad95d5540a94250cec, 0x933ab2aa6fa81904a192, 0x96450d4ad0faa1, 0x255559d1f40b74ba0, 0x25557903a049f7b73b, 0x96451cad0faa1, 0x12c8a395a06a1, 0x801aaaaaa7aaaa803,
0x1001ab3e4cad8100, 0x4a000549741c4c, 0x80000d54748952, 0x107f7ef7aaf160a9c, 0x4006acfeca87541ca2c, 0xa81db00001326, 0x552903805681326, 0x36aab3291c07db5d2ab74950326, 0xa527180000f26, 0xe9407d000aa02, 0x96450d2d03595, 0x4f2b2aa178426933a92,
0x80b4940b26452, 0x801eaab2aa178426933ae3, 0x233c600000292, 0x2a0fd7e552b, 0x101000034a92, 0x2e009275492ac802, 0xcceb7c1c954ab2aa784322ac9664152, 0x333aa9096e26554f084d5684, 0x3321480c954ab2ab61bbb7f391564b33a92, 0x4b22961687d592b, 0x4b228b687d592b, 0x293742fefe0ca6,
0xa4ddd5568c9d9f52b, 0x964516d03592b, 0x477efaad2e8072b214866450844c, 0x4a6942c012e802, 0x2a0c8540d080001, 0x2f0c0584d55657643e732995084a2c, 0x800000f3fd9590014a9cb20aa82aa02, 0x1d0eeca952010790645514a50c, 0x1496002af2aabe721f3996aa8433a2c, 0xd8545b86842e1484321b3a2c, 0x1000000db0a806842e1484321b3a2c, 0x430a40e10c806,
0x8000002d85401a17d50c842ab20b3a2c, 0xad45380c32aae10c84322a9433a2c, 0x2b514094c9aaca8643e6e62aa8433a2c, 0xed9453972975a97210c82a900, 0x4e55040652eb5016aaa100, 0x326aaaabe721b53996a9433a31c, 0x23554970b07264344c, 0x2b3aab3b27581323a433321914a2c, 0x2b21dd94a4029fd2c82aa0aa8b3a50c, 0x14801726aaaabe721f355992a8b3a50c, 0x54909e03084790864344c, 0x2a48400421756c84321b3a50c,
0x23b949e0caa908f210aac802, 0x100039355555f390f9ccc954ff3a2c, 0x21954072ac802, 0x4b26babf61b530b5459d7d1c, 0x4b228b687d595, 0x8000003d0fbac80255e5546721f3996aa8432b22c, 0x430a4e10c806, 0x964d7476175530b5459597d1c, 0x2000003d2b32b204020e4c85a100, 0x400000152e007caaa8642199968432b22c, 0x32084004211e421002, 0x15a8b2c7b9955b6c87ce6642a900,
0xbf8058aab2a4fc9c8a100, 0x7ec2a343d726ab2b3321f3996c8433a2c, 0x56410810f5adae85215596a433a2c, 0x2b208408449eba01b2b250c, 0x4a95015316a29a45064b2100, 0x964516d03595, 0x2a5516564a179376e3, 0x12c8a585a06a1, 0x1b34a90a83, 0x12c8a2da06a1, 0x55231cac94f064a6, 0x8e45246d17a1,
0x55231cac942f24a6, 0x2af0dceacc8646bea79775f2b, 0x801f2b2aa178426933aa52, 0x20017211eacc843c24, 0x118001e999dd19cfb2d, 0x2af0dceacc8646a351cbbafceb, 0x2bb26ab2bf610ccd8d459d1cdc, 0x134a9281604, 0xdf801d25784322933a2c, 0xa9213c60210baad5fcc26933a2c, 0x54908080aeeabd955fcc26933a2c, 0x2a908404156755ecd7d4e155992933aa0c,
0x1fb004156755ecd7d6155992933aa10c, 0x4b000b2a750accac2a04, 0xa9210101085d77d5fcc322933aa10c, 0x8ee6410c8550a800ca04, 0x566555f57d610c954ff3aa0c, 0xaccaabd9afa9c2192a8b3aa0c, 0x566555ecd65d610c95459d5f1c, 0x1000000ff6150d01085d657d5fcc32293366a0c, 0xcaabaaaafab842192a94336e0c, 0xaaacaabeafac216a8357f91, 0x955452c2d0e195, 0xac8320b84d52c91,
0x54dc2e0dc26925b5d1, 0x3bb27a83aaaacb, 0x190842780d7755edd210c8a04, 0xc8213c06bb2aa1784290a94bb2a4, 0x159042002b2b2aa1784290a94b2b2a4, 0x2e6954070c806, 0x2b20ae802cacaabdbc215d9295432b2a4, 0x1003d556555f5a10aeb499595f2b, 0x2b32aaf67aeb085aa2ceafcdc, 0x14801d25784322933a2c, 0x564108080aeeabd96fcc26933a2c, 0x9554252c2d02795,
0x2007aaacaabca8d61559b1aa832b231c, 0xaaacaabca8d610b54d577f5, 0x5200165557ec219990ac8432b22c, 0x56415d01eb5b0a4215594aa433aa0c, 0x955452c2d02795, 0x955452c2d0795, 0x64268279255d6, 0x12c8a585a0e1, 0x2d4ee8258b3b555, 0x4aaab3a3e8124b660, 0x4c722e9ed0795, 0x255559d1f40925b95,
0x3a5d0925a962acd, 0x98e4516d0795, 0x5fd5564c0e8124b61, 0x33aaaaaa6be810a4a16, 0x131aaac996fa049bbb773, 0x1001aab50416a4, 0x7402aca80003d6, 0x20000051802eea9ed8e9905d95956, 0x802eea99f741f6b8655776, 0x131c8a2da0e1, 0x157b55f2d4def247a1, 0x2aa02b7d79fa635,
0x404709e1d004, 0x6c6020109a76fa3079d50aec, 0x10002a94ab3654844c, 0xa64a06942d2000, 0x8080427aa3bb53597db29c7366a10c, 0xca64a0202109e1d004, 0x80005ea820f3aa0c, 0x9630100cc9d9ca42ee590aa9baa14, 0x2340403327673f61777f92a9baa14, 0x532534a0a48070644, 0x5325034aa48070644, 0xcaec94041743a1874a2833a6,
0x4bb32a69405742ef6550cac80644, 0x9766540405742ef6550cac80644, 0x3a50a802ecaa9abba9542eefe9555dcdbdacdc, 0x2618003433af3e83, 0x1d95535775fb0ebfc954db7b530c, 0x80000005ceac9492ea5435c9abbebae54a99508644, 0x3b2aa6aeebf261597f92aa8536e0c, 0x2000002d555767564d90d4a8436b42aa02, 0x80000032b4003b2aa76ebf261777f92aa833aa4, 0x1000000634be80086554ecd5536a6eee70aa9b6e4, 0x4d0002a4baf244c, 0x3b2aa6aeebf261d7f92aa8536e0c,
0x6776c6097411743b7eea15979792aa8433a6, 0x3b2aa76ebeea1597f92aa8536e0c, 0x9600e9400f3a6, 0xcaa52a03774a1b4133a6, 0x42a77600795955d0c3a592c833aa0c, 0x1000000604003b2aa76ebf617779792aa936e0c, 0x10c80180a195004, 0xa494ce9400f3a6, 0xe9bd8c02674a18654133a2c, 0x4b27691cad0e195, 0x960e9400f3a6, 0x20482cacc9df8cc2e6a592c832b2a4,
0x4b27691cad02792b, 0x150007d39567741c4c, 0x6ca4aced, 0x253002f6554ed361d7f92c833aa0c, 0x654cbea020b2b3276608654a2833a2c, 0x261804cacaa9abba9543afed55dcdbdacdc, 0x1d308c02674a18654133a2c, 0x6532b206ce80001, 0x194cac85d0ba109e1d004, 0x52902ce1e95004, 0x4000000d5533a020210b852195004, 0x100000035552aaca808042e12a865674122c,
0x10034b27691cad02795, 0x5325002e9aa159305c03, 0x1950ca4041674a18654133a6, 0x4b27691cad02795, 0x800000b9550ccea4550085c290ca8109aa0c, 0x8000005866740d2800600, 0x800000bdb5e8080426b33f619573d6cca4aa0c, 0x100000035552cca804ccaabcc95432b3b2508b2a4, 0x8000007800199553599f750b9ab9eb66643b2a4, 0x4b27691cad0795, 0xb9b76905, 0x8003eef856776c206,
0x1ddf3f59ddb280edcab, 0x1001b7bb6a159ddb76aca2c, 0x8000000400f99553599f750b9ab9eb66643b2a0c, 0x964ed2395a0e1, 0x10003b7bbef6b77b6e124b, 0x1993180804278564a0b366a0c, 0x11404033272bb761957f970f36e4, 0x1014033272ab3761d7f929336e4, 0xca654dc0478c278765641644, 0x100000035505c00f2aa6aab3f619573596a433aa4, 0x964c30d4ad0276b, 0x1995d928080427874a0b3a6,
0x6532b2020210dcb43b22f642ad, 0x19dd959010086e5a1d9d3f642ad, 0x137f18080426aaaaa90caceb47b73aa0c, 0xe8ae0000033a2c, 0x10c81800a195004, 0xe98472001a82a1959d6aaecaa0c, 0x976742e976d096a1d004, 0xf8ca020210dca543b24aac6ad, 0x131c04021355555fb0cab9eb55773aa0c, 0x2638080426aaaa3b4abfc949977575c, 0xc9946020ba135591da55cf5afb9d575c, 0x2638082e84e576957f9281b3575c,
0x12c9861a95a04e1, 0x12c986395a04e1, 0xe857736ec01, 0x2004955d36a6b6b277b6e127, 0x40092aba6d4d6d4bb6516d1, 0x1959d928006554f0e81904aa4, 0x7c7b2020210dca543b24bc92ad, 0x3a773b20019557594a865675afbd9575c, 0x2773b20019557594a865675afbd9575c, 0x195b759d9010085d652a1959d6bc92ad, 0x9460019553555552a865675afbd9575c, 0x20000007a1d9020250b6834a2c,
0x564c235001d652a1959249b393fc, 0x564c6baa02010bea95432b3ad48a2c, 0x56a5bbd3, 0x15933ea808042eb2a550caceb521b393fc, 0x4ab21d0404a16d006, 0x964c31cad0795, 0x4000002c332b206803e8a00, 0x1000000b5be80804272b290ece8a100, 0xac9fcea80804372a550caceb521b393fc, 0x12c986395a0e1, 0x52056377193766, 0x2b2117563793766,
0x12c8a395a0e1, 0x553250a4120ea95006, 0x2a52b52516ec06add000, 0x8c00f3aaeb2ab2e6a55577d6a84b3aa4, 0x9400a5575dd7352aaba9eb553b3aa4, 0x40092abaeacb9abfaaba9eb552ef3aa71, 0x964c3d3da0e1, 0x9645d3da0e1, 0x107f7ef7aaf160ad, 0x800d57e941fa92, 0x1000b2b27ce805, 0x1280034d9567741ca6,
0xa5d3776a159578b35b7, 0x23000b2bb776baabaf24a92, 0x2aabb776baabaf246635, 0x20016576d54ed421b0a93366a4, 0x9401bb7bb6af6b77b6e1c67, 0x12c8a2da04e1, 0xa5d3776a15957bd526a4, 0x12c8a2da0e1, 0xb45d581036761, 0x5a2eaceb16761, 0x33ab6f529432a14f61, 0x12c8a38103b61,
0x12c8a3811b61, 0x3e6358bd50ad, 0x77640d283d2000, 0x10000b4c9404b0052000, 0xa94004c0554804, 0x400000f7f59d9001948ea5552804, 0x10000016aaa5525c6a9d000ea02, 0x74506d81294804, 0x2000007eaaaceaa8a954e80e912a02, 0x10000016f55567554121fa552aaec82a02, 0x15295a92bc250956e92a02, 0xaeaaa85a92b4650954aec82a02,
0x2baaab3b20291fceba552aaec82a02, 0x4000005b77959d90095d935d2a95576415126, 0x20000006a55005948e954804, 0x8000000401fb26aaaaab66beeaaef20a84b3a6, 0x9a002d4e90a9604, 0x40000001cac802ca474cec804, 0x2129270fe806a592804, 0x3a129277e806a592804, 0x32b217400bd000, 0xdb81d407080286, 0x7554dca355a38a14b749686, 0x8000001f64de740352612a955764150c826,
0xecaacac80740f52aaec8a102, 0x400000f7755559d00d48f654aabb22865326, 0x8000001f655656403523a95576450926, 0x2000002deaaaa9bea8240a5f7654aabb20a865326, 0x92000002decdb8025764d566754aabb20a865326, 0x2000007bdbaca552a8aa714292b4686, 0x124000005b7793f004a4d76754aabb20a865326, 0x92000002dec84012bb26ab33abeeaaef20a865326, 0x124000000005c9aaaaaf9afbaaba9cca5433b2b26, 0x66740e72d, 0x1000002d7656754036423aecaa40b26, 0x10000001aa5a0020ea95006,
0xa5400e1a954804, 0x2a5284b450b5d99d000, 0x248000000401fb26aaaaaaae6bb32ef2284b2b26, 0x92000002dec9f802526baababb2abb20a865326, 0x2000005aecac8403642e10aecaa940b26, 0x154e84e000420026, 0x326aaaabee5975397371932b26, 0x15295a9285f7612add000, 0x1000000397c00f3b6b2aab66af2eaaef6f514a6, 0x400480341d401458004, 0x4000005bd959d5001faaef2be6eaa03f26, 0x400e5b5d5f3bf9753b55a84b3a6,
0x1000000dbd37b759000edaaca855cfb6f50926, 0x490000003d5590050f29d5d000, 0x37b3aab20d14bd2aeeae9a102, 0x490000016f64fc01bb6ab2abaafaeaea76f50926, 0x8000006decaee80076d56542af2b6ea76f50926, 0x8000006d957401bb6ab2abaaf2aeaea76f5094a6, 0x1000000dbd37577d000edaaca855cfb6f50926, 0x372b32aab20d1c9d2aeeae9a102, 0x490000016f65774003b6ab2abb6f2ab676ab50926, 0x25935d5fdf9753f91933a6, 0x9645d0b03b61, 0xa434ab0a46761,
0x14b865599509a6472e5f52b, 0xa5d4b776a153f58c293f55, 0x2000037aab2f600815d9395550a956e54c1d026, 0xab54030401682a02, 0xfa4948e96804, 0x2ef6f2aaa02929355950c87e5c1d09452, 0x80000dec8012bb26aaaaabaaa15b55775ac84ba92, 0x100000003c9aaaaaf9c87d5756bf3f2ee92]

private def out19 := words19.map unpack

private def export19 : Nat := 0x92c04423a0031409f080702004024000820c042844000008e3020008225800188906e4551def903b00180082c808020003001044800008000000660012300810

private def history20 := pick out19 export19 ++ history19

private def mask19 : Nat := 0x401040004010401040120000000000020000000000100000000000000000410000024010400040000000000000f60000053003b9c0000abe01480000000068800000000000069000000010100089e9121420a0000a1000a501069d00ff0068f3dfa7bfff7eeddb6d97bf2b00165bbce00000500000000000404600e0000000c254808d6cf081400080804004002b50414c800610020615089bcebfe802405f200000c00604ad5d7000a912d4573ff0000000000a61861872186665a8dc6a0e2186665a8dc2b0e830b89219208000010b0921870e000020b09290700000cee0096520010004ae0894520010804aa0a8e52001080e9ffbcf931e60008378015e5049400336104a2541f00016b8a8e04102102cd5a1c02c14610a414812200c0fd700500100088814c0080000000000204010000401000000000901c81409000004808200c0d00702506a52400100000020100000000000000000840000114082310040000080000000001a0871000274084080000000000400000100034000110004001b009828000002e000804100000000000000301000008020000280000000020040000000000000000000001006000900000202008010008201141c40010001000001000048100040100000000000020002000000000000000004580100020000000000520422b844c6dd52832a52894010900100100002020020180740224429398e04680900881a08cd1126c9ca08000000801000008000040008a0e100090e44020a001000100c46041021a0020259810900001020022014872f90fc1955981001000000000200000004e2000a00010080201000490280010880000040000a01008061004201000040000040088058040c80451da50ce26104401004002bc40497000000204386c9b2fab6001110b23b7bc0020000ff87e8bf14e

private def hints19 : List Nat := [
0xb3d650ea, 0xba5720de, 0x1af754bc124013, 0x76945bc3, 0x6bc0d2f05f2e8009abe, 0x6bddaaf9, 0x10f0d7af65086c9e1aef, 0x43328909ca0121, 0x1350b354, 0x89813cd0b540b45509eb53, 0x1a141a169959e6, 0x8a078fc2083b07543506e,
0xbd4a70e33848c9e8a3c, 0x1a141b14593a12, 0x1c66a816cf5914, 0xfb1f6a08, 0x1d83aa1141e86c, 0x734d4ac8, 0x2cb2f, 0x21c68, 0xc41fa00c, 0x5d0ba916bd2, 0xa900e0630f0d3069, 0x76c2003e24a5e8b32be,
0x76522c0b9ce5d6a551440d, 0x76c07015, 0x3b50f07127d5ce714e1185, 0x2491a6, 0x76d37447, 0x3b4bbcd90e6, 0x17a17f, 0x10cca2188, 0x334e8205abe, 0x10e21d1ce81eb2d75c11, 0xaa1528de, 0xa594ac0e,
0x15e4f49f1d41494cc0e, 0xc228aba573bd7, 0x9e4b430155, 0x979258ac, 0x14ac9f828aa01a9ba, 0x94c0d1531ba, 0x43628a50616109, 0xec5dba93, 0x12d8e581e3f52e0c4cb7, 0xe69c55289f1bc87b, 0x38e731642784f86e9bd2e2, 0x83e689f59fd36854508104,
0x342760ea9fb4048218a026, 0xe0279f398c81d04b36, 0x628c7c6c95c, 0x1fb4048200189a, 0x214332, 0x3e080dd5b9a6a, 0x1c838628140fe461, 0xf01dea80, 0x5debb57739a, 0xb2a7c54e728dcae1, 0x238681369c7, 0xa413a6d81c47c1a165,
0x4d99780d01a964, 0x5debb5b18e6, 0x1f0732ac, 0xd91b6a7f, 0x11555997, 0x7653dbc3, 0x26c34ce61cb2ca, 0x7653dbc1, 0x7ca5d123aa, 0x24902634c816207a7e, 0x9f93a058, 0x1d934aa0539bbd,
0x39070571f5044, 0xa293e4fa, 0xbd179957, 0x478020c0, 0x3008911a01e7b8223ea, 0xaed5d417, 0x32ae41c8a2b, 0x3d87d1438622e45c243, 0x5beb816c388, 0x12532a2e89f261, 0x5a8b5569b85, 0x58ab195fb74,
0x2150c3, 0x5e6be4c508c, 0x77a5d0c82f35f2e9dd1a66, 0xd059e1fd, 0x720e1a1532, 0x382bc178b6e, 0x1a1b1c554dadb5283, 0x7a4d11d70a14d5849ee, 0xddcde03e, 0x2f65ee6cccf045, 0x836f688c037456ebdd7045, 0x3d275c2d20ea96301f783c,
0x7cc893e8088bfd7e9ee, 0x48073d3b722bcd15b90, 0xb7d6c385, 0x40a808f49fa22552df9546, 0x12753c, 0x61d3e, 0xe89e9d79ced39f79f3, 0x3d275e32d61, 0x1c9f3050fb9f383c, 0x3ae8342d561, 0x3ae0e6b33f3ace83d95561, 0x1769a7,
0xee5da285, 0x2e35c4b2164c0a, 0x12a76aab, 0xe51c9acd, 0x6084dd70, 0x9fd451c1, 0x3bf77c9f8199ca, 0x3947269bc1f9c7, 0xcfdb2ab0, 0x13b4d8845, 0x9f93e37b, 0x2fac932a9b537b78,
0x590b1d64bb6, 0x2c5408, 0x9b537b78, 0x13b5b8af7, 0xc1d831f3, 0x8a550e59f93f16197bd8c, 0x5ef5ed26590, 0x129590, 0x728e85d4a23, 0x2cdd7077ef51e7233, 0xb1d64b96, 0x33cdae021fc,
0x58e0bd64ac7ae3, 0x1678c11a634875951b82, 0x862e4dd483f, 0x86019a09fc, 0x33cbc57bb64, 0x15d15710c90ab8180, 0x2dc2bb574ea9d121d, 0x4fc9c53e3cc, 0x5c4b8d70bda, 0x2c8ae105ddfae9, 0x101ad51f4, 0x2a872cdddb03f93b5ad8bf,
0x8b728c12baae16f0432f4, 0x322444a1a714f8f1de52e4, 0x1141d1355563dacf8fa, 0xd11d7072c29829f3, 0x2e85d1, 0x30483aca, 0x16955d086, 0xe41c406bb410ee3342, 0x573358b2d15108, 0x9d75687d15381, 0x13bcffb13, 0x5eca054136f,
0x5ecbdd79369, 0x36d6c8a2978b71, 0xd15e529b4dea0a8a, 0x2d84ed, 0x1d73777a1ef9dc, 0xec9d82cd, 0x31128, 0xaf55e3a4, 0xee54bba483a4a51cbc5, 0xb355e3a0, 0x315fa, 0xa5d0f5de,
0x12585e35efc0b7, 0x619b6845, 0x929441aef19e42db, 0xb5d6b2cf594e3dcf2be, 0xb596be06740af95eb8f, 0xf19e42db, 0x1192c089, 0x17ae091660f90db9f, 0x740af6fd8a515f81d50e08, 0x3029a6bf7831da2ca, 0xc718f1e2, 0x10a8a243335838884acb,
0x57caf55e3b8, 0x160274c2b80, 0x27978af5c17849798a7, 0x5f8cd6165e6664cc40b, 0x76575891, 0x4edde75886915381, 0x12585e5189f8b7, 0x2cf1321b, 0xaf54b8bd, 0xb596bc0b]

private def tags19 : Nat := 0x180802bba057f45dc058f0685ea0c05a100c363de4cc40866d075a0072700a0b910944404085983db678ace24009a20e0300d7d6ea99400002042e330235091d

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid19 : mixedBlock 11 (pick history19 mask19) out19 tags19 hints19 = true := by decide +kernel

private theorem good20 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history20 :=
  extendExport a 11 mask19 export19 history19 out19 tags19 hints19 (good19 a hs) valid19

private def words20 : List Nat := [
0x12c8a0a303b61, 0xa5d4b77e153f58c293f55, 0x12c8a0703b61, 0x5a2933ab072761, 0x12c8a071b61, 0x107ab864dd33caaead, 0x2001767f765432103fa52, 0x20090fcfeeeceac8c7250caaa9bad, 0x920006afa90aa84081, 0x2d000d4b55c484, 0x20005ea52103fa4, 0x1590bbf56e15ac1592ad,
0x12c8a3c920e1, 0x9645d581072f, 0x12c8a381072f, 0x259147020e1, 0xbd6c20299555, 0x3ab2a5068034a41d06, 0x3600f6bb272aaaaae76f2aeaee6eb2555412, 0x1d5d95901005b49d1452, 0x200f6bb272aaaaae76f2aeaee6eb2555412, 0x4b22e960acd2ad, 0x25f55555753d979f732ac82aa6e, 0x800d5991e7643d02,
0x4b22e960acd2f, 0x29b759901fb9550d, 0xa9545d3baeaad7e792ad, 0x16bbf5ce155ac1592ad, 0x32b32e9b7595534832f95, 0x4b22e85acd2f, 0x9645d0b072f, 0x12c8a07072f, 0x2d352deb85cab24f230, 0x10cceaa80a5b094b4d086, 0x151540a68001c52, 0xb852b20240611426452,
0x15d28a480a470cb41d06, 0x154940b6180003, 0x2d352deb9cab16b230, 0x4a681095a1003c50, 0xa8218009556804, 0x5272baaebe17bb58f955b0, 0x54ae1a9de55566464810, 0x2a5534daf85cab24f230, 0x540612b, 0x259140e0e1, 0x25977afc7651ca6, 0xc9c9d677dee6dfc595bb76,
0x9645d3c85d44821, 0x199391cefbdcab94595bb76, 0x2aa2afc6ae51ca6, 0x40000000006817706f2a52f, 0x9645d3c86c4821, 0x9645d786c4821, 0x12c8baf081821, 0x4f19564dea514c56, 0x12c8a586c4821, 0x25914b081821, 0x25914b08061, 0x1904a69414d,
0x5249febba281, 0x278cb1b459dd2ad, 0x2748f40801, 0x37eb61e952a51ca6, 0x4006acfce974624a6, 0xe8000f2fa4c801, 0x20000e5f5bb3ed04, 0x1d2a818e4a474aa44e82, 0x9645d3c9d4121, 0x100016a06d4082, 0x290004ce95e24a6, 0x53b2b2a004c0901544c,
0x2bb3b2b2a0040b01541ad, 0x9645d79d4121, 0x26e0092ad876756674a1d0214, 0x4001f5e74b3b6154a6, 0x9b8024ab61d9d599043beaf0fab, 0xe9dece8284a479d50ca84282, 0x1d50ca806a479d50ca804, 0x1ddd977050990984b3ab6f2af6154a6, 0x7566741426426bab333ab6f2af6154a6, 0xec80600025906, 0x400007b2b0b01d00624a6, 0x10000f0cce8286ed8567617795b2cb4a6,
0x657674142523ceadbe85420a820, 0xcaeecea8084a479d50e942082, 0x12aa8a59d4121, 0x4000000000136fdd4b5a0f, 0x12c8a59d4121, 0x2aa292d2abd4b61, 0x2aa2ce94ee50d4b61, 0x200000000001842575086a31ff, 0x12c8a5ac121, 0x9645d79c1a1, 0x32d3ce0ad, 0x4e000b081d26,
0x54a1c000aec806, 0x81c15c6eaae99f5771ba74a195d6, 0xb803daf5504ae295456, 0x12c0a680d406, 0x1351fb80054a52d575575406, 0xbfa94ab3e15f3539e954a3b, 0x10382ba555d33f6e3354e94326, 0x410006ae94ae29a6, 0xa941470d4a52d575575406, 0x96425597bc0a1, 0x40e0ad75f3dbb5b7d774e954aa4, 0x1040001d2940e6,
0x96425d7bc0a1, 0x9645d7bc0a1, 0x207056babd9ed6dc66aa1433a0, 0x10004ce94b624a6, 0xeae941a280003, 0x12c8baf0061, 0x12c8a59c1a1, 0x25914b0061, 0x9645d91ac1a1, 0xacb812616, 0x4b32dd9341a1, 0x9645d9341a1,
0x250692f, 0x1912fa959bba1, 0x66409af813a1, 0x42aa2ec9546e51cb61, 0x1955b53eca46b1c7a1, 0x12c8bb20121, 0x13c776b6f528c651ff, 0x9e357b5b3ca946bd1fad, 0x12c8a51ac1a1, 0xeaabaa9eecd7d4aa51c67, 0x12aa8a5341a1, 0x12c8a5354121,
0x12c8a5341a1, 0x333e7bb31a8c047a1, 0x4000000000529fb539b1b9459593b76, 0x199f3dda46e51c7a1, 0x25914a0121, 0x5a2efeb855203, 0x9ded7a040ba1, 0x24a856c181, 0x15552aa82092a470aaa8644e82, 0x13ea865a068556d536eaab6a721509743a4, 0x21a865a068556d536eaab6a721509743a4, 0x155550aa8206a470aaa8644e82,
0x21a8450342ab6ab2b36eaab6a6950821d5ad, 0xbdbbc0d49caacac955432282dd0e, 0x11c2281a1553955951baaada9c85420dbeeff, 0x4009955935997d751aad6d43b77d2f, 0x65564d665f5d46aff0d47a1, 0x4002d43df56aaefb4aa375f, 0x774aa0a8d01516aa5000, 0x159dd955006a96155282424, 0x4380042aa6aaab2b2155f5335d6b212bf, 0x118c6000adaaacac8557d4d259482, 0x47aaab2aaf0635542d542954a8ba4, 0x55543208228075550c804,
0x4001e6555d565566dd57d5f6fa551bfef, 0x8e190090aabaaea8dd556d4d2a11fdbeeff, 0xbf8001533a17467b, 0x1955b5997d751a96ed477dd2f, 0xcaabaacaabebaacba964edc51bfef, 0xcaabaacaabebaeba96ecb5f772f, 0x8007caabaacaab9dbaafa96edc51bfef, 0xbe8a000adaaacaa556d54cd056424, 0x224007555aaa55436d2412, 0xee95410101516aa5000, 0x17d1400ab2b6aab2b72eab6aa692ca55252, 0xcaabaacaabebaadaa96edc55f75f,
0x54b727f2, 0xee954001516aa5000, 0x2a5958004b5ad04, 0x5655426f2500109e86eaa6ab5b3a52, 0x94a0f000133a52, 0xea8250101087556804, 0xcaa84201809553404, 0x56554332500109e86eaa6ab5b3a52, 0x17d4eb800e554f56546eaa54ab5b3a52, 0x32ab6b32faea352dda8e3d2f, 0x6556d665f5d46a5bb51c7a1, 0x192a9a5c00eb29d0aa804,
0x1592a9bc00eb29d0aa804, 0x3aa1d534bcd26423594aaa54b20642, 0xaa8a5916eca9001c0e, 0x2b2aa13b5300b909eaac8dd5542a99024ce, 0x150574d2160423594c952b206, 0x815d02103c02, 0xca94d28003c04, 0xeaa9565aab61c0caa875483412, 0x2b2aa5d35cd872665546b2954816412, 0x565542ba601732aa3594aa952b206412, 0x2b2aa13b5300b909eaacbebaafb8ee4fbe4ce, 0x5c5d700b9955f9557d755f71dc9324ce,
0x32aaeab32faea352dc9a3592f, 0x82001d47aa807, 0x12c8ba141a1, 0x9dc51b956554b181, 0xb451ceba85203, 0x5a2a42abaa913a1, 0x255514046821, 0x200027acb8ceaba3c4e, 0x83002abd56a0aaa4380, 0x95572eab6755d68676eb, 0x2515541043faeffb, 0x4eb6b240829db1b,
0xa921e2ff, 0x10001d4e4a84782, 0x2000e02a4e8f5977bcb, 0x42978009994806, 0x852a5240076804, 0xaaccaec8016bb99fdd4da4e0f, 0xec86000025906, 0x5d6556c016a13e56496ebc21, 0x3baaaa548055993e7492ca6454, 0x2a1021c7e8790aa906, 0x542046a85d006d06, 0x85209700194806,
0x21955577900d599b5dca8d2e33ecdaaccef, 0x11200199b59fb951a95c61cdaaccef, 0x32ab6b32f72a352a4351efbf, 0x12aabdc041a1, 0x255514041a1, 0x25914041a1, 0x12cea7740326ecf, 0x2e3d8f3a6cf, 0xd86c735404ba1, 0x766554dca195937ecf, 0x20005ea526293a4, 0x96451e43c12f,
0x129c67b9a5d59d92b, 0x8228ee16bf8413, 0x1000d5f5356d4102, 0x114200e17d574baa1fa4, 0x5427557555d2ea9c9e5c36be4, 0x11a000ba087c102, 0x1d25e3f4a01c955214a6, 0x3aaaa195038fd990f67654aa284a16, 0x3bb200c0dd959004, 0x19555599955000accc87b3b2a5514255d6, 0x774aa07b01283d14500, 0x2e7e95e5d004,
0x1000d993753555577d9d7352a82baa55d6, 0x259dbf1e40f2cb, 0x259dbf1e40f2f, 0xa8526b4c102, 0x4a0136d5cb, 0x5574cfab71aed2a3d2f, 0xaaeee9a358c2d72cb, 0x2b254e820ebda83, 0x4b3a91e40f2f, 0x96451e40f2f, 0x12c8a3c81e1, 0x33aebeb14a0f,
0x190f3aebeb14c7a1, 0x8002ea643e085456, 0x1d25e3f4043ca5214a6, 0x7555432a0719bb321eca4aa284a16, 0x19555599955000accc87b3ba5514255d6, 0x13f4afd9d004, 0x81993779f7779d753d95042a55d6, 0x46800664ece7dd6675dcaa0854a6, 0x1005d955375bf7599d77dd042a55956, 0x40003acca41091827653b2a2e82, 0x80020001d5546aeaa02810c86b329d95175456, 0x3bb20180d59d9004,
0x195599083554084b5995905402, 0x12cea4700e1, 0x3a156459753426bf, 0xf8766bfb, 0xab4ee41e2d6f52b33ba3743a4, 0x7766564122425a85642744e, 0x7554baf03926427ccee8406, 0xcaceccac826499096b33ba152744e, 0x65656665640126425acceeeaa8abad6e, 0x3299d90f0012c806e, 0xa85320108166800e, 0x94dcdd640126425acceeeaa8abaa9d0e,
0x1952aa9bac8024c84b59959dd552744e, 0x4b26eb20093213d92accebbeaa82abaa9d0e, 0x4708109e1d004, 0x12c9dc804ccaa9acaa956675df554155d5ddd0e, 0x10000ead957004fd06b33bbb24e82, 0x654a0284084f99d0404, 0x195d99034084f99d0404, 0x10000f33332a0870b50725049d0eecce, 0x25914700e1, 0x16ad820821, 0x490ca55a5d95, 0x1d049bcb556c6635995,
0x2bb33a00035d99d000, 0x14a81630001e4a0, 0x1955955280a03aecce8164a0, 0x200001f210090a926bae6e6ea6f6505654b20, 0x8009974b55c4824, 0x201a5cbcab76742980, 0x3332fba599314aebf5, 0x10abaaaccb985c2a61596dcde1, 0x12c8a784b821, 0x3a1b58daba2d4ba1, 0x800000b5552a806a474aa41aa4, 0xe8674c0325235990ccec804,
0x9e43a6019291acc865576426452, 0x40000057b4c02c2aa6b2ab2e6195f3993c273aa52, 0x564aa0d50c054804, 0x1b0afbaa801ad5f521950c80424, 0xea74c163d85546b32192c80424, 0xaabcaaaab9bdcfa9b9cd8dea69f5, 0x365568048554f42e6bbbe7206a63775591, 0x1bd95928084a4d776576557641a6, 0x2a5550c80a42e9ebb2a000, 0x4048001b7b2b3b2012baaa6bbae6bb2be7323cea52, 0x6f5555432091ff4f5d950c8024, 0x1bd955d5002e83d950c804,
0x2024000dbd959d90095d5535dd735ddf39938aa6975572, 0x7c60095539599735d3a9b9c9c5539b7795, 0x11802556d665c6e1537397509bd4c7a1, 0xdec9654042523aecaaec804, 0x9e1000264263ca55, 0x6f64de0212930ceaecaaec804, 0x37b2108084a4d56656576557641a6, 0x407667640452d, 0x8006556d665c6e1537397509bd4c7a1, 0x3615f75500d0aa9cacf984ea6e606b617555, 0x1b0afbaa8068556d665cc27537397282b617555, 0x37b21d300b4beaccaecaaec804,
0x5e1d300b0aa9acaacb9aecaf9cc8b539b35f5, 0x5e1d300b0aa9eccb9aeef9cc9c5539b7795, 0x15b401203b33b26b1457, 0x6556d665c6e1537397509bd4c7a1, 0x6556d665c67537397509bd4c7a1, 0xac954010c054804, 0x1dd5508aa164075dd4804, 0x57755664013523aeca8642554252, 0x46001955b599735d70a9b9c9c55355b53795, 0xba9dcaa86407facdaacecaeca864b20a4, 0x4db90095599b50b9aeef9cc96c1355b7795, 0x23000caadaccb8dc2a6e72ea1054c7a1,
0x1000caadaccb8dc2a6e72ea1054c7a1, 0xd866dd5400ec2ab6b32e61db537397282b617555, 0x1750dec006c2aa72b32e61db537397282b617555, 0x1297401281c2804, 0x52504840ea9619282424, 0xcaadaccb8dc2a6e72ea1054c7a1, 0x86543200161950c804, 0x156bbab800dccaadaccb98546a6e72effe35bf9555, 0xb857674c02d235990aaa86426452, 0xcaadaccb8cea6e72ea1054c7a1, 0x1d049bc9b98d3a63d2f, 0x800000b7b2b276a0052f57657cdd418ce6,
0x800000046001957555555b35d955753750c2339d57d, 0x1b3b370e8347274abbabaea184d7d, 0x7425068a1ed006, 0x37b21d50148e2aea8575dd6cdd430c8a4, 0x1000cabaaaaaad9aeb9cba9babb433673aa4, 0x6656d55565c6e153757729bd4c7a1, 0x6656d55565c6753757729bd4c7a1, 0x3ba15955682a559552b, 0xcaadaccb8cea6f6e5054c7a1, 0x12c8a787821, 0x15d51565aa61728e3d95, 0x2b2aa2acb54c2e505c7a1,
0x2a9680806aaab37aa85c504, 0x3ba96e8500694804, 0x2a50742863d06552a804, 0x2000f32ab6b3299f5355957086a3d95, 0x2000f32ab6b3299f535595386a3d95, 0x174ca9dc804aecbeed9ecddcc8d5779572f, 0x107400b51814ea03, 0x2e95553b000aecbeed9ecddcc8d5779572f, 0x15dd50aa808283ba46e6a13a4, 0x21c9d806aaacc8d65325559512a55776, 0xa865576400355559bd542e2816e, 0xaa5a002a0e905406,
0x5432abb20502f55559bd54e5cd5efdb31de, 0x1b4a86401676d55567b36aa732ab55aed9becf, 0x964fe7aa80e1, 0xcaaa7565aa7e6e50d47a1, 0x2a35435, 0x542aa1552409d92f64aaba907424, 0x12c8a7aa804e1, 0x9653a1ea80d21, 0x96453d540795, 0x47eb7a68ed75aaeea52f, 0x154b4014b25eca82a90526, 0x2bb2b20092c8e577654332a90526,
0x12c8a7aa80e1, 0xcaaf9d65aa7e6e50d47a1, 0x12c8a7a8161, 0x74901094baaeebabb9cbad804, 0x3aba500d48e1992804, 0x1bd9004266554d55555565ee65d4dcc610f424, 0x37b208084a4d555656576557641a6, 0x3b33a2b4d2d, 0x2f004266554d55555564332ea6e63086b3aa4, 0x3b3a01604e9a082, 0xacb564033c80003, 0x1592cacaa456b860f55d9f39ca65f,
0x54b3b2a93fb57e0ed5d000, 0x2a59dd480814daeebafaabbcbcb84f7665f, 0x12ecaab456aec075d000, 0x400aea59775568ad015f54a557664ea03, 0x10007995535559997b9975373975d53055cc4, 0x55c006a475d992804, 0x5d431808255d55556657665ddce4ea6082, 0x6f6421010949aecacaecaaec804, 0x1bd9084042526ab2aab2bb32eee72b685, 0x54b77a4808bab6a1d5d950c80424, 0xa8332d081080690c804, 0xba94ba4808bab6a1d5d950c80424,
0xd850090aa9aaacccaeccbbb9cb854cf766b7, 0x56d000164b6b685, 0x2000f32aa6aab33219975373975d53055cc4, 0x33bb2aab1c01725000, 0x2af32bb2aa01a1553d48655e4e417424, 0xaecb4c02c2aa7aab321950c80424, 0xa852a72c00369402, 0xbc0099955355555997b9b553739bd50d6424, 0x1d174146a475d96804, 0x2ae5dd901090aafa55de55e6e4ea182, 0x15d9590a8080fa55d950c804, 0x5745548ad02152c2280424,
0xaece85404242aeb2a55d950c804252, 0xb8674a0212baaeaaab3abb2a1990eaf212dd, 0xbfde9faa494899519cd5fd5c6e67505e424, 0x17a64042556554d555466bb2af2732750d64252, 0x5fdd7ed4003aa34aeca85ce4ead579f37d, 0x32aa6aab32e619f53739750982ae767, 0x439d4dd410f44, 0x6556d665c67537b75086ae77a1, 0x152ceea4040c86d775d7d55de5fc21082, 0xbab40019955355555997b997537bbd5308744, 0x2ead48048554d55556657665ddce4ea61082, 0x1756800332aa6aaaab321997537bbd5308744,
0x54aaa901048d66657665ddcc9d02, 0x2a000b2aaeab32e61997537b7509843be12b, 0xace8565a2b5b216d5d000, 0xace8565a2b5a034aaec804, 0x56766565522b4054b4aaec80424, 0xaceccacaa404054b4aaec80424, 0x2ea5948048556d775ee555de4a34214, 0x2ea1597755006abcaa432abb32753c4, 0x2b3a1d358ad0bab5994aaec80424, 0xba9640010aa9caaaccbdcaabbcceda87a0ee, 0x5c00066554e555665ee65ddce6c2be159f7e, 0x5d4a5d00dd5b50eaecaaec80424,
0x2bb325000b5d992804, 0x131e000f6e, 0x152aa86435a8d0e9ebb2a1000, 0xba96520121553555555595d955777395b466e, 0x5d4a08048554d55556657665ddce4ea3b5ff0fbb, 0x1752820121553555555595d955777395b466e, 0x5d4a0804ccaa9aaaaaccaeccbbb9cd8461df0fbb, 0x5d675e00b579555995d955d993a83fe12b, 0x5d4a004ccaa9aaaaaccaeccbbb9cd8461df0fbb, 0x84a2809291c212804, 0x4991644c80690c804, 0x1700019955355555990ccbbb9cd855eb3e2b,
0x54aaa09048d5566576555ddcc9d02, 0x152a8005f5555995d9557773274d6e, 0x54aaa948408408d66657665ddcc9d082, 0xba94004faaaaaacaeccbbb9cadf42d6e, 0x200132aaeab32e61997537b75086b3e2b, 0x6556d665c67537b75086b37a1, 0x754924eea10754a1, 0xcaadaccb8cea6f6ea10d47a1, 0x1d91496a55eebb21, 0x2bb2a002a5d556565ee555d4e4016e, 0x1d7d1806a5d5a1992804, 0x3aa080b450079d49a4,
0x8349291c32002, 0x655664202d03211c32a999d483a4, 0xac95400c0548024, 0x5da002c85d565565ee555d4e66749ff919bb, 0x2ea5568084a4d556556576555ddecae182, 0x1752a800a9355595595d955777b2b86d6e, 0xbb40059d5355595590ccba9bdceb87e719bb, 0x57656654109fa80b54b5d9508140e, 0xaeca9646a8d0eabaaaaecaecabc98140e, 0xaeca9400baaeaaab2b2bb2af2721a56e, 0xaeea545140523aecaa5a482, 0x1dd908a3ac08475dd485402,
0x2bba9500990baaa57655e6c2b2482, 0xcaadaccb8cea6f6e50d47a1, 0xd850052aafacf657c6a730526, 0x17800a555f99b3d9f537b5386b2b361, 0x2a9680816ab34f85c504, 0x55755524a42416a9951b2ba0c, 0x54aa930079df5959b3d955b39951b2ba0c, 0x552d0006d5669b59935123ce9c, 0xa95520125975599b3d9557537b512b2ba0c, 0x2f0014aaaeab3367b32ea6f6a70d65461, 0x552d0410456969054482, 0xeacc84550b24c84b4a402ba4,
0x4001e4480c80003, 0x64a3580000e16e, 0xeb64204016d000, 0x577522808ab2175599dd775b399513a16ac, 0x20006b32aaeab3367b32ea6f6a70d64e1, 0x1000359955b599b3d9f537b5386b37a1, 0x1b0a02095f559a7c26a7f04, 0xeaca576020425a5213b2a4, 0x1b00a01955b5d5b3d95f39953fa4a6, 0x200025f5919665664164, 0x2d97f15a01aee8002, 0x4b381290c804,
0xb64a2b4001c504, 0x190e01219b5919ecaf9ccabbcaaea52f, 0x14aa9c03f56b3bb2a1000, 0x20006b32ab6b337f3ea6f6ae10d47a1, 0x1b15654024323aecaf9cc86b5d73b57, 0x3677804aeaafa57657ce66f574ebafa1, 0xaa5a03d67aee8a2526, 0x52a1878129e19155a00]

private def out20 := words20.map unpack

private def export20 : Nat := 0xedd8d40200510000300800000202849c010842200048000010900061704000000810804020447b128600030000000d00052908014a820026680030aa00010300

private def history21 := pick out20 export20 ++ history20

private def mask20 : Nat := 0x2000200120002001200000000000000120000000000920000000000000002080000020002000200020000000003903062298001183d0055700000000000075c04000020204850000000000000054f0810000c0800408000200930f8077b934bbfeafe7ff397efaffd50b9182100804d0000023000000004084200000500000412948d24fb7ffc00040c068068075a340f05c1360210a0254daf7dfb0010020300000000042120ab80011a86a2bafd8000000212630c34c380c3b22963d558000d3b32823d4580610645fbec0081661420163e400012614201e3cc020166150549308008004170448384300003070548300008006b5deefe3958e33081f405360300300bb501160f9380013145470208108166ad4e0160a30c7c7ac09050204d98c28148000802240040000000300000000000008000000000880c00805800000404034706023092835282001800000120800000100000000010000028024414850000000104120000000c23888000221085000000000000010008000008408003bc72fe07186c0000050000020002000000000000a082008400000090400000000000000000000000000000000000000040000000000c0110000000802000000000000028001000810602801800000000000820000000000000000000400d4000000000010000804000003ffb9e4958011910800020000000100081000068050e6041843000542840c1844428092066400000000000000086000200000014001000321010f41afa0800821000047000101008084000008000000004119906e777edc080080200000004000000010000800808040008c0400010000044000002008640000627024040098800208000000002400000020000620e038002008000008e0096000110424fa3fee327f270000206bb0002301240019010602e007ffbefba0004000400000033d900

private def hints20 : List Nat := [
0xf7023, 0x3211789b0df08f, 0x64223db12e0, 0xd85b5a9e, 0x6429ccdf08f, 0x10a89542916449ca4b06, 0x2ceb5d4284, 0x5846aad2, 0xba950994, 0x21d81a, 0x7e0cd7449ed5ab92, 0xe8dcf252,
0x9da26ac856ae3929395, 0xad048ff86aadf, 0xe59c9a18, 0x102dfea5e, 0x5b6b71653bf, 0x53850, 0x3ca6c83ca0217a6b1fc1e1, 0x1ac20a784420bd, 0x889d1616c0475120, 0x99638c741d9e2, 0xc85fc1ed, 0x7e0ffb4c,
0x170408d0c5e8ff, 0x5d41fc2f275, 0xdb1afae1, 0x8d815d5419c, 0x2cb0dc0913c0d2, 0xb015c2ab5e, 0x178ce275, 0x15f2f0ae8de391, 0xb4179ad275, 0x7a63abd7, 0x1862444c0e1048ff9de2db, 0x50aa18223a9,
0x2680c22fa0098e, 0x32e6587b493198, 0x226738c48bd602210e7b3b, 0x660af866, 0x160c61a1, 0x5a8b3169bc5, 0x2ef4e0388ce058, 0xa681f9b1, 0x8fd1ac8b91cde8532db, 0x389b898c, 0xd65b898c, 0x11c64b055,
0x72ae49ca218, 0x3c6784ebb01, 0x3406ccceca0, 0x34918890932, 0x3e195244c9bb29, 0xd2469404698d99c3, 0xc698e9d9, 0xd18dc349df8a3, 0xf31eb0b2d725c242, 0x684b7, 0x168ffc512c3, 0x58cb14c15a2999dd96e,
0x4531a0efe05ad2, 0xf65b3a6c, 0x1e4f34b631e7aa63b2c, 0xcf6acaad3635c, 0x13056dad1794f0de5a21, 0x734e12fd, 0x2906b4d0, 0x41526f39e4ad2, 0x4ae96928ba4, 0x2ba29bfd, 0xb0d62394414e99d3844, 0x5c46f9704d44969326acda,
0x9b8624c53ea, 0x2d259a549e32c9, 0x9bcefdeaac9, 0x3b980897505bfe, 0xff4d1841, 0xf39e7842, 0x168efcc321d4a2f31fea60, 0x136671ce59ceb6d0e3bf, 0x678cdaea, 0x1f91213f03e07a30c, 0xd91b41021fc2fb57, 0x1fe4174ec171b6aea,
0x105ce59c23661943cbfc, 0x84406f8cd99c8, 0x72ce6311, 0x1640b0d5dad2ea, 0x5b8b7966bc7, 0xf1ddd2ca, 0x52c1094abd2, 0x1ed1f27e931802b6563c02, 0xb1c2641175610942c01, 0x41175610942c01, 0xb115b39b, 0x920a17d07d,
0x1019f9366d38aa41c, 0x6f93989b, 0x1b37b47f0f43f0, 0x4177cc7a0ecb28, 0x2a5548d79b42e0, 0x35e6ac9cd72b65, 0xd5dafaa4, 0xb71342d259ae09e4041, 0xaf562014, 0x4c4f86d8512bd, 0xaf562b76, 0x1db0d67649c344,
0x11331e19d789bd, 0x6b67aca025148, 0x5144e0165ae2a4, 0x16e26859a68de4041, 0x16251a, 0xb1d5f014, 0x4f01905a7b906, 0x750832f8, 0xa00b0e26fd45bc2, 0x2be582271cc187, 0x736adcc3b8b, 0xb596bbfd,
0x5419cab716f3fd, 0x2a22c757c16dd2a11, 0x2744543e8c5, 0x31963e484591a7, 0x1632c42d84f40d, 0x9552d3ac, 0xa98ea95c2bf58028c161a9, 0xb84df434, 0x19041763865a36a76, 0x1b244493c2961a50a86c34, 0xb98e3162edd6ab3, 0x2edd6ab3,
0x25852adf, 0x508b34685fcac0b5, 0x1a76aa48556318, 0xb9174d66, 0xd30e82c4902731b, 0x56a6d444956b2d, 0x55917681d59b9a, 0x580a3a881e8556fb86, 0x3175b6ba24b, 0xe45d22b5, 0x1632c4ffe00a66, 0x58cb10b0,
0xf71e66c407d52416, 0x7b922a73474c28101bc, 0xe55c92bf, 0xc9d9192122469e2230a, 0x1644e19cc9470619d884, 0x7b1a625838a94, 0xb40f, 0xad15981581cadd6ec01, 0xab575b49, 0xfb5985c46f859b73, 0x1ae35b4e61d8c5d74, 0x6b764cad1bf31061cc5c09,
0x20e876, 0x704e7457, 0x9c0d867a700eaaf4, 0x22764ad11fa, 0xad35a17555e, 0x34cb5ef04e, 0x1ad4f2ea5d0ab8, 0x619c7a13, 0x570ae4588fd776b61123cb, 0xae15cb801626a9dda1e, 0x12709f, 0x44385584acd5cb8f,
0x2c458ee05c14645800e380, 0xcb5b52ad, 0x16e2d2354eede5220, 0x833ede0a20, 0x17f2b000dff2c8, 0x2c025ac08715be899743bd, 0x78101d332b528a62d2c38c, 0x44cc78273d65987bbd7, 0xbbaad55a3a2, 0xbbeb2c3f18b7fe4b1dc266, 0x2d84f5c2, 0x17d2fe5f8ac410,
0x20e9bf31062cc3b7d, 0x14357d5d96c, 0xf5c153f579af52e8, 0x5f4bf3fe, 0x55b84584acd5cb8f, 0x1fabb6b89708b3, 0x70b05e8be6ba0b101d, 0x5db1fa6acd69b0, 0x3e960e210e0313, 0xbb5225af, 0xb716fbfe, 0xc5d74,
0x70b05e8c0eb8970581, 0x17f32b7fd3d594, 0xb215a81472a85c224e4, 0x1591e33ccd5ad4d99, 0x35612cba94a071, 0x18f7b85a7078f6, 0x59e12c6b41f9a3, 0x20f404, 0x971333c6, 0xf01ddad2, 0x2b23c6d5b07d99, 0x1339437fa0592bbad,
0x354020331b79be, 0x35ced5d9226, 0x592acd5c96c, 0xed5d9294, 0xb89708b3, 0x6b41f18e12cb7c1f9b0, 0x16f83f11c6c0ab2c4]

private def tags20 : Nat := 0xc5ec7494e05507627828040d4ac256c2210dc788685a0640b090447766462c826098d6f580f5bd8a2e5d773448c0dc00c501889dc28658efd80c51be028b0742

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid20 : mixedBlock 11 (pick history20 mask20) out20 tags20 hints20 = true := by decide +kernel

private theorem good21 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history21 :=
  extendExport a 11 mask20 export20 history20 out20 tags20 hints20 (good20 a hs) valid20

private def words21 : List Nat := [
0x100c00b6d75c, 0x1b0a00aabaabe95d95f39957086bafa1, 0x17596aaa8005aecaf9cc86b5d73b57, 0x5d67c6aa001d51a57657ce66f574ebafa1, 0xd8652481a12f655213b2a4, 0x2a1550aa80074f0ca86402ba4, 0x36002566556d666432be732ae10d47a1, 0x3b33a2a555c1ad, 0x36d9d5010529ebb33b32ad682, 0x36002566556d66533ea6f6ae10d47a1, 0x219552a804a470caa9450526, 0x9e554aa021321b59990caf9ccabbcbf6ae1,
0x19001f3336b2ab2195f3995779552e1, 0x4000d66556d66533ea6f6ae10d47a1, 0x2a3546, 0x74901094baaeebdcfa9c804, 0x4c2c948e192406, 0x2000f3336b2abf72b6a732aa154b61, 0x5665665555a02e04a5576401d0e, 0x2a140600154282, 0x2ead4804865d5775ee7d4e754282, 0x20b402c2abf332195f39955186a9776, 0x65565755403523865433aa01d6, 0x5d6ee5dd55a2b4057d52955d993a83dd6,
0xbac98ca6b15a02beaab32955d993a83dd6, 0x2000f32ab6b33f72b6a732aa30d5e1, 0x555665c1953796aaa9d5e1, 0x6c0016556d4367b2b6a6f6a70d4a6, 0xaeea540a05a5ecaa654482, 0x4beaf6005d07b2a1000, 0x13922800b6e, 0x11e00a55575599b3d95f39955186af76, 0x75655420d00694804, 0x5493494942a900d5404, 0x20006b32ab6b337f2b6a6f6aa30d5e1, 0x3a12806a475d992804,
0x2a146000154282, 0x5d4e0c0428557d2bb233993aaaa9d5e1, 0x5765574005f99995d95f3000, 0x13eaa4014b26aab2ab2bb2be732aa15ae1, 0x23c01542aaeab332bb2be732aa30d5e1, 0x4168058557e66432be732aa30d52e1, 0x12c8a781e1, 0x56a772514c67, 0x137e46bee514c7a1, 0x556d665e6ceabeea114c7a1, 0x6556d665e6ceabee514c7a1, 0x20003accbeb5667c02,
0x10055c28048555d566657656d554e4ea03, 0x5d764dd200951a57647727514a55, 0x101d76552a003aacccaecadaaa98024, 0x2ea95dd004afacf98eaab27a0caee1, 0x10000bdd9280f5a9e900aa4, 0x15d9555d91ad5075754b5d950242152, 0xacaeaa9522ab5aa1e9028a14, 0x1595d552a4505aa1e9028a14, 0x1d904012ab6b32e6ba755539b3b514ba1, 0x9469002d67df6aab2026f555, 0x4013b860095b55997d1daaa9b99d65ab7555, 0x3f32035d2ec3,
0x214012ab6b32e6ba755539b3b514c7a1, 0x10000eeeba1500d49a82bb2b6aaa7259564, 0x1b779d010e85db080509452, 0x800039d5995070ab48e96804, 0x2ab6b32efa75579753b514c7a1, 0x17536407ad54d5567cd7655d5554e4a10854214, 0x2ab6b32efa75579753f14c7a1, 0x3332fba59930ceeb7555, 0xcaadaccb8ceabee514c7a1, 0x255514144821, 0x25914144821, 0x1501aa070,
0x423fd574ff74aa5d2f, 0x2591406821, 0x4000ea4aa82aba6e150d467, 0x12aa8aaa34121, 0x255515404121, 0x436b32f2ad555931aa3d2f, 0x32701555, 0x86d665e55aaab26b0d47a1, 0x80029b5559735d3aabce81593cbbf, 0xaabccf92770a86b6592b, 0x20b01e482, 0x2bbaa90101d5775777edc1c54,
0x25551414121, 0x2591414121, 0x4201fa4afe16b, 0x2591401a1, 0x33ae2d4f72a31cc7a1, 0x129a78d463821, 0x129a78d44821, 0x3ae2d4f7a31cc7a1, 0x75c207642e31cc7a1, 0x3ae2d4f6ee514c7a1, 0x129a79c4821, 0x1015040ce7,
0x95a1d121c32f, 0x12997a243861, 0x25356409fe822ddf, 0x129a79c121, 0x1d716a7b7be4ba1, 0x3ae3a4f7651cba1, 0x95c72a836714a7, 0x129a787821, 0x94d3c60db4, 0x129a78c1a1, 0x129a781e1, 0x176b99e5af56da646e6f212ad,
0x33ae12df6ca3247a1, 0x25341460e1, 0x3ae2d4ab36517a1, 0x25340e0e1, 0x4d28eca51c7a1, 0x2548e76c914a7, 0x2e138e76c9127, 0x253401a1, 0x20251813e1, 0x10ac8240, 0x169a153c89bf2f, 0xd94b08126,
0x6c7854e312b61, 0x6c4b854e313e1, 0xb452ace313e1, 0x168a36803e1, 0xd8970a94a240, 0xb453c913e1, 0x2391d6002, 0x2685674a95374f61, 0x8da0a3495eb61, 0x809547e0a5eb61, 0x2025a802b61, 0x2025a803e1,
0x2027803e1, 0x6c7854e324b61, 0x94b04165, 0x6c7854e3247a1, 0x6c7854a51b61, 0x6c78549247a1, 0x6c7854e24cb61, 0x4a5943cab21, 0x23c8e74d48a559b4, 0x84adf03, 0x2025a9c4821, 0x1012c3d054a761,
0x2025a87821, 0x1012d46b20f61, 0x125361, 0x1012d4e1f61, 0x10212d61cfa1, 0x2025a8d64021, 0x475c83752867d2f, 0x1012d46a092f, 0x4201fb921ddf, 0x10000000003da358547504f4, 0x1012d4e092f, 0x2025a9c121,
0x1d02b7e33eee9cfa1, 0x5d208042f6159379c9c380, 0x417410ad833aae30fa1, 0x2025a80b61, 0x6ca58433cfa1, 0x200000000184703908001, 0x2025a81e1, 0x4aa3943cba1, 0x1bf1849ba633b2f, 0x23055a02, 0x1013f6c63821, 0x20279c63821,
0x1505d6602, 0x1013f6e40821, 0x46d19a7f2514aa5, 0x292a4a9f7bff, 0x20279c4821, 0x52dd582a77b283, 0x202787821, 0x95401cfa1, 0x10556602, 0x20279e4021, 0x8fc3e083, 0x20279c121,
0x1768003ad82b32a16b9eca6, 0x202781e1, 0x6ca59ca247e1, 0x4268cf6af207e1, 0x230a5040be1, 0x3668cf772047e1, 0x4763cf76247e1, 0x134a0a247e1, 0x2020a247e1, 0x4763cf7e046be1, 0xd9404157e1, 0x2020347e1,
0x20420a1ba1, 0x13c62d5a1821, 0x83f0549efa1, 0x4d295cff614a7, 0x2022ee40821, 0x1342a571d6181, 0x80000000d70b94a61ceebff, 0x2022ece1821, 0x134c62dec1821, 0x134a2ec4821, 0x24cea55ef76, 0x42ea47fa55503a1,
0x23fdd54ce9555a63d6b, 0x85200fbf2, 0x4f7d31a8095995, 0x1011762412f, 0x2022ec4821, 0x2025ac4821, 0x404144821, 0x94b040fa1, 0x404581821, 0x408406821, 0x404b01821, 0x40406821,
0x13d8082, 0x21096503, 0x1012d6092f, 0x5a3701c1fd9b1b, 0x150ba6f9d30e46b7a15, 0x2020a092f, 0x800000000367541d1f9becfba9415995, 0x40414121, 0x408401a1, 0x800000000247636842309eafb4, 0x404b0061, 0x40401a1,
0x332a0c82fa08e77aa1, 0x5a12d740be1, 0x9e4a2a83a2c2b61, 0x3b72152854a76f51bacc0, 0x1db90a84aa53b9db51974c0, 0x32532532ae350c2f, 0x199095553a7ad5187e1, 0x13a8d594803, 0x1990955ba7ad5187e1, 0x321509fa3b50c7e1, 0x25504131d23, 0x642a13f410c7e1,
0xac8c52a745902b, 0x826eaa8007, 0x321509fa3b7087e1, 0x858ab20e06432d2, 0x80000a2f53a03c32a92, 0x40c8c3eb641c08a92, 0x85b4040172d2, 0x2550554628032d2, 0x40c842ddd2ccdb664204baa92, 0x10b13b3aab2e8032a92, 0x642a13f461087e1, 0x642a13f40c7e1,
0xde80ad9f541c0, 0x64a13f410c7e1, 0x1bd9f2d4ba5084de7e1, 0x64a13f40c7e1, 0x5a13f40c7e1, 0xbc22c0c7e1, 0x422c0c7e1, 0xaaee4d05f408c0, 0x5f6e635975d641084c0, 0x3229557ea516ea1, 0x2292fb670c7e1, 0xcabcaf54f7b210214d,
0x1b59fb721047e1, 0x2292fb6247e1, 0xbd41361be1, 0x453f40c7e1, 0x13b8b5b381c0, 0x5e31c8c21b554a5741, 0xea80ebb00, 0x4f31ac21b554a57c0, 0x22c0c7e1, 0x2508770aff2f, 0x9604fa3f2f, 0x292eabcfad4aab,
0x4a13c3c7e1, 0xda8405bb4fe1, 0x9421c1c7e1, 0x4a12de40fe1, 0x4a149a247e1, 0x9420a247e1, 0x9420347e1, 0x453e41c7e1, 0x8a4980c7e1, 0x24aaebf4ed6ab, 0x450fe70c7e1, 0x40940806,
0x239064a247e1, 0x8148ea7722461f, 0x1152ff123f2f, 0xbc61f2905a70, 0x450fe247e1, 0x8a1c1c7e1, 0x11e6c147e1, 0x453cd0c7e1, 0x453c3c7e1, 0x8134f2b22461f, 0x8a0347e1, 0x13e41c7e1,
0x87f123f2f, 0xb5c01ad3db, 0x21c1c7e1, 0x13c3c7e1, 0x966433ca808c0, 0x20347e1, 0x5e03f1aa5d6b, 0x2b284383821, 0x4c9080ea5, 0x15996819685a9d1db, 0x1284383821, 0x114383821,
0x4383821, 0x22a8e1b18ed52f, 0x22961b12d52cb, 0xac7208ecf6995f7d3, 0x452c362412cb, 0x114fdb12d52cb, 0x27534f3b6760b63b, 0xdad807481, 0x8f9555508e0a5552a5d956, 0x22c2907ca5326, 0x229fb62412cb, 0x12774c3e5364236,
0x2b7dee9c9ca04a612c, 0x1577021595907a05d95956, 0xbc385555641ea5764a1d95956, 0x10aa8a9555503e45d95956, 0x42000fd2bc04, 0x1055bfb6aa13df1aeccca945d95956, 0x94d2ce83d002, 0x12a41994eec87080404, 0x235956ccaaeaeecf93323d2bc04, 0x453f40c12f, 0x453c3c12f, 0x8a787821,
0x8a586c4821, 0x172a8cbbb59d04fbaab, 0x40001812545529ca000, 0x40308f082086, 0x2b0b5529c2ad6aa4d4c, 0x4517625aa1, 0x200aaaaae9c2aaa54aaa4d4c, 0x42aaaa2985555fec7f7eba149c, 0x10c0d182ad3, 0x2aaaae085555e5dab69d50ee9c, 0x8070ac80791426, 0x8a2ec4821,
0x92935d792a42a91ff, 0x114581821, 0x8a580cf61, 0x114b01821, 0xbc02ba025d2f, 0x1918404a3d0, 0x54a51ab227492b, 0x5e015913a5d92b, 0x11406821, 0x25061002, 0x84581821, 0x4581821,
0x4a04821, 0x8321a174a6e3, 0x2b2aa10a76a0253756b, 0xdadbc08081, 0x4123aca7, 0x13c3cf61, 0x102287e41422aab, 0x2034f61, 0x406821, 0x458061, 0x1914a70061, 0x956dd4a93585,
0x1914a500a1, 0x1017d0282, 0x134a0121, 0xb4a0121, 0x29284c6a01850, 0x4a0121, 0x13cce9fa4c0f6f3aa32, 0x13cce98bb6104ddf6, 0xcce8401a1, 0x19285200a1, 0x2a4866d75fa485, 0x1928401a1,
0x4e697bc869152612c, 0x191400761, 0xc8a90052cb, 0xc8a90052f, 0xc8a00d2f, 0x155b18dc53ba8aa5b6, 0xac2a6b, 0x191401a1, 0x11401a1, 0x4200d6b, 0x8400761, 0xe84a006f69c,
0x1d7b2cac34a82d57c, 0xbc752942a934a3, 0xe8401a1, 0x74506a82d597, 0x8401a1, 0xe84a00b55320b, 0x401a1, 0x199df04d9e1f, 0x74b3845dd505, 0x200f7fe72a755975255fde6a35, 0x1707280ea500, 0x946a92af63bb578b48c6e3,
0x2000000000cb25b5c8b05b61, 0x21492a921555, 0x2597f00d55bab2a73, 0xeaae9554692ea55336f2b32, 0x112aa6854aa03a4baa92, 0x11326854aa03a4baa92, 0x81abaa5500d533ab2a92, 0x740efd0007a92, 0x12c9450305cf61, 0x333a7a7030ce1f, 0x100000000073b2514204d373a152d, 0x2000000000cb25b5c8b0d761,
0x12c945031cf61, 0x66745031d321, 0x197f16495502992f, 0x12c9459160b821, 0x25928a060b821, 0x197f164d502992f, 0x134e15b, 0x197f164d5029957, 0x25928a063821, 0x667450514f61, 0x33bfe2ccd9ca6d753bd54d, 0x12c9459004f61,
0x2597f30dcb50c82d2f, 0x24fde843193eae3, 0x12c945024f61, 0x333be7022525, 0x325164950a992f, 0x12c94593412821, 0x12c945905b821, 0x25928b200821, 0x25928a04821, 0x12aaaaa9a69293df2cb, 0x1f050803c216, 0x46a95556460ac9aa02,
0x1018401faa16, 0x4aab363c8b05b61, 0x41c2aa481eb2a192, 0x255d539c0c6e55957936, 0x11aafeb26e617bc9aa02, 0x8d6c9b99efe51f9554ec21, 0x96640c8b1cf61, 0x66c01e1555, 0x4096654e7713202, 0x12ccab84ee355b7a63d, 0x4b32ae3b8d052b61, 0x11aa5599308ae66ab52393,
0x12cc810305c6b61, 0x2000787b6e9555554e0a8190954, 0x400002f4aaaaaa73ba863551c36, 0x21b654ed5551200, 0x8635556d9006, 0x742acaa9a0604, 0x494c8299782000, 0x408c0e654e7701292, 0x96654d031c6b61, 0x23c9d4c239fcaa1d92ab, 0x12cc81031c6b61, 0xaa752d594acac50284,
0xe9555554e7752cb56fd5a16, 0x9555556f4eea596adf8216, 0x1003caaac1503202, 0x955655d74eead6ad92e16, 0x25559571dc16f9a761, 0x2a1bca90e85d53b76, 0x4a69520b73b76, 0x12cc81031cf61, 0xa6c5b86a16ea1, 0xcbe8f33648e7ef61, 0x4b3a6c8c91c2f61, 0x8406a3543,
0x2597771e4a393ef61, 0xa95469b9da6cfd0ddf, 0x4b3a6c8b1c2f61, 0xb80692f, 0x40006c2e53ccc956161, 0x9a537c0054d000, 0x4b3a6c8c91cf61, 0x46eee00d5f2ad, 0x2ba587ca876d40cb5bb2aaa6, 0x4b3a6c8b1cf61, 0x55542ccd878421, 0x2000000b05fa95474802a140,
0x202f4a68cf906a02, 0x5a02c954748004, 0x25000497640fa56, 0x8000002c2c3927ab32755993994aa8ba56, 0x80003a5556d51416, 0x40000070a1be39230be6c29525640, 0x10ba02117400186, 0x2f24aa048cf906a02, 0x10007d58565640faa16, 0x9644c8c91c2f61, 0x2006aeaf8b6ab3a5504f32b61, 0x4009555957916d567475066b61,
0xefa8b732b23a8b32b61, 0x4b26ab23c9470ef61, 0x41caaba356e9aa02, 0x150aaae8d5ba4aa93aa6, 0x895599597ab52a6, 0x96424aa8b1c2f61, 0x839555ead12a02, 0x202fd0007a92]

private def out21 := words21.map unpack

private def export21 : Nat := 0xe230262898400008111204008056004001205026018a040080102000800040001002080003000440044481220004214142a00000800440000800881000084000

private def history22 := pick out21 export21 ++ history21

private def mask21 : Nat := 0x2001200120012001200100000000000120000000000100000000000100002080000020012000200120000000007bcf200000008f448800571000201d420075c44008400044350918000400390075708f28104390061c14520001ab002c017001118512670050584254000810007062b00060014028208041f081427404800070890002000159a00140d030868975a168ed7def3b61234ad0ffdf5fb5a2686b708000748362df7ff800758162e9fef80000001214b8030c3c087742f28e35004085766c3ee2d076105c0000a04100400480000b068502085c0100b0485469f04702880080025b0549680000002dd0568680000802344da761058410480ec04408e000011b0000a0603234fbbdfcfda3a92cde6efcf5968a30c7e7ac01150707fb9c3874a004002a70040000000300040008000a68000000080cc1e06b6ee400466000a401e9f38aaf500860008000208200020000040504804842100280204148d020000000000040c000c07800000208081000a8002000001000800018c1086062051ef408a400018470004000802000048400101c000029c41000294504000002000040010000000000000001080bc0000000400010409d10001989162010840080200215034008136009010500201001004302000004000c402002010004100010000000280808040027ffa96595041393080082000002a1030a244523d4b03f5608445015c746ca08040289963f61000000000008000000000200044140018197200501002000400421104a10014000b80080000008100282005041007f4508e400000028000001b82000005b000600808040000000040009100040010b00400200000230003102280800800020e830602001e060057104724102204808e00822226980311914d77d6eda7f7b0420ab7b1c08f784000000050080e8fa0247880200242c10000033ec8bcfff7fffffffea7c85e8f3fb4

private def hints21 : List Nat := [
0x2514aa59d10bf4, 0x33ae7dbc02ca9d3d50b2c2, 0xce89c14a294508b517b4a, 0xc9f42b1, 0x1219124a8e048d83b, 0x16182e, 0x2f15c64e4182ec, 0x7a80ed3a095, 0x5022584acb6, 0x1a503445665a8ea52, 0x24543e0f93a280, 0x1a4851,
0x1c96c, 0x650c530261b2c, 0x4bfa38e3c4b0fa, 0x2444869150fd1c, 0x50024c47cc8, 0x30b5c647c111e9, 0x16f09c5b8de2b0bfd, 0x8a8048a9, 0x2e36800b01c027, 0x10295031862, 0x400683666732ae69092, 0xb0475d27219,
0x37d68c004a5486, 0x6173d4692c8, 0x33393994d919a51f, 0xb34123fd, 0x94128cf3, 0x2716dbfd, 0xced875bcb6c063ee, 0x29e280720a05c128b, 0xcf200f709d244, 0x13c4f22de, 0x14a6fa0045974cd6d86c98, 0x2ed3786a558a1035887,
0xa90b430a, 0xbb632a354baf2, 0x1285358acb20ba3fa, 0x12824f468fd0ea140, 0x958b21bb, 0x4f9748cfd36, 0xb756f1e5, 0x1282ac4aab2d653f4, 0x59604278ac0, 0x38250bcb7884265330c, 0x9555227c614c68ccc6a, 0xcf4a0,
0xb45d7, 0xb75668b3, 0xb7566c45, 0x58660dfd082, 0xb8d702e2be310e40ae9, 0x2554f82e0ccc67, 0x5c6b81715f4, 0x171ae05c510a22ad7, 0xc04c50fb603, 0x24f43c799854e8, 0x260a5d7923735a99938250, 0x13052f158ba2f2,
0x5e4bd8ab20f2e86995ebfc, 0x15b2c258701e002b1, 0xab15e427, 0xf76fee52934cec3d75481, 0x9f2e9250, 0x794ef09c, 0x130b8ef8ae93d49a5671ed, 0x11fa42b07, 0x2fa4e1, 0x190b091cf4aa390a5, 0x13f21d, 0x710e10e6493,
0x1c6281b0354a7b44e8a364, 0x947291cb98e, 0xdbdb229a, 0x3c6731dc49a, 0x1906518f9536f21dc16e, 0x1eab6fc849d1aa01c, 0xaa927aad8087fd05309, 0xc4988315612c78be90c, 0x14e70ac8, 0x93d568a417d4a8e5309, 0x127aad554c91841ff, 0x28968c73,
0x1026021aa27d0d5f42cd, 0x25c4c4f18ccb1164976, 0x55b8bf3166514995a95307, 0x169ada86a350b5149, 0xbad75230, 0x55aaa974e6b868334df9aa, 0x49eab555403cd62fd7b66d, 0x648c8c5da5025ea0900069, 0x5eaa9137b0a, 0x6066162c8a2, 0x718d75c2c97, 0xbc97b28988eaf44c530,
0xd25a38b1, 0x126e4fbb4, 0x52797cf7053cc9, 0x34a6977c131a94b48, 0xf7a692825147e67cddd36, 0x53d36d296563d1, 0x78ae504926b, 0x1313b084316, 0x911212aa54b6d, 0x2f65e9a3c2d818, 0x4f89b9881aa5266c50d856, 0xd8a1b56c1592f1aa,
0x293640c8757310, 0xbc97aa8a, 0x2efa2ea49b0, 0x3606c6a4a7f, 0x103c0317d9ad748ed, 0x89514174974, 0x178b917c5ab, 0x35e07bd82a2b600bb, 0x2ec28b20e25b00, 0x2884e3f2, 0x11960089c, 0x3e95590894eab4,
0x143e292fd, 0xe2dc327e, 0xbdb168588268eb63, 0x3fd9bb370f32ee, 0x1f347504b63, 0xdd0d79aa49b, 0xd51aad1f, 0x4de93cb2424de4c345f21a, 0x49eb11628b9, 0x256dbca337a943, 0xd79ac29c, 0x1a59c58c193aee9da05d,
0x1b0f06, 0x327c21b008e3e2855b6975, 0x5f8c44de707, 0x10c217311, 0x4469a4c424c718a49393ba, 0x77a2794924c, 0xefddd49c, 0x6224f09d, 0x146a8f3d3, 0x1349f131cf59e8273, 0x4aba3c251e8273, 0xf41e98ee,
0x12828458e83e80abd, 0xc3186cf8, 0xdbcbf176c17, 0x297a6c47af99d0921, 0xec9e0d28, 0x16230f0dac45868c9, 0xdbcbbe7f4855c2bc04641c, 0x14ce8077cbe, 0x12de5e3dd, 0x91adf9bb268, 0x39f74523e48376, 0xa6292892,
0x14ce8077ccc, 0x73a7c52464937c, 0x3c177ba5a4eb8b, 0xab4672aa1b013dcd8f4, 0x3c177b27e4eb8b, 0xd8db26eb]

private def tags21 : Nat := 0xd41d74b88448f8195c000e00b2d280404068582b150c9d0a80102202a428542813fb4a00020864684205a92b21042841c0804800004e40884ad2825b7089c4a9

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid21 : mixedBlock 11 (pick history21 mask21) out21 tags21 hints21 = true := by decide +kernel

private theorem good22 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history22 :=
  extendExport a 11 mask21 export21 history21 out21 tags21 hints21 (good21 a hs) valid21

private def words22 : List Nat := [
0xa85554ec18ca350ab61, 0x4000001ca1d6042159d2c56a9415dd2, 0x2020ea1d54004, 0x4000001e742c3eaaeaaae8d5422b549d5dd2, 0x137004a85554edf5542d1faa855dd2, 0x96424c8b1c2f61, 0x9644c8b1c2f61, 0x5d6151b24843c1002, 0x1000001eefd51b26986af2aaa19b955755971aa8eeaa51d, 0x9542dcd5057c3a4c82aa500, 0xbd94c35cd073291aab83640, 0x4000007b9602607b555555959b99755971aa946eaa51d,
0x2000003ddfaa34386af2aaa19b955755971aa8eeaa51d, 0x25080ac72a80b552a5540, 0x4000007b96a35404b6aaaaa19b955755971aa946eaa51d, 0x5cb91a0c2ac84999725365d, 0x2ef5b030a0a8eb20aa82aa02, 0x1959b559508d54671a87eab61, 0x7ede9481, 0x1959b559508e464a87eab61, 0x1959b55928e464a87eab61, 0x9644c8b1cf61, 0x9a1481b3aaa13c14aa8b32a92, 0x8ec01004d55556556421559fb584e92,
0x1342924f7e80173a92, 0x964c3ac91c26b61, 0x1036754a05933a92, 0x8ec0004d55556556421559fb584e92, 0x2685204ee80173a92, 0x23b007866aaaaab2a92aca576c2174fb, 0x25935d5d3b94951842e3b, 0x2b32aa776abe76a6ea55aa8c73a2c, 0x6754a05933a92, 0xfd801ff755edf742155992933a2c, 0x1b0804c0f754fee5dedc2a50a933a2c, 0x1b00415a6b66ab2ef6e155990a933a2c,
0x1b004c0f754fee5dedc2a50a933a2c, 0x11a47a4ccebc017406c, 0x100415a6aae6ab2ef6e15d90a933a2c, 0x740a8d05495e09a04, 0x2348c04154aa11ac842bad2640c, 0x232d4682eea846b210a9204, 0x964d6cd776dca4a8c273662c, 0x40000015e002c9aaaaaeac842aa0aa8c273a2c, 0xc81a780d4d000, 0x23b0aea8d05d086b210ae802, 0x4b26b2abbb6e1538d46139d5dc, 0x3b23838554354895514a6,
0xfa4e341542aa72a5590895514a6, 0x47610a8d05d086b210ae802, 0x3e78d05599553952ac842ba95514a6, 0x2b21f1c864a02faaaa864215594aa8b3a50c, 0xf8160a59355555dd085752aabb9d77c, 0xf801e5935555595d085752aabb9d77c, 0x11a46a341542aa72a5692191a4, 0x19b080cf069970a994a15244c, 0x13c00566554e5765dedc2bb215514aa0c, 0x2348f428072ab0ac86136424, 0x7410e86350d09e1083424, 0x54908159501f4e1590c2a04,
0x54326aaab32ef6e15d90aa8b3aa0c, 0x1590f8e4325016d555543217b5d4aa8b3a50c, 0x4b26babbb6e52546139b35dc, 0x46750a96353543a1e4002, 0x4b26aaaabbb6e52547aa73ae32, 0x54326aaab32ef6e15d4aa8b3aa0c, 0x55764d55543b6e15254339d52ec, 0x8004a5fab3afd0292, 0x400d5eef85677560c5, 0x964c3ac91c2f61, 0x1959d3b802caccbbbacc33e3c833aa4, 0x4bb7ae00b2b33a1ddaf8ef939b3575c,
0x1d0006566743b575f194739d575c, 0x4b2766d891c2f61, 0xaaeada8676e35978d4272ee3b, 0x4bb263010084fb75902f939d575c, 0x4bba100ddfd082b6a32a53aa52, 0xe8012b32eaaadb5355f194739d575c, 0x800032546168a92, 0x800aab32eaaadb5355f1c739db5c, 0x1f53c1281, 0x964c3d891c2f61, 0x2abaaa76eb3faa6e19793ee6, 0xaaeada8676ee1978d4272ee3b,
0x2000b32aa6aa155db5373970da73df3c, 0x3a000c326ab33ef6a6f6e1ac8433a2c, 0x46971400a4e567566dc2e72955504a2c, 0x12c9aacacaeda9bdbdb5459d77c, 0x55754a0919c73a6, 0x234b803426aab2b2b36ef6f6955504a2c, 0x4639595010199086b2108144c, 0x5f5dfd400a1935599959085c355504aa0c, 0x8d613c6033210d6421002, 0x46b50d014c9aacaeac842e3aa833a2c, 0x3ab500164d56556564217b4aaa833aa0c, 0x4b26ab2bbb6ef6e3a8673a2c,
0x12c987031c2f61, 0x5401ee674d, 0x155531f45793ef61, 0x95554a380eee12ad, 0x565e7729204, 0x2a1959067092973bfcb, 0x155d55537d46519caeef61, 0x4b2a7a3ba8902ef61, 0xa9c71c212ad, 0x12c89031c2f61, 0x2550a9e0031, 0x5fe4c381925f7,
0x94a1da9d80eb91, 0xa4dd2bdbc9d9f52b, 0x1707e82e85eccef6a6f7210a933aa0c, 0x800000b1a5f40403952b854dc732159086424, 0x2b23f5d0a03a1a4a085044c, 0xaa7420202903c206, 0x4b265184ea4933a6, 0x4b2650cae4a8b3a6, 0x65de0015559557b70a42aa2933a2c, 0x4b2650cea4933a6, 0x4b261cea4933a6, 0x4b261d64933a6,
0x3b2af60ebd833cd431, 0x1529400b726, 0x1000000774b800b6aaaa54855415518e6, 0x540642aceb, 0x942c0012e802, 0x2000001af000964d564a90a8aab725759f4b, 0x1000000774b800b6aaaa5485455518e6, 0x3af615d00559086b210ae802, 0x2ef034b6b506797755aabf83ab, 0x964c39d4e303a3b, 0x2000003e5d2e001eb210aac802, 0x964c39d4903a3b,
0x4000001dd2fa001cac8dedded7642a0424, 0x290ae852c3496d0a4206, 0x1b0000e590f200, 0x75aba0057401c06, 0x1d6ae85d0ba109e10a406, 0x1485742e8577496d0a42504, 0x2a48400db80001, 0x2000001ab5d01010ccbe85ded4dd5d21508f1c, 0x320ae815d4a8d534b2af0af86ba4, 0x964c709d4903a6, 0x20014b272a919d4e31a6, 0xcbfc9b800aa72c842aa0abde6,
0xacb4a00206b2002d4, 0x65d2005abcaaa85215155fb726, 0x1975a80342e10c842a2aaacf26, 0x125560026415000, 0xa4ad00943a0d6425000, 0x1d02102095a10d6425000, 0x1975a800742e0c842a2abcf26, 0xaca64202095a10d64215000, 0x52a0bb48108f2106406, 0x964c39d4903a6, 0x2a13543b2db067ab1, 0x3b3a6cac71,
0x6740d91, 0xbcb5421270c1e4002, 0x5e43aabaa04b0d555654b909211326, 0x2000003e5ceaa01aaaab2aa721d48cca150b26, 0xa42ba023df4721555908cf64a04, 0xcbad43469becc9aaeaacc8467b250b26, 0x4000194d2aa80003, 0x964c3ac903a6, 0xa44b84b33d21, 0x801cb261ceb1933a6, 0x3a1dd90010359086412d4, 0x2928d3c34a8ea9092aa500,
0x77e6540252a390c84320aa9477254, 0x1003964c39d6303a6, 0xbac200210baa56421002, 0x3a10cc808fb486b210cc802, 0x54001841caa803, 0xdbd857407da6c32b210bd802, 0x921912093211e421002, 0x14a8416301e4002, 0x9b842ba0208ab210d6421002, 0x13394593ee44a97212a900, 0x964c39d6303a6, 0x100025790faeacc8434c4,
0x2000aeaa193b85c70f4c71, 0x5426a846e9b1326, 0x100055955350c2e171debeb26, 0x9bbdfb81af343a3cc9802, 0xc8543a04f0c0d6421002, 0x26eefd001085d432b210b807, 0x5a003a8b552801, 0x9bba5f40792a1d4baacc803, 0x841e08aab3231babb8e04, 0x9b842ba09915665547484321548a6, 0x15904202093210d6421002, 0x94a71218108f210864a04,
0xbbac09915665547484321548a6, 0x964c39cd03a6, 0x12c9870303a6, 0x12c987031a6, 0x96449cd1a6, 0x12c89031a6, 0x96c39cd0ee6, 0xae458e4102b26, 0x2e74e84af50326, 0x2e072fef50fa1, 0x12809d4902b26, 0x86ed51320b543,
0x6c32b40256d, 0x45a820b55684, 0x800820955684, 0x3649c908084, 0x4000000b3404b2a00f684, 0x96c39d6411a6, 0x96c39d491a6, 0x96c39cd1a6, 0x12acc82b32b5f05eee6, 0x12809cd0ee6, 0x2ee6ccac10b26, 0x177317fef50326,
0x12809cd1a6, 0xad54b084e410ee6, 0x15b404150633d, 0x95d4048da6efa0, 0xa432aa3c1a16, 0x14bdeab664609f2e6, 0x4aae1e4720a972e6, 0x955c3c8e41506e6, 0x955c3c8e410ee6, 0x96c3c8e410ee6, 0xad40662a8fa6ae0b, 0x96c3cac10ee6,
0x5c1cc8edea0c21, 0x4aea3a54518e4b2e6, 0x96c3c8c9506e6, 0x96c3c8c90ee6, 0x56a3eec7506e6, 0x96c3c8b0ee6, 0x925dd095ea02, 0x5f65dd5f73b79f2e6, 0x124baa92bdbe764d, 0x96c3ac918ae6, 0x96c3ac90ee6, 0x4ae7eb8f5ea02,
0x100000d78f6a3f83e6, 0x572b058d296d, 0x96c3819f2e6, 0x9250b22fc673, 0x12d87030ee6, 0x10c921c21, 0x5dc2ac90ee6, 0x2559935ae31f8ae6, 0x1770b259d1a97e6, 0x1280c8b506e6, 0x250103506e6, 0xbb850c1702e6,
0x1280c8b0ee6, 0x1064bafb97b932e6, 0x2501030ee6, 0x1280ae411966, 0x1280ac95126, 0x1280ae411a6, 0x1019b9b1653f26, 0x2e7ea975e3051, 0xae8c1604, 0x9740ef1, 0x1280ac91a6, 0x2501031a6,
0x250031a6, 0x12c8991961421, 0x54f218b32e6, 0xae41a9e43142e6, 0xae41ae43142e6, 0x1280a9e40ee6, 0x80000000024ae2c33cbad4aa616, 0x170416a083, 0x1280ae40ee6, 0x109ba98c128364, 0x11d8020ad355555999b70aacdadac33e6, 0x4a925252ab,
0x47615d300359086b210ae802, 0x8ec010569aaaaec8d4fcd77d5cb9975b4b, 0x40048d554353f53b3785473a35, 0x2348c041542ab6a570a9b861916424, 0x11aa078040e802, 0x1525754680421bbda985764206, 0x36150d0085d746f6a61559909b3a50c, 0x11acfc04035d3bdacda421424, 0x12c92151ae8ffcb6ee6, 0x23b004155272aaa19f3f357534b82b5b7, 0xac8191a341e41002, 0xafa46020aa1553952ac8433321916424,
0x25912a75aff942e35, 0x1fb0a8680664cabef6a61559909b3a2c, 0x2bad59551a0ba10f4215000, 0x25919c2a755fe82ee35, 0x23b00415a6aaaab3336e1551adac33e6, 0x57cb0105599553952ac842ab321916424, 0x4b2254eb5f0c2e35, 0x4b24854eff0c2e35, 0x23480c035d2cdb85566fe476f3e6, 0x476108082ac85f42b210aac802, 0x13980c035d28dc2ab372f2f3b27ee6, 0x25912a357ff942e35,
0x25912a77ff942e35, 0x118160aa9355552cdb85566fe75c33e6, 0x4b2254eff0c2e35, 0x118160aa935d2cdb85566fe476f3e6, 0xe87656540e85d950eb212a4a02, 0xa5d46e85d95d93954c84a9d914ba0, 0x25912a77ff942e6, 0x4b2254eff0c2e6, 0xe821498ed0b3361dbff7b264feea52, 0x75ec21011eea9355999590f9ae8402, 0x1b0014b27ab3a9f35b1c967eea4, 0x5642a159013206a92a806,
0x3bad950aaa2541c0e802, 0x800000eb2159d90101949aeeaaa4ab21a194c, 0x23398017272aaa14fb8ee67caafaa0c, 0xebdea8412ea9acb6124cc802, 0x2300039395593e9856e6e5cfcabae6, 0x1590320240d641002, 0x11df80c02139590c87cd7432026, 0x8c00f2c9864330adcdccf942e6, 0x1fbf7003e56429f35d7b93a462c, 0xc84332265eb90e42aad08242c, 0x1f18000a46a6803, 0xfdaea8680caa8e5657521997b9395462c,
0x1fb59550d00d5555575215597b939546a0c, 0x4b600806aaaaaa7d30adcdcb84abae6, 0x65efdf4003959d590f9ae802, 0x400f2c9864330adcdccf942e6, 0x75a551a001ed04, 0x75a5051a01ed04, 0x8d25712a2c555593d54390baa4, 0xebdea86525d517693094e6f26ba97907, 0x8ec01004d55564fa615b1cbf9c2e6, 0x11df80c021355590c87cd5b2026, 0x8ec010569aaaac86615b1cbf9c2e6, 0x214e82c303686521d04,
0x32f6b6e007caceaa7cd7421d04, 0x92100f60e4c806, 0x32150ae8059035486521d04, 0xc9754ed435bd5e06d0821d04, 0xa4a1ef00d4d000, 0x5b276a1ad5ebbea9006d0424, 0xc856554ec04055361d54855a1d0424, 0x642b2aba0202a9b0eaa7cd5a1d0424, 0xc85742b1dc493aa14855642d04, 0x252c0415eaaaaab3fa7e6b63973d1c1, 0xcbdfbe8006aab3ab21f35000, 0x292b40f7d06b212e802,
0x9644a8d4d0c2e6, 0x405b25b9396a71, 0x3a1d55d0109486a92e802, 0xa8d54940b61b, 0xbcb5655541ca1aee8eb201684, 0x3210aaca839c151eb22b402, 0x2eaa1d555951a02bbae995915a1684, 0x9644a9cd0c2e6, 0x2348017272abb29f35b30c9ec36ea4, 0x8c0005235343d20, 0x1590664042526aa195bff35b31e56ae95, 0x460007272ab2b29f35b30c9ec36ea4,
0x2007964f564330ad8e4f76a76e6, 0x5c06c010cc802, 0x2dd002d272cea803, 0x57c0b004d55564fa6155730cbf9c2e6, 0x40b004d5664fa615b5bad9c2e6, 0x2be0582b4d55564be615b1cbf9c2e6, 0x1003cb26190cc2b6bb042e6, 0x565aaba0212bb23c84ba1baa52, 0xbaa87555654680a8f5915a3452, 0x9644a9c3c2e6, 0x4a000000184dcab20a1ab27954a950ca9aa0c, 0x3273239a96c1142e6,
0x9644ac3c2e6, 0x21dd9d590a08206052ad04, 0x15ddd55dd283a17741c2a956b426, 0x21dd9341e308605a1d282, 0x9644ac1ee6, 0xaca5aa03, 0xbcf8bab76d50b6, 0x4b67cc8de02e6, 0x4a1daec10ae6, 0x17907ab76d59036, 0x96c3c8c1ee6, 0x17907ab76d50b6,
0x95c1cc8ecba28421, 0x1280c8c1ee6, 0x1280ac1ee6, 0x3e0d64ef50726, 0x2000000000906654005a0f, 0x940572f1e6, 0x2b51924ee8bee66, 0x3ad508080ee8be08424a6, 0x27e9427843b202, 0x207e9427843b202, 0x2000000729a02080001, 0x15a823d412a4,
0x2fae00090aec9c06, 0x80001e554f914156, 0x8000b0ac86113b20, 0x96c3ae41a6, 0x1280ae41a6, 0x4055ad0726, 0x152aa855c581, 0x1000000000a935675542a033eb1, 0x9644ac71e6, 0xa808cb0726, 0x1000b4bd654a0fd6, 0x55255900ba06a92a806,
0x925078606dd004, 0x2000002dbb3a020206dd004, 0x2000002f425590100354ecab9802, 0x4b3a6a9f4126, 0x82aa4d765ebf366970726, 0x152d86aa5550ceec8a2ed, 0x1d5d2ac852f4e06d0c806, 0x1d5dd9590a58606d0c806, 0x2000002f5ef67404253f3aa90aac802, 0xbc8767540ebc303685a5d04, 0x4000004bc8566740404799d548554a5d04, 0xde81415526bb27951ad9dfbc9726,
0x1bd0282aa4d764f2a35b34bc9726, 0x82b4d5664f2a35b34bc9726, 0x12c00540b27eec7a73, 0x477277a174057756def6a615d730bc8fa73, 0x477277a17417756def6a61559730bc8fa73, 0x11dd9c2e82b4d564ef6a61559730bc8fa73, 0x1125809c01c504, 0x329067461ed, 0x64b25010090ac861282bb20, 0x743aaba094340f425000, 0x47608082b4d564ef6a35594bcb8b3a0, 0x194c84041faa47d0541ba4,
0x14856542e85d496d0a42504, 0xbdccaca8080a9547d0854a128ba4, 0xbddde8082ecaadaece842bb2128ba0c, 0xbd8565404054aabdd085542128ba4, 0x10014b248546ba383d4c, 0xacfeb84040757bdacda421520, 0x92b2a67ae800001, 0x800000b52565428d080001, 0x96490a9f470635, 0x17b0ae802e85d52b210ae802, 0x258082b4d564b36535dbf70726, 0xbcb9600ba1355d0c87cd740e6b1,
0x9644a9f470635, 0x4aa0074f82c6e03, 0x3ae538082b4d56665ded4c2bae6177244, 0xeb9cc617404355553854fae610baa33, 0x49300396490a9f450a6, 0xeb9d574104053233bda9854a1d0a6, 0x800096490a9f41235, 0x2aad28601f52a8314a1282b2a4, 0x134f0c0da1002, 0x2b76b26faa1682e9f3ad0c84504, 0x100396490a9f41235, 0x5ec2ba0202a555acbbda9855421282ba4,
0x96490a9f41235, 0x9644a9f41235, 0x82b4d5664f2a35b34be8f26, 0xa96c351293543, 0x9644a8d74126, 0xe95a0a34000f4a0, 0x404013555555db97f535734fa84f273, 0x80266e54336a153b3b3d70726, 0xacb54201332aa3c84ba94832a4, 0x20000025e43aaba0202aaab2ab0c8466af61133a0, 0x9644a9f4126, 0x9baffaca80b419d087a10a82424,
0x12c895380a6, 0x12c89580a6, 0x12a8d5380a6, 0x25015380a6, 0xaa80e395, 0x2501580a6, 0x5e412a5c0ee6, 0x96640a8d12e6, 0x12c94501e6, 0x9644a8d12e6, 0x64150a4370aea4, 0x33363aa4370ae6,
0x95a1531e501, 0x9644ad816e6, 0x12ad86153572825041, 0x5da7720941b5f, 0x8000c23d5087c0424, 0xeb7434c180005, 0x1d73a8404148526a1595bf57005, 0x8355d5776e55df4370ae6, 0x200baaace8d5df4370ae6, 0x9644ab81ee6, 0x12c921500ae6, 0xeb9d402d54857647481baa52,
0x12c819500ae6, 0x118e42020210baa56421002, 0x3af610808fb9086b210cc802, 0x477670105dd5754ac84332e371e14, 0x3add0927ae40da1002, 0x3a159955d240206a90c806, 0x16e980c0355559d9bd55370d77e7aa4, 0x11ac2020210baa56421002, 0x168020ad35599d9bd553708dcb7e7aa4, 0xb820000b556e083, 0x14c94d281, 0x23bb0382eeaba8767c6f6e371654,
0x168020ad35599d9bd553708dcb7fea4, 0x743ba101206b210c806, 0x11de98c042527a559086641a4, 0x8ef4a020109aaaecacbcdce41a14, 0x2d00415a6ab33b36b2aa6e11b953e6, 0x20001d2f5554928e6, 0x4650382eeaba8767c6f6e370ae54, 0x203415a6ab33b36b2ba1d770ae6]

private def out22 := words22.map unpack

private def export22 : Nat := 0xe840162bb7000000000000000020000002000000000000000000000000029534002204000400b0000e0110041000040008020002000100000000000000040000

private def history23 := pick out22 export22 ++ history22

private def mask22 : Nat := 0x120010000200020092001000000000001000000000001200000000000000020800001200020002000000000000039c104208800bce818075f00000020000054c200000001000d0b0800000808007030031840c22005031042350a04801201376b804fdb144bbbfdc26b1f000533c580c8002022000020000020210000b0000060014012dbf9ec30010000300080112300c41003def58948127f95ec540340fc8028005481623b4bf80004006abf8168000000010470c30c4700440094c21047700400094c2184781c301b0830410000c380e8900010000838068018010425f07592800008027f07452a00088021307002b000cc03df66b5818a7000255bce550500802d92da3f17124808025c5460028a34dd0b68159282300724a4091407076b900000a004040a60000000040000800000510200000000000180804a02c000024403204050d1110a380a200080000000000202410c04000000c210008122410800000000d00000000008800080112021a04101001010000000008001b000000010000004441000000140000008800042000000404c082020c010000000000000040020000000000000000000001002000700000000100000000000000400408010000004040a7c08041000000000000001000300000004000000080008008a0000000000000002100c00277ea840f40210e098400000040003002000492320a182049786041000cb842c2524109444a400000800400a800848000000045000000015a20000000000d9bd330000001041011d4080000020043d7dff7100000000008008008008100000000000000e00050800104400200000c0802000000002a0000600000000010000000000000080080000280000400300044010020c08000110e0404930610830a10feebb7d3f8100a85814434204040f0000100d9fb800804c5d7ffff7ffffffc04037505080000000109010220c000f9fc4c89010001a0100

private def hints22 : List Nat := [
0x2f25e6c0d81418, 0x3a937ea297ebd0, 0x9412a5d4b9224c3b, 0x87913b49, 0xac3d809, 0x2e025e52ac, 0x15809092a614cc15, 0x784585ccb9572040, 0x10cc3d459, 0x37c5b, 0x57670cda46316a9f57ebd0, 0x4ea9f5d7bbc5ca7ed2539d,
0x2d5e82fd, 0x2d634151092bb179949, 0xbb179949, 0x1782f353104ce4895, 0x46e7949e17ebd0, 0x2de57670e38c72, 0xbf4a8bcf754ae0e13c4, 0x8a430c74, 0x1e610b4ca5260baf1, 0x8361747d, 0x9f5b8408eb2ae, 0x21705c,
0xab96c0a4, 0x8b10fb47, 0x83630bf6, 0x15436c6e8a8bca, 0x82105828, 0x119a266f287d13882, 0x10888033f964881501344, 0x35001916156, 0x350018151e3, 0x2aac184f1be040bb9473af, 0x314e788d, 0x80cf990c,
0xc4df589d, 0x866bd57b031, 0x27c4f390, 0xea5de88d, 0x4c82a2f25ed087, 0xea9d4a49, 0x4333583a17993e, 0x5f4bf580bdb, 0xf3782bc579c17, 0xc20ec, 0x1358cd2fd, 0x5ed099e408760253a08259,
0x1d6cc8f1a07, 0x3e869e81cad327, 0x78d931fd, 0xb7b9f, 0x108cd1108f6a81e44e3fb, 0xe29c0305, 0x1e4afc5fb046082f1, 0x5e2f05e424f, 0x24404, 0x830e09c41d7010cda06, 0x2754f73b4692e4, 0xde9be30e,
0x27c4f73ed734f8, 0x2778e8, 0x42d7e08e04936c, 0x101200239, 0x58ab195fb91, 0x5a0b45649e8, 0x5d0b9c4c1ee, 0xaa97186906a10ad5, 0x479c1388cd68e31f, 0x12086834b66, 0x2b847890310d959f238, 0x3827f0f833a3fb0e190914,
0x422543c89ca806b, 0x8f120620c3156, 0x4789011c9011f369, 0x7e8feb27, 0x8dd1ab6b, 0xc45f209d, 0x3ce60289, 0x6f31ea3baac, 0xb95761b8, 0x351d79ad, 0xf297e95137cbb175c17, 0x706a9c3985e590aeb1c,
0xb78e1a3b388022b5569, 0x1e6348dc2f0, 0x5597a0f65cda63, 0xb91cf9044ecee9dba57, 0x157c9f2f3, 0xc1942389, 0xf41e62cd, 0xebdd6ac3, 0x3867100422644ac32bfcfb, 0xba5753a9, 0x2c80d2, 0xbb179bc1,
0x79a26b2ee2ec9d92, 0x22644ac32c3cfb, 0xb95734d5, 0x3c485ae55ccc017dc21, 0x101594207, 0x2aaafe6f25b8683a870a4c, 0xc195ab89, 0xb997204e, 0xe09c5b06, 0x1e61b859abb0433c0, 0x7955f3c0038bb161bc6, 0xd4db009d,
0x16eaddb5d43c8e8b586c, 0x77cfc969, 0x2c658ee49caae7, 0x2d25a2e65cbaf7, 0x10ecb8c21, 0x38ab8ce1391, 0x27f71c2893f1dc, 0xad95991c, 0xadd5a1bd, 0x26c4e3496aa8644a346, 0x704e2164ba6fed8e143, 0x388021131daba47e90f42b,
0x102562e3dc4306, 0x1e63bcdc2f0, 0xbbd783ad, 0x5d9b96c017f3cc, 0x176af021039dd7a57, 0xbc2efbad, 0xb86f42e5b54600cd275, 0xb116713e, 0xfa98ba0b, 0xde822570a8951bcf, 0xf2842bb175baf, 0x55665020,
0xc393f99a37abf55a8bb, 0xf25e9a5f, 0x2ab0ee65820, 0x4833ae602e65caa2a6acd4, 0x3880215da864f27cecddfa, 0xb6585b70, 0xbb57813b, 0x5c2899bcdf460c6f6592b8, 0x42e80c2491c36d, 0x1b875ea914993f, 0xa115c184ac6ecefb951, 0x75d99a09,
0x3f87109b80b, 0x61da9302b0e23a, 0x1eb00c511ad09c, 0x4d4a222e2b4c9594207, 0x79852b05, 0xef1dba57, 0x2419d72754499a, 0x5cd3b27fa76, 0x5dabc09e626, 0x76977c62ee9dc24f, 0x4833ac8549d512f2a77b03, 0xd35c0ad6,
0xd19a3894, 0x46876e31774bb97893c]

private def tags22 : Nat := 0x26b6039310828902ae13d00c3ec7f1022a00621cc9623042980801441988038002a04200001f8004ca8d0141db905c01a0314320501401aa40692b11d441084

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid22 : mixedBlock 11 (pick history22 mask22) out22 tags22 hints22 = true := by decide +kernel

private theorem good23 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history23 :=
  extendExport a 11 mask22 export22 history22 out22 tags22 hints22 (good22 a hs) valid22

private def words23 : List Nat := [
0x40682b4d566766d65742370ae6, 0x3baab3e5966, 0x12c89500ae6, 0x563aa4550726, 0x33363aa490726, 0x12c8950166, 0x955640c8912ee3, 0x12aac810112ee3, 0x14a80b81716e3, 0x12aac81012ee3, 0x641ef806a4, 0x400000000680949246e3,
0x12cc81012e6, 0x5360cddfca712e3, 0x5afa709b9490aee3, 0x12c899002ee3, 0x94d1a9c91cae3, 0x216f6d, 0xa94d1a9c90aee3, 0x4a3d4e48feee3, 0x852721cee3, 0x12c89012ee3, 0x4d0a8d6821d184003aa152, 0xecbaaa8fef3a027eea4,
0x2a15d9d501007aacc802a4, 0x2000001c2a6824070806, 0x2000003281203aacaaacd55664a5242a14, 0x100d4480808eaa56aacc806, 0xaeef8c05a4bd555420abc80ca14, 0x2a5f7080b42d422aec806, 0x1000020180d057aaaaaaaace565ce5242a4, 0x55416002d55006, 0x1000c04680001, 0x100359080a80a474cac81a4, 0x20000401c2a12340c50806, 0x100002009c09054daacaaa9cd55664a51a14,
0x4b227de342e6, 0x4738080eaba0aaacc804a14, 0x84d01057aaaacbce565cca5242a4, 0x56424a4003d002, 0x564204a403d002, 0x124e020a9b552a5556476524a14, 0x4d01057aaaacbce565cca5242a4, 0xa8576743001aa1002, 0x3b20b181ed9006, 0x10caccc8340f4accc806, 0x15d555999500074accc954082, 0x17a4948e9d006,
0xeacaace8534948f55500426, 0x414355550ce565cb0642a4, 0x80003e95e34254, 0x9c04143591ce57c2930642a4, 0x9c04143591ce57c290e42a4, 0x404143591ce57c290e42a4, 0x4143591ce57c2930642a4, 0x3aa0a430748f5500426, 0xa4b21a9001c806, 0xaeaacacca806a45aaacc80426, 0x20ad7591ce57c290e42a4, 0x576416002d92402,
0x576520ca4003c02, 0x112020a1aaa9367e75683aa4, 0x525f7f0035a002, 0xe9402c0012e82, 0x2039baaaecaaa8003a56664aa12e82, 0x212ea430748f900426, 0x400100d75565665403522d666402baa4, 0x3ab2abb2e0002d9006, 0x4b227de1ae6, 0xac013eb275d2ce9800, 0x74b32f61654, 0x2240413eaab2ab3d973b39512a17b4,
0x9644f816e6, 0xfa9e14b4, 0x9a9e1654, 0x20002b3230667c04, 0x3a50d20d56308f5d04500, 0x267010dd97552c2b3b61c2ea4, 0x10052c890242e6, 0x469000f2ba40a66, 0x27000d56567615995b6a4e66, 0x10052c89012e6, 0x12c89012e6, 0x9646486c1726,
0x9646794172e3, 0x66409af8114ee3, 0x12c8901ee3, 0x12c8901e6, 0x4d6c0aa4a16ae0b, 0xac806a14e6, 0x5c5aa9490aee3, 0x12b459002ee3, 0x520566675c610aee3, 0x942ec9a0aee3, 0x12810c9a0aee3, 0x1280c9a0aee3,
0x25019002ee3, 0x4d45b9e1142e6, 0x956402af, 0x2501012ee3, 0x2501900ee3, 0x250101ee3, 0x250101e6, 0x25001e6, 0x21b0002e6, 0xd80c812e6, 0x41a64d4d0e6ae3, 0x836e6410e6ae3,
0x92506d555de1c21, 0x836e490e6ae3, 0x8e42010251ff, 0x272cc845adaa616, 0x57201a8aba77b6, 0x560761056d537b6, 0x836e490eee3, 0x372106e4b0a6ae3, 0x100000070c878421, 0x836e41e6ae3, 0x8d20cb142a616, 0x561b258a1537b6,
0x24ab575463a855d5c, 0x41542b0da19771ec, 0x8a26e41eee3, 0x564072524f, 0x836e640eee3, 0x836e41eee3, 0x4552ca467189f95, 0xaec148ce312ae3, 0x8a1246718777d5, 0x8a246afa30eee3, 0x11448c90e6ae3, 0xc96951462420,
0x8dcc0b12a96d, 0x1068c90e6ae3, 0x1068c90eee3, 0x148ce5142195, 0x66c148ce5143aa1, 0x8a2460f357d5, 0x11448c1e6ae3, 0xae439ce5142ee3, 0x1068c1e6ae3, 0x23c6f0b4a16d, 0x158c69acbd5a1f77c, 0x11448c1eee3,
0xae434b142e154, 0xae6c6bcbd5a1f77c, 0x1068c1eee3, 0xd808c90b2e3, 0x8d6105d0324af, 0x1068c91ae3, 0xd808cb072e3, 0x12f53eaae3, 0x53214ea82476, 0x2b0832c5f97b6, 0x20d180ae3, 0xfd8412484e6,
0x6c79490e6ae3, 0x6c79490eee3, 0x1581637702e3, 0x47217d929481, 0x103c90eee3, 0xb4794b1426a6, 0x327d5b0658ad6d, 0x1680c3c2ee3, 0x1680c1eee3, 0x1142c3c26ae3, 0x103c3c26ae3, 0x8d20cb142a66,
0x1049c3c2ee3, 0x103c3c2ee3, 0x103c1eee3, 0xdbc0126, 0x6c7854912a6, 0x6c79491c6ae51, 0x8f6e0fe6, 0x6ca59491cee51, 0x103c91cee3, 0x363ca58beaae3, 0x363ca58bf2e3, 0x103c3cee3,
0x20780ae3, 0x13408c91a6, 0x1680c90ee6, 0x103c90ee6, 0x6c06f033a66, 0x103c91a6, 0x1680c3c2e6, 0x103c3c2e73, 0x103c3c2e6, 0xd80cb0c6a66, 0x103e40ee73, 0x103c1ee16,
0x103c1ee6, 0x1068e41ce6, 0x1068c3ce6, 0x363ca58bee66, 0x103c3ce6, 0x10384a03c24a16, 0x40237068e54126, 0x1090a8e41a6, 0x1142a8e41a6, 0x104a8e41a6, 0x1068e41a6, 0x20d180a6,
0x20780a6, 0x1680ac0ee6, 0x1b2c246381, 0xd9725914481, 0x11a8c329514481, 0x106ac0ee6, 0x2d01002e6, 0x3603002e6, 0x1068b0ee6, 0x106b816e6, 0x1d03a4ce9459bb4cb, 0x106807ee6,
0x20d002e6, 0x2d0100e6, 0x20d00e6, 0x10a80800f, 0x2d000426ae3, 0x2d00042ee0b, 0x27807d42a66, 0x2d00042ee3, 0x2d00042e3b, 0x2d00042e6, 0x26002c26ae3, 0x2003426ae3,
0x21402242ee0b, 0x200a242ee0b, 0x200a242ee3, 0x200342ee3, 0x11c8c0a34a0f, 0x101ee70ce3b, 0x200a242e3b, 0x200a242e6, 0x200342e6, 0x2001ae6, 0x203c02a6, 0x200346a6,
0x1341e0ce6, 0x268004e6, 0x21a4a51, 0x20034e6, 0x400066, 0x1bd1fe246a6, 0x3614fe246a6, 0x65468c3c26a6, 0xc8408c3c26a6, 0xa408c3c26a6, 0x52061e135f7, 0xa40c3c26a6,
0xc80e41c26a6, 0x82e41c26a6, 0xc808c3c26a6, 0x848c3c26a6, 0x4161e135f7, 0x82c3c26a6, 0x655415d953f7f1a86eea2f, 0xc842c1c26a6, 0xa42c1c26a6, 0xc82c1c26a6, 0x2e72a955eca246a6, 0x5c2b52a84a246a6,
0x100c1c26a6, 0x1f0797643aa82740, 0x20155092aaff3a096a73, 0x235555924e542e1855f93, 0x1550932ff3a096a16, 0x190800426a6, 0x14800426a6, 0x7dc0640a6a6, 0x19f55933a246a6, 0x19000426a6, 0x3a2ea96fa25a3, 0x1002426a6,
0x4e3cf20f6ea654, 0x82c3c2e6, 0xc812242ee3, 0x1900042ee3, 0x1900042e6, 0x100242e6, 0x100c1ce6, 0x82c3ce6, 0x1900046a6, 0x190004e6, 0x100246a6, 0x10024e6,
0x4e6, 0x80a6, 0x2126, 0x26, 0x10e5c0427e1, 0x12c80c3c27e1, 0x2ff32aaaf73ab6a156873d3f, 0x9755a0beb5ceedf, 0x9afcceb8f65f6411c261f, 0x5fe6655ee7555d4208e13d3f, 0xbfcccab8f65f6411c261f, 0xbfcceb8f65f6411c261f,
0x98e6655ee756ca308a13d3f, 0x2a9164b6ba357167a2, 0x43081e1086, 0x4000001e024aa80001, 0x12cccab8f65f646114261f, 0xbfcccab8f65f641c261f, 0x100b0a9a1c02, 0x12caaaca98f7f64314261f, 0xbfcceb8f65f641c261f, 0x2a160d41, 0xbfccea765f641c261f, 0x12ccea765f641c261f,
0x2592a765f641c261f, 0x4b32aaa2fcd8609cc0, 0x56743b285, 0x966655c3f2fa4873d3f, 0x2525674007d4, 0x5fe65dc2ff2373f9061d3f, 0x20b32b2282cdd4, 0x96675c3f2fb20873d3f, 0x10ca3f40ba2, 0x25999570fcbec86284c0, 0x4b32ee17f551b99f47f3d3f, 0x12ccebbe5f641c261f,
0x10000039666565b2a7ae1da8e7cc0, 0x2599d165f641c261f, 0x800007c965dd542a674bd52b53dd4, 0x200fb203a4dd4, 0xcecbbc85c6a37354a8353d3f, 0x4b25165f641c261f, 0x15534a39f12d35d, 0x12cbfa76473ea147a2, 0x2ffe1b2087d35ab, 0x64a509666c5502e7a2, 0x12c942ff33720873d3f, 0x3ab6f02d97,
0xd81c0664aef2531aaab546adf577af, 0x964a2c8e411c261f, 0x12cbfa76473e247a2, 0x3eb96b9f3a2, 0x32e03ae1f, 0x192bbc94fd40db841537af, 0x5aeed90c86e1d14c0, 0x964a2c8e41c261f, 0x105535f3795930ed6675208640, 0x259955517e4d6aa40, 0x4154d7cde5645b599d4addee40, 0x434d7e655545b595956b4b3a2,
0x21eb3a05949d4, 0x135f99d17f6411edcc10, 0x1bd29ef4aa01ec81640, 0x4b33a2c8e411edcc0, 0x20376aafa7692132bd, 0x96674591c82384c0, 0x100006599d17f4b16dcc0, 0x20000000e12ff32b2959f9d5b28f6fa50, 0x1254a60002a84, 0x21ff32b25559f08cafd77d77, 0x5fe6564555f595b2bc6fa50, 0x5fe674555f5957bc6a7a50,
0x134a055fe65645b59591babba150, 0xbfccac8aabeb2af02a7a50, 0xbfcce8aabeb2af02a7a50, 0x54a54fb8ad32bd, 0x5fe674591c8384c0, 0x96674591c8384c0, 0x74b201a6b32bd, 0xc94a7f99b96976e7a50, 0x12c94591c8384c0, 0x12c9455c8384c0, 0xe852ac12e7a2, 0x96640c8e41c261f,
0x9644c8e41c261f, 0x20000eb01000, 0x12c895c8384c0, 0x25901c8384c0, 0x5360a1f5ab, 0x259018784c0, 0x3256853209564a7, 0x4b250e926e1742a0f, 0x55408526e0a64b62, 0x4b22e926e1742a0f, 0x12c94d187841, 0x12c94787841,
0x2a1f360baaa7, 0x2590187841, 0x1282c3c27e1, 0x4ad1572a076e61f, 0x643cf8081, 0x95a2ae41c261f, 0x95a2ac3edcc10, 0x12b455c8384c0, 0x94d23ac12e7a2, 0x1280ae41edcc0, 0x25015c8384c0, 0x250158784c0,
0x25058784c0, 0x250587841, 0x9e4a2ae56c4821, 0x67e764a927cb7beacb, 0x13cec8ab95b13721f, 0x100ac84a0390ad6, 0x42132d82d04a0f40ba56, 0x3251572a076e61f, 0xcfcec856421cb5d3d77, 0x10000029e76432b36950fb6e7a2, 0x64a2ae540edcc0, 0x2aa7d90605eeef3cb,
0x7e764a918afdd53d3f, 0x800002472aba52baebddbfaa7a2, 0x1000006fcec942aa30fd53d3f, 0x33b22ae540c261f, 0x1553ce8303e1dd7d3f, 0xbccce8aaa30fd53d3f, 0x64a2ae540c261f, 0x2aa728fd497aa7a50, 0x3f25157a07aa7a50, 0x15d95991554720fafa50, 0xc9455ca8184c0, 0xc9455c8384c0,
0x13ac759c481, 0xc8958784c0, 0x10158784c0, 0x1d0e5c04261f, 0x1058784c0, 0xe92364a2ad, 0x1341761e, 0x3a05c2581, 0xbca0549644cb, 0xbc0194a8654a0cb, 0x40f4990b2a1594f, 0x9e4a3c0dc2ea1e,
0x11c94787841, 0xc94787841, 0x190187841, 0x10587841, 0x25912bdb1365f, 0xdd95a63703540, 0x4b2257b6242f, 0x20aa7366f336fbd95d2fa7c22, 0xbad94c0e16457, 0x8656400542cb, 0x20392a7ea9406, 0x9644af40c2f,
0x9644af6c481, 0x131c895e8181, 0x12c895e8181, 0x25015e8181, 0x1912bdb1365f, 0x9ca92abfc14c2, 0x32e12a5665cbe0a6a1f, 0x3f32057b6242f, 0x1b59002aa35c0, 0x32257b6242f, 0x400000aabf33a7ae8a5830, 0x332057b626c4,
0x117c0aa487, 0x644af6c481, 0xaa960c096f1acb, 0x67c3a28132653f, 0x332057a0765f, 0x101ddd9917f742a542, 0x32257a0765f, 0x557c3a280aaf3f, 0x40b3f955d16c20d6df, 0x6640af40c2f, 0x644af40c2f, 0x7e640af40ec4,
0x37a6b4a8d5165457, 0x644af40ec4, 0x238640075d954, 0xcc815e8181, 0xc895e8181, 0x1015e8181, 0x9d6f02d97, 0x10158781, 0x332d724127d, 0xcc85878c0, 0x12842c3ca7, 0x250858781,
0x12c80c3ee40, 0x25901878c0, 0x134aa190f, 0xe810bb2a90f, 0x3eb908bba190aab, 0x201014000000392d754004e, 0x6cf54842aa38654212a92b20ce, 0x2ba4a800775aae276412, 0x2d955d00e42afbad5713b20ce, 0x3f2a0432a3c85642e6a17b13b24e, 0x2b512a95140583b24e, 0xcaca9aa1959599553142ee17b132b20ce,
0x1000172a3740bd000, 0x7546f80a1d000, 0x14eeaa9415d951e55555521d000, 0x3baaa50432a3aaaaaaaa757406ce, 0x640a86564b26ba55d955d7b28b2b24e, 0x8000fa0840f412, 0x27aa419708432aba12a92b20ce, 0x1000000015e256fd65a6ab2ababb2aba128b2b24e, 0xfdae952a9594bc8552ee17b2943b20ce, 0x14ae9aa959599553142ee17b29432b20ce, 0x7542c05d5d000, 0x200000000636ff4b26ba55d955d7b29432b24e,
0x2033aa4a4f081d000, 0x9f2a02e55f75aae246e, 0x57742aabad51b836aaaaa0bbf9d803, 0x3aa52cae80fa5975e04, 0x8000000f1dc55256fd5b6b2ab321775b37b13b24e, 0x3224214a43f3fa0840d6412, 0xd92a00eafbad5713b20ce, 0x10cb7525255ba91c21006]

private def out23 := words23.map unpack

private def export23 : Nat := 0xf7e610beac000100040804800000001001044801001000810020c00800000000000401000800c000000000040100009800000004000002000100000000020000

private def history24 := pick out23 export23 ++ history23

private def mask23 : Nat := 0x10001200820012001200100090000000120000000000800000001000000002080000120092000200120000000007be7088000000280c0015700000080840054704008024000234908100020390031954120cdca1007191c02b1182d005200a350cb1a738e871061174820c101007d17380001292003c880009420000f054010c00040002e24cdf00140a03007cd75836acdb1c7df75ab48fa7747c3b52b62ecb2e80025a368e15ff80054836a6fd3f8003000028430d00cb8087c6847ee38804084a6e17ae38c6a0438228010080401410010810480001418010070684671a4205180210005fa60f1950210005ef40c6d48400003344821c41480140600e1400850000341458206705b3cfb3dfcfda7aa3cdd3ffcfdb3a230c7e7ac09100727ebd62870a006a42bf4042200248004004008100a20000000080f02426b2642000440c2b031b1f3892b7803200000020000000203400c00000402001200882641088000000000000000000010000400200000002000001000240040804008c00840c0000045000000210174700808b00010008011504c080022e01000214000c0000600060090d160002002100100510b4c0900404000000008101011012e0050001004010c00010008157008400d00001800304000c00004888c5028220008c2000018401000600040262226eea9c83d063180880200019d024000324045f3c1b08f56803656b28cdad0ac0402889225a10450000000081021080000000441000081dde00201000200000400000961084800728080801008100000041008003000028000040000000000180020005b00440a800002000040042201900000108100440000a0053c000182001800000080003d5038261c40012000400000640eb05a0867e3ed40f50910a9756ffa7dfdaec08859340000361661003c0920ae7000000480200000000000080000600000000000049082718c882853bfbaf1f3fd1bee40ff7fffff5ec7

private def hints23 : List Nat := [
0x55246, 0x9492ad460a8b8166518, 0x8da555525914785f, 0x11f8c5, 0x2ad1542d2ac9af, 0x13782bb719befa5c44ce, 0x1bdab83fa9dbba, 0x1e5a61, 0x6eea9178, 0x4bf61d29d387b93826e3d9, 0x161ec03de, 0x13826e3d9,
0x1326653c1, 0xf81ed149, 0xf2de44d9, 0x164e6bbb978534e6cbc6, 0x29564a7809713565140895, 0xf79ee538, 0xe35c48b7, 0x12a84879698a9b369, 0x134e6b3b9, 0x3cb79164e6d0a6, 0x13c270897, 0xf8da24ee,
0x502e49c9cd4, 0x4aa121e5bc8a6cda59b4cf, 0x7bc9f93fda5, 0x12aa463666881944d, 0xd9802, 0x4aa121832eab606881944d, 0x3ec7e07f9350b0, 0x252392be9c3493, 0x8a6e, 0x2ad4aac5996c32, 0x13c121792f75f2bb68080c, 0xdb0df8cc6c58e296,
0x2e72ad30f700b9c33, 0x5c8650aea39, 0xca98bd0f, 0x55c2804f1b80971783facf, 0x4bb0ccd8973, 0x90bd179426848bd4dc460, 0x5479eeca976d4a, 0x3f91a61ab2d, 0xdb0df8ccb6855c5c, 0x8c25cd85969, 0x5211994f31c, 0xc5d8a547222b905a228,
0x255090bc93eddd, 0xc2d84969, 0x255090bdc1802d, 0x4a49570a27b, 0x12a84879ede1bf4be, 0x9e13f1a23532d, 0xd01011a23532d, 0xf81f451c5e, 0x209ac816703a348ba, 0x146a3b, 0xc3442a4a, 0x27856409,
0x7b08b65ab81, 0x7bc8b, 0x12128aae552ba8e9c1b, 0xba17c9d4a08b816554c, 0x14ee5dcb297, 0x33c6f4dd4bb, 0x68aa9025dd31fb, 0x2784fd04, 0x13c944e80913ac2627c078, 0x113e282dd, 0x129e54b60, 0x68aa90a84c7b99,
0x54eed15a27c, 0x261d11f9, 0x68a2003d5740c9, 0x68a84f094009b6, 0x128aaeabc4e8d8114, 0x509d48bac556f472, 0x3a02443c098, 0x29c52ea3, 0xd144d579abb40b5322f1c4, 0x2a053cbb, 0x4571d0b415d8c0, 0xd142f5652bb8762d0d9c77,
0x2a9591aeb5a143, 0x3452a9594b2293135, 0x345153a9b5387ab0a, 0x1a2a389ca8a4c5456478, 0x55ea9b542b1083, 0x62ec6ca06d9, 0xd15ba528aae553bc76fc18, 0x14e74d2be58376, 0x90945572a93a7aee0eaca, 0x485630748a2ca, 0x90add6526b, 0x2b171446,
0x141e3c311, 0x713630c682247c, 0xd14b1d669085f6c7c4443a, 0x34531f6270ea391b3, 0xd1436a151b1, 0xf51ec8c3, 0x68a55c44a17311, 0xc9d94479, 0xc4508c2a, 0xd149a537aaea90c4508f20, 0xd151b29830f6491de1d1b3, 0xd7db014f,
0xbc97a6b6, 0x81027c51c0e, 0x8a0b427511608304, 0xac66feac1bc332959f28fe, 0x24d05871ee1da84ed, 0x141f4e4ace15c24dd, 0xaac97a5e3bc, 0xef9de4c7, 0x283ea81a66610a, 0xa0d4275577b32e66384, 0x90ab1c5a64, 0x1def54,
0x782603bc, 0x959f38589d2d51f2c9a, 0x4dc936fb057cec, 0x9099085b91, 0x959f2f4e, 0x14d9e63c79a133e7734f]

private def tags23 : Nat := 0xeb42f1b40450851007203e80000209100424c811125084815624e01000040200000401000841c02000009884891020980811510400008e4ad984f98782520502

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid23 : mixedBlock 11 (pick history23 mask23) out23 tags23 hints23 = true := by decide +kernel

private theorem good24 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history24 :=
  extendExport a 11 mask23 export23 history23 out23 tags23 hints23 (good23 a hs) valid23

private def words24 : List Nat := [
0x2000000003eff4b26ba55d955d7b29432b24e, 0x202aa124aa5aea8410040e, 0x11de3525aeacc875740a4ce, 0x11c19321001e4212, 0x29512d77599553142ee17b29432b20ce, 0x14855a12aa43f2aafba5993132b24e, 0x14a815df664d415d775b37b29432b24e, 0x232420000e4ce, 0x815dcb26ba55d955777b29432b24e, 0xe865565aa3706d5555652efe6f6484a4e, 0x675ef5455ddd2daac8aefe6f6484a4e, 0x8000eb3e90ac8604,
0x9cf7244ebb96d74a1775b37b2432b24e, 0x8000000001ddcb26ba55d955777b29432b24e, 0x12c80ceaa0457, 0x12c80cf20457, 0x1000000283d9d0555557552195552a15642, 0x8000005b4041551c2b0c8f3202, 0x2000007012c70554350aaa6cdedb3202, 0x1000003801d9d05556764d7ce5367aa959915642, 0x100000028f9d05556754595552a15642, 0x8000001db26e9554355d5518647992642, 0x21d5403aaa8002, 0x1000b003af4b26b323fb3d54accb65642,
0x20292527856191c02, 0x1380016a16ca022, 0x8068005a4005321a8556d56dcc3fe15a2, 0x11ee82d5246e0a8b5999000, 0x8f7416aa8a975aa9435999000, 0x46efba505454bd8554a1accc80546, 0x23d582d2f615570836616ccb6540e, 0x15977d0a4052f732aa1cb2d935642, 0x7565df411451b82afa4accaaa404, 0x96491d4e2457, 0x400000e00475ecec9a8664367aa959915642, 0x400000e3c18eb0855f556643672aae7935642,
0x400000e03e180c835554b5b20642, 0x8085aab215553eaaab32159955000, 0x800001c008ebd2c9a821b3d5709acbfd642, 0x239643d4e2457, 0x8000001416994cb8666dee43599156422, 0x100000380f86033293aaa5ad992642, 0x1340aa5281ca02, 0x800001c042129995d5535f3990d9852b3202, 0x4042d551aaa9f5555990accaa80546, 0x400000e00494ca64d66664367aa959915642, 0x82e965574329550e5555545955000, 0x20000071e0c94ca6f5555642b32aa95935642,
0x400000e00494ca64d43321b3d539acbfd642, 0x829970ccafd5c2e0cc37, 0x5a0ab4152c2b0c8f3202, 0x2132d55152a3a854e137b6ccb7642, 0x2e03940b684, 0x757a0940750004, 0x23ac82501d470c8e15a2, 0x225674b32b21555296aab2a709b9a8215a2, 0xadaa48dc1f536ce65ce142e, 0x8758ba1000d6422, 0x764b2a14a5d726b2e60d9eab8d665b2b24e, 0x225764c72aba15552bae4d665613d54accb656422,
0x764b2a148ddd726b320d9eab8d665b2b24e, 0x3b25950a52eb9359994d9eab8d665b2b24e, 0x12acce843297b0aa8e15083b202, 0x6674d28061004, 0x105a5dcb26b290d9eab8d665b2b24e, 0xa865421042152c2a19000, 0x4187a547a405684, 0x2f0e8a001fb202, 0x169755b2975cbaefe864235999680, 0x1002542a3aa847684, 0x2592e832971ccbaefe8642359992c80, 0x20b4bb965e521bf571a85b2b277,
0x3e162ac840f99156422, 0x3b25d08652eb93599990d9eab8d665b2b24e, 0x101515555652552f555545d002, 0x80aeea752a13c3201d9684, 0x84108652eb93599990d9eab8d665b2b24e, 0x2026aaac92a7855545d002, 0xa667461e8061004, 0x10214a5dcb26b290d9eab8d665b2b24e, 0x4294bb965e521bf571a85b2b277, 0x494bb965e521bf571a85b2b277, 0x8d9d2ccac8646e0daaac83672aae359342e, 0x1010966564329064d55665367aae3599142e,
0x202128564329064d55665367aae3599142e, 0x1015d4acea4a7aec9c26eed599684, 0x10109321948326aab3321b3d571accb642e, 0x2026ec92a78745d002, 0x5204a4a0f5e191c02, 0x101093294e964d55521b3d571accb642e, 0x202126529d2cbaaa437eae350b64355, 0x524a4a00f5e191c02, 0x14bb965e521bf571a85b2b277, 0x20f2a07aca8006, 0x40495d91bbc55555594d9caab9c02, 0x148706951eb2a50dcbab402,
0x82d9cb295296aaaaa10dfab402, 0x21e1697769aaaa943672aae7935642, 0x46cbbcecaae86520daaac843672aae359342e, 0x8d9599dd0a520c9aaac84367aae3591642e, 0x8d9d2ccaca46e0daaac83672aae359342e, 0x252824300215002, 0x46c832b3204f5555584e555a15a2, 0x8d9592e8529064d5555664367aae3591642e, 0x81da96542041f555506ed55b206, 0x23094e964d654a1b3d571ac8b2b24e, 0x46ce96767746e0daaac83672aae3591642e, 0x46aae967652906d5555653672aae3591642e,
0x235575bb294baed5555653672aae3591642e, 0x46aae93294baed5555653672aae3591642e, 0x20210294bae4d555565367aae3591642e, 0x9643d4e2457, 0x12c80ce2457, 0x12c80c3c57, 0x5a2e855a12b4a0f, 0x940d34aa14f, 0xa5c2cfe525fb992acb, 0x8fc343ca7, 0x2a9703fef2b4ad1, 0x4002c2806bd55d970ca46ea950b65642,
0x2162ac84708999156422, 0x1b05a756665fee436371a864b2b24e, 0x202a7555665fee436371a864b2b24e, 0x1b184a77665f76436371a864b2b24e, 0x85d0814921557d16e6d2a19284, 0x12c87a8781, 0x259018781, 0x25058781, 0xcc858781, 0x275000377, 0x7c343c57, 0x15c9806d087,
0x1026b6046b, 0xbddfa0422e81, 0x19018781, 0x1058781, 0xdac00b97, 0xecc8ba748c081, 0xaac81928162, 0x4b32dbb9020457, 0x2ab2d5485540d7, 0x9665a2c60457, 0x12cc8190205ea0, 0x8000093b6640f559086,
0x2000833fa148580, 0x25996e9f722e81, 0x4704a16d5004, 0x400caa81f21420, 0x12aaaa92e52dcbcbbc3aa0, 0x801e5540f914156, 0x17eec9655002, 0x521ad4aaa803515aa0, 0x9c0b6ca8b502a02, 0x4b32dd3ee4081, 0x9665ba78c081, 0x255596afad6c651e0,
0x12ccb458c081, 0xaac89292062, 0x250a5437a6742ef7, 0x13ec2545081, 0x764295d0b920c57, 0x800009968ffa5509743, 0x3a0f58ad1564802, 0x4b32dd3d6e181, 0x10000001b32950d576184c1f, 0x10a433ef2b9915aa0, 0x9665ba782181, 0x4de4fbb28460860,
0x8000000025d5bb2a14a9dc2f, 0x4b32dd3d64980, 0x4b32dd3d6481, 0x9665ba78181, 0x9665a2d6e181, 0x9665a2d6481, 0x214a92df06c555, 0x4a14ad8dc992c57, 0x8529f795cc8ad3f, 0xcbca4a87, 0x12ccb4582181, 0x12ccb458181,
0x9e34f9c2c4, 0xb66c6329c32e181, 0x12aa8ae1c8047, 0x9665a1b2e181, 0x33260997991a3, 0x5a28dfef42c4, 0x9665a38f2481, 0x7d54519e4a9507, 0x4b32dd0192743, 0x12542a5f581, 0x4b32d0d92743, 0x4b22eb9cbaa054d1,
0x9665a1b2481, 0x32f095f5644860, 0x12ccb40a481, 0x239c2f2181, 0x4b32dd91de801, 0x3226eca9287, 0x9665bab1c081, 0x12ccb4a31c081, 0xccb46ea10842081, 0x12ccb471c081, 0x3326b0dcb3212e81, 0x12ccb7404081,
0x4db794f2181, 0x16cb4372842081, 0x57eababae158c0, 0x12ccb434081, 0x9665bab0381, 0x12ccb470381, 0x2494f218c0, 0x9665bb20481, 0x665a3394f2181, 0x12ccb7420081, 0x8408476, 0x32a16540041,
0x12ccb740081, 0x41379d96b44d, 0x12ccb40681, 0x12cc932328181, 0xbaaeb5c6065b, 0xd86c070a5a3, 0x12ccd9e7552e3925a0b, 0x42b72b5c21e0b, 0x74d9d96ca9c5502a02, 0x17bb559594aa14aab425954, 0x83f764b2a83520, 0x1132156ca9c55082a02,
0x814042a639555b555f7bbf36aa9a956, 0x4009bb5593afb95429551dc4, 0x6ee6495a86ce181, 0x1dd50dd5754aa155059b3b, 0x966495a86c481, 0x1bb5593afb955edc618c4, 0xddcc92b508181, 0x12c9405936, 0x12cc92b508181, 0x12940d3954, 0x12cc92b28181, 0x857f2338081,
0x12cc92b0381, 0x259902328181, 0x2599032818c0, 0x24a82ca0, 0x25990328181, 0xccadc2a28081, 0x2599030381, 0x2748452c081, 0x6ee46175d9d003, 0x32ab6f90ec83c0, 0x12cc93238181, 0x4b336f0a5204763,
0x4b336f7b4848c0, 0x492816fe36, 0x11b2a0cac1cec9cff, 0x12cc9278181, 0x76664c3b96e58c0, 0x25990238181, 0x24a9765417e1, 0x259903818c0, 0x2599038181, 0xccace528081, 0x259900481, 0x56c35590323423,
0x295514dc33a3d9d8c3aa0, 0xcddcbbd4fe6edc573284, 0x1d2cf4cb8e4c630b6490e820, 0x4b2ef508eec65055, 0x2591542328c081, 0x25914a328c081, 0x2b61aeb4a6a423, 0x25977acccceac02, 0x3601953ebb1d, 0x25914a328181, 0x965f46a56a40c0, 0x54d5512aa07a2,
0x1246e0763, 0x10b872148640c0, 0x965c3f50dddcdabbc3a2, 0x965c3f50dddcddbc3a2, 0x12c8aa196e408c0, 0x3230c00139559e96ee5f25b9d77, 0x190a33c25574f0857654155410, 0x643a6fabb26580611eba94320ad6, 0x7644c8164802, 0x19142b32a529a0a83a42aad255410, 0x148ba1080a1355559b7d50a85552a0410, 0x148ad080a1355559b7d50a85552a0410,
0x148a680a1355559b7d50a85552a0410, 0x6431808072b20abdaea802, 0x29140021355559b7d50a85552a0410, 0xca5ce0209f552472b6aad25540, 0xa664c600aaababe77d5095552a0410, 0x259154328c08c0, 0x376b6f52b8d41a0f, 0x965deaaaf73aa19bb780, 0xdd8348c01b3f, 0x964559596e4081, 0xcccacbb817450edaeeea952d94922, 0x10000000f4acb87822e84d774250056422,
0x12c8aa196e4081, 0x1d0a524943, 0x2aaaab2eaf25bb948bae0f, 0x1555d9041f6aa7eaceaa8564206422, 0x3a1555d9009553f5675542b213564250, 0x26aab32eaf25bb948bae7, 0x2d000f9f52a8557ca900, 0x41000d555565d5e42b772687412, 0x10000cfa94b3e524d2, 0x259154328c081, 0x3218c0403959f3bb0ad80e410, 0xaa84baba0142c25002,
0x193ff70808256d421d5285a240, 0x25914728c08c0, 0x25914728c081, 0x8d00555d93b6a5421ebba2, 0x1570c025272fff7bb0335ddd4, 0x2fa7002d7577542baaf285e2, 0x5611808072b20abdaea802, 0x2fea101013f577542baaf3185e2, 0x12c8aa1940c637, 0x25915432818c0, 0x177806a4f6467aa157750554eee, 0x12bf98c068fadd50aea802,
0x20a59d6f94a106f774, 0x259d6f94a1065b77, 0x52000fa790ceac02, 0x5575dda001cacab55ed7541540e, 0x746ab2ab6ab65bb0cbfc37, 0x6fd4023dd42aa639ea855dd7ee4e7aa93ad, 0x12542a3400b5002, 0x2a50c2d46a8f08b206, 0x6c030999553950ee95754210cd522, 0x4012a0a802, 0x8016155b50bbe95754210cc37, 0x8016155b53be95754210cc37,
0x4041ba55002, 0x2139c040755d0bb8cd7c1d6450, 0x210001958aaa098cf5d, 0x125420a340b5002, 0x855210105d9557556e957cc2155250, 0x20b516a2802, 0x259755af96e4c2072d, 0xaa5a63c0000d46, 0x20305d09aaad4c1b5530c87fd40e, 0x2a4840840000d46, 0x152940d28000d46, 0x12c8aa1940c57,
0x87a75514363a541, 0x12cea54328181, 0x86b2ab6ab65bb0cbfc1f, 0x400b0aada9df4abaa10a6cd46, 0xb8c02025ae87542baaf3185e2, 0x5f400a685aa0a802, 0x10002935995f3d50abbaf8cfea939e, 0x32eaa753d285420cc1f, 0x33a7f501056baadc1b553d5991540e, 0x259154328181, 0x94a9d25461c7, 0x9454941d43b,
0x94a9d4eaa8c301, 0x40005c2b0cea9c02, 0x200780a84aaa25267b, 0x4b2ef196e4c211432d, 0x8282b5d56fa55793d599142e, 0x150009d095541f450, 0x4b2ef1955e4c21142e, 0x4b2ef196e4c211437, 0x6fcc0601ecf995ed6c2f450, 0x4000fd0a4f20e80, 0x157001f6555d566ba550842810, 0x4b2ef3096ec24e80,
0x965de612dd84280, 0x25914728181, 0x9ab323384081, 0x22644860, 0x25977ac84a5968993, 0x12c8ab2b1c081, 0x25918f426ab67cb3, 0x12c8ba1b1c081, 0x12c8bab1c081, 0x32ef52a842083a6f3, 0x12c8adb1c081, 0x2591471c081,
0x96490cfe0de2, 0xfa8006b2aa7aeaaa801, 0x9c7a0a0097a556ecb65522, 0xa94c7ad384032f4aadd91546, 0x15d57d7d548e019aaca7466a3bd91546, 0x3aae3d009d09aac954151daccb65522, 0x2001f426aa1d5dabefcc9f4d522, 0x3617001b16567ccaf6b63f7450, 0x57552ba020943a1755d0ba4d7c6155250, 0x1d6ac89b0f6197a55002, 0x7426aa1b35dabefcbf4d46, 0x96456d81cc37,
0x12c8adb03980, 0x12c8adb0381, 0x2591470381, 0x157acfac9dd576464810, 0x1001ab3e4ca85810, 0x12c8ab2026a980, 0x12c8aa022547, 0x259156404081, 0x10f98c0743, 0x2a4a9fd41357541, 0x1f084625a3, 0x96455797e40980,
0xea8d703c3, 0x85843e37470, 0x12c8aaf29c0980, 0x1010643224f42, 0x2a1257e7d54c21d4f42, 0x1509a702d423, 0x25915419c0980, 0x12c8aa1204fc1, 0xc94736bf32eab3b204d4d0, 0x15092bf3eab362cf42, 0x259154240980, 0x25915424081,
0x83f98c0740b, 0x12dcc80c05423, 0x13401541acaabeffac981450, 0x80029b5955737579975573b967a7f0, 0x400000076f332ba0143a132aab9ae85e5dc0d6450, 0x8000000ede66540043a132aab9ae85e5dc0d6450, 0x40001a42ba0143a1000d642150, 0x200d52a9a6cede65d55ce04d46, 0x2d352d9dbcfaab9c0980, 0x259174040980, 0x25914340980, 0x4bef371f8a055c4,
0x2591434081, 0x2591406980, 0x259140681, 0x321bc84ad0d557, 0x96dd004, 0xaa86e18e04e44, 0xaa8648e04e44, 0x12c93210204eca1, 0x2597d3aac891a137b, 0x1001daba790aae82d40, 0xcb87332ab2a5906d70f, 0x964937999f9b9026d3f,
0x25970c32ab2a3b1a33f, 0x12c933333eb02764f, 0x2570be808495c90857542ca62, 0x542b2aa000b0aea802, 0xac807800ab2100, 0xacbc0800132100, 0x2550acc808069990857552b2100, 0x12c933231c0980, 0xeabb5e5edd5e27423, 0x12b8c20201aaeac955d54d6cd41684, 0x201aaaaaaaabaddc9ababeec8676339e, 0x101a01aaaaaaaabfdc9aba9aeec86e94e,
0x4b2659b5549adbebf867a4e, 0xb875d5433ab3261f4c2, 0x565f5d65404696a16a82a90eb412, 0x1971aaaea8d51aa0b0802ce, 0xcacbebaca8080ea192a82a90eb412, 0x4a5595548a0a06528402ce, 0x33ae35d0101d432eb6a175754874b20ce, 0x19d5959d5011aa0655141540e, 0xcebba9bea80816192a82a0ab20ce, 0x65c6aabaa020206908402ce, 0x32eeeeb3aa0205864aa10aeb5ab20ce, 0x65dddd6420205864aa10aeb5ab20ce,
0x4b24aaadf204c37, 0x6400052aa9435240e, 0x12a9bc003beb3ab3a335d52e4f752b, 0x2b259950105494720ae8204, 0x640c006a8050, 0x4aa6ab00950c9aacacab9ebe9aeaff9da37550b, 0x15180015ab2a519c5b755, 0x40004b2e9573777d3bbb91a3755, 0x56118082a95e74baaf6baaeb1546, 0x2b0c0155755e7767542baaeb1546, 0x1954c840404003c12, 0x19d4aca80808ea97305d5c36412,
0x19d4ea808086ab217305d5c256412, 0x1d042a340003c12, 0xa99e414066421bb5655ffd4e3d7b77, 0x400b52ca8082080003, 0x7654b2aa020206514152b412, 0x26f0509909aac85cf57cdd5d6fd5463d7b77, 0x2ae001e4a807, 0x2ad5550e9203a064842546, 0x400b5d974ab9eaf9babad8d463b37b77, 0x9542b2aa684140d210804, 0x5cf20a1321754b9ea85d5d41564212, 0x1d0420a34003c12,
0xeca75404040ca281412, 0x4abb3aa0201086550541564212, 0x5de0a132135590b9ea85d5d41564212, 0x1087861003c212, 0x1001d43279b3d5f30ad9c33b37b77, 0x4a0552940b2546, 0x3e0940aa5538e425557eb55cc2, 0x21f04a10550c9a8655e5ecb260cb55cc22, 0x14b65522b46a8e5252086, 0x955b2d15a354729290755250, 0x1003965d2ae6eebe6af26306ae377, 0x965d2ae6eebe6af26306ae377,
0x4b24cacb7204c37, 0xea84c603dd2e1559737d5b50ed5f6737f0, 0x320cea8d0a148f210ae804, 0xe8ae00033a2804, 0x1000baf4a43c50, 0x19d2ce8085b74ba8566757cd75c0d46, 0x1007e966449a5b748f3aa1082a02, 0xce967407b955d42b2e7abe6baeb5155250]

private def out24 := words24.map unpack

private def export24 : Nat := 0xdf069048673801bdc0dc0000284140070080060312b9242868002002003140640188280082c46428000201002008019a0008000000000120000004000a000000

private def history25 := pick out24 export24 ++ history24

private def mask24 : Nat := 0x4900010009000000000048000000090000000000080000004000000001040000010009000100080000000003dc303a200256020d403af8048000008003818400040800103a58000040400000a600821c0008002842a2004494280145813a45a63fff8bb95a6930149801e010bc3fc001014b0000000204050300402000022003574a57ff16800a0700001003ad5902a0003dbea01b177e475ffd290a0201890002095a53adffc001014a42977c400000001839a61a6150d09bab59e042c10d013ab59c042c70a3c088208248020a3e2c880e30a02021a0c801c34a02b031084a6308002f023680a0100002c0232a0a0108000a6be75bfc9042007126e849144480308199004147800758e2e38d0418e7fffc27ada911862f2d604880213e9251c3000037026da00000000011000100000000000200000048073211360000100214000e011c41588b4100040010001000100000000004000d701000402000048000000282000002000400c00009410000000000c40000000000c0008000420001007002000000402a8200010000000004000080004000120000000a0006f42400000000000080500218000800004040000044400012100080000040200004000000000020880040830140004000000000001000000000000003400008600000029a40000109122210011b754260ac400b044000084000c0020000220614210100042e9885b484d46d63790051ba37200000401000000808000c918100c80000061f161028007800090020080587020e0000022701036700000002804080c00000032cff7ec8420000c0800112b8032050474300410a1120184cc022000001ffffdf6fc04fb896cb9e7b0964ba01004201012200020000006671800010008000a7d39618078880090aff65db7be800044088000000c0200000008005420000844004000020000000e84608828400100020008590200c65800804417080000001c8400000050f97ffbdea403e004

private def hints24 : List Nat := [
0x98c7658fb976e322632399, 0x3116252ea5cb0e, 0x44ec7d8f470, 0x290b9, 0x71066cc572ed69aec33, 0x9bea6dbfb7d9fce45ca477, 0x137ccaa4861d3f802b4f, 0x1c8a06, 0x1fa63397, 0x985adc21, 0x1b312f8bee1578480, 0xa1110d22ac5,
0x389399bfb4fa06014cdb0e, 0x6fed3288c3d, 0x10f61f34d, 0x5380c15fa02a07448cdb0f, 0x4c298ae5dad07e, 0x1919fa4f, 0xe7d7e473, 0x5220fcca57cc74, 0xc3d870fb, 0x113e26b6e, 0x25e7a225b6e, 0xd49ca46c,
0xd69adc7f, 0x35245ce51cbc2b, 0x29886467e8aa5c86f, 0x69ed32934ba, 0x281c508e11e9b50f6, 0x52f9994c1ccc64, 0x281c50990e05ccc77, 0x14b169c4e, 0x11426436a7314bc3f530, 0x2284c8702e49ccc77, 0x1fa32398, 0x1fa43398,
0x73ee5dcc480, 0x14d87e8d8e61ce0cc, 0x1b453f, 0xdb9b4c65, 0x6d154526064, 0xebe50868, 0x1c7535, 0x34c0809ec2b3, 0x2c457202608868, 0x306ea290495f, 0x6aed5d3d8, 0x631d14114,
0x126cdc02208, 0x60e75cb102, 0xe1dc2193, 0xbf62a8ed2034c, 0xc5d8a0bf, 0xdadb49ff, 0x8d97ac3185c3a, 0x6169695120384, 0x4c031e6a114, 0x100dfdab5, 0xc8a1737e06d434bb2, 0xde4e34b6,
0x61a503bd619469201abe, 0xa8d57bf2, 0x6098138a794b4f241c29e, 0x6031d2d2ad, 0x1868513282072c1, 0x6098138a79b42f2526aa1, 0xc1010c7194a86079da, 0x11454a4b92305e, 0x400a2d4f3e3, 0x64501823a4507d01c24d, 0x949f9aa5, 0x2d98304747d2bc57b,
0x10028b9b6f78da192, 0x34016fd509d3, 0x7010484a, 0x612ae55279, 0x1f0bdc5306f50b3c1, 0x5755d6069c2, 0x8d891125c4d85, 0x38270110220b16, 0x6b0cb38932ed96705cd, 0xf09e6a6b, 0x9bd393c8, 0x7226d,
0x2b157668a011c7, 0xd31a5f18ef409e2b2, 0x1049c04d69c93a9f6, 0x1780fce62570053a0de170, 0x44d34de008134aa202e0a2, 0xd1f2269527995b0d3, 0xd010909f358258e1b31, 0xd1f226952fd15b0d3, 0x27534328469ab7, 0x2260d21f248276, 0x4139acadd3d4d8, 0x66229363,
0x153a8e34ee6dce123, 0xd500f347aaf137a43, 0xe49cc0e01c210e40a68, 0x1c90437146c69346c, 0x60fc5f79cd, 0x38b0e4df09f15d0d912, 0x6d237470e59aac2d, 0x30652c8c6d237, 0x19c6e8db22d020, 0x3072f7, 0x1fa18b98, 0x11d238b80,
0x6069f21e5db85, 0x9be77dbcb786c6d89b09f1, 0xe0dc03826d6da5b6454, 0x995303966467e9d2b52, 0x115e2b369, 0x26fb796f0d8db14bb, 0x63b1ea3bae5, 0x11c63831d, 0x11963330f, 0xe4d7c9f7, 0x9d4c83bc, 0x7e1b6e5c3d42c,
0x6040a11321, 0x60d51ae902, 0x3846e5f0ce3, 0xc130279152ebabaa6e, 0x39673908a0e398, 0x137dc1e3da6191cc8ac9, 0x77d11842c7ab163d991, 0x2e4b2b22, 0xd51a9f544099e59bd, 0x5da97, 0x68a254aad, 0x16ea5c45cd7,
0x26c3da4ea9e8dda44, 0x12a2562ad, 0x27a50868, 0x61a55c8a1f43c4c23225d, 0x3528ab953053, 0x8b4f63a1, 0x80926, 0x668cd599c6d, 0x5b8d11a1c8b, 0x554a9341cd48261a15b4d7, 0xe7f276b7130d9583456, 0x6b09c13298ac0dbb456,
0x41ade89c6b8, 0x1af75f3636c31722db38, 0x74a1a31f, 0x2c04844a390, 0x26f9df4c4d8532042, 0x911f93234fc8e649875, 0x97130c4983224, 0x10bd966cb73e53490b90, 0x1b31ccb98d96cb322117, 0x11e638b12, 0x9913a, 0x10bd1cae9,
0x6b09c0d044138223acf, 0x1ac27066b6836e, 0x115a2cb06, 0x1b39c7b7bdb0d95bb4c5, 0xc1982cb9, 0x10fc4a31d, 0x39d20a5db41, 0x370b8f22533630332, 0x1bda2c, 0xf4b21]

private def tags24 : Nat := 0x18329acbc5a63013821002202b51020a0482228206ad2c4040952d02103144846288280d22d400ba0b524006a1ed851a01080430a9a06d6e827416101b66088a

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid24 : mixedBlock 11 (pick history24 mask24) out24 tags24 hints24 = true := by decide +kernel

private theorem good25 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history25 :=
  extendExport a 11 mask24 export24 history24 out24 tags24 hints24 (good24 a hs) valid24

private def words25 : List Nat := [
0x9de540815a6a1d797b55d5555e8755cc2, 0x52dd48092551ca02086, 0xa8c063dcb26a1d73775f357953ae8755cc250, 0x74b3a7803415002, 0x8005cb2ed737719abe85d74eeae37f0, 0xb56402ad80002, 0x42f42e973a006, 0x52fea0037fb6999d2a9b200, 0x75bb6160ed76439d0355250, 0x42ab22404070ae804, 0x401270aaa92534b60d0ae804, 0x4b24cadf204c37,
0x56003ecabaaeebaabfa9abddcf9e31af, 0xea842a020a928e75fd42d25522, 0x400b15a02280003, 0x1778180605ee4e3754c8a2, 0x3aa13f501054b97675e5d42d25522, 0x801cb2e957377f5357b1da8aae31af, 0x801cb2e957377f5357b1f8aae31af, 0x134009976b9bbfa9dd8ed4971abef, 0x964995be40980, 0x5747f3a8e1a3, 0x400037b2caf5ff377, 0x40004c74aae8c06,
0x1180063cbfaf86c10811, 0x4aa6003965f5655fdf4d6cd7fd46d3f374b, 0xa4c20072cbeacabf8cd6cd7fd46d3f374b, 0x6756642a020073aa10a802, 0xceacc9541864a6439084d9505a2, 0x19d599d9500599550e7542590aaa83aba50, 0x801cb2e1957f19da9acbfa8b66177, 0x801cb24cac7b1cc37, 0x10039649958e04c37, 0x157b2b6dea11abef, 0x400ed70d55ed5ec7604ec6a0, 0x2005cb866ef6aa6dbb50cec6a0,
0x10039649958fe1980, 0x20072c932b1c0980, 0x964955594604c37, 0x96495558e04c37, 0x10800613cbfae986c081, 0x4aa6003965f5655fde54fcd5aa369f9beeb, 0x8014b2e9573772dabcdd93637d1, 0x40004b2e1957f7953b53592a9e6177, 0x15d77d080257c21d508564206, 0x542f66f32004585aa0a802, 0x54190801080001, 0x8014b2e9573772dabcdd936377,
0x5630086eafa85674abaaf30de2, 0x96499594604c37, 0x10000000eff59551a141a82ee3351801, 0x21d400072ae, 0x20000001caafeba01455b5dd73777d35b375a866d7f0, 0x12c10643e404810, 0x9649958e04c37, 0x8ef2f6eb6d255ec6a0, 0x5f4f2f6a1de8ad355b, 0x12c932b1c0980, 0x10dfdd6dc02d554b, 0x3baae1adb9b2074262,
0x3a170fc72e390276137b, 0x1d09ab5de5d42a590276377, 0x12c9218e04c37, 0x2592431c0980, 0xa955400d6aa90db29554aa40, 0xef806a35413, 0x803d4d0a8d0280f69540, 0x4793b6a2e806, 0x11c0449ab476a2e806, 0x15342021554aa19b5022a964aad2, 0x9d20225df55ee6d4a175394aa964aad2, 0x4b2ed516eee7dbea90f,
0xc98406d1543, 0x202155333b6a50e86820, 0x20c8dc04a64be2e8a90820, 0x8329012a555d9f174552841d2, 0x2590b1c0980, 0x810c8e16463, 0x13cc80d52b, 0xac0072feaedd94a107a377, 0x9674781cc37, 0x4af750105d95575592bb8cd7cc2155250, 0x94550105d95575592bb8cd5e4c21564250, 0x1d993554ce96ec2154d0,
0x1485803f25d2ab765b2a94e, 0x12c8581cc37, 0x25912303980, 0x5600396d7576efdeec225c6a0, 0x1001d436b2abb3beeaeeaf3155c62, 0x2590b03980, 0x6532524c0e001e954, 0x32999d0008400b55d9590, 0x2baa1995d08a005874206, 0x429d005d09eceb9f9bdbabac8643b55d954, 0x4aa7f2b20212574cc842baa95909ca62, 0x6f54e5e565a50022c2bab210b3a2,
0x4b24cc8c7036b7, 0x1000001e42d9683640e42004, 0x190abfe802956c3b21095c6b7296aced, 0xa5a31800f26806, 0xcaeabfca802956db210dc9b8fe5363531d, 0x15d57f5550120309d4dc06951b, 0x552a0b4040035684, 0x10014b2ed557b0d872db755f536, 0x19d50cacb40d508eaa10e806, 0x2d505a02480b5684, 0x756de555402542a1aa843b2d5684, 0x14c95416800005,
0x2999d5040d508eaa10e806, 0x19952c8e0004210204, 0x332aa1375500d50a99755421d96ab4a352d, 0x16a82d0240f2d5684, 0x941d29c678d675c23d6406d1b, 0xacaa86554102555754c2baaa10d9cb55a155f54b, 0xacaa8655402555754c2baaa10d9cb55a155f54b, 0x965daaaf23b2db6ea357, 0x200000000000e900, 0x20000016050, 0x8000000016050, 0x80000000ad000,
0x208086, 0x168084, 0x20000000012d0000, 0x10000009000010, 0x400000480000e, 0x2002c, 0x20001c, 0x40004c, 0x200a4, 0x200064, 0x400124, 0x4a0002e3a867646684,
0x461180027a557db73489d59d96, 0x228007d5b6564784, 0x236b808495d32a50a8544a40, 0x12cbb6d666ec2b5c4, 0x46000d75543fabb2b9684, 0x20004d42a179955d95cb4aa5d0, 0x32176bdfcaa052ad, 0x10013265ecec83844, 0xcc9a8fa5004a1, 0x3265ecec8384, 0x4003ac867e7641cabe1, 0x155517e6eaaa90d3b557,
0x100264c3cec8384, 0x5edc582ce14d, 0x1597d55a4b25b4335d, 0x2b3ae794c80ac335d, 0x1597d5073b20e7f5d, 0x366a0e7641ce4d, 0x2617bdf4943c335d, 0x1d5d1e7641ca15d, 0x366a0e7641c7d, 0x237b5852fffca3, 0x20000000024a1bffca51, 0x400000005d7b75a4b20a65ff71,
0x200000002ebdbad25913a7f3a631, 0x2f6e2cad2c3be, 0x800000000ee57793774cf5, 0x400000003b56577925774cf5, 0x6cd41cec8384, 0x109b99d33a185a1fee, 0x10000000175ee5299d0cd5cffd, 0x86529f7026dddbf4, 0x3661e764b6814, 0x103d9bdf82042081, 0x3661e7641d294, 0x6cdefc02104ad1,
0x6cc3cec83814, 0x3a4ca7c0a7d35d, 0x202b63, 0x1b37bf4ce8558613, 0x6cc3cec8384, 0x801d6754e533e590dcaed36a1, 0x261e7641f46, 0x19d53507b2d5512afe1, 0x4c3cec8384, 0x65554c1ce87863, 0x6dc1cec8384, 0x5600aa55531dc85df6a0215351d,
0x2e2fcec8384, 0x5c1cec8384, 0x14aaa819283a40, 0x544cec83a40, 0x544cec8384, 0x207ef25b7ca51, 0x1000000000012b072ef251, 0x2267641d67, 0x44cec8384, 0x8aa3ac6b, 0x3204b3a1f684, 0x64096742584,
0x54b3807, 0xa41bfc81c63, 0x1495ba2acc95ad6ab, 0x5256eb65425863, 0x21f2cc72d2d67, 0x231cb2d2c397, 0x463965a5863, 0x44965a5863, 0xafcef9dadf4, 0x892c83863, 0x57229645281, 0x29b5c940757c795,
0x892c8384, 0x2d3a937615e14, 0x2d3a8cf7614f4, 0x4760eece9658421, 0xdbe84fef376242b4, 0xbe84fef376242b4, 0x1280d802, 0x9d75cf7614f4, 0x190cfef327624b4, 0x65455d950942a81, 0x190cfef37624b4, 0x5abd2ca4103,
0x10cfef37624b4, 0x2d5ecbbc94508631, 0xb4f2a8c18631, 0x1b18dffde4ab672811, 0x6c632cbbc9452811, 0x113ef37624b4, 0x64632ceac3a81, 0x4632fb8e43a81, 0x366e966e47281, 0x227de6c0cb4, 0x32309e65646584b4, 0x32309e6565a084b4,
0x6433966c0cb4, 0x2f604b9ea3b56b, 0xb4279927dea3fb1b, 0x36309e640aad5b1b, 0x13c3d4, 0x175184f33bef2e3851, 0x1b184f32b259695e31, 0x36309e656434b4, 0x433966c0cb4, 0xb9c799596b42add2b, 0xfb8c612264a3, 0x44966c0cb4,
0x6c52966e4581, 0xebb8c6a4b42a8c0, 0x75dc552964a154d3, 0x4d2bb5e404ed, 0x3613196764a24d3, 0x1db4be86f251372b3, 0x2af2ead2a8ea047a2, 0xd8a52cd8181, 0x8a52cd8181, 0x13ac272814d3, 0x21590049c0, 0xa47395231c7b3,
0xc892cd8181, 0x5a13964254593, 0x892cd8181, 0x1001213a9542091edf, 0x890acd802, 0x411a921eeb2d1, 0x892cd802, 0x2108d42801, 0x206cd2b, 0x10a80807, 0xeeb434285, 0x1b0a5419d12a929beb,
0x2148549f0ea6ceb, 0xe8521642156c54, 0x12574b20bfe771, 0x490964c03e74, 0xcd892c807, 0x4aa3415a7, 0x21482dd052bba74, 0x2000000001a241c7a96acb, 0x214800c152, 0x290ae964c1e74, 0x800016432ba596f97a36, 0x24ae964c1e74,
0x208c90801, 0x490964c1e74, 0x96017a1, 0x21484fdfd4235274, 0x5213f2aa80274, 0x800000800002c63546b, 0x5213f2c80274, 0x10a412698231, 0x8650656404a74, 0x520b5414cfa1, 0xa4212c80274, 0x64109642ce74,
0x4909642ce74, 0x9212c80274, 0x269404b4, 0x42b341e74, 0x4e1964c1e74, 0x4602a080b, 0x9c32c80274, 0x214f8dba34ce74, 0x892c80274, 0xda412c8074, 0x6452964a07d4, 0x6448565a0b4,
0x865f3d4b4, 0xc892c8074, 0x892c8074, 0x6d2eb2cb401, 0x6d2eb2c807, 0x24c8765f3ceb3, 0x2b38773a171ab3, 0x6f4d2c8017, 0xda412c807, 0xd892c807, 0x8a52c8017, 0x892c8017,
0x892c807, 0x12ce8081, 0x233825d932d471aaccad, 0x32304a85b19fed, 0x33b2634a8d593, 0x96434593, 0x4b21ad92d, 0x9db6a09b74, 0x4b36b216174, 0x9643457, 0x67f46ab4a7, 0xbd43ee67287,
0x250bb0c, 0x96434a7, 0x7667ca581, 0x7667c781, 0x27b02c0b, 0xc87c84681, 0x12c8681, 0x766563c3, 0x3a01740610, 0x7664124f, 0x7665ec2541, 0x7665ec243,
0xecc84243, 0x76666407, 0xecc8407, 0x12c8407, 0xddc807, 0x96643c4, 0x20de4682, 0x12c807, 0xc800f26e4b, 0x64b22b4de40b, 0x655765c5840b, 0x13b65c2c0b,
0x13b65c2c3, 0xb65c5843, 0x259280427, 0xbcd0a807, 0x9fa10a80741, 0x1d1e8f0fa4d, 0x12a564676830, 0x4dd90efbbf85ff, 0x46e3b95ccecd965a6bb6, 0xb65c2c3, 0xb5f6f2db0e94f, 0xc96404de40b,
0x2d1e4b21324f, 0x5a3b64044cb, 0x5a3c964024f, 0x2d3e5a35523, 0xb4792c8043, 0x192aa8182, 0x10392c8043, 0x129c33aab212e56, 0x1001c0674b684, 0x3255005ba928003d2, 0x23c964a343, 0x4792c8043,
0x192c8043, 0x4573c803, 0x5a6ed8403c, 0x16c8043, 0x12a94b61e3, 0xb46552942423, 0x4692532183fca0, 0x1020b2a948001, 0x12eb665432550b50b65a2, 0xacedbfabaa8e2accb65a2, 0xb4655484243, 0x45949a6097f1f,
0x1b264238404ce, 0x1074929000d522, 0xbaa664262820a555212, 0x2b551262820b546, 0xaaaca6427add082d56ece, 0x106a9775aa101e0aece, 0x643ba955098a0956aece, 0x17594c84c556829554aece, 0xb475484243, 0x1497cb601, 0x9a4aa7c2c62, 0x52a1ff28d31f,
0xb543548243, 0x151d41c20b, 0x1497ca06, 0xb47548243, 0x743f586de4484, 0x743f586de42c3, 0x228420b, 0x1680ce04, 0x5a3b5a6843, 0xb47684843, 0xeeb5424120b, 0xb4768243,
0x4a4976fef2340, 0x255f976ffe340, 0x13c7694143, 0x2a7f2b20234ecae9990857542ca650, 0x159929da52a76054161004, 0x153f508d51abbb77f3210ae804, 0x653252c0e001e954, 0xca64a0202001e954, 0x54c2eb2020aa57d2c842baa07253d4, 0x954c610101ddb4cc842ba0efd4, 0x1533e8082956e674e35d05ebaa1971b, 0x1d5370ac80f18439082a015dd90,
0x5325034aa49e4004, 0x13c768243, 0x4768243, 0xe85694143, 0x1f99d096b42ad, 0x85694143, 0x32edd1260ee5b, 0x11fcaaea46b2b662caf0, 0xa468d6913270, 0xf8568243, 0x8568243, 0x10168c1c3,
0x64f1260ef60b, 0x2393e96b2b662caf0, 0x168c1c3, 0x327d9076a0ae1cb, 0x10368243, 0x168243, 0x4ae7d90c95ed405, 0x13b869032057, 0x5cfb219285405, 0x5cfa99285405, 0x2e5f4b66407, 0xb8699285405,
0x13ac03c57, 0x9299285405, 0x929929405, 0x1017d004, 0x10810aa89905, 0x218c042542a72b3aabe6e5934aab47ab, 0x12e402aaab, 0x8eb6c803, 0x10169405, 0x42e74390d47, 0x21727616ca547, 0x5e698c04ed6,
0x6674be016, 0x2304aa5b48ec6e7d, 0xc94be016, 0x20caa57ff9344, 0x65fcbe06, 0xc94be06, 0x250cce854481, 0x10cce854481, 0x2d1e677cea03, 0xb479900c6e0, 0x108066e, 0x491e674a30f5,
0x11e677dc481, 0x10cce94481, 0x237b433a2e8ed6, 0x23cce94481, 0xcce94481, 0xcce9405, 0x3a16fed036d1d, 0xb4efff75502ae3d0d, 0xb4efff7550363d0d, 0x2d3bfca3023d0d, 0x3af2a6ecb22c4, 0x2d3a5fca3027d,
0x3ae165f4a526e, 0x1929405, 0xff940a3, 0x5a72954a48555, 0xff9405, 0x2100c24, 0x169405, 0x81bde807, 0x8187640b6, 0x42e4ec22a5523, 0x10e80236, 0x16f86aa52a96d,
0x10b93b4ad969b1d, 0x43db40a597, 0xcce8036, 0xbde807, 0x10e807, 0x192804150d, 0x19280450d, 0xb407a48d20, 0x19280455, 0x1928780, 0x5b7ba9031c57, 0x45928017,
0x4792807, 0x192807, 0x16807, 0x7d66170a98fa0a7, 0x741256533a0a354, 0x11a0ba08403c12, 0x5a13a98fa4a982, 0x1292dd6]

private def out25 := words25.map unpack

private def export25 : Nat := 0xf40008208006000110020010800d60032f000800810010100800000c0810217800000100000000012000060000020001bff02800020040000008500008a002ea

private def history26 := pick out25 export25 ++ history25

private def mask25 : Nat := 0x2001200120010001000100010000000100012000000120002000000000002080000120012000200000000000007bdf1000000008d190025f00000004400070b080204040029e4b2000881d900071d10210006000004c09440d22bb0068664c505017862053015470550f8080080b208000000100040007630023006c002040800920202cf9e0900140e0000441548320f90007ff55ab6a2dcde9ffe52b00f4d87000752b625dbce80070a2208efff0000000010430c30c061205456303085161200476903285980438400c00090000c2828201041000041830000021001e041b0f4c210004604402d6c2100042041465200100020984ea410310000240116108800013d0096141a17b38037dfceda5a22cff5e287db32a30c7e5ac09158427fb5e3870a006e04da4042200001224002008000800014000060100e26b0b4800062080a44048e309ba310a400000000000000200000400008001220006880000409040000000000000000000000000200000102008001002000000900019800860c000005140800081005040080080000280001050000822204000200100004685000004040000000a200101010000020a0400084800100200004010000400008010400000050100081300280100000000010022000000008000003000190400140053410000292048041823feae5615c511900800000902580502022cc092d4a1ab9546406896189ecb2874200104bea100101800040a910000000000081900010007a002000020004044021142b0c8404068404c2000e4c002000051004001000000261b87c8014400101000607f4846080018622020024c0001900000000230040211a0006102c21a0c000584000000002075c251400120514280004000000110f4736b26719b9361dbfcbf7c6f2000081002000020160580040000ac48000008022000040000000100801010000000000110802480080001008a22140aec40410080002080a80000400004c41b6f877fdfd3ff7dfb7ba3e4659

private def hints25 : List Nat := [
0x47297cd69bf4bc, 0xe1dc49ea, 0x116e312fb, 0xe49c8cbf, 0x4fecf19f9179e52ed7e055, 0x490984c7, 0x9eac647c3706ea14a312fd, 0x261cdc, 0xaf09bcf9, 0x2d559f2d668090, 0x12029d028e6688d01a2c35, 0x4ca3d4fe0a3,
0x15e2c47d533071b9b, 0x828229332447622e379, 0x15e2c47d438c54399, 0x268901f403682a59, 0x8ab14e2a30a, 0x391a1ce01d8544b278b23, 0x26da89506a213fc4e, 0xe499a451, 0xa48bd2d559e1b66850d, 0x4988e88e0f3798a8c5f0d8, 0x9a024073cd35c927c721b1, 0x3995e15218a390162e5,
0x9b269ef2f4, 0x9911c197b5911d37129b52, 0x700dedba43c, 0xbd297a3f726e31c344a, 0x5ca19e0f090, 0x3c74bdc318e, 0x38c70d1d0fbb5b, 0x5361f2ced9a8c9, 0xa894eaa1498f2c52aa3, 0x9aee4adac1, 0x39772d0cc0f8a4, 0x2c4a7b0b617b42,
0x6c6e59a082a, 0x4893e329, 0x1ea8dae0db146f, 0x19034, 0xe7c7298ce49be98a, 0xe49c2c72, 0xa51a3bb73c0a166d8d0, 0x46e98cd65ab4c5, 0xa9e7a9c61003c2e01bdc5f, 0x11ba6335911c25dab253, 0x832aa32219f555c08d1, 0x8e51ba38b0e,
0xa9f55dc31003c2e01bdc5f, 0x231c5b908e91e23cb13, 0x1521c1, 0xd79b7, 0xd79bc, 0x15ecdd, 0x15e152, 0x15d950, 0x16ece5, 0x1429ce, 0x11c9cd, 0xa183297c,
0xad21354224f, 0x56a5088d943261, 0xa043297d, 0xad81354024f, 0x56d5008ed40a61, 0x1328aa1eae604a431, 0xc87310c524894, 0x6c6da52114a860e5d62c2d, 0x1df2d6422379723d8, 0xd909e99ef6173083, 0x364279540df81623d7a496, 0x36427c5284c380ac8b7c00,
0xba4fdc1c430ad97840f, 0xa7d518a5, 0x1279ec90f53c4424d39d, 0x260a5386a44b2a4d, 0x4d38e72274bb9, 0xd92a755037df4011, 0x12ba76, 0x115dac5d8ba00317e, 0x12ae56af4, 0x4765e8562bb3a121e3ea8b, 0x9b6e4561d53a08d945c87, 0x93267a3a570634c9408,
0x13532858, 0x4d57caeedd078, 0x1005fd9d0, 0x9a8e847d9674cf6100187, 0x9a870332b8a752014ca45, 0x1764cf4997484e5d1, 0x11e600c22b2, 0x24b04b5e1039f11cb, 0x1f6b19dfa30, 0x26a84500f8459866, 0x1e29d2, 0x2e378a8d54824e,
0x5b6b9972421, 0x9aab955ba4, 0x132dac, 0x105a0b88f, 0xa654dc17be57513d3e0, 0x8ad765f1, 0x3ea99e090b4, 0x526a5146bd8, 0xc6d61196f1434a71, 0x5b6b8d7341f, 0x195262d9, 0x6dce09ef,
0x1228f502c15, 0x388f9ccf892382688b6d66, 0x1b93885aa55cd8, 0x58b8092b293, 0x4d90060161865, 0xe209bba8f9832ad7, 0x17bb0a0bcc1d8656de15, 0x9b869280bcb7099af4949, 0xbd85d1445441fdeb2e6, 0x26ad55b291a011c8, 0x40dfe2d6, 0x8d94586b,
0x9ab5d60bbc, 0x9e884, 0xa4948c99, 0x269e4412bc54a270, 0x26a4f4a8bb57b265, 0x9952baf1, 0xc96bb176ca8, 0xcaa05740d9, 0x9b916402a6, 0x9b2023e9d0, 0xbb4fd88f10925d362e7, 0x4d2f26c8c5c80,
0xd8c4a0f5, 0x4608b4c9d80441, 0x4d11f231ffab2, 0x1c065a5be1ece2, 0x88f12223315, 0x14a80e4e09396286d, 0xdc993439, 0xcf19fcbb, 0x37c6aa630c2b3f, 0x9f5442894b714132335, 0x8e193e7171acf19dc52, 0xab95d3fc,
0x2f291c6f23a17d014332a8, 0x9a2795d0b8, 0x15c675, 0x9ae99d3890, 0x23c489fb, 0x17c9e79b1, 0x11a4c4b8b6091ee26313, 0x2a3338, 0x111e8a, 0x1a401c70847899e89, 0x4578acdfd86268, 0x81c329733d5,
0x26cd092eb3d48246, 0x9b5b5742ea334f84309c8, 0x9aafd68878, 0x12ca0109b, 0xed5dbac5, 0x2f47d55c657, 0x5eb2ba65c9621165c04, 0x9a8e947246, 0x9a5e9329f55e2200bf3b3, 0xbd179d43afb620bd, 0x13763aa2542194c9996, 0x9112023f3fec8,
0x2452f04b11e5eb636c9, 0x4d7fcfeb3f993, 0x9aa014e246, 0x195f591f5, 0xbb17699c4bf035ecae4, 0x907212f6d73eb92c402cb, 0x190f55ed3, 0x2ec5db05cbf2e3, 0x9aa61ddbcd51926538294, 0x112222337, 0x2814767a035a8f]

private def tags25 : Nat := 0xb0089a28b244006590001112d04c6a6b8d032a83c100131c0808502c1a55327a840841e0008ce403640804800602052ffff03f6a54166f1e1cac430009e1476a

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid25 : mixedBlock 11 (pick history25 mask25) out25 tags25 hints25 = true := by decide +kernel

private theorem good26 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history26 :=
  extendExport a 11 mask25 export25 history25 out25 tags25 hints25 (good25 a hs) valid25

private def words26 : List Nat := [
0xb42753064a982, 0xb4753064a982, 0xb477064a982, 0x205e53c84ab23ff, 0x4099dc5f15642f, 0xb477064a83, 0x202005, 0x47706782, 0x1010926520f, 0x23b833527, 0x47706683, 0x477061a3,
0x8ee0c01, 0x17021a4, 0x4753006c, 0x477006c, 0x84ee002, 0x8ee002, 0xbcc900ed1, 0x95fc2955a7, 0x17d0060b, 0xbbc015bb, 0x12b81d5a4b, 0x1000000000007960b,
0x25700e4b, 0x8a0a1f5ab, 0x25240265b, 0x257007b, 0x17007b, 0x674054792, 0x2e002, 0x4915419d12a7c, 0xa740c6c, 0x109141840ec, 0xa8217d44c, 0x11c50be7fc,
0x2398617c6c, 0x47140c0ec, 0x455040c6c, 0x84393725c, 0x1140c0ec, 0x130c0c6c, 0x1140c6c, 0x1500c6c, 0x10b01c6c, 0x101c6c, 0x20041c, 0x2001c,
0xa8b0815143aa1, 0x158b0834d61, 0x158b083d61, 0x89082d561, 0xb44841ba195, 0xdc8403386a90ed, 0x205083d61, 0x1083d61, 0x15240a702bd, 0x4c60328f6ab, 0x4aa5054995d307e31, 0x10e7415d147ef27fb91,
0x10e7415d147eeffb91, 0x12f410872740, 0x21c10872740, 0x21c1083f40, 0x207083f40, 0xd844ca5a3, 0xa4a28448db1d, 0x8be2870874ed, 0x22f8aa69eda190ed, 0x117d41502add59b790acd, 0x207083c6, 0x4306127eda190ed,
0x41849f2411d, 0x8c23009c35dd0ed, 0x55ffc5b55a80c13, 0x52550424a56a1aed, 0x2b2718216ac9dca76a7613, 0x4a555041e5c15d0ed, 0x5251424f923ed, 0x2aa0aaa8219fe5c153d5d, 0x151eda8a127e5c5fb0d, 0xabed45093f2e2fdccd, 0x12a85455955326455d0cfd, 0xa42a2849f241d,
0xa4a2849f241d, 0x864fb0191, 0x800000005aaa556654f6106af37adb34, 0x4a2849f241d, 0x10c9b0259123, 0x1906455061015d, 0x9f7c50e1015d, 0x93228532d681, 0x945087241d, 0x2390010de2, 0x11b801e55d, 0x1087241d,
0x3a3841eed0d, 0x6f47083c1d, 0x9c7083c1d, 0xa529080f435, 0x47083c11d, 0x47083c1d, 0x17b02905a3, 0x81083c30d, 0x81083c1d, 0x1083c11d, 0x21dab655e503f5d, 0x10fd2b2af385c75d6d,
0x10ed5b2ae91dcbfb0d, 0x2f5b1e74bada3, 0x21dab6574481fb0d, 0x853224295, 0x43f6c84481fb0d, 0x1083c1d, 0x1083c6, 0x4b592809541, 0x81cdf80d2a55, 0xcdf86052a55, 0x674064394, 0x10a405c1d4,
0x74df4064b4, 0x325db7f3ec81, 0x11f86052a55, 0x7df42064b4, 0xec8211874fe, 0x67c6112149ee, 0x7c6112149ee, 0x7c610949ee, 0x5efd7c2123e, 0x1d904290cc81, 0x1309fa4805, 0x467aacf86e33541,
0x7c61094fe, 0xbb86574cf3eab3a7a81e, 0x5ddee57774eab3ed0aa85, 0x816eaa8407810, 0x2174cf5d24f0806, 0x1d0caac83eab32f60ca93, 0x10810c84f0806, 0x9eba155d52d755214d2, 0x42d0ae874030ea5a2, 0x4c2e7c3094fe, 0x3a4985c4f86dd081, 0x1d2526acf86e187541,
0xe8aa93567dea4842a7, 0x1081b952c007, 0xa924fbec3081, 0x205524ccf84612a7, 0x20d524ccf846e17c1, 0x5524ccf846123e, 0x2a2aaea46b2ab624c2e, 0x85055505425a81546, 0x86c811f63e, 0x24aa567c339eaa7, 0x9e0cf8467063e, 0x24a55754b5d000,
0xc811f63e, 0x250f308d4062, 0x811f63e, 0x4ef0dd6e85, 0x4ea29c3015b3f, 0x2a4aea4f1336a7, 0x10281f63e, 0xa4efbf7e9afe3e, 0x14b537efd684a3e, 0x230d04a5ab4502, 0x265a84b568c14ceceb, 0x4b55d2d5a3999933dbaddb,
0x5a19c1363e, 0x2301951420eba1902, 0x5a181f63e, 0x2181f63e, 0x4383efdbd1a941, 0xa4f7bf7e9afe3e, 0x81f63e, 0x84065455d07514ab20aae, 0x46032a5d55d1d64aba902, 0x413e4d3bd06c0e, 0xa9565574355955d0a43e9970, 0x10c6e59f79de8235ade,
0x10d259f79de8235ade, 0x437f4cda97a0b80, 0x52abaa5ae804d2, 0x866ea0cb9ba552ea56450, 0x43a64d3bd06c0e, 0x219bd87ebbe670c7970, 0x43e4d3bd06c0e, 0x4000001bfa0c835900810, 0x130ca99b57aceb55293, 0x43e4ddd06c0e, 0x154eaaaebe6556e1d810, 0x200d46bea48f43546,
0x64ddd06c0e, 0x4ddd06c0e, 0x56a097e128c0e, 0x5e097e128c0e, 0x4bfd2c0e, 0x117ebb2eb204c2e, 0x7654004d693, 0x100120140016364003e, 0x40003c0a19d552f54969450, 0x4054df3aa6abb5032280, 0x89d2c0e, 0x8000079baaa5ea806,
0x10003cc783bf73aa7847f202, 0x804b9d505e2ab740e, 0x37a065cea83e1155a55ade, 0x40cb9d505e2ab740e, 0x14c8250593f30bdb1e85, 0x10413dd4f7276a6687d66d7c1fde, 0xdb56099e41080ec86e553, 0x200004783bf73aa7847eaa02, 0x25cea82f5fb740e, 0x8000304a8b3aa7e92a02, 0xcea82f5fb740e, 0x107280ea500,
0x12a82f5fb740e, 0xa4210321485, 0x520892f40e, 0x20892f40e, 0x892f40e, 0x1040631655, 0x8f20fabd55fea4fe, 0x2393e1cd9f525551, 0x9ded5532f1cbaa8cfe7, 0x26f8e5e39759c0e, 0x8feb0321c0e, 0x11c90321c0e,
0xe853a1a03e, 0x196b431c481, 0x6452c9403c0e, 0x4000f0134b252f654340e, 0x4611e8c339d52ea8b2b2a0a9a6e, 0x2000797410401c806, 0x22dbac4f8cea6e, 0x32a0175a93, 0x1011674abb69b5d5ff55240e, 0x10f0321c0e, 0x10321c0e, 0x4a907df2a4a843,
0x9a089f240e, 0x2f50484b2fde, 0x1341121c0e, 0xf946bd03e4e, 0x279fafba4c81, 0x4f3dfa8e4c81, 0x15174d413ae7, 0x54016fe0, 0x2392a7ea9406, 0x4aa52a80ca4810, 0x40aa52a80ca4810, 0x2020a98ea1d6425246591,
0x157185575f32a1b750a0aae, 0x1b0ed04aa7aaaa8092, 0x205121c0e, 0x1120d40e, 0x10000000003c948001, 0x54c7a098673aa15d50f1f83f3, 0x2004890e5be, 0x890e5be, 0x1121c0e, 0x11e8619c30f2ad7315a2, 0x41155cbb524181, 0x201155cbf5284202,
0x812fc9087de, 0x114b03c0e, 0x7450de01fb202, 0x1000021b50195557b9d53c233d9156422, 0x2033cb07240e, 0x2033cb03c0e, 0x4004b03c0e, 0x2a50a043213d753206, 0x754aa05950c86475592ac9ab214e, 0xa8320153750c86475d557946b217b, 0x832952a528c2950000, 0x4b091c0e,
0x401d4703c0e, 0x16be828425507c90ada93, 0x14ce828433aa0fcc954202, 0x4014b03c0e, 0x403a09b8bf2d19664c693, 0x20e828426faa0fcc954202, 0xa80743717d210ada93, 0x4b03c0e, 0x2b709ba67e4015fe, 0x8000003995507d212da93, 0x821907c9015ade, 0xac833a902d40e,
0x224103c0e, 0x2aa337d953aab4701, 0x823907c907de, 0x861554cf9204e, 0x4103c0e, 0x103c0e, 0x9470e246, 0xda956a0fc081, 0x94703c6, 0xe98b121c6, 0x98b0321c6, 0x98b121c6,
0x118b340c6, 0x118b02d46, 0x8b121c6, 0x8b03c6, 0xa9494b875c24c0, 0x130801fa4d, 0x138f034c6, 0xabef82103ecc0, 0xa9ba4210e921d6cc0, 0x54dede10db4126c1, 0x1530bc2103ecc0, 0x15309e103ecc0,
0x98b49b6126c1, 0x2ee1d95d1d411e5c3ab, 0x20f43213c29275a2, 0x40b75542120aaf80, 0x13578210e1156cc0, 0x135782107156cc0, 0x40b65641e80494, 0x205cf2b2a7e8043d, 0x32359068dd41, 0x1709e103ecc0, 0x41bba5654210e156c1, 0x41bba56542102d6c1,
0x6f56508c1b6a7, 0x8fc0624a55, 0x83708e4a103ec1, 0x13dc103dd41, 0x80b6ea2f, 0xb842f081f62f, 0x17085e103ec1, 0x1709e103ec1, 0x8330c20816af7, 0x41bbd654102d642, 0x117c3024a55, 0x1d0a43c1c62,
0x836a17b182546, 0x8370aca103c6, 0x6520cad, 0x83709e103c6, 0x8177486537b3216b642, 0x205de0841beb23f, 0x1709e105946, 0x4dfaa0d9a15492, 0xca40baaa5ea8086, 0x52353aaa5ea80a450, 0x1709e103c6, 0x6649281255,
0x293755f9b381546, 0xbba43e302d46, 0x1708f03c6, 0x139a303ec1, 0xed8f03ec1, 0x13f8103f40, 0xdef8103c6, 0x1d24210625473, 0x10e1e5517ad6a8a2, 0x961947e8022, 0x13f82103c6, 0x13f8103c6,
0xedbc103c6, 0x10d38154d0, 0x17a494800e9d4, 0x13bc103c6, 0x138f03c6, 0x20c303ec1, 0x204c303c6, 0x54c753e555425246591, 0x9b6d5532f1fa9cfe7, 0x10ed4503e412, 0x10ed4503e42, 0x54aa1550a7e46338d522,
0x1354503e42, 0x204503e42, 0x203e1e9d000, 0x12dc503c6, 0x204503c6, 0x20503c6, 0x1fb02d5c3, 0x1fb03dc3, 0x29b03c6, 0x2022a543a0f64122, 0x433c0544, 0x4303d44,
0xb9211c35bde2, 0x43023c6, 0x4303c6, 0x293c046, 0x1010c00da102, 0x2929522b64a5eca804, 0x292522b64a5eca804, 0x4b3c05a0, 0xa4deaa930ce7542baa6ae804a2, 0x10102cb3a4046, 0x8081659e3546, 0x10102cb3c046,
0x5a00003fa3fed, 0x4b3c046, 0x13c046, 0x1d26c4bfc73, 0x3a4d81fc73, 0x1758d402705ab, 0x49007c6, 0x1007c54, 0x82b7c6, 0x1004f46, 0x1006d46, 0x1007c6,
0x12540a48ad1, 0x1909bd564261d84251c8d65609cb1, 0x4b6bec73, 0x332a0077ed, 0x19082ab2116c213c6b2bf24b1, 0x754ba108b6129635927d72f70, 0x849909e129635991f932f530, 0x10003cdeeb3000c806, 0xea8de13c213c6b32093ed1, 0x108109e129635991f932f51, 0x5cc750619c3f7bf51, 0x1097421164b252d55654364a0,
0x210421164b252d55654364a0, 0x9ab25433, 0x20202341df72f3, 0x40ac86d3a4ad780642, 0xa98d65aa634255bc59e42, 0x2020341df72f3, 0x20213cd5bec6, 0x2013cd58f6e42, 0x2006aa15140c7a3f6ab, 0x41df72f3, 0x83bec73, 0x5d2a152d747212b432,
0x174a854b5d1c82ad569dd, 0x8b196a0b5411, 0x83936d3, 0x47a0cb746, 0x1072473, 0x103c73, 0x1091c6, 0x400000000071c295c3, 0x52abaa5ae80494, 0x8300f5c3, 0x9f46032a4d, 0x103dc3,
0x103c6, 0x808001a5d4, 0x1181ab32a01747d4, 0xca55754fd76d64d50d474, 0x194a854fd76d42a86b6d4, 0x6426f559098673aa10a92aba4bde2, 0x4b2264149203d5a00, 0x32137aac84c3bd50849555d956bde2, 0xa542a0da891c2d, 0xa542a0da82905d, 0xa542a0da8905d, 0xa4a2f8605a7,
0xd9fc00e, 0xa542a0da89344, 0x214a472c081, 0x2f0c339d50abbaba5d2ae391d213, 0x1010ec2eaf6a0daa95f5e5e6ade, 0x14aaea96bbaebd04, 0x2021d85d42a5db548ffc216ade, 0xa542a0da890b5, 0xa542a0da890d4, 0x5e1866e60dbad855dae6191d213, 0x14a8541b51202, 0x2ff5d50aac959423,
0xb4c60012cced, 0x169fa8367fae74213, 0x2d3f506c6ae74213, 0x2d3f506dc3ae5a13, 0xa542a0d8d0cd3, 0x105e0b, 0x2ff16cb5928473d, 0x5a7e2db8ab2508251, 0x47be2ab96ad0251, 0x52a116dc3bcf4, 0x5fe2ab8671817f1, 0x14a8541b1a02,
0xd9a0da51, 0x40001ab14a6004, 0x542a0d8d0d4, 0xe853ab32a00423, 0x1d0ceaa8eab2aaaad4a5410, 0xa85415751202, 0xa8541571a02, 0xa8541b1a02, 0x2a09b42da3, 0x5eae02d6d, 0x3a17400610, 0x40401d20,
0x56a5dd95901123, 0x158a7233806, 0x15a8574a0e02, 0x200000752aa857c0a82a50820, 0x16a8574a0e02, 0x152403dcea0, 0x10003c05a12b7c0a804, 0xc95542bf3eb5d2a8d691aab, 0x2a15dbb0703f, 0x5cb260d74685ba3, 0x5da6f2acaa831d270, 0xa8574a0e02,
0x2a5995096464b8a533f, 0xa667450370523, 0x95490012f, 0xa85410703f, 0x150a820e02, 0x8b071e3, 0x138a0e02, 0xa820e061]

private def out26 := words26.map unpack

private def export26 : Nat := 0xf0020f19020804883000000000021000200000200804802000020080000000010180001000000000400002008000408400800040620000060100800040800140

private def history27 := pick out26 export26 ++ history26

private def mask26 : Nat := 0x2401200020000400040000002000000024002000000120000000000000000410000000000400000004000000000f354068200840003000214298030f80d00e06b005006a0054e14080100320000e00882618a7c700eba5a4860102000a00200000001009000c000000600502005447d0000080045fe101817a800c57310495200000000000000200201d0000f82a804d55f01dff7ab5601ec9e2778800295ef97f0004a5600806800000056510ff7f0004100080d04010a00000000879c60800000000879c6987800280000000000418f0555820f200018f0e55840e200a00090000020000a00ce4929840000a40ce81298620000100200000490202010c4800000002080c18206000638d76369514a40502ca8f8ea6104618fca48122a0847a69c70e940044091480042004120481040100300800280000c0605c4c4481000044001480114a71164080084000000000010048000080001000c0024050000008122000000800000000000200000004010002010008000001000600000000010018000002200008040022065001004bc8202400020800004088000000000080002000000014020c405c70f2c0806801400002080800000000000a803024000000001084004080200002e20100000000000001001c0800000111820004000000000008082000050000084424fdf5c882a80230a3000000018002a202cc001ed1801562b0a7ffde12188a7550800056a3302002c00002000000000000000000000006e1b48200000000020000000904020000000000000000000040000200000020000000000000000000090210004a20088040000080000000000131000800004002000010000e00000000006880300401082400000808000400080000280000180284cc4da917340008280d8f7feff40091046440018d53faa001800000c5000000000000040000000080000000000000000000020400010000401540030800820021000a000000200110f7dfddfc80300000000401008000810109fd133fe762ef4631000

private def hints26 : List Nat := [
0x3b04677c258aa, 0x85273ca3c28, 0x593c8849142fa, 0x769602b1e6, 0x768fd27b0d, 0xec11b0d48c9441030e, 0x1d9510048a8a3afe, 0x3b41e08d86844, 0x560a9335, 0x7190922a456c1ddc899, 0x26b0e2c9991a65, 0x146d891e0ae,
0x11a23c498cb5ee98d1635a, 0x8bc660cda2f, 0xee20823490391a215b, 0x193c58, 0x76ed5d8a33, 0x20f45038d93258, 0x77148edb0c4523a98f41b, 0xee20823490391a395b, 0x15098db08e6, 0x3b9287350c9db, 0x110614a6226836469b3c, 0x554adb3a,
0x10e88e28e66c05b3d, 0x7608d2385941e9198b499, 0x9ad2d370, 0x279aca604a837da586d, 0x1549ca86, 0x6feb613798b, 0xdf9c1ad8, 0xb21f231eac15785f, 0x98932939, 0x38a712a8574b88, 0xe499e, 0x12fa6a4d850cd219d,
0xd79ada65, 0x767ed0e9e03ca92d32c0e, 0xb0974b89, 0x2470b26425f12e, 0x2bf05d6d2862383797596e, 0x1e5146d65ac22c, 0x83640cd30ca, 0xce6996c3797e4a15728be, 0x1054d32d87e4b9571b8b, 0x4ac788433ff4cb3089b257, 0x163cef, 0x2bae35f9ae5568788dc086,
0x4a05a, 0x441852fb1aea6b, 0x11c94d2c11a06e5492c9de, 0xa31cd0b279062228, 0x6a05687e0f1, 0xdf5c2a84, 0x509332b8975391, 0x6e1ccad7, 0x795ac0a3, 0x1238597cacfccea48, 0x86d0f9fb, 0xb6d6f8b1,
0x2c430a86, 0x2a45a295, 0xde8fa, 0xad55b39d, 0x256896570785d12e0, 0xbbd782f4758e9dd4281, 0x4d24c1f6a39, 0x5b0d223c, 0x9ad2d327, 0x9712d2b5bfa8f, 0x2ca28954c19e521d, 0x48e16504ada3c2a3d449f2,
0x91eb0b204392a991260, 0x4b0468ef152, 0x2404c8c4, 0xc198088f, 0x1c5ae310e79cfcada, 0xaf6b954a38c, 0xecf01fd, 0x214a29b0560d35d56, 0x4b8b628283569b7b, 0x835699e9, 0xa654c3fe, 0x146c2451e,
0x12552288caa5105f6503, 0x2dc5b4b9573915, 0x11f41b621c208a, 0x24ccfb53, 0x2ca56eab16011d, 0x141332475bead7, 0xb50ba971391, 0xa394f0f2, 0xa7d65304, 0x4d095e2db17, 0x7edaf8a3, 0xc899021b,
0x26d4eb431ce278, 0xecb219fa356ed85233, 0xb8cba971391, 0x206b2416a87d0daf9, 0x81c6e53140a, 0x2470b32f8c81a1, 0x91c2ca0f48c5fdde03d, 0xa79471b6, 0xd68c1884, 0x7919f, 0x80aeb84a8ce, 0x7777e0814349c914f049e,
0xa46d3c7d957, 0x1248593a05c4b24d9, 0xcb191263, 0x3b11c51d15afe, 0x110411a3e48d04cfa8bd, 0x166efc411875c8463bb, 0x8710dbdd, 0xb28a1139e4, 0x4a09145e9f5, 0x16b3e8c22e47feb596c9b8, 0x8a10e32a, 0x3f42bab916b3ff,
0x40d64c8e0a335a, 0xc84ee9cd]

private def tags26 : Nat := 0x606ac0a021024866502101489021171204184320b048020cc0300800004840107900af022a909c008400021a88215c401cc2048402002021320008022b401c0

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid26 : mixedBlock 11 (pick history26 mask26) out26 tags26 hints26 = true := by decide +kernel

private theorem good27 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history27 :=
  extendExport a 11 mask26 export26 history26 out26 tags26 hints26 (good26 a hs) valid26

private def words27 : List Nat := [
0x25f3863243a4d, 0xa820e14210, 0x26a820e0cc10, 0xac612d8e702bd, 0x154dacee6caa3568135d, 0xa4371dd842eaefb9595954a92aba2, 0x200316e3842eaef3cea8dcd55d793, 0x20000d43b5d29e902a37, 0x26a820e1410, 0x1d0ceaa8eab2aaabfe05410, 0xa820e1410, 0x1589b0072650,
0xad20a809932bd, 0x54107050bd, 0x5410702bd, 0xa9aa0d9fe050, 0x9aa0d8d07f0, 0x13541b1a050, 0x5d63515e29d754a3, 0x26a820e050, 0xa820e050, 0x2b4d9d5e2ac73f, 0x2020b1d6a0, 0x569b3a81ac533f,
0x22a8260a02, 0x13d41075960, 0x4ec2bb6f861ea0, 0x14a5bb3e040dd4, 0xa5bb2b604149d4, 0x203cbb2a7141a1d4, 0x3a1d95b3a8624e3594, 0x10ba194aca876400bd4, 0x27a820e0a0, 0x27a820e02, 0x932a08386fd, 0x102a08386fd,
0x554b76d950033ad, 0xe8aa990705d, 0x17715410705d, 0x1d15410705d, 0x205410705d, 0x1b6da820e02, 0xac84aa0a834a33f, 0x20500654e, 0x40a820e02, 0xa820e02, 0x450703f, 0x21d94c02de12,
0x10629e93c62, 0x20c5073c62, 0x4e1a9a71dc63, 0x208c124c83, 0x1f1c036a181, 0x12b99d7575b7bb22d5631, 0x418a0e022, 0x9a107bc2137b, 0x7450734a2, 0x138e0bad281, 0x8a0e022, 0x8a0e02,
0x1345025aa30, 0x4c3025aa1, 0x4c300552f, 0x98600aa1, 0x268a00aa30, 0x1357600aa1, 0x2ad0aa921012f, 0x268a00aa1, 0x8718d52f, 0x4500552f, 0x8fb091aa30, 0x19121152a1,
0x8a00aa1, 0x8a0121, 0x554001b3f, 0x22ea82476, 0xb81479ddb3f, 0x6c5081c3f, 0x45081c3f, 0x228407ff, 0x13450680ad, 0x6c50806f, 0x52fed908581f, 0x5febb08581f,
0xbfc508581f, 0x2a6ae85875, 0x4508581f, 0x450806f, 0x9e2835e1f, 0xeb654101a0f, 0x13c50680f, 0x6c50680f, 0x450680f, 0x1164501a0f, 0x9aa083de0f, 0x1354101a0f,
0x134501a0f, 0x1494c3006f, 0x250dd45006f, 0xa41755f180b6bf, 0x10fc250a124a3, 0x10ec5006f, 0x14945006f, 0x1345006f, 0x645006f, 0x45006f, 0x22d8a005, 0x2b28a005,
0x77cb0a850f72d, 0x13c550a04d, 0x278aa1401, 0x278aa003, 0x278a005, 0xa5c0d2a85, 0x128a6004, 0x8a6004, 0x2b18014362, 0x9c50347, 0x138a005, 0x553aabaa0635a50,
0x55c615d5492635ce50, 0x5ca924133a597, 0x7dd3aaba0e09b5, 0x8a0580, 0x25c84a005, 0x25c8a005, 0x6fce005, 0xd8a005, 0x84a005, 0x8a005, 0x251cea0023, 0x1010164,
0x40000040000240cea80f6, 0x290ce005, 0x4a6004, 0x29124801, 0xa4fbf0482, 0x64c9384aa4f, 0xa4fbf006, 0x149f6005, 0x29706005, 0x46ecf921e3, 0x2912005, 0x8195b006,
0x1032a003, 0x895d005, 0x10235a43, 0x112080b0, 0x112a003, 0x112005, 0x13b512060, 0xccae921ae0, 0x10ea81dee0, 0x4e100ae0, 0x4e100a3, 0x1080597,
0x2100a3, 0x15061a4, 0x15d0a6082, 0x15d04a602, 0x1029164, 0x15d0405, 0x210618e0, 0x11aef81a0, 0xae869e0, 0x15d0160, 0x210160, 0x210283,
0x21005, 0x20184, 0x12dc481, 0x12c781, 0x20481, 0x2005, 0xc, 0x24, 0x11ac0ba782, 0x8d65d03f206, 0x23901c582, 0x23583c082,
0x2303ec082, 0x2303c582, 0x64be7b0dfd4382, 0x64be7538d4fcc482, 0x87b54eaa98482, 0x743e707fa782, 0x75e707fa782, 0xebce03a782, 0x7427554c34762, 0x10025c6721ab8406, 0xc8652d4a2fc62, 0xca832d3a7861,
0x75e3d3a782, 0x3a6d16a60fbb5, 0x565e32aaea85822, 0xca83593a782, 0xebc0fa782, 0xaa5e3c2543, 0x260b9c0c582, 0xdbf6c0c582, 0x1241bd9c21076, 0x6432a4bd3c96, 0xc9a5a5a94582, 0xc865497a782,
0x12ca07a782, 0x42a16c73d5a2, 0x40807827d4c840c56, 0x2000550642e0a5456, 0x499340521690c804, 0x20000b5554840147ddd4852e68e0, 0x960c5d3c96, 0x9d765643840a9d4, 0x12c18ba782, 0x12c0fa782, 0x1b00fa782, 0x765c6e2c2ba0a7,
0xcccc8042782, 0x2003a782, 0xabc2ded4582, 0xabc48cfd4582, 0x157891854582, 0x56775556404057655d20a402b20ce, 0x56775555401aa3d291a4ce, 0x15785854582, 0x228082, 0x2a0494582, 0x20694582, 0x1060028ed28205742,
0x15d6ae8080472151655402b210ce, 0x200d91da5040a80, 0x4004582, 0x9c582, 0x1550cceca8d0091cc9c1c0e, 0x42f18d097aba84ee72e65132dd2, 0xbc00067718c5812, 0x4001c0afc2ea145d2, 0x20392a784a0dd2, 0x3baa10200612cdec02a90ce, 0x13800164841e12, 0x1d04083c50faa4de4c020ece,
0x27718c5812, 0x27718c582, 0x2d18c582, 0x2d14582, 0x4dd56c3c782, 0x8c084582, 0x2022dc7, 0x4084582, 0x14922c755, 0x214922cb5, 0x40800655, 0x134a90a80c1212,
0x104a90a80c1212, 0x80eaaa98e4107680a2, 0x11f494a806095d2, 0x40c2aaa11d4a1aaa95d2, 0x2022cb5, 0x175800ea4f, 0xfca8c2c15036, 0x11aa34582, 0xa80b1fe4f, 0x404582, 0x1014582, 0x4582,
0x5a00082, 0x128582, 0x33e69d6d182, 0x17030782, 0x1d0282, 0x200082, 0x1068682, 0x4d0782, 0x890782, 0x20b0782, 0x10782, 0x80007f564b0382,
0x10f8560782, 0x210920782, 0x21120782, 0x4600382, 0x200382, 0x40082, 0x82, 0x2000000002a42ba05268d1, 0x6ce2d2687, 0x10a527802, 0xd8dd20a405, 0xd810852687,
0xcd81052687, 0x929243f40, 0x81b67, 0xd810642687, 0xd81052687, 0x66c3d6687, 0x6433210ad5caa48d1, 0xd81127387, 0xd8112687, 0x407d0421e095a2, 0x10ba2e86641e09456, 0xbac84210852f619f500,
0x2eb21990ae84aaf6170851f, 0x5a03b9e377, 0x6c5d7ac05, 0x23930bdfca170177, 0xd817ac05, 0x1b0822405, 0x1b022405, 0x1bf0c001, 0x855a1c06, 0x3604001, 0xb7c1c06, 0xb7c0321283,
0x1b0802683, 0x36100401, 0x116f206, 0x1b0802b84, 0x1b080584, 0x3610001, 0x116e783, 0xd8fc242283, 0x4000000000060e405, 0x1b0424283, 0x1b0426401, 0x1b0425201,
0x9321540ce2ad, 0xd821206f, 0x1b042405, 0xd837405, 0x1b02405, 0x360001, 0x8fde002, 0x1f0fc020a7, 0x108de41c00e, 0x10000010000243c01d, 0xec9405027, 0x8de41c06,
0x8d21e904e, 0x1928955f79abe0, 0x5400e, 0x521e904e, 0xa43d202, 0x9821429091d, 0x9640fb002da00, 0xa965be3e8254748aaa5551a50, 0x95644806b51d22a8200, 0x190cff8027e67642179b54a8d5d, 0xa41ff8c15beaea8f225406, 0x82d64ea1002ca2,
0x14b463180164004, 0x1d08046a9072d, 0x1d0806a9072d, 0x1908a01bb72b3b210aea802, 0x268524ee85d2e45002, 0x642508082ce9722954a04, 0x29282c18e19991cda4a900, 0x1d0806a905d, 0xa4fca01bb7b3b210aea802, 0x1d080e9053d, 0x400f0410f00210804, 0x562802aa4c2909663835d,
0x1492903c61, 0x40470801e1d4, 0xc8664a001d50e426b4d5dd4, 0x29300061354ac8e74a9aa990, 0x14cca840136bbaa9f9f969ad90, 0x4009d080e905d, 0x1d080e905d, 0x1080e905d, 0x2a303ba02cff, 0x80e905d, 0x158d4160a7, 0x179291d2042,
0x54c03059dbd9d908575401d4, 0x27530c01677d5543210aea802, 0x2a600396d6557642f6baae4a562, 0x33aad9548add33ab4b0b29096, 0xceaccec800ab4b085a9096, 0x149bd801f436a685a90219d0, 0xa83ad478a955012ae, 0x192cbf9e33c61aee8002, 0x293001da72ab0dce90219d0, 0x75df42009f593987cded64206, 0x13001da72ab0dce90219d0, 0x9d4de4a00a49e4210a802,
0x19d59928086a874f14021954, 0x4948e9029b1, 0x1300033557987cded642aa04212, 0x4948e90296, 0x2b3001d436babb217b5d572536f62, 0x13001d436babb217b5d572536f62, 0x491bbe52042, 0x270002832a30fbb5, 0x1f0132a7ae8006, 0x92371d2042, 0x2b79595010a0779a8dc06, 0x139dcaca808552efe865e6ba1b24e,
0x4d5e56404a977db2f354a7d7212ae, 0x4d5e56406977db2f354a7d7212ae, 0x98f54041af7d64320aea802, 0x5c6e505f, 0x131aca80372efaceac82baa3c5e, 0x95640c3a83e82baa3c34e, 0xabcac80d2efa565e6a92a93214e, 0x263d500e1faeec82ba2bc5e, 0x1f9012a7ae850804, 0x15f59006f86565e6a92a93214e, 0x494fa52042, 0xadfda045e,
0x9291d2042, 0x86e91caa02, 0x2d011a6022, 0x8081d30e7, 0x9291d202, 0x40400e, 0x101d202, 0x139ab19c00e, 0x455921e17, 0x4a5392e35c31, 0x2685c092, 0x8aa72406,
0x8ab2406, 0x1140c06, 0x20c6b0be0, 0x19500ee0be2, 0x15b405492d, 0x4007842bfb18f34bced, 0x80e1e7, 0x101c06, 0x20e9502d, 0x860f04d, 0x115520201, 0x920904d,
0x9bb810304d, 0xc8703052d, 0x8f03052d, 0x17b80b5243, 0x17ac07507, 0x8f0304d, 0x100104d, 0x17c809507, 0x2f001507, 0x5a00201, 0x200201, 0x2f1e002,
0x2f146801, 0x297001e2, 0x2f14d001, 0x2f14007, 0x2f1a0062, 0x2f1a003, 0x5e00021, 0x5e0001, 0x86e805, 0x10d003, 0x200021, 0x10482c0,
0x13b7799551aa018406c81d0, 0x36ff2a0062842540c8d0, 0x824124d, 0x13818241, 0x21048241, 0x1048241, 0x152808085, 0xa40407e, 0x54007981ac80a155, 0x41c105804, 0x2ee10034b09c0f20ce, 0x54b2b2701c11608900,
0x965410400001ce, 0x175a809d04b082246ce, 0x177748285d04b08224b20ce, 0x5ddfc3c2e826dd08484b20ce, 0x806407e, 0x45bcc02ce, 0xb4014339d284ba1a5be, 0xbc00c33d9284bae0f24e, 0x10c5bcc06e, 0x45bcd404e, 0x45bcc06e, 0x9c005381a803,
0x4320059c01e7, 0x57574aa063c0e4004, 0xa8a101590a096282642, 0x27b9d005d29612842642, 0x1d15c100064004, 0x1045bc07e, 0x42aa0a0001, 0xcc801e52c250802, 0x45bc07e, 0x290255e38254c04e, 0x290255e3825c04e, 0x400182407e,
0x55e3825c04e, 0x5e3825c04e, 0x82825c04e, 0x2b2086d0c52c5002, 0x9ab2a0930c252c50802, 0x46b20d30c25b0450802, 0x46b20f0c25b0450802, 0x1003c20825c04e, 0x420825c04e, 0x40825c04e, 0x8254c04e, 0x825c04e,
0x82407e, 0x100cc801, 0xa741018304c801, 0xa74018304c801, 0xa7400504c801, 0x11400504c801, 0x400504c801, 0x5a0bb0c5481200]

private def out27 := words27.map unpack

private def export27 : Nat := 0xc304004b800220e804001800040040200004000100040200004000040400000000000000000000000000e0000000000000000000000000000080000000000000

private def history28 := pick out27 export27 ++ history27

private def mask27 : Nat := 0x240004002401240000002000000024012400000004000000000000000410000024002400000124000000000f3d40380040001010004be000040010000e061004086c0010e16000100790000eb0004010010700c3e30a00044f900c004048044ac2fd06892f3a598178040087b0d7000284010010000e1e842454910085088029402103fc220028150000dd2eb46d5ff11dfa46946d5f7105da6c246c58972d000eb0601f27ff000c050d008fdd0000000080a618618543402eaf6f850804240462d7f87bb1428b0e048200220810105040302200810b89070202220a40c2c1ad8c20002c084a5ac8c6000a40c2cd8c0e6000ee321d48a06200281211c4379010806649c373941a679f77bf9fb4b4638ff6bf9f96b44618fcd58122a084fa6bc70e0000d008b48004000453e0000400008000000800004170184c6cd40000001054003b1e7151490548020040800201004000200020000001c20050008008122000000a08200000001a0000200400000004100b0c0000800a1000000080041000000088000004002a08110000000a00040202000104042002000028000950a000000000220c08440810002009210100a20008000200600002a001048002100000400040a22001026e03000000000000000014080000100180080400239000000a2820000901690010047fd58b0730822821000220240000880280000a588500b0da966d54d9100755cdd5083008f80082000000800000000000090901300120ad5c108000150002200000010400080800080d85000678000000002002002080100889f0990108800200000008000881501c0800000040800131100800000148800037bb9e0bda03e13060a8b0040100040c004a2001040000460008800a00220d8edde20e3408aeef9f9f4fa9e4001002080801c44b008000010001040000000000000000000000004000020000400000067f0480b100040011e08208000210c00008000010000200772156801e1e58040d941cc4c2bb42fed41fef603cbff4bff6efcffffffdfffdff

private def hints27 : List Nat := [
0xbae43829, 0xb6b0a0e, 0x1300161f58f, 0x5a4f893312, 0xb1959bf1, 0x5951c930e623f1, 0x202ba19a88d669b66, 0x54b38f545d021d, 0x261420200324aa941a3, 0x1400660c4b998629e, 0xd0993c89, 0x1b831241b3d,
0xa1186447490fcc4f81d, 0x2641c16e3faf3, 0x12024233d, 0xab84068ec7c14832d00104, 0xa7d5dad9, 0xe70974a14fb26, 0x10005a5037c74c23, 0x80d60a7037d9ec91, 0xce59548c, 0x130ae9262d9, 0x5997c59ed5d8b8374fd47f, 0xabb1846e5ad,
0x1524346d4c8594d6121cc1, 0x4c02000b4e21f305, 0xb2d66297, 0x2fd8010ccbfd87975, 0x36c7390f860c246f470, 0x313847, 0x313848, 0x313ab760c03564175, 0x141e2ec54ce995493, 0xa3e59bb4, 0x793da7692b94a0ef, 0xba1ce7dafe9f34ee,
0x189df7bed4a4e31c74cc, 0x25a15ca0ae660650c, 0x1009ce103, 0xa90a2c1b, 0xb35d7cae, 0x130cd5982bc, 0x4366438a, 0x4355338a, 0x39d738a766b8d5, 0xcc9a145b, 0x19632b936900fbd6c, 0x18a3149ed1bac098c513,
0xc4ebf980ca9, 0xa0173d33, 0x313b1f15eb996ea89, 0xb45d2a70, 0x29b172e41e02a3, 0xc518a44c05b41c3a82e433, 0x189d8832062abc17ac74, 0x314898c5036f5a42a, 0x189f4a32062b188d29fb, 0x62886b13cc9571, 0xc4fa5361b0163e9644405f, 0x6946619d240a00,
0x131a5150112, 0x1318a3148e95fa2c82dad4, 0x36871500, 0xc4ef91f1d4d9ff051e2557, 0x6aad59a799a, 0x1055b1d0c, 0x62763e1f83d938, 0x62706954281c0a, 0x7eef96a956a, 0xa5e9bae7, 0x3a0742e31c6d4b, 0xc4ef913facf7c6b29174df,
0x20e0c26d49e4e8b57, 0xc4edc5bfa4d0bc93cf4ee0, 0xa947abaf, 0x106e10cf2, 0x837c0a763e5, 0x18a71430463b0ee8b2d3, 0x6281ce41963ecc, 0x628c5344621304, 0xe4aca593c9e, 0x83a548bd3cb, 0x20ebe259e46e76bbd, 0x142a84397,
0x313bfd7f93ac5b34d, 0x189db0288, 0x692389a40b1]

private def tags27 : Nat := 0x800000120010030000100180009001808c00034199444c1144002606200010065c0071000009c0000022c0000000024c071200100001140402b80c00bcc00200

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid27 : mixedBlock 11 (pick history27 mask27) out27 tags27 hints27 = true := by decide +kernel

private theorem good28 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history28 :=
  extendExport a 11 mask27 export27 history27 out27 tags27 hints27 (good27 a hs) valid27

private def words28 : List Nat := [
0x40704c801, 0x32a0420400e4004, 0x104c801, 0xe802, 0x20802, 0xc802, 0x249414903, 0x4a0068000, 0x2a0435401, 0x2a1425403, 0x10ba17403, 0x268414d01,
0x2928014d1, 0x208002, 0x3a0417401, 0x14a402905, 0x40806, 0x14b40342d, 0x252802491, 0x12c8ad7, 0xc940d2d, 0x159017, 0x12801293, 0xec8993,
0x3a5000413, 0x24864901, 0x2080c901, 0x248424901, 0xc806, 0x21002, 0xb5b2d07, 0x12e851, 0x3a2843, 0x5544ad, 0x14a42905, 0x524a4905,
0x10801a55, 0xb5406d, 0x12540a4d, 0x2a3546d, 0x56402af, 0x55404ad, 0x742e851, 0x54006, 0x5a002, 0x81000, 0x41002, 0x4a068000,
0x64002, 0x24800802, 0x45000, 0x248000802, 0x14b4342d, 0x1d00ba143, 0x2a083, 0x209434103, 0x12640024f, 0x15900017, 0x2a08003, 0x3a280043,
0xec800993, 0x290001002, 0x29001002, 0x12e80051, 0xb5a12d07, 0x116d7, 0x20b2d, 0x20e9287, 0x20964c83, 0x408355, 0x1342a4d, 0x808060,
0x2164d, 0x1001e13a543a0e996, 0x1dd900013, 0x861485, 0xa41e905, 0x2a0005155406d, 0x150400c1a0a802, 0x1680f401, 0xb42c903, 0x106422524d, 0x134270034d0802, 0x100000000001e0,
0x10000000000f2, 0x40000000f2, 0x1012, 0xa98f5404377d64320aea802, 0x2685268ddd2e45002, 0x292802ca2, 0x1016, 0x20000000f0, 0x800000000000f04, 0x80000000f4, 0x1010, 0x208c124f,
0x1014, 0x2d003c3, 0x4000000000001e00, 0x800e, 0xce806, 0x134207034d0802, 0x2b0a8b528140, 0xa4a1010dd2e4250802, 0x1d2801da12, 0xb4d2d, 0x113e580d, 0xabb400b4,
0xc9405074, 0x269c20, 0x1901d602, 0x1901ec02, 0x23502d403, 0x74b201ed2bd, 0x20b000, 0x643cf801, 0x1b580037, 0x11ca4a87, 0x25990005, 0x248dc0c0,
0x6431808072b22bdaea802, 0x8083415002, 0x20b51e2802, 0x2264160, 0x2f08c05, 0x25914007, 0xeca75404040c481412, 0x1d15c000640804, 0x52dd48092551c0a086, 0x85e85d2e4004, 0xceacc8540400e4210a802, 0x2590b0480,
0x8086, 0x40540, 0x206cd5, 0x22843, 0x27580037, 0x200000000000f00, 0x472002022, 0x8fc061a55, 0x13420f78462, 0xacc80760001ca0, 0x4140304805, 0x41c0304805,
0x40304805, 0x1534dd400104805, 0x1552dd400104805, 0xaaa775400104805, 0x1554a5400104805, 0x15d000660000, 0x2aa05400104805, 0xac6b2a00087d9804, 0x77d7f54001049804, 0x1375400104a803, 0x159400d04805, 0x77d7f5400104805,
0x136ad400104805, 0xcb65654004100c805, 0x118d55400c300c9804, 0x1918d65400104805, 0xcb6754004100c805, 0xcb6655400104805, 0x1918f5400104805, 0x15a800d04805, 0x3205400104805, 0x42a1084a01862de3cf7, 0x137d086400104a803, 0x6532592940329165002,
0x137d06400104a85011, 0x100808ad1, 0xaae9745287862cb6784f7, 0x190ee400104805, 0x3218c00104805, 0xa800d04805, 0x1372ec00104805, 0x26e1400104805, 0x321400104805, 0x156b400104805, 0x105520008b7805, 0x105a0008d6805,
0x20b400104805, 0x23400104805, 0x7c200087d805, 0xf8400104805, 0xbc00104805, 0x8c00104805, 0x2000817d805, 0x400100ca803, 0x54b2b2029141160804, 0x2a5959011a08b04686, 0xe8676406822fe6c686, 0x400100c805,
0x400104805, 0x104805, 0x20001, 0x10004, 0x8002, 0x8198242, 0x428242, 0xf806, 0x806, 0x42a52a802d, 0x2152541a4d, 0x42a4a802d,
0x9259095a04d, 0x4a92ac042, 0x128eed0f5d, 0x42a6802d, 0x961d1e0277, 0x129402985277, 0x1f68e157e9dcda4250, 0x100a0294aa04, 0x131e0610204, 0x1301e0610204, 0x1010151e10204, 0x4b0ed8556a930a450,
0x1f030a94aa04, 0x25876fcd56a53a450, 0x6ff5a1d5e06793, 0x876fcd56a53a450, 0x840802d, 0x1376ff6406d, 0xf9aa92b804, 0xe9ba102343, 0xeac1e052d, 0x37ab0000, 0x1dd00107, 0x3a6e8f07ed,
0x4d386d605d, 0x9a70d802d, 0x9a3d802d, 0x1340802d, 0x104926704d, 0x40802d, 0x4f000, 0x13c007, 0x404007, 0x40807, 0x4007, 0x1000,
0x4006, 0x2002, 0x12407a44, 0x1287, 0x4e0005, 0x1d0069944, 0x168e40, 0x1d0069c4, 0x8034f67, 0x10069c4, 0x3a01c1c3, 0x1006962,
0x200b0bc3, 0x10026bc0, 0x1006bc0, 0x100687, 0x1000b27, 0x401038c62, 0x200143, 0x1034483, 0x8d507, 0x200283, 0x201201, 0x20005,
0x80000, 0x10002, 0x407, 0x206, 0x20100, 0x12f, 0x100, 0x201, 0x22, 0x8007, 0x84, 0x404,
0x406, 0x43, 0x2000, 0x1006, 0x4003, 0x20, 0x45, 0xd, 0x15, 0]

private def out28 := words28.map unpack

private def export28 : Nat := 0x200000000000000000000000000000000000000000000000000000000000000000000000

private def history29 := pick out28 export28 ++ history28

private def mask28 : Nat := 0x4000000008000000400000000000000040000000000000000000000000000820000000000800000040000000000a0100700000000040000740000800000018000000000000480000000100200001000000000000000000000000a0a00842001400b6c08a0b505000b4200000604040800000000000000000200000000000001020008242522800000020000000000202000001f6c500188a420030480ac0100ca0000420003e401e00180200018c82000000000108308308840000c200001408400004a40021620014000180000000400100000080000400001000000004008000110000004810440530000004000400000000008d201ca0e0c0000002e1802c0c30002280000528144e001a2f184000c513ec602a2d48080168eb02440108e412841c000180104100080008000000000400000000000000032031044300000000002000502cc082424280000000000000000000000000000000000000000000200000000000000000000000000008000000000004000000000400000000000000000000100000000000000000000000000000040002000800000000000011a10080000000000000000080000000000001000210000000c00400000001000400040000000100400201000000000000000000000000000020000000000045000000141000000000000000005b32100540004002000000000000000000002180280820200050218020100a0108054b1180400000000000000000000000020200000000300000000000004000000008001010000013000004c000000030000000400000000028120011000000000000000000000210000000010000082000000008000080c0000400a01012000000000000000000001000000000128c000800000044040410400c00000050bf029b068800000000000008008040000000200a000000000000080000000000001000000000000000000100000000002200000000040000000008000000000002402000183e000012080901a4200118200043802001480214a1e0800004004409ffffffff

private def hints28 : List Nat := [
0x20480da3, 0x930, 0x931, 0x92f, 0x15da, 0x9a2, 0x15dd, 0x15df, 0x1617, 0x15d8, 0x11c7, 0xc4d01101,
0x15de, 0x15db, 0x937, 0x11c5, 0x11c6, 0x11b4, 0x11bb, 0x4d011b3, 0x134fd, 0x135b2, 0x135c9, 0x15cb,
0x14b8, 0x15d7, 0x935, 0x93b, 0x15cd, 0x3011ad, 0x4d00daf, 0xdac, 0x15cc, 0x1616, 0x1350b, 0x400db6,
0xdb7, 0xe0f, 0xdb8, 0xdb5, 0xe10, 0x945, 0x943, 0x939, 0x93c, 0x99b, 0x944, 0x994,
0x938, 0x99d, 0x11bd, 0x13613, 0xc4d011ae, 0x15d9, 0xdc1, 0x4d011ca, 0x1340400dc3, 0x3135c4, 0x135c8, 0x99f,
0x998, 0x400dc2, 0x15dc, 0x106e, 0x106f, 0x8bb, 0x8df, 0x134bc, 0xc71, 0x14ed, 0xc73, 0x14d4,
0x134e5, 0x8e0, 0x14bf, 0xce9, 0x8e6, 0x14e1, 0x14db, 0x100301475, 0x8e7, 0x14c8, 0x14c7, 0x14c5,
0x14ca, 0x89c, 0x89b, 0x109f, 0x14ce, 0x14c4, 0x14cc, 0x14c6, 0x14c9, 0xc9e, 0x14cb, 0x3134d6,
0x14cf, 0x50087f, 0x201485, 0x882, 0x87c, 0x883, 0x1348f, 0x30107d, 0x501086, 0x1457, 0x1477, 0xc53,
0x145b, 0x145c, 0x145a, 0x40144e, 0x1439, 0x144f, 0x103a, 0x83b, 0x143d, 0x103e, 0x83f, 0x841,
0x842, 0x1443, 0x80401444, 0x1445, 0x849, 0x84b, 0x827, 0x82a, 0x82b, 0x142d, 0x82f, 0x1030,
0xc32, 0x400c36, 0x1437, 0x400c22, 0x1423, 0x1425, 0x400c01, 0x5ea017f95c, 0xb1ac7, 0x2ed972e8, 0xbc072, 0xbc23b,
0x37468acdd34128c, 0xbc8eb306439152c, 0x2f054d505466b63476, 0xbc59a19909, 0xbc5a017d06, 0x303c0a1c, 0xbdaf2bc6461028e18e65, 0xbca70a8a36, 0xbc2f2bc54653268a6678, 0xbcaf1a6a78, 0xbc6f614a469111facdbe, 0x2f1bc30ac510254f0f,
0xc631b, 0xc725b, 0xc7259, 0xc725a, 0x31fbdb1dc727173c64, 0xbc31d54e8fc3cddc8321, 0xf247a97, 0x2f2bc52a4a6b58d122, 0xc7ef6c79d674064, 0xbcaf1c8b33cd12248634, 0x335bc152, 0x335bc14f,
0x338c7b1fc7434, 0xbdb1dc7cf36e4f2, 0xcf321, 0x33dbc336cd6b8, 0x33dc74dd, 0x33dce122, 0x33dce12e, 0xcff35bc807, 0x340ce6b5, 0x341cf31cd0272, 0x341d0b1ccf0bd, 0xd073cd0b1dc79d4,
0xd0f36cdcb4, 0xd1b1ed1f1ccf8f0, 0xd1f3ebdb1fd11ba, 0xd1f3ed1744c7dbf, 0xd2b48d2516]

private def tags28 : Nat := 0x3fffab90105bc08f807a20190000000008003ffffffffffffffffffffffffffffffffffa

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem valid28 : mixedBlock 10 (pick history28 mask28) out28 tags28 hints28 = true := by decide +kernel

private theorem good29 (a : Nat → Bool) (hs : SeedValid a) : Satisfies a history29 :=
  extendExport a 10 mask28 export28 history28 out28 tags28 hints28 (good28 a hs) valid28

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem lastIsEmpty : ((0,0) : Clause) ∈ pick out28 export28 := by decide +kernel

theorem cube_closed : H4 := by
  intro a hF hU
  have hs : SeedValid a := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (hF c h).2
    · exact (hU c h).2
  apply empty_unsat a
  exact good29 a hs (0,0) (List.mem_append_left _ lastIsEmpty)

end RamseyCubeCopy

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := RamseyCubeCopy.cube_closed
