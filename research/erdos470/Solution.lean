import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
The high-exponent branch of merged reduction #97491 for Erdős 470.
Fang, Searching on the boundary of abundance for odd weird numbers, Theorem 1.1,
gives the original bound. Adjacent powers of three give a much smaller search here.
-/

namespace KnownNumber.Erdos470High

def geom (p e : ℕ) : ℕ := (p ^ (e + 1) - 1) / (p - 1)

/-- An exact table, validated against the trial-divisor filter before use. -/
def candidates : List ℕ :=
    [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
      59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
      127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
      197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
      277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
      367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443,
      449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
      547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619,
      631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
      727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821,
      823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
      919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013,
      1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
      1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213,
      1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301,
      1303, 1307]

private def trialDivisors (p : ℕ) : Bool :=
  (List.range' 3 17 2).all fun d => decide (p ≤ d ∨ ¬ d ∣ p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem candidates_eq_filter :
    candidates = (List.range' 5 657 2).filter trialDivisors := by
  decide +kernel

/-- Check an initial segment of the increasing list and pass each remaining suffix. -/
def allBelow (eligible : ℕ → Bool) (check : ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: ps => if eligible p then check p ps && allBelow eligible check ps else true

/-- A cofactor and the quotient in the registered hypothesis determine the largest prime. -/
def leaf (a3 lower3 budget base sigma count last : ℕ) : Bool :=
  if count < 4 then true else
  let b := a3 * base
  let sig := ((3 * a3 - 1) / 2) * sigma
  if 2 * b ≤ sig then true else
  let q := (2 * (sig - b)) / (2 * b - sig) + 2
  if q ≤ last then true else
  (List.range' 2 (Nat.log q (budget / base) - 1)).all fun e =>
    let M := base * q ^ e
    let S := sigma * geom q e
    let C := 3 * S - 4 * M
    !(decide (lower3 * C < S ∧ S < a3 * C))

/-- Visit increasing prime supports. Reserve enough multiplicative budget for the
remaining distinct cofactor primes and the square of the largest prime. -/
def scan (a3 lower3 budget : ℕ) (fuel : ℕ) (base sigma count last : ℕ)
    (primes : List ℕ) : Bool :=
  leaf a3 lower3 budget base sigma count last &&
  match fuel with
  | 0 => true
  | fuel + 1 =>
    let extra := max 1 (4 - count) + 1
    allBelow (fun p => decide (base * p ^ (extra + 1) ≤ budget))
      (fun p ps =>
        (List.range' 1 (Nat.log p (budget / (base * p ^ extra)))).all fun e =>
          scan a3 lower3 budget fuel (base * p ^ e) (sigma * geom p e) (count + 1) p ps)
      primes

private theorem candidates_ordered : candidates.Pairwise (· < ·) := by
  rw [candidates_eq_filter]
  exact (List.pairwise_lt_range' 2).filter _

private theorem mem_candidates {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hmax : p ≤ 1318) :
    p ∈ candidates := by
  rw [candidates_eq_filter]
  have hodd := hp.odd_of_ne_two (by omega)
  rcases hodd with ⟨t, ht⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_range'.mpr ⟨t - 2, by omega, by omega⟩, List.all_eq_true.mpr ?_⟩
  intro d hd
  rcases List.mem_range'.mp hd with ⟨i, _, rfl⟩
  apply decide_eq_true
  by_cases hlarge : p ≤ 3 + 2 * i
  · exact Or.inl hlarge
  · refine Or.inr ?_
    intro hv
    rcases (Nat.dvd_prime hp).mp hv with h | h <;> omega

private theorem sum_geom (p e : ℕ) (hp : 1 < p) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) = geom p e := by
  unfold geom
  rw [← geom_sum_mul_of_one_le hp.le, Nat.mul_div_cancel _ (by omega)]

private theorem geom_three (a : ℕ) : geom 3 a = (3 * 3 ^ a - 1) / 2 := by
  simp [geom, pow_succ, Nat.mul_comm]

private theorem leaf_sound
    {a3 lower3 budget base sigma count last q k : ℕ}
    (hpass : leaf a3 lower3 budget base sigma count last = true)
    (hbase : 0 < base) (hcount : 4 ≤ count) (hqlast : last < q) (hqone : 1 < q)
    (hk : 2 ≤ k) (hsize : base * q ^ k ≤ budget)
    (hdef : ((3 * a3 - 1) / 2) * sigma < 2 * (a3 * base))
    (hq : q = 2 * (((3 * a3 - 1) / 2) * sigma - a3 * base) /
      (2 * (a3 * base) - ((3 * a3 - 1) / 2) * sigma) + 2)
    (hlow : lower3 * (3 * (sigma * geom q k) - 4 * (base * q ^ k)) < sigma * geom q k)
    (hhigh : sigma * geom q k < a3 * (3 * (sigma * geom q k) - 4 * (base * q ^ k))) : False := by
  have hpow : q ^ k ≤ budget / base :=
    (Nat.le_div_iff_mul_le hbase).mpr (by simpa [Nat.mul_comm] using hsize)
  have hlog := Nat.le_log_of_pow_le hqone hpow
  have hm : k ∈ List.range' 2 (Nat.log q (budget / base) - 1) := by
    exact List.mem_range'.mpr ⟨k - 2, by omega, by omega⟩
  unfold leaf at hpass
  dsimp only at hpass
  rw [if_neg (by omega : ¬ count < 4), if_neg hdef.not_ge, ← hq,
    if_neg hqlast.not_ge] at hpass
  have h := List.all_eq_true.mp hpass k hm
  simp [hlow, hhigh] at h

private theorem allBelow_visit {p : ℕ} {need : List ℕ}
    (eligible : ℕ → Bool) (check : ℕ → List ℕ → Bool)
    {primes : List ℕ} (hs : (p :: need).Sublist primes)
    (hord : primes.Pairwise (· < ·))
    (hmono : ∀ x y, x ≤ y → eligible y = true → eligible x = true)
    (hp : eligible p = true)
    (hpass : allBelow eligible check primes = true) :
    ∃ ps, need.Sublist ps ∧ ps.Pairwise (· < ·) ∧ check p ps = true := by
  induction primes with
  | nil => simp at hs
  | cons x xs ih =>
    have hpMem := hs.subset (List.mem_cons_self (l := need) (a := p))
    have hx : eligible x = true := by
      apply hmono x p _ hp
      rcases List.mem_cons.mp hpMem with heq | hm
      · omega
      · exact ((List.pairwise_cons.mp hord).1 p hm).le
    simp only [allBelow, hx, Bool.and_eq_true, if_true] at hpass
    cases hs with
    | cons _ hs' =>
        exact ih hs' hord.tail hpass.2
    | cons_cons _ hs' =>
        exact ⟨xs, hs', hord.tail, hpass.1⟩

private theorem pow_length_le_product (lower : ℕ) (f : ℕ → ℕ) {xs : List ℕ}
    (hx : ∀ x ∈ xs, lower ≤ x) (hf : ∀ x ∈ xs, 1 ≤ f x) :
    lower ^ xs.length ≤ (xs.map (fun p => p ^ f p)).prod := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    rw [Nat.mul_comm (lower ^ ps.length)]
    exact Nat.mul_le_mul
      ((hx _ (by simp)).trans (Nat.le_pow (by have := hf p (by simp); omega)))
      (ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx'))
        (fun x hx' => hf x (List.mem_cons_of_mem _ hx')))

private theorem scan_leaf {a3 lower3 budget fuel base sigma count last : ℕ} {primes : List ℕ}
    (pass : scan a3 lower3 budget fuel base sigma count last primes = true) :
    leaf a3 lower3 budget base sigma count last = true := by
  cases fuel <;> simp only [scan, Bool.and_eq_true] at pass
  · exact pass.1
  · exact pass.1

/-- Every input factorization lies along a checked path with the same products. -/
private theorem scan_sound (a3 lower3 budget q k : ℕ) (f : ℕ → ℕ) (rs : List ℕ)
    (hk : 2 ≤ k) :
    ∀ {primes : List ℕ} {fuel base sigma count last : ℕ},
    primes.Pairwise (· < ·) → rs.Sublist primes →
    (∀ p ∈ rs, 5 ≤ p) → (∀ p ∈ rs, 1 ≤ f p) → (∀ p ∈ rs, p < q) →
    rs.length ≤ fuel → 4 ≤ count + rs.length → 0 < base →
    (base * (rs.map (fun p => p ^ f p)).prod) * q ^ k ≤ budget →
    scan a3 lower3 budget fuel base sigma count last primes = true →
    leaf a3 lower3 budget
      (base * (rs.map (fun p => p ^ f p)).prod)
      (sigma * (rs.map (fun p => geom p (f p))).prod)
      (count + rs.length) (rs.getLastD last) = true := by
  induction rs with
  | nil =>
    intro primes fuel base sigma count last _ _ _ _ _ _ _ _ _ hscan
    simpa using scan_leaf hscan
  | cons p rs ih =>
    intro primes fuel base sigma count last hord hsub h5 hfac hqlt hfuel hcount hbase hsize hscan
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hrs := hord.sublist hsub
      have hp5 : 5 ≤ p := h5 _ (by simp)
      have hep : 1 ≤ f p := hfac _ (by simp)
      have hpq : p < q := hqlt _ (by simp)
      have hrem : p ^ rs.length ≤ (rs.map (fun x => x ^ f x)).prod :=
        pow_length_le_product p f
          (fun x hx => ((List.pairwise_cons.mp hrs).1 x hx).le)
          (fun x hx => hfac x (List.mem_cons_of_mem _ hx))
      let extra := max 1 (4 - count) + 1
      have hextra : extra ≤ rs.length + 2 := by
        dsimp [extra]
        simp only [List.length_cons] at hcount
        omega
      have hqp : p ^ 2 ≤ q ^ k :=
        (Nat.pow_le_pow_left hpq.le 2).trans (Nat.pow_le_pow_right (by omega) hk)
      have hbudget : p ^ f p * (base * p ^ extra) ≤ budget := by
        calc
          p ^ f p * (base * p ^ extra) ≤ p ^ f p * (base * p ^ (rs.length + 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hextra))
          _ = (base * (p ^ f p * p ^ rs.length)) * p ^ 2 := by rw [pow_add]; ac_rfl
          _ ≤ (base * (p ^ f p * (rs.map (fun x => x ^ f x)).prod)) * q ^ k :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrem)) hqp
          _ ≤ budget := hsize
      have hfirst : base * p ^ (extra + 1) ≤ budget := by
        calc
          base * p ^ (extra + 1) = p * (base * p ^ extra) := by rw [pow_succ]; ac_rfl
          _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.le_pow (by omega : 0 < f p))).trans hbudget
      have hpmax :
          f p ≤ Nat.log p (budget / (base * p ^ extra)) := by
        apply Nat.le_log_of_pow_le (by omega)
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr hbudget
      have hepMem : f p ∈ List.range' 1 (Nat.log p (budget / (base * p ^ extra))) := by
        exact List.mem_range'.mpr ⟨f p - 1, by omega, by omega⟩
      simp only [scan, Bool.and_eq_true] at hscan
      obtain ⟨ps, htail, hps, hchecked⟩ := allBelow_visit
        (fun x => decide (base * x ^ (extra + 1) ≤ budget)) _
        hsub hord
        (fun x y hxy hy => decide_eq_true ((Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left hxy _)).trans (of_decide_eq_true hy)))
        (decide_eq_true hfirst) hscan.2
      have hsubtree := List.all_eq_true.mp hchecked (f p) hepMem
      have hnext := ih hps htail
        (fun x hx => h5 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hfac x (List.mem_cons_of_mem _ hx))
        (fun x hx => hqlt x (List.mem_cons_of_mem _ hx))
        (by simpa using hfuel)
        (by simp only [List.length_cons] at hcount; omega : 4 ≤ (count + 1) + rs.length)
        (by positivity : 0 < base * p ^ f p)
        (by simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc] using hsize)
        hsubtree
      simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc, List.length_cons,
        Nat.add_right_comm count, Nat.add_assoc, List.getLastD_cons] using hnext


private theorem three_geometric_double (n S : ℕ) :
    2 * (((3 * 3 ^ n - 1) / 2) * S) + S = 3 ^ n * (3 * S) := by
  have hOddThree : Odd (3 : ℕ) := by decide
  have hOdd : Odd (3 * 3 ^ n : ℕ) := hOddThree.mul hOddThree.pow
  have hDouble : 2 * ((3 * 3 ^ n - 1) / 2) + 1 = 3 * 3 ^ n := by
    obtain ⟨k, hk⟩ := odd_iff_exists_bit1.mp hOdd
    rw [hk]
    omega
  calc
    _ = (2 * ((3 * 3 ^ n - 1) / 2) + 1) * S := by ring
    _ = 3 ^ n * (3 * S) := by
      rw [hDouble]
      ring

/-- The abundance and deficiency bounds sandwich the excess and limit the exponent of three. -/
theorem high_three_excess {a M S : ℕ} (ha : 20 ≤ a)
    (hSize : 3 ^ a * M < 10 ^ 21)
    (hAbundant : 2 * (3 ^ a * M) < ((3 * 3 ^ a - 1) / 2) * S)
    (hDeficient : ((3 * 3 ^ (a - 1) - 1) / 2) * S < 2 * (3 ^ (a - 1) * M)) :
    a ≤ 22 ∧ (3 ^ (a - 1) * (3 * S - 4 * M) < S ∧ S < 3 ^ a * (3 * S - 4 * M)) := by
  have hAbundantDoubled : 3 ^ a * (4 * M) + S < 3 ^ a * (3 * S) := by
    calc
      _ = 2 * (2 * (3 ^ a * M)) + S := by ring
      _ < 2 * (((3 * 3 ^ a - 1) / 2) * S) + S :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hAbundant (by decide)) S
      _ = _ := three_geometric_double a S
  have hExcess : 4 * M < 3 * S :=
    lt_of_mul_lt_mul_left ((Nat.le_add_right _ _).trans_lt hAbundantDoubled) (Nat.zero_le _)
  have hSplit (n : ℕ) :
      3 ^ n * (3 * S) = 3 ^ n * (4 * M) + 3 ^ n * (3 * S - 4 * M) := by
    rw [← mul_add, Nat.add_sub_of_le hExcess.le]
  have hUpper : S < 3 ^ a * (3 * S - 4 * M) := by
    rw [hSplit a] at hAbundantDoubled
    exact Nat.lt_of_add_lt_add_left hAbundantDoubled
  have hDeficientDoubled : 3 ^ (a - 1) * (3 * S) < 3 ^ (a - 1) * (4 * M) + S := by
    calc
      _ = 2 * (((3 * 3 ^ (a - 1) - 1) / 2) * S) + S :=
        (three_geometric_double (a - 1) S).symm
      _ < 2 * (2 * (3 ^ (a - 1) * M)) + S :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hDeficient (by decide)) S
      _ = _ := by ring
  have hLower : 3 ^ (a - 1) * (3 * S - 4 * M) < S := by
    rw [hSplit (a - 1)] at hDeficientDoubled
    exact Nat.lt_of_add_lt_add_left hDeficientDoubled
  have hSSize : S < 2 * M := by
    have hPower : 1 ≤ (3 : ℕ) ^ (a - 1) := Nat.succ_le_of_lt (pow_pos (by decide) _)
    have hExcessLe : 3 * S - 4 * M ≤ 3 ^ (a - 1) * (3 * S - 4 * M) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (3 * S - 4 * M) hPower
    have hExcessLt : 3 * S - 4 * M < S := hExcessLe.trans_lt hLower
    omega
  have hPowerLtS : (3 : ℕ) ^ (a - 1) < S := by
    calc
      _ = 3 ^ (a - 1) * 1 := (mul_one _).symm
      _ ≤ 3 ^ (a - 1) * (3 * S - 4 * M) :=
        Nat.mul_le_mul_left _ (Nat.sub_pos_of_lt hExcess)
      _ < S := hLower
  have hProductSize : (3 : ℕ) ^ a * 3 ^ (a - 1) < 2 * 10 ^ 21 := by
    calc
      _ < 3 ^ a * (2 * M) :=
        Nat.mul_lt_mul_of_pos_left (hPowerLtS.trans hSSize) (by positivity)
      _ = 2 * (3 ^ a * M) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hSize (by decide)
  have hExponent : a ≤ 22 := by
    by_contra! hLarge
    have hPred : 1 ≤ a := (by decide : 1 ≤ 20).trans ha
    have hPowerLower : (3 : ℕ) ^ 45 ≤ 3 ^ a * 3 ^ (a - 1) := by
      rw [← pow_add, ← Nat.add_sub_assoc hPred, ← two_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hLimit : (2 : ℕ) * 10 ^ 21 < 3 ^ 45 := by norm_num
    exact (not_lt_of_ge (hLimit.le.trans hPowerLower)) hProductSize
  exact ⟨hExponent, hLower, hUpper⟩

open Finset ArithmeticFunction

private theorem geom_sigma {p e : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ e) = geom p e :=
  (sigma_one_apply_prime_pow hp).trans (sum_geom p e hp.one_lt)

private theorem sigma_sum_proper_add (n : ℕ) :
    sigma 1 n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]

private theorem deficient_sigma {n : ℕ} (h : n.Deficient) : sigma 1 n < 2 * n := by
  rw [sigma_sum_proper_add]
  change (∑ d ∈ n.properDivisors, d) < n at h
  omega

private theorem cast_quotient {b s q : ℕ} {P : ℤ}
    (hs : (s : ℤ) = P + (b : ℤ)) (hP : 0 ≤ P) (hD : 0 < (b : ℤ) - P)
    (hq : (q : ℤ) = 2 * P / ((b : ℤ) - P) + 2) :
    s < 2 * b ∧ q = 2 * (s - b) / (2 * b - s) + 2 := by
  have hsb : b ≤ s := by omega
  have hsmall : s < 2 * b := by omega
  refine ⟨hsmall, Int.ofNat_inj.mp ?_⟩
  push_cast [Int.natCast_sub hsb, Int.natCast_sub hsmall.le, Int.natCast_ediv]
  rw [show (s : ℤ) - (b : ℤ) = P by omega, show 2 * (b : ℤ) - (s : ℤ) = (b : ℤ) - P by omega]
  exact hq

private theorem prod_sort_map (s : Finset ℕ) (f : ℕ → ℕ) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ p ∈ s, f p := by
  rw [Finset.prod_eq_multiset_prod, ← s.sort_eq (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]

private theorem getLastD_lt_of_mem_lt (rs : List ℕ) {q last : ℕ}
    (hlast : last < q) (hrs : ∀ p ∈ rs, p < q) : rs.getLastD last < q := by
  induction rs generalizing last with
  | nil => exact hlast
  | cons p rs ih =>
    rw [List.getLastD_cons]
    exact ih (hrs p (by simp)) (fun x hx => hrs x (List.mem_cons_of_mem _ hx))

private theorem no_high_three_candidate
    (numeric : ∀ a : ℕ, 20 ≤ a → a ≤ 22 →
      scan (3 ^ a) (3 ^ (a - 1)) ((10 ^ 21 - 1) / 3 ^ a) 16 1 1 0 3 candidates = true)
    {b q j : ℕ} (ha : 20 ≤ b.factorization 3) (hb : 1 < b)
    (hq : q.Prime) (hbcop : b.Coprime q)
    (hqlargest : ∀ p ∈ b.primeFactors, p < q)
    (hnsize : b * q ^ (j + 2) < 10 ^ 21)
    (hodd : Odd (b * q ^ (j + 2)))
    (habundant : (b * q ^ (j + 2)).Abundant)
    (hproper : ∀ d ∈ (b * q ^ (j + 2)).properDivisors, d.Deficient)
    (hcount : 5 < (b * q ^ (j + 2)).primeFactors.card)
    (hD : 0 < (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ))
    (hquot : (q : ℤ) = 2 * (∑ d ∈ b.properDivisors, (d : ℤ)) /
      ((b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ)) + 2) : False := by
  let a := b.factorization 3
  let m := b / 3 ^ a
  let k := j + 2
  let M := m * q ^ k
  let S := sigma 1 m * geom q k
  let d := 3 ^ (a - 1) * M
  let budget : ℕ := (10 ^ 21 - 1) / 3 ^ a
  have ha' : 20 ≤ a := ha
  have ha0 : a ≠ 0 := by omega
  have hk2 : 2 ≤ k := by exact Nat.le_add_left 2 j
  have hk0 : k ≠ 0 := by omega
  have h3 : Nat.Prime 3 := by decide
  have hb0 : b ≠ 0 := by omega
  have hm0 : 0 < m := Nat.ordCompl_pos 3 hb0
  have hM0 : 0 < M := Nat.mul_pos hm0 (pow_pos hq.pos _)
  have hmb : m ∣ b := Nat.ordCompl_dvd b 3
  have hsplit : 3 ^ a * m = b := Nat.ordProj_mul_ordCompl_eq_self b 3
  have h3dvd : 3 ∣ b := (dvd_pow_self 3 ha0).trans (Nat.ordProj_dvd b 3)
  have h3ltq : 3 < q := hqlargest 3 (Nat.mem_primeFactors.mpr ⟨h3, h3dvd, hb0⟩)
  have h3m : Nat.Coprime 3 m := Nat.coprime_ordCompl h3 hb0
  have hmq : m.Coprime q := Nat.Coprime.of_dvd_left hmb hbcop
  have h3M : Nat.Coprime 3 M :=
    h3m.mul_right ((Nat.Coprime.of_dvd_left h3dvd hbcop).pow_right k)
  have hM_s : sigma 1 M = S := by
    dsimp only [M, S]
    rw [isMultiplicative_sigma.map_mul_of_coprime (hmq.pow_right k), geom_sigma hq]
  have hn : 3 ^ a * M = b * q ^ k := by
    simpa only [M, Nat.mul_assoc] using congrArg (· * q ^ k) hsplit
  have hSize : 3 ^ a * M < 10 ^ 21 := hn.trans_lt hnsize
  have hN_s (u : ℕ) :
      sigma 1 (3 ^ u * M) = ((3 * 3 ^ u - 1) / 2) * S := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (h3M.pow_left u), geom_sigma h3,
      geom_three, hM_s]
  have habNat : 2 * (3 ^ a * M) < ((3 * 3 ^ a - 1) / 2) * S := by
    have hb' := Nat.abundant_iff_sum_divisors.mp habundant
    rw [← sigma_one_apply, ← hn, hN_s] at hb'
    exact hb'
  have hdvd : d ∣ b * q ^ k := hn ▸ Nat.mul_dvd_mul_right (pow_dvd_pow 3 (by omega)) M
  have hdlt : d < b * q ^ k := by
    rw [← hn]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) hM0
  have hdefNat : ((3 * 3 ^ (a - 1) - 1) / 2) * S < 2 * (3 ^ (a - 1) * M) := by
    have hd := deficient_sigma (hproper d (Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩))
    change sigma 1 (3 ^ (a - 1) * M) < _ at hd
    rwa [hN_s] at hd
  obtain ⟨ha22, hlow, hhigh⟩ := high_three_excess ha' hSize habNat hdefNat
  have hBudget : m * q ^ k ≤ budget := by
    apply (Nat.le_div_iff_mul_le (pow_pos (by decide) a)).mpr
    rw [Nat.mul_comm]
    change 3 ^ a * M ≤ 10 ^ 21 - 1
    omega
  have hMax : m * q ^ k ≤ ((10 ^ 21 - 1) / 3 ^ 20 : ℕ) := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have hp := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha'
    calc
      (m * q ^ k) * 3 ^ 20 ≤ (m * q ^ k) * 3 ^ a := Nat.mul_le_mul_left _ hp
      _ = 3 ^ a * M := Nat.mul_comm _ _
      _ ≤ _ := by omega
  have hcard_b : 5 ≤ b.primeFactors.card := by
    rw [Nat.primeFactors_mul hb0 (pow_ne_zero _ hq.ne_zero), Nat.primeFactors_pow q hk0,
      hq.primeFactors] at hcount
    have hc := Finset.card_union_le b.primeFactors {q}
    rw [Finset.card_singleton] at hc
    omega
  have hcard_m : 4 ≤ m.primeFactors.card := by
    rw [← hsplit, Nat.primeFactors_mul (pow_ne_zero _ h3.ne_zero) hm0.ne',
      Nat.primeFactors_pow 3 ha0, h3.primeFactors] at hcard_b
    have hc := Finset.card_union_le {3} m.primeFactors
    rw [Finset.card_singleton] at hc
    omega
  let rs := m.primeFactors.sort (· ≤ ·)
  let f := m.factorization
  have hrs {p : ℕ} : p ∈ rs ↔ p ∈ m.primeFactors := Finset.mem_sort _
  have hrslength : rs.length = m.primeFactors.card := Finset.length_sort _
  have hrs5 (p : ℕ) (hp : p ∈ rs) : 5 ≤ p := by
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp (hrs.mp hp)
    have htwo : p ≠ 2 := by
      rintro rfl
      exact hodd.not_two_dvd_nat ((hdvd.trans hmb).trans (dvd_mul_right _ _))
    have hthree : p ≠ 3 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl h3 hb0 hdvd
    have hfour : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ (4 : ℕ).Prime) hprime
    have := hprime.two_le
    omega
  have hrsq (p : ℕ) (hp : p ∈ rs) : p < q := by
    obtain ⟨hprime, hdvd', _⟩ := Nat.mem_primeFactors.mp (hrs.mp hp)
    exact hqlargest p (Nat.mem_primeFactors.mpr ⟨hprime, hdvd'.trans hmb, hb0⟩)
  have hfac (p : ℕ) (hp : p ∈ rs) : 1 ≤ f p := by
    obtain ⟨hp', hdvd', _⟩ := Nat.mem_primeFactors.mp (hrs.mp hp)
    exact hp'.factorization_pos_of_dvd hm0.ne' hdvd'
  have hprod : (rs.map (fun p => p ^ f p)).prod = m := by
    rw [prod_sort_map]
    exact (Nat.prod_primeFactors_pow_factorization hm0.ne').symm
  have hsprod : (rs.map (fun p => geom p (f p))).prod = sigma 1 m := by
    rw [prod_sort_map, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm0.ne']
    apply Finset.prod_congr rfl
    intro p hp
    simp only [Nat.mul_one]
    exact (sum_geom p (f p) (Nat.prime_of_mem_primeFactors hp).one_lt).symm
  have hpowm : 5 ^ rs.length ≤ m := hprod ▸ pow_length_le_product 5 f hrs5 hfac
  have hmMax : m ≤ ((10 ^ 21 - 1) / 3 ^ 20 : ℕ) :=
    (Nat.le_mul_of_pos_right m (pow_pos hq.pos k)).trans hMax
  have hlen : rs.length ≤ 16 := by
    by_contra! h
    have hp : (5 : ℕ) ^ 17 ≤ 5 ^ rs.length := Nat.pow_le_pow_right (by decide) h
    exact (by decide : ¬ ((5 : ℕ) ^ 17 ≤ (10 ^ 21 - 1) / 3 ^ 20))
      ((hp.trans hpowm).trans hmMax)
  have hpMax (p : ℕ) (hp : p ∈ rs) : p ≤ 1318 := by
    by_contra! h
    have hLen := List.length_erase_of_mem hp
    have hpow := pow_length_le_product 5 f (xs := rs.erase p)
      (fun x hx => hrs5 x (List.mem_of_mem_erase hx))
      (fun x hx => hfac x (List.mem_of_mem_erase hx))
    have hOthers : (5 : ℕ) ^ 3 ≤ ((rs.erase p).map (fun x => x ^ f x)).prod :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans hpow
    have hpm : p * 5 ^ 3 ≤ m := by
      rw [← hprod, ← List.prod_map_erase (fun x => x ^ f x) hp]
      exact Nat.mul_le_mul (Nat.le_pow (by have := hfac p hp; omega)) hOthers
    have hp' : 1319 ≤ p := h
    have hqpow : (1319 : ℕ) ^ 2 ≤ q ^ k :=
      (Nat.pow_le_pow_left (hp'.trans (hrsq p hp).le) 2).trans (Nat.pow_le_pow_right hq.pos hk2)
    have hRef : (1319 : ℕ) * 5 ^ 3 * 1319 ^ 2 ≤ m * q ^ k :=
      Nat.mul_le_mul ((Nat.mul_le_mul_right _ hp').trans hpm) hqpow
    exact (by decide : ¬ ((1319 : ℕ) * 5 ^ 3 * 1319 ^ 2 ≤ (10 ^ 21 - 1) / 3 ^ 20))
      (hRef.trans hMax)
  have hsub : rs.Sublist candidates := by
    apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
    · apply List.subperm_of_subset (Finset.sort_nodup _ _)
      intro p hp
      exact mem_candidates (Nat.prime_of_mem_primeFactors (hrs.mp hp)) (hrs5 p hp)
        (hpMax p hp)
    · exact Finset.pairwise_sort _ (· ≤ ·)
    · exact candidates_ordered.imp (fun h => h.le)
  have hLeaf := scan_sound (3 ^ a) (3 ^ (a - 1)) budget q k f rs hk2
    candidates_ordered hsub hrs5 hfac hrsq hlen (by simpa only [Nat.zero_add, hrslength] using hcard_m)
    (by decide : 0 < 1) (by simpa only [one_mul, hprod] using hBudget) (numeric a ha' ha22)
  simp only [one_mul, Nat.zero_add, hprod, hsprod] at hLeaf
  have hσb : sigma 1 b = ((3 * 3 ^ a - 1) / 2) * sigma 1 m := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime (h3m.pow_left a), geom_sigma h3,
      geom_three]
  have hIntSum : ((sigma 1 b : ℕ) : ℤ) = (∑ y ∈ b.properDivisors, (y : ℤ)) + (b : ℤ) := by
    rw [sigma_sum_proper_add, Nat.cast_add, Nat.cast_sum]
  obtain ⟨hdefB, hquotNat⟩ := cast_quotient hIntSum (Finset.sum_nonneg fun _ _ => by positivity)
    hD hquot
  rw [hσb, ← hsplit] at hdefB hquotNat
  exact leaf_sound hLeaf hm0 (hrslength ▸ hcard_m) (getLastD_lt_of_mem_lt _ h3ltq hrsq)
    hq.one_lt hk2 hBudget hdefB hquotNat hlow hhigh

private structure Seed where
  base : ℕ
  sigma : ℕ
  count : ℕ
  last : ℕ
  primes : List ℕ

private def selectBelow {α : Type} (eligible : ℕ → Bool) (children : ℕ → List ℕ → List α) :
    List ℕ → List α
  | [] => []
  | p :: ps => if eligible p then children p ps ++ selectBelow eligible children ps else []

private theorem selectBelow_all {α : Type} (eligible : ℕ → Bool)
    (children : ℕ → List ℕ → List α) (test : α → Bool) (ps : List ℕ) :
    (selectBelow eligible children ps).all test =
      allBelow eligible (fun p rest => (children p rest).all test) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : eligible p = true
    · simp [allBelow, selectBelow, h, ih]
    · simp [allBelow, selectBelow, h]

private theorem mem_selectBelow {α : Type} {eligible : ℕ → Bool} {children : ℕ → List ℕ → List α}
    {x : α} {ps : List ℕ} (hx : x ∈ selectBelow eligible children ps) :
    ∃ p rest, x ∈ children p rest := by
  induction ps with
  | nil => simp [selectBelow] at hx
  | cons p ps ih =>
    by_cases h : eligible p = true
    · rcases (by simpa [selectBelow, h] using hx :
        x ∈ children p ps ∨ x ∈ selectBelow eligible children ps) with hchild | htail
      · exact ⟨p, ps, hchild⟩
      · exact ih htail
    · simp [selectBelow, h] at hx

private def childSeeds (budget : ℕ) (s : Seed) : List Seed :=
  let extra := max 1 (4 - s.count) + 1
  selectBelow (fun p => decide (s.base * p ^ (extra + 1) ≤ budget))
    (fun p ps =>
      (List.range' 1 (Nat.log p (budget / (s.base * p ^ extra)))).map fun e =>
        ⟨s.base * p ^ e, s.sigma * geom p e, s.count + 1, p, ps⟩) s.primes

private theorem child_count {budget : ℕ} {s t : Seed} (ht : t ∈ childSeeds budget s) :
    t.count = s.count + 1 := by
  unfold childSeeds at ht
  dsimp only at ht
  obtain ⟨p, ps, ht'⟩ := mem_selectBelow ht
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht'
  rfl

private def runSeed (a3 lower3 budget fuel : ℕ) (s : Seed) : Bool :=
  scan a3 lower3 budget fuel s.base s.sigma s.count s.last s.primes

private theorem scan_children (a3 lower3 budget fuel : ℕ) (s : Seed) :
    runSeed a3 lower3 budget (fuel + 1) s =
      (leaf a3 lower3 budget s.base s.sigma s.count s.last &&
        (childSeeds budget s).all (runSeed a3 lower3 budget fuel)) := by
  simp only [runSeed, scan, childSeeds, selectBelow_all, List.all_map, Function.comp_def]

private def descend (budget : ℕ) : ℕ → Seed → List Seed
  | 0, s => [s]
  | depth + 1, s => (childSeeds budget s).flatMap (descend budget depth)

private theorem scan_of_frontier (a3 lower3 budget fuel depth : ℕ) (s : Seed)
    (hcount : s.count + depth ≤ 4)
    (hpass : (descend budget depth s).all (runSeed a3 lower3 budget fuel) = true) :
    runSeed a3 lower3 budget (fuel + depth) s = true := by
  induction depth generalizing s with
  | zero => simpa [descend] using hpass
  | succ depth ih =>
    change runSeed a3 lower3 budget ((fuel + depth) + 1) s = true
    rw [scan_children, Bool.and_eq_true]
    refine ⟨by simp [leaf, show s.count < 4 by omega], List.all_eq_true.mpr ?_⟩
    intro t ht
    have hct := child_count ht
    apply ih t (by omega)
    apply List.all_eq_true.mpr
    intro node hnode
    exact List.all_eq_true.mp hpass node (List.mem_flatMap.mpr ⟨t, ht, hnode⟩)

private def cap (a : ℕ) : ℕ := (10 ^ 21 - 1) / 3 ^ a

private def rootSeed : Seed := ⟨1, 1, 0, 3, candidates⟩

private def firstSeeds (a : ℕ) : List Seed := childSeeds (cap a) rootSeed

private def firstSeed (a i : ℕ) : Seed := ((firstSeeds a)[i]?).getD rootSeed

private theorem first_seed_count (a i : ℕ) : (firstSeed a i).count ≤ 1 := by
  unfold firstSeed
  cases h : (firstSeeds a)[i]? with
  | none => decide
  | some s =>
    have hs : s ∈ childSeeds (cap a) rootSeed := List.mem_of_getElem? h
    have hc := child_count hs
    change s.count ≤ 1
    have heq : s.count = 1 := hc
    omega

private def frontier (a i : ℕ) : List Seed := descend (cap a) 2 (firstSeed a i)

private def passRange (a i start len : ℕ) : Prop :=
  (((frontier a i).drop start).take len).all (runSeed (3 ^ a) (3 ^ (a - 1)) (cap a) 13) = true

private theorem joinRanges (a i start len tail : ℕ)
    (hfirst : passRange a i start len) (hrest : passRange a i (start + len) tail) :
    passRange a i start (len + tail) := by
  unfold passRange at *
  rw [List.take_add, List.drop_drop, List.all_append, hfirst, hrest]
  rfl

private def passFirst (a i : ℕ) : Prop :=
  runSeed (3 ^ a) (3 ^ (a - 1)) (cap a) 15 (firstSeed a i) = true

private theorem first_of_ranges (a i len : ℕ)
    (hlen : (frontier a i).length ≤ len) (h : passRange a i 0 len) : passFirst a i := by
  have hc := first_seed_count a i
  unfold passFirst
  apply scan_of_frontier (depth := 2) (s := firstSeed a i) (fuel := 13) _ _ _ (by omega)
  change (frontier a i).all (runSeed (3 ^ a) (3 ^ (a - 1)) (cap a) 13) = true
  simpa only [passRange, List.drop_zero, List.take_of_length_le hlen] using h

private theorem scan_of_first (a len : ℕ)
    (hlen : (firstSeeds a).length ≤ len) (hpass : ∀ i < len, passFirst a i) :
    scan (3 ^ a) (3 ^ (a - 1)) (cap a) 16 1 1 0 3 candidates = true := by
  change runSeed (3 ^ a) (3 ^ (a - 1)) (cap a) (15 + 1) rootSeed = true
  rw [scan_children, Bool.and_eq_true]
  refine ⟨by simp [leaf, rootSeed], List.all_eq_true.mpr ?_⟩
  intro s hs
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hs
  have h := hpass i (hi.trans_le hlen)
  unfold passFirst firstSeed at h
  have hget : (firstSeeds a)[i]? = some s := List.getElem?_eq_some_iff.mpr ⟨hi, eq⟩
  rwa [hget] at h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range00 :
    passRange 20 0 0 1 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range01 :
    passRange 20 0 1 6 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range02 :
    passRange 20 0 7 9 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range03 :
    passRange 20 0 16 9 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range04 :
    passRange 20 0 25 22 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range05 :
    passRange 20 0 47 51 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range06 :
    passRange 20 0 98 28 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range07 :
    passRange 20 0 126 115 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range08 :
    passRange 20 0 241 16 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range09 :
    passRange 20 0 257 9 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range10 :
    passRange 20 0 266 27 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range11 :
    passRange 20 0 293 63 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range12 :
    passRange 20 0 356 71 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range13 :
    passRange 20 0 427 23 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range14 :
    passRange 20 0 450 92 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range15 :
    passRange 20 0 542 39 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range16 :
    passRange 20 0 581 94 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range17 :
    passRange 20 0 675 36 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range18 :
    passRange 20 0 711 89 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range19 :
    passRange 20 0 800 103 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range20 :
    passRange 20 0 903 102 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range21 :
    passRange 20 0 1005 142 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range22 :
    passRange 20 0 1147 176 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00_range23 :
    passRange 20 0 1323 53 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_00 : passFirst 20 0 := by
  apply first_of_ranges 20 0 1376 (by decide +kernel)
  exact (joinRanges 20 0 0 1 1375
    first20_00_range00 (joinRanges 20 0 1 6 1369
    first20_00_range01 (joinRanges 20 0 7 9 1360
    first20_00_range02 (joinRanges 20 0 16 9 1351
    first20_00_range03 (joinRanges 20 0 25 22 1329
    first20_00_range04 (joinRanges 20 0 47 51 1278
    first20_00_range05 (joinRanges 20 0 98 28 1250
    first20_00_range06 (joinRanges 20 0 126 115 1135
    first20_00_range07 (joinRanges 20 0 241 16 1119
    first20_00_range08 (joinRanges 20 0 257 9 1110
    first20_00_range09 (joinRanges 20 0 266 27 1083
    first20_00_range10 (joinRanges 20 0 293 63 1020
    first20_00_range11 (joinRanges 20 0 356 71 949
    first20_00_range12 (joinRanges 20 0 427 23 926
    first20_00_range13 (joinRanges 20 0 450 92 834
    first20_00_range14 (joinRanges 20 0 542 39 795
    first20_00_range15 (joinRanges 20 0 581 94 701
    first20_00_range16 (joinRanges 20 0 675 36 665
    first20_00_range17 (joinRanges 20 0 711 89 576
    first20_00_range18 (joinRanges 20 0 800 103 473
    first20_00_range19 (joinRanges 20 0 903 102 371
    first20_00_range20 (joinRanges 20 0 1005 142 229
    first20_00_range21 (joinRanges 20 0 1147 176 53
    first20_00_range22 first20_00_range23)))))))))))))))))))))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_01_range00 :
    passRange 20 1 0 10 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_01_range01 :
    passRange 20 1 10 35 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_01_range02 :
    passRange 20 1 45 115 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_01_range03 :
    passRange 20 1 160 45 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_01_range04 :
    passRange 20 1 205 94 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_01_range05 :
    passRange 20 1 299 119 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_01_range06 :
    passRange 20 1 418 137 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_01_range07 :
    passRange 20 1 555 220 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_01 : passFirst 20 1 := by
  apply first_of_ranges 20 1 775 (by decide +kernel)
  exact (joinRanges 20 1 0 10 765
    first20_01_range00 (joinRanges 20 1 10 35 730
    first20_01_range01 (joinRanges 20 1 45 115 615
    first20_01_range02 (joinRanges 20 1 160 45 570
    first20_01_range03 (joinRanges 20 1 205 94 476
    first20_01_range04 (joinRanges 20 1 299 119 357
    first20_01_range05 (joinRanges 20 1 418 137 220
    first20_01_range06 first20_01_range07)))))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_02_range00 :
    passRange 20 2 0 86 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_02_range01 :
    passRange 20 2 86 154 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_02_range02 :
    passRange 20 2 240 174 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_02 : passFirst 20 2 := by
  apply first_of_ranges 20 2 414 (by decide +kernel)
  exact (joinRanges 20 2 0 86 328
    first20_02_range00 (joinRanges 20 2 86 154 174
    first20_02_range01 first20_02_range02))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_03_range00 :
    passRange 20 3 0 212 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_03 : passFirst 20 3 := by
  apply first_of_ranges 20 3 212 (by decide +kernel)
  exact first20_03_range00

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_04 : passFirst 20 4 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_05 : passFirst 20 5 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_06 : passFirst 20 6 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_07 : passFirst 20 7 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_08 : passFirst 20 8 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_09 : passFirst 20 9 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_10 : passFirst 20 10 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range00 :
    passRange 20 11 0 9 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range01 :
    passRange 20 11 9 19 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range02 :
    passRange 20 11 28 62 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range03 :
    passRange 20 11 90 74 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range04 :
    passRange 20 11 164 36 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range05 :
    passRange 20 11 200 90 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range06 :
    passRange 20 11 290 69 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range07 :
    passRange 20 11 359 80 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range08 :
    passRange 20 11 439 105 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range09 :
    passRange 20 11 544 107 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range10 :
    passRange 20 11 651 140 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11_range11 :
    passRange 20 11 791 193 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_11 : passFirst 20 11 := by
  apply first_of_ranges 20 11 984 (by decide +kernel)
  exact (joinRanges 20 11 0 9 975
    first20_11_range00 (joinRanges 20 11 9 19 956
    first20_11_range01 (joinRanges 20 11 28 62 894
    first20_11_range02 (joinRanges 20 11 90 74 820
    first20_11_range03 (joinRanges 20 11 164 36 784
    first20_11_range04 (joinRanges 20 11 200 90 694
    first20_11_range05 (joinRanges 20 11 290 69 625
    first20_11_range06 (joinRanges 20 11 359 80 545
    first20_11_range07 (joinRanges 20 11 439 105 440
    first20_11_range08 (joinRanges 20 11 544 107 333
    first20_11_range09 (joinRanges 20 11 651 140 193
    first20_11_range10 first20_11_range11)))))))))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_12_range00 :
    passRange 20 12 0 93 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_12_range01 :
    passRange 20 12 93 115 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_12_range02 :
    passRange 20 12 208 204 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_12_range03 :
    passRange 20 12 412 45 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_12 : passFirst 20 12 := by
  apply first_of_ranges 20 12 457 (by decide +kernel)
  exact (joinRanges 20 12 0 93 364
    first20_12_range00 (joinRanges 20 12 93 115 249
    first20_12_range01 (joinRanges 20 12 208 204 45
    first20_12_range02 first20_12_range03)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_13_range00 :
    passRange 20 13 0 201 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_13 : passFirst 20 13 := by
  apply first_of_ranges 20 13 201 (by decide +kernel)
  exact first20_13_range00

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_14 : passFirst 20 14 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_15 : passFirst 20 15 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_16 : passFirst 20 16 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_17 : passFirst 20 17 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_18 : passFirst 20 18 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_19_range00 :
    passRange 20 19 0 25 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_19_range01 :
    passRange 20 19 25 95 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_19_range02 :
    passRange 20 19 120 89 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_19_range03 :
    passRange 20 19 209 92 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_19_range04 :
    passRange 20 19 301 139 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_19_range05 :
    passRange 20 19 440 168 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_19_range06 :
    passRange 20 19 608 79 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_19 : passFirst 20 19 := by
  apply first_of_ranges 20 19 687 (by decide +kernel)
  exact (joinRanges 20 19 0 25 662
    first20_19_range00 (joinRanges 20 19 25 95 567
    first20_19_range01 (joinRanges 20 19 120 89 478
    first20_19_range02 (joinRanges 20 19 209 92 386
    first20_19_range03 (joinRanges 20 19 301 139 247
    first20_19_range04 (joinRanges 20 19 440 168 79
    first20_19_range05 first20_19_range06))))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_20_range00 :
    passRange 20 20 0 198 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_20_range01 :
    passRange 20 20 198 44 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_20 : passFirst 20 20 := by
  apply first_of_ranges 20 20 242 (by decide +kernel)
  exact (joinRanges 20 20 0 198 44
    first20_20_range00 first20_20_range01)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_21 : passFirst 20 21 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_22 : passFirst 20 22 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_23 : passFirst 20 23 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_24 : passFirst 20 24 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_25_range00 :
    passRange 20 25 0 83 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_25_range01 :
    passRange 20 25 83 86 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_25_range02 :
    passRange 20 25 169 138 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_25_range03 :
    passRange 20 25 307 214 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_25_range04 :
    passRange 20 25 521 10 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_25 : passFirst 20 25 := by
  apply first_of_ranges 20 25 531 (by decide +kernel)
  exact (joinRanges 20 25 0 83 448
    first20_25_range00 (joinRanges 20 25 83 86 362
    first20_25_range01 (joinRanges 20 25 169 138 224
    first20_25_range02 (joinRanges 20 25 307 214 10
    first20_25_range03 first20_25_range04))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_26 : passFirst 20 26 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_27 : passFirst 20 27 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_28 : passFirst 20 28 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_29 : passFirst 20 29 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_30_range00 :
    passRange 20 30 0 107 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_30_range01 :
    passRange 20 30 107 161 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_30_range02 :
    passRange 20 30 268 133 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_30 : passFirst 20 30 := by
  apply first_of_ranges 20 30 401 (by decide +kernel)
  exact (joinRanges 20 30 0 107 294
    first20_30_range00 (joinRanges 20 30 107 161 133
    first20_30_range01 first20_30_range02))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_31 : passFirst 20 31 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_32 : passFirst 20 32 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_33 : passFirst 20 33 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_34_range00 :
    passRange 20 34 0 137 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_34_range01 :
    passRange 20 34 137 181 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_34 : passFirst 20 34 := by
  apply first_of_ranges 20 34 318 (by decide +kernel)
  exact (joinRanges 20 34 0 137 181
    first20_34_range00 first20_34_range01)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_35 : passFirst 20 35 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_36 : passFirst 20 36 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_37_range00 :
    passRange 20 37 0 189 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_37_range01 :
    passRange 20 37 189 56 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_37 : passFirst 20 37 := by
  apply first_of_ranges 20 37 245 (by decide +kernel)
  exact (joinRanges 20 37 0 189 56
    first20_37_range00 first20_37_range01)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_38 : passFirst 20 38 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_39 : passFirst 20 39 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_40_range00 :
    passRange 20 40 0 183 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_40 : passFirst 20 40 := by
  apply first_of_ranges 20 40 183 (by decide +kernel)
  exact first20_40_range00

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_41 : passFirst 20 41 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_42 : passFirst 20 42 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_43 : passFirst 20 43 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_44 : passFirst 20 44 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_45 : passFirst 20 45 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_46 : passFirst 20 46 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_47 : passFirst 20 47 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_48 : passFirst 20 48 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_49 : passFirst 20 49 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_50 : passFirst 20 50 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_51 : passFirst 20 51 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_52 : passFirst 20 52 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_53 : passFirst 20 53 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_54 : passFirst 20 54 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_55 : passFirst 20 55 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_56 : passFirst 20 56 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first20_57 : passFirst 20 57 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked20 :
    scan (3 ^ 20) (3 ^ (20 - 1)) (cap 20) 16 1 1 0 3 candidates = true := by
  apply scan_of_first 20 58 (by decide +kernel)
  intro i hi
  interval_cases i
  · exact first20_00
  · exact first20_01
  · exact first20_02
  · exact first20_03
  · exact first20_04
  · exact first20_05
  · exact first20_06
  · exact first20_07
  · exact first20_08
  · exact first20_09
  · exact first20_10
  · exact first20_11
  · exact first20_12
  · exact first20_13
  · exact first20_14
  · exact first20_15
  · exact first20_16
  · exact first20_17
  · exact first20_18
  · exact first20_19
  · exact first20_20
  · exact first20_21
  · exact first20_22
  · exact first20_23
  · exact first20_24
  · exact first20_25
  · exact first20_26
  · exact first20_27
  · exact first20_28
  · exact first20_29
  · exact first20_30
  · exact first20_31
  · exact first20_32
  · exact first20_33
  · exact first20_34
  · exact first20_35
  · exact first20_36
  · exact first20_37
  · exact first20_38
  · exact first20_39
  · exact first20_40
  · exact first20_41
  · exact first20_42
  · exact first20_43
  · exact first20_44
  · exact first20_45
  · exact first20_46
  · exact first20_47
  · exact first20_48
  · exact first20_49
  · exact first20_50
  · exact first20_51
  · exact first20_52
  · exact first20_53
  · exact first20_54
  · exact first20_55
  · exact first20_56
  · exact first20_57

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range00 :
    passRange 21 0 0 6 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range01 :
    passRange 21 0 6 13 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range02 :
    passRange 21 0 19 41 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range03 :
    passRange 21 0 60 70 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range04 :
    passRange 21 0 130 71 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range05 :
    passRange 21 0 201 62 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range06 :
    passRange 21 0 263 77 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range07 :
    passRange 21 0 340 94 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range08 :
    passRange 21 0 434 96 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range09 :
    passRange 21 0 530 132 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range10 :
    passRange 21 0 662 172 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00_range11 :
    passRange 21 0 834 93 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_00 : passFirst 21 0 := by
  apply first_of_ranges 21 0 927 (by decide +kernel)
  exact (joinRanges 21 0 0 6 921
    first21_00_range00 (joinRanges 21 0 6 13 908
    first21_00_range01 (joinRanges 21 0 19 41 867
    first21_00_range02 (joinRanges 21 0 60 70 797
    first21_00_range03 (joinRanges 21 0 130 71 726
    first21_00_range04 (joinRanges 21 0 201 62 664
    first21_00_range05 (joinRanges 21 0 263 77 587
    first21_00_range06 (joinRanges 21 0 340 94 493
    first21_00_range07 (joinRanges 21 0 434 96 397
    first21_00_range08 (joinRanges 21 0 530 132 265
    first21_00_range09 (joinRanges 21 0 662 172 93
    first21_00_range10 first21_00_range11)))))))))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_01_range00 :
    passRange 21 1 0 47 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_01_range01 :
    passRange 21 1 47 118 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_01_range02 :
    passRange 21 1 165 154 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_01_range03 :
    passRange 21 1 319 185 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_01 : passFirst 21 1 := by
  apply first_of_ranges 21 1 504 (by decide +kernel)
  exact (joinRanges 21 1 0 47 457
    first21_01_range00 (joinRanges 21 1 47 118 339
    first21_01_range01 (joinRanges 21 1 165 154 185
    first21_01_range02 first21_01_range03)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_02_range00 :
    passRange 21 2 0 173 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_02_range01 :
    passRange 21 2 173 93 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_02 : passFirst 21 2 := by
  apply first_of_ranges 21 2 266 (by decide +kernel)
  exact (joinRanges 21 2 0 173 93
    first21_02_range00 first21_02_range01)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_03 : passFirst 21 3 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_04 : passFirst 21 4 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_05 : passFirst 21 5 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_06 : passFirst 21 6 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_07 : passFirst 21 7 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_08 : passFirst 21 8 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_09 : passFirst 21 9 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_10_range00 :
    passRange 21 10 0 28 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_10_range01 :
    passRange 21 10 28 99 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_10_range02 :
    passRange 21 10 127 95 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_10_range03 :
    passRange 21 10 222 125 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_10_range04 :
    passRange 21 10 347 155 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_10_range05 :
    passRange 21 10 502 147 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_10 : passFirst 21 10 := by
  apply first_of_ranges 21 10 649 (by decide +kernel)
  exact (joinRanges 21 10 0 28 621
    first21_10_range00 (joinRanges 21 10 28 99 522
    first21_10_range01 (joinRanges 21 10 127 95 427
    first21_10_range02 (joinRanges 21 10 222 125 302
    first21_10_range03 (joinRanges 21 10 347 155 147
    first21_10_range04 first21_10_range05)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_11_range00 :
    passRange 21 11 0 161 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_11_range01 :
    passRange 21 11 161 129 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_11 : passFirst 21 11 := by
  apply first_of_ranges 21 11 290 (by decide +kernel)
  exact (joinRanges 21 11 0 161 129
    first21_11_range00 first21_11_range01)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_12 : passFirst 21 12 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_13 : passFirst 21 13 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_14 : passFirst 21 14 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_15 : passFirst 21 15 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_16 : passFirst 21 16 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_17_range00 :
    passRange 21 17 0 90 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_17_range01 :
    passRange 21 17 90 146 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_17_range02 :
    passRange 21 17 236 203 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_17 : passFirst 21 17 := by
  apply first_of_ranges 21 17 439 (by decide +kernel)
  exact (joinRanges 21 17 0 90 349
    first21_17_range00 (joinRanges 21 17 90 146 203
    first21_17_range01 first21_17_range02))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_18 : passFirst 21 18 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_19 : passFirst 21 19 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_20 : passFirst 21 20 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_21 : passFirst 21 21 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_22_range00 :
    passRange 21 22 0 129 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_22_range01 :
    passRange 21 22 129 198 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_22 : passFirst 21 22 := by
  apply first_of_ranges 21 22 327 (by decide +kernel)
  exact (joinRanges 21 22 0 129 198
    first21_22_range00 first21_22_range01)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_23 : passFirst 21 23 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_24 : passFirst 21 24 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_25 : passFirst 21 25 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_26_range00 :
    passRange 21 26 0 205 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_26_range01 :
    passRange 21 26 205 30 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_26 : passFirst 21 26 := by
  apply first_of_ranges 21 26 235 (by decide +kernel)
  exact (joinRanges 21 26 0 205 30
    first21_26_range00 first21_26_range01)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_27 : passFirst 21 27 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_28 : passFirst 21 28 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_29 : passFirst 21 29 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_30 : passFirst 21 30 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_31 : passFirst 21 31 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_32 : passFirst 21 32 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_33 : passFirst 21 33 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_34 : passFirst 21 34 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_35 : passFirst 21 35 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_36 : passFirst 21 36 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_37 : passFirst 21 37 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_38 : passFirst 21 38 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_39 : passFirst 21 39 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_40 : passFirst 21 40 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_41 : passFirst 21 41 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_42 : passFirst 21 42 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_43 : passFirst 21 43 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_44 : passFirst 21 44 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_45 : passFirst 21 45 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_46 : passFirst 21 46 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first21_47 : passFirst 21 47 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked21 :
    scan (3 ^ 21) (3 ^ (21 - 1)) (cap 21) 16 1 1 0 3 candidates = true := by
  apply scan_of_first 21 48 (by decide +kernel)
  intro i hi
  interval_cases i
  · exact first21_00
  · exact first21_01
  · exact first21_02
  · exact first21_03
  · exact first21_04
  · exact first21_05
  · exact first21_06
  · exact first21_07
  · exact first21_08
  · exact first21_09
  · exact first21_10
  · exact first21_11
  · exact first21_12
  · exact first21_13
  · exact first21_14
  · exact first21_15
  · exact first21_16
  · exact first21_17
  · exact first21_18
  · exact first21_19
  · exact first21_20
  · exact first21_21
  · exact first21_22
  · exact first21_23
  · exact first21_24
  · exact first21_25
  · exact first21_26
  · exact first21_27
  · exact first21_28
  · exact first21_29
  · exact first21_30
  · exact first21_31
  · exact first21_32
  · exact first21_33
  · exact first21_34
  · exact first21_35
  · exact first21_36
  · exact first21_37
  · exact first21_38
  · exact first21_39
  · exact first21_40
  · exact first21_41
  · exact first21_42
  · exact first21_43
  · exact first21_44
  · exact first21_45
  · exact first21_46
  · exact first21_47

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_00_range00 :
    passRange 22 0 0 22 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_00_range01 :
    passRange 22 0 22 122 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_00_range02 :
    passRange 22 0 144 93 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_00_range03 :
    passRange 22 0 237 102 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_00_range04 :
    passRange 22 0 339 193 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_00_range05 :
    passRange 22 0 532 84 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_00 : passFirst 22 0 := by
  apply first_of_ranges 22 0 616 (by decide +kernel)
  exact (joinRanges 22 0 0 22 594
    first22_00_range00 (joinRanges 22 0 22 122 472
    first22_00_range01 (joinRanges 22 0 144 93 379
    first22_00_range02 (joinRanges 22 0 237 102 277
    first22_00_range03 (joinRanges 22 0 339 193 84
    first22_00_range04 first22_00_range05)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_01_range00 :
    passRange 22 1 0 127 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_01_range01 :
    passRange 22 1 127 203 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_01 : passFirst 22 1 := by
  apply first_of_ranges 22 1 330 (by decide +kernel)
  exact (joinRanges 22 1 0 127 203
    first22_01_range00 first22_01_range01)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_02 : passFirst 22 2 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_03 : passFirst 22 3 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_04 : passFirst 22 4 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_05 : passFirst 22 5 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_06 : passFirst 22 6 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_07 : passFirst 22 7 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_08 : passFirst 22 8 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_09 : passFirst 22 9 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_10_range00 :
    passRange 22 10 0 92 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_10_range01 :
    passRange 22 10 92 161 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_10_range02 :
    passRange 22 10 253 159 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_10 : passFirst 22 10 := by
  apply first_of_ranges 22 10 412 (by decide +kernel)
  exact (joinRanges 22 10 0 92 320
    first22_10_range00 (joinRanges 22 10 92 161 159
    first22_10_range01 first22_10_range02))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_11 : passFirst 22 11 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_12 : passFirst 22 12 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_13 : passFirst 22 13 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_14 : passFirst 22 14 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_15 : passFirst 22 15 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_16 : passFirst 22 16 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_17_range00 :
    passRange 22 17 0 175 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_17_range01 :
    passRange 22 17 175 95 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_17 : passFirst 22 17 := by
  apply first_of_ranges 22 17 270 (by decide +kernel)
  exact (joinRanges 22 17 0 175 95
    first22_17_range00 first22_17_range01)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_18 : passFirst 22 18 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_19 : passFirst 22 19 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_20 : passFirst 22 20 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_21 : passFirst 22 21 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_22_range00 :
    passRange 22 22 0 191 := by
  unfold passRange
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_22 : passFirst 22 22 := by
  apply first_of_ranges 22 22 191 (by decide +kernel)
  exact first22_22_range00

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_23 : passFirst 22 23 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_24 : passFirst 22 24 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_25 : passFirst 22 25 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_26 : passFirst 22 26 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_27 : passFirst 22 27 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_28 : passFirst 22 28 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_29 : passFirst 22 29 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_30 : passFirst 22 30 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_31 : passFirst 22 31 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_32 : passFirst 22 32 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_33 : passFirst 22 33 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_34 : passFirst 22 34 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_35 : passFirst 22 35 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_36 : passFirst 22 36 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_37 : passFirst 22 37 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_38 : passFirst 22 38 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_39 : passFirst 22 39 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_40 : passFirst 22 40 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_41 : passFirst 22 41 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem first22_42 : passFirst 22 42 := by
  unfold passFirst
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked22 :
    scan (3 ^ 22) (3 ^ (22 - 1)) (cap 22) 16 1 1 0 3 candidates = true := by
  apply scan_of_first 22 43 (by decide +kernel)
  intro i hi
  interval_cases i
  · exact first22_00
  · exact first22_01
  · exact first22_02
  · exact first22_03
  · exact first22_04
  · exact first22_05
  · exact first22_06
  · exact first22_07
  · exact first22_08
  · exact first22_09
  · exact first22_10
  · exact first22_11
  · exact first22_12
  · exact first22_13
  · exact first22_14
  · exact first22_15
  · exact first22_16
  · exact first22_17
  · exact first22_18
  · exact first22_19
  · exact first22_20
  · exact first22_21
  · exact first22_22
  · exact first22_23
  · exact first22_24
  · exact first22_25
  · exact first22_26
  · exact first22_27
  · exact first22_28
  · exact first22_29
  · exact first22_30
  · exact first22_31
  · exact first22_32
  · exact first22_33
  · exact first22_34
  · exact first22_35
  · exact first22_36
  · exact first22_37
  · exact first22_38
  · exact first22_39
  · exact first22_40
  · exact first22_41
  · exact first22_42

private theorem numeric_scan (a : ℕ) (ha : 20 ≤ a) (hb : a ≤ 22) :
    scan (3 ^ a) (3 ^ (a - 1)) ((10 ^ 21 - 1) / 3 ^ a) 16 1 1 0 3 candidates = true := by
  interval_cases a
  · exact checked20
  · exact checked21
  · exact checked22

end KnownNumber.Erdos470High

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro b q j ha hb hq _ hcop hlarge
  dsimp only
  intro hsize hodd habund hproper _ hcount hD _ hquot _ _ _ _ _ _
  exact (KnownNumber.Erdos470High.no_high_three_candidate
    KnownNumber.Erdos470High.numeric_scan ha hb hq hcop hlarge
    hsize hodd habund hproper hcount hD hquot).elim
