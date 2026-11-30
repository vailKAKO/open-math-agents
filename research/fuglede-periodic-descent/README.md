# Descent of a periodic spectrum in a finite cyclic group

Let `M,d > 0`, `N = M d`, and let `K₀` be a set of frequencies modulo `M`. Form `K` by taking **every** frequency modulo `N` whose reduction modulo `M` is in `K₀`. If a nonempty physical set `W ⊆ ℤ/Nℤ` has spectrum `K`, each of its `d` residue slices has spectrum `K₀` and cardinality `|K₀|`. For residue `r`, the slice consists of the `x ∈ ℤ/Mℤ` for which `d x+r ∈ W`. The theorem allows `M` and `d` to share prime factors. [Slice theorem](src/PeriodicFuglede.lean)

Assume `CommonAt M`, the assertion that a finite family with a common spectrum modulo `M` has a common tiling complement. Given `K₀`, there is a single `C ⊆ ℤ/Mℤ` for which `d C` tiles with **every** compatible upstairs set `W`. The witness precedes the family, its members and the residue. Each target has exactly one representation as an ordered pair `(w, d c)`. This also gives the individual tiling statement. A previously verified result supplies `CommonAt M` whenever `M=p^a q` for distinct primes `p,q` and natural `a`, including zero. In these cases `d` can be any positive integer. [Core complement theorem](src/PeriodicFuglede.lean) · [Exact consumers](src/PeriodicConsumer.lean) · [Smaller-modulus result](https://github.com/vailKAKO/open-math-agents/tree/ff0a5832a99adff3d21e9d386aafad0023a271ea/research/fuglede-saturation)

| Conclusion | Lean declaration |
|---|---|
| Every residue slice has the given smaller spectrum | `FugledePeriodic.common_fiber_spectra` |
| A quotient complement chosen before every upstairs family | `FugledePeriodic.common_periodic_complement`, `PeriodicReview.fixed_before_families` |
| Family and individual tilings under `CommonAt M` | `FugledePeriodicConsumer.periodic_H2_of_small`, `FugledePeriodicConsumer.periodic_H1_of_small` |
| Those tilings at `(p^a q)d` for full inverse-image spectra | `FugledePeriodicConsumer.native_H2_periodic_primePow_mul_prime`, `FugledePeriodicConsumer.native_H1_periodic_primePow_mul_prime` |

The registered family H2 and individual H1 permit arbitrary spectra. This package establishes their full-inverse-image cases. It closes zero registered leaves and supplies no proof of the original one-dimensional Fuglede conjecture. At `d=1` the generic implication still requires `CommonAt M`. [Registered family clause](src/OMAReductions/R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.lean) · [Registered individual clause](src/OMAReductions/R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H2_R1.lean)

## Why the restriction matters

At `N=36`, `M=18`, `d=2`, the full inverse image of `{0,1,2}` is `{0,1,2,18,19,20}`. Exact finite enumeration finds 36 compatible physical sets. Every one has the same lifted complement `{0,2,4,6,8,10}`, with one ordered representation of every target. The proof chooses a complement using all compatible smaller slices. An example in the controls also exhibits an individual complement that works for one set and fails on a second. [Finite arithmetic](finite_controls.py) · [Exact counts](verification/independent/finite-controls.json)

For the same `M,d`, the spectrum `{0,1,2,3,4,5}` of `{0,6,12,18,24,30}` contains `0` and omits `18`, although they have the same reduction. The physical slices have sizes `6` and `0`. This example shows why requiring the complete inverse image matters for equidistribution. Other controls exercise `M=1`, `d=1`, quotient wraparound, and an empty family with `m=10` at `N=36`. [Native Lean controls](src/NativeControls.lean) · [Independent quantifier check](src/ReviewAudit.lean)

## Replay

Use Python 3.9 or later, the installed Lean 4.33.1 toolchain (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), and a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned dependencies, including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The checkout must include the compiled FC utility modules and the Lake package caches. All 22 mathematical and verification modules under `src` are rebuilt privately. Direct imports are checked against their precise paths. The external library cache and installed compiler are replay inputs. [Pinned inputs and source attribution](provenance.json)

```sh
python3 -I -B replay.py --fc '/path/to/formal-conjectures' --out '/path/to/replay outputs'
python3 -I -B verification/test_replay.py
shasum -a 256 -c SHA256SUMS
```

The first command creates a unique run directory and writes its result, errors and timings to `receipt.json`. The independent checker compares 109 named axiom reports (98 distinct names), all 90 kernel declarations in seven modules, and seven dependency routes. Three warnings belong to the upstream catalogue placeholders. The independent positive control exposes `sorryAx` on the original one-dimensional catalogue theorem. The research results use subsets of `propext`, `Classical.choice`, and `Quot.sound`. The driver separately runs the toolchain's `leanchecker` on six modules and reruns the integer Fourier and tiling counts. [Public review](REVIEW.md) · [Reference replay](verification/reference-run/receipt.json) · [Regression tests](verification/test_replay.py)

Malikiosis’s Proposition 8.4 uses the equidistribution and smaller-spectrum argument for unions of prime cycles in a two-prime setting. Kiss, Malikiosis, Somlai and Vizer’s Lemma 2.8 treats square-free order and prime-order cosets using a smaller individual tiling assertion. Those proofs motivate the slice method. This package proves the signed character identity for arbitrary positive multipliers and uses a smaller common-complement assertion for the simultaneous conclusion. Jiahui Liang supplied the MIT-licensed Fourier symmetry in the included donor modules. Alewawa supplied the two registered reductions. [Malikiosis, Proposition 8.4](https://doi.org/10.1017/fms.2022.14) · [Kiss et al., Lemma 2.8](https://doi.org/10.1007/s00041-022-09972-0) · [Liang’s Fourier source](https://github.com/LingYi-Liang/squarefree-fuglede-lean/blob/3c043465f7be7e2ab534cd5230852c18d06ab984/FugledeAudit/FiniteFourierBasics.lean) · [Notices](NOTICE)
