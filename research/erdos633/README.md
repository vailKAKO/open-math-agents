# A square-tiling criterion for triangles

[Lean proof](Erdos633SquareCriterion.lean) · [Exact imported consumer](Exact633Consumer.lean)

If a triangle's three side lengths are linearly independent over the integers,
and its three angles are also linearly independent over the integers, it can be
tiled by `n` congruent triangles exactly when `n` is a positive square. This
formalizes the precise original lemma
[`Erdos633.isCuttable_iff_isSquare_of_linearIndependent`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/633.lean#L65).
It does not prove the broader Erdős 633 classification or uniqueness of tilings.
The lemma is absent from the current Left to Solve catalogue; this is a checked
research artifact, not an accepted catalogue submission.

Corner-angle counts force the tiles to be similar to the outer triangle, with
one positive scale `t`. Area additivity gives `t² = n`. On each outer side,
whole tile edges cover the side except for finitely many vertices; their open
segments are disjoint. Counting those edges gives an integer matrix `M` with
`M a = t a` for the vector of outer side lengths. Their independence gives
`M² = n I`, hence `det(M)² = n³`, forcing `n` to be a square. A square
subdivision proves the converse.

The boundary matrix appears in Michael Beeson's
[Tiling triangle ABC with congruent triangles similar to ABC, §§6–7](https://www.michaelbeeson.com/research/papers/TriangleTilingSimilarCase.pdf).
The original source cites Alexander Soifer's
[Is There Anything Beyond the Solution?](https://doi.org/10.1007/978-0-387-74652-4_6).
Soifer's Problem 6.4 concerns uniqueness under these two independence
hypotheses; the formalized lemma here is the existence criterion.

The proof retains credited accepted Lean material from @TheWaler for corner
angle counts and @ArcaneSgtPepper for the square subdivision. Their Git blobs
and paths are pinned in [sources.json](sources.json), and the Apache-2.0
notice is retained in the proof. The new boundary decomposition permits
endpoint contacts and isolated boundary vertices. No pending PR supplies a
proof dependency.

Independent review rebuilt the untouched original module and checked the
actual imported theorem type. Both owned Lean files passed with warnings as
errors, and all 14 axiom audits used only `propext`, `Classical.choice` and
`Quot.sound`. The original source module emits six existing placeholder
warnings; the replacement proof does not use those admissions. Byte checks
and elaborated dependency comparisons cover the reused angle and square
construction code, including generated declarations.

To reproduce, prepare Formal Conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its Mathlib cache, using Lean
4.33.1. With `lake` and `lean` available on `PATH`, run:

```sh
python3 replay.py --fc /path/to/formal-conjectures
```

The script checks the source and dependency pins, rebuilds both proof files
and the original module in a temporary directory, and checks all 14 printed
axiom sets. It does not change the prepared checkout or reuse a previously
compiled version of either delivered proof.
