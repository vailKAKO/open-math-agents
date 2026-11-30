# Primitive solvable orbit groups in the Erdős 1162 count

For every $\varepsilon>0$ there is a single cutoff $C$ such that a solvable subgroup $D\le S_n$ needs at most $\varepsilon n$ generators whenever each orbit is a fixed point or has size at least $C$ and a primitive induced permutation group. The cutoff precedes $n$ and $D$. The argument applies to any number of orbits, including dependent orbit actions. [Frozen orbit theorem](src/NativeConsumer.lean) · [Exact hypothesis and conclusion](native/orbit-rank.txt)

A finite, faithful, quasiprimitive solvable action with at least two points has a regular normal elementary abelian subgroup. A single choice of coordinates on the points makes every group element affine. At a fixed degree $n=p^d$, one affine subgroup of $S_n$ of order at most $n^{d+1}$ contains a conjugate of every primitive solvable subgroup. The containing group depends on the degree data. The relabeling may depend on the subgroup. [Affine coordinates](src/PrimitiveAffine.lean) · [Fixed container](native/container.txt)

On an orbit of size $m\ge2$, the induced faithful group has order at most $m^{1+\lfloor\log_2 m\rfloor}$. The full group injects into the product of its orbit images, whose orders therefore bound its order even when those images are correlated. A fixed point contributes a factor of one. The inequality $2^{d(D)}\le |D|$, where $d(D)$ is the minimum generating-set size, gives the rank estimate after summing the orbit bounds. [Finite group rank bound](src/Unit19GeneratorBounds.lean)

## Remaining counting problem

The registered H2 asks for two constants before an arbitrary monotone function $g$. Its premise bounds *all subgroups of each solvable group* whose orbits are strictly smaller than its cutoff. Its conclusion counts *all labelled solvable subgroups of* $S_n$, with quadratic coefficient $1/16$. The result above supplies the primitive-orbit case of the large-orbit generator argument. The imprimitive block-kernel estimate, a cover for arbitrary transitive solvable groups, and the final counting transfer are still required on this route. The native parent continues to take H1, H2 and H3 as premises. The common affine container can itself be nonsolvable. [Registered transfer](native/H2.txt) · [Independent native consumer](src/ReviewConsumers.lean)

Roney-Dougal and Tracey proved the logarithmic asymptotic and the general generator and counting results. The broader Formal Conjectures question asks for an explicit asymptotic equivalent for the subgroup count itself. This source package closes zero registered steps. [Roney-Dougal–Tracey, Proposition 6.2 and Theorem 6.4](https://arxiv.org/pdf/2503.05416v1#page=21) · [Transitive cover, Theorem 8.6](https://arxiv.org/pdf/2503.05416v1#page=34) · [Native original](src/FormalConjectures/ErdosProblems/1162.lean)

## Reproduce

Use Python 3.9 or later, Lean 4.33.1, and a prepared Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned Mathlib and support library cache. From the package directory run

```sh
python3 -I -B replay.py --fc /path/to/formal-conjectures --output /path/to/replay-runs
python3 -I -B verification/test_replay.py
shasum -a 256 -c SHA256SUMS
```

Each invocation creates its own receipt and private import directory. The driver checks input hashes and resolved imports, compiles the original, four reducers, four frozen modules and independent consumers and auditors, then rechecks the post-original modules with Lean's separate kernel checker. The complete declaration census includes private proofs, generated declarations, and compiler-only names. Five expected upstream placeholders serve as positive controls. `finite_controls.py` independently checks the cyclic block systems, a diagonal action with a fixed point, the direction of conjugation into the fixed container, and a nonsolvable affine container. [Source pins and attribution](provenance.json) · [Independent review](REVIEW.md) · [Archived replay](verification/reference-run/receipt.json)
