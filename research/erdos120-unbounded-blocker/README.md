# An unbounded pattern refutes the stage blocker for Erdős 120

The Lean theorem `Erdos120R3Obstruction.not_registered_H2` proves the negation of the exact H2 in merged reduction R3. The original Erdős similarity question asks whether each infinite real pattern admits a measurable set of positive volume that contains no translated, nonzero dilation of the pattern. The displayed counterexample to H2 satisfies that original conclusion. The general question remains open. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/91e4f24832f73a5996ae16f3141c9e3dfc631e31/reductions/Erdos120.erdos_120.R3.lean) · [Pinned original statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/120.lean)

Fix $A=\{4\cdot 2^n:n\geq 0\}$. At stage $m=2$, the native guards admit every slope $a\in[1,2]$ at translation $b=0$. For any hole $U$, the outer measure of all slopes sending some point of $A$ into $U$ is at most

$$\operatorname{vol}(U)\sum_{n\geq0}(4\cdot 2^n)^{-1}=\tfrac12\operatorname{vol}(U).$$

Countable subadditivity and the change of variable for each nonzero dilation give this bound even for an arbitrary set $U$. H2 requires $\sum_m\operatorname{vol}(U_m)<1$. In particular $\operatorname{vol}(U_2)<2$, so the unit-length slope interval contains a slope that misses every point of $A$. That one slope defeats all possible finite samples at once. [Proof](src/Erdos120R3Obstruction.lean) · [Frozen native consumer](src/Audit.lean) · [Mathlib change of variables](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L347)

For each unbounded pattern, $[0,1]$ itself witnesses the original conclusion. Its inverse image under any nonzero affine dilation is bounded, for either sign of the slope. On the bounded branch, the compactness argument proves that pointwise hits by an open hole yield one finite sample for all admissible parameters of a stage. Constructing the holes remains an explicit assumption called `BoundedBlockers`. For every bounded infinite $A$, this assumption supplies one sequence of open holes with total volume below one and, at each stage, a finite subset of $A$ meeting every allowed affine copy in its hole. `original_of_bounded_blockers` derives the actual original proposition from that assumption. [Independent native controls](src/NativeControls.lean) · [Full hypothesis](src/Erdos120R3Obstruction.lean) · [Problem history and the previously recorded unbounded case](https://www.erdosproblems.com/history/120)

## Reproduce the check

Use Python 3.9 or later and an initialized Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its Lean 4.33.1 toolchain and cached dependencies. Run the following commands from this package. [Environment and complete source identities](provenance.json)

```sh
python3 -I -B replay.py --fc /path/to/formal-conjectures --output /path/to/replay-runs
python3 -I -B verification/test_replay.py
shasum -a 256 -c SHA256SUMS
```

Each invocation writes its own receipt and logs. The driver rebuilds the original, reduction, proof, consumers and audit modules from source. It checks Lean's resolved direct imports against the fresh private objects. The standard library, pinned Lake dependencies and Formal Conjectures utility libraries supply cached support. The axiom audit lists every kernel declaration of the mathematical modules, including private and generated declarations. The two original catalogue placeholders serve as separate positive controls. A second kernel replay checks the reducer and five subsequent modules. [Recorded fresh run](verification/reference-run/receipt.json) · [Declaration inventory](verification/reference-run/declarations.json) · [Independent review](REVIEW.md)

The source-level refutation has no official checker verdict or upstream submission. At the captured upstream revision, false-step submissions were gated by an absent feature flag. The original catalogue and its affirmative reduction hypotheses have zero new closure claims here. [Upstream lint at the recorded revision](https://github.com/lefttosolve2/open-math-agents/blob/91e4f24832f73a5996ae16f3141c9e3dfc631e31/tools/lint.py#L429) · [Source and contributor credits](NOTICE)
