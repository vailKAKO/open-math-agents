# Wilf’s inequality for numerical semigroups with large embedding dimension

For every numerical semigroup $S$, the frozen Lean proof establishes $c\le e\,n$ whenever $m\le 2e$. Here $m$ is the least positive member, $e$ is the number of indecomposable positive members, $c$ is the conductor, and $n$ counts members of $S$ strictly below $c$. Both $m=2e$ and $c=0$ are included. This formalizes Alessio Sammartano’s Theorem 18. The merged R2.H2 is equivalent to Wilf’s inequality in the remaining range $2e<m$. That universal assertion and the unrestricted Wilf conjecture remain unproved in this package. [Frozen Lean theorem](src/WilfLargeEmbedding.lean#L737) · [Sammartano, Theorem 18, p. 10](https://arxiv.org/pdf/1111.1863v3#page=10)

```lean
theorem wilf_of_multiplicity_le_twice_embeddingDim {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup)
    (hlarge : multiplicity S ≤ 2 * S.embeddingDim) :
    S.conductor ≤ S.embeddingDim * sporadicCount S
```

`IsNumericalSemigroup` means that the complement in $\mathbb N$ is finite. Multiplicity unfolds to R2’s `sInf {x : ℕ | 0 < x ∧ x ∈ S}`. The conductor is the least starting point of a full tail. For $c>0$ the left set includes zero, and $c-1$ is a gap, so the native count agrees with the paper’s count through the Frobenius number. For the whole of $\mathbb N$, $m=e=1$ and $c=n=0$. [Native support](src/FormalConjecturesForMathlib/NumberTheory/NumericalSemigroup.lean) · [FC statement and count](src/FormalConjectures/Wikipedia/WilfNumericalSemigroupConjecture.lean)

R2.H2 quantifies over every numerical semigroup with $e<m$. The proof `large_multiplicity_leaf_iff_complement` verifies the exact merged declaration in both directions. A semigroup with $2e<m$ satisfies the H2 hypothesis. Conversely, splitting at $m\le 2e$ uses the bounded theorem and the explicitly assumed complementary result. The original reduction still takes both H1 and H2 as premises. [Merged R2](src/OMAReductions/R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2.lean#L25) · [Iff proof](src/WilfLargeEmbedding.lean#L777) · [Literal type checks](src/EndpointAudit.lean)

## How the count works

The Apéry set has one least member in each residue class modulo $m$. Its positive representatives split into the $e-1$ atoms other than $m$ and a set $D$ of decomposables. Thus $m=e+\lvert D\rvert$. For $\lvert D\rvert\le2$, writing each decomposition as a sum of positive Apéry members supplies at least $\lvert D\rvert$ representatives that cannot be shifted maximal gaps. There are then at most $e-1$ maximal gaps. Each gap is a maximal gap minus a left member, yielding $c\le en$. [Apéry construction](src/WilfLargeEmbedding.lean#L24) · [Peak cover](src/WilfLargeEmbedding.lean#L369)

For $\lvert D\rvert\ge3$, let $a<b$ be the least two positive representatives. A decomposition different from $2a$ gives $a+b<c+m$ and $b<c$. Write $c=Lm+\rho$ with $1\le\rho\le m$. The sum of the quotients of $a,b$ is at most $L+1$. At equality both remainders are below $\rho$, and the three residue columns from $0,a,b$ give $2L+2$ left members. At strict inequality the base columns give at least $2L+1$. A left member outside the finite base supplies the extra unit. Once $n\ge2L+2$, the hypothesis $m\le2e$ gives $en\ge c$. [Column count](src/WilfLargeEmbedding.lean#L270) · [Quotient branches](src/WilfLargeEmbedding.lean#L614)

If the strict branch has no extra member, the only possible positive Apéry summands below $c$ are $a,b$. Then $D=\{2a,a+b,2b\}$, $m=e+3$, and the remainders force $\rho\le m-2$. If $\rho>e$ and $e\ge4$, the bounds give $\rho\le e+1$, $m+1\le2e$ and $L\ge1$. The integer surplus $en-c$ is at least $L(2e-m)+e-\rho$. The exceptional values $m=6,e=3,\rho=4$ would force the distinct remainders 4 and 5. Their sum has the same residue as the largest Apéry member $c-1+6=6L+9$. Uniqueness makes $a+b$ this maximum, yet $2b$ is a larger member. [Sparse case](src/WilfLargeEmbedding.lean#L636) · [Independent integer and exceptional-residue checks](src/BranchArithmetic.lean)

## Replay

Use Python 3.10 or later, Git, the installed Lean 4.33.1 toolchain with `leanchecker`, and a prepared Formal Conjectures checkout. Set `FORMAL_CONJECTURES_DIR` to that checkout. From the package directory, run

```sh
shasum -a 256 -c SHA256SUMS
python3 -B replay.py --fc "$FORMAL_CONJECTURES_DIR" --out "../Wilf replay runs"
python3 -I -B verification/test_replay.py -v
```

The compiler commit is `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The FC revision is `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`. The driver checks the FC and dependency Git revisions, Lake manifest, toolchain file, and native FC source bytes. The compiler can be on `PATH` or in the standard elan installation. The prepared checkout supplies its existing Lake build products. The Mathlib cache and the FC support and utility submodules must be available before starting. [Pinned FC](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Pinned Mathlib cache instructions](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/README.md#downloading-cached-build-files) · [Pins, source hashes and upstream links](provenance.json)

Each invocation creates its own empty build under `--out`. It copies and compiles all **11** bundled Lean sources, including `NumericalSemigroup`, the `FormalConjecturesForMathlib` and `FormalConjecturesUtil` wrappers, the FC Wilf file, merged R2, the frozen proof, the full donor and four review modules. For each source, `lean --deps` must resolve its complete direct import set to the expected canonical object paths. A bundled import must resolve to an object built by this invocation. The external cache supplies Lean’s standard library, Mathlib, Lake dependencies, the FC support siblings imported by the umbrella, and FC utility submodules such as the linters. Read-only links expose these siblings beside the rebuilt native module. Their resolved paths identify them as external. [Replay driver](replay.py)

The atomically replaced `receipt.json` in the reported run directory records progress, source and object hashes, command exits, warnings, named axioms, and relative log paths. Failed runs retain their own receipt and logs. The driver also invokes `leanchecker -v` separately on the new objects for the native support, FC Wilf source, R2 and frozen theorem. That receipt identifies the kernel check performed by the current invocation. The prior review’s kernel results are recorded separately. Both checks use Lean’s kernel and the pinned imported libraries. [Reference package replay](verification/reference-replay.json) · [Earlier independent expectations](verification/review-expectations.json) · [Failure tests](verification/test_replay.py)

The reference run took **89.475 seconds** on arm64 macOS with spaces in the package, checkout argument and output paths. Its 11 dependency checks verified 10 direct imports of freshly built objects and 296 external import occurrences, including implicit `Init`. A separate `leanchecker` process exited 0 in 31.025 seconds. The package includes its original receipt and selected logs. The receipt identifies the manifest at the time it was produced, before these results were added to the distribution. Running the command above generates a receipt for the manifest in hand and the complete logs and reachable-name lists. [Reference receipt](verification/reference-replay.json) · [Kernel output](verification/reference-kernel.txt) · [Driver test results](verification/replay-tests.txt)

## Dependency and finite checks

All 56 source declarations have named axiom checks. Each of the three endpoints has exactly `propext`, `Classical.choice` and `Quot.sound`. Their reachable-name counts, in order for the bounded theorem, implication to H2 and H2 equivalence, are 7,618, 7,620 and 7,622. The FC original contains two inherited `sorry` stubs. As negative controls the driver requires `sorryAx` for those two exact names. Neither stub occurs in the endpoints’ dependency lists. The driver verifies the actual name-list digests as well as their counts. The closures also exclude R2.H1 and R2.main. [Endpoint audit output](verification/reference-endpoints.txt) · [Endpoint audit](src/EndpointAudit.lean) · [Expected axiom lists and closure hashes](verification/review-expectations.json)

The copied `peak` and `count_peaks` declarations occupy donor lines 27–52 and frozen lines 369–394. The byte comparison includes the final LF. A separate Lean module compares the two elaborated types and bodies and all five generated local proof declarations after renaming private constants. The two closures contain the same 5,030 external names. Their sorted LF-joined list has SHA-256 `01db5c4d9d16de3f9ed651c555d5cf20a73ccf053370b74687dfe77ad1a7b1e7`. The frozen proof imports R2. The complete donor is imported by the comparison module. [Donor source](src/AcceptedDonor.lean#L27) · [Expression comparison](src/DonorAudit.lean) · [Seven matches](verification/reference-donor.txt)

| Control | Checked result |
|---|---|
| Whole naturals and every ordinary semigroup $\{0\}\cup[m,\infty)$, $m\ge2$ | The whole naturals give $c=n=0$. Ordinary semigroups give $c=e=m$, $n=1$ and equality. |
| $\langle4,5\rangle$ | $m=2e=4$, $c=12$, $n=6$. Two decomposable representatives and one maximal gap. |
| $\langle6,7,16\rangle$ and $\langle6,7,8\rangle$ | Both have $m=2e=6$ and $c=18$. The first has quotient equality and $n=7$, the second strict quotient with extras and $n=9$. |
| $\langle7,9,10,22\rangle$ and $\langle7,11,12,20\rangle$ | Strict quotient and no extra. Both have $e=4$, $n=5$. Their conductors are 16 and 18, with $\rho=2$ and $\rho=e=4$. |
| $\langle5,6\rangle$ | $2e=4<m=5$, so the residual premise has positive instances. |

For the six concrete examples, Lean constructs a submonoid from a finite left set and a full tail, and proves its conductor, multiplicity, embedding dimension, sporadic count and Apéry set. The independent generator computation certifies a full tail upon reaching $m$ consecutive members. [Native controls](src/NativeControls.lean) · [Generator and census results](verification/finite-expected.json)

The finite census covers positive Kunz coordinates for $m=2,\ldots,9$, capped at 8 through $m=6$ and at 4 for larger $m$. Of 123,464 vectors, 35,396 describe semigroups and 35,141 satisfy $m\le2e$. Their branch counts are 29,518 with at most two decomposables, 699 with quotient equality, 4,904 strict with extras, and 20 strict without extras. There are 255 semigroups in the complementary range and 88,068 vectors that fail closure. The original enumeration and the independent membership-and-sum enumeration produce the same SHA-256 over all 35,141 ordered eligible records, including vector positions, all representatives and all left members. The box contains no $m=6$ strict/no-extra row. The residue contradiction above covers the unrestricted exceptional case. [Original probe](verification/finite_probe.py) · [Independent enumeration](verification/independent.py) · [Record comparison](verification/compare_probe.py)

Sammartano’s Example 7 tests the small-decomposition cutoff. For $\langle7,8,10,19\rangle$ the generator calculation gives three decomposable Apéry elements and four maximal gaps, $9,11,12,13$. Here $e=4$, so the small-decomposition bound of $e-1$ maximal gaps would fail. [Paper, Example 7](https://arxiv.org/pdf/1111.1863v3#page=5) · [Generator calculation](verification/finite-expected.json)

## Provenance and credits

The 35,801-byte frozen proof has SHA-256 `8f2b8c98b886bccc994aae59f89c15f8640dfaccf3f47544aaa31c35ec458295`. The 1,751-byte excerpt has SHA-256 `3c62f3c08ad933faddbea8b8032732c5b29ac5e81d7267516d21e65c00d7eedc`. Its accepted donor has Git blob `3ca26adc880ce28281f9af0c4a1ed02406a1080b` and credits irwincollin, yooeonwoo and Cameron-Lyons. The merged reduction credits dogaozden. The Formal Conjectures Authors supplied the native semigroup definitions and original Wilf statement. Apache-2.0 licensing and upstream notices are included. [Accepted donor revision](https://github.com/lefttosolve2/open-math-agents/blob/40a289617a438da709fbbf4378771add070a9429/proofs/WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three.lean#L27) · [License](LICENSE) · [Notice](NOTICE)

The primary source is Alessio Sammartano, *Numerical semigroups with large embedding dimension satisfy Wilf’s conjecture*, arXiv:1111.1863v3. The reviewed PDF contains 136,602 bytes and has SHA-256 `7c5628d0ea8b48c9d3e626dd318e4ab394e4b2a7a6291f7657a2131d79a8e276`. [Primary paper, version 3](https://arxiv.org/abs/1111.1863v3)
