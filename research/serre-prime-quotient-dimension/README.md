# Serre’s dimension inequality for complete regular local prime quotients

This Lean development proves the exact registered leaf `SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3.R1.H1`. Let $S$ be a complete regular local commutative ring in `Type`, and let $P,Q$ be prime ideals. If $(S/P)\otimes_S(S/Q)$ has finite length, then

$$\dim(S/P)+\dim(S/Q)\leq \dim(S).$$

Serre proved the classical dimension inequality for regular local rings in *Local Algebra*, Chapter V, Part B. The package closes this narrower Lean obligation by connecting the pinned statement to previously accepted dimension results. The actual parent still takes strict-dimension vanishing as its separate `H2` input. [Pinned native statement and parent](https://github.com/lefttosolve2/open-math-agents/blob/7112f7e7d4e188e800606ea58cea756ade464da6/reductions/SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3.R1.lean#L24) · [Exact proof](src/SerreDimExact.lean) · [Literal statement and parent audit](src/ConsumerAudit.lean)

## Proof

The bridge shows that the radical of $P+Q$ is the maximal ideal. Both prime ideals lie in the maximal ideal. Conversely, any prime above their sum lies in the supports of both prime quotients, and hence in the support of their tensor product. Finite length confines that support to the closed point. This supplies the radical equality in the accepted complete-ring dimension theorem. [Finite-length bridge](src/SerreBridge.lean) · [Merged support and dimension lemmas](https://github.com/lefttosolve2/open-math-agents/blob/7112f7e7d4e188e800606ea58cea756ade464da6/reductions/SerreMultiplicityConjectures.supportDim_add_supportDim_le_ringKrullDim.R1.lean#L676)

The complete-ring theorem uses the donor H2 for the equicharacteristic and unramified cases. In the ramified case, donor H3 gives an unramified presentation that preserves the quotient dimensions. Donor H2 bounds the sum there. Its positivity at equality conflicts with donor H4 vanishing, giving the desired bound downstairs. These donor obligations belong to the separate support-dimension reduction. The exact wrapper supplies all three proof terms. [Accepted dimension reduction](https://github.com/lefttosolve2/open-math-agents/pull/6323) · [Wrapper](src/SerreDimExact.lean)

The boundary audit takes both primes to be zero in `PowerSeries ℚ`. Their sum has zero radical, while the maximal ideal contains the nonzero series `X`. Thus the bridge's radical equality cannot follow from primality alone. The audit also uses the original non-negativity statement as a control for detecting its existing `sorryAx`. [Lean controls](verification/ReplayAudit.lean)

## Replay

Use Python 3.9 or later and a prepared Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The environment uses Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Its existing library cache supplies Mathlib, the pinned Lake dependencies and the built `FormalConjecturesUtil` and `FormalConjecturesForMathlib` libraries. To prepare the checkout, fetch the Mathlib cache with `lake exe cache get` and build the two utilities with `lake build FormalConjecturesForMathlib FormalConjecturesUtil`. The replay reads this external cache. [Pinned Formal Conjectures setup](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/README.md#usage-structure--features)

```sh
python3 -B replay.py --fc "$FC" --out "$OUT"
python3 -B verification/test_replay.py
shasum -a 256 -c SHA256SUMS
```

`FC` points to the prepared checkout and `OUT` to a separate results directory. Use `--lean` to supply the installed binary if Lean is outside its default Elan toolchain directory. Every invocation stages fresh sources and Lean objects in a new run directory. It checks the exact resolved object paths for private imports, verifies the pinned source bytes and original donor blobs, and writes a receipt and logs. The ten independently reviewed modules are byte-identical to the earlier replay. An eleventh module checks the axioms of every new public, private and generated declaration in the bridge, endpoint and literal consumer.

The exact solution, actual parent application and donor endpoints use `propext`, `Classical.choice` and `Quot.sound`. The bundled original emits seven inherited placeholder warnings, and the complete H2 donor emits inherited suggestion and lint warnings. The bridge, wrapper and both audits compile with warnings treated as errors. [Pin and warning inventory](provenance.json) · [Reference replay](verification/reference-run/receipt.json) · [Replay rejection tests](verification/replay-tests.txt)

The reference run rebuilt all eleven bundled modules on arm64 macOS in 199.939 seconds of compiler time. It checked 15 private import edges, 12 named axiom reports and six new declaration audits. It used relocated paths with spaces and the pristine pinned Lake configuration. A subsequent invocation with a missing checkout created a separate failed receipt and preserved the successful receipt byte-for-byte. [Relocation and failure evidence](verification/relocation.json)

## Catalogue format

The historical single-file kernel pass used 867,587 bytes. The step format caps the file at 524,288 bytes and permits only Mathlib imports after the registered target import. This modular research replay provides local kernel evidence. Catalogue acceptance, hosted CI and merge are outside its recorded results, and the original non-negativity obligation remains outside the proved leaf. [Pinned size and import rules](https://github.com/lefttosolve2/open-math-agents/blob/7112f7e7d4e188e800606ea58cea756ade464da6/tools/lint.py#L296) · [Source-size evidence](verification/compaction.json)

The measured shared-body assembly uses 686,909 bytes. Short names and conservative layout gave an optimistic estimate of 668,259 bytes. Even granting all measured donor names and line joins at zero cost leaves a 541,509-byte bound for those retained bodies with native and Mathlib token spellings preserved. A differently structured proof can have a different bound. [Compaction measurements](verification/compaction.json)

## Credits

The original statement is by the Formal Conjectures Authors. The non-negativity reduction credits @treybeathard-jpg, the defining split @theopavlove, and the support-dimension reduction @ItsNotTheGabs. The accepted H2 and H3 proofs are by @mattdorman. The accepted H4 is the reduction by @physbuzz with proofs by @marcusbuffett and @skhakim. Each reused donor has one recorded endpoint rename, and reversing it reproduces the full accepted source SHA-256 and Git blob. Source headers are preserved. [Source and PR pins](provenance.json) · [Attribution and changes](NOTICE) · [Upstream notice](verification/upstream-NOTICE.txt) · [Apache-2.0 license](LICENSE)

