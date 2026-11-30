# A counterexample to the universal spreading premise for Erdős 207

The registered reduction premise `Erdos207.erdos_207.R1.H2` asserts that every Steiner triple system of sufficiently large admissible order satisfies a spreading bound. This package proves its exact negation, `E207Pasch.not_H2`. It also proves `E207Pasch.universal_spreading_iff`. For any fixed natural parameter $g$, this eventual bound for every system holds exactly when $g\le 3$. [Frozen Lean proof](src/Erdos207Pasch.lean)

| Statement | Quantifiers over designs |
|---|---|
| Original Erdős 207 | For each $g\ge2$ and every sufficiently large $n\equiv1,3\pmod6$, **there exists** a design $H$ in which every family of $j$ blocks, $2\le j\le g$, spans at least $j+3$ points. |
| Registered H2 | For the same $g$ and orders $n$, **every** design $H$ has that property. |

The reducer obtains a plain design from H1, then applies H2 to that particular design. Its implication `H1 → H2 → type_of% @Erdos207.erdos_207` is valid. The counterexamples identify the false universal premise. The existential theorem about selecting a high-girth design is a separate result, proved by Matthew Kwan, Ashwin Sah, Mehtaab Sawhney and Michael Simkin. [Registered reducer](src/OMAReductions/R_Erdos207_erdos_207_R1.lean) · [Pinned original statement](src/FormalConjectures/ErdosProblems/207.lean) · [High-girth Steiner triple systems](https://annals.math.princeton.edu/2024/200-3/p04)

## Four blocks after every threshold

Use the nonzero binary vectors of dimension $d$ as points, labeled $1,\ldots,2^d-1$. Each pair $a,b$ has a unique third point given by bitwise XOR, so the triples form a Steiner triple system. Whenever $d\ge3$ the four blocks $\{1,2,3\}$, $\{1,4,5\}$, $\{2,4,6\}$ and $\{3,5,6\}$ span six points. The bound at $g=4$ requires at least seven.

Given any proposed threshold $T$, choose $d=2T+3$ and $n=2^d-1$. Then $n>T$ and $n\equiv1\pmod6$. This puts an explicit counterexample beyond every threshold. For the converse, two distinct blocks intersect in at most one point and together span at least five. A third block meets their union in at most two points, so three blocks span at least six. The conditions for $g=0,1$ hold vacuously. [Symbolic construction and classification](src/Erdos207Pasch.lean) · [Strict-threshold and boundary controls](src/CofinalControls.lean)

## Prior work and provenance

AItoBit's Formal Conjectures PR 6768 already proves `girthCondition_three` for every Steiner triple system and `not_girthCondition_four_fano` for the order-seven Fano plane. Its source at commit `1586fe8855ddcd90a73b8077a887d68650a688d0` has SHA-256 `4989e4b51a3f87cf70b6c10a99aeb318a69190e0686b6f2a8930e262c7708f2d`. The present proof gives a dimension-parametric construction, the cofinal countermodels and the explicit negation of the eventual registered H2. [Earlier three-block bound](https://github.com/AItoBit/formal-conjectures/blob/1586fe8855ddcd90a73b8077a887d68650a688d0/FormalConjectures/ErdosProblems/207.lean#L75-L101) · [Earlier Fano obstruction](https://github.com/AItoBit/formal-conjectures/blob/1586fe8855ddcd90a73b8077a887d68650a688d0/FormalConjectures/ErdosProblems/207.lean#L139-L165) · [PR 6768](https://github.com/google-deepmind/formal-conjectures/pull/6768)

Andyi955 authored the registered R1 reduction. Its Git blob is `00132fa3032208da3497696085c57b1dff6308e3`. The 252-byte H2 definition and every compiled source have individual hashes in the provenance manifest. The 10,471-byte counterexample source has SHA-256 `3c48b4432a08a740b5e330e9ac3dd853641f7d59527c9f4b3252dda64411937a`. [Pinned upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/370f4be9370bd5bbaf524dac881a1beafaf08c30/reductions/Erdos207.erdos_207.R1.lean#L19-L30) · [Manifest](provenance.json) · [License](LICENSE) · [Upstream notice](NOTICE)

This is a research package with local kernel evidence. In the 2026-11-30 catalogue snapshot, the step-disproof PR route was disabled and the linter directed false-step findings to the review-report route. [Pinned catalogue linter](https://github.com/lefttosolve2/open-math-agents/blob/370f4be9370bd5bbaf524dac881a1beafaf08c30/tools/lint.py#L429-L430)

## Replay

Use Python 3 and a prepared Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Set `FORMAL_CONJECTURES_DIR` to that checkout and run these commands from the package directory.

```sh
python3 replay.py --fc "$FORMAL_CONJECTURES_DIR" --out ../erdos207-runs
python3 -B verification/test_replay.py -v
```

The driver checks pinned source and Lake metadata, then recompiles **all six included Lean modules** into a fresh directory. Mathlib and the Formal Conjectures utility library come from the checkout's ordinary dependency cache. For each import between packaged modules, `lean --deps` must resolve the freshly compiled object. The original FC file emits its existing placeholder warning and the registered reducer emits its existing module-docstring warning. Warnings are errors in the proof and the three audit modules. The driver requires each expected axiom report by its exact name and accepts only subsets of `propext`, `Classical.choice` and `Quot.sound`. [Portable replay](replay.py) · [Checksums](SHA256SUMS)

| Check | Evidence |
|---|---|
| Export and consumer audits | 11 proof declarations, the literal H2, the actual two-premise parent application, and the strict three/four boundary. [Worker audit](src/Audit.lean) |
| Independent Lean audit | Tight bounds of five and six points, a lost third point if the labels are cut off at six, the one-block dimension-two design, and an order-15 obstruction in the residue class 3. [Independent audit](src/IndependentAudit.lean) |
| Cofinal controls | At an explicit order strictly above any chosen threshold, the binary design has a four-block Pasch. A single design satisfies the bound through three and violates it at four. [Cofinal controls](src/CofinalControls.lean) |
| Small finite check | At orders 7 and 15, enumeration verifies 21 and 105 distinct pairs, 7 and 35 blocks, and the four-block, six-point obstruction at each order. [Finite check](verification/fano_probe.py) |

The archived arm64 macOS run completed all seven stages in 33.838 seconds, including 5.671 seconds for the unchanged proof. It reports 32 named axiom observations across 21 distinct declarations. The cofinal arithmetic lemma `E207Pasch.binary_order` uses just `propext` and `Quot.sound`. Each invocation receives its own directory and atomically updated receipt. Errors record a failed stage, and a process terminated abruptly can leave its own receipt marked `running`. Previous runs retain their receipts and logs. [Reference run](verification/reference-run/receipt.json) · [Six driver regression tests](verification/test_replay.py)
