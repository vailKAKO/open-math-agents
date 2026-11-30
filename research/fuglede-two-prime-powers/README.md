# Common tiling complements from a fixed spectrum at two-prime-power orders

Let $N=p^a q^b$ for distinct primes $p,q$ and natural exponents $a,b$. Fix a finite frequency set $K\subseteq\mathbb Z/N\mathbb Z$. There exists a finite complement $C$ such that **every** $W$ of the same cardinality, with $q\nmid |W|$ and the characters of $K$ orthogonal on $W$, tiles with $C$. Every residue has exactly one ordered representation $w+c$. The theorem chooses $C$ after $K$ and before the physical set or family. [Frozen Lean proof](src/TwoPrimePowerFuglede.lean)

Romanos-Diogenes Malikiosis proves the individual spectral-to-tiling implication at positive exponents for $pq\nmid |W|$, exchanging the primes to put $q\nmid |W|$. The Lean development takes the digit positions from the single given spectrum. Its characteristic-$q$ counting proof then works for every compatible set and permits either exponent to be zero. [Malikiosis, Theorem 6.1](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-the-structure-of-spectral-and-tiling-subsets-of-cyclic-groups/C88B90F8C33116A63C5261E8B6289FBE) · [Independent mathematical review](verification/REVIEW.md)

## Registered statements and boundaries

| Registered obligation | Consequence for the specified modulus and size |
| --- | --- |
| `Fuglede.FugledeConjecture.variants.dim_1.R1.H4.R1.H2` | One complement works for every member of a finite family that shares the given spectrum. |
| `Fuglede.FugledeConjecture.variants.dim_1.R1.H4.R1.H2.R1.H1` | Every eligible individual spectral set tiles the cyclic group. |

The literal consumers keep the signed difference of frequency representatives in the complex exponential and the unique ordered-pair conclusion. The common-family clause includes empty families even when their prescribed size fails to divide $N$. An eligible physical set forces its cardinality to divide $p^a$. Both full registrations are equivalent to the complementary cases once these restricted results are available. The unrestricted cyclic implications and the original real-line question remain outside the proof. [Actual consumers](src/RegisteredConsumer.lean) · [Remainder equivalences and cardinal saturation](src/IndependentConsumer.lean)

At $N=36$ and size three, $\{0,12,24\}$ and $\{0,1,2\}$ can serve as each other’s spectrum. They share no tiling complement. Thus the new statement genuinely uses $K$ even within the admissible arithmetic domain. Separate checks at this order exhibit a common complement for two sets with the same spectrum, the mixed character orders 18 and 36, a five-point spectrum incompatible with every physical set of its size, and failure of projection injectivity when the excluded prime divides the cardinality. [Independent witness-order test](src/Independent36.lean) · [Two-member family and collision controls](src/RepeatedPrimeControls.lean)

## How the proof counts

Ordinary reduction $\pi$ modulo $p^a$ sends $K$ to a set with certain $p$-power difference orders. They specify the occupied digit positions. The missing positions determine a digit set $D$ in the quotient before $W$ is chosen. At an occupied order, orthogonality supplies a cyclotomic factor of the full integral mask. Reduction modulo $q$ removes the $q$-power part of its order and leaves the required $p$-power factor. The other factors come from $D$. [Cyclotomic and CRT lemmas](src/TwoPrimePowerAlgebra.lean)

In the quotient representation count, each term retains its original index in $W\times D$. A faithful character over the algebraic closure of $\mathbb F_q$ and the nonzero total mass rule out a missing output. The integer cardinal bound $|W||D|\leq p^a$ then forces exactly one representation in each fiber. This proves physical injectivity of $\pi$ on $W$ as a consequence. Pulling $D$ back along $\pi$ gives the common tiling complement in the original group. [Modular Fourier counting](src/ModularFourier.lean) · [Checked proof dependencies](src/DependencyAudit.lean)

## Sources and attribution

- The main proof has 9,091 bytes and SHA-256 `feb32523a47bc1b52c15537f53a6088818595164bbe0a44604e2a90ca4c36ebd`. The 5,941-byte native consumer has SHA-256 `c929f727df24f7588798ceb9283fcdebf9059eb850febc0501ade5c7fb9a0425`. The 30 November 2026 analysis unit used GPT-6.2-Sol for the main arithmetic, proof and consumers. Two separate GPT-6.2-Astra contributors supplied the modular Fourier lemma and repeated-prime examples. Three further Lean files and two arithmetic controls came from independent verification. [Frozen worker inventory](verification/worker-source-manifest.json) · [Independent source and proof receipt](verification/independent-review.json)
- The earlier AI-assisted prime-power research unit contributed the unchanged 19,317-byte `FugledePrimePower.lean`, SHA-256 `0126ecee877f7dda49bc77902e8ce12257d3c45be6828e3a1576c5a09d65afaf`. Its digit-mask and Fourier contributions credit Malikiosis and Mihail N. Kolountzakis, Alewawa’s common-spectrum note and cole-dexter’s accepted mask proof. The present proof uses their native phase bridge, cyclotomic mask lemmas, digit realization and orthogonal-family bound. [Original prime-power package](https://github.com/vailKAKO/open-math-agents/tree/60c6c472002be725f66b51e502aa2f7a5c6c5e15/research/fuglede-primepower) · [Digit-mask source, §4](https://arxiv.org/pdf/1612.01328v2#page=8) · [cole-dexter’s proof](https://github.com/lefttosolve2/open-math-agents/blob/6e525e0f8766291a29034c0d1f26918a7ca12c43/proofs/Fuglede.FugledeConjecture.variants.dim_1.R1.H2.R1.H2.R1.H1.lean)
- The original statement is by the Formal Conjectures Authors. The three Left to Solve reductions retain their full headers and match catalogue commit `b3c3c74d12fa254a520338c608aa647fc8037c4a`. The 542-byte H2 and 429-byte H1 declarations are checked directly inside those sources. The unchanged worker inventory has SHA-256 `438a888c8a6a7b00650329bf3657a2e0e46d94499eb24666225efe3750d056e7`. All source, module and mathematical credit identities appear in the provenance manifest. The package uses Apache License 2.0. [Provenance](provenance.json) · [License](LICENSE) · [Notices](NOTICE)

## Reproduce

Use Python 3.9 or later and a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and its Mathlib dependency at `0df444a360eaa60ab8c11dca51a86af692955474`. The external cache supplies the toolchain, Mathlib and Formal Conjectures helper objects. Each run recompiles all 14 bundled Lean modules in its own import directory, resolves all 15 private import edges with `lean --deps`, checks the frozen sources and the exact named axiom sets, and runs both unchanged Python controls from private copies. [Replay driver](replay.py) · [Toolchain and dependency pins](provenance.json)

```sh
python3 -B replay.py --fc "/path/to/formal-conjectures" --out "/path/to/replay results"
python3 -B verification/test_replay.py
shasum -a 256 -c SHA256SUMS
```

The driver prints the path of the current invocation’s `receipt.json`. Each invocation owns its directory, with atomically updated status, individual timings, private import names, output hashes and logs. A later failure has its own receipt. The original catalogue emits its three existing placeholder warnings. The frozen proof and both native consumer exports depend only on the standard axioms. [Reference replay](verification/reference-run/receipt.json) · [Regression tests](verification/reporting-tests.txt)

The archived all-source replay took 92.826 seconds on arm64 macOS. Its 16 stages rebuilt 14 Lean modules and ran two independent finite calculations. The main proof took 5.247 seconds and the literal consumer 5.202 seconds. Of the 46 distinct named axiom reports, 39 use the standard three and seven finite checks use the two-axiom subset. The dependency audit matches 203 constant rows and 22 module counts against the independent traversal. A later invocation with a missing checkout produced a separate failed receipt and kept the successful receipt byte-identical. [Relocation and receipt comparison](verification/relocation.json)

The finite controls preserve the exact arithmetic scripts from the independent review. Four calculations over $\mathbb F_4$ distinguish zero mass, excessive total mass and loss of projected multiplicities. At orders 72 and 108, the repeated excluded factors $2^3$ and $3^3$ yield cyclotomic exponents 4 and 18. All 52 quotient fibers and 720 full-group fibers have unique representations in the tested families. [Field-count controls](verification/reference-run/modular-controls.json) · [Repeated-prime fibers](verification/reference-run/repeated-cyclotomic.json)
