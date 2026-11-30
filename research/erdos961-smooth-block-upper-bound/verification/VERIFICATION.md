# Relocated replay

**Exit 0.** One independently observed process ran the frozen driver from a third directory against a relocated package. Both the source and the new output paths contained spaces. The supplied FC file, every proof module and the actual consumers were compiled into new private objects. The process started at 2026-11-30T16:51:17.928+00:00 and ended at 2026-11-30T16:56:38.933+00:00. [Process observation](process.json) · [Driver output](driver.log)

| Measure | Observed |
| --- | ---: |
| Whole process, including startup and exit | 321.005 s |
| Driver clock, including optional experiment | 320.916 s |
| Primary run through the frozen-function diagnostic | 311.682 s |
| Native proof, consumer and audit | 16 fresh Lean builds, 290.030 s in compilation |
| Frozen-function diagnostic | 3 fresh Lean builds, 19.622 s in compilation |
| Isolated optional repair experiment | 2 fresh Lean builds, 9.229 s elapsed |
| Import-resolution commands | 21 |
| Commands with stored logs | 43, all exit 0 |

The 16 primary clean builds comprise FC 961, twelve frozen proof modules, the six-theorem consumer, the audit implementation and the audit command. The complete run executes 21 compilations, 21 import-resolution commands and one finite-control program. Environment identification and in-process integrity checks are outside that command count. The primary receipt was written before the optional execution. The driver and primary input manifest in this run hash to `92ecb58b6095609b5e8ceb493a16cbca8497f6714b61fd79f80ebfac87d48c26` and `d6a421b94de4625f2481fff8f3656db31ab92717944527d94358b031b9e46825`. [Run summary](run.json) · [Primary receipt, commands and object hashes](receipt.json) · [Optional receipt](optional-pr8550/receipt.json)

## Objects and declarations

The external utility profile was `pinned-lake-build`, SHA-256 `bfea6cdc3a9715d50e40e673892c5c81959885133221581669339893b6e14eac`. The replay hashed and copied 1,405 artifacts (51,979,376 bytes) for 281 FC utility modules. It verified those modules' source hashes against the FC pin. All nine Lake checkout revisions matched. Eight had compilation-library directories on the replay path. The CLI-only ninth checkout was pinned and supplied no imported object. Mathlib and its dependent library objects were reused under that lock. The donor rebuilds and comparisons were inherited from the earlier sealed review. [Pinned inputs](../pins/environment.json) · [Donor comparisons](../provenance/donor-comparisons.json)

| Kernel measurement | Count |
| --- | ---: |
| Candidate entries | 393 (360 theorems, 33 definitions) |
| Private candidate entries | 69 |
| Candidate generated-name patterns | 100 proof names, 131 simp names, 14 equation names, one matcher |
| Additional consumer entries | 9, including 3 generated entries |
| Compiler-only extra names | 9, absent from the kernel and its closure |
| Candidate closure / closure with all consumers | 61,397 / 61,406 |
| Native theorem / attained-minimum closure | 61,197 / 61,202 |

All 402 kernel entries had bodies, matched the actual imported type and body, and used at most the standard three axioms. Among the 393 proof entries, 247 used all three, 68 used `propext` and `Quot.sound`, 74 used only `propext` and four used none. All 31 printed proof audits and six printed consumer audits used exactly the three. The native theorem reached only `Erdos961.Erdos961Prop` from the 961 module, along with two private integer-order instances from FC support. The complete census, including each declaration's direct references, agrees with the earlier independent source build after dropping filesystem locations. Its canonical SHA-256 is `a213b8cbe95aec08edfc77df3947c7a590819c5da46be06a693b29e6dc965dd7`. [Full census](clean-census.json) · [Actual consumer output](logs/clean/NativeConsumers.build.txt)

## Discriminating controls

- At $(k,u,t)=(11,47,2)$, $49=7\cdot7$ contributes with $p=j=7$ and $7^2\mid\binom492=1176$. Requiring coprimality would lose it. The finite program checked 9,129 blocks, 43,678 full prime-power bounds and 13,432 medium-prime incidences.
- For $(10,20,2)$ only the included right endpoint $22$ supplies a qualifying prime. For $(5,14,2)$ incorrectly including $u=14$ supplies a false witness. For $(7,13,1)$ the divisor $p=k=7$ of $14$ fails the strict threshold.
- In $(1,3]$ both primes are removed by sieving at $z=3$. The squared-weight sum is $1/5$ and small primes must be added back. Cutting off the lcm in the quadratic form changes $2/5$ to $6/25$. There were 10,080 floor discrepancies, 1,271 rational real intervals, 26 squarefree/weight levels and 936 signed expansions.
- The finite tests exercise both sides of all endpoint splits at $k=2^{960},2^{1920}$ and thresholds through $10^{20}$. The Lean consumer separately proves that each prescribed window threshold precedes all eligible endpoints and multipliers. Its model $u=k+1$ distinguishes pointwise eventuality from one uniform threshold. The finite tests discriminate the formulas. The Lean proof establishes the asymptotic claim. [Finite control data](finite.json) · [Uniform consumer](../checks/NativeConsumers.lean)

Eight additional filesystem controls exercised the locked-input checks. They rejected missing consumer, interval and FC sources, a changed predicate, a stray proof object and a missing private cache artifact. A foreign FC target and proof object stayed out of the utility overlay. Changing a private cache artifact changed the fingerprint. These checks invoked no Lean process. The recorded compilation platform was Darwin arm64, using the pinned Lake utility profile. [Input integrity controls](input-integrity.json)

## Frozen source warnings and registered function

FC 961 printed its four source placeholder warnings at lines 43, 76, 83 and 92. The unchanged proof printed two lint warnings, concerning the binder `ht` in `Block` and the deprecated lemma `zero_le'` in `IntermediateCount`. The theta donor printed an informational `ring_nf` suggestion. [FC warnings](logs/clean/FormalConjectures.ErdosProblems.961.build.txt) · [Block log](logs/clean/Block.build.txt) · [Counting log](logs/clean/IntermediateCount.build.txt) · [Theta log](logs/clean/QuantTheta.build.txt)

Eight separate walks verified the expected registered-function diagnostic. The four direct edges from reflexivity go through `Erdos961.f`, `variants.well_defined` and `sylvester_schur` to `sorryAx`. The applied registered proposition reaches that same source axiom through its type. Its proof does not reference the registered upper-bound placeholder. The historical optional FC snapshot produced four placeholder warnings of its own and three standard-three printed checks, including its explicitly conditional consumer. The original polylogarithmic question remains open. The evidence records local Lean verification. The package has no official checker verdict or upstream PR. [Frozen-function walks](registered-f.json) · [Optional experiment](../optional/pr-8550/README.md)
