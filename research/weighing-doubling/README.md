# Weighing matrices at orders \(2^r\) and \(24\cdot2^r\)

For every natural \(r\), let \(n=2^r\) or \(n=24\cdot2^r\). For each natural weight \(w\le n\), this Lean proof constructs an \(n\times n\) integer matrix \(W\) with entries in \(\{-1,0,1\}\) and \(WW^T=wI\). For every \(w<n\), it also obtains \(W^T=-W\). At positive order the strict bound is necessary for skewness, since a skew ternary row has a zero diagonal entry. The checked order-one cases include the zero matrix at weight zero and the identity at weight one. [Public proof](src/WeighingDoubling.lean) · [Native definition](src/FormalConjectures/Wikipedia/WeighingMatrix.lean) · [Independent controls](src/ReviewControls.lean)

| Declaration in `WeighingDoubling` | Conclusion |
|---|---|
| `weighing_of_pow_two`, `weighing_of_twentyFour_times_pow_two` | All ordinary weights up to and including the order. |
| `skew_of_pow_two`, `skew_of_twentyFour_times_pow_two` | All skew weights strictly below the order. |
| `dense_odd_iff_remaining_orders` | The actual registered `R1.H2` is equivalent to its dense odd-weight condition at orders outside both families. |

The native `R1.H2` concerns order \(4m\) when \(m\) is even, \(w\) is odd, and \(4\lfloor m/2\rfloor<w\le4m\). The residual condition retains these quantifiers and inequalities. For example, \((m,w)=(10,21)\) gives order 40. Existence at that order is already known in the literature. It lies outside the two Lean families in this package. The original conjecture at general orders still needs the residual H2 input and the separate R1.H1 input in the registered reducer. [Exact reducer](src/OMAReductions/R_WeighingMatrix_weighing_matrix_conjecture_R1.lean) · [1975 theorem and order-40 family](https://doi.org/10.1007/BF01836535)

## Construction and attribution

For a skew weighing matrix \(A\) of weight \(w\), the proof forms the four blocks \(A,A+eI,A-eI,-A\) for \(e\in\{0,1\}\). The doubled matrix is skew and has weight \(2w+e\). The diagonal of \(A\) is zero, so adding \(I\) to a skew witness at weight \(n-1\) gives an ordinary witness at full weight. Iterating on the binary digits constructs the dyadic family from the order-one zero seed. [Block and interval proofs](src/WeighingDoubling.lean)

At order 12 the proof checks eleven Goethals–Seidel seeds, covering weights zero through eleven except seven. Doubling covers the skew weights below 24 except 14 and 15. Two explicit signed-permutation constructions supply those missing weights. The Lean checker visits every cell of each matrix and verifies ternary entries, the row Gram and skewness. Doubling this completed seed family then gives every stated order \(24\cdot2^r\). [Independent reconstruction](verification/finite_control.py)

Geramita, Pullman and Wallis proved the ordinary dyadic theorem in *Families of weighing matrices* (1974), Corollaries 2–3 on printed p. 121. Geramita and Seberry Wallis proved the \(24\cdot2^r\) family in *Orthogonal designs II* (1975), Theorem 3(c) on p. 302. Their proof already uses the order-12 gap at seven and the order-24 exceptions 14 and 15. The explicit integer witnesses here are checked directly in Lean. Seberry Wallis's *Orthogonal Designs V* (1976) records the skew/design equivalence on p. 265, the doubling result on p. 267, and the order-24 result with attribution to the 1975 theorem in §4 on p. 274. Paper identities and page references are in the provenance record. [1974 paper](https://doi.org/10.1017/S0004972700040703) · [1975 author copy](https://documents.uow.edu.au/~jennie/WEBPDF/043_1975.pdf#page=4) · [1976 author copy](https://documents.uow.edu.au/~jennie/WEBPDF/048_1976.pdf) · [Provenance](provenance.json)

## Source and review identity

The independent review examined the 16,145-byte source `45b33a777fc6e818ab1f90dedd6e55397270fa6b14c05e4e2af6aaa161d7aa1a` and found an ambiguous historical attribution in its header. The 16,377-byte public source `45a8b00c08424a21ec07730840b21c423c02a4301bed81e6664d76299f156c1d` installs the reviewer's proposed correction. The import prefix and all 15,546 bytes after the module documentation match. The mathematical suffix has SHA-256 `2f611fe9ac3c7f96df99f3b4219be1fed20eceaebefeb6d3d892320b288da801`. The driver verifies the exact replacement and compiles the public source. The archive preserves the original review verbatim, including its historical filenames and commands. Its SHA-256 is `f50e83f3e8f1071938b6903a1a871960b6b6c26be860271d26064099eb78225f`. [Independent review](verification/independent/REVIEW.md) · [Reviewed source](verification/independent/src/WeighingDoubling.lean) · [Published correction](verification/header-correction.json)

## Replay

Use Python 3.10 or newer, Lean 4.33.1 and a built Formal Conjectures Git checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Lean, Mathlib and the Formal Conjectures utility modules come from this support cache. The driver checks the checkout revisions, compiler and host file hashes. It rebuilds the packaged original statement, R1 reduction, corrected proof and independent controls from source and checks each private import path with `lean --deps`.

```sh
python3 -B /path/to/package/replay.py \
  --fc /path/to/pinned/formal-conjectures \
  --out /path/to/replay-runs
python3 -B /path/to/package/verification/test_replay.py
```

Each invocation creates a fresh directory under `--out` with its own receipt, stage logs and compiled artifacts. `SHA256SUMS` covers the raw distribution bytes. The driver checks its entries, validates the mathematical suffix and rejects missing private modules or unexpected dependencies. From the package directory, `shasum -a 256 -c SHA256SUMS` checks the complete distribution independently. The two inherited placeholder warnings in the catalogue original are pinned to their locations. The reduction, public proof and controls compile with warnings as errors. [Driver](replay.py) · [Regression tests](verification/test_replay.py)

The reference replay records 14 axiom checks on the proof and seven on the independent controls. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. Three proof-dependency walks compare the exact local declarations reached by the dyadic theorem, the second family and the H2 equivalence. The finite reconstruction checks all eleven order-12 seeds, seven signed permutation supports and their 21 anticommuting pairs, 295 skew witnesses, ten full-weight witnesses and five deliberately malformed controls. These are records of local kernel and source checks. [Reference receipt](verification/reference-run/receipt.json) · [Finite control data](verification/independent/finite-results.json)

The original statement comes from the Formal Conjectures authors. The merged reduction credits `@desenyon`. The linked papers remain with their respective authors and publishers. [License](LICENSE) · [Upstream notice](NOTICE)
