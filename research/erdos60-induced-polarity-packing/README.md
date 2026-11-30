# Three-edge paths after induced vertex deletions

Let $P$ be the standard orthogonal polarity graph of the projective plane over a finite field of order $q$. Delete any set $D$ of $k$ vertices. Each ordered pair of distinct, nonadjacent survivors has at least $\max(0,q-1-k)$ three-edge paths in the induced graph. In characteristic two, a single pair of endpoints per field attains equality for every $k<q$, with $D$ chosen after $k$. [Packing and sharpness](src/Erdos60Packing.lean) · [Induced-subgraph consumer](src/NativeConsumer.lean)

Splitting one vertex leaves at least $q-2$ paths between old nonadjacent endpoints for arbitrary split neighborhoods $S,T$. The original published bound is $q-3$. The consumer applies the improvement on the original graph and path definitions. [Published split source](src/PublishedSplit.lean) · [Improvement](src/SplitControl.lean) · [Original-type consumer](src/SplitConsumer.lean)

| Conclusion | Lean declaration |
|---|---|
| One packing works for all retained sets | `Unit11.packing_for_all_deletions` |
| Restriction to an induced polarity subgraph | `Unit11.Polarity.induced_polar_bound` |
| Fixed endpoints attain equality in characteristic two | `Unit11.Polarity.char_two_sharp_deletions` |
| Lower bound on unlabelled four-cycles after adding the edge | `Unit11.Polarity.copies_after_adding` |
| Strengthened bound on the published split graph | `PackingReview.publishedPlusTwo` |

**Registered closures total zero.** Native H1 concerns all sufficiently large extremal graphs. The checked implication to H1 and the eventual two-copy parent takes the explicit premise `Unit11.Residual`. It remains to prove the two-path bound for the extremal pairs specified there. [Semantic review](REVIEW.md) · [Registered reduction](src/OMAReductions/R_Erdos60_erdos_60_variants_two_copies_R1.lean)

## Replay

Use Python 3.9 or later, an installed Lean 4.33.1 toolchain, and a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its Lake manifest pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. The replay reads the installed Lean libraries, the dependency caches, and the two FC utility families. It checks the source inventory, toolchain and checkout revisions before building. [Machine manifest](provenance.json)

```sh
python3 -I -B replay.py --check-package
python3 -I -B replay.py --fc "../formal-conjectures" --output "../packing replay outputs"
```

Every invocation of the second command creates a fresh run directory under `--output`, outside the package and the FC checkout. It stages the verified source bytes, compiles all included proof modules, checks each resolved direct import, and runs fresh-import declaration censuses. The changed-source control replaces $k<q$ with $k\le q$ and recomputes the ordinary checksum. A valid stale module exercises import isolation and contains an unused private placeholder for the census to reject. The original three FC placeholders have a separate diagnostic. The finite controls enumerate small graphs, vertex deletions, projective points and split neighborhoods.

The run writes a portable `evidence/` directory containing the stage receipt, complete per-declaration axiom census, dependency comparisons, placeholder diagnostic, and finite results. Generated objects live outside that directory. The toolchain’s `leanchecker` also rechecks the main proof, split supplement and their two primary consumers. The process exit and the `status` in `evidence/receipt.json` give the replay verdict. [Independent controls](controls/independent.py) · [Prior review expectations](verification/review-baseline.json) · [Attribution](NOTICE)
