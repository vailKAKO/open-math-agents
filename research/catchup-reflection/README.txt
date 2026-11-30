Checked Catch-Up loss-reflection lemmas (partial research)

LossReflection.lean is the new contribution by vailKAKO/Codex. The eight
CatchUp modules are a dependency subset from Bo Cowgill's Catch-Up research
campaign, pinned at b0853b4e71d240ed539855cbaf91da7855a4685f:
https://github.com/bocowgill-collaborations/catch-up-research/tree/b0853b4e71d240ed539855cbaf91da7855a4685f
Their original copyright notices, LICENSE, NOTICE and CREDITS are retained.

Local adaptations: PairEntranceShadow.lean omits two no-op lines
    simp only at hsum
which fail with 'simp made no progress' under Lean4.33.1. All statements and
other proof steps are unchanged. Every fetched dependency also has one extra
trailing newline. Root compared Git blob hashes with the pinned public source;
upstream-blobs.json records those original identities and manifest.json records
our compiled files. Seven copied game definitions (including valueAux and value)
match pinned Formal Conjectures9097e2f after stripping comments/whitespace.

Root independently rebuilt every dependency from source, then compiled the new
file and audited all six advertised declarations. Only propext,
Classical.choice and Quot.sound occur. The new reflection statement says a
losing deficit reflects through an available counter into a winning deficit,
provided the two deficits differ. Thus two distinct losing deficits cannot
have an available arithmetic midpoint. Conditional consequences constrain the
remaining eight-shadow/two-anchor obstruction. They do NOT eliminate that
obstruction or prove the arbitrary-interval conjecture.

Reproduce from the pinned formal-conjectures checkout (Lean4.33.1, mathlib cached):

catchup_research_dir=/absolute/path/to/research/catchup-reflection
for module in Reference CompletedTurn WinningOpening Classifier Executable ZeroDeficit ExactSumLossObstruction PairEntranceShadow; do
  LEAN_PATH="$catchup_research_dir" lake env lean -R "$catchup_research_dir" -o "$catchup_research_dir/CatchUp/$module.olean" "$catchup_research_dir/CatchUp/$module.lean" || exit
 done
LEAN_PATH="$catchup_research_dir" lake env lean "$catchup_research_dir/LossReflection.lean"
