# Lean proof of the 2-Visits reduction

## Surplus.lean

Run `./check.sh` in the package root using Lean 4.19.0 on PATH or set
`LEAN` to the executable's absolute path. Only the bundled library is used.

Task labels are list indices. Deadline order is immaterial for counting.
The multiset is stored with the extra copies first. `Layout.born` tests
source positions and `base` filters positions 1 through 2b. The last digit
column has weight R² times 2^(ℓ−1). The two refresh endpoints in end-of-J
coordinates are u+100g and u+10100g. The final sink is u+1010100g+1.
`distinct` counts each value at its last occurrence. `Feasible` requires
the chronological visits, disjointness and coverage of every slot.

See [STATUS](../STATUS.md) for the precise scope. The file includes a
triangle-size count for any targets and examples of both trivial outcomes.

Author dIHlHIb. AI-assisted and without human expert or journal review.

## Further checked steps

* Menus.lean uses zero-based Fin indices. A Wiring gives the numbered
  matching tables, inverse maps, reversed pairs, same-position links and
  coverage of consecutive rows. The proof works even if there are extra
  same-position links. The oriented edge is stored own vertex first.
  For the second end in the graph ordering, reversing it gives the code in
  the paper. Thus menus are represented by existential edge choices.
  The statement applies in particular to simple symmetric graphs.
  Triangle supplies actual tables, a positive and a negative example.
* Canonical.lean maximizes the total of designated primaries by exchanges.
  Packed means no primary can advance to a secondary within its deadline.
  The suffix counts of any two packed placements agree by reverse induction.
* Ranks.lean numbers paths from zero. The late capacities t are indexed by
  late input rank. Early routes start at e and may have arbitrarily many
  further arrivals. The final start receives unlimited credit. Tests.drop
  and Tests.cover are the necessary local counts in the tight case.
  The two-path-per-role example has a move from 41 to 43. The terminal
  example uses the isolated dip at 91.

## Following the general construction

All names below are in the namespace `Visits`. Lean works with lists
of labelled tasks. Permutation statements retain the multiplicities of
deadlines even when many paths end at the same position.

* `Tables.lean` enumerates rows in lexicographic order by skipping the
  diagonal. The parity of the column within a row assigns consecutive
  path links to the two groups. Each pair removes two rows. The unused
  rows pair off because the total k(k−1) is even. The numbering of links
  can differ from the Python numbering. Each dummy link contributes
  proposal zero. `Menus.explicit` uses actual
  lists of packed integers. `Columns.lean` converts the three bit groups
  to the column order used in the schedule and proves the weighted sum
  identity. A complete four-vertex graph exercises the general tables.
* `Size.lean` defines `polyCore` and `polySize`. The proof replaces M by
  2(n²+1), 2^J by M³ and 100^J by at most (M³)^7. These polynomials
  have absolute exponents. `Geometry.lean` defines `makePlan` and checks
  the integer scales, gaps and divisibility. Index t is the input cut of
  paper stage t+1. `Y t i` is the nominal at cut t with B rows first.
* `Events.lean` records rises and drops in separate lists. `Targets.lean`
  excludes zero and changes the even targets at precisely those events.
  `exactTargets` uses a sum identity so no truncated subtraction is
  needed. At every h from zero through 2s, the number of targets at
  most h plus the number of rises up to h equals ⌊h/2⌋ plus the number
  of drops up to h. `source_iff` relates the source list to `Layout.born`.
* `Matching.lean` uses prefix counts to characterize the packed primary
  set. The proof matches the smallest target to the smallest capacity
  and recurses. `Blocks.lean` splits at a boundary with equal primary
  and deadline counts. `Padding.lean` identifies the two padding blocks,
  partitions all slots, and removes the translations.
* `Flow.lean` removes loops. An arc from p to d contributes at h when
  2p ≤ h < p+d. `Paths.lean` decomposes the arcs by removing an edge with
  smallest start, moving its source to the destination and then prepending
  the edge to the corresponding path. The converse restores the missing
  loops. The path 4 → 9 → 12 misses threshold 17.
* `Advance.lean` gives each unfinished path at p credit from 2p and
  removes that credit at p+d when an arc is attached. `Values.lean`
  checks the exact integer displacements. `Stages.lean` threads the open
  starts through all generations and both refreshes. `Forward.lean`
  charges one isolated dip per selected menu entry and closes every path.
  `triangleSchedule` proves feasibility of the full triangle construction
  without expanding the enormous list during checking.

## Reading the converse

* `Cursors.lean` cuts a path at position u. Its current start is the
  left endpoint of the unique crossing arc and its first arrival is the
  right endpoint. For the part of the path inside that gap the test is
  exact, including at the integer just before twice the arrival.
* `Cuts.lean` partitions paths using their first arrival and proves the
  two counts in Section 6. `Windows.lean` checks the stage boundaries,
  including the factor 100 in the gap scale. `Demand.lean` restricts the
  global prefix identity to each stage. The number of active paths at a
  cut is the number of sources up through that cut less the number of
  sinks up through it, with sink multiplicities included.
* `Ordering.lean` sorts terminal early paths by first arrival and terminal
  late paths independently by first capacity. The one-integer exception
  in the local comparison comes from the actual dip set.
  `Retention.lean` bounds the last start of an early path and identifies
  which paths survive each tight stage.
* `Births.lean` rules out movement during the initial and refresh
  births. `Refreshes.lean` counts the starts that could have waited
  through the second refresh. The terminal pairing allows at most one
  such start per pair. The late inputs are too recent to have waited
  through the first refresh. Thus both refreshes retain the same m paths.
* `Backward.lean` uses the upper bound twice to show that all starts at
  the end of generation J postdate its input cut. The same argument for
  an arbitrary generation with no waiting propagates this conclusion
  backwards. `Routing.noRetention` requires only a routing and a valid
  generation index.
* `Local.lean` reads each early path's extra moves from its crossing arcs.
  Testing just before a drop bounds first arrivals. Testing throughout
  the comparison interval gives the coverage premise of `Ranks.Stage.rank`.
  `Assign.lean` uses endpoint rises for the first J−1 generations and the
  actual sink multiplicities in the last generation.
* `Propagation.lean` records the resulting inequalities in `Plan.Trace`.
  The paths are ordered by first arrival on the early side and by input
  on the late side. The proof derives which A and B values wait, with
  no assumption on the order of the guards.
* `Weigh.lean` doubles the paper's weights to keep the sums integral.
  The sum of B plus twice A is largest when A receives the largest m
  endpoints. Capping all endpoints at the boundary between the two
  types proves that equality forces this split. Induction then recovers
  column permutations and exact A displacements.
* `Equality.lean` combines the terminal pairs, the two refresh bounds and
  the weighted sum. Equality forces a dip at each waiting start plus s.
  The row separation identifies its unique menu. `Routing.recover`
  returns an array satisfying the very same lists used in the forward
  direction.

## The output theorem

`Reduction.lean` defines `Simple n` using a symmetric Boolean adjacency
matrix with false diagonal. A clique assigns vertices to the k positions.
Every two different positions must be adjacent, which forces distinct
vertices. `Simple.raw` uses the padded construction for k ≥ 3 and n ≥ 2.
The other inputs are decided directly, including the empty clique.
`Simple.output` sorts the list. Relabelling the tasks preserves both
feasibility and surplus.

Read `Simple.reduction` for the equivalence, exact surplus, polynomial
bounds and sorted valid deadlines. `Simple.main` gives the exact task
count and the core bound in the main range. The functions defining the
output use a choice of legal link tables that depends only on k, so
`output` is noncomputable in Lean. The equivalence alone would be trivial
for an arbitrary noncomputable output, so read the definitions of `raw`
and `makePlan` too. The file proves mathematical
properties of that output. The paper gives the time analysis and the
parameterized complexity argument.

`Examples.lean` follows a triangle through the converse. Of the 24 paths
entering generation one, 12 are early and 12 late. Six wait through both
refreshes. The last comparison has six paths on each side. The examples
in `Reduction.lean` also include a graph without a triangle, the
zero-vertex graph, and a single edge.
