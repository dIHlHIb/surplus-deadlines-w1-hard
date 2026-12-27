# Formal coverage

For a simple graph G with n vertices and any natural number k, Lean's
`Visits.Simple.reduction` proves all of the following for `G.output k`.

* The sorted list is feasible exactly when G has a k-clique.
* The surplus equals 6k(k−1), including at k = 0 and k = 1.
* For N tasks each deadline is between 1 and 2N. Both N and every
  deadline are bounded by `Visits.polySize k n`, an explicit polynomial.

The only graph requirements are symmetry and absence of loops.
`Simple.directCorrect` justifies the direct decision outside the range
k ≥ 3 and n ≥ 2. Two more general counting and feasibility results
apply even before the graph construction.

* `Visits.parameter` counts all copies beyond the first in the padded
  deadline multiset, for every k and n. The core target predicate is arbitrary.
  The proof shows the extra copies lie at positions with surviving base deadlines
  and that the padding and base list have no duplicates. No separation or
  target-count assumption is required for this count.
* `Visits.smallCorrect` and `smallCount` verify the two fixed outputs for
  every surplus, including the negative instance with deadlines 1 and 2.
  The Boolean is the result of the direct decision in Section 1.

## Main construction

For k ≥ 3 and n ≥ 2, `Visits.Simple.main` also proves the exact size formula.
`Visits.schedule` uses a Boolean adjacency matrix with no loops.
It applies to every simple graph. The proof also works without symmetry
if a clique requires both directions of each edge.

* **Section 2.** `Menus.graph` verifies the radix split, exhaustion of
  digit blocks and complementarity for supplied link tables. `Menus.wiring`
  constructs three tables of k(k−1)/2 links each for any k. `Menus.menu_size` bounds the row
  lists by n(n−1) entries below R³. `Menus.toArray` proves the clique
  equivalence for the resulting lists with columns in weight order.
* **Sections 3 and 4.** `Plan.eventLayout` and `Plan.exactTargets` check
  parity, separation, exactly s distinct targets and all prefix counts.
  `Plan.sourceFacts`, `source_iff` and `sinkFacts` check the deadline
  changes and prefix balance. `canonical` and `uniqueSlots` prove the
  exchange argument and uniqueness of the packed primary slots.
  `positions` uses these slots and capacity comparisons. `Plan.padding` proves feasibility equivalent
  to core matching. `Plan.paths` proves both directions for increasing
  paths with the required threshold counts.
* **Size.** `Plan.surplusCount` gives 6k(k−1) and `Plan.sizeExact` gives
  N = c/2 + s + c with deadlines in [1,2N]. `output_bound` bounds both
  the number of tasks and all values by an explicit polynomial in n and k.
  The exponents are independent of k.
  The link numbering uses choice among legal completions and depends only
  on k, never on the graph. For k ≥ 3 and n ≥ 2 the graph enters only
  through its row lists. Lean does not prove that the output is computable
  in polynomial time. That argument is on paper.
* **Section 5.** `Plan.forward` uses the chosen digits to construct every
  generation, both refreshes and the terminal arcs. The credit inequality
  holds at every threshold. `triangleSchedule` is a worked example.
* **Section 6.** `Plan.Routing.flowCounts` and `endCounts` give the two
  cut bounds for arbitrary feasible paths. `divide` proves the equality
  case, and the terminal counts force that case at the last comparison.
  `endPairs` derives the terminal pairing inequality and forced dip via
  `Ranks.terminal`. The upper bound on a surviving start allows extra moves.
* **Section 7.** `sameWait`, `endRoles` and `noRetention` prove that both
  refreshes retain the same m paths, identify the terminal roles and
  exclude retention in every generation by backward induction.
* **Section 8.** `localRank` derives the tests of `Ranks.Stage.rank`
  including extra moves. `endLimit` and `traceAtJ` propagate individual
  bounds. `waitSplit` identifies the waiting A rows. `Plan.Trace.exact`
  analyzes equality in the weighted sum. `Plan.Routing.recover` closes
  the inequality, recovers the column permutations and proves row
  membership from the actual dips. The [Lean guide](lean/README.md)
  describes how the local results fit together.

## Scope of the checks

The paper is unchanged. Its Section 9 description of finite checks refers
to the Python programs. Lean now checks the general reduction in Sections
1–8, including the exclusion of arbitrary schedules for negative graphs.
It does not verify the Python implementation or analyze running time.
The final inference of W[1]-hardness for surplus from the W[1]-completeness
of parameterized Clique remains on paper.

Author dIHlHIb. Heavy AI assistance. No human expert or journal review.
