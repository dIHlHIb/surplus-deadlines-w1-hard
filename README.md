# 2-Visits with few duplicate deadlines

[Kanellopoulos, Pergaminelis, Kokkou, Markou and Pagourtzis (SODA 2026)](https://arxiv.org/abs/2507.11681) gave a linear-time algorithm for distinct deadlines. [Kanellopoulos, Mitropoulos, Pergaminelis and Tolias (ICALP 2026, full version v7, §8)](https://arxiv.org/pdf/2604.16030v7#page=27) proved strong NP-completeness at maximum multiplicity two. They ask “whether 2-Visits can be parameterized by the number of duplicates”. Their maximum-multiplicity bound allows arbitrarily many duplicates. We count each copy beyond the first and study fixed-parameter tractability.

**Result.** 2-Visits is W[1]-hard for the number of surplus copies
`r = number of tasks − number of distinct deadlines`. The reduction maps a simple graph and a clique size k to an instance with exactly `6k(k−1)` surplus copies. The Python implementation tests the main construction for graphs of order at least two and `k ≥ 3`. The paper and Lean handle the trivial inputs separately. The [paper](paper.pdf) gives the proof. Build the [LaTeX source](paper.tex) with two passes of pdfLaTeX using Latin Modern, amsmath, geometry and hyperref.

Each of N tasks with deadline d must occupy two slots x < y of a length-2N schedule, with x ≤ d and y − x ≤ d. In the proof the excess copies are endpoints of increasing paths. Counting which paths can contribute at the same time bounds a sequence of averages. Equality in a final comparison forces these averages to encode consistent choices of the clique vertices.

## Reproduce the checks

From this directory, run one command with Python 3.9 or newer, standard library only.

```sh
python3 -B check.py
```

The deterministic suite uses one process and needs no network, solver or TeX installation. It normally takes seconds. Leave assertions enabled.

| Check | Expected result |
| --- | --- |
| All deadline multisets on 1 through 6 tasks with deadlines in [1, 2N] | 14,776 tested, 9,555 feasible |
| Consecutive cores of sizes 1 through 3, all legal deadline and target choices | 114 tested, 98 feasible after padding |
| One digit group with 4 rows and 3 bits | 64 admissible out of 13,824 arrays |
| Four paths in a stage with two endpoint rises | Feasible counts by retained paths (0 through 4) are `[11, 108472, 237426, 6284, 1]` |
| Terminal stage with four possible dip sites | 189 feasible tuples over 16 dip sets. Exactly the sets containing both required dips work |
| Labelled graphs of orders 2, 3, 4 at k = 3 and order 4 at k = 4 | 138 cases, 25 positive, 222 ordered solutions |
| Remove the first row's required dip | All 222 corresponding witnesses rejected |

- [visits.py](visits.py) enumerates slot pairings from the schedule definition and compares the answers with a recursive Position Matching search. It separately checks padding by direct slot placement.
- [paths.py](paths.py) allows skipped stages, exchanges of roles and additional arrivals on the two finite sets of slots specified in the program. Four of the eleven tuples with zero retention include extra moves.
- [reduction.py](reduction.py) builds menus of weighted digit words, searches disjoint words and constructs the compressed matching instance and positive witnesses. For a core of size s, start with one deadline at every position 1 through s and add the signed changes in `delta`. Start with all even targets through 2s. For `events`, remove each rise and insert each drop. To obtain the actual schedule instance use the padding in Section 3 with c = s + 1.
- [check.py](check.py) compares solution counts with direct clique enumeration, checks all nonloop degrees and compares capacity and target prefix counts at every change. [examples.json](examples.json) gives three more inputs, including a five-clique with an isolated vertex.

## Limits

The theorem rules out FPT in the surplus unless FPT = W[1]. It does not rule out XP. It leaves open the separate parameterization by the number of distinct deadlines. No conclusion about infinite pinwheel scheduling is intended.

Even a triangle produces a core with more than 10⁶³ positions. The Python checks do not materialize it. They verify specific positive witnesses, and a removed dip invalidates that witness only. Negative graph cases use exhaustive clique and menu searches. The exclusion of arbitrary schedules in the general reduction rests on the proof.

## Authorship and review

GitHub user dIHlHIb. The proofs, programs and text were produced with heavy use of AI systems. One independent AI review re-derived the proofs. An independent AI reader compared the original Lean statements with the text. A second AI reader compared the definitions and final theorems of the full reduction with the text and the source problem. No human expert or journal has reviewed this work.

Code is licensed under MIT. Text and example data are licensed under CC BY 4.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).

## Lean 4.19.0

Run `./check.sh` with Lean 4.19.0 on PATH, or set `LEAN` to the executable.
The script checks the version, copies the toolchain pin and Lean sources
to a temporary directory, scans for forbidden proof shortcuts and builds
each file with one thread. The Python checks above are independent.

For every simple graph and every natural k, `Visits.Simple.reduction`
proves that the sorted deadline list has a schedule exactly when the graph
has a k-clique. It also proves the exact surplus, the deadline constraints
and an explicit polynomial bound on the expanded instance. For k ≥ 3 and
n ≥ 2, `Visits.Simple.main` gives the exact number of tasks.

The proof builds the link tables and targets, identifies the canonical
primary slots and passes between schedules and paths in both directions.
For arbitrary schedules it derives the counts needed for the local rank
and terminal comparisons. Equality forces the selected values to belong
to the graph's lists. The W[1] conclusion and the running time argument
are in the paper. See [formal coverage](STATUS.md) and the
[Lean guide](lean/README.md).
