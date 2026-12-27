# Formal coverage

Lean proves the exact surplus and both directions for the trivial outputs.
The unchanged paper gives the complete mathematical reduction.

* `Visits.parameter` counts all copies beyond the first in the padded
  deadline multiset, for every k and n. The core target predicate is arbitrary.
  The proof shows the extra copies lie at positions with surviving base deadlines
  and that the padding and base list have no duplicates. No separation or
  target-count assumption is required for this count.
* `Visits.smallCorrect` and `smallCount` verify the two fixed outputs for
  every surplus, including the negative instance with deadlines 1 and 2.
  The Boolean is the result of the direct decision in Section 1.

For k ≥ 3 and n ≥ 2 neither direction of the schedule equivalence is formalized.
In particular the code does not construct the targets from a graph, prove that
there are s of them, establish schedule normalization, or connect the menus
and paths to arbitrary schedules. W[1]-hardness remains a paper conclusion.

Author dIHlHIb. Heavy AI assistance. No human expert or journal review.
