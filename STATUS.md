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
The code does not construct the targets from a graph, prove that
there are s of them, identify the padded primary blocks, or connect the menus
and paths to arbitrary schedules. W[1]-hardness remains a paper conclusion.

Author dIHlHIb. Heavy AI assistance. No human expert or journal review.

## Later Lean files

The paper's Section 2 equivalence is checked for every supplied Wiring
by Menus.graph, including the radix split, block exhaustion and complementary
digits. The general pairing algorithm, link count and menu size bound are
outside this proof. The new files also prove the Section 3 exchange and
uniqueness of packed primary slots, the rank inequalities of Lemma 3
including extra moves, and the terminal pairing inequality with its
equality test. The last two are local implications from threshold tests.
See lean/README.md for their exact inputs.

Still open are the graph-to-event layout and separation proof, target count,
padding equivalence, path decomposition, the forward route and its coverage,
deduction of the local tests from arbitrary paths, backward forcing of roles
and the weighted equality and dip extraction. The general reduction has no
end-to-end Lean theorem yet.
