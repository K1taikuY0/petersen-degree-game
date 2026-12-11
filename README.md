# The Maker–Breaker degree game on the Petersen graph

In the Maker-first 1-degree game, Maker can complete a vertex star by
her sixth move. Breaker can prevent completion on her first five moves.
After the first pair of moves, exact optimal play takes five further
Maker moves if the first two edges share a vertex and four if they
are disjoint.

The win answers the Petersen-graph conjecture in Section 3 of Lajos
Győrffy's *Degree Game for Special Regular Graphs*.
[arXiv:2608.11007v1](https://arxiv.org/abs/2608.11007v1)

## Artifacts

- [Research note](petersen-degree-game.pdf) and [LaTeX source](petersen-degree-game.tex)
- [Lean 4 formalization](PetersenDegreeGame.lean)
- [Independent Python search and optimal continuations](search.py)

## Reproduce

Run the following from the repository root. Lake uses the Lean version
in `lean-toolchain`. The formalization uses Lean's standard library.
The Python script uses Python 3.10 or newer and its standard library.

```sh
lake build
python search.py --play
```

The Lean declarations `maker_wins_in_six` and `breaker_can_hold_five`
certify the exact time from an empty board. The declaration
`opening_horizon_exact` gives the continuation time after any two
distinct opening edges.

The finite computations use `native_decide`. The build prints the
axiom dependencies, including `Lean.ofReduceBool`.

The Python script constructs the graph independently as the disjointness
graph on two-element subsets of a five-element set. Its output shows
each possible first Breaker reply to Maker's edge 0, the optimal
continuation time, and an optimal next Maker move. With `--play` it
also shows one full continuation per first-reply orbit.
