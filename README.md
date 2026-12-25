# WOWII Conjecture 180 — Bipartite & Tree Cases (Lean 4 / Mathlib)

Unconditional, kernel-verified Lean 4 + Mathlib (`v4.36.0`) proofs of two special cases of
[Written on the Wall II, Conjecture 180](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
(E. DeLaVina, Conjectures of Graffiti.pc):

$$L_s(G) + b(G) \ge 1 + \alpha(G) + \max_v \operatorname{dist}_{\mathrm{even}}(v)$$

- `WrittenOnTheWallII.GraphConjecture180.conjecture180.variants.isBipartite`: every finite connected bipartite graph $G$ on $\ge 2$ vertices.
- `WrittenOnTheWallII.GraphConjecture180.conjecture180.variants.isTree`: every finite tree $G$ on $\ge 2$ vertices.

## Files

- `Challenge.lean` — statement-only surface matching `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture180.lean`) with `SimpleGraph.distEven`, `SimpleGraph.Ls`, `SimpleGraph.largestInducedBipartiteSubgraphSize`, and `SimpleGraph.b` copied verbatim from `FormalConjecturesForMathlib`.
- `Solution.lean` — complete unconditional proof with **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`**, using only `[propext, Classical.choice, Quot.sound]`.

## Build & Verification

```bash
lake exe cache get
lake build Challenge Solution
```

## Proof Outline

For a connected bipartite graph $G$ with bipartition $(A, B)$, $|A| \ge |B|$, and a spanning tree $T$ with leaf set $L$:
- $b(G) = |A| + |B|$ and $\max_v \operatorname{dist}_{\mathrm{even}}(v) = |A|$, reducing the inequality to $1 + \alpha(G) \le |L| + |B|$.
- For $n = 2$ ($K_2$): $|A| = |B| = 1$, $|L| = 2$, and $\alpha(G) \le 1$.
- For $n \ge 3$: absorb all leaves of $T$ into a maximum independent set $I$ without decreasing $|I|$ (`exists_leaf_absorbing_indep`), split $I$ into $S_A = (I \cap A) \setminus L$ and $S_B = (I \cap B) \setminus L$, and apply the forest edge bound on $S_A$ (plus the $L \subseteq I \land L \neq \emptyset$ contradiction when $S_A = \emptyset$).

## License

Apache-2.0 — see [LICENSE](LICENSE).
