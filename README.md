# WOWII Conjecture 180 — Bipartite & Tree Cases (Lean 4 / Mathlib)

Unconditional, kernel-verified Lean 4 + Mathlib (`v4.36.0`) proofs of two special cases of
[Written on the Wall II, Conjecture 180](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
(E. DeLaVina, Conjectures of Graffiti.pc):

$$L_s(G) + b(G) \ge 1 + \alpha(G) + \max_v \mathrm{dist}_{\mathrm{even}}(v)$$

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
- $b(G) = |A| + |B|$ and $\max_v \mathrm{dist}_{\mathrm{even}}(v) = |A|$, reducing the inequality to $1 + \alpha(G) \le |L| + |B|$.
- For $n = 2$ ($K_2$): $|A| = |B| = 1$, $|L| = 2$, and $\alpha(G) \le 1$.
- For $n \ge 3$: start with a maximum independent set of $G$, view it as an independent set in the spanning tree $T$, and modify it as an independent set in $T$ (using `exists_leaf_absorbing_indep`; two leaves of $T$ may be adjacent in $G$, so independence is preserved in $T$, not necessarily in $G$) to obtain an independent set $I$ in $T$ containing every leaf of $T$ with $|I| \ge \alpha(G)$.
- Split $I \setminus L$ into $S_A = (I \cap A) \setminus L$ and $S_B = (I \cap B) \setminus L$, so $|I| = |L| + |S_A| + |S_B|$:
  - When $S_A \ne \emptyset$: every vertex in $S_A$ has degree $\ge 2$ in $T$ and all its tree neighbors lie in $B \setminus S_B$ (by bipartiteness and independence of $I$ in $T$). Applying the forest edge bound on $S_A \cup N_T(S_A)$ gives $2|S_A| \le |S_A| + |N_T(S_A)| - 1$, hence $|S_A| + 1 \le |N_T(S_A)| \le |B| - |S_B|$ and thus $1 + \alpha(G) \le 1 + |I| \le |L| + |B|$.
  - When $S_A = \emptyset$: pick any leaf $\ell \in L$. If $\ell \in B$, then $\ell$ is a vertex of $B$ outside $S_B$ by definition ($S_B = (I \cap B) \setminus L$). If $\ell \in A$, then $\ell$'s tree neighbor $w$ lies in $B$ (by bipartiteness) and outside $I$ (by independence in $T$, since $\ell \in L \subseteq I$), so $w$ is a vertex of $B$ outside $S_B$. In both cases $|S_B| < |B|$, yielding $1 + \alpha(G) \le 1 + |I| = 1 + |L| + |S_B| \le |L| + |B|$.

## License

Apache-2.0 — see [LICENSE](LICENSE).
