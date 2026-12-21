# Parsons' theorems on R(C4, K_{1,n}) in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof of two
theorems of T. D. Parsons (1975) on the Ramsey number $f(n) = R(C_4, K_{1,n})$, the subject of
[Erdős problem #552](https://www.erdosproblems.com/552): $f(n) \le n + \lceil\sqrt n\thinspace \rceil + 1$
for every $n \ge 2$, and $f(q^2) = q^2 + q + 1$ for every prime power $q$. The second theorem is
joint with S. L. Lawrence. The questions of problem #552, including the one with the \$100 prize,
are open; this entry does not address them.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

$f(n)$ is the least $N$ such that every graph on $N$ vertices contains a 4-cycle or has a vertex
with $n$ non-neighbours, that is, a star $K_{1,n}$ in its complement. `Challenge.lean` imports
Mathlib only:

```lean
noncomputable def SimpleGraph.graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

theorem Erdos552Parsons.parsons_upper (n : ℕ) (hn : 2 ≤ n) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin n)) ≤ n + ⌈Real.sqrt n⌉₊ + 1

theorem Erdos552Parsons.parsons_prime_power_sq (q : ℕ) (hq : IsPrimePow q) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2))) = q ^ 2 + q + 1
```

`SimpleGraph.graphRamsey` is the definition of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at
commit `54914c8e4fcb429392af49d784274db329ae9feb`
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`), copied in the same source
form, and $f(n)$ is written exactly as in its `FormalConjectures/ErdosProblems/552.lean`. Up to the
namespace, the two theorems are the declarations `Erdos552.erdos_552.variants.parsons_upper` and
`Erdos552.erdos_552.variants.parsons_prime_power_sq` planned for formal-conjectures; Lean checks
that their types are the same terms up to binder names.

Parsons states the bound as $n + \sqrt{n - 1} + 2$. This is the same bound, since $f(n)$ is an
integer and $\lfloor\sqrt{n - 1}\rfloor + 1 = \lceil\sqrt n\thinspace \rceil$ for $n \ge 1$. It is false for
$n = 1$, since $f(1) = R(C_4, K_2) = 4$. For $q = 2, 3, 4$ the second theorem gives $f(4) = 7$,
$f(9) = 13$ and $f(16) = 21$, the values in Radziszowski's survey of small Ramsey numbers. The
infimum of the empty set is $0$ in Lean, but the proof shows that $n + \lceil\sqrt n\thinspace \rceil + 1$
is in the set, and the second theorem fixes the value exactly, so the statements have their usual
meaning. Parsons' value $f(q^2 + 1) = q^2 + q + 2$ is not formalized here.

## Layout

- `Challenge.lean`: the statements above, with `sorry`.
- `Solution.lean`: the same theorems, proved by the two halves of `Erdos552Parsons.parsons`.
- `Erdos552Parsons/Statement.lean`: the copied definition and `Erdos552Parsons.statement`, the
  conjunction of the two statements.
- `Erdos552Parsons/Friendship.lean`: the regular case of the friendship theorem, an excerpt of
  Mathlib's Archive (209 lines).
- `Erdos552Parsons/Proof.lean`: the proof (348 lines).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

Write $N$ for the number of vertices. A graph has no $K_{1,n}$ in its complement exactly when its
minimum degree is at least $N - n$. It has no 4-cycle exactly when two distinct vertices have at
most one common neighbour.

1. Upper bound. Let $s = \lceil\sqrt n\thinspace \rceil$ and $N = n + s + 1$, and suppose some graph on
   $N$ vertices has no 4-cycle and minimum degree at least $s + 1$. Count the paths of length two
   by their middle vertex and by their ends. This gives
   $N(s + 1)s \le \sum_v d(v)(d(v) - 1) \le N(N - 1)$. Since $n \le s^2$, also
   $N - 1 = n + s \le (s + 1)s$, so every inequality is an equality. The graph is
   $(s + 1)$-regular and any two distinct vertices have exactly one common neighbour.
2. Friendship. A $d$-regular graph with $d \ge 3$ in which any two distinct vertices have exactly
   one common neighbour does not exist. This is the regular case of the friendship theorem of
   Erdős, Rényi and Sós. The proof reduces the adjacency matrix modulo a prime factor of $d - 1$
   and compares two computations of a trace. Here $d = s + 1 \ge 3$ because $n \ge 2$.
3. Lower bound. Let $F$ be the field with $q$ elements. Take the polarity graph of the projective
   plane over $F$ for the form $x_0y_2 + x_1y_1 + x_2y_0$ and remove its absolute point $(0:0:1)$.
   In coordinates, the vertices are the pairs $(a, b) \in F^2$ and the elements $c \in F$, with
   $(a, b) \sim (c, d)$ when $b + d + ac = 0$ and $(a, b) \sim c$ when $a = c$. Two distinct
   vertices have at most one common neighbour, and every vertex has at least $q$ neighbours. So
   the graph has $q^2 + q$ vertices, no 4-cycle, and every vertex has at most $q^2 - 1$
   non-neighbours. Any $N \le q^2 + q$ of its vertices keep these properties, so $f(q^2) > q^2 + q$.
4. Part 1 at $n = q^2$ gives $f(q^2) \le q^2 + q + 1$.

`Erdos552Parsons/Friendship.lean` is an excerpt of Mathlib's
[`Archive/Wiedijk100Theorems/FriendshipGraphs.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Archive/Wiedijk100Theorems/FriendshipGraphs.lean)
by Aaron Anderson, Jalex Stark and Kyle Miller, with its copyright header. Mathlib's `Archive` is
not part of the library that other projects can import, so the lemmas leading to
`Friendship.false_of_three_le_degree` are copied verbatim, at the Mathlib version this project
builds against (`v4.35.0`). New in that file are the title and the description, the namespace and
the final theorem `regular_friendship_false`, which restates the result for any graph with
decidable adjacency.

This repository is a port of
[erdos552-parsons-lean](https://github.com/tunaovul/erdos552-parsons-lean/tree/e6faec8999b4251e82826b6b628d734c1b966a3d)
(Lean v4.33.1, built against formal-conjectures) to Lean v4.35.0, Mathlib `v4.35.0` alone, and the
module system. The mathematical argument is unchanged. The changes are:

- `SimpleGraph.graphRamsey` is copied into `Erdos552Parsons/Statement.lean` instead of being
  imported from formal-conjectures, and `Statement.lean` imports Mathlib.
- The friendship excerpt is taken again from the Archive at Mathlib `v4.35.0`. Its proofs differ
  from the earlier excerpt in three places (`ite_eq_right` for `if_neg`, `ite_true` for `if_true`,
  and a shorter proof of `card_mod_p_of_regular`); the statements are the same.
- Module headers: every file starts with `module`, uses `public import`, and opens
  `@[expose] public section`. The text of `Proof.lean` is otherwise unchanged.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`#print axioms` gives exactly `propext`, `Classical.choice` and `Quot.sound` for both theorems.

## Provenance and AI use

The proof was written by AI agents (Claude Fable 5.2 for the proof, in a blind attempt given only
the locked statement; Claude Opus 5.5 for the literature dossier, statement checks, cleanup and
this port) in Claude Code, inside a research harness with a locked statement, kernel-checked
verification and standard axioms only. No human wrote the Lean proof; the human maintainer chose
the target and approved the formal statement before any proving. See `formalization.yaml` for
details.

The mathematics is Parsons' and Lawrence's, and the friendship argument is from Mathlib's Archive.
The case of a prime $q$ of the second theorem is proved independently in Lean on
[Left to Solve](https://lefttosolve.com/p/Erdos552.erdos_552.parts.ii.R1.H1).

## References

- T. D. Parsons, *Ramsey graphs and block designs. I*, Trans. Amer. Math. Soc. 209 (1975), 33–44,
  Theorems 1 and 2. [doi:10.1090/S0002-9947-1975-0396317-X](https://doi.org/10.1090/S0002-9947-1975-0396317-X)
- S. A. Burr, P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, *Some complete bipartite
  graph–tree Ramsey numbers*, Ann. Discrete Math. 41 (1989), 79–89.
- P. Erdős, A. Rényi and V. T. Sós, *On a problem of graph theory*, Studia Sci. Math. Hungar. 1
  (1966), 215–235. (The friendship theorem.)
- S. P. Radziszowski, *Small Ramsey numbers*, Electron. J. Combin., Dynamic Survey DS1.
- [Erdős problem #552](https://www.erdosproblems.com/552)

## Licence

Apache-2.0 (`LICENSE`). `Erdos552Parsons/Friendship.lean` keeps the copyright notice of its Mathlib
authors and is under the same licence. `SimpleGraph.graphRamsey` is copied from formal-conjectures
(Apache-2.0, copyright The Formal Conjectures Authors).
