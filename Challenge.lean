/-
`SimpleGraph.graphRamsey` below is copied verbatim from google-deepmind/formal-conjectures,
commit 54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# Parsons' theorems on `R(C₄, K_{1,n})` (Erdős Problem #552): statements

Write `f(n) = R(C₄, K_{1,n})` for the least `N` such that every graph on `N` vertices contains a
4-cycle or has a vertex with `n` non-neighbours (a star `K_{1,n}` in its complement). Erdős
Problem #552, due to Burr, Erdős, Faudree, Rousseau and Schelp, asks to determine `f(n)`, and in
particular whether for every `c > 0` there are infinitely many `n` with `f(n) ≤ n + √n - c`.
Both questions are open. Parsons (Trans. Amer. Math. Soc. 209 (1975), 33–44) proved:

* `Erdos552Parsons.parsons_upper` (Theorem 1, first clause): `f(n) ≤ n + ⌈√n⌉ + 1` for every
  `n ≥ 2`.
* `Erdos552Parsons.parsons_prime_power_sq` (Theorem 2, with S. L. Lawrence):
  `f(q²) = q² + q + 1` for every prime power `q`.

## Conventions

* `f(n)` is written exactly as in google-deepmind/formal-conjectures,
  `FormalConjectures/ErdosProblems/552.lean`:
  `SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))`.
  `SimpleGraph.graphRamsey G H` is the infimum of the `N` such that every graph `C` on `Fin N`
  contains `G` or has `H` in its complement `Cᶜ`. It is the definition of formal-conjectures
  (commit 54914c8e, `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`), restated
  here in the same source form because a Challenge may import only Mathlib. Comparator checks that
  it is the same term as the copy used by the proof.
* `sInf ∅ = 0` on `ℕ`, so an upper bound on `graphRamsey` alone could hold vacuously. Here the
  proof shows that `n + ⌈√n⌉ + 1` lies in the set, and the second theorem pins the value exactly,
  so both have their usual meaning.
* Parsons states the bound as `n + √(n - 1) + 2`. This is the same bound, since `f(n)` is an
  integer and `⌊√(n - 1)⌋ + 1 = ⌈√n⌉` for `n ≥ 1`. It fails for `n = 1`, since
  `f(1) = R(C₄, K₂) = 4`. `q = 1` is not a prime power. `q = 2, 3, 4` give `f(4) = 7`,
  `f(9) = 13` and `f(16) = 21`, the values in Radziszowski's survey *Small Ramsey numbers*
  (DS1.18, Table IVa).
* Up to the namespace, the two theorems are the declarations
  `Erdos552.erdos_552.variants.parsons_upper` and
  `Erdos552.erdos_552.variants.parsons_prime_power_sq` planned for formal-conjectures; Lean checks
  that the types are the same terms up to binder names. Their conjunction, written with `∀` and `→`
  in place of named binders, is the body of the proposition `Erdos552Parsons.statement` in
  `Erdos552Parsons/Statement.lean`, which the proof development proves. Parsons' value
  `f(q² + 1) = q² + q + 2` is not stated here.
-/

@[expose] public section

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.

A 2-coloring of the complete graph on `Fin n` is represented by a graph `C` (the edges of the
first color) and its complement `Cᶜ` (the edges of the second color).
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Erdos552Parsons

/-- **Parsons' upper bound** (Trans. Amer. Math. Soc. 209 (1975), Theorem 1). For every `n ≥ 2`,
`R(C₄, K_{1,n}) ≤ n + ⌈√n⌉ + 1`. -/
theorem parsons_upper (n : ℕ) (hn : 2 ≤ n) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin n)) ≤ n + ⌈Real.sqrt n⌉₊ + 1 := by
  sorry

/-- **Parsons and Lawrence** (Trans. Amer. Math. Soc. 209 (1975), Theorem 2). For every prime power
`q`, `R(C₄, K_{1,q²}) = q² + q + 1`. -/
theorem parsons_prime_power_sq (q : ℕ) (hq : IsPrimePow q) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2))) = q ^ 2 + q + 1 := by
  sorry

end Erdos552Parsons
