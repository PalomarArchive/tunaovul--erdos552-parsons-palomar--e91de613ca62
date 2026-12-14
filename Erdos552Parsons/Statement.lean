/-
`SimpleGraph.graphRamsey` below is copied verbatim from google-deepmind/formal-conjectures,
commit 54914c8e4fcb429392af49d784274db329ae9feb,
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`
(Copyright 2026 The Formal Conjectures Authors, Apache License 2.0).
-/
module

public import Mathlib

/-!
# Parsons' theorems on `R(C₄, K_{1,n})` (the solved part of Erdős #552)

`f(n) = R(C₄, K_{1,n})` is written exactly as in google-deepmind/formal-conjectures at commit
54914c8e4fcb429392af49d784274db329ae9feb, `FormalConjectures/ErdosProblems/552.lean`:
`SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))`.
`SimpleGraph.graphRamsey` is the definition of
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` at that commit, copied here so
that the development depends on Mathlib only. `Challenge.lean` restates it in the same source form,
and Comparator checks that the two are the same term.

1. For every `n ≥ 2`: `f(n) ≤ n + ⌈√n⌉ + 1`.
2. For every prime power `q`: `f(q²) = q² + q + 1`.

The two parts are the types of `parsons_upper` and `parsons_prime_power_sq` in `Challenge.lean`.

Edge cases:
* `n = 1` is excluded because the bound is false there (`f(1) = 4 > 3`), as in Parsons.
* `q = 1` is not a prime power.
* Part 2 pins the value, so the statement is not vacuous even if `graphRamsey` were `sInf ∅ = 0`.
* `q = 2, 3, 4` give `f(4) = 7`, `f(9) = 13` and `f(16) = 21`, the values in Radziszowski's
  survey *Small Ramsey numbers* (DS1.18, Table IVa).

## References

* T. D. Parsons, *Ramsey graphs and block designs. I*, Trans. Amer. Math. Soc. 209 (1975),
  33–44. Theorem 1, first clause (`f(n) ≤ n + √(n−1) + 2` for `n ≥ 2`, the same bound), and
  Theorem 2 (with S. L. Lawrence, `f(q²) = q² + q + 1` for prime powers `q`).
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

def statement : Prop :=
  (∀ n : ℕ, 2 ≤ n →
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
        ≤ n + ⌈Real.sqrt n⌉₊ + 1) ∧
  (∀ q : ℕ, IsPrimePow q →
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
          (completeBipartiteGraph (Fin 1) (Fin (q ^ 2))) = q ^ 2 + q + 1)

end Erdos552Parsons
