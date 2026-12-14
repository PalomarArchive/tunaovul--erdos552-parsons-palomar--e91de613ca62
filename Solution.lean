module

public import Erdos552Parsons

/-!
# Parsons' theorems on `R(C₄, K_{1,n})` (Erdős Problem #552): proofs

The proof development is in `Erdos552Parsons/`, and `Erdos552Parsons/Proof.lean` proves
`Erdos552Parsons.parsons : Erdos552Parsons.statement`. The body of `Erdos552Parsons.statement`
(`Erdos552Parsons/Statement.lean`) is the conjunction of the types of `parsons_upper` and
`parsons_prime_power_sq` below, written with `∀` and `→` in place of named binders, so each theorem
is one half of that proof. `SimpleGraph.graphRamsey`, copied from formal-conjectures, is in
`Erdos552Parsons/Statement.lean`.

Comparator checks that both theorems have the same types here as in `Challenge.lean`, that the
definitions they use agree, and that the proofs use only `propext`, `Classical.choice` and
`Quot.sound`.
-/

public section

namespace Erdos552Parsons

/-- **Parsons' upper bound.** See `Challenge.lean`. -/
theorem parsons_upper (n : ℕ) (hn : 2 ≤ n) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin n)) ≤ n + ⌈Real.sqrt n⌉₊ + 1 :=
  parsons.1 n hn

/-- **Parsons and Lawrence.** See `Challenge.lean`. -/
theorem parsons_prime_power_sq (q : ℕ) (hq : IsPrimePow q) :
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin (q ^ 2))) = q ^ 2 + q + 1 :=
  parsons.2 q hq

end Erdos552Parsons
