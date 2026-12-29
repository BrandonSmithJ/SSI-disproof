# Refuting the Strong SetIntersection Conjecture

This repository accompanies the manuscript *Refuting the Strong SetIntersection
Conjecture* and contains the Lean 4 formalization of its
principal results.

## Main result

We present a deterministic word-RAM data structure for static SetIntersection
reporting that achieves:

- **Space:** $O(N^{183/99})$ words
- **Worst-case query time:** $O(N^{14/99} + p)$
- **Preprocessing time:** $O(N^2)$

Here, $N$ is the total size of the input sets and $p$ is the size of the
reported intersection. The resulting space–time product is
$ST = O(N^{2-1/99})$, refuting the Strong SetIntersection Conjecture.

The construction extends to every fixed polynomial search overhead
$T = \lceil N^\tau \rceil$ with $0 < \tau < 1$.

## Formal verification

The Lean 4 development verifies the combinatorial construction, reporting
correctness, and asymptotic resource bounds in an explicit array and loop
cost model. It incorporates the formalization of exact integer matrix
multiplication by [Przemysław Uznański](https://github.com/izulin/thinmatmul).

The proofs contain no admitted statements and depend only on Lean's standard
axioms.

See the [formalization documentation](lean/README.md)
for the proof structure, verification scope, dependencies, and reproduction
instructions.