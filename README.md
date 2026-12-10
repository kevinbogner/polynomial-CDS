# polynomial-CDS

Lean 4 formalization of [*Perfect classical conditional disclosure of secrets with polynomial communication and shared randomness*, v1](https://hexagonmath.org/pdf/2612.01087v1).

[Statement.lean](Statement.lean) defines the models and states the results using only Mathlib. [Proofs.lean](Proofs.lean) proves the five numbered results.

| Paper | Lean theorem |
| --- | --- |
| Theorem 1 | `CDS.approximateDisclosure` |
| Theorem 2 | `CDS.linearCostDisclosure` |
| Corollary 3 | `CDS.perfectDisclosure` |
| Corollary 4 | `CDS.Quantum.polynomialDisclosureAndRouting` |
| Proposition 5 | `CDS.Quantum.exactFromConstantError` |

Theorem 2 also has explicit finite bounds in `CDS.exactFromConstantError`. The [nested-code proof](CDS/Code.lean) counts generator matrices and chooses a coset representative to obtain the dimensions and distances in the paper. The paper's unnumbered fixed-accuracy applications after Corollary 4 rely on further literature reductions outside this formalization.

## Build and audit

[Elan](https://github.com/leanprover/elan) selects the pinned Lean version. For a faster first build, download the Mathlib cache with `lake exe cache get`. Run `lake build` from this directory to build the proofs and run [Audit.lean](Audit.lean). The audit checks that each main theorem has the stated type and that every local theorem uses only Lean's three standard axioms.

Lake's comparator accepted all five numbered results, including both forms of Theorem 2, in `--paranoid` mode on macOS with sandboxing disabled.
