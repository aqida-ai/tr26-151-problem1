# Lean proofs for ECCC TR26-151, Problems 1 and 3

This package accompanies the two notes by Babar Ahmed Khan. The sources target Lean 4.30.0-rc2 and Mathlib at commit `5450b53e5ddc75d46418fabb605edbf36bd0beb6`. The manifest pins every dependency. The bundled `TheoremL.lean` is the original triples module, reused for its finite-dimensional Hilbert space lemmas.

## Verified conclusions

| Declaration | Content |
|---|---|
| `StarKernel.real_projective`, `StarKernel.hermitian_projective` | Every real or Hermitian rank-`r` representation of the triples satisfies `r*(n-1)*(n-2) ≤ 26*D` for `3 ≤ n`. Rank one gives Problem 1. The hypotheses are the actual graph orthogonality and subspace dimension conditions. |
| `TripleCost.nine` | The nine-point representation in eight real coordinates. Its integral vectors have Gram entries `4*(card(A∩B)-1)` before unit normalization. |
| `TripleCost.finite_projective_bound`, `TripleCost.ten` | The finite permutation average for conventional complex projective rank and the ten-point bound `80/7`. |
| `TripleCost.projective_rank_limit` | The normalized complex projective rank converges to `c_f` and `1/26 ≤ c_f ≤ 1/7`. The proof constructs finite direct sums and uses the order properties of real infima. It has no design-existence assumption. |
| `SphereRate.orthogonalize`, `SphereRate.nonpositive` | Unit-norm latitude lifting of a prescribed zero, and an unconditional `n+1`-dimensional map for nonpositive inner products. |
| `SphereRate.real_splits`, `SphereRate.largest_zero` | For ambient dimension at least four, all monic Gegenbauer roots are real. For every degree at least two, a zero in `[0,1)` satisfies the explicit Vieta lower bound on its square. |
| `SphereRate.finite_sphere_bound` | The ceiling choice of degree and the unit orthogonalizing map given the normalized degree-`d` harmonic feature and its addition identity. Its feature dimension is the binomial-difference formula in the paper. |
| `SphereRate.degree_two_lift`, `SphereRate.quadratic_addition` | An unconditional quadratic feature construction using traceless tensors, including its addition identity and the latitude construction at eligible angles. |
| `SphereRate.sign_slice` | The real sign-cube embedding used for the lower rate, with the squared lengths and specified inner product verified algebraically. |

The sphere paper proves the all-degree addition formula application, the Jacobi edge estimate, the entropy asymptotics and the matching order using published results. A full Lean theorem for the unrestricted exponent still requires formalizing the general harmonic-feature construction and its dimension, the asymptotic estimates, and the Hrubeš–Iyer finite-cube bound or an independently verified substitute. No declaration in this package asserts an unproved sphere-exponent theorem.

## Reproduce

With the pinned Lean toolchain and a network-enabled first installation, run `lake exe cache get`, then `python check.py` from this directory. This invokes Lake and checks the printed dependencies of each release theorem against `propext`, `Classical.choice` and `Quot.sound`.

For an existing compiled Mathlib installation, run `python check.py --packages PATH_TO_LAKE_PACKAGES --lean PATH_TO_PINNED_LEAN`. This checks the package revisions, compiles each source into a new temporary directory, then audits the theorem dependencies. The original working copies of Mathlib and the public GitHub repository are unnecessary for the network-enabled route.
