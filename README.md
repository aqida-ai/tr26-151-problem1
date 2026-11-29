# The graph of triples and sphere orthogonality

Babar Ahmed Khan · 29 November 2026 · Research preprints

These notes address Problems 1 and 3 of Pavel Hrubeš and Siddharth Iyer's *Sparse polynomials and orthogonal representations of combinatorial graphs* ([ECCC TR26-151](https://eccc.weizmann.ac.il/report/2026/151/)).

| Manuscript | Result | Files |
|---|---|---|
| The leading constant for real orthogonal representations of the graph of triples | If triples meeting in one point receive orthogonal rank-$r$ subspaces in dimension $D$, then $26D\ge r(n-1)(n-2)$ for $n\ge 3$. Rank one gives the quadratic lower bound asked for in Problem 1. | [PDF](paper/TR26-151_Problem1_StarKernel.pdf) · [LaTeX](paper/TR26-151_Problem1_StarKernel.tex) |
| Orthogonalizing a prescribed inner product on the real sphere | For unrestricted real maps the optimal exponent satisfies $c_\delta=\Theta(\delta^2\log_2(1/\delta))$ as $\delta\downarrow0$. A polynomial map to unit vectors gives the upper bound. The lower bound uses Hrubeš and Iyer's sign-cube estimate. | [PDF](paper/TR26-151_Problem3_Sphere.pdf) · [LaTeX](paper/TR26-151_Problem3_Sphere.tex) |
| A quadratic lower bound for real orthogonal representations of the graph of triples | The original ten-page paper gives a transversal-cube proof, layer-rank refinements and seven exact certificates for $t=10,\ldots,16$. | [PDF](paper/PAPER_TR26_151_PROBLEM1.pdf) · [LaTeX](paper/PAPER_TR26_151_PROBLEM1.tex) · [One-page proof](paper/TR26-151_Problem_1_Proof_Note.pdf) |

## What Lean verifies

**Problem 1.** Lean proves the star-kernel bound for real and complex Hermitian subspaces, the explicit nine-point representation in eight dimensions, the ten-point projective bound $80/7$, and the existence and bounds $1/26\le c_f\le 1/7$ for the normalized complex projective-rank limit. The projective limit proof uses finite permutation averaging. The real vector limit that uses Keevash's design theorem is proved in the manuscript.

**Problem 3.** Lean verifies the unit-norm latitude lift, the nonpositive case, the Gegenbauer root and degree estimates, the degree-two harmonic construction, and the sign-cube embedding. The general finite-dimensional Lean statement assumes the normalized all-degree harmonic feature and its addition identity. The manuscript proves the full exponent estimate using classical spherical harmonics, Jacobi-matrix and entropy estimates, and the authors' cube bound.

The [Lean declaration index](lean/README.md) gives the individual statements and hypotheses. The [sphere verifier](verify_problem3.py) checks finite examples in exact rational arithmetic. The original [certificate verifier](certificates/verify_certificates.py) checks the seven small-$t$ certificates.

## Reproducing the checks

With Python 3.10 or newer, git and elan installed, run from the repository root:

```sh
python certificates/verify_certificates.py
python verify_problem3.py
cd lean
lake exe cache get
python check.py
lake build TheoremL_LayerRanks
bash check_axioms.sh
```

[GitHub Actions](https://github.com/aqida-ai/tr26-151-problem1/actions/workflows/lean_verify.yml) runs these checks on a fresh checkout. The manifest pins Mathlib and all its dependencies for Lean 4.30.0-rc2. Only dependency build products are fetched. The runner compiles all 15 release modules and checks 14 declarations against `propext`, `Classical.choice` and `Quot.sound`. It also builds the original independent layer-rank module, checks the original 27 declaration reports and runs a planted negative control. The [release manifest](MANIFEST.md) records the files' SHA-256 hashes. The original build record is in [lean/records](lean/records/).

<details>
<summary>Original graph-of-triples proof and Lean declarations</summary>

### Original cube bound

Give every 3-element subset of {1, ..., t} a non-zero real vector, and require two vectors to be
orthogonal whenever their subsets share exactly one element. How large must the dimension d of the
space be? The paper shows

    d  >=  floor(t/3)^2 / 5 .

This is a lower bound of the order (quadratic in t) asked for in Problem 1 of P. Hrubes and S. Iyer,
ECCC TR26-151 (2026). The same bound holds for complex vectors with the Hermitian inner product, and for
subspaces in place of vectors (projective representations).

### The Lean statement of `corollary_L_real`

Copied from `lean/TheoremL.lean`, lines 778 to 782 (the proof follows on the next lines of the file):

```lean
theorem corollary_L_real {t d : ℕ}
    (v : {A : Finset (Fin t) // A.card = 3} → EuclideanSpace ℝ (Fin d))
    (h_ne : ∀ A, v A ≠ 0)
    (h_orth : ∀ A B, (A.1 ∩ B.1).card = 1 → inner ℝ (v A) (v B) = 0) :
    (t / 3) ^ 2 ≤ 5 * d := by
```

Here `t / 3` is division of natural numbers (that is, floor(t/3)). The minimum dimension itself is not
defined in the Lean files; the theorem says that every valid family in dimension d satisfies the bound.

### Original Lean declarations

All in namespace `TheoremL`. Files: `lean/TheoremL.lean` (1065 lines) and
`lean/TheoremL_LayerRanks.lean` (1354 lines, whose first 1065 lines are `TheoremL.lean` byte for byte).
The statements in this table are machine-checked in Lean 4 (Lean 4.30.0-rc2, Mathlib tag v4.30.0-rc2),
using only the standard axioms listed above.

| declaration | file | statement, in words |
|---|---|---|
| `core_bound` | both | orthonormal r-frames on the points of [n]^3 in a real space E, orthogonal on points that agree in exactly one coordinate: `r * n ^ 2 ≤ 5 * finrank ℝ E` |
| `theorem_L_real` | both | unit vectors in ℝ^d on [n]^3, same orthogonality: `n ^ 2 ≤ 5 * d` |
| `theorem_L_real_nine` | both | the same with the weaker conclusion `n ^ 2 ≤ 9 * d` |
| `corollary_L_real` | both | non-zero vectors in ℝ^d on the 3-subsets of `Fin t`, orthogonal when two subsets share exactly one element: `(t / 3) ^ 2 ≤ 5 * d` |
| `corollary_L_real_nine` | both | the same with `9 * d` |
| `theorem_L_projective` | both | subspaces of dimension r of a real space on [n]^3: `r * n ^ 2 ≤ 5 * finrank ℝ E` |
| `theorem_L_complex_hermitian` | both | unit vectors in ℂ^d with the Hermitian product on [n]^3: `n ^ 2 ≤ 5 * d` |
| `theorem_L_projectors` | both | self-adjoint operators of rank r with vanishing products on adjacent points: `r * n ^ 2 ≤ 5 * D` |
| `theorem_L_projective_complex` | both | complex subspaces of dimension r on [n]^3: `r * n ^ 2 ≤ 5 * finrank ℂ E` |
| `hypotheses_satisfiable` | both | the hypotheses of `theorem_L_real` hold for some family, for every n (non-vacuity check) |
| `core_layer_ranks` | `TheoremL_LayerRanks.lean` | layer-rank form: `3 * (r * n ^ 3) ≤ 5 * ∑ i, ∑ a, finrank (layerSpan u i a)` |
| `theorem_L_real_layer_ranks` | `TheoremL_LayerRanks.lean` | layer-rank form for unit vectors in ℝ^d: `3 * n ^ 3 ≤ 5 * ∑ i, ∑ a, finrank (span of the vectors of layer (i, a))` |
| `theorem_L_real_layer_ranks_three` | `TheoremL_LayerRanks.lean` | the same with the weaker constant 3 |
| `corollary_L_complex_hermitian` | `TheoremL_LayerRanks.lean` | 3-subsets of `Fin t`, non-zero vectors in ℂ^d, Hermitian product: `(t / 3) ^ 2 ≤ 5 * d` |
| `corollary_L_projective_complex` | `TheoremL_LayerRanks.lean` | 3-subsets of `Fin t`, complex subspaces of dimension r: `r * (t / 3) ^ 2 ≤ 5 * finrank ℂ E` |
| `corollary_L_projective` | `TheoremL_LayerRanks.lean` | the real analogue of the previous line |
| `upper_bound_triples` | `TheoremL_LayerRanks.lean` | a valid family of non-zero vectors exists in `EuclideanSpace ℝ (Fin t × Fin t)` (dimension t^2) |

Together, `corollary_L_real` and `upper_bound_triples` give floor(t/3)^2 / 5 <= d <= t^2 for the least
dimension d of a real representation.

</details>

## Credits and licensing

The author developed the original manuscript with Claude and used additional AI assistance for the revisions and the two follow-up notes. The code is under the [MIT License](LICENSE). The paper texts and PDFs are under [CC BY 4.0](LICENSE-PAPER.md). The [citation metadata](CITATION.cff) describes the original Problem 1 paper.
