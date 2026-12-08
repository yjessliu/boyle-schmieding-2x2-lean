# Boyle–Schmieding 2×2 problem, formalized in Lean 4

> **Status.** Proved by Claude (Anthropic) agents in a human-designed research program. The mathematics, the Lean code and this README
> were produced by Claude agents in an automated research program. No human expert has checked the mathematics. The Lean
> statement was reviewed against Boyle–Schmieding's paper by an independent AI reviewer (verdict: faithful), and the Lean
> kernel checks the proof. Nothing is assumed.
> Write-up: aiXiv:2612.02322, https://aixiv.online/abs/2612.02322

**Status (2026-12-06): every theorem in `BS2x2/Statement.lean` is proved.** The only `sorry`s
are the placeholders in `Statement.lean` itself. `Check.lean` checks that each proof has exactly
the type of the frozen statement. Lean confirms that the proofs use only the three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`; see `Axioms.lean`).

## What is proved

The main theorem (`main`): let `A` be a 2×2 integer matrix with no rational eigenvalue, and
suppose its nonzero spectrum satisfies the conditions of the Spectral Conjecture (Perron,
integrality, nonnegative net traces). Then `A` is shift equivalent over ℤ to a primitive
integer matrix `B` of some size `N`.

Also proved (all statements are in `Statement.lean`):

* `hypotheses_reduce`: irrational eigenvalues plus the Perron condition give `tr A ≥ 1`, and
  the discriminant `D = (tr A)² − 4 det A` is positive and not a square.
* `main_of_trace_disc`: the conclusion already follows from `tr A ≥ 1` and `D > 0` non-square.
  This is a stronger statement, because the net-trace and integrality conditions are never used.
* `main_detpos` and `reduction_detneg`: reduction to normal forms by similarity over ℤ.
* Theorem 3 of the entry: `thmK_integral_nonneg` (κ, α, γ are integers and `P` has nonnegative
  coefficients), `thmK_det` (`det(I − sP) = 1 − ts + ds²`), `thmK_window_eventually` (the window
  holds for all large `r`), and `thmK_primitive_SE` (the expanded matrix is primitive and SE-ℤ
  to `Aᵀ`; its transpose is primitive and SE-ℤ to `A`).

## Nothing is assumed

There is no `axiom` and no hypothesis that stands for an outside theorem. The two general
results the entry relies on, the cokernel criterion for SE-ℤ and the cokernel identification for
polynomial matrices, are **not** used. Instead the shift-equivalence matrices `R` and `S` are
written down explicitly as functions of the parameters, and the four equations
`BR = RC`, `SB = CS`, `RS = B^ℓ`, `SR = C^ℓ` are proved directly. The two hard equations are
proved by pairing with the real eigenvectors of `C`, using the fact that `√D` is irrational.
`FEASIBILITY.md` describes this route.

## Differences from the entry (also listed in FEASIBILITY.md)

1. Theorem 3 (3)–(4) is proved for the "one chain per row" expansion of `sP(s)` (the smaller
   graph the entry mentions in Example 7), not for the entry's literal `P^♯`. The main theorem
   only needs *some* primitive matrix, so this does not affect it.
2. Only the direction of Lemma 4 that the proof uses is formalized.
3. Proposition 5's `√D` size bounds are not formalized; the proof does not need them.
4. The Corollary about all 2×2 integer matrices is not in scope. Its integer-eigenvalue half
   is a different theorem (Boyle–Handelman 1993).

## Files

| File | Contents |
|---|---|
| `Statement.lean` | Frozen definitions and statements. An independent check judged them faithful to the entry. |
| `Glue.lean` | Basic facts about SE-ℤ, similarity, transpose and reindexing |
| `Hypotheses.lean` | Lemma 4 (the direction used) |
| `Reduction.lean` | Proposition 5: descent to a matrix with positive off-diagonal entries |
| `KSeq.lean` | The sequences `f`, `G`; integrality; the window; eventual positivity |
| `ThmKDet.lean` | Theorem 3 (2), the determinant |
| `ChainAlg/ChainMat/ChainSum.lean` | Polynomial bookkeeping for the chain expansion |
| `Cert/Intertwine.lean` | The explicit certificate `R`, `S`, and `BR = RC`, `SB = CS` |
| `Pairing/Pairing2/Eigen/SR.lean` | The eigenvector pairing argument, `SR = C^{2L+1}` |
| `ChainSE.lean` | The full shift equivalence (lag `4L+1`, where `L` is the chain length of the expansion, a bound on the degrees of the entries of `P`; in `chainExpansion`, `L = polyDeg P`) |
| `Prim.lean` | Primitivity, via explicit walks through a vertex that has a loop |
| `Final.lean` | Coefficients of `P`, chain length, assembly of all theorems |
| `Check.lean`, `Axioms.lean` | Type check against the frozen statements; axiom report |

`scripts/` holds the exact-integer checks of the certificate (3166 cases, 0 failures). The
Lean proof does not depend on them.

## How to build

```
lake exe cache get   # download the compiled Mathlib
lake build
```

The build prints `declaration uses 'sorry'` only for the placeholders in `Statement.lean`. It
prints the axiom lists from `Axioms.lean`, and should end with `Build completed successfully`.
Toolchain: `leanprover/lean4:v4.37.0-rc1`, with the Mathlib version pinned in
`lake-manifest.json`.

## The paper

The accompanying AI-generated note is in `paper/boyle-schmieding-2x2-primitive.pdf`; it is the version posted as aiXiv:2612.02322 v1 (https://aixiv.online/abs/2612.02322).

## Author

Jessica Liu, CUNY Graduate Center.
