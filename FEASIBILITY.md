# FEASIBILITY — Boyle–Schmieding 2×2 problem (entry `boyle-schmieding-2x2-primitive`)

Formalization started 2026-12-06. Lean `v4.37.0-rc1`, Mathlib as in `lake-manifest.json`
(copied from `ac0-inner-product-lean`), compiled Mathlib reused through the git-ignored symlink
`.lake/packages`.

## Verdict: feasible, by the EXPLICIT-CERTIFICATE route (no general theory, nothing assumed)

The entry's proof goes through two general results from the Boyle–Schmieding notes:
(BS1) SE-ℤ ⇔ isomorphism of the cokernel modules `cok(I − sA)` (credited to Boyle–Lind 2002 Lemma 8.4),
and (BS2) `cok(I − M) ≅ cok(I − sM^♯)` for polynomial matrices. Jessica asked that neither be
assumed. **We avoid both.** For the explicit family of Theorem 3 we write the shift-equivalence
matrices `R, S` down as explicit functions of the parameters and check the four SE equations
directly. Nothing is assumed: no `axiom`, no hypothesis standing for an outside theorem.

### The certificate (found and checked numerically before committing)

Notation: `C = Aᵀ = !![-m, n; Y, t+m]`, `χ(x) = x² − t x + d`. `B` = chain expansion of `sP(s)` with
chain length `L` (= `r+1`, or `r` in the boundary case `α = 0`); vertices `(i,h)`, `i ∈ {1,2}`, `0 ≤ h ≤ L`.
`p_ijh` = coefficient of `s^h` in `P_ij`.
Polynomials `T^{(0)}_ij = δ_ij`, `T^{(h+1)}_ij = x·T^{(h)}_ij − p_ijh`; `Q = T^{(L+1)}`
(`Q(x) = x^{L+1}(I − x⁻¹P(x⁻¹))`, so `det Q = x^{2L} χ(x)` by Theorem 3(2)).

* `R` (N×2): row `(i,h)` is `Σ_j ρ_j · T^{(h)}_ij(C)`, where
  `ρ_1 = (0,1)·C^L`, `ρ_2 = (0,1)·C·h(C) + (−m)^{L+1}(1,0)·C`, `h = Q_11 div (x+m)`
  (the remainder is `Q_11(−m) = n(−m)^{L+1}`, a consequence of `det Q = x^{2L}χ` at `x = −m`).
* `S` (2×N): column `(i,h)` is `C^{L−h} σ_i` with `σ_1 = (n−1, t−1)ᵀ`, `σ_2 = (0,1)ᵀ`.
* Then `B R = R C` and `S B = C S` (entrywise recursions + two 2×2 polynomial identities that use only
  `det Q = x^{2L}χ` and Cayley–Hamilton for `C`), and `S R = C^{2L+1}`.
* Final certificate: `R' = B^{2L} R`, `S' = S`, lag `ℓ = 4L+1`:
  `B R' = R' C`, `S' B = C S'`, `R' S' = B^{4L+1}`, `S' R' = C^{4L+1}`.

`scripts/check_cert_grid.py` / `scripts/run_grid.py` check these four equations **literally, with exact
integers**, together with `B^{3L+3} > 0`: 3166 certificates on t,m ≤ 3, n,Y ≤ 8, every window r ≤ 10
(0 failures); boundary cases κ = 0 and α = 0 (e.g. (t,m,n,Y) = (3,1,9,1), r = 1, 2) pass;
the run t,m ≤ 6, n,Y ≤ 12 is recorded in `scripts/run_grid_6_12.out`.

### Paper proofs for symbolic L of the two non-entrywise equations

1. **`S R = C^{2L+1}`.** `Z = SR − C^{2L+1}` commutes with `C`, so `n·Z = z₀ I + q C` (integers).
   Pair with the real eigenvectors of `C` for the root `λ = (t+√D)/2`: `f = (Y, λ+m)` (row), `e = (n, λ+m)ᵀ`.
   A telescoping sum gives `f S R e = Σ_ij τ_i Q'_ij(λ) P_j` (with `Σ_h x^{L−h} T^{(h)} = (T^{(L+1)})'`, an
   induction on `L`), where `τ = (λ²−λ−y, λ+m)`, `P = λ(−Q_12(λ), Q_11(λ))`. The exact polynomial identity
   `(Q22, −Q12)·Q'·(−Q12, Q11)ᵀ = −Q12·(det Q)' + Q12'·det Q` and `det Q = x^{2L}χ` give
   `f S R e = λ^{2L+1}(λ+m)(2λ−t) = λ^{2L+1} f e`. So `z₀ + qλ = 0`; `λ` is irrational (`D` not a square),
   so `Z = 0`.
2. **`R' S' = B^{4L+1}`**, i.e. `B^{2L}(RS − B^{2L+1}) = 0`. (a) `B^{2L} χ(B) = 0`: the rows of `B` satisfy
   `Σ_j e_(j,0) Q_ij(B) = 0`, every row is in the `ℤ[B]`-span of the two rome rows, and multiplying by
   `adj Q` gives `e_v · det Q(B) = 0` for every row (no characteristic polynomial of `B` needed).
   (b) If `χ(B) z = 0` and `S z = 0` then `z = 0`: `w = (B − μ)z` is a `λ`-eigenvector with `S w = 0`; an
   eigenvector is determined by its rome coordinates `w_rome`, which satisfy `Q(λ) w_rome = 0`, so
   `w_rome = π(−Q12(λ), Q11(λ))`, and the same pairing computation gives `f S w = π·λ^{2L}(λ+m)(2λ−t)·λ^{1−L}`,
   forcing `π = 0`; then the same for `μ`. Columns of `B^{2L}(RS − B^{2L+1})` satisfy both hypotheses.

### Other components

* **Integrality without Gauss's lemma.** `G_0 = n−1`, `G_1 = t−1−m(n−1)`, `G_{j+2} = G_{j+1} + y G_j`.
  Then `Y·G_{j+1} = y f_{j−1} − m f_j`, `κ = G_{r+2}`, `α = m G_{r+1}`, `γ = y G_{r+1}`, and
  `f_j = m G_{j+1} + G_{j+2}`. Window ⇔ `G_{r+1} ≥ 0 ∧ G_{r+2} ≥ 0`.
* **Window for all large r** (the one analytic step). With `θ = (1+√(1+4y))/2`:
  `E_j = G_{j+1} + (θ−1) G_j` satisfies `E_{j+1} = θ E_j`, and `E_0 = (t−1) + (n−1)(θ−1−m) > 0`
  (`θ > m+1`, `(t,n) ≠ (1,1)`); the other mode has ratio `|1−θ| < θ`, so `G_j > 0` for all large `j`.
  (Real numbers, `Filter.Tendsto` of a geometric sequence.)
* **Theorem 3(2)** (`det(I − sP) = 1 − ts + ds²`): induction on `r` for
  `(Σ_{j<r} f_j s^j)(1 − s − ys²) = f₀ + y(t−1)s − f_r s^r − y f_{r−1} s^{r+1}`, then three scalar identities.
  `det Q = x^{2L} χ` follows by `Polynomial.reflect`.
* **Primitivity** of the chain expansion: explicit walks through the rome vertex 2, which has a loop
  (`k = 3L+3`); uses `α > 0 ∨` (boundary) top coefficients positive. Transpose: `(Bᵀ)^k = (B^k)ᵀ`.
* **Reduction (Prop. 4) — only what is used.** Lemma: every `A` with `D > 0` non-square is similar over `ℤ`
  to a matrix with both off-diagonal entries `≥ 1`. Descent on `|b| + |c|`: normalise `c > 0` (conjugate by
  `diag(1,−1)`), if `b < 0` swap so that `c ≤ |b|`, shear by `!![1,k;0,1]` with `k` chosen so that
  `|a′ − e′| ≤ c`; then either `b′ > 0` or `4|b′|c = (a′−e′)² − D < c²`, so `|b′| < c ≤ |b|`.
  Then: `d > 0` ⇒ `ae = bc + d > 0`, `a + e = t > 0` ⇒ all entries positive. `d < 0`: if `a, e ≥ 0` the matrix
  is primitive (its square is positive); if `a < 0` it is the Theorem 3 shape with `m = −a`; if `e < 0`,
  swap coordinates. `n = 1` (including `(t,n) = (1,1)`) goes to the companion matrix `!![0, −d; 1, t]`.
  The entry's `√D` bounds on `n, m` are not needed and not formalized.
* **Hypotheses (Lemma 2, direction used).** From the literal conditions: a real positive root `λ` gives
  `D = (2λ−t)² ≥ 0`; `D` square or `0` would make `λ` rational; `μ = t − λ` is a root `≠ λ`, so it lies in
  `Λ.erase λ` and `|μ| < λ` gives `t > 0`.
* **Glue.** SIM-ℤ ⇒ SE-ℤ (lag 1), SE-ℤ transitive, transpose-invariant, invariant under reindexing
  `Fin 2 × Fin (L+1) ≃ Fin (2L+2)`.

## Exact formal statement (`BS2x2/Statement.lean`)

* `SEZ A B` — entry's convention verbatim: `∃ ℓ ≥ 1, R (κ×ι), S (ι×κ)`, `B R = R A`, `S B = A S`,
  `R S = B^ℓ`, `S R = A^ℓ` (any finite index types). (The task's wording `AR = RB, …` is the same relation
  with the names of `A, B` exchanged.)
* `IsPrimitive M` — `M ≥ 0` entrywise and `∃ k ≥ 1, M^k > 0` entrywise.
* Spectral Conjecture conditions, literally on the multiset `Λ` of nonzero complex eigenvalues
  (roots of the characteristic polynomial in `ℂ`): Perron (`∃ l ∈ Λ` real, `> 0`, `> ‖z‖` for all
  `z ∈ Λ.erase l`), integrality of `∏(x − λ_i)`, and nonnegativity of all net traces
  `Σ_{e∣n} μ(n/e) tr(Λ^e)` (Möbius function from Mathlib). "Irrational eigenvalues": no eigenvalue is rational.
* **`main`**: `HasIrrationalEigenvalues A → SpectralConjectureConditions (nonzeroSpectrum A) →
  ∃ N > 0, ∃ B : Matrix (Fin N) (Fin N) ℤ, IsPrimitive B ∧ SEZ A B`.
* Also stated: `hypotheses_reduce` (Lemma 2, used direction), `main_of_trace_disc` (only `t ≥ 1`,
  `D > 0` non-square — stronger), `main_detpos` (similar to a positive matrix), `reduction_detneg`,
  and Theorem 3: `thmK_integral_nonneg` (1), `thmK_det` (2), `thmK_window_eventually`,
  `thmK_primitive_SE` (3)+(4).

## Deviations from the entry (must be read with the statement)

1. **Theorem 3 (3)–(4) are formalized for the one-chain-per-row expansion** `chainExpansion P`
   (the entry's Example 5 calls it "a smaller graph with the same rome paths"), **not** for the entry's
   literal `P^♯` (one separate path per monomial, counted with multiplicity). The main theorem only needs
   *some* primitive matrix, so it is unaffected.
2. The entry's Lemma 2 is an "iff"; only the direction used (conditions ⇒ `t ≥ 1`, `D > 0` non-square)
   is formalized. The net-trace and integrality hypotheses are carried in `main` but not used.
3. Proposition 4's `√D` bounds are not formalized (not needed).
4. Lemma 6 (cokernel identification), (BS1), (BS2) are **not** formalized — they are not needed:
   the explicit certificate replaces them.
5. The Corollary (all 2×2 integer matrices) is **out of scope**: its integer-eigenvalue half is
   Boyle–Handelman 1993 Thm 3.3, a different theorem. Not stated.

## Risk / size estimate

~2000–3000 lines. Largest pieces: the pairing computation with derivatives (`Polynomial.derivative`,
evaluation at a real root), the row-relation proof of `B^{2L}χ(B) = 0`, the descent, and primitivity walks.
No piece needs theory absent from Mathlib.
