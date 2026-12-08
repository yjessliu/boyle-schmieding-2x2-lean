import Mathlib

/-!
# Statement: 2×2 integer matrices satisfying the Spectral Conjecture conditions are SE-ℤ to primitive

Formal statements for the accompanying write-up, aiXiv:2612.02322, on
Boyle–Schmieding's "embarrassing open problem".  Everything here is stated with `sorry`;
the proofs live in other files and are checked against these exact statements in `Check.lean`.

No assumptions: there is no `axiom` and no hypothesis standing for an external theorem.
-/

open Matrix Polynomial

namespace BS2x2

/-! ## Basic notions (entry, Section 2) -/

/-- **Shift equivalence over ℤ** (entry, Section 2, verbatim convention):
`A` (index type `ι`) and `B` (index type `κ`) are SE-ℤ if there are integer matrices
`R` (`κ × ι`), `S` (`ι × κ`) and a lag `ℓ ≥ 1` with
`B R = R A`, `S B = A S`, `R S = B^ℓ`, `S R = A^ℓ`. -/
def SEZ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) : Prop :=
  ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ (R : Matrix κ ι ℤ) (S : Matrix ι κ ℤ),
    B * R = R * A ∧ S * B = A * S ∧ R * S = B ^ ℓ ∧ S * R = A ^ ℓ

/-- **Primitive**: entrywise nonnegative, and some power `M^k` with `k ≥ 1` is entrywise positive. -/
def IsPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∃ k : ℕ, 1 ≤ k ∧ ∀ i j, 0 < (M ^ k) i j

/-- **Similar over ℤ**: `B = P⁻¹ A P` with `P ∈ GL(ℤ)`; here `Q` plays the role of `P⁻¹`. -/
def SimZ {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℤ) : Prop :=
  ∃ P Q : Matrix ι ι ℤ, P * Q = 1 ∧ B = Q * A * P

/-! ## Spectral data and the conditions of the Spectral Conjecture (entry, Section 2) -/

/-- The complex eigenvalues of an integer matrix, with multiplicity
(roots of the characteristic polynomial in `ℂ`). -/
noncomputable def eigenvaluesC {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    Multiset ℂ :=
  (A.charpoly.map (Int.castRingHom ℂ)).roots

/-- The nonzero spectrum `Λ` (nonzero eigenvalues with multiplicity). -/
noncomputable def nonzeroSpectrum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    Multiset ℂ :=
  (eigenvaluesC A).filter (· ≠ 0)

/-- "Irrational eigenvalues": no eigenvalue of `A` is a rational number. -/
def HasIrrationalEigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) : Prop :=
  ∀ z ∈ eigenvaluesC A, ∀ q : ℚ, z ≠ (q : ℂ)

/-- Condition (1), Perron: some `λᵢ` is real, positive, and `λᵢ > |λⱼ|` for all `j ≠ i`
(indices, i.e. all other entries of the multiset, counted with multiplicity). -/
def PerronCondition (Λ : Multiset ℂ) : Prop :=
  ∃ l ∈ Λ, l.im = 0 ∧ 0 < l.re ∧ ∀ z ∈ Λ.erase l, ‖z‖ < l.re

/-- Condition (2): `∏ (x - λᵢ)` has integer coefficients. -/
def IntegralityCondition (Λ : Multiset ℂ) : Prop :=
  ∃ p : ℤ[X], p.map (Int.castRingHom ℂ) = (Λ.map fun z => X - Polynomial.C z).prod

/-- The net trace `trₙ(Λ) = ∑_{e ∣ n} μ(n/e) tr(Λ^e)`, `tr(Λ^e) = ∑ λᵢ^e`. -/
noncomputable def netTrace (Λ : Multiset ℂ) (n : ℕ) : ℂ :=
  ∑ e ∈ n.divisors, ((ArithmeticFunction.moebius (n / e) : ℤ) : ℂ) * (Λ.map (· ^ e)).sum

/-- Condition (3): every net trace `trₙ(Λ)`, `n ≥ 1`, is a nonnegative real number. -/
def NetTraceCondition (Λ : Multiset ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (netTrace Λ n).im = 0 ∧ 0 ≤ (netTrace Λ n).re

/-- The conditions of the Spectral Conjecture (for the ring `ℤ`) on a nonzero spectrum `Λ`. -/
def SpectralConjectureConditions (Λ : Multiset ℂ) : Prop :=
  PerronCondition Λ ∧ IntegralityCondition Λ ∧ NetTraceCondition Λ

/-! ## The main theorem (entry, Theorem 1) -/

/-- **Main theorem** (the Boyle–Schmieding problem, entry Theorem 1, first sentence):
a `2×2` integer matrix with irrational eigenvalues satisfying the conditions of the
Spectral Conjecture is shift equivalent over `ℤ` to a primitive matrix. -/
theorem main (A : Matrix (Fin 2) (Fin 2) ℤ) (hirr : HasIrrationalEigenvalues A)
    (hspec : SpectralConjectureConditions (nonzeroSpectrum A)) :
    ∃ N : ℕ, 0 < N ∧ ∃ B : Matrix (Fin N) (Fin N) ℤ, IsPrimitive B ∧ SEZ A B := by
  sorry

/-- Entry Lemma 4 (the direction used): irrational eigenvalues + the Perron condition give
`tr A ≥ 1`, and the discriminant `D = (tr A)² - 4 det A` is positive and not a square. -/
theorem hypotheses_reduce (A : Matrix (Fin 2) (Fin 2) ℤ) (hirr : HasIrrationalEigenvalues A)
    (hP : PerronCondition (nonzeroSpectrum A)) :
    1 ≤ A.trace ∧ 0 < A.trace ^ 2 - 4 * A.det ∧ ¬ IsSquare (A.trace ^ 2 - 4 * A.det) := by
  sorry

/-- Main theorem in terms of trace and discriminant only (stronger: no net-trace hypothesis). -/
theorem main_of_trace_disc (A : Matrix (Fin 2) (Fin 2) ℤ) (ht : 1 ≤ A.trace)
    (hD : 0 < A.trace ^ 2 - 4 * A.det) (hsq : ¬ IsSquare (A.trace ^ 2 - 4 * A.det)) :
    ∃ N : ℕ, 0 < N ∧ ∃ B : Matrix (Fin N) (Fin N) ℤ, IsPrimitive B ∧ SEZ A B := by
  sorry

/-- Entry Theorem 1, case `det A > 0` (and Proposition 5(1)): `A` is similar over `ℤ`
to a `2×2` matrix with all entries positive. -/
theorem main_detpos (A : Matrix (Fin 2) (Fin 2) ℤ) (ht : 1 ≤ A.trace)
    (hD : 0 < A.trace ^ 2 - 4 * A.det) (hsq : ¬ IsSquare (A.trace ^ 2 - 4 * A.det))
    (hd : 0 < A.det) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, SimZ A A' ∧ ∀ i j, 0 < A' i j := by
  sorry

/-- Entry Proposition 5, case `det A < 0` (without the `√D` size bounds, which are not used):
`A` is similar over `ℤ` either to a primitive `2×2` matrix, or to a matrix
`!![-m, Y; n, t+m]` with `m, n, Y ≥ 1` and `(t, n) ≠ (1, 1)` (the input of Theorem 3). -/
theorem reduction_detneg (A : Matrix (Fin 2) (Fin 2) ℤ) (ht : 1 ≤ A.trace)
    (hD : 0 < A.trace ^ 2 - 4 * A.det) (hsq : ¬ IsSquare (A.trace ^ 2 - 4 * A.det))
    (hd : A.det < 0) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, SimZ A A' ∧
      (IsPrimitive A' ∨
        ∃ m n Y : ℤ, 1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ Y ∧ (A.trace, n) ≠ (1, 1) ∧
          A' = !![-m, Y; n, A.trace + m]) := by
  sorry

/-! ## Theorem 3 ("Theorem K"): the explicit polynomial matrix -/

section TheoremK

variable (t m n Y : ℤ)

/-- `y = m² + m + Y`. -/
def yK : ℤ := m ^ 2 + m + Y

/-- `d = -(nY + m² + tm)`. -/
def dK : ℤ := -(n * Y + m ^ 2 + t * m)

/-- The matrix `A = !![-m, Y; n, t+m]` of Theorem 3 (trace `t`, determinant `d`). -/
def AK : Matrix (Fin 2) (Fin 2) ℤ := !![-m, Y; n, t + m]

/-- `f₀ = (n-1)Y + (t-1)(m+1)`, `f₁ = f₀ + y(t-1)`, `fⱼ = fⱼ₋₁ + y fⱼ₋₂`. -/
def fK : ℕ → ℤ
  | 0 => (n - 1) * Y + (t - 1) * (m + 1)
  | 1 => ((n - 1) * Y + (t - 1) * (m + 1)) + yK m Y * (t - 1)
  | j + 2 => fK (j + 1) + yK m Y * fK j

/-- `κ = ((y-m) f_r - m y f_{r-1}) / Y`, as a rational number (entry definition). -/
def kappaQ (r : ℕ) : ℚ :=
  (((yK m Y - m) * fK t m n Y r - m * yK m Y * fK t m n Y (r - 1) : ℤ) : ℚ) / (Y : ℚ)

/-- `α = f_r - κ` (rational). -/
def alphaQ (r : ℕ) : ℚ := (fK t m n Y r : ℚ) - kappaQ t m n Y r

/-- `γ = y α / m` (rational). -/
def gammaQ (r : ℕ) : ℚ := (yK m Y : ℚ) * alphaQ t m n Y r / (m : ℚ)

/-- Integer versions (integer division; Theorem 3(1) says they agree with the rational ones). -/
def kappaZ (r : ℕ) : ℤ :=
  ((yK m Y - m) * fK t m n Y r - m * yK m Y * fK t m n Y (r - 1)) / Y

def alphaZ (r : ℕ) : ℤ := fK t m n Y r - kappaZ t m n Y r

def gammaZ (r : ℕ) : ℤ := yK m Y * alphaZ t m n Y r / m

/-- The window condition `my/(y-m) ≤ f_r/f_{r-1} ≤ y/m` (with `r ≥ 1`). -/
def window (r : ℕ) : Prop :=
  1 ≤ r ∧
    ((m : ℚ) * yK m Y / ((yK m Y : ℚ) - m) ≤ (fK t m n Y r : ℚ) / (fK t m n Y (r - 1) : ℚ)) ∧
    ((fK t m n Y r : ℚ) / (fK t m n Y (r - 1) : ℚ) ≤ (yK m Y : ℚ) / (m : ℚ))

/-- The polynomial matrix `P(s) = !![a(s), 1+ms; c(s), 1+ys]` with
`a = (t-1) + s (f₀ + f₁ s + ⋯ + f_{r-1} s^{r-1} + α s^r)` and `c = κ s^r + γ s^{r+1}`. -/
noncomputable def PK (r : ℕ) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![Polynomial.C (t - 1) + X * (∑ j ∈ Finset.range r, Polynomial.C (fK t m n Y j) * X ^ j
        + Polynomial.C (alphaZ t m n Y r) * X ^ r),
      1 + Polynomial.C m * X;
     Polynomial.C (kappaZ t m n Y r) * X ^ r + Polynomial.C (gammaZ t m n Y r) * X ^ (r + 1),
      1 + Polynomial.C (yK m Y) * X]

end TheoremK

/-! ### Expansion of a polynomial matrix into a nonnegative integer matrix

For `P` a `2×2` matrix over `ℤ[s]` of degree `≤ L`, the graph of `M = sP(s)` is expanded with
one chain of new vertices per row: vertex `(i, 0)` is the rome vertex `i`, vertices
`(i, 1), …, (i, L)` form a chain, with one edge `(i,h) → (i,h+1)` and, for every `j`,
`coeff_h(P i j)` edges `(i,h) → (j,0)`.  So the monomials `s^{h+1}` of `M i j` become paths of
length `h+1` from rome `i` to rome `j` (sharing the chain of row `i`).
This is the "smaller graph with the same rome paths (one chain of new vertices per row)"
of the entry's Example 7, used here in place of the entry's `P^♯ = (sP)^♯`. -/

/-- The chain expansion with chain length `L`. -/
def chainMatrix (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (L : ℕ) :
    Matrix (Fin 2 × Fin (L + 1)) (Fin 2 × Fin (L + 1)) ℤ :=
  fun v w =>
    (if w.1 = v.1 ∧ (w.2 : ℕ) = (v.2 : ℕ) + 1 then 1 else 0) +
      (if (w.2 : ℕ) = 0 then (P v.1 w.1).coeff v.2 else 0)

/-- The degree of a `2×2` polynomial matrix (maximum of the entries' degrees). -/
noncomputable def polyDeg (P : Matrix (Fin 2) (Fin 2) ℤ[X]) : ℕ :=
  Finset.univ.sup fun ij : Fin 2 × Fin 2 => (P ij.1 ij.2).natDegree

/-- The chain expansion of `sP(s)` with chain length `polyDeg P`. -/
noncomputable def chainExpansion (P : Matrix (Fin 2) (Fin 2) ℤ[X]) :
    Matrix (Fin 2 × Fin (polyDeg P + 1)) (Fin 2 × Fin (polyDeg P + 1)) ℤ :=
  chainMatrix P (polyDeg P)

section TheoremKStatements

variable {t m n Y : ℤ}

/-- Theorem 3 (1): for every `r` in the window, `κ, α, γ` are integers (equal to the
integer-division versions) and all coefficients of `P` are nonnegative. -/
theorem thmK_integral_nonneg (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (htn : (t, n) ≠ (1, 1)) (r : ℕ) (hr : window t m n Y r) :
    kappaQ t m n Y r = (kappaZ t m n Y r : ℚ) ∧ alphaQ t m n Y r = (alphaZ t m n Y r : ℚ) ∧
      gammaQ t m n Y r = (gammaZ t m n Y r : ℚ) ∧
      ∀ i j k, 0 ≤ (PK t m n Y r i j).coeff k := by
  sorry

/-- Theorem 3 (2): `det(I - sP(s)) = 1 - t s + d s²` (for every `r ≥ 1`). -/
theorem thmK_det (hm : 1 ≤ m) (hY : 1 ≤ Y) (r : ℕ) (hr : 1 ≤ r) :
    (1 - (X : ℤ[X]) • PK t m n Y r).det =
      1 - Polynomial.C t * X + Polynomial.C (dK t m n Y) * X ^ 2 := by
  sorry

/-- Theorem 3, "for every sufficiently large `r`": the window holds for all large `r`. -/
theorem thmK_window_eventually (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (htn : (t, n) ≠ (1, 1)) :
    ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → window t m n Y r := by
  sorry

/-- Theorem 3 (3) and (4), for the chain expansion `B` of `sP(s)`:
`B` is primitive, `B` is SE-ℤ to `Aᵀ`, and `Bᵀ` is a primitive matrix SE-ℤ to `A`. -/
theorem thmK_primitive_SE (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (htn : (t, n) ≠ (1, 1)) (hsq : ¬ IsSquare (t ^ 2 - 4 * dK t m n Y))
    (r : ℕ) (hr : window t m n Y r) :
    IsPrimitive (chainExpansion (PK t m n Y r)) ∧
      SEZ (AK t m n Y)ᵀ (chainExpansion (PK t m n Y r)) ∧
      IsPrimitive (chainExpansion (PK t m n Y r))ᵀ ∧
      SEZ (AK t m n Y) (chainExpansion (PK t m n Y r))ᵀ := by
  sorry

end TheoremKStatements

end BS2x2
