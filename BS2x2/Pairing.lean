import BS2x2.Intertwine

/-!
# Pairing with the real eigenvectors of `C`

`ω` is a real root of `χ(x) = x² - tx + d` that is "irrational" (`a + bω = 0` with integers
`a, b` forces `b = 0`).  The row eigenvector is `f = (Y, ω+m)`, the column eigenvector is
`e = (n, ω+m)ᵀ`.
-/

open Matrix Polynomial

namespace BS2x2

section
variable (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (L : ℕ) (t m n Y : ℤ)

local notation "ev" => Polynomial.aeval (R := ℤ) (Cm t m n Y)

variable (ω : ℝ)

/-- `pe v = v · e` for an integer row vector `v`. -/
def pe (v : Fin 2 → ℤ) : ℝ := (v 0 : ℝ) * n + (v 1 : ℝ) * (ω + m)

/-- `pf u = f · u` for an integer column vector `u`. -/
def pf (u : Fin 2 → ℤ) : ℝ := (Y : ℝ) * (u 0 : ℝ) + (ω + m) * (u 1 : ℝ)

variable {ω} (hω : ω ^ 2 - t * ω + (dK t m n Y : ℝ) = 0)

include hω in
theorem pe_vecMul_C (v : Fin 2 → ℤ) : pe m n ω (v ᵥ* Cm t m n Y) = ω * pe m n ω v := by
  simp only [pe, Cm, Matrix.vecMul, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, head_cons, Int.cast_add,
    Int.cast_mul, Int.cast_neg]
  simp only [dK, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_pow] at hω
  linear_combination (-(v 1 : ℝ)) * hω

include hω in
theorem pf_C_mulVec (u : Fin 2 → ℤ) : pf m Y ω (Cm t m n Y *ᵥ u) = ω * pf m Y ω u := by
  simp only [pf, Cm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, head_cons, Int.cast_add,
    Int.cast_mul, Int.cast_neg]
  simp only [dK, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_pow] at hω
  linear_combination (-(u 1 : ℝ)) * hω

theorem pe_add (v w : Fin 2 → ℤ) : pe m n ω (v + w) = pe m n ω v + pe m n ω w := by
  simp only [pe, Pi.add_apply, Int.cast_add]; ring

theorem pe_smul (c : ℤ) (v : Fin 2 → ℤ) : pe m n ω (c • v) = c * pe m n ω v := by
  simp only [pe, Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring

theorem pf_smul (c : ℤ) (u : Fin 2 → ℤ) : pf m Y ω (c • u) = c * pf m Y ω u := by
  simp only [pf, Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring

include hω in
theorem pe_vecMul_ev (v : Fin 2 → ℤ) (p : ℤ[X]) :
    pe m n ω (v ᵥ* ev p) = aeval ω p * pe m n ω v := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_one, pe_smul,
      aeval_C]; simp
  | add p q hp hq => rw [map_add, Matrix.vecMul_add, pe_add, hp, hq, map_add]; ring
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← Matrix.vecMul_vecMul,
      pe_vecMul_C t m n Y hω, ih]
    simp only [map_mul, map_pow, aeval_X]; ring

include hω in
theorem pf_pow_mulVec (k : ℕ) (u : Fin 2 → ℤ) :
    pf m Y ω (Cm t m n Y ^ k *ᵥ u) = ω ^ k * pf m Y ω u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, pf_C_mulVec t m n Y hω, ih]; ring

include hω in
/-- `f · e = (ω+m)(2ω - t)`. -/
theorem fe_eq : (Y : ℝ) * n + (ω + m) * (ω + m) = (ω + m) * (2 * ω - t) := by
  simp only [dK, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_pow] at hω
  linear_combination (-1 : ℝ) * hω

/-! ### The derivative pairing identity -/

theorem aeval_sum_Tp (i j : Fin 2) :
    ∑ h ∈ Finset.range (L + 1), ω ^ (L - h) * aeval ω (Tp P i j h) =
      aeval ω (derivative (Qp P L i j)) := by
  rw [Qp, ← sum_Tp_eq_derivative, map_sum]
  simp [map_mul, map_pow, aeval_X]

/-- The pairing sum `Σ_i Σ_h ω^{L-h} τ_i Σ_j T_{ij h}(ω) w_j` equals `Σ_{ij} τ_i Q'_{ij}(ω) w_j`. -/
theorem pairing_sum (τ w : Fin 2 → ℝ) :
    ∑ i : Fin 2, ∑ h ∈ Finset.range (L + 1),
        ω ^ (L - h) * τ i * ∑ j : Fin 2, aeval ω (Tp P i j h) * w j =
      ∑ i : Fin 2, ∑ j : Fin 2, τ i * aeval ω (derivative (Qp P L i j)) * w j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← aeval_sum_Tp P L i, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring

end

end BS2x2
