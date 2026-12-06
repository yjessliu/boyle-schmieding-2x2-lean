import BS2x2.Pairing

/-!
# The pairing evaluation, `S R = C^{2L+1}`, and the eigenvector lemma
-/

open Matrix Polynomial

namespace BS2x2

section
variable (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (L : ℕ) (t m n Y : ℤ)

local notation "ev" => Polynomial.aeval (R := ℤ) (Cm t m n Y)

variable (hdeg : ∀ i j, (P i j).natDegree ≤ L) (hL : 1 ≤ L)
  (hP01 : P 0 1 = 1 + Polynomial.C m * X) (hP11 : P 1 1 = 1 + Polynomial.C (yK m Y) * X)
  (hdet : (1 - (X : ℤ[X]) • P).det =
    1 - Polynomial.C t * X + Polynomial.C (dK t m n Y) * X ^ 2)
  {ω : ℝ} (hω : ω ^ 2 - t * ω + (dK t m n Y : ℝ) = 0)
  (hirr : ∀ a b : ℤ, (a : ℝ) + b * ω = 0 → b = 0)

include hirr in
theorem omega_add_ne : ω + m ≠ 0 := by
  intro h; have := hirr m 1 (by push_cast; linarith); simp at this

include hirr in
theorem omega_ne : ω ≠ 0 := by
  intro h; have := hirr 0 1 (by push_cast; rw [h]; ring); simp at this

include hirr in
theorem two_omega_ne : 2 * ω - t ≠ 0 := by
  intro h; have := hirr (-t) 2 (by push_cast; linarith); simp at this

include hdeg hL hP01 in
theorem a01_eq : aeval ω (Qp P L 0 1) = -(ω ^ (L - 1) * (ω + m)) := by
  rw [Q01_eq P L m hdeg hL hP01]; simp

include hdeg hL hP11 in
theorem a11_eq : aeval ω (Qp P L 1 1) = ω ^ (L - 1) * (ω ^ 2 - ω - (yK m Y : ℝ)) := by
  rw [Q11_eq P L m Y hdeg hL hP11]; simp

include hω in
theorem aeval_chi : aeval ω (chiP t (dK t m n Y)) = 0 := by
  simp [chiP]; linarith

theorem aeval_chi' : aeval ω (derivative (chiP t (dK t m n Y))) = 2 * ω - t := by
  simp only [chiP, derivative_add, derivative_sub, derivative_X_pow, derivative_mul,
    derivative_C, derivative_X, map_add, map_sub, map_mul, aeval_C, aeval_X, map_natCast]
  simp

include hdeg hdet hω in
theorem aeval_detQ : aeval ω (detQ P L) = 0 := by
  rw [detQ_eq' P L t m n Y hdeg hdet, map_mul, aeval_chi t m n Y hω, mul_zero]

include hdeg hdet hω in
theorem aeval_detQ' : aeval ω (derivative (detQ P L)) = ω ^ (2 * L) * (2 * ω - t) := by
  rw [detQ_eq' P L t m n Y hdeg hdet, derivative_mul, map_add, map_mul, map_mul,
    aeval_chi t m n Y hω, aeval_chi', mul_zero, zero_add]
  simp

theorem aeval_detQ_expand :
    aeval ω (derivative (detQ P L)) =
      aeval ω (derivative (Qp P L 0 0)) * aeval ω (Qp P L 1 1) +
        aeval ω (Qp P L 0 0) * aeval ω (derivative (Qp P L 1 1)) -
        aeval ω (derivative (Qp P L 0 1)) * aeval ω (Qp P L 1 0) -
        aeval ω (Qp P L 0 1) * aeval ω (derivative (Qp P L 1 0)) := by
  rw [detQ, derivative_sub, derivative_mul, derivative_mul]
  simp only [map_sub, map_add, map_mul]; ring

theorem aeval_detQ_val :
    aeval ω (detQ P L) = aeval ω (Qp P L 0 0) * aeval ω (Qp P L 1 1) -
      aeval ω (Qp P L 0 1) * aeval ω (Qp P L 1 0) := by
  rw [detQ]; simp only [map_sub, map_mul]

/-- `τ = (f·σ₀, f·σ₁)`. -/
def tau : Fin 2 → ℝ := fun i => pf m Y ω (sigma t n i)

include hω in
theorem tau0_eq : tau t m n Y (ω := ω) 0 = ω ^ 2 - ω - (yK m Y : ℝ) := by
  simp only [tau, pf, sigma, cons_val_zero, cons_val_one, head_cons, Int.cast_sub, Int.cast_one,
    yK, Int.cast_add, Int.cast_pow]
  simp only [dK, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_pow] at hω
  linear_combination (-1 : ℝ) * hω

theorem tau1_eq : tau t m n Y (ω := ω) 1 = ω + m := by
  simp [tau, pf, sigma]

include hdeg hL hP01 hP11 hdet hω hirr in
/-- The key evaluation: if `Q₀₀(ω) w₀ + Q₀₁(ω) w₁ = 0` then
`ω^{L-1} Σ_{ij} τ_i Q'_{ij}(ω) w_j = w₀ ω^{2L} (2ω - t)`. -/
theorem pair_main (w : Fin 2 → ℝ)
    (hw : aeval ω (Qp P L 0 0) * w 0 + aeval ω (Qp P L 0 1) * w 1 = 0) :
    ω ^ (L - 1) * ∑ i : Fin 2, ∑ j : Fin 2,
        tau t m n Y (ω := ω) i * aeval ω (derivative (Qp P L i j)) * w j =
      w 0 * (ω ^ (2 * L) * (2 * ω - t)) := by
  have ha01 := a01_eq P L m (ω := ω) hdeg hL hP01
  have ha11 := a11_eq P L m Y (ω := ω) hdeg hL hP11
  have hdet0 := aeval_detQ P L t m n Y hdeg hdet hω
  rw [aeval_detQ_val] at hdet0
  have hd' := aeval_detQ' P L t m n Y hdeg hdet hω
  rw [aeval_detQ_expand] at hd'
  rw [← hd']
  simp only [Fin.sum_univ_two, tau0_eq t m n Y hω, tau1_eq]
  set a00 := aeval ω (Qp P L 0 0)
  set a01 := aeval ω (Qp P L 0 1)
  set a10 := aeval ω (Qp P L 1 0)
  set a11 := aeval ω (Qp P L 1 1)
  set b00 := aeval ω (derivative (Qp P L 0 0))
  set b01 := aeval ω (derivative (Qp P L 0 1))
  set b10 := aeval ω (derivative (Qp P L 1 0))
  set b11 := aeval ω (derivative (Qp P L 1 1))
  have ht0 : ω ^ (L - 1) * (ω ^ 2 - ω - (yK m Y : ℝ)) = a11 := ha11.symm
  have ht1 : ω ^ (L - 1) * (ω + m) = -a01 := by rw [ha01]; ring
  have ha01ne : a01 ≠ 0 := by
    rw [ha01]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (omega_ne hirr))
      (omega_add_ne m hirr))
  apply mul_left_cancel₀ ha01ne
  have e : ω ^ (L - 1) * ((ω ^ 2 - ω - (yK m Y : ℝ)) * b00 * w 0 +
      (ω ^ 2 - ω - (yK m Y : ℝ)) * b01 * w 1 + ((ω + m) * b10 * w 0 + (ω + m) * b11 * w 1)) =
      a11 * (b00 * w 0 + b01 * w 1) - a01 * (b10 * w 0 + b11 * w 1) := by
    linear_combination (b00 * w 0 + b01 * w 1) * ht0 + (b10 * w 0 + b11 * w 1) * ht1
  rw [e]
  linear_combination (b01 * a11 - b11 * a01) * hw - b01 * w 0 * hdet0

end

end BS2x2
