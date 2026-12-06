import BS2x2.KSeq

/-!
# Theorem 3 (2): `det(I - sP(s)) = 1 - t s + d s²`, and the coefficients of `P`
-/

open Matrix Polynomial

namespace BS2x2

section
variable (t m n Y : ℤ)

/-- The partial sum `F_r = Σ_{j<r} f_j s^j`. -/
noncomputable def Fsum (r : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range r, Polynomial.C (fK t m n Y j) * X ^ j

/-- `F_{k+1} (1 - s - y s²) = f₀ + y(t-1) s - f_{k+1} s^{k+1} - y f_k s^{k+2}`. -/
theorem Fsum_mul (k : ℕ) :
    Fsum t m n Y (k + 1) * (1 - X - Polynomial.C (yK m Y) * X ^ 2) =
      Polynomial.C (fK t m n Y 0) + Polynomial.C (yK m Y * (t - 1)) * X
        - Polynomial.C (fK t m n Y (k + 1)) * X ^ (k + 1)
        - Polynomial.C (yK m Y * fK t m n Y k) * X ^ (k + 2) := by
  induction k with
  | zero =>
    simp only [Fsum, Finset.sum_range_one, pow_zero, mul_one, zero_add]
    have h1 : fK t m n Y 1 = fK t m n Y 0 + yK m Y * (t - 1) := rfl
    rw [h1]; simp only [map_add, map_mul]; ring
  | succ k ih =>
    rw [Fsum, Finset.sum_range_succ, ← Fsum, add_mul, ih]
    have h : fK t m n Y (k + 2) = fK t m n Y (k + 1) + yK m Y * fK t m n Y k := rfl
    rw [h]; simp only [map_add, map_mul]; ring

theorem thmK_det_proof (hm : 1 ≤ m) (hY : 1 ≤ Y) (r : ℕ) (hr : 1 ≤ r) :
    (1 - (X : ℤ[X]) • PK t m n Y r).det =
      1 - Polynomial.C t * X + Polynomial.C (dK t m n Y) * X ^ 2 := by
  have hY0 : Y ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hF := Fsum_mul t m n Y k
  have hal := alphaZ_eq t m n Y hY0 (k + 1) hr
  have hka := kappaZ_eq t m n Y hY0 (k + 1) hr
  have hga := gammaZ_eq t m n Y hY0 hm0 (k + 1) hr
  have hYg := Y_gs t m n Y (k + 1) hr
  simp only [show k + 1 - 1 = k by omega] at hYg
  have hfa : fK t m n Y (k + 1) = alphaZ t m n Y (k + 1) + kappaZ t m n Y (k + 1) := by
    rw [alphaZ]; ring
  -- scalar identities
  have e1 : (t - 1) - yK m Y - fK t m n Y 0 = dK t m n Y := by
    simp only [fK, yK, dK]; ring
  have e2 : yK m Y * fK t m n Y k + alphaZ t m n Y (k + 1) - gammaZ t m n Y (k + 1)
      - m * kappaZ t m n Y (k + 1) = 0 := by
    rw [hal, hga, hka]
    have h2 : gs t m n Y (k + 1 + 2) = fK t m n Y (k + 1) - m * gs t m n Y (k + 1 + 1) := by
      rw [← hka, hfa, hal]; ring
    rw [h2]; simp only [yK] at hYg ⊢; linear_combination (-1 : ℤ) * hYg
  have e3 : yK m Y * alphaZ t m n Y (k + 1) - m * gammaZ t m n Y (k + 1) = 0 := by
    rw [hal, hga]; ring
  have c1 := congrArg Polynomial.C e1
  have c2 := congrArg Polynomial.C e2
  have c3 := congrArg Polynomial.C e3
  have c4 := congrArg Polynomial.C hfa
  rw [Matrix.det_fin_two]
  simp only [PK, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
  simp only [Fin.isValue, ite_true, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [show (∑ j ∈ Finset.range (k + 1), Polynomial.C (fK t m n Y j) * X ^ j) =
    Fsum t m n Y (k + 1) from rfl]
  simp only [map_add, map_sub, map_mul, map_zero, map_one] at c1 c2 c3 c4 hF ⊢
  linear_combination (-X ^ 2) * hF + X ^ 2 * c1 + X ^ (k + 3) * c4 + X ^ (k + 4) * c2
    + X ^ (k + 5) * c3
end

end BS2x2
