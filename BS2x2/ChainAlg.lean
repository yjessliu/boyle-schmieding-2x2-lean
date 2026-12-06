import BS2x2.Statement

/-!
# The chain expansion: polynomial bookkeeping

For a `2×2` polynomial matrix `P` of degree `≤ L` we define the polynomials
`T i j 0 = δᵢⱼ`, `T i j (h+1) = X * T i j h - coeff_h (P i j)` and `Q = T (L+1)`
(`Q(x) = x^{L+1} (I - x⁻¹ P(x⁻¹))`), and prove:
* `det Q = reflect (2L+2) det(I - X P)`;
* `Σ_{h ≤ k} X^{k-h} T h = (T (k+1))'`.
-/

open Matrix Polynomial

namespace BS2x2

variable (P : Matrix (Fin 2) (Fin 2) ℤ[X])

/-- The polynomials `T i j h`. -/
noncomputable def Tp (i j : Fin 2) : ℕ → ℤ[X]
  | 0 => Polynomial.C (if i = j then 1 else 0)
  | h + 1 => X * Tp i j h - Polynomial.C ((P i j).coeff h)

/-- `Q = T (L+1)`. -/
noncomputable def Qp (L : ℕ) (i j : Fin 2) : ℤ[X] := Tp P i j (L + 1)

/-- `det Q`. -/
noncomputable def detQ (L : ℕ) : ℤ[X] := Qp P L 0 0 * Qp P L 1 1 - Qp P L 0 1 * Qp P L 1 0

theorem Tp_succ (i j : Fin 2) (h : ℕ) :
    Tp P i j (h + 1) = X * Tp P i j h - Polynomial.C ((P i j).coeff h) := rfl

theorem Tp_zero (i j : Fin 2) : Tp P i j 0 = Polynomial.C (if i = j then 1 else 0) := rfl

theorem coeff_Tp (i j : Fin 2) (h k : ℕ) :
    (Tp P i j h).coeff k =
      (if k = h ∧ i = j then 1 else 0) - (if k < h then (P i j).coeff (h - 1 - k) else 0) := by
  induction h generalizing k with
  | zero =>
    simp only [Tp_zero, coeff_C]
    split_ifs <;> simp_all
  | succ h ih =>
    rw [Tp_succ, coeff_sub, coeff_C]
    rcases k with _ | k
    · rw [coeff_X_mul_zero]
      simp
    · rw [coeff_X_mul, ih]
      have e : h + 1 - 1 - (k + 1) = h - 1 - k := by omega
      rw [e]
      by_cases h1 : k = h <;> by_cases h2 : k < h <;> simp [h1, h2] <;> omega

/-- The entries of `I - X P`. -/
noncomputable def Up (i j : Fin 2) : ℤ[X] := Polynomial.C (if i = j then 1 else 0) - X * P i j

theorem Qp_eq_reflect (L : ℕ) (hdeg : ∀ i j, (P i j).natDegree ≤ L) (i j : Fin 2) :
    Qp P L i j = reflect (L + 1) (Up P i j) := by
  ext k
  rw [Qp, coeff_Tp, coeff_reflect, Up, coeff_sub]
  by_cases hk : k ≤ L + 1
  · rw [revAt_le hk]
    rcases Nat.eq_or_lt_of_le hk with hk' | hk'
    · subst hk'; simp only [coeff_C]; split_ifs <;> simp_all
    · rw [show L + 1 - k = (L - k) + 1 by omega, coeff_X_mul, coeff_C,
        show L + 1 - 1 - k = L - k by omega]
      simp [show k ≠ L + 1 by omega, hk']
  · push_neg at hk
    rw [revAt_eq_self_of_lt hk]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hz : (P i j).coeff k' = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg i j) (by omega))
    rw [coeff_X_mul, hz, coeff_C]
    simp [show k' + 1 ≠ L + 1 by omega, show ¬ k' + 1 < L + 1 by omega, show k' ≠ L by omega]

theorem natDegree_Up_le (L : ℕ) (hdeg : ∀ i j, (P i j).natDegree ≤ L) (i j : Fin 2) :
    (Up P i j).natDegree ≤ L + 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (by split_ifs <;> simp) ?_)
  calc (X * P i j).natDegree ≤ (X : ℤ[X]).natDegree + (P i j).natDegree := natDegree_mul_le
    _ ≤ L + 1 := by rw [natDegree_X]; have := hdeg i j; omega

theorem det_one_sub_eq (L : ℕ) :
    (1 - (X : ℤ[X]) • P).det = Up P 0 0 * Up P 1 1 - Up P 0 1 * Up P 1 0 := by
  rw [Matrix.det_fin_two]
  simp [Up, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply]

/-- `det Q` is the reflection of `det (I - X P)`. -/
theorem detQ_eq_reflect (L : ℕ) (hdeg : ∀ i j, (P i j).natDegree ≤ L) :
    detQ P L = reflect (2 * L + 2) (1 - (X : ℤ[X]) • P).det := by
  rw [det_one_sub_eq P L, detQ]
  simp only [Qp_eq_reflect P L hdeg]
  have e : 2 * L + 2 = (L + 1) + (L + 1) := by ring
  rw [e, reflect_sub, reflect_mul _ _ (natDegree_Up_le P L hdeg 0 0) (natDegree_Up_le P L hdeg 1 1),
    reflect_mul _ _ (natDegree_Up_le P L hdeg 0 1) (natDegree_Up_le P L hdeg 1 0)]

/-- With `det(I - XP) = 1 - tX + dX²`: `det Q = X^{2L} (X² - tX + d)`. -/
theorem detQ_eq (L : ℕ) (hdeg : ∀ i j, (P i j).natDegree ≤ L) (t d : ℤ)
    (hdet : (1 - (X : ℤ[X]) • P).det = 1 - Polynomial.C t * X + Polynomial.C d * X ^ 2) :
    detQ P L = X ^ (2 * L) * (X ^ 2 - Polynomial.C t * X + Polynomial.C d) := by
  rw [detQ_eq_reflect P L hdeg, hdet,
    show (Polynomial.C t * X : ℤ[X]) = Polynomial.C t * X ^ 1 by rw [pow_one],
    reflect_add, reflect_sub, reflect_one,
    reflect_C_mul_X_pow, reflect_C_mul_X_pow, revAt_le (by omega), revAt_le (by omega)]
  have e1 : 2 * L + 2 - 1 = 2 * L + 1 := by omega
  have e2 : 2 * L + 2 - 2 = 2 * L := by omega
  rw [e1, e2]
  ring

/-- `Σ_{h ≤ k} X^{k-h} T h = (T (k+1))'`. -/
theorem sum_Tp_eq_derivative (i j : Fin 2) (k : ℕ) :
    ∑ h ∈ Finset.range (k + 1), X ^ (k - h) * Tp P i j h = derivative (Tp P i j (k + 1)) := by
  induction k with
  | zero =>
    simp [Tp_succ, Tp_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have : ∑ h ∈ Finset.range (k + 1), X ^ (k + 1 - h) * Tp P i j h =
        X * ∑ h ∈ Finset.range (k + 1), X ^ (k - h) * Tp P i j h := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_range] at hh
      rw [show k + 1 - h = (k - h) + 1 by omega, pow_succ]; ring
    rw [this, ih, Tp_succ P i j (k + 1), derivative_sub, derivative_mul, derivative_X,
      derivative_C]
    ring

end BS2x2
