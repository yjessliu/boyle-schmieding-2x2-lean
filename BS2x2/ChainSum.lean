import BS2x2.ChainMat

/-!
# Row and column sums against the chain matrix
-/

open Matrix Polynomial

namespace BS2x2

variable (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (L : ℕ)

theorem sum_fin_ite_val {R : Type*} [AddCommMonoid R] (c : ℕ) (F : ℕ → R) :
    ∑ k : Fin (L + 1), (if (k : ℕ) = c then F k else 0) = if c ≤ L then F c else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = c then F k else 0) (L + 1),
    Finset.sum_ite_eq']
  simp [Nat.lt_succ_iff]

/-- Row sums: `Σ_w B v w · G w = G (v.1, v.2+1) [if v.2 < L] + Σ_j p_{v.1 j v.2} G (j,0)`. -/
theorem chain_row_sum {R : Type*} [CommRing R] (v : Fin 2 × Fin (L + 1)) (G : Fin 2 → ℕ → R) :
    ∑ w : Fin 2 × Fin (L + 1), ((chainMatrix P L v w : ℤ) : R) * G w.1 w.2 =
      (if (v.2 : ℕ) + 1 ≤ L then G v.1 (v.2 + 1) else 0) +
        ∑ j : Fin 2, (((P v.1 j).coeff v.2 : ℤ) : R) * G j 0 := by
  simp only [chain_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
    have : ∀ (x : Fin 2) (y : Fin (L + 1)),
        (if x = v.1 ∧ (y : ℕ) = v.2 + 1 then G x y else 0) =
          if x = v.1 then (if (y : ℕ) = v.2 + 1 then G x y else 0) else 0 := by
      intro x y; by_cases hx : x = v.1 <;> simp [hx]
    simp only [this]
    rw [Fin.sum_univ_two]
    have h := sum_fin_ite_val L ((v.2 : ℕ) + 1) (G v.1)
    rcases v with ⟨v1, v2⟩
    fin_cases v1 <;> simpa using h
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul]
    have := sum_fin_ite_val L 0 (fun k => (((P v.1 j).coeff v.2 : ℤ) : R) * G j k)
    simpa using this

/-- Column sums: `Σ_v G v · B v w`. -/
theorem chain_col_sum {R : Type*} [CommRing R] (w : Fin 2 × Fin (L + 1)) (G : Fin 2 → ℕ → R) :
    ∑ v : Fin 2 × Fin (L + 1), G v.1 v.2 * ((chainMatrix P L v w : ℤ) : R) =
      (if 1 ≤ (w.2 : ℕ) then G w.1 ((w.2 : ℕ) - 1) else 0) +
        (if (w.2 : ℕ) = 0 then
          ∑ i : Fin 2, ∑ g ∈ Finset.range (L + 1), G i g * (((P i w.1).coeff g : ℤ) : R)
          else 0) := by
  simp only [chain_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero]
    have : ∀ (x : Fin 2) (y : Fin (L + 1)),
        (if w.1 = x ∧ (w.2 : ℕ) = y + 1 then G x y else 0) =
          if w.1 = x then (if (y : ℕ) = (w.2 : ℕ) - 1 ∧ 1 ≤ (w.2 : ℕ) then G x y else 0)
            else 0 := by
      intro x y; by_cases hx : w.1 = x <;> simp [hx]
      by_cases h : (w.2 : ℕ) = y + 1
      · simp [h]
      · rw [if_neg h, if_neg]; omega
    simp only [this]
    rw [Fin.sum_univ_two]
    by_cases h1 : 1 ≤ (w.2 : ℕ)
    · have h := sum_fin_ite_val L ((w.2 : ℕ) - 1) (G w.1)
      rw [if_pos (by have := w.2.isLt; omega)] at h
      rcases w with ⟨w1, w2⟩
      fin_cases w1 <;> simpa [h1] using h
    · simp [h1]
  · rw [Fintype.sum_prod_type]
    by_cases h0 : (w.2 : ℕ) = 0
    · simp only [h0, if_true, Int.cast_ite, Int.cast_zero, mul_ite, mul_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun g => G i g * (((P i w.1).coeff g : ℤ) : R)) (L + 1)]
    · simp [h0]

end BS2x2
