import BS2x2.Statement

/-!
# Glue: elementary properties of SE-ℤ, similarity and primitivity
-/

open Matrix

namespace BS2x2

section
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

theorem SEZ.symm {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (h : SEZ A B) : SEZ B A := by
  obtain ⟨ℓ, hℓ, R, S, h1, h2, h3, h4⟩ := h
  exact ⟨ℓ, hℓ, S, R, h2.symm, h1.symm, h4, h3⟩

theorem SEZ.trans {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {C : Matrix ν ν ℤ}
    (h : SEZ A B) (h' : SEZ B C) : SEZ A C := by
  obtain ⟨ℓ, hℓ, R, S, h1, h2, h3, h4⟩ := h
  obtain ⟨ℓ', hℓ', R', S', h1', h2', h3', h4'⟩ := h'
  refine ⟨ℓ + ℓ', by omega, R' * R, S * S', ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, h1', Matrix.mul_assoc, h1, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, h2', ← Matrix.mul_assoc, h2, Matrix.mul_assoc]
  · have hc : ∀ k : ℕ, R' * B ^ k = C ^ k * R' := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← h1', ← Matrix.mul_assoc,
          ← pow_succ]
    calc R' * R * (S * S') = R' * (R * S) * S' := by simp only [Matrix.mul_assoc]
      _ = C ^ ℓ * (R' * S') := by rw [h3, hc, Matrix.mul_assoc]
      _ = C ^ (ℓ + ℓ') := by rw [h3', pow_add]
  · have hc : ∀ k : ℕ, S * B ^ k = A ^ k * S := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h2, ← Matrix.mul_assoc,
          ← pow_succ]
    calc S * S' * (R' * R) = S * (S' * R') * R := by simp only [Matrix.mul_assoc]
      _ = A ^ ℓ' * (S * R) := by rw [h4', hc, Matrix.mul_assoc]
      _ = A ^ (ℓ + ℓ') := by rw [h4, ← pow_add, add_comm]

theorem SEZ.transpose {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (h : SEZ A B) : SEZ Aᵀ Bᵀ := by
  obtain ⟨ℓ, hℓ, R, S, h1, h2, h3, h4⟩ := h
  refine ⟨ℓ, hℓ, Sᵀ, Rᵀ, ?_, ?_, ?_, ?_⟩
  · rw [← transpose_mul, ← transpose_mul, h2]
  · rw [← transpose_mul, ← transpose_mul, h1]
  · rw [← transpose_mul, h3, transpose_pow]
  · rw [← transpose_mul, h4, transpose_pow]

theorem SimZ.SEZ {A B : Matrix ι ι ℤ} (h : SimZ A B) : SEZ A B := by
  obtain ⟨P, Q, hPQ, rfl⟩ := h
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  refine ⟨1, le_rfl, Q, A * P, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
  · simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one]
    rw [← Matrix.mul_assoc P Q, hPQ, Matrix.one_mul]
  · simp [Matrix.mul_assoc]
  · simp [Matrix.mul_assoc, hPQ]

theorem SimZ.trans {A B C : Matrix ι ι ℤ} (h : SimZ A B) (h' : SimZ B C) : SimZ A C := by
  obtain ⟨P, Q, hPQ, rfl⟩ := h
  obtain ⟨P', Q', hPQ', rfl⟩ := h'
  refine ⟨P * P', Q' * Q, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', hPQ', Matrix.one_mul, hPQ]
  · simp only [Matrix.mul_assoc]

theorem SimZ.refl (A : Matrix ι ι ℤ) : SimZ A A := ⟨1, 1, by simp, by simp⟩

/-- Conjugation by an explicit pair of mutually inverse matrices. -/
theorem SimZ.of_inv {A : Matrix ι ι ℤ} (P Q : Matrix ι ι ℤ) (h : P * Q = 1) :
    SimZ A (Q * A * P) := ⟨P, Q, h, rfl⟩

theorem IsPrimitive.transpose {M : Matrix ι ι ℤ} (h : IsPrimitive M) : IsPrimitive Mᵀ := by
  obtain ⟨h0, k, hk, hpos⟩ := h
  exact ⟨fun i j => h0 j i, k, hk, fun i j => by rw [← transpose_pow]; exact hpos j i⟩

theorem reindex_pow' (e : κ ≃ ν) (B : Matrix κ κ ℤ) (k : ℕ) :
    Matrix.reindex e e (B ^ k) = (Matrix.reindex e e B) ^ k := by
  have := map_pow (Matrix.reindexAlgEquiv ℤ ℤ e) B k
  simpa only [Matrix.coe_reindexAlgEquiv] using this

/-- Reindexing along an equivalence preserves SE-ℤ (with the original matrix). -/
theorem SEZ.reindex_right {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (e : κ ≃ ν) (h : SEZ A B) :
    SEZ A (Matrix.reindex e e B) := by
  obtain ⟨ℓ, hℓ, R, S, h1, h2, h3, h4⟩ := h
  have hA : ∀ X : Matrix ι ι ℤ,
      X = Matrix.reindexLinearEquiv ℤ ℤ (Equiv.refl ι) (Equiv.refl ι) X := fun X => by simp
  refine ⟨ℓ, hℓ, Matrix.reindexLinearEquiv ℤ ℤ e (Equiv.refl ι) R,
    Matrix.reindexLinearEquiv ℤ ℤ (Equiv.refl ι) e S, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.reindexLinearEquiv_apply ℤ ℤ, Matrix.reindexLinearEquiv_mul, h1,
      hA A, Matrix.reindexLinearEquiv_mul, ← hA A]
  · rw [← Matrix.reindexLinearEquiv_apply ℤ ℤ, Matrix.reindexLinearEquiv_mul, h2,
      hA A, Matrix.reindexLinearEquiv_mul, ← hA A]
  · rw [Matrix.reindexLinearEquiv_mul, h3, Matrix.reindexLinearEquiv_apply, reindex_pow']
  · rw [Matrix.reindexLinearEquiv_mul, h4, ← hA]

theorem IsPrimitive.reindex {M : Matrix κ κ ℤ} (e : κ ≃ ν) (h : IsPrimitive M) :
    IsPrimitive (Matrix.reindex e e M) := by
  obtain ⟨h0, k, hk, hpos⟩ := h
  refine ⟨fun i j => h0 _ _, k, hk, fun i j => ?_⟩
  rw [← reindex_pow']
  exact hpos _ _

end

end BS2x2
