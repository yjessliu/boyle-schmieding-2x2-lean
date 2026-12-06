import BS2x2.Statement

/-!
# Entry Lemma 2 (direction used): from the literal hypotheses to `t ≥ 1`, `D > 0` non-square
-/

open Matrix Polynomial

namespace BS2x2

theorem mem_eigenvaluesC_iff (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) :
    z ∈ eigenvaluesC A ↔ z ^ 2 - (A.trace : ℂ) * z + (A.det : ℂ) = 0 := by
  unfold eigenvaluesC
  have hp : A.charpoly.map (Int.castRingHom ℂ) =
      X ^ 2 - Polynomial.C (A.trace : ℂ) * X + Polynomial.C (A.det : ℂ) := by
    rw [Matrix.charpoly_fin_two]; simp
  have hne : A.charpoly.map (Int.castRingHom ℂ) ≠ 0 :=
    (Matrix.charpoly_monic A).map _ |>.ne_zero
  rw [mem_roots hne, IsRoot, hp]
  simp

theorem hypotheses_reduce_proof (A : Matrix (Fin 2) (Fin 2) ℤ) (hirr : HasIrrationalEigenvalues A)
    (hP : PerronCondition (nonzeroSpectrum A)) :
    1 ≤ A.trace ∧ 0 < A.trace ^ 2 - 4 * A.det ∧ ¬ IsSquare (A.trace ^ 2 - 4 * A.det) := by
  obtain ⟨l, hl, him, hre, hlt⟩ := hP
  set t := A.trace
  set d := A.det
  have hlΛ := hl
  unfold nonzeroSpectrum at hl
  rw [Multiset.mem_filter] at hl
  obtain ⟨hl1, hl0⟩ := hl
  have hroot := (mem_eigenvaluesC_iff A l).1 hl1
  set x := l.re
  have hlx : l = (x : ℂ) := Complex.ext (by simp [x]) (by simp [him])
  have hxr : x ^ 2 - (t : ℝ) * x + (d : ℝ) = 0 := by
    have := congrArg Complex.re hroot
    rw [hlx] at this
    simpa [pow_two, Complex.mul_re] using this
  -- `x` is not rational
  have hxq : ∀ q : ℚ, x ≠ (q : ℝ) := by
    intro q hq
    apply hirr l hl1 q
    rw [hlx, hq]; simp
  have hDeq : ((t ^ 2 - 4 * d : ℤ) : ℝ) = (2 * x - t) ^ 2 := by
    push_cast; nlinarith [hxr]
  have hsq : ¬ IsSquare (t ^ 2 - 4 * d) := by
    rintro ⟨k, hk⟩
    have h2 : (2 * x - t) ^ 2 = ((k : ℝ)) ^ 2 := by
      rw [← hDeq, hk]; push_cast; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact hxq ((t + k) / 2) (by push_cast; linarith)
    · exact hxq ((t - k) / 2) (by push_cast; linarith)
  have hDpos : 0 < t ^ 2 - 4 * d := by
    rcases lt_trichotomy (t ^ 2 - 4 * d) 0 with h | h | h
    · have : ((t ^ 2 - 4 * d : ℤ) : ℝ) < 0 := by exact_mod_cast h
      nlinarith [sq_nonneg (2 * x - t)]
    · exact absurd ⟨0, by rw [h]; ring⟩ hsq
    · exact h
  refine ⟨?_, hDpos, hsq⟩
  -- the other root `μ = t - x`
  set μ : ℂ := (t : ℂ) - l
  have hμroot : μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = 0 := by
    simp only [μ]; linear_combination hroot
  have hμl : μ ≠ l := by
    intro h
    apply hxq ((t : ℚ) / 2)
    have : (t : ℂ) = 2 * l := by simp only [μ] at h; linear_combination h
    rw [hlx] at this
    have h' : (t : ℝ) = 2 * x := by exact_mod_cast this
    push_cast; linarith
  have hμ0 : μ ≠ 0 := by
    intro h
    apply hxq (t : ℚ)
    have : (t : ℂ) = l := by simp only [μ] at h; linear_combination h
    rw [hlx] at this
    have h' : (t : ℝ) = x := by exact_mod_cast this
    push_cast; linarith
  have hμΛ : μ ∈ (nonzeroSpectrum A).erase l := by
    rw [Multiset.mem_erase_of_ne hμl]
    unfold nonzeroSpectrum
    rw [Multiset.mem_filter]
    exact ⟨(mem_eigenvaluesC_iff A μ).2 hμroot, hμ0⟩
  have h1 := hlt μ hμΛ
  have hμre : μ.re = (t : ℝ) - x := by simp [μ, x]
  have h2 : |μ.re| ≤ ‖μ‖ := Complex.abs_re_le_norm μ
  have h3 : (0 : ℝ) < t := by
    have := abs_lt.mp (lt_of_le_of_lt h2 h1)
    rw [hμre] at this
    linarith [this.1]
  have : (0 : ℤ) < t := by exact_mod_cast h3
  omega

end BS2x2
