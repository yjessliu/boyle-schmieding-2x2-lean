import BS2x2.Eigen

/-!
# `S R = C^{2L+1}`
-/

open Matrix Polynomial

namespace BS2x2

section
variable (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (L : ℕ) (t m n Y : ℤ)

local notation "ev" => Polynomial.aeval (R := ℤ) (Cm t m n Y)

variable (ω : ℝ)

/-- `f M e` for an integer `2×2` matrix `M`. -/
def pfe (M : Matrix (Fin 2) (Fin 2) ℤ) : ℝ :=
  (Y : ℝ) * ((M 0 0 : ℝ) * n + (M 0 1 : ℝ) * (ω + m)) +
    (ω + m) * ((M 1 0 : ℝ) * n + (M 1 1 : ℝ) * (ω + m))

theorem pfe_sub (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    pfe m n Y ω (M - N) = pfe m n Y ω M - pfe m n Y ω N := by
  simp only [pfe, Matrix.sub_apply, Int.cast_sub]; ring

theorem pfe_SR :
    pfe m n Y ω (Scert L t m n Y * Rcert P L t m n Y) =
      ∑ v : Fin 2 × Fin (L + 1), pf m Y ω (SS L t m n Y v.1 v.2) *
        pe m n ω (RR P L t m n Y v.1 v.2) := by
  simp only [pfe, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [pf, pe, Scert, Rcert]; ring

variable {ω} (hω : ω ^ 2 - t * ω + (dK t m n Y : ℝ) = 0)

include hω in
theorem pe_RR (i : Fin 2) (h : ℕ) :
    pe m n ω (RR P L t m n Y i h) =
      ∑ j : Fin 2, aeval ω (Tp P i j h) * pe m n ω (rho P L t m n Y j) := by
  simp only [RR, Fin.sum_univ_two]
  rw [pe_add, pe_vecMul_ev t m n Y hω, pe_vecMul_ev t m n Y hω]

include hω in
theorem pfe_pow (k : ℕ) :
    pfe m n Y ω (Cm t m n Y ^ k) = ω ^ k * ((Y : ℝ) * n + (ω + m) * (ω + m)) := by
  have h0 := pf_pow_mulVec t m n Y hω k ![1, 0]
  have h1 := pf_pow_mulVec t m n Y hω k ![0, 1]
  simp only [pf, Matrix.mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one,
    head_cons, mul_one, mul_zero, add_zero, zero_add, Int.cast_one, Int.cast_zero] at h0 h1
  simp only [pfe]
  linear_combination (n : ℝ) * h0 + (ω + m) * h1

variable (hirr : ∀ a b : ℤ, (a : ℝ) + b * ω = 0 → b = 0)

include hω hirr in
/-- An integer matrix commuting with `C` and killed by the pairing is zero. -/
theorem commutant_zero (hn : n ≠ 0) (Z : Matrix (Fin 2) (Fin 2) ℤ)
    (hZC : Z * Cm t m n Y = Cm t m n Y * Z) (hpfe : pfe m n Y ω Z = 0) : Z = 0 := by
  have e1 : n * Z 1 0 = Z 0 1 * Y := by
    have := congrFun (congrFun hZC 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Cm] at this; linarith
  have e2 : n * Z 1 1 = n * Z 0 0 + Z 0 1 * (t + 2 * m) := by
    have := congrFun (congrFun hZC 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Cm] at this; linarith
  have e1' : (n : ℝ) * Z 1 0 = Z 0 1 * Y := by exact_mod_cast e1
  have e2' : (n : ℝ) * Z 1 1 = n * Z 0 0 + Z 0 1 * (t + 2 * m) := by exact_mod_cast e2
  have hFE : (Y : ℝ) * n + (ω + m) * (ω + m) ≠ 0 := by
    rw [fe_eq t m n Y hω]
    exact mul_ne_zero (omega_add_ne m hirr) (two_omega_ne t hirr)
  have key : ((n * Z 0 0 + Z 0 1 * m : ℤ) + (Z 0 1 : ℤ) * ω) *
      ((Y : ℝ) * n + (ω + m) * (ω + m)) = n * pfe m n Y ω Z := by
    simp only [pfe]
    simp only [dK, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_pow] at hω
    push_cast
    linear_combination (-(ω + m) * n) * e1' - (ω + m) ^ 2 * e2' + (Z 0 1 : ℝ) * (ω + m) * hω
  rw [hpfe, mul_zero] at key
  have hz := (mul_eq_zero.1 key).resolve_right hFE
  have hq := hirr _ _ hz
  have a : Z 0 0 = 0 := by
    have h' : ((n * Z 0 0 : ℤ) : ℝ) = 0 := by
      rw [hq] at hz; push_cast at hz ⊢; linarith
    have : n * Z 0 0 = 0 := by exact_mod_cast h'
    exact (mul_eq_zero.1 this).resolve_left hn
  have c : Z 1 0 = 0 := by
    rw [hq, zero_mul] at e1; exact (mul_eq_zero.1 e1).resolve_left hn
  have d : Z 1 1 = 0 := by
    rw [hq, a, zero_mul, mul_zero, add_zero] at e2; exact (mul_eq_zero.1 e2).resolve_left hn
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, c, d, hq]

end

end BS2x2
