import BS2x2.Cert

/-!
# `B R = R C` and `S B = C S`
-/

open Matrix Polynomial

namespace BS2x2

section
variable (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (L : ℕ) (t m n Y : ℤ)

local notation "ev" => Polynomial.aeval (R := ℤ) (Cm t m n Y)

theorem ev_Tp_zero (i j : Fin 2) : ev (Tp P i j 0) = if i = j then 1 else 0 := by
  rw [Tp_zero, aeval_C]; split_ifs <;> simp

theorem RR_zero (i : Fin 2) : RR P L t m n Y i 0 = rho P L t m n Y i := by
  simp only [RR, ev_Tp_zero, Fin.sum_univ_two]
  fin_cases i <;> simp

theorem RR_succ (i : Fin 2) (h : ℕ) :
    RR P L t m n Y i (h + 1) = RR P L t m n Y i h ᵥ* Cm t m n Y -
      ∑ j : Fin 2, ((P i j).coeff h) • rho P L t m n Y j := by
  simp only [RR, Tp_succ, Matrix.sum_vecMul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.vecMul_sub,
    Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.vecMul_vecMul]
  congr 2
  have := congrArg (Polynomial.aeval (R := ℤ) (Cm t m n Y)) (mul_comm (X : ℤ[X]) (Tp P i j h))
  rwa [map_mul, map_mul, aeval_X] at this

/-- `B R = R C`. -/
theorem chain_mul_Rcert (hcondA : ∀ i, RR P L t m n Y i (L + 1) = 0) :
    chainMatrix P L * Rcert P L t m n Y = Rcert P L t m n Y * Cm t m n Y := by
  ext v k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h := chain_row_sum P L (R := ℤ) v (fun i h => RR P L t m n Y i h k)
  simp only [Int.cast_id] at h
  simp only [Rcert]
  rw [h]
  have hs := congrFun (RR_succ P L t m n Y v.1 v.2) k
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
  have hvm : (RR P L t m n Y v.1 v.2 ᵥ* Cm t m n Y) k =
      ∑ x : Fin 2, RR P L t m n Y v.1 v.2 x * Cm t m n Y x k := rfl
  simp only [RR_zero]
  split_ifs with hv
  · rw [hs, ← hvm]; ring
  · have hL : (v.2 : ℕ) = L := by have := v.2.isLt; omega
    have h0 : RR P L t m n Y v.1 ((v.2 : ℕ) + 1) k = 0 := by
      rw [hL]; exact congrFun (hcondA v.1) k
    rw [h0] at hs
    rw [← hvm]; linarith

theorem ev_Qp (i j : Fin 2) :
    ev (Qp P L i j) = (if i = j then (1 : ℤ) else 0) • Cm t m n Y ^ (L + 1) -
      ∑ g ∈ Finset.range (L + 1), ((P i j).coeff g) • Cm t m n Y ^ (L - g) := by
  rw [Qp, Tp_closed, map_sub, map_sum, map_mul, aeval_C, map_pow, aeval_X,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  congr 1
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul, show L + 1 - 1 - g = L - g by omega]

/-- `S B = C S`. -/
theorem Scert_mul_chain (hcondB : ∀ j, ∑ i : Fin 2, ev (Qp P L i j) *ᵥ sigma t n i = 0) :
    Scert L t m n Y * chainMatrix P L = Cm t m n Y * Scert L t m n Y := by
  ext k w
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h := chain_col_sum P L (R := ℤ) w (fun i h => SS L t m n Y i h k)
  simp only [Int.cast_id] at h
  simp only [Scert]
  rw [h]
  have hcm : ∑ x : Fin 2, Cm t m n Y k x * SS L t m n Y w.1 w.2 x =
      (Cm t m n Y *ᵥ SS L t m n Y w.1 w.2) k := rfl
  rw [hcm]
  by_cases hw : (w.2 : ℕ) = 0
  · rw [if_neg (by omega), if_pos hw, zero_add]
    have hb := congrFun (hcondB w.1) k
    simp only [ev_Qp, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
      Finset.sum_sub_distrib, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hb
    simp only [Fin.sum_univ_two] at hb ⊢
    have hsw : ∀ i, ∑ x ∈ Finset.range (L + 1), SS L t m n Y i x k * (P i w.1).coeff x =
        ∑ x ∈ Finset.range (L + 1), (P i w.1).coeff x * (Cm t m n Y ^ (L - x) *ᵥ sigma t n i) k :=
      fun i => Finset.sum_congr rfl (fun x _ => by rw [SS, mul_comm])
    rw [hsw, hsw]
    simp only [SS, hw, Nat.sub_zero, Matrix.mulVec_mulVec, ← pow_succ']
    have e : ∀ (i : Fin 2),
        (if i = w.1 then (1 : ℤ) else 0) * (Cm t m n Y ^ (L + 1) *ᵥ sigma t n i) k =
        if i = w.1 then (Cm t m n Y ^ (L + 1) *ᵥ sigma t n i) k else 0 := by
      intro i; split_ifs <;> simp
    simp only [e] at hb
    rcases w with ⟨w1, w2⟩
    fin_cases w1 <;> simp at hb ⊢ <;> linarith
  · rw [if_pos (by omega), if_neg hw, add_zero]
    simp only [SS, Matrix.mulVec_mulVec, ← pow_succ']
    congr 3
    have := w.2.isLt; omega

end

end BS2x2
