import BS2x2.Pairing2

/-!
# The eigenvector lemma and `S R = C^{2L+1}`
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

theorem sum_prod_range {M : Type*} [AddCommMonoid M] (F : Fin 2 → ℕ → M) :
    ∑ v : Fin 2 × Fin (L + 1), F v.1 v.2 = ∑ i : Fin 2, ∑ h ∈ Finset.range (L + 1), F i h := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (F i) (L + 1)

include hω in
/-- Pairing `f` with the columns of `S`. -/
theorem pf_SS (i : Fin 2) (h : ℕ) :
    pf m Y ω (SS L t m n Y i h) = ω ^ (L - h) * tau t m n Y (ω := ω) i := by
  rw [SS, pf_pow_mulVec t m n Y hω]; rfl

include hdeg hL hP01 hP11 hdet hω hirr in
/-- **Eigenvector lemma**: a real `ω`-eigenvector `z` of `B` with `S z = 0` is zero. -/
theorem eigen_zero (z : Fin 2 × Fin (L + 1) → ℝ)
    (hz : ∀ v, ∑ w, ((chainMatrix P L v w : ℤ) : ℝ) * z w = ω * z v)
    (hS : ∀ k, ∑ v, ((Scert L t m n Y k v : ℤ) : ℝ) * z v = 0) : z = 0 := by
  set zz : Fin 2 → ℕ → ℝ := fun i h => if hh : h < L + 1 then z (i, ⟨h, hh⟩) else 0 with hzz
  have hzv : ∀ v : Fin 2 × Fin (L + 1), z v = zz v.1 v.2 := by
    rintro ⟨i, ⟨h, hh⟩⟩; simp only [hzz, dif_pos hh]
  -- the eigen-equation in chain coordinates
  have step : ∀ i (h : ℕ), h ≤ L →
      zz i (h + 1) = ω * zz i h - ∑ j : Fin 2, ((P i j).coeff h : ℝ) * zz j 0 := by
    intro i h hh
    have e := hz (i, ⟨h, by omega⟩)
    simp only [hzv] at e
    rw [chain_row_sum P L (R := ℝ) (i, ⟨h, by omega⟩) zz] at e
    have e2 : (if h + 1 ≤ L then zz i (h + 1) else 0) = zz i (h + 1) := by
      split_ifs with h1
      · rfl
      · simp [hzz]; omega
    simp only at e
    rw [e2] at e
    linarith
  have hrec : ∀ h, h ≤ L + 1 → ∀ i, zz i h = ∑ j : Fin 2, aeval ω (Tp P i j h) * zz j 0 := by
    intro h
    induction h with
    | zero =>
      intro _ i
      simp only [Tp_zero, aeval_C, Fin.sum_univ_two]
      fin_cases i <;> simp
    | succ h ih =>
      intro hh i
      rw [step i h (by omega), ih (by omega) i]
      simp only [Tp_succ, map_sub, map_mul, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast,
        Fin.sum_univ_two, map_intCast]
      ring
  have hQ : ∀ i, ∑ j : Fin 2, aeval ω (Qp P L i j) * zz j 0 = 0 := by
    intro i
    unfold Qp
    rw [← hrec (L + 1) le_rfl i]
    simp [hzz]
  have hw : aeval ω (Qp P L 0 0) * zz 0 0 + aeval ω (Qp P L 0 1) * zz 1 0 = 0 := by
    have := hQ 0; rwa [Fin.sum_univ_two] at this
  -- the pairing
  have hpair : ∑ i : Fin 2, ∑ h ∈ Finset.range (L + 1),
      ω ^ (L - h) * tau t m n Y (ω := ω) i *
        ∑ j : Fin 2, aeval ω (Tp P i j h) * zz j 0 = 0 := by
    have h0 := hS 0
    have h1 := hS 1
    have : ∑ v : Fin 2 × Fin (L + 1), pf m Y ω (SS L t m n Y v.1 v.2) * zz v.1 v.2 = 0 := by
      have : ∀ v : Fin 2 × Fin (L + 1), pf m Y ω (SS L t m n Y v.1 v.2) * zz v.1 v.2 =
          (Y : ℝ) * (((Scert L t m n Y 0 v : ℤ) : ℝ) * z v) +
            (ω + m) * (((Scert L t m n Y 1 v : ℤ) : ℝ) * z v) := by
        intro v; rw [← hzv]; simp only [pf, Scert]; ring
      rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, h0, h1]; ring
    rw [sum_prod_range L (fun i h => pf m Y ω (SS L t m n Y i h) * zz i h)] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h hh => ?_
    rw [Finset.mem_range] at hh
    rw [pf_SS L t m n Y hω, hrec h (by omega) i]
  rw [pairing_sum] at hpair
  have hm := pair_main P L t m n Y hdeg hL hP01 hP11 hdet hω hirr (fun j => zz j 0) hw
  rw [hpair, mul_zero] at hm
  have hz0 : zz 0 0 = 0 := by
    rcases mul_eq_zero.1 hm.symm with h | h
    · exact h
    · exfalso
      rcases mul_eq_zero.1 h with h' | h'
      · exact pow_ne_zero _ (omega_ne hirr) h'
      · exact two_omega_ne t hirr h'
  have hz1 : zz 1 0 = 0 := by
    rw [hz0, mul_zero, zero_add, a01_eq P L m hdeg hL hP01] at hw
    rcases mul_eq_zero.1 hw with h | h
    · exfalso; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (omega_ne hirr))
        (omega_add_ne m hirr)) h
    · exact h
  funext v
  rw [hzv, hrec v.2 (by have := v.2.isLt; omega), Fin.sum_univ_two, hz0, hz1]
  simp

end

end BS2x2
