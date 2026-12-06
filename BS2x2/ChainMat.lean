import BS2x2.ChainAlg

/-!
# The chain matrix `B`: row relations and `B^{2L} χ(B) = 0`
-/

open Matrix Polynomial

namespace BS2x2

variable (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (L : ℕ)

local notation "Bc" => chainMatrix P L

theorem chain_apply (v w : Fin 2 × Fin (L + 1)) :
    chainMatrix P L v w =
      (if w.1 = v.1 ∧ (w.2 : ℕ) = (v.2 : ℕ) + 1 then 1 else 0) +
        (if (w.2 : ℕ) = 0 then (P v.1 w.1).coeff v.2 else 0) := rfl

theorem sum_indicator_mul (i : Fin 2) (h : ℕ) (hh : h ≤ L) (F : Fin 2 × Fin (L + 1) → ℤ) :
    ∑ u : Fin 2 × Fin (L + 1), (if u.1 = i ∧ (u.2 : ℕ) = h then (1 : ℤ) else 0) * F u =
      F (i, ⟨h, by omega⟩) := by
  rw [Finset.sum_eq_single (i, ⟨h, by omega⟩)]
  · simp
  · intro u _ hu
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    exact hu (Prod.ext h1 (Fin.ext h2))
  · simp

theorem aeval_C_chain (c : ℤ) :
    aeval (chainMatrix P L) (Polynomial.C c) = c • (1 : Matrix (Fin 2 × Fin (L + 1)) _ ℤ) := by
  rw [aeval_C, Algebra.algebraMap_eq_smul_one]

/-- Row relations: `Σ_j e_{(j,0)} T_{ij}(B) = e_{(i,h)}` (`= 0` for `h = L+1`). -/
theorem rowrel (i : Fin 2) (h : ℕ) (hh : h ≤ L + 1) (w : Fin 2 × Fin (L + 1)) :
    ∑ j : Fin 2, (aeval (chainMatrix P L) (Tp P i j h)) (j, 0) w =
      if w.1 = i ∧ (w.2 : ℕ) = h then 1 else 0 := by
  induction h generalizing w with
  | zero =>
    simp only [Tp_zero, aeval_C_chain, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Fin.sum_univ_two]
    rcases w with ⟨w1, w2⟩
    by_cases hw2 : (w2 : ℕ) = 0
    · have : w2 = 0 := Fin.ext hw2
      subst this
      fin_cases i <;> fin_cases w1 <;> simp
    · have h0 : ∀ j : Fin 2, ((j, (0 : Fin (L + 1))) = (w1, w2)) = False := by
        intro j; simp only [Prod.mk.injEq, eq_iff_iff, iff_false, not_and]
        intro _ h; exact hw2 (by rw [← h]; rfl)
      simp [h0, hw2]
  | succ h ih =>
    have hh' : h ≤ L := by omega
    have key : ∀ j : Fin 2, aeval (chainMatrix P L) (Tp P i j (h + 1)) =
        aeval (chainMatrix P L) (Tp P i j h) * chainMatrix P L -
          ((P i j).coeff h) • (1 : Matrix (Fin 2 × Fin (L + 1)) _ ℤ) := by
      intro j
      rw [Tp_succ, map_sub, aeval_C_chain, mul_comm, map_mul, aeval_X]
    simp only [key, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have h1 : ∑ u : Fin 2 × Fin (L + 1), ∑ j : Fin 2,
        (aeval (chainMatrix P L) (Tp P i j h)) (j, 0) u * chainMatrix P L u w =
        chainMatrix P L (i, ⟨h, by omega⟩) w := by
      simp_rw [← Finset.sum_mul, ih (by omega)]
      exact sum_indicator_mul L i h hh' _
    rw [h1, chain_apply, Fin.sum_univ_two]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rcases w with ⟨w1, w2⟩
    by_cases hw2 : (w2 : ℕ) = 0
    · have : w2 = 0 := Fin.ext hw2
      subst this
      fin_cases i <;> fin_cases w1 <;> simp
    · have h0 : ∀ j : Fin 2, ((j, (0 : Fin (L + 1))) = (w1, w2)) = False := by
        intro j; simp only [Prod.mk.injEq, eq_iff_iff, iff_false, not_and]
        intro _ h; exact hw2 (by rw [← h]; rfl)
      simp [h0, hw2]

theorem rowrel_Q (i : Fin 2) (w : Fin 2 × Fin (L + 1)) :
    ∑ j : Fin 2, (aeval (chainMatrix P L) (Qp P L i j)) (j, 0) w = 0 := by
  unfold Qp
  rw [rowrel P L i (L + 1) le_rfl w, if_neg]
  rintro ⟨_, h2⟩; have := w.2.isLt; omega

/-- `det Q (B) = 0`. -/
theorem aeval_detQ_chain : aeval (chainMatrix P L) (detQ P L) = 0 := by
  have comm : ∀ a b : ℤ[X], aeval (chainMatrix P L) a * aeval (chainMatrix P L) b = aeval (chainMatrix P L) b * aeval (chainMatrix P L) a := fun a b => by
    rw [← map_mul, mul_comm, map_mul]
  have r0 := fun u => rowrel_Q P L 0 u
  have r1 := fun u => rowrel_Q P L 1 u
  simp only [Fin.sum_univ_two] at r0 r1
  have rome0 : ∀ w, (aeval (chainMatrix P L) (detQ P L)) (0, 0) w = 0 := by
    intro w
    have : aeval (chainMatrix P L) (detQ P L) (0, 0) w =
        ∑ u, ((aeval (chainMatrix P L) (Qp P L 0 0)) (0, 0) u + (aeval (chainMatrix P L) (Qp P L 0 1)) (1, 0) u) *
            (aeval (chainMatrix P L) (Qp P L 1 1)) u w -
          ∑ u, ((aeval (chainMatrix P L) (Qp P L 1 0)) (0, 0) u + (aeval (chainMatrix P L) (Qp P L 1 1)) (1, 0) u) *
            (aeval (chainMatrix P L) (Qp P L 0 1)) u w := by
      simp only [add_mul, Finset.sum_add_distrib, ← Matrix.mul_apply]
      rw [comm (Qp P L 1 1) (Qp P L 0 1)]
      simp only [detQ, map_sub, map_mul, Matrix.sub_apply]
      rw [comm (Qp P L 0 1) (Qp P L 1 0)]
      ring
    rw [this]; simp [r0, r1]
  have rome1 : ∀ w, (aeval (chainMatrix P L) (detQ P L)) (1, 0) w = 0 := by
    intro w
    have : aeval (chainMatrix P L) (detQ P L) (1, 0) w =
        ∑ u, ((aeval (chainMatrix P L) (Qp P L 1 0)) (0, 0) u + (aeval (chainMatrix P L) (Qp P L 1 1)) (1, 0) u) *
            (aeval (chainMatrix P L) (Qp P L 0 0)) u w -
          ∑ u, ((aeval (chainMatrix P L) (Qp P L 0 0)) (0, 0) u + (aeval (chainMatrix P L) (Qp P L 0 1)) (1, 0) u) *
            (aeval (chainMatrix P L) (Qp P L 1 0)) u w := by
      simp only [add_mul, Finset.sum_add_distrib, ← Matrix.mul_apply]
      rw [comm (Qp P L 0 0) (Qp P L 1 0)]
      simp only [detQ, map_sub, map_mul, Matrix.sub_apply]
      rw [comm (Qp P L 1 0) (Qp P L 0 0), comm (Qp P L 1 1) (Qp P L 0 0)]
      ring
    rw [this]; simp [r0, r1]
  have rome : ∀ (k : Fin 2) w, (aeval (chainMatrix P L) (detQ P L)) (k, 0) w = 0 := by
    intro k w; fin_cases k
    · exact rome0 w
    · exact rome1 w
  ext v w
  rcases v with ⟨i, ⟨h, hh⟩⟩
  have hrow : (aeval (chainMatrix P L) (detQ P L)) (i, ⟨h, hh⟩) w =
      ∑ u, (∑ j : Fin 2, (aeval (chainMatrix P L) (Tp P i j h)) (j, 0) u) * (aeval (chainMatrix P L) (detQ P L)) u w := by
    simp_rw [rowrel P L i h (by omega)]
    exact (sum_indicator_mul L i h (by omega) (fun u => (aeval (chainMatrix P L) (detQ P L)) u w)).symm
  rw [hrow, Matrix.zero_apply]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← Matrix.mul_apply, comm, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun u _ => by rw [rome, zero_mul]

end BS2x2
