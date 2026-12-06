import BS2x2.ThmKDet
import BS2x2.Prim
import BS2x2.ChainSE
import BS2x2.Hypotheses
import BS2x2.Reduction

/-!
# Assembly: Theorem 3 (1), (3), (4) and the main theorem
-/

open Matrix Polynomial

namespace BS2x2

section
variable (t m n Y : ℤ)

/-! ### The coefficients of `P` -/

theorem coeff_PK00 (r : ℕ) (j : ℕ) :
    (PK t m n Y r 0 0).coeff j =
      (if j = 0 then t - 1 else 0) + (if 1 ≤ j ∧ j ≤ r then fK t m n Y (j - 1) else 0)
        + (if j = r + 1 then alphaZ t m n Y r else 0) := by
  have e : PK t m n Y r 0 0 = Polynomial.C (t - 1) + X * (Fsum t m n Y r
      + Polynomial.C (alphaZ t m n Y r) * X ^ r) := rfl
  rw [e]
  rcases j with _ | j
  · simp
  · simp only [coeff_add, coeff_C, coeff_X_mul, Fsum, finsetSum_coeff, coeff_C_mul_X_pow,
      Finset.sum_ite_eq', Finset.mem_range]
    by_cases h1 : j < r
    · simp [h1, show j + 1 ≤ r by omega, show j ≠ r by omega]
    · by_cases h2 : j = r
      · subst h2; simp
      · simp [h1, h2, show ¬ j + 1 ≤ r by omega]

theorem coeff_PK10 (r : ℕ) (j : ℕ) :
    (PK t m n Y r 1 0).coeff j =
      (if j = r then kappaZ t m n Y r else 0) + (if j = r + 1 then gammaZ t m n Y r else 0) := by
  have e : PK t m n Y r 1 0 = Polynomial.C (kappaZ t m n Y r) * X ^ r
      + Polynomial.C (gammaZ t m n Y r) * X ^ (r + 1) := rfl
  rw [e, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]

theorem coeff_PK01 (r : ℕ) (j : ℕ) :
    (PK t m n Y r 0 1).coeff j = (if j = 0 then 1 else 0) + (if j = 1 then m else 0) := by
  have e : PK t m n Y r 0 1 = 1 + Polynomial.C m * X := rfl
  rw [e, coeff_add, coeff_one, coeff_C_mul_X]

theorem coeff_PK11 (r : ℕ) (j : ℕ) :
    (PK t m n Y r 1 1).coeff j = (if j = 0 then 1 else 0) + (if j = 1 then yK m Y else 0) := by
  have e : PK t m n Y r 1 1 = 1 + Polynomial.C (yK m Y) * X := rfl
  rw [e, coeff_add, coeff_one, coeff_C_mul_X]

variable {t m n Y}

/-- The facts about `κ, α, γ` inside the window. -/
theorem window_facts (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (htn : (t, n) ≠ (1, 1)) (r : ℕ) (hr : window t m n Y r) :
    1 ≤ r ∧ 0 ≤ gs t m n Y (r + 1) ∧ alphaZ t m n Y r = m * gs t m n Y (r + 1) ∧
      gammaZ t m n Y r = yK m Y * gs t m n Y (r + 1) ∧ 0 ≤ kappaZ t m n Y r ∧
      fK t m n Y r = alphaZ t m n Y r + kappaZ t m n Y r := by
  have hr1 : 1 ≤ r := hr.1
  have hw := (window_iff t m n Y ht hm hn hY htn r hr1).1 hr
  refine ⟨hr1, hw.1, alphaZ_eq t m n Y (by omega) r hr1,
    gammaZ_eq t m n Y (by omega) (by omega) r hr1, ?_, by rw [alphaZ]; ring⟩
  rw [kappaZ_eq t m n Y (by omega) r hr1]; exact hw.2

theorem coeff_PK_nonneg (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (htn : (t, n) ≠ (1, 1)) (r : ℕ) (hr : window t m n Y r) :
    ∀ i j k, 0 ≤ (PK t m n Y r i j).coeff k := by
  obtain ⟨hr1, hG, hal, hga, hka, -⟩ := window_facts ht hm hn hY htn r hr
  have hf := fK_pos t m n Y ht hm hn hY htn
  have hy : 0 ≤ yK m Y := by simp only [yK]; positivity
  have hα : 0 ≤ alphaZ t m n Y r := by rw [hal]; positivity
  have hγ : 0 ≤ gammaZ t m n Y r := by rw [hga]; positivity
  intro i j k
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]; rw [coeff_PK00]
    have := (hf (k - 1)).le
    apply add_nonneg; apply add_nonneg
    all_goals split_ifs <;> omega
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [coeff_PK01]
    apply add_nonneg <;> split_ifs <;> omega
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [coeff_PK10]
    apply add_nonneg <;> split_ifs <;> omega
  · simp only [Fin.isValue, Fin.mk_one]; rw [coeff_PK11]
    apply add_nonneg <;> split_ifs <;> omega

/-- Theorem 3 (1). -/
theorem thmK_integral_nonneg_proof (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (htn : (t, n) ≠ (1, 1)) (r : ℕ) (hr : window t m n Y r) :
    kappaQ t m n Y r = (kappaZ t m n Y r : ℚ) ∧ alphaQ t m n Y r = (alphaZ t m n Y r : ℚ) ∧
      gammaQ t m n Y r = (gammaZ t m n Y r : ℚ) ∧
      ∀ i j k, 0 ≤ (PK t m n Y r i j).coeff k :=
  ⟨kappaQ_eq t m n Y (by omega) r hr.1, alphaQ_eq t m n Y (by omega) r hr.1,
    gammaQ_eq t m n Y (by omega) (by omega) r hr.1, coeff_PK_nonneg ht hm hn hY htn r hr⟩

/-- The chain length: `r` if `α = 0`, else `r + 1`. -/
def LK (r : ℕ) : ℕ := if gs t m n Y (r + 1) = 0 then r else r + 1

theorem polyDeg_PK (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (htn : (t, n) ≠ (1, 1)) (r : ℕ) (hr : window t m n Y r) :
    polyDeg (PK t m n Y r) = LK (t := t) (m := m) (n := n) (Y := Y) r ∧
      0 < (PK t m n Y r 0 0).coeff (LK (t := t) (m := m) (n := n) (Y := Y) r) ∧
      0 < (PK t m n Y r 1 0).coeff (LK (t := t) (m := m) (n := n) (Y := Y) r) := by
  obtain ⟨hr1, hG, hal, hga, hka, hfa⟩ := window_facts ht hm hn hY htn r hr
  have hf := fK_pos t m n Y ht hm hn hY htn
  have hy : 0 < yK m Y := by simp only [yK]; positivity
  -- top coefficients
  have htop : 0 < (PK t m n Y r 0 0).coeff (LK (t := t) (m := m) (n := n) (Y := Y) r) ∧
      0 < (PK t m n Y r 1 0).coeff (LK (t := t) (m := m) (n := n) (Y := Y) r) := by
    rw [coeff_PK00, coeff_PK10]
    unfold LK
    by_cases hG0 : gs t m n Y (r + 1) = 0
    · have ha0 : alphaZ t m n Y r = 0 := by rw [hal, hG0, mul_zero]
      have hk : 0 < kappaZ t m n Y r := by have := hf r; omega
      have := hf (r - 1)
      simp only [hG0, ite_true, show r ≠ 0 by omega, show 1 ≤ r ∧ r ≤ r from ⟨hr1, le_rfl⟩,
        show r ≠ r + 1 by omega]
      constructor <;> simp <;> omega
    · have hGp : 0 < gs t m n Y (r + 1) := lt_of_le_of_ne hG (Ne.symm hG0)
      have hα : 0 < alphaZ t m n Y r := by rw [hal]; positivity
      have hγ : 0 < gammaZ t m n Y r := by rw [hga]; positivity
      simp only [hG0, ite_false, show r + 1 ≠ 0 by omega, show ¬ (1 ≤ r + 1 ∧ r + 1 ≤ r) by omega,
        show r + 1 ≠ r by omega]
      constructor <;> simp <;> omega
  refine ⟨?_, htop⟩
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨i, j⟩ -
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hLr : r ≤ LK (t := t) (m := m) (n := n) (Y := Y) r := by unfold LK; split_ifs <;> omega
    have hN2 : LK (t := t) (m := m) (n := n) (Y := Y) r < N := hN
    have hcase : N = r + 1 → gs t m n Y (r + 1) = 0 := by
      intro h; unfold LK at hN2; split_ifs at hN2 with hh
      · exact hh
      · omega
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]; rw [coeff_PK00]
      by_cases hN1 : N = r + 1
      · have := hcase hN1; simp [hal, this, show N ≠ 0 by omega, show ¬ N ≤ r by omega]
      · simp [show N ≠ 0 by omega, show ¬ N ≤ r by omega, hN1]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [coeff_PK01]
      simp [show N ≠ 0 by omega, show N ≠ 1 by omega]
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; rw [coeff_PK10]
      by_cases hN1 : N = r + 1
      · have := hcase hN1; simp [hga, this, show N ≠ r by omega]
      · simp [show N ≠ r by omega, hN1]
    · simp only [Fin.isValue, Fin.mk_one]; rw [coeff_PK11]
      simp [show N ≠ 0 by omega, show N ≠ 1 by omega]
  · have h1 : LK (t := t) (m := m) (n := n) (Y := Y) r ≤ (PK t m n Y r 0 0).natDegree :=
      le_natDegree_of_ne_zero htop.1.ne'
    exact h1.trans (Finset.le_sup (f := fun ij : Fin 2 × Fin 2 => (PK t m n Y r ij.1 ij.2).natDegree)
      (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2))))

theorem AK_transpose : (AK t m n Y)ᵀ = Cm t m n Y := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Theorem 3 (3) and (4). -/
theorem thmK_primitive_SE_proof (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (htn : (t, n) ≠ (1, 1)) (hsq : ¬ IsSquare (t ^ 2 - 4 * dK t m n Y))
    (r : ℕ) (hr : window t m n Y r) :
    IsPrimitive (chainExpansion (PK t m n Y r)) ∧
      SEZ (AK t m n Y)ᵀ (chainExpansion (PK t m n Y r)) ∧
      IsPrimitive (chainExpansion (PK t m n Y r))ᵀ ∧
      SEZ (AK t m n Y) (chainExpansion (PK t m n Y r))ᵀ := by
  obtain ⟨hdeg, htop0, htop1⟩ := polyDeg_PK ht hm hn hY htn r hr
  have hr1 : 1 ≤ r := hr.1
  set P := PK t m n Y r with hPdef
  have hnn := coeff_PK_nonneg ht hm hn hY htn r hr
  have hprim : IsPrimitive (chainExpansion P) := by
    unfold chainExpansion
    apply chain_isPrimitive P (polyDeg P) hnn
    · rw [coeff_PK01]; simp
    · rw [coeff_PK11]; simp
    · rw [hdeg]; exact htop0
    · rw [hdeg]; exact htop1
  have hLe : ∀ i j, (P i j).natDegree ≤ polyDeg P := fun i j =>
    Finset.le_sup (f := fun ij : Fin 2 × Fin 2 => (P ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j))
  have hL1 : 1 ≤ polyDeg P := by
    rw [hdeg]; unfold LK; split_ifs <;> omega
  have hdet := thmK_det_proof t m n Y hm hY r hr1
  have hDpos : 0 < t ^ 2 - 4 * dK t m n Y := by
    simp only [dK]
    have : 0 < n * Y := mul_pos (by omega) (by omega)
    have : 0 < t * m := mul_pos (by omega) (by omega)
    nlinarith
  have hSE : SEZ (Cm t m n Y) (chainMatrix P (polyDeg P)) :=
    chain_SEZ P (polyDeg P) t m n Y hLe hL1 rfl rfl hdet (by omega) (by omega) (by omega)
      hsq hDpos
  have hSE' : SEZ (AK t m n Y)ᵀ (chainExpansion P) := by
    rw [AK_transpose]; exact hSE
  refine ⟨hprim, hSE', hprim.transpose, ?_⟩
  have := hSE'.transpose
  rwa [Matrix.transpose_transpose] at this

end

/-! ### The main theorem -/

theorem main_of_trace_disc_proof (A : Matrix (Fin 2) (Fin 2) ℤ) (ht : 1 ≤ A.trace)
    (hD : 0 < A.trace ^ 2 - 4 * A.det) (hsq : ¬ IsSquare (A.trace ^ 2 - 4 * A.det)) :
    ∃ N : ℕ, 0 < N ∧ ∃ B : Matrix (Fin N) (Fin N) ℤ, IsPrimitive B ∧ SEZ A B := by
  rcases lt_trichotomy A.det 0 with hd | hd | hd
  · obtain ⟨A', hsim, hcase⟩ := reduction_detneg_proof A ht hD hsq hd
    rcases hcase with hp | ⟨m, n, Y, hm, hn, hY, htn, rfl⟩
    · exact ⟨2, by norm_num, A', hp, hsim.SEZ⟩
    · set t := A.trace
      have hdetK : dK t m n Y = A.det := by
        have := hsim.trace_det.2
        rw [Matrix.det_fin_two_of] at this
        simp only [dK]; linarith
      have hsqK : ¬ IsSquare (t ^ 2 - 4 * dK t m n Y) := by rw [hdetK]; exact hsq
      obtain ⟨r₀, hr₀⟩ := window_eventually_proof t m n Y ht hm hn hY htn
      obtain ⟨-, -, hprimT, hSET⟩ :=
        thmK_primitive_SE_proof ht hm hn hY htn hsqK r₀ (hr₀ r₀ le_rfl)
      have hA : SEZ A (chainExpansion (PK t m n Y r₀))ᵀ := hsim.SEZ.trans hSET
      set κ := Fin 2 × Fin (polyDeg (PK t m n Y r₀) + 1)
      let e := Fintype.equivFin κ
      refine ⟨Fintype.card κ, Fintype.card_pos, Matrix.reindex e e _,
        hprimT.reindex e, hA.reindex_right e⟩
  · exfalso; apply hsq; exact ⟨A.trace, by rw [hd]; ring⟩
  · obtain ⟨A', hsim, hpos⟩ := main_detpos_proof A ht hD hsq hd
    refine ⟨2, by norm_num, A', ⟨fun i j => (hpos i j).le, 1, le_rfl, ?_⟩, hsim.SEZ⟩
    intro i j; rw [pow_one]; exact hpos i j

theorem main_proof (A : Matrix (Fin 2) (Fin 2) ℤ) (hirr : HasIrrationalEigenvalues A)
    (hspec : SpectralConjectureConditions (nonzeroSpectrum A)) :
    ∃ N : ℕ, 0 < N ∧ ∃ B : Matrix (Fin N) (Fin N) ℤ, IsPrimitive B ∧ SEZ A B := by
  obtain ⟨ht, hD, hsq⟩ := hypotheses_reduce_proof A hirr hspec.1
  exact main_of_trace_disc_proof A ht hD hsq

end BS2x2
