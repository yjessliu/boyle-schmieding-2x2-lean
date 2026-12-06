import BS2x2.Glue

/-!
# Reduction (entry Proposition 4, the parts that are used)

Every `2×2` integer matrix with positive non-square discriminant is similar over `ℤ` to a matrix
whose two off-diagonal entries are `≥ 1` (descent on `|b| + |c|`, a form of Gauss reduction).
-/

open Matrix

namespace BS2x2

theorem sim_flip (a b c e : ℤ) : SimZ !![a, b; c, e] !![a, -b; -c, e] := by
  refine ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp

theorem sim_swap (a b c e : ℤ) : SimZ !![a, b; c, e] !![e, c; b, a] := by
  refine ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp

theorem sim_shear (a b c e k : ℤ) :
    SimZ !![a, b; c, e] !![a - k * c, b + k * (a - e) - k ^ 2 * c; c, e + k * c] := by
  refine ⟨!![1, k; 0, 1], !![1, -k; 0, 1], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The descent. -/
theorem exists_offdiag_pos_aux (D : ℤ) (hDpos : 0 < D) (hsq : ¬ IsSquare D) (N : ℕ) :
    ∀ a b c e : ℤ, (a - e) ^ 2 + 4 * b * c = D → b.natAbs + c.natAbs ≤ N →
      ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, SimZ !![a, b; c, e] A' ∧ 1 ≤ A' 0 1 ∧ 1 ≤ A' 1 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a b c e hD hN
  have hc0 : c ≠ 0 := by
    rintro rfl; exact hsq ⟨a - e, by rw [← hD]; ring⟩
  have hb0 : b ≠ 0 := by
    rintro rfl; exact hsq ⟨a - e, by rw [← hD]; ring⟩
  -- Step 1: the good case `b c > 0`.
  have good : ∀ a b c e : ℤ, 0 < b * c →
      ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, SimZ !![a, b; c, e] A' ∧ 1 ≤ A' 0 1 ∧ 1 ≤ A' 1 0 := by
    intro a b c e hbc
    rcases lt_or_gt_of_ne (show c ≠ 0 by rintro rfl; simp at hbc) with hc | hc
    · have hb : b < 0 := by nlinarith
      exact ⟨_, sim_flip a b c e, by simp; omega, by simp; omega⟩
    · have hb : 0 < b := by nlinarith
      exact ⟨_, SimZ.refl _, by simp; omega, by simp; omega⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hb0 hc0) with hbc | hbc
  swap
  · exact good a b c e hbc
  -- Step 2: `b c < 0`.  Normal form `c > 0`, `b < 0`, `c ≤ -b`.
  have core : ∀ a b c e : ℤ, (a - e) ^ 2 + 4 * b * c = D → 0 < c → b < 0 → c ≤ -b →
      b.natAbs + c.natAbs ≤ N →
      ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, SimZ !![a, b; c, e] A' ∧ 1 ≤ A' 0 1 ∧ 1 ≤ A' 1 0 := by
    intro a b c e hD hc hb hcb hN
    set k := (a - e + c) / (2 * c) with hk
    have h2c : 0 < 2 * c := by omega
    have hk1 : 2 * c * k ≤ a - e + c := Int.mul_ediv_self_le (by omega)
    have hk2 : a - e + c < 2 * c * k + 2 * c := by
      have := Int.lt_mul_ediv_self_add (x := a - e + c) h2c; linarith
    set b' := b + k * (a - e) - k ^ 2 * c with hb'
    have hD' : ((a - k * c) - (e + k * c)) ^ 2 + 4 * b' * c = D := by rw [← hD, hb']; ring
    obtain ⟨A', hA', h1, h2⟩ : ∃ A' : Matrix (Fin 2) (Fin 2) ℤ,
        SimZ !![a - k * c, b'; c, e + k * c] A' ∧ 1 ≤ A' 0 1 ∧ 1 ≤ A' 1 0 := by
      have hb'0 : b' ≠ 0 := by
        intro h0; rw [h0] at hD'; exact hsq ⟨a - k * c - (e + k * c), by rw [← hD']; ring⟩
      rcases lt_or_gt_of_ne hb'0 with hneg | hpos
      · -- `4 |b'| c = δ'² - D < δ'² ≤ c²`, so `|b'| < c ≤ |b|`.
        have hδ : ((a - k * c) - (e + k * c)) ^ 2 ≤ c ^ 2 := by
          have h3 : -c ≤ (a - k * c) - (e + k * c) := by linarith
          have h4 : (a - k * c) - (e + k * c) ≤ c := by linarith
          nlinarith
        have hlt : -b' < c := by nlinarith
        have := ih (b'.natAbs + c.natAbs) (by omega) (a - k * c) b' c (e + k * c) hD' le_rfl
        exact this
      · exact good _ _ _ _ (by positivity)
    exact ⟨A', (sim_shear a b c e k).trans hA', h1, h2⟩
  rcases lt_or_gt_of_ne hc0 with hc | hc
  · -- flip first
    have hb : 0 < b := by nlinarith
    obtain ⟨A', hA', h1, h2⟩ : ∃ A' : Matrix (Fin 2) (Fin 2) ℤ,
        SimZ !![a, -b; -c, e] A' ∧ 1 ≤ A' 0 1 ∧ 1 ≤ A' 1 0 := by
      rcases le_or_gt (-c) b with hcb | hcb
      · exact core a (-b) (-c) e (by rw [← hD]; ring) (by omega) (by omega) (by omega)
          (by omega)
      · -- swap then flip
        obtain ⟨A'', hA'', h1, h2⟩ := core e (c) (b) a (by rw [← hD]; ring) hb hc (by omega)
          (by omega)
        refine ⟨A'', ?_, h1, h2⟩
        have := (sim_swap a (-b) (-c) e).trans (sim_flip e (-c) (-b) a)
        simp only [neg_neg] at this
        exact this.trans hA''
    exact ⟨A', (sim_flip a b c e).trans hA', h1, h2⟩
  · have hb : b < 0 := by nlinarith
    rcases le_or_gt c (-b) with hcb | hcb
    · exact core a b c e hD hc hb hcb hN
    · obtain ⟨A'', hA'', h1, h2⟩ := core e (-c) (-b) a (by rw [← hD]; ring) (by omega)
        (by omega) (by omega) (by omega)
      exact ⟨A'', ((sim_swap a b c e).trans (sim_flip e c b a)).trans hA'', h1, h2⟩

theorem disc_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A.trace ^ 2 - 4 * A.det = (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]; ring

theorem exists_offdiag_pos (A : Matrix (Fin 2) (Fin 2) ℤ) (hD : 0 < A.trace ^ 2 - 4 * A.det)
    (hsq : ¬ IsSquare (A.trace ^ 2 - 4 * A.det)) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, SimZ A A' ∧ 1 ≤ A' 0 1 ∧ 1 ≤ A' 1 0 := by
  have h := exists_offdiag_pos_aux _ hD hsq _ (A 0 0) (A 0 1) (A 1 0) (A 1 1)
    (disc_fin_two A).symm le_rfl
  rwa [← Matrix.eta_fin_two A] at h

/-- Similarity preserves trace and determinant. -/
theorem SimZ.trace_det {A B : Matrix (Fin 2) (Fin 2) ℤ} (h : SimZ A B) :
    B.trace = A.trace ∧ B.det = A.det := by
  obtain ⟨P, Q, hPQ, rfl⟩ := h
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Q.det), mul_assoc, ← Matrix.det_mul, hQP]
    simp

/-- A nonnegative `2×2` matrix with off-diagonal entries `≥ 1` and trace `≥ 1` is primitive. -/
theorem isPrimitive_two (a b c e : ℤ) (ha : 0 ≤ a) (he : 0 ≤ e) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ht : 1 ≤ a + e) : IsPrimitive !![a, b; c, e] := by
  refine ⟨?_, 2, by norm_num, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  · intro i j
    rw [pow_two]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> nlinarith

theorem main_detpos_proof (A : Matrix (Fin 2) (Fin 2) ℤ) (ht : 1 ≤ A.trace)
    (hD : 0 < A.trace ^ 2 - 4 * A.det) (hsq : ¬ IsSquare (A.trace ^ 2 - 4 * A.det))
    (hd : 0 < A.det) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, SimZ A A' ∧ ∀ i j, 0 < A' i j := by
  obtain ⟨A', hA', h1, h2⟩ := exists_offdiag_pos A hD hsq
  obtain ⟨htr, hdet⟩ := hA'.trace_det
  refine ⟨A', hA', ?_⟩
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  have hae : 0 < A' 0 0 * A' 1 1 := by nlinarith
  have h00 : 0 < A' 0 0 := by
    by_contra h; push_neg at h
    have : A' 1 1 < 0 := by
      rcases eq_or_lt_of_le h with h | h
      · rw [h] at hae; simp at hae
      · nlinarith
    linarith
  have h11 : 0 < A' 1 1 := by nlinarith
  intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega

/-- The companion step: `!![p, q; 1, e]` is similar to `!![0, -(pe - q); 1, p + e]`. -/
theorem sim_companion (p q e : ℤ) : SimZ !![p, q; 1, e] !![0, -(p * e - q); 1, p + e] := by
  refine ⟨!![1, p; 0, 1], !![1, -p; 0, 1], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem reduction_detneg_proof (A : Matrix (Fin 2) (Fin 2) ℤ) (ht : 1 ≤ A.trace)
    (hD : 0 < A.trace ^ 2 - 4 * A.det) (hsq : ¬ IsSquare (A.trace ^ 2 - 4 * A.det))
    (hd : A.det < 0) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, SimZ A A' ∧
      (IsPrimitive A' ∨
        ∃ m n Y : ℤ, 1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ Y ∧ (A.trace, n) ≠ (1, 1) ∧
          A' = !![-m, Y; n, A.trace + m]) := by
  obtain ⟨A₁, hA₁, h1, h2⟩ := exists_offdiag_pos A hD hsq
  obtain ⟨htr, hdet⟩ := hA₁.trace_det
  rw [Matrix.eta_fin_two A₁] at hA₁
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  set a := A₁ 0 0; set b := A₁ 0 1; set c := A₁ 1 0; set e := A₁ 1 1
  -- Handle the shape `!![p, Y; n, e']` with `p < 0`, `n, Y ≥ 1`.
  have shape : ∀ p Y n e' : ℤ, SimZ A !![p, Y; n, e'] → p < 0 → 1 ≤ n → 1 ≤ Y →
      p + e' = A.trace → p * e' - Y * n = A.det →
      ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, SimZ A A' ∧
      (IsPrimitive A' ∨
        ∃ m n Y : ℤ, 1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ Y ∧ (A.trace, n) ≠ (1, 1) ∧
          A' = !![-m, Y; n, A.trace + m]) := by
    intro p Y n e' hs hp hn hY htr' hdet'
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨_, hs.trans (sim_companion p Y e'), Or.inl ?_⟩
      have := isPrimitive_two 0 (-(p * e' - Y)) 1 (p + e') le_rfl (by omega) (by
        have : p * e' - Y * 1 = A.det := hdet'; omega) le_rfl (by omega)
      exact this
    · refine ⟨_, hs, Or.inr ⟨-p, n, Y, by omega, hn, hY, ?_, ?_⟩⟩
      · intro h; simp only [Prod.mk.injEq] at h; exact hn1 h.2
      · rw [neg_neg, ← htr']; congr 1; ring
  by_cases ha : a < 0
  · exact shape a b c e hA₁ ha h2 h1 htr hdet
  by_cases he : e < 0
  · exact shape e c b a (hA₁.trans (sim_swap a b c e)) he h1 h2 (by omega) (by linarith)
  push_neg at ha he
  exact ⟨_, hA₁, Or.inl (isPrimitive_two a b c e ha he h1 h2 (by omega))⟩

end BS2x2
