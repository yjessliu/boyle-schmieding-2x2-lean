import BS2x2.ChainSum

/-!
# The explicit certificate `R`, `S`: the intertwining equations `B R = R C`, `S B = C S`

Hypotheses on the polynomial matrix `P` (degree `≤ L`, `L ≥ 1`):
`P 0 1 = 1 + m X`, `P 1 1 = 1 + y X` (`y = m² + m + Y`) and
`det (I - X P) = 1 - t X + d X²` (`d = -(nY + m² + tm)`).
`C = !![-m, n; Y, t+m]` (the transpose of the entry's `A`).
-/

open Matrix Polynomial

namespace BS2x2

/-- `C = Aᵀ = !![-m, n; Y, t+m]`. -/
def Cm (t m n Y : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![-m, n; Y, t + m]

/-- `χ = X² - tX + d`. -/
noncomputable def chiP (t d : ℤ) : ℤ[X] := X ^ 2 - Polynomial.C t * X + Polynomial.C d

/-- Closed form `T i j h = δ X^h - Σ_{g<h} p_g X^{h-1-g}`. -/
theorem Tp_closed (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (i j : Fin 2) (h : ℕ) :
    Tp P i j h = Polynomial.C (if i = j then 1 else 0) * X ^ h -
      ∑ g ∈ Finset.range h, Polynomial.C ((P i j).coeff g) * X ^ (h - 1 - g) := by
  induction h with
  | zero => simp [Tp_zero]
  | succ h ih =>
    rw [Tp_succ, ih, Finset.sum_range_succ, mul_sub, Finset.mul_sum]
    have : ∀ g ∈ Finset.range h, X * (Polynomial.C ((P i j).coeff g) * X ^ (h - 1 - g)) =
        Polynomial.C ((P i j).coeff g) * X ^ (h + 1 - 1 - g) := by
      intro g hg
      rw [Finset.mem_range] at hg
      rw [show h + 1 - 1 - g = (h - 1 - g) + 1 by omega, pow_succ]; ring
    rw [Finset.sum_congr rfl this, show h + 1 - 1 - h = 0 by omega, pow_zero, mul_one, pow_succ]
    ring

section Cert

variable (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (L : ℕ) (t m n Y : ℤ)

local notation "ev" => Polynomial.aeval (R := ℤ) (Cm t m n Y)

/-- The quotient `h = Q₀₀ div (X + m)`. -/
noncomputable def hq : ℤ[X] := Qp P L 0 0 /ₘ (X - Polynomial.C (-m))

/-- The row vectors `ρ₀ = (0,1) C^L`, `ρ₁ = (0,1) C h(C) + (-m)^{L+1} (1,0) C`. -/
noncomputable def rho : Fin 2 → Fin 2 → ℤ :=
  ![![0, 1] ᵥ* ev (X ^ L),
    ![0, 1] ᵥ* ev (X * hq P L m) + ((-m) ^ (L + 1)) • (![1, 0] ᵥ* ev X)]

/-- The column vectors `σ₀ = (n-1, t-1)ᵀ`, `σ₁ = (0,1)ᵀ`. -/
def sigma : Fin 2 → Fin 2 → ℤ := ![![n - 1, t - 1], ![0, 1]]

/-- Rows of `R`: `R_{(i,h)} = Σ_j ρ_j T_{ij}(C)`. -/
noncomputable def RR (i : Fin 2) (h : ℕ) : Fin 2 → ℤ :=
  ∑ j : Fin 2, rho P L t m n Y j ᵥ* ev (Tp P i j h)

/-- Columns of `S`: `S_{(i,h)} = C^{L-h} σ_i`. -/
def SS (i : Fin 2) (h : ℕ) : Fin 2 → ℤ := (Cm t m n Y ^ (L - h)) *ᵥ sigma t n i

noncomputable def Rcert : Matrix (Fin 2 × Fin (L + 1)) (Fin 2) ℤ :=
  fun v k => RR P L t m n Y v.1 v.2 k

def Scert : Matrix (Fin 2) (Fin 2 × Fin (L + 1)) ℤ := fun k v => SS L t m n Y v.1 v.2 k

/-! ### Small facts about `C` -/

theorem ev_C (c : ℤ) : ev (Polynomial.C c) = !![c, 0; 0, c] := by
  rw [aeval_C]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]

theorem ev_X_add : ev (X + Polynomial.C m) = !![0, n; Y, t + 2 * m] := by
  rw [map_add, aeval_X, ev_C]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Cm] <;> ring

theorem ev_chi : ev (chiP t (dK t m n Y)) = 0 := by
  simp only [chiP, map_add, map_sub, map_mul, map_pow, aeval_X, ev_C]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Cm, pow_two, Matrix.mul_fin_two, dK] <;> ring

theorem rowmul (v : Fin 2 → ℤ) (a b : ℤ[X]) : (v ᵥ* ev a) ᵥ* ev b = v ᵥ* ev (a * b) := by
  rw [Matrix.vecMul_vecMul, map_mul]

theorem rowadd (v : Fin 2 → ℤ) (a b : ℤ[X]) : v ᵥ* ev a + v ᵥ* ev b = v ᵥ* ev (a + b) := by
  rw [map_add, Matrix.vecMul_add]

theorem rowsmul (v : Fin 2 → ℤ) (c : ℤ) (a : ℤ[X]) :
    c • (v ᵥ* ev a) = v ᵥ* ev (Polynomial.C c * a) := by
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.vecMul_smul]

theorem colmul (a b : ℤ[X]) (v : Fin 2 → ℤ) : ev a *ᵥ (ev b *ᵥ v) = ev (a * b) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, map_mul]

theorem coladd (a b : ℤ[X]) (v : Fin 2 → ℤ) : ev a *ᵥ v + ev b *ᵥ v = ev (a + b) *ᵥ v := by
  rw [map_add, Matrix.add_mulVec]

theorem colsub (a b : ℤ[X]) (v : Fin 2 → ℤ) : ev a *ᵥ v - ev b *ᵥ v = ev (a - b) *ᵥ v := by
  rw [map_sub, Matrix.sub_mulVec]

theorem colsmul (c : ℤ) (a : ℤ[X]) (v : Fin 2 → ℤ) :
    c • (ev a *ᵥ v) = ev (Polynomial.C c * a) *ᵥ v := by
  rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mulVec]

theorem e1_vecMul (p : ℤ[X]) :
    ![1, 0] ᵥ* ev ((X + Polynomial.C m) * p) = n • (![0, 1] ᵥ* ev p) := by
  rw [map_mul, ← Matrix.vecMul_vecMul]
  have : ![(1 : ℤ), 0] ᵥ* ev (X + Polynomial.C m) = n • ![0, 1] := by
    rw [ev_X_add]
    ext k; fin_cases k <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [this, Matrix.smul_vecMul]

theorem mulVec_e1 (p : ℤ[X]) :
    ev (p * (X + Polynomial.C m)) *ᵥ ![1, 0] = Y • (ev p *ᵥ ![0, 1]) := by
  rw [map_mul, ← Matrix.mulVec_mulVec]
  have : ev (X + Polynomial.C m) *ᵥ ![(1 : ℤ), 0] = Y • ![0, 1] := by
    rw [ev_X_add]
    ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [this, Matrix.mulVec_smul]

/-- A row vector killed by a matrix of nonzero determinant is zero. -/
theorem vecMul_eq_zero_of_det {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0) {v : Fin 2 → ℤ}
    (h : v ᵥ* M = 0) : v = 0 := by
  have : v ᵥ* (M * M.adjugate) = 0 := by rw [← Matrix.vecMul_vecMul, h, Matrix.zero_vecMul]
  rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at this
  ext k
  have := congrFun this k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left hM

theorem mulVec_eq_zero_of_det {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det ≠ 0) {v : Fin 2 → ℤ}
    (h : M *ᵥ v = 0) : v = 0 := by
  have : (M.adjugate * M) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at this
  ext k
  have := congrFun this k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  exact (mul_eq_zero.1 this).resolve_left hM

theorem det_ev_X_add (hn : n ≠ 0) (hY : Y ≠ 0) : (ev (X + Polynomial.C m)).det ≠ 0 := by
  rw [ev_X_add, Matrix.det_fin_two_of]
  intro h
  exact mul_ne_zero hn hY (by linarith)

theorem det_Cm (hd : dK t m n Y ≠ 0) : (Cm t m n Y).det ≠ 0 := by
  rw [Cm, Matrix.det_fin_two_of]
  intro h; apply hd; simp only [dK]; linarith

theorem det_ev_X_pow (hd : dK t m n Y ≠ 0) (k : ℕ) : (ev (X ^ k)).det ≠ 0 := by
  rw [map_pow, aeval_X, Matrix.det_pow]
  exact pow_ne_zero _ (det_Cm t m n Y hd)

/-! ### The specific shape of `Q₀₁`, `Q₁₁` and the value `Q₀₀(-m)` -/

variable (hdeg : ∀ i j, (P i j).natDegree ≤ L) (hL : 1 ≤ L)
  (hP01 : P 0 1 = 1 + Polynomial.C m * X) (hP11 : P 1 1 = 1 + Polynomial.C (yK m Y) * X)
  (hdet : (1 - (X : ℤ[X]) • P).det =
    1 - Polynomial.C t * X + Polynomial.C (dK t m n Y) * X ^ 2)

include hdeg hL hP01 in
theorem Q01_eq : Qp P L 0 1 = -(X ^ (L - 1) * (X + Polynomial.C m)) := by
  rw [Qp_eq_reflect P L hdeg, Up, hP01]
  have e : Polynomial.C (if (0 : Fin 2) = 1 then (1 : ℤ) else 0) - X * (1 + Polynomial.C m * X) =
      -(Polynomial.C 1 * X ^ 1 + Polynomial.C m * X ^ 2) := by simp; ring
  rw [e, reflect_neg, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow, revAt_le (by omega),
    revAt_le (by omega)]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [show L' + 1 + 1 - 1 = L' + 1 by omega, show L' + 1 + 1 - 2 = L' by omega,
    show L' + 1 - 1 = L' by omega]
  simp; ring

include hdeg hL hP11 in
theorem Q11_eq : Qp P L 1 1 = X ^ (L - 1) * (X ^ 2 - X - Polynomial.C (yK m Y)) := by
  rw [Qp_eq_reflect P L hdeg, Up, hP11]
  have e : Polynomial.C (if (1 : Fin 2) = 1 then (1 : ℤ) else 0) -
      X * (1 + Polynomial.C (yK m Y) * X) =
      Polynomial.C 1 * X ^ 0 - (Polynomial.C 1 * X ^ 1 + Polynomial.C (yK m Y) * X ^ 2) := by
    simp; ring
  rw [e, reflect_sub, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
    revAt_le (by omega), revAt_le (by omega), revAt_le (by omega)]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [show L' + 1 + 1 - 0 = L' + 2 by omega, show L' + 1 + 1 - 1 = L' + 1 by omega,
    show L' + 1 + 1 - 2 = L' by omega, show L' + 1 - 1 = L' by omega]
  simp; ring

include hdeg hdet in
theorem detQ_eq' : detQ P L = X ^ (2 * L) * chiP t (dK t m n Y) :=
  detQ_eq P L hdeg t (dK t m n Y) hdet

include hdeg hL hP01 hP11 hdet in
theorem Q00_eval (hm : m ≠ 0) (hY : Y ≠ 0) :
    (Qp P L 0 0).eval (-m) = n * (-m) ^ (L + 1) := by
  have h := congrArg (Polynomial.eval (-m)) (detQ_eq' P L t m n Y hdeg hdet)
  rw [detQ, Q01_eq P L m hdeg hL hP01, Q11_eq P L m Y hdeg hL hP11] at h
  simp only [eval_sub, eval_mul, eval_neg, eval_pow, eval_X, eval_C, eval_add, chiP, dK, yK] at h
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  simp only [show L' + 1 - 1 = L' by omega] at h
  have hm' : (-m) ^ L' ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hm)
  have : (-m) ^ L' * Y * ((Qp P (L' + 1) 0 0).eval (-m) - n * (-m) ^ (L' + 1 + 1)) = 0 := by
    linear_combination (-1 : ℤ) * h
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hm'
    · exact absurd h2 hY
  · linarith

include hdeg hL hP01 hP11 hdet in
theorem Q00_split (hm : m ≠ 0) (hY : Y ≠ 0) :
    Qp P L 0 0 = Polynomial.C (n * (-m) ^ (L + 1)) + (X + Polynomial.C m) * hq P L m := by
  have h := modByMonic_add_div (Qp P L 0 0) (X - Polynomial.C (-m))
  rw [modByMonic_X_sub_C_eq_C_eval, Q00_eval P L t m n Y hdeg hL hP01 hP11 hdet hm hY] at h
  rw [hq]; simp only [map_neg, sub_neg_eq_add] at h ⊢
  exact h.symm

/-! ### Condition (a): `Σ_j ρ_j Q_{ij}(C) = 0` -/

include hdeg hL hP01 hP11 hdet in
theorem cond_a (hm : m ≠ 0) (hn : n ≠ 0) (hY : Y ≠ 0) (i : Fin 2) :
    ∑ j : Fin 2, rho P L t m n Y j ᵥ* ev (Qp P L i j) = 0 := by
  have hsplit := Q00_split P L t m n Y hdeg hL hP01 hP11 hdet hm hY
  have hQ01 := Q01_eq P L m hdeg hL hP01
  have hdQ := detQ_eq' P L t m n Y hdeg hdet
  rw [Fin.sum_univ_two]
  simp only [rho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  simp only [show L' + 1 - 1 = L' by omega] at hQ01
  fin_cases i
  · -- `i = 0`
    simp only [Fin.zero_eta]
    rw [Matrix.add_vecMul, Matrix.smul_vecMul, rowmul, rowmul, rowmul,
      show X * Qp P (L' + 1) 0 1 = (X + Polynomial.C m) * (-X ^ (L' + 1)) by rw [hQ01]; ring,
      e1_vecMul, smul_smul, rowsmul, rowadd, rowadd]
    refine (congrArg (fun p : ℤ[X] => (![0, 1] : Fin 2 → ℤ) ᵥ* ev p)
      (?_ : _ = (0 : ℤ[X]))).trans (by simp)
    rw [hsplit, hQ01]; push_cast; ring
  · -- `i = 1`: multiply by `C + m` (nonzero determinant)
    simp only [Fin.mk_one]
    apply vecMul_eq_zero_of_det (det_ev_X_add t m n Y hn hY)
    simp only [Matrix.add_vecMul, Matrix.smul_vecMul, rowmul]
    rw [show X * Qp P (L' + 1) 1 1 * (X + Polynomial.C m) =
        (X + Polynomial.C m) * (X * Qp P (L' + 1) 1 1) by ring,
      e1_vecMul, smul_smul, rowsmul, rowadd, rowadd]
    refine (congrArg (fun p : ℤ[X] => (![0, 1] : Fin 2 → ℤ) ᵥ* ev p)
      (?_ : _ = X ^ (2 * (L' + 1) + 1) * chiP t (dK t m n Y))).trans
      (by rw [map_mul, ev_chi, mul_zero, Matrix.vecMul_zero])
    rw [show X ^ (2 * (L' + 1) + 1) * chiP t (dK t m n Y) = X * detQ P (L' + 1) by rw [hdQ]; ring,
      detQ, hQ01, hsplit]
    simp only [map_mul, map_pow, map_neg, map_add, map_one]; ring

/-! ### Condition (b): `Σ_i Q_{ij}(C) σ_i = 0` -/

theorem sigma0_eq : sigma t n 0 = ev (X - Polynomial.C (m + 1)) *ᵥ ![0, 1] - ![1, 0] := by
  rw [map_sub, aeval_X, ev_C]
  ext k; fin_cases k <;> simp [sigma, Cm, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

include hdeg hL hP01 hP11 hdet in
theorem cond_b (hd : dK t m n Y ≠ 0) (hn : n ≠ 0) (hY : Y ≠ 0) (j : Fin 2) :
    ∑ i : Fin 2, ev (Qp P L i j) *ᵥ sigma t n i = 0 := by
  have hQ01 := Q01_eq P L m hdeg hL hP01
  have hQ11 := Q11_eq P L m Y hdeg hL hP11
  have hdQ := detQ_eq' P L t m n Y hdeg hdet
  rw [Fin.sum_univ_two, sigma0_eq t m n Y]
  have hs1 : sigma t n 1 = ![0, 1] := rfl
  rw [hs1]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  simp only [show L' + 1 - 1 = L' by omega] at hQ01 hQ11
  fin_cases j
  · simp only [Fin.zero_eta]
    have hdetM : (ev (X ^ L' * (X + Polynomial.C m))).det ≠ 0 := by
      rw [map_mul, Matrix.det_mul]
      exact mul_ne_zero (det_ev_X_pow t m n Y hd L') (det_ev_X_add t m n Y hn hY)
    apply mulVec_eq_zero_of_det hdetM
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, colmul]
    rw [show X ^ L' * (X + Polynomial.C m) * Qp P (L' + 1) 0 0 =
        (X ^ L' * Qp P (L' + 1) 0 0) * (X + Polynomial.C m) by ring,
      mulVec_e1, colsmul, colsub, coladd]
    refine (congrArg (fun p : ℤ[X] => ev p *ᵥ (![0, 1] : Fin 2 → ℤ))
      (?_ : _ = X ^ (2 * (L' + 1)) * chiP t (dK t m n Y))).trans
      (by rw [map_mul, ev_chi, mul_zero, Matrix.zero_mulVec])
    rw [← hdQ, detQ, hQ01, hQ11]; simp only [yK, map_mul, map_pow, map_neg, map_add, map_one]
    ring
  · simp only [Fin.mk_one]
    rw [Matrix.mulVec_sub, colmul,
      show ev (Qp P (L' + 1) 0 1) *ᵥ ![1, 0] = Y • (ev (-X ^ L') *ᵥ ![0, 1]) by
        rw [hQ01, show -(X ^ L' * (X + Polynomial.C m)) = (-X ^ L') * (X + Polynomial.C m) by ring,
          mulVec_e1],
      colsmul, colsub, coladd]
    refine (congrArg (fun p : ℤ[X] => ev p *ᵥ (![0, 1] : Fin 2 → ℤ))
      (?_ : _ = (0 : ℤ[X]))).trans (by simp)
    rw [hQ01, hQ11]; simp only [yK, map_mul, map_pow, map_neg, map_add, map_one]; ring

end Cert

end BS2x2
