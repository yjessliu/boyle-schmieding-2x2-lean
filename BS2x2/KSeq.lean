import BS2x2.Statement

/-!
# Theorem 3: the sequences `f`, `G`, integrality of `κ, α, γ`, and the window
-/

namespace BS2x2

section
variable (t m n Y : ℤ)

/-- `G₀ = n-1`, `G₁ = t-1-m(n-1)`, `G_{k+2} = G_{k+1} + y G_k`. -/
def gs : ℕ → ℤ
  | 0 => n - 1
  | 1 => t - 1 - m * (n - 1)
  | k + 2 => gs (k + 1) + yK m Y * gs k

theorem gs_succ_succ (k : ℕ) : gs t m n Y (k + 2) = gs t m n Y (k + 1) + yK m Y * gs t m n Y k :=
  rfl

theorem fK_succ_succ (k : ℕ) :
    fK t m n Y (k + 2) = fK t m n Y (k + 1) + yK m Y * fK t m n Y k := rfl

/-- `Y G_{r+1} = y f_{r-1} - m f_r` for `r ≥ 1`. -/
theorem Y_gs (r : ℕ) (hr : 1 ≤ r) :
    Y * gs t m n Y (r + 1) = yK m Y * fK t m n Y (r - 1) - m * fK t m n Y r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r, hr with
    | 1, _ => simp [gs, fK, yK]; ring
    | 2, _ => simp [gs, fK, yK]; ring
    | k + 3, _ =>
      have h1 := ih (k + 2) (by omega) (by omega)
      have h2 := ih (k + 1) (by omega) (by omega)
      simp only [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
        show k + 2 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at h1 h2
      have e1 : gs t m n Y (k + 3 + 1) = gs t m n Y (k + 3) + yK m Y * gs t m n Y (k + 2) := rfl
      have e2 : fK t m n Y (k + 3) = fK t m n Y (k + 2) + yK m Y * fK t m n Y (k + 1) := rfl
      have e3 : fK t m n Y (k + 2) = fK t m n Y (k + 1) + yK m Y * fK t m n Y k := rfl
      rw [show k + 3 - 1 = k + 2 by omega, e1]
      linear_combination h1 + yK m Y * h2 + m * e2 - yK m Y * e3

/-- The numerator of `κ` is `Y G_{r+2}`. -/
theorem kappa_num (r : ℕ) (hr : 1 ≤ r) :
    (yK m Y - m) * fK t m n Y r - m * yK m Y * fK t m n Y (r - 1) = Y * gs t m n Y (r + 2) := by
  have h := Y_gs t m n Y (r + 1) (by omega)
  simp only [show r + 1 - 1 = r by omega] at h
  rw [show r + 1 + 1 = r + 2 by omega] at h
  rw [h]
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [show r' + 1 + 1 = r' + 2 by omega, fK_succ_succ]
  simp only [show r' + 1 - 1 = r' by omega]
  ring

theorem kappaZ_eq (hY : Y ≠ 0) (r : ℕ) (hr : 1 ≤ r) : kappaZ t m n Y r = gs t m n Y (r + 2) := by
  rw [kappaZ, kappa_num t m n Y r hr, Int.mul_ediv_cancel_left _ hY]

theorem alphaZ_eq (hY : Y ≠ 0) (r : ℕ) (hr : 1 ≤ r) :
    alphaZ t m n Y r = m * gs t m n Y (r + 1) := by
  rw [alphaZ, kappaZ_eq t m n Y hY r hr]
  apply mul_left_cancel₀ hY
  have h1 := kappa_num t m n Y r hr
  have h2 := Y_gs t m n Y r hr
  simp only [yK] at h1 h2 ⊢
  linear_combination h1 - m * h2

theorem gammaZ_eq (hY : Y ≠ 0) (hm : m ≠ 0) (r : ℕ) (hr : 1 ≤ r) :
    gammaZ t m n Y r = yK m Y * gs t m n Y (r + 1) := by
  rw [gammaZ, alphaZ_eq t m n Y hY r hr, show yK m Y * (m * gs t m n Y (r + 1)) =
    m * (yK m Y * gs t m n Y (r + 1)) by ring, Int.mul_ediv_cancel_left _ hm]

theorem kappaQ_eq (hY : Y ≠ 0) (r : ℕ) (hr : 1 ≤ r) :
    kappaQ t m n Y r = (kappaZ t m n Y r : ℚ) := by
  rw [kappaQ, kappa_num t m n Y r hr, kappaZ_eq t m n Y hY r hr]
  have : (Y : ℚ) ≠ 0 := by exact_mod_cast hY
  push_cast; field_simp

theorem alphaQ_eq (hY : Y ≠ 0) (r : ℕ) (hr : 1 ≤ r) :
    alphaQ t m n Y r = (alphaZ t m n Y r : ℚ) := by
  rw [alphaQ, kappaQ_eq t m n Y hY r hr, alphaZ]; push_cast; ring

theorem gammaQ_eq (hY : Y ≠ 0) (hm : m ≠ 0) (r : ℕ) (hr : 1 ≤ r) :
    gammaQ t m n Y r = (gammaZ t m n Y r : ℚ) := by
  rw [gammaQ, alphaQ_eq t m n Y hY r hr, gammaZ_eq t m n Y hY hm r hr,
    alphaZ_eq t m n Y hY r hr]
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  push_cast; field_simp

/-- All `f_j > 0`. -/
theorem fK_pos (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y) (htn : (t, n) ≠ (1, 1)) :
    ∀ j, 0 < fK t m n Y j := by
  have hy : 0 < yK m Y := by simp only [yK]; positivity
  have h0 : 0 < fK t m n Y 0 := by
    simp only [fK]
    rcases lt_or_eq_of_le hn with hn' | hn'
    · have : 0 < (n - 1) * Y := by apply mul_pos <;> omega
      have : 0 ≤ (t - 1) * (m + 1) := by apply mul_nonneg <;> omega
      linarith
    · have ht' : 1 < t := by
        rcases lt_or_eq_of_le ht with h | h
        · exact h
        · exfalso; apply htn; rw [← h, ← hn']
      subst hn'
      have : 0 < (t - 1) * (m + 1) := by apply mul_pos <;> omega
      linarith
  have h1 : 0 < fK t m n Y 1 := by
    have : 0 ≤ yK m Y * (t - 1) := by apply mul_nonneg <;> omega
    show 0 < ((n - 1) * Y + (t - 1) * (m + 1)) + yK m Y * (t - 1)
    have h0' : 0 < (n - 1) * Y + (t - 1) * (m + 1) := h0
    linarith
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      rw [fK_succ_succ]
      have := ih (k + 1) (by omega); have := ih k (by omega)
      positivity

/-- The window in terms of `G`. -/
theorem window_iff (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y) (htn : (t, n) ≠ (1, 1))
    (r : ℕ) (hr : 1 ≤ r) :
    window t m n Y r ↔ 0 ≤ gs t m n Y (r + 1) ∧ 0 ≤ gs t m n Y (r + 2) := by
  have hf := fK_pos t m n Y ht hm hn hY htn
  have hfr : (0 : ℚ) < fK t m n Y r := by exact_mod_cast hf r
  have hfr1 : (0 : ℚ) < fK t m n Y (r - 1) := by exact_mod_cast hf (r - 1)
  have hym : (0 : ℚ) < (yK m Y : ℚ) - m := by
    have : (0 : ℤ) < yK m Y - m := by simp only [yK]; nlinarith
    exact_mod_cast this
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hY' : (0 : ℚ) < Y := by exact_mod_cast hY
  have h1 := Y_gs t m n Y r hr
  have h2 := kappa_num t m n Y r hr
  have h1q : (Y : ℚ) * gs t m n Y (r + 1) =
      yK m Y * fK t m n Y (r - 1) - m * fK t m n Y r := by exact_mod_cast h1
  have h2q : ((yK m Y : ℚ) - m) * fK t m n Y r - m * yK m Y * fK t m n Y (r - 1) =
      Y * gs t m n Y (r + 2) := by exact_mod_cast h2
  unfold window
  rw [div_le_div_iff₀ hym hfr1, div_le_div_iff₀ hfr1 hm']
  constructor
  · rintro ⟨_, ha, hb⟩
    constructor
    · have : (0 : ℚ) ≤ gs t m n Y (r + 1) := by nlinarith
      exact_mod_cast this
    · have : (0 : ℚ) ≤ gs t m n Y (r + 2) := by nlinarith
      exact_mod_cast this
  · rintro ⟨ha, hb⟩
    have ha' : (0 : ℚ) ≤ gs t m n Y (r + 1) := by exact_mod_cast ha
    have hb' : (0 : ℚ) ≤ gs t m n Y (r + 2) := by exact_mod_cast hb
    refine ⟨hr, ?_, ?_⟩ <;> nlinarith

/-! ### Eventual positivity of `G` (the one analytic step) -/

theorem gs_eventually_pos (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (htn : (t, n) ≠ (1, 1)) : ∃ J : ℕ, ∀ j, J ≤ j → 0 < gs t m n Y j := by
  set y : ℤ := yK m Y with hydef
  have hy : (m : ℝ) ^ 2 + m < y := by
    have : m ^ 2 + m < y := by simp only [hydef, yK]; omega
    exact_mod_cast this
  set θ : ℝ := (1 + Real.sqrt (1 + 4 * y)) / 2 with hθdef
  have hsq : Real.sqrt (1 + 4 * y) ^ 2 = 1 + 4 * y := by
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Real.sq_sqrt]; have : (0 : ℝ) ≤ y := by nlinarith [sq_nonneg (m : ℝ)]
    linarith
  have hsq0 : 0 ≤ Real.sqrt (1 + 4 * y) := Real.sqrt_nonneg _
  have hθ2 : θ ^ 2 = θ + y := by rw [hθdef]; nlinarith
  have hθ1 : (1 : ℝ) / 2 ≤ θ := by rw [hθdef]; linarith
  have hm1 : (m : ℝ) + 1 < θ := by
    by_contra h; push_neg at h
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set θ' : ℝ := 1 - θ
  have hθpos : 0 < θ := by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm]
  -- the two modes
  have hz : ∀ j, (gs t m n Y (j + 1) : ℝ) - θ' * gs t m n Y j =
      θ ^ j * ((gs t m n Y 1 : ℝ) - θ' * gs t m n Y 0) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [show j + 1 + 1 = j + 2 by omega, gs_succ_succ, pow_succ]
      push_cast
      rw [← hydef]
      linear_combination θ * ih - (gs t m n Y j : ℝ) * hθ2
  have hw : ∀ j, (gs t m n Y (j + 1) : ℝ) - θ * gs t m n Y j =
      θ' ^ j * ((gs t m n Y 1 : ℝ) - θ * gs t m n Y 0) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [show j + 1 + 1 = j + 2 by omega, gs_succ_succ, pow_succ]
      push_cast
      rw [← hydef]
      linear_combination θ' * ih - (gs t m n Y j : ℝ) * hθ2
  set z0 : ℝ := (gs t m n Y 1 : ℝ) - θ' * gs t m n Y 0
  set w0 : ℝ := (gs t m n Y 1 : ℝ) - θ * gs t m n Y 0
  have hz0 : 0 < z0 := by
    simp only [z0, θ', gs]; push_cast
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rcases lt_or_eq_of_le hn with hn2 | hn2
    · have : (1 : ℝ) < n := by exact_mod_cast hn2
      nlinarith
    · have ht2 : 1 < t := by
        rcases lt_or_eq_of_le ht with h | h
        · exact h
        · exfalso; apply htn; rw [← h, ← hn2]
      have : (1 : ℝ) < t := by exact_mod_cast ht2
      rw [← hn2]; push_cast; nlinarith
  set ρ : ℝ := (θ - 1) / θ
  have hρ0 : 0 ≤ ρ := by apply div_nonneg <;> linarith
  have hρ1 : ρ < 1 := by rw [div_lt_one hθpos]; linarith
  have hlim : Filter.Tendsto (fun j : ℕ => ρ ^ j * |w0|) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const |w0|
    simpa using this
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hz0))
  refine ⟨J, fun j hj => ?_⟩
  have h1 := hz j
  have h2 := hw j
  have hdiff : (2 * θ - 1) * gs t m n Y j = θ ^ j * z0 - θ' ^ j * w0 := by
    simp only [θ'] at h1 h2 ⊢; linear_combination h1 - h2
  have hθ'abs : |θ'| = θ * ρ := by
    simp only [θ', ρ]; rw [abs_of_neg (by linarith)]; field_simp; ring
  have hbound : θ' ^ j * w0 ≤ θ ^ j * (ρ ^ j * |w0|) := by
    calc θ' ^ j * w0 ≤ |θ' ^ j * w0| := le_abs_self _
      _ = |θ'| ^ j * |w0| := by rw [abs_mul, abs_pow]
      _ = θ ^ j * (ρ ^ j * |w0|) := by rw [hθ'abs, mul_pow]; ring
  have hj' : ρ ^ j * |w0| < z0 := hJ j hj
  have : 0 < θ ^ j * z0 - θ' ^ j * w0 := by
    have hθj : 0 < θ ^ j := pow_pos hθpos j
    have key : 0 < θ ^ j * z0 - θ ^ j * (ρ ^ j * |w0|) := by
      rw [← mul_sub]; exact mul_pos hθj (sub_pos.2 hj')
    linarith
  have h2θ : 0 < 2 * θ - 1 := by linarith
  have : (0 : ℝ) < gs t m n Y j := by
    rw [← hdiff] at this; exact (pos_iff_pos_of_mul_pos this).1 h2θ
  exact_mod_cast this

theorem window_eventually_proof (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) (hY : 1 ≤ Y)
    (htn : (t, n) ≠ (1, 1)) : ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → window t m n Y r := by
  obtain ⟨J, hJ⟩ := gs_eventually_pos t m n Y ht hm hn hY htn
  refine ⟨J + 1, fun r hr => ?_⟩
  rw [window_iff t m n Y ht hm hn hY htn r (by omega)]
  exact ⟨(hJ _ (by omega)).le, (hJ _ (by omega)).le⟩

end

end BS2x2
