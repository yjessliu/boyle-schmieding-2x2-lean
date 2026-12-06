import BS2x2.SR

/-!
# The chain expansion is shift equivalent over `ℤ` to `C = !![-m, n; Y, t+m]`

Explicit certificate: `R' = B^{2L} R`, `S' = S`, lag `4L+1`.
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

include hdeg hL hP01 hP11 hdet in
/-- `S R = C^{2L+1}`. -/
theorem SR_eq (hm : m ≠ 0) (hn : n ≠ 0) (hY : Y ≠ 0) {ω : ℝ}
    (hω : ω ^ 2 - t * ω + (dK t m n Y : ℝ) = 0)
    (hirr : ∀ a b : ℤ, (a : ℝ) + b * ω = 0 → b = 0)
    (hBR : chainMatrix P L * Rcert P L t m n Y = Rcert P L t m n Y * Cm t m n Y)
    (hSB : Scert L t m n Y * chainMatrix P L = Cm t m n Y * Scert L t m n Y) :
    Scert L t m n Y * Rcert P L t m n Y = Cm t m n Y ^ (2 * L + 1) := by
  set S := Scert L t m n Y
  set R := Rcert P L t m n Y
  set C := Cm t m n Y
  have hZC : (S * R - C ^ (2 * L + 1)) * C = C * (S * R - C ^ (2 * L + 1)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, ← hBR, ← Matrix.mul_assoc, hSB,
      Matrix.mul_assoc, ← pow_succ, ← pow_succ']
  rw [← sub_eq_zero]
  apply commutant_zero t m n Y hω hirr hn _ hZC
  rw [pfe_sub, pfe_SR, sum_prod_range L (fun i h => pf m Y ω (SS L t m n Y i h) *
    pe m n ω (RR P L t m n Y i h)), pfe_pow t m n Y hω, fe_eq t m n Y hω]
  have hsum : ∑ i : Fin 2, ∑ h ∈ Finset.range (L + 1),
      pf m Y ω (SS L t m n Y i h) * pe m n ω (RR P L t m n Y i h) =
      ∑ i : Fin 2, ∑ j : Fin 2, tau t m n Y (ω := ω) i * aeval ω (derivative (Qp P L i j)) *
        pe m n ω (rho P L t m n Y j) := by
    rw [← pairing_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
    rw [pf_SS L t m n Y hω, pe_RR P L t m n Y hω]
  rw [hsum]
  -- the values `pe ρ_j`
  have hρ0 : pe m n ω (rho P L t m n Y 0) = ω ^ L * (ω + m) := by
    simp only [rho, cons_val_zero]
    rw [pe_vecMul_ev t m n Y hω]; simp [pe]
  have hρ1 : pe m n ω (rho P L t m n Y 1) =
      ω * aeval ω (hq P L m) * (ω + m) + ((-m) ^ (L + 1) : ℤ) * (ω * n) := by
    have hr : rho P L t m n Y 1 = ![0, 1] ᵥ* ev (X * hq P L m) +
        ((-m) ^ (L + 1)) • (![1, 0] ᵥ* ev X) := rfl
    rw [hr, pe_add, pe_smul, pe_vecMul_ev t m n Y hω, pe_vecMul_ev t m n Y hω]; simp [pe]
  have hsplit := congrArg (aeval ω) (Q00_split P L t m n Y hdeg hL hP01 hP11 hdet hm hY)
  simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast,
    map_intCast] at hsplit
  have ha01 := a01_eq P L m (ω := ω) hdeg hL hP01
  have hw : aeval ω (Qp P L 0 0) * pe m n ω (rho P L t m n Y 0) +
      aeval ω (Qp P L 0 1) * pe m n ω (rho P L t m n Y 1) = 0 := by
    rw [hρ0, hρ1, hsplit, ha01]
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    simp only [show L' + 1 - 1 = L' by omega]
    push_cast; ring
  have hm' := pair_main P L t m n Y hdeg hL hP01 hP11 hdet hω hirr
    (fun j => pe m n ω (rho P L t m n Y j)) hw
  rw [hρ0] at hm'
  have hne : ω ^ (L - 1) ≠ 0 := pow_ne_zero _ (omega_ne hirr)
  apply mul_left_cancel₀ hne
  rw [mul_sub, hm', mul_zero]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  simp only [show L' + 1 - 1 = L' by omega]
  ring

theorem cast_mul_entry {ι κ ν : Type*} [Fintype κ] (A : Matrix ι κ ℤ) (M : Matrix κ ν ℤ)
    (v : ι) (w : ν) :
    ∑ u, ((A v u : ℤ) : ℝ) * ((M u w : ℤ) : ℝ) = (((A * M) v w : ℤ) : ℝ) := by
  simp [Matrix.mul_apply]

include hdeg hL hP01 hP11 hdet in
/-- **The chain expansion is SE-ℤ to `C`**, with an explicit certificate. -/
theorem chain_SEZ (hm : m ≠ 0) (hn : n ≠ 0) (hY : Y ≠ 0)
    (hsq : ¬ IsSquare (t ^ 2 - 4 * dK t m n Y)) (hDpos : 0 < t ^ 2 - 4 * dK t m n Y) :
    SEZ (Cm t m n Y) (chainMatrix P L) := by
  have hd : dK t m n Y ≠ 0 := by
    intro h; apply hsq; exact ⟨t, by rw [h]; ring⟩
  have condA : ∀ i, RR P L t m n Y i (L + 1) = 0 :=
    fun i => cond_a P L t m n Y hdeg hL hP01 hP11 hdet hm hn hY i
  have hBR := chain_mul_Rcert P L t m n Y condA
  have hSB := Scert_mul_chain P L t m n Y (cond_b P L t m n Y hdeg hL hP01 hP11 hdet hd hn hY)
  set B := chainMatrix P L
  set R := Rcert P L t m n Y
  set S := Scert L t m n Y
  set C := Cm t m n Y
  set d := dK t m n Y
  -- the two real roots
  set D : ℝ := ((t ^ 2 - 4 * d : ℤ) : ℝ) with hDdef
  have hD0 : 0 ≤ D := by rw [hDdef]; exact_mod_cast hDpos.le
  set s := Real.sqrt D with hsdef
  have hs2 : s ^ 2 = (t : ℝ) ^ 2 - 4 * d := by
    rw [hsdef, Real.sq_sqrt hD0, hDdef]; push_cast; ring
  have hirrs : Irrational s := by
    rw [hsdef, hDdef]; exact (irrational_sqrt_intCast_iff_of_nonneg hDpos.le).2 hsq
  set lam := ((t : ℝ) + s) / 2
  set mu := ((t : ℝ) - s) / 2
  have hlam : lam ^ 2 - t * lam + (d : ℝ) = 0 := by
    simp only [lam]; linear_combination (1 / 4 : ℝ) * hs2
  have hmu : mu ^ 2 - t * mu + (d : ℝ) = 0 := by
    simp only [mu]; linear_combination (1 / 4 : ℝ) * hs2
  have hirr_l : ∀ a b : ℤ, (a : ℝ) + b * lam = 0 → b = 0 := by
    intro a b h
    by_contra hb
    apply hirrs
    refine ⟨(-2 * a - b * t) / b, ?_⟩
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast; field_simp; simp only [lam] at h; linarith
  have hirr_m : ∀ a b : ℤ, (a : ℝ) + b * mu = 0 → b = 0 := by
    intro a b h
    by_contra hb
    apply hirrs
    refine ⟨(2 * a + b * t) / b, ?_⟩
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast; field_simp; simp only [mu] at h; linarith
  have hsum : lam + mu = t := by simp only [lam, mu]; ring
  have hprod : lam * mu = d := by
    simp only [lam, mu]; linear_combination (-1 / 4 : ℝ) * hs2
  -- `S R = C^{2L+1}`
  have hSR : S * R = C ^ (2 * L + 1) :=
    SR_eq P L t m n Y hdeg hL hP01 hP11 hdet hm hn hY hlam hirr_l hBR hSB
  -- powers
  have hSBk : ∀ k : ℕ, S * B ^ k = C ^ k * S := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hSB,
        ← Matrix.mul_assoc, ← pow_succ]
  have hBRk : ∀ k : ℕ, B ^ k * R = R * C ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hBR,
        Matrix.mul_assoc, ← pow_succ']
  -- `χ(B) B^{2L} = 0`
  have hdetB := aeval_detQ_chain P L
  rw [detQ_eq' P L t m n Y hdeg hdet, mul_comm, map_mul, map_pow, aeval_X] at hdetB
  have hchiB : aeval B (chiP t d) = B * B - t • B + d • (1 : Matrix _ _ ℤ) := by
    simp only [chiP, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, pow_two, Matrix.smul_mul, Matrix.one_mul]
  -- the defect `W`
  set W := B ^ (2 * L) * (R * S - B ^ (2 * L + 1)) with hWdef
  have hchiW : aeval B (chiP t d) * W = 0 := by
    rw [hWdef, ← Matrix.mul_assoc, hdetB, Matrix.zero_mul]
  have hSW : S * W = 0 := by
    rw [hWdef, ← Matrix.mul_assoc, hSBk, Matrix.mul_assoc, Matrix.mul_sub,
      ← Matrix.mul_assoc S R S, hSR, hSBk, sub_self, Matrix.mul_zero]
  have hW : W = 0 := by
    ext v0 w0
    set z : Fin 2 × Fin (L + 1) → ℝ := fun v => ((W v w0 : ℤ) : ℝ)
    set Bz : Fin 2 × Fin (L + 1) → ℝ := fun v => (((B * W) v w0 : ℤ) : ℝ)
    have hBz : ∀ v, ∑ u, ((B v u : ℤ) : ℝ) * z u = Bz v := fun v => cast_mul_entry B W v w0
    have hBBz : ∀ v, ∑ u, ((B v u : ℤ) : ℝ) * Bz u = t * Bz v - d * z v := by
      intro v
      rw [cast_mul_entry B (B * W) v w0]
      have := congrFun (congrFun hchiW v) w0
      rw [hchiB] at this
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Matrix.mul_assoc] at this
      simp only [Bz, z]
      have h' : (((B * (B * W)) v w0 : ℤ) : ℝ) - t * (((B * W) v w0 : ℤ) : ℝ) +
          d * ((W v w0 : ℤ) : ℝ) = 0 := by exact_mod_cast this
      linarith
    have hSz : ∀ k, ∑ v, ((S k v : ℤ) : ℝ) * z v = 0 := by
      intro k; rw [cast_mul_entry S W k w0, hSW]; simp
    have hSBz : ∀ k, ∑ v, ((S k v : ℤ) : ℝ) * Bz v = 0 := by
      intro k
      rw [cast_mul_entry S (B * W) k w0, ← Matrix.mul_assoc, hSB, Matrix.mul_assoc, hSW]; simp
    -- `u = (B - μ) z` is a `λ`-eigenvector killed by `S`
    set u : Fin 2 × Fin (L + 1) → ℝ := fun v => Bz v - mu * z v
    have hu : u = 0 := by
      apply eigen_zero P L t m n Y hdeg hL hP01 hP11 hdet hlam hirr_l u
      · intro v
        have e : ∑ w, ((B v w : ℤ) : ℝ) * u w =
            ∑ w, ((B v w : ℤ) : ℝ) * Bz w - mu * ∑ w, ((B v w : ℤ) : ℝ) * z w := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun w _ => by simp only [u]; ring
        rw [e, hBBz v, hBz v]
        simp only [u]
        rw [← hsum, ← hprod]; ring
      · intro k
        have e : ∑ w, ((S k w : ℤ) : ℝ) * u w =
            ∑ w, ((S k w : ℤ) : ℝ) * Bz w - mu * ∑ w, ((S k w : ℤ) : ℝ) * z w := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun w _ => by simp only [u]; ring
        rw [e, hSBz k, hSz k]; ring
    have hz : z = 0 := by
      apply eigen_zero P L t m n Y hdeg hL hP01 hP11 hdet hmu hirr_m z
      · intro v
        rw [hBz v]
        have := congrFun hu v
        simp only [u, Pi.zero_apply] at this
        linarith
      · exact hSz
    have := congrFun hz v0
    simp only [z, Pi.zero_apply, Int.cast_eq_zero] at this
    simpa using this
  refine ⟨4 * L + 1, by omega, B ^ (2 * L) * R, S, ?_, hSB, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← pow_succ', pow_succ, Matrix.mul_assoc, hBR, Matrix.mul_assoc]
  · have : B ^ (2 * L) * (R * S) = B ^ (2 * L) * B ^ (2 * L + 1) := by
      have h0 : B ^ (2 * L) * (R * S - B ^ (2 * L + 1)) = 0 := hW
      rw [Matrix.mul_sub, sub_eq_zero] at h0; exact h0
    rw [Matrix.mul_assoc, this, ← pow_add]; congr 1; ring
  · rw [← Matrix.mul_assoc, hSBk, Matrix.mul_assoc, hSR, ← pow_add]; congr 1; ring

end

end BS2x2
