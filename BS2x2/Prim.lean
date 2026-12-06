import BS2x2.Glue

/-!
# Primitivity of the chain expansion (explicit walks through a hub with a loop)
-/

open Matrix Polynomial

namespace BS2x2

section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pow_entry_nonneg (M : Matrix ι ι ℤ) (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) :
    ∀ i j, 0 ≤ (M ^ k) i j := by
  induction k with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (ih i u) (hM u j)

theorem mul_entry_pos {A B : Matrix ι ι ℤ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    {v u w : ι} (h1 : 0 < A v u) (h2 : 0 < B u w) : 0 < (A * B) v w := by
  rw [Matrix.mul_apply]
  calc 0 < A v u * B u w := mul_pos h1 h2
    _ ≤ ∑ x, A v x * B x w :=
      Finset.single_le_sum (f := fun x => A v x * B x w)
        (fun x _ => mul_nonneg (hA v x) (hB x w)) (Finset.mem_univ u)

theorem pow_add_pos (M : Matrix ι ι ℤ) (hM : ∀ i j, 0 ≤ M i j) {a b : ℕ} {v u w : ι}
    (h1 : 0 < (M ^ a) v u) (h2 : 0 < (M ^ b) u w) : 0 < (M ^ (a + b)) v w := by
  rw [pow_add]; exact mul_entry_pos (pow_entry_nonneg M hM a) (pow_entry_nonneg M hM b) h1 h2

theorem pow_loop_pos (M : Matrix ι ι ℤ) (hM : ∀ i j, 0 ≤ M i j) {o : ι} (ho : 0 < M o o)
    (c : ℕ) : 0 < (M ^ c) o o := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ]; exact mul_entry_pos (pow_entry_nonneg M hM c) hM ih ho

/-- A nonnegative matrix with a hub `o` carrying a loop, reachable from every vertex and
reaching every vertex within `K` steps, is primitive (`M^{2K+1} > 0`). -/
theorem isPrimitive_of_hub (M : Matrix ι ι ℤ) (hM : ∀ i j, 0 ≤ M i j) (o : ι)
    (ho : 0 < M o o) (K : ℕ) (hto : ∀ v, ∃ a ≤ K, 0 < (M ^ a) v o)
    (hfrom : ∀ w, ∃ b ≤ K, 0 < (M ^ b) o w) : IsPrimitive M := by
  refine ⟨hM, 2 * K + 1, by omega, fun v w => ?_⟩
  obtain ⟨a, ha, hva⟩ := hto v
  obtain ⟨b, hb, hwb⟩ := hfrom w
  have h1 := pow_add_pos M hM hva (pow_loop_pos M hM ho (2 * K + 1 - a - b))
  have h2 := pow_add_pos M hM h1 hwb
  have e : a + (2 * K + 1 - a - b) + b = 2 * K + 1 := by omega
  rwa [e] at h2

end General

section Chain
variable (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (L : ℕ)

theorem chain_nonneg (hnn : ∀ i j k, 0 ≤ (P i j).coeff k) :
    ∀ v w, 0 ≤ chainMatrix P L v w := by
  intro v w
  simp only [chainMatrix]
  apply add_nonneg
  · split_ifs <;> norm_num
  · split_ifs
    · exact hnn _ _ _
    · exact le_rfl

theorem chain_step (i : Fin 2) (h : ℕ) (hh : h + 1 ≤ L) :
    0 < chainMatrix P L (i, ⟨h, by omega⟩) (i, ⟨h + 1, by omega⟩) := by
  simp [chainMatrix]

theorem chain_rome (i j : Fin 2) (h : ℕ) (hh : h ≤ L) (hc : 0 < (P i j).coeff h) :
    0 < chainMatrix P L (i, ⟨h, by omega⟩) (j, ⟨0, by omega⟩) := by
  simpa [chainMatrix] using hc

theorem chain_walk (hnn : ∀ i j k, 0 ≤ (P i j).coeff k) (i : Fin 2) (d : ℕ) :
    ∀ h (hd : h + d ≤ L),
      0 < (chainMatrix P L ^ d) (i, ⟨h, by omega⟩) (i, ⟨h + d, by omega⟩) := by
  induction d with
  | zero => intro h hd; simp
  | succ d ih =>
    intro h hd
    rw [pow_succ]
    exact mul_entry_pos (pow_entry_nonneg _ (chain_nonneg P L hnn) d) (chain_nonneg P L hnn)
      (ih h (by omega)) (chain_step P L i (h + d) (by omega))

theorem chain_walk' (hnn : ∀ i j k, 0 ≤ (P i j).coeff k) (i : Fin 2) (h h' : ℕ)
    (hle : h ≤ h') (hh' : h' ≤ L) :
    0 < (chainMatrix P L ^ (h' - h)) (i, ⟨h, by omega⟩) (i, ⟨h', by omega⟩) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have := chain_walk P L hnn i d h hh'
  simpa using this

/-- **The chain expansion is primitive** when its coefficients are nonnegative, both rome
vertices have an edge to rome vertex `1` of length 1 from rome `0` and a loop at rome `1`, and
the top of each chain has an edge back to rome vertex `0`. -/
theorem chain_isPrimitive (hnn : ∀ i j k, 0 ≤ (P i j).coeff k)
    (h01 : 0 < (P 0 1).coeff 0) (h11 : 0 < (P 1 1).coeff 0)
    (h0L : 0 < (P 0 0).coeff L) (h1L : 0 < (P 1 0).coeff L) :
    IsPrimitive (chainMatrix P L) := by
  have hB := chain_nonneg P L hnn
  set B := chainMatrix P L
  have hhub : 0 < B (1, ⟨0, by omega⟩) (1, ⟨0, by omega⟩) := chain_rome P L 1 1 0 (by omega) h11
  have h0to1 : 0 < B (0, ⟨0, by omega⟩) (1, ⟨0, by omega⟩) := chain_rome P L 0 1 0 (by omega) h01
  have htop : ∀ i : Fin 2, 0 < B (i, ⟨L, by omega⟩) (0, ⟨0, by omega⟩) := by
    intro i; fin_cases i
    · exact chain_rome P L 0 0 L le_rfl h0L
    · exact chain_rome P L 1 0 L le_rfl h1L
  refine isPrimitive_of_hub B hB (1, ⟨0, by omega⟩) hhub (2 * L + 2) ?_ ?_
  · rintro ⟨i, ⟨h, hh⟩⟩
    refine ⟨(L - h) + 1 + 1, by omega, ?_⟩
    have w := chain_walk' P L hnn i h L (by omega) le_rfl
    have w1 := pow_add_pos B hB w (by rw [pow_one]; exact htop i)
    exact pow_add_pos B hB w1 (by rw [pow_one]; exact h0to1)
  · rintro ⟨i, ⟨h, hh⟩⟩
    fin_cases i
    · refine ⟨(L - 0) + 1 + (h - 0), by omega, ?_⟩
      have w := chain_walk' P L hnn 1 0 L (by omega) le_rfl
      have w1 := pow_add_pos B hB w (by rw [pow_one]; exact htop 1)
      exact pow_add_pos B hB w1 (chain_walk' P L hnn 0 0 h (by omega) (by omega))
    · exact ⟨h - 0, by omega, chain_walk' P L hnn 1 0 h (by omega) (by omega)⟩

end Chain

end BS2x2
