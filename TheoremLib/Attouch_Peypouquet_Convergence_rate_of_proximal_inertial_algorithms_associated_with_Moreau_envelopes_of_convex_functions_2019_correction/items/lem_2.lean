import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_1

private lemma inertial_prod_succ (α : ℕ → ℝ) {k l : ℕ} (hl : k + 1 ≤ l) :
    (∏ j ∈ Finset.Icc k l, α j) = α k * ∏ j ∈ Finset.Icc (k + 1) l, α j := by
  rw [← Finset.insert_Icc_succ_left_eq_Icc (by omega), Finset.prod_insert]
  · simp
  · simp [Finset.mem_Icc]

private lemma inertial_series_split (α : ℕ → ℝ) (hK0 : HasK0 α) (k : ℕ) (hk : 1 ≤ k) :
    ∑' l : ℕ, (if k ≤ l then ∏ j ∈ Finset.Icc k l, α j else 0) =
      α k + α k * ∑' l : ℕ, (if k + 1 ≤ l then ∏ j ∈ Finset.Icc (k + 1) l, α j else 0) := by
  let F : ℕ → ℕ → ℝ := fun r l => if r ≤ l then ∏ j ∈ Finset.Icc r l, α j else 0
  have hFk : Summable (F k) := hK0 k hk
  have hFsucc : Summable (F (k + 1)) := hK0 (k + 1) (by omega)
  have hpoint : ∀ l : ℕ, (if l = k then 0 else F k l) = α k * F (k + 1) l := by
    intro l
    by_cases hlt : l < k
    · have hkl : ¬ k ≤ l := by omega
      have hsucc : ¬ k + 1 ≤ l := by omega
      simp [F, hlt.ne, hkl, hsucc]
    by_cases heq : l = k
    · subst l
      simp [F]
    · have hle : k + 1 ≤ l := by omega
      have hkl : k ≤ l := by omega
      calc
        (if l = k then 0 else F k l) = F k l := if_neg heq
        _ = ∏ j ∈ Finset.Icc k l, α j := if_pos hkl
        _ = α k * ∏ j ∈ Finset.Icc (k + 1) l, α j := inertial_prod_succ α hle
        _ = α k * F (k + 1) l := by rw [show F (k + 1) l =
            ∏ j ∈ Finset.Icc (k + 1) l, α j from if_pos hle]
  change ∑' l : ℕ, F k l = α k + α k * ∑' l : ℕ, F (k + 1) l
  have hFkk : F k k = α k := by simp [F]
  rw [hFk.tsum_eq_add_tsum_ite k, hFkk, tsum_congr hpoint, hFsucc.tsum_mul_left]

private lemma inertial_summand_nonneg (α : ℕ → ℝ) (hα : ∀ j : ℕ, 0 ≤ α j) (r l : ℕ) :
    0 ≤ if r ≤ l then ∏ j ∈ Finset.Icc r l, α j else 0 := by
  split_ifs with h
  · exact Finset.prod_nonneg fun j _ => hα j
  · exact le_rfl

/-- Splitting the series defining `t_k` gives Lemma 1.2. -/
theorem inertialT_recurrence (α : ℕ → ℝ) (hα : ∀ k, 0 ≤ α k) (hK0 : HasK0 α) :
    ∀ k, 1 ≤ k → 1 + α k * inertialT α (k + 1) = inertialT α k ∧
      α k = (inertialT α k - 1) / inertialT α (k + 1) := by
  intro k hk
  have hrec : 1 + α k * inertialT α (k + 1) = inertialT α k := by
    unfold inertialT
    rw [inertial_series_split α hK0 k hk]
    ring
  have hseries_nonneg : 0 ≤ ∑' l : ℕ,
      (if k + 1 ≤ l then ∏ j ∈ Finset.Icc (k + 1) l, α j else 0) :=
    tsum_nonneg fun l => inertial_summand_nonneg α hα (k + 1) l
  have hTpos : 0 < inertialT α (k + 1) := by
    unfold inertialT
    linarith
  have hsub : inertialT α k - 1 = α k * inertialT α (k + 1) := by
    linarith [hrec]
  constructor
  · exact hrec
  · rw [hsub, mul_div_cancel_right₀ (α k) (ne_of_gt hTpos)]
