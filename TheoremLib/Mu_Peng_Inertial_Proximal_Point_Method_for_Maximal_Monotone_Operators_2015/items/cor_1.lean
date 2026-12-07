import Mathlib.Tactic
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.def_3
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.lem_2
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.thm_1
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.ext_def_8

/-!
# Corollary 1: convergence rate
-/

open Filter
open scoped Topology

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace H]

omit [TopologicalSpace H] in
private theorem full_residual_inf_le_even_residual_inf (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 (2 * k)).inf' (by
        refine ⟨1, ?_⟩
        have hupper : 1 ≤ 2 * k :=
          le_trans hk (Nat.le_mul_of_pos_left k (by decide : 0 < 2))
        exact Finset.mem_Icc.mpr ⟨le_rfl, hupper⟩)
        (fun i => ‖alg.x (i + 1) - alg.xbar i‖ ^ 2) ≤
      (Finset.range k).inf' ⟨0, by simpa using hk⟩
        (fun j => ‖alg.x (2 * j + 2) - alg.xbar (2 * j + 1)‖ ^ 2) := by
  refine Finset.le_inf' ⟨0, by simpa using hk⟩
      (fun j => ‖alg.x (2 * j + 2) - alg.xbar (2 * j + 1)‖ ^ 2) ?_
  intro j hj
  have hmem : 2 * j + 1 ∈ Finset.Icc 1 (2 * k) := by
    have hjlt : j < k := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle := Finset.inf'_le (fun i => ‖alg.x (i + 1) - alg.xbar i‖ ^ 2) hmem
  convert hle using 4

/-- Corollary 1: finite-`k` residual rate over all residuals from `1` to `2k`. -/
theorem alternating_ppm_full_residual_rate (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (hT : SetValuedOperator.IsMaximalMonotone T)
    (halpha_le : ∀ k, alg.alpha k ≤ 1) {xstar : H}
    (hxstar : xstar ∈ operatorInclusionSolutions T) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 (2 * k)).inf' (by
        refine ⟨1, ?_⟩
        have hupper : 1 ≤ 2 * k :=
          le_trans hk (Nat.le_mul_of_pos_left k (by decide : 0 < 2))
        exact Finset.mem_Icc.mpr ⟨le_rfl, hupper⟩)
        (fun i => ‖alg.x (i + 1) - alg.xbar i‖ ^ 2) ≤
      ‖alg.x 0 - xstar‖ ^ 2 / (k : ℝ) := by
  exact le_trans (full_residual_inf_le_even_residual_inf T alg hk)
    (alternating_ppm_even_residual_rate T alg hT halpha_le hxstar hk)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace H] in
private theorem isLittleO_of_eventually_nonneg_le (f g h : ℕ → ℝ)
    (hfg : ∀ᶠ k in atTop, 0 ≤ f k ∧ f k ≤ g k ∧ 0 ≤ g k)
    (hg : g =o[atTop] h) :
    f =o[atTop] h := by
  rw [Asymptotics.isLittleO_iff] at hg ⊢
  intro c hc
  filter_upwards [hfg, hg hc] with k hk hgk
  rcases hk with ⟨hf_nonneg, hle, hg_nonneg⟩
  calc
    ‖f k‖ = f k := by rw [Real.norm_eq_abs, abs_of_nonneg hf_nonneg]
    _ ≤ g k := hle
    _ = ‖g k‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hg_nonneg]
    _ ≤ c * ‖h k‖ := hgk

omit [TopologicalSpace H] in
/-- Corollary 1: little-o residual rate over all residuals from `1` to `2k`. -/
theorem alternating_ppm_full_residual_isLittleO (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (_hT : SetValuedOperator.IsMaximalMonotone T)
    (_halpha_le : ∀ k, alg.alpha k ≤ 1)
    (hresidual_littleO :
      (fun k : ℕ => (Finset.range (k + 1)).inf' ⟨0, by simp⟩
          (fun i => ‖alg.x (2 * i + 2) - alg.xbar (2 * i + 1)‖ ^ 2)) =o[atTop]
        (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ))) :
    (fun k : ℕ => (Finset.Icc 1 (2 * (k + 1))).inf' (by
        refine ⟨1, ?_⟩
        have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hupper : 1 ≤ 2 * (k + 1) :=
          le_trans hk (Nat.le_mul_of_pos_left (k + 1) (by decide : 0 < 2))
        exact Finset.mem_Icc.mpr ⟨le_rfl, hupper⟩)
        (fun i => ‖alg.x (i + 1) - alg.xbar i‖ ^ 2)) =o[atTop]
      (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) := by
  let fullInf : ℕ → ℝ := fun k =>
    (Finset.Icc 1 (2 * (k + 1))).inf' (by
        refine ⟨1, ?_⟩
        have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hupper : 1 ≤ 2 * (k + 1) :=
          le_trans hk (Nat.le_mul_of_pos_left (k + 1) (by decide : 0 < 2))
        exact Finset.mem_Icc.mpr ⟨le_rfl, hupper⟩)
        (fun i => ‖alg.x (i + 1) - alg.xbar i‖ ^ 2)
  let evenInf : ℕ → ℝ := fun k =>
    (Finset.range (k + 1)).inf' ⟨0, by simp⟩
        (fun i => ‖alg.x (2 * i + 2) - alg.xbar (2 * i + 1)‖ ^ 2)
  have heven :
      evenInf =o[atTop] (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) := by
    simpa [evenInf] using hresidual_littleO
  have hdom : ∀ᶠ k in atTop, 0 ≤ fullInf k ∧ fullInf k ≤ evenInf k ∧ 0 ≤ evenInf k := by
    refine eventually_atTop.mpr ⟨0, ?_⟩
    intro k hk
    have hfull_nonneg : 0 ≤ fullInf k := by
      dsimp [fullInf]
      refine Finset.le_inf' _ _ ?_
      intro i hi
      exact sq_nonneg _
    have heven_nonneg : 0 ≤ evenInf k := by
      dsimp [evenInf]
      refine Finset.le_inf' _ _ ?_
      intro i hi
      exact sq_nonneg _
    have hle : fullInf k ≤ evenInf k := by
      simpa [fullInf, evenInf] using full_residual_inf_le_even_residual_inf T alg
        (k := k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    exact ⟨hfull_nonneg, hle, heven_nonneg⟩
  simpa [fullInf] using
    isLittleO_of_eventually_nonneg_le fullInf evenInf
      (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) hdom heven
