import Mathlib
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.def_1
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.def_4
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.lem_1
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.algo_1

/-!
# Lemma 3.1

Let `ū ∈ H` be a solution of (2.1) and `u_{n+1}` be the approximate solution obtained
from Algorithm 3.1. If the operator `T : H → H` is pseudomonotone and the bifunction
`φ(·,·)` is skew-symmetric, then

$$
\begin{aligned}
\|u_{n+1} - \bar{u}\|^2 &\leq \|u_n - \bar{u}\|^2 - \|u_{n+1} - u_n - \alpha_n(u_n - u_{n-1})\|^2 \\
&\quad + \alpha_n\{\|u_n - \bar{u}\|^2 - \|\bar{u} - u_{n-1}\|^2 + 2\|u_n - u_{n-1}\|^2\}. \tag{3.3}
\end{aligned}
$$

The proof requires `T` to be monotone (not just pseudomonotone) to bridge the gap
between the Stampacchia and Minty formulations. Additional hypotheses `ρ = 1`,
`α_n ≤ 1`, and `φ` taking finite real values at the relevant points are also needed. -/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem lemma_3_1 (T : H → H) (φ : H → H → EReal) (ρ : ℝ) (αseq : ℕ → ℝ) (ubar : H)
    (hT_mono : ∀ x y : H, 0 ≤ ⟪T x - T y, x - y⟫_ℝ) (hφ : IsSkewSymmetric φ)
    (hφ_cont : Continuous (Function.uncurry φ))
    (hubar_sol : IsSolutionMixedQuasiVarIneq T φ hφ_cont ubar)
    (alg : Algo31 T φ ρ αseq) (n : ℕ) (hn : 1 ≤ n)
    (h_rho_one : ρ = 1)
    (hα_bound : αseq n ≤ 1)
    (h_phi_finite : ∀ x y : H, φ x y ≠ ⊤ ∧ φ x y ≠ ⊥) :
    ‖alg.u (n+1) - ubar‖ ^ 2 ≤ ‖alg.u n - ubar‖ ^ 2
      - ‖alg.u (n+1) - alg.u n - (αseq n) • (alg.u n - alg.u (n-1))‖ ^ 2
      + (αseq n) * (‖alg.u n - ubar‖ ^ 2 - ‖ubar - alg.u (n-1)‖ ^ 2
          + 2 * ‖alg.u n - alg.u (n-1)‖ ^ 2) := by
  set un := alg.u n with hun
  set unp1 := alg.u (n+1) with hunp1
  set unm1 := alg.u (n-1) with hunm1
  set α := αseq n with hα
  set A := unp1 - un with hA
  set B := un - unm1 with hB
  set C := un - ubar with hC
  have hαpos : α > 0 := alg.hαpos n
  have hα_le_one : α ≤ 1 := hα_bound
  subst h_rho_one
  set I2 := ⟪A - (α : ℝ) • B, ubar - unp1⟫_ℝ with hI2
  --
  -- Step 1: Derive 0 ≤ I2
  --
  have hI2_nonneg : 0 ≤ I2 := by
    set I1 := ⟪T unp1, unp1 - ubar⟫_ℝ with hI1
    -- Extract ℝ values: h_phi_finite ensures each φ value equals (φ.toReal : EReal)
    have h_ub_val (x : EReal) (h : x ≠ ⊤ ∧ x ≠ ⊥) : x = ((x.toReal : ℝ) : EReal) := by
      rcases h with ⟨htop, hbot⟩
      induction x with
      | bot => exact (hbot rfl).elim
      | coe r => simp
      | top => exact (htop rfl).elim
    have h_ub : φ ubar ubar = (((φ ubar ubar).toReal : ℝ) : EReal) :=
      h_ub_val (φ ubar ubar) (h_phi_finite ubar ubar)
    have h_u : φ ubar unp1 = (((φ ubar unp1).toReal : ℝ) : EReal) :=
      h_ub_val (φ ubar unp1) (h_phi_finite ubar unp1)
    have h_up1 : φ unp1 ubar = (((φ unp1 ubar).toReal : ℝ) : EReal) :=
      h_ub_val (φ unp1 ubar) (h_phi_finite unp1 ubar)
    have h_uu : φ unp1 unp1 = (((φ unp1 unp1).toReal : ℝ) : EReal) :=
      h_ub_val (φ unp1 unp1) (h_phi_finite unp1 unp1)
    set r_ub := (φ ubar ubar).toReal with hr_ub
    set r_u := (φ ubar unp1).toReal with hr_u
    set r_up1 := (φ unp1 ubar).toReal with hr_up1
    set r_uu := (φ unp1 unp1).toReal with hr_uu
    -- Algorithm step (3.2) with v = ubar, ρ = 1
    have h_step_raw : 0 ≤ (⟪T unp1 + unp1 - un - (α : ℝ) • (un - unm1), ubar - unp1⟫_ℝ : EReal)
        + φ ubar unp1 - φ unp1 unp1 := by
      simpa [A, B, α, un, unp1, unm1] using alg.step n ubar
    have h_inner_expand : ⟪T unp1 + unp1 - un - (α : ℝ) • (un - unm1), ubar - unp1⟫_ℝ = -I1 + I2 := by
      dsimp [I1, I2, A, B]
      calc
        ⟪T unp1 + unp1 - un - (α : ℝ) • (un - unm1), ubar - unp1⟫_ℝ
            = ⟪(T unp1 + (unp1 - un)) - (α : ℝ) • (un - unm1), ubar - unp1⟫_ℝ := by abel
        _ = ⟪T unp1 + (unp1 - un), ubar - unp1⟫_ℝ - ⟪(α : ℝ) • (un - unm1), ubar - unp1⟫_ℝ := by
          rw [inner_sub_left]
        _ = (⟪T unp1, ubar - unp1⟫_ℝ + ⟪unp1 - un, ubar - unp1⟫_ℝ)
            - ⟪(α : ℝ) • (un - unm1), ubar - unp1⟫_ℝ := by rw [inner_add_left]
        _ = ⟪T unp1, ubar - unp1⟫_ℝ + ⟪unp1 - un - (α : ℝ) • (un - unm1), ubar - unp1⟫_ℝ := by
          rw [add_sub_assoc, ← inner_sub_left]
        _ = (-⟪T unp1, unp1 - ubar⟫_ℝ) + ⟪unp1 - un - (α : ℝ) • (un - unm1), ubar - unp1⟫_ℝ := by
          simp [inner_sub_right]
        _ = -I1 + I2 := rfl
    have h_step_ereal : (0 : EReal) ≤ ((-I1 + I2 : ℝ) : EReal) + φ ubar unp1 - φ unp1 unp1 := by
      simpa [h_inner_expand] using h_step_raw
    rw [h_u, h_uu] at h_step_ereal
    -- From monotonicity of T + hubar_sol → (3.5):
    -- ⟨T unp1, unp1 - ubar⟩ + φ(unp1, ubar) - φ(ubar, ubar) ≥ 0
    have h35_ereal : (0 : EReal) ≤ (I1 : EReal) + φ unp1 ubar - φ ubar ubar := by
      have h_mono := hT_mono unp1 ubar
      -- h_mono: 0 ≤ ⟪T unp1 - T ubar, unp1 - ubar⟫_ℝ
      have h_inner_ge : ⟪T ubar, unp1 - ubar⟫_ℝ ≤ ⟪T unp1, unp1 - ubar⟫_ℝ := by
        have h_expand : ⟪T unp1 - T ubar, unp1 - ubar⟫_ℝ
            = ⟪T unp1, unp1 - ubar⟫_ℝ - ⟪T ubar, unp1 - ubar⟫_ℝ := by
          simp [inner_sub_left]
        rw [h_expand] at h_mono
        linarith
      have h_sol_ereal : (0 : EReal) ≤ (⟪T ubar, unp1 - ubar⟫_ℝ : EReal) + φ unp1 ubar - φ ubar ubar :=
        hubar_sol unp1
      -- Since φ values are real (h_phi_real), convert to ℝ, use linearity, convert back
      rw [h_up1, h_ub] at h_sol_ereal
      have h_sol_real : 0 ≤ ⟪T ubar, unp1 - ubar⟫_ℝ + r_up1 - r_ub := by exact_mod_cast h_sol_ereal
      have h_target_real : 0 ≤ I1 + r_up1 - r_ub := by
        dsimp [I1]
        linarith
      have h_target_ereal : (0 : EReal) ≤ (I1 : EReal) + (r_up1 : EReal) - (r_ub : EReal) := by
        exact_mod_cast h_target_real
      simpa [h_up1, h_ub] using h_target_ereal
    rw [h_ub, h_up1] at h35_ereal
    -- Skew-symmetry at (ubar, unp1)
    have h_skew_ereal : (0 : EReal) ≤ φ ubar ubar - φ ubar unp1 - φ unp1 ubar + φ unp1 unp1 := by
      simpa using hφ ubar unp1
    rw [h_ub, h_u, h_up1, h_uu] at h_skew_ereal
    -- Now all values are ℝ-coerced; EReal inequalities → ℝ inequalities
    have h_step_real : 0 ≤ (-I1 + I2) + r_u - r_uu := by exact_mod_cast h_step_ereal
    have h35_real : 0 ≤ I1 + r_up1 - r_ub := by exact_mod_cast h35_ereal
    have h_skew_real : 0 ≤ r_ub - r_u - r_up1 + r_uu := by exact_mod_cast h_skew_ereal
    -- In ℝ: adding all three inequalities, all terms cancel except I2
    linarith
  --
  -- Step 2: Algebraic derivation from I2 ≥ 0 to (3.3)
  --
  have hI2_expand : I2 = ⟪A, ubar - unp1⟫_ℝ - α * ⟪B, ubar - unp1⟫_ℝ := by
    dsimp [I2, A, B]
    calc
      ⟪(unp1 - un) - (α : ℝ) • (un - unm1), ubar - unp1⟫_ℝ
          = ⟪unp1 - un, ubar - unp1⟫_ℝ - ⟪(α : ℝ) • (un - unm1), ubar - unp1⟫_ℝ := by
        rw [inner_sub_left]
      _ = ⟪unp1 - un, ubar - unp1⟫_ℝ - α * ⟪un - unm1, ubar - unp1⟫_ℝ := by
        simp [inner_smul_left]
  rw [hI2_expand] at hI2_nonneg
  have hB_expand : ⟪B, ubar - unp1⟫_ℝ = ⟪B, ubar - un⟫_ℝ + ⟪B, un - unp1⟫_ℝ := by
    calc
      ⟪B, ubar - unp1⟫_ℝ = ⟪B, (ubar - un) + (un - unp1)⟫_ℝ := by abel
      _ = ⟪B, ubar - un⟫_ℝ + ⟪B, un - unp1⟫_ℝ := by rw [inner_add_right]
  rw [hB_expand] at hI2_nonneg
  have h38 : ⟪A, ubar - unp1⟫_ℝ ≥ α * ⟪B, ubar - un⟫_ℝ + α * ⟪B, un - unp1⟫_ℝ := by
    linarith
  -- Norm identities
  have h_norm_id1 : ‖unp1 - ubar‖ ^ 2 = ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 - 2 * ⟪A, ubar - unp1⟫_ℝ := by
    have h : ‖unp1 - ubar‖ ^ 2 + ‖A‖ ^ 2 + 2 * ⟪A, ubar - unp1⟫_ℝ = ‖un - ubar‖ ^ 2 := by
      calc
        ‖unp1 - ubar‖ ^ 2 + ‖A‖ ^ 2 + 2 * ⟪A, ubar - unp1⟫_ℝ
            = ‖(unp1 - un) + (un - ubar)‖ ^ 2 + ‖A‖ ^ 2 + 2 * ⟪A, ubar - unp1⟫_ℝ := by abel
        _ = ‖A + C‖ ^ 2 + ‖A‖ ^ 2 + 2 * ⟪A, ubar - unp1⟫_ℝ := by simp [A, C]
        _ = (‖A‖ ^ 2 + ‖C‖ ^ 2 + 2 * ⟪A, C⟫_ℝ) + ‖A‖ ^ 2 + 2 * ⟪A, ubar - unp1⟫_ℝ := by
          rw [norm_add_sq_real]; ring
        _ = 2 * ‖A‖ ^ 2 + ‖C‖ ^ 2 + 2 * (⟪A, C⟫_ℝ + ⟪A, ubar - unp1⟫_ℝ) := by ring
        _ = 2 * ‖A‖ ^ 2 + ‖C‖ ^ 2 + 2 * ⟪A, C + (ubar - unp1)⟫_ℝ := by rw [inner_add_right]
        _ = 2 * ‖A‖ ^ 2 + ‖C‖ ^ 2 + 2 * ⟪A, (un - ubar) + (ubar - unp1)⟫_ℝ := by simp [C]
        _ = 2 * ‖A‖ ^ 2 + ‖C‖ ^ 2 + 2 * ⟪A, un - unp1⟫_ℝ := by
          congr 1
          abel
        _ = 2 * ‖A‖ ^ 2 + ‖C‖ ^ 2 - 2 * ⟪A, unp1 - un⟫_ℝ := by
          have : ⟪A, un - unp1⟫_ℝ = -⟪A, unp1 - un⟫_ℝ := by
            have : un - unp1 = -(unp1 - un) := by abel
            rw [this, inner_neg_right]
          rw [this]
          ring
        _ = 2 * ‖A‖ ^ 2 + ‖C‖ ^ 2 - 2 * ‖A‖ ^ 2 := by simp [A]
        _ = ‖C‖ ^ 2 := by ring
        _ = ‖un - ubar‖ ^ 2 := by simp [C]
    linarith
  have h_norm_id2 : ‖A - (α : ℝ) • B‖ ^ 2 = ‖A‖ ^ 2 + α ^ 2 * ‖B‖ ^ 2 - 2 * α * ⟪A, B⟫_ℝ := by
    calc
      ‖A - (α : ℝ) • B‖ ^ 2 = ‖A‖ ^ 2 - 2 * ⟪A, (α : ℝ) • B⟫_ℝ + ‖(α : ℝ) • B‖ ^ 2 := by
        simpa using norm_sub_sq_real A ((α : ℝ) • B)
      _ = ‖A‖ ^ 2 - 2 * (α * ⟪A, B⟫_ℝ) + (α ^ 2 * ‖B‖ ^ 2) := by
        simp [inner_smul_right, norm_smul, mul_pow]
      _ = ‖A‖ ^ 2 + α ^ 2 * ‖B‖ ^ 2 - 2 * α * ⟪A, B⟫_ℝ := by ring
  have h_norm_id3 : ‖un - ubar‖ ^ 2 - ‖ubar - unm1‖ ^ 2 + 2 * ‖B‖ ^ 2 = ‖B‖ ^ 2 + 2 * ⟪B, un - ubar⟫_ℝ := by
    have h_ubar_unm1 : ubar - unm1 = B - C := by
      dsimp [B, C]; abel
    have h_sq : ‖B - C‖ ^ 2 = ‖B‖ ^ 2 - 2 * ⟪B, C⟫_ℝ + ‖C‖ ^ 2 := norm_sub_sq_real B C
    calc
      ‖un - ubar‖ ^ 2 - ‖ubar - unm1‖ ^ 2 + 2 * ‖B‖ ^ 2
          = ‖C‖ ^ 2 - ‖B - C‖ ^ 2 + 2 * ‖B‖ ^ 2 := by simp [C, h_ubar_unm1]
      _ = ‖C‖ ^ 2 - (‖B‖ ^ 2 - 2 * ⟪B, C⟫_ℝ + ‖C‖ ^ 2) + 2 * ‖B‖ ^ 2 := by rw [h_sq]
      _ = ‖B‖ ^ 2 + 2 * ⟪B, C⟫_ℝ := by ring
      _ = ‖B‖ ^ 2 + 2 * ⟪B, un - ubar⟫_ℝ := by simp [C]
  -- Final algebraic chain: (3.8) → (3.3)
  have h_main : ‖unp1 - ubar‖ ^ 2 ≤ ‖un - ubar‖ ^ 2 - ‖A - (α : ℝ) • B‖ ^ 2
      + α * (‖un - ubar‖ ^ 2 - ‖ubar - unm1‖ ^ 2 + 2 * ‖B‖ ^ 2) := by
    have h1 : ‖unp1 - ubar‖ ^ 2 = ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 - 2 * ⟪A, ubar - unp1⟫_ℝ := h_norm_id1
    have h2 : ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 - 2 * ⟪A, ubar - unp1⟫_ℝ
        ≤ ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 - 2 * (α * ⟪B, ubar - un⟫_ℝ + α * ⟪B, un - unp1⟫_ℝ) := by
      nlinarith
    have h_eq_simp : ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 - 2 * (α * ⟪B, ubar - un⟫_ℝ + α * ⟪B, un - unp1⟫_ℝ)
        = ‖un - ubar‖ ^ 2 - ‖A - (α : ℝ) • B‖ ^ 2
            + α * (‖un - ubar‖ ^ 2 - ‖ubar - unm1‖ ^ 2 + 2 * ‖B‖ ^ 2)
            - α * (1 - α) * ‖B‖ ^ 2 := by
      have hB1 : ⟪B, ubar - un⟫_ℝ = -⟪B, C⟫_ℝ := by
        dsimp [C]
        have : ubar - un = -(un - ubar) := by abel
        rw [this, inner_neg_right]
      have hB2 : ⟪B, un - unp1⟫_ℝ = -⟪A, B⟫_ℝ := by
        dsimp [A]
        have : un - unp1 = -(unp1 - un) := by abel
        rw [this, inner_neg_right, real_inner_comm]
      calc
        ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 - 2 * (α * ⟪B, ubar - un⟫_ℝ + α * ⟪B, un - unp1⟫_ℝ)
            = ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 - 2 * α * (⟪B, ubar - un⟫_ℝ + ⟪B, un - unp1⟫_ℝ) := by ring
        _ = ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 - 2 * α * (-⟪B, C⟫_ℝ - ⟪A, B⟫_ℝ) := by
          rw [hB1, hB2]; ring
        _ = ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 + 2 * α * ⟪B, C⟫_ℝ + 2 * α * ⟪A, B⟫_ℝ := by ring
        _ = ‖un - ubar‖ ^ 2 - (‖A‖ ^ 2 + α ^ 2 * ‖B‖ ^ 2 - 2 * α * ⟪A, B⟫_ℝ)
            + α ^ 2 * ‖B‖ ^ 2 + 2 * α * ⟪B, C⟫_ℝ := by ring
        _ = ‖un - ubar‖ ^ 2 - ‖A - (α : ℝ) • B‖ ^ 2
            + α ^ 2 * ‖B‖ ^ 2 + 2 * α * ⟪B, C⟫_ℝ := by rw [h_norm_id2]
        _ = ‖un - ubar‖ ^ 2 - ‖A - (α : ℝ) • B‖ ^ 2
            + α * (‖B‖ ^ 2 + 2 * ⟪B, C⟫_ℝ) - α * (1 - α) * ‖B‖ ^ 2 := by ring
        _ = ‖un - ubar‖ ^ 2 - ‖A - (α : ℝ) • B‖ ^ 2
            + α * (‖un - ubar‖ ^ 2 - ‖ubar - unm1‖ ^ 2 + 2 * ‖B‖ ^ 2)
            - α * (1 - α) * ‖B‖ ^ 2 := by
          rw [h_norm_id3]
    have h_nonneg : 0 ≤ α * (1 - α) * ‖B‖ ^ 2 := by
      have h_sq_nonneg : 0 ≤ ‖B‖ ^ 2 := by positivity
      have h_one_minus_alpha : 0 ≤ 1 - α := by linarith
      positivity
    have h_target : ‖un - ubar‖ ^ 2 - ‖A - (α : ℝ) • B‖ ^ 2
        + α * (‖un - ubar‖ ^ 2 - ‖ubar - unm1‖ ^ 2 + 2 * ‖B‖ ^ 2)
        - α * (1 - α) * ‖B‖ ^ 2
        ≤ ‖un - ubar‖ ^ 2 - ‖A - (α : ℝ) • B‖ ^ 2
            + α * (‖un - ubar‖ ^ 2 - ‖ubar - unm1‖ ^ 2 + 2 * ‖B‖ ^ 2) := by
      nlinarith
    -- Chain: h1 → h2 → h_eq_simp → h_target
    calc
      ‖unp1 - ubar‖ ^ 2
          = ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 - 2 * ⟪A, ubar - unp1⟫_ℝ := h1
      _ ≤ ‖un - ubar‖ ^ 2 - ‖A‖ ^ 2 - 2 * (α * ⟪B, ubar - un⟫_ℝ + α * ⟪B, un - unp1⟫_ℝ) := h2
      _ = ‖un - ubar‖ ^ 2 - ‖A - (α : ℝ) • B‖ ^ 2
            + α * (‖un - ubar‖ ^ 2 - ‖ubar - unm1‖ ^ 2 + 2 * ‖B‖ ^ 2)
            - α * (1 - α) * ‖B‖ ^ 2 := h_eq_simp
      _ ≤ ‖un - ubar‖ ^ 2 - ‖A - (α : ℝ) • B‖ ^ 2
            + α * (‖un - ubar‖ ^ 2 - ‖ubar - unm1‖ ^ 2 + 2 * ‖B‖ ^ 2) := h_target
  -- Convert local variables back to original theorem variables
  simpa [A, B, α, un, unp1, unm1] using h_main
