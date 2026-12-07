import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_4
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_5
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_6
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_7

namespace Guler1991

private theorem step_le_mesh (r : ℕ → ℝ) (M j : ℕ) (hj : 0 < j)
    (hjM : j ≤ M) : r j ≤ mesh r M := by
  unfold mesh
  rw [dif_pos (lt_of_lt_of_le hj hjM)]
  exact Finset.le_sup' r (Finset.mem_Icc.mpr ⟨hj, hjM⟩)

private theorem residual_reconstruct {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {ρ : ℕ → ℝ} (P : ProximalPointTrajectory f ρ) (n : ℕ) (hn : 0 < n) :
    P.x (n - 1) = P.x n + ρ n • proximalResidual P ⟨n, hn⟩ := by
  have hne : ρ n ≠ 0 := by
    simpa [Nat.sub_add_cancel hn] using (ne_of_gt (P.positive (n - 1)))
  unfold proximalResidual
  change P.x (n - 1) = P.x n + ρ n • ((ρ n)⁻¹ • (P.x (n - 1) - P.x n))
  rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  module

theorem kobayashi_estimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : SetValuedOperator H H) (f : H → EReal) (ρ ρhat : ℕ → ℝ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex) (hAmono : A.IsMonotone)
    (P : ProximalPointTrajectory f ρ) (Phat : ProximalPointTrajectory f ρhat)
    (hPmem : ∀ n (hn : 0 < n), proximalResidual P ⟨n, hn⟩ ∈ A (P.x n))
    (hPhatmem : ∀ n (hn : 0 < n), proximalResidual Phat ⟨n, hn⟩ ∈ A (Phat.x n))
    (x xhat : ℕ → H) (σ σhat : ℕ → ℝ) (hx : x = P.x) (hxhat : xhat = Phat.x)
    (hσ : ∀ i, σ i = proximalTime ρ i) (hσhat : ∀ i, σhat i = proximalTime ρhat i)
    (k l N Nhat : ℕ) (hk : k ≤ N) (hl : l ≤ Nhat) (u a0u : H) (hu : u ∈ A.dom)
    (ha0u : IsLeastNormElement A u a0u) (d dhat : ℝ) (hd : d = mesh ρ N) (hdhat : dhat = mesh ρhat Nhat) :
    ‖x k - xhat l‖ ≤ ‖x 0 - u‖ + ‖xhat 0 - u‖ +
      Real.sqrt ((σ k - σhat l) ^ 2 + d * σ k + dhat * σhat l) * ‖a0u‖ := by
  subst x
  subst xhat
  have hleast := existsUnique_leastNormElement A
    (by rw [hA]; exact subdifferential_isMaximalMonotone hproper hconvex hclosed) hu
  have hbound (r : ℕ → ℝ) (T : ProximalPointTrajectory f r)
      (hmem : ∀ n (hn : 0 < n), proximalResidual T ⟨n, hn⟩ ∈ A (T.x n))
      (s : ℕ → ℝ) (hs : ∀ n, s n = proximalTime r n) (i : ℕ) :
      ‖T.x i - u‖ ≤ ‖T.x 0 - u‖ + s i * ‖a0u‖ := by
    obtain ⟨a, ⟨ha, hdist⟩, _⟩ := kobayashi_one_step_estimate
      A f r T hproper hclosed hconvex hA T.x s rfl hs
      (fun j => by simpa [proximalResidual] using hmem (j + 1) (Nat.succ_pos j)) i u hu
    rw [hleast.unique ha ha0u] at hdist
    exact hdist
  let Q : ℝ := ‖P.x 0 - u‖ + ‖Phat.x 0 - u‖
  let C : ℕ → ℕ → ℝ := fun i j =>
    Real.sqrt ((σ i - σhat j)^2 + d * σ i + dhat * σhat j)
  let B : ℕ → ℕ → Prop := fun i j =>
    ‖P.x i - Phat.x j‖ ≤ Q + C i j * ‖a0u‖
  have hσnonneg (i : ℕ) : 0 ≤ σ i := by
    rw [hσ i, proximalTime]
    exact Finset.sum_nonneg (fun q _ => (P.positive q).le)
  have hσhatnonneg (j : ℕ) : 0 ≤ σhat j := by
    rw [hσhat j, proximalTime]
    exact Finset.sum_nonneg (fun q _ => (Phat.positive q).le)
  have hσ0 : σ 0 = 0 := by simp [hσ, proximalTime]
  have hσhat0 : σhat 0 = 0 := by simp [hσhat, proximalTime]
  have hd0 : 0 ≤ d := by
    rw [hd]
    by_cases hN : 0 < N
    · have hle := step_le_mesh ρ N 1 (Nat.succ_pos 0) hN
      have hp := P.positive 0
      linarith
    · simp [mesh, hN]
  have hdhat0 : 0 ≤ dhat := by
    rw [hdhat]
    by_cases hN : 0 < Nhat
    · have hle := step_le_mesh ρhat Nhat 1 (Nat.succ_pos 0) hN
      have hp := Phat.positive 0
      linarith
    · simp [mesh, hN]
  have hrad (i j : ℕ) : 0 ≤ (σ i - σhat j)^2 + d * σ i + dhat * σhat j :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hd0 (hσnonneg i)))
      (mul_nonneg hdhat0 (hσhatnonneg j))
  have hCnonneg (i j : ℕ) : 0 ≤ C i j := by
    dsimp [C]
    exact Real.sqrt_nonneg _
  have hnorm : 0 ≤ ‖a0u‖ := norm_nonneg _
  have hboundary_left : ∀ i, i ≤ N → B i 0 := by
    intro i hiN
    have hsq : (σ i)^2 ≤ (C i 0)^2 := by
      have hterm : 0 ≤ d * σ i := mul_nonneg hd0 (hσnonneg i)
      have hsqrt : (C i 0)^2 = (σ i - σhat 0)^2 + d * σ i + dhat * σhat 0 := by
        dsimp [C]
        exact Real.sq_sqrt (hrad i 0)
      rw [hsqrt, hσhat0]
      nlinarith
    have hcoeff : σ i ≤ C i 0 :=
      (sq_le_sq₀ (hσnonneg i) (hCnonneg i 0)).mp hsq
    have hcoeff' : σ i * ‖a0u‖ ≤ C i 0 * ‖a0u‖ :=
      mul_le_mul_of_nonneg_right hcoeff hnorm
    have hone := hbound ρ P hPmem σ hσ i
    calc
      ‖P.x i - Phat.x 0‖ = ‖(P.x i - u) - (Phat.x 0 - u)‖ := by congr 1 <;> module
      _ ≤ ‖P.x i - u‖ + ‖Phat.x 0 - u‖ := norm_sub_le _ _
      _ ≤ (‖P.x 0 - u‖ + σ i * ‖a0u‖) + ‖Phat.x 0 - u‖ :=
        by linarith
      _ = Q + σ i * ‖a0u‖ := by dsimp [Q]; ring
      _ ≤ Q + C i 0 * ‖a0u‖ := by simpa [add_comm] using add_le_add_left hcoeff' Q
  have hboundary_right : ∀ j, j ≤ Nhat → B 0 j := by
    intro j hjN
    have hsq : (σhat j)^2 ≤ (C 0 j)^2 := by
      have hterm : 0 ≤ dhat * σhat j := mul_nonneg hdhat0 (hσhatnonneg j)
      have hsqrt : (C 0 j)^2 = (σ 0 - σhat j)^2 + d * σ 0 + dhat * σhat j := by
        dsimp [C]
        exact Real.sq_sqrt (hrad 0 j)
      rw [hsqrt, hσ0]
      nlinarith
    have hcoeff : σhat j ≤ C 0 j :=
      (sq_le_sq₀ (hσhatnonneg j) (hCnonneg 0 j)).mp hsq
    have hcoeff' : σhat j * ‖a0u‖ ≤ C 0 j * ‖a0u‖ :=
      mul_le_mul_of_nonneg_right hcoeff hnorm
    have hone := hbound ρhat Phat hPhatmem σhat hσhat j
    calc
      ‖P.x 0 - Phat.x j‖ = ‖Phat.x j - P.x 0‖ := norm_sub_rev _ _
      _ = ‖(Phat.x j - u) - (P.x 0 - u)‖ := by congr 1 <;> module
      _ ≤ ‖Phat.x j - u‖ + ‖P.x 0 - u‖ := norm_sub_le _ _
      _ ≤ (‖Phat.x 0 - u‖ + σhat j * ‖a0u‖) + ‖P.x 0 - u‖ :=
        by linarith
      _ = Q + σhat j * ‖a0u‖ := by dsimp [Q]; ring
      _ ≤ Q + C 0 j * ‖a0u‖ := by simpa [add_comm] using add_le_add_left hcoeff' Q
  have hrec : ∀ i j, 0 < i → 0 < j →
      ‖P.x i - Phat.x j‖ ≤
        kobayashiAlpha (ρ i) (ρhat j) * ‖P.x (i - 1) - Phat.x j‖ +
          kobayashiBeta (ρ i) (ρhat j) * ‖P.x i - Phat.x (j - 1)‖ := by
    intro i j hi hj
    have hiρ : 0 < ρ i := by simpa [Nat.sub_add_cancel hi] using P.positive (i - 1)
    have hjρhat : 0 < ρhat j := by simpa [Nat.sub_add_cancel hj] using Phat.positive (j - 1)
    have hraw := monotone_two_parameter_estimate A hAmono (ρ i) (ρhat j) hiρ.le hjρhat.le
      (hPmem i hi) (hPhatmem j hj)
    have hP := residual_reconstruct P i hi
    have hPhat := residual_reconstruct Phat j hj
    have hraw'' : (ρ i + ρhat j) * ‖P.x i - Phat.x j‖ ≤
        ρ i * ‖Phat.x (j - 1) - P.x i‖ + ρhat j * ‖P.x (i - 1) - Phat.x j‖ := by
      simpa only [← hP, ← hPhat] using hraw
    have hraw' : (ρ i + ρhat j) * ‖P.x i - Phat.x j‖ ≤
        ρhat j * ‖P.x (i - 1) - Phat.x j‖ + ρ i * ‖P.x i - Phat.x (j - 1)‖ := by
      calc
        _ ≤ ρ i * ‖Phat.x (j - 1) - P.x i‖ + ρhat j * ‖P.x (i - 1) - Phat.x j‖ := hraw''
        _ = _ := by rw [norm_sub_rev]; ring
    have hsum : 0 < ρ i + ρhat j := add_pos hiρ hjρhat
    have hdiv :
        kobayashiAlpha (ρ i) (ρhat j) * ‖P.x (i - 1) - Phat.x j‖ +
          kobayashiBeta (ρ i) (ρhat j) * ‖P.x i - Phat.x (j - 1)‖ =
          (ρhat j * ‖P.x (i - 1) - Phat.x j‖ + ρ i * ‖P.x i - Phat.x (j - 1)‖) /
            (ρ i + ρhat j) := by
      unfold kobayashiAlpha kobayashiBeta
      field_simp [hsum.ne']
    rw [hdiv]
    exact (le_div_iff₀ hsum).mpr (by simpa [mul_comm] using hraw')
  have hall : ∀ n : ℕ, ∀ i j : ℕ, i + j = n → i ≤ N → j ≤ Nhat → B i j := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i j hij hiN hjN
      by_cases hi0 : i = 0
      · subst i
        exact hboundary_right j hjN
      by_cases hj0 : j = 0
      · subst j
        exact hboundary_left i hiN
      have hi : 0 < i := Nat.pos_of_ne_zero hi0
      have hj : 0 < j := Nat.pos_of_ne_zero hj0
      have hipredN : i - 1 ≤ N := by omega
      have hjpredN : j - 1 ≤ Nhat := by omega
      have hpred1 : B (i - 1) j := ih ((i - 1) + j) (by omega) (i - 1) j (by omega) hipredN hjN
      have hpred2 : B i (j - 1) := ih (i + (j - 1)) (by omega) i (j - 1) (by omega) hiN hjpredN
      have hiρ : 0 < ρ i := by simpa [Nat.sub_add_cancel hi] using P.positive (i - 1)
      have hjρhat : 0 < ρhat j := by simpa [Nat.sub_add_cancel hj] using Phat.positive (j - 1)
      have hsum : 0 < ρ i + ρhat j := add_pos hiρ hjρhat
      have hα : 0 ≤ kobayashiAlpha (ρ i) (ρhat j) := by
        unfold kobayashiAlpha
        exact div_nonneg hjρhat.le hsum.le
      have hβ : 0 ≤ kobayashiBeta (ρ i) (ρhat j) := by
        unfold kobayashiBeta
        exact div_nonneg hiρ.le hsum.le
      have hαβ : kobayashiAlpha (ρ i) (ρhat j) + kobayashiBeta (ρ i) (ρhat j) = 1 := by
        unfold kobayashiAlpha kobayashiBeta
        field_simp [hsum.ne']
        ring
      have hcoef := kobayashi_coefficient_bound ρ ρhat σ σhat d dhat i j hi hj
        (fun q => ⟨P.positive q, Phat.positive q⟩) hσ hσhat N Nhat hd hdhat hiN hjN
        (kobayashiAlpha (ρ i) (ρhat j)) (kobayashiBeta (ρ i) (ρhat j))
        (C (i - 1) j) (C i (j - 1)) (C i j) rfl rfl rfl rfl rfl
      have hcoef' :
          (kobayashiAlpha (ρ i) (ρhat j) * C (i - 1) j + kobayashiBeta (ρ i) (ρhat j) * C i (j - 1)) * ‖a0u‖ ≤
            C i j * ‖a0u‖ := by
        apply mul_le_mul_of_nonneg_right _ hnorm
        exact hcoef
      have hstep := hrec i j hi hj
      calc
        ‖P.x i - Phat.x j‖ ≤
            kobayashiAlpha (ρ i) (ρhat j) * ‖P.x (i - 1) - Phat.x j‖ +
              kobayashiBeta (ρ i) (ρhat j) * ‖P.x i - Phat.x (j - 1)‖ := hstep
        _ ≤ kobayashiAlpha (ρ i) (ρhat j) * (Q + C (i - 1) j * ‖a0u‖) +
              kobayashiBeta (ρ i) (ρhat j) * (Q + C i (j - 1) * ‖a0u‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hpred1 hα) (mul_le_mul_of_nonneg_left hpred2 hβ)
        _ = (kobayashiAlpha (ρ i) (ρhat j) + kobayashiBeta (ρ i) (ρhat j)) * Q +
              (kobayashiAlpha (ρ i) (ρhat j) * C (i - 1) j + kobayashiBeta (ρ i) (ρhat j) * C i (j - 1)) * ‖a0u‖ := by ring
        _ = Q + (kobayashiAlpha (ρ i) (ρhat j) * C (i - 1) j + kobayashiBeta (ρ i) (ρhat j) * C i (j - 1)) * ‖a0u‖ := by simp [hαβ]
        _ ≤ Q + C i j * ‖a0u‖ := by simpa [add_comm] using add_le_add_left hcoef' Q
  exact hall (k + l) k l rfl hk hl

end Guler1991
