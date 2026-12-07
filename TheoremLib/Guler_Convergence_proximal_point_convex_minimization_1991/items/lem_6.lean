import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_7

namespace Guler1991

/-- Coefficients used in the Kobayashi estimate (`mesh` and `kobayashiC`
come from `def_7`). -/
private noncomputable def kobAlpha (rho rhohat : ℝ) : ℝ := rhohat / (rho + rhohat)
private noncomputable def kobBeta (rho rhohat : ℝ) : ℝ := rho / (rho + rhohat)

private theorem proximalTime_pred_eq_sub (rho : ℕ → ℝ) (k : ℕ) (hk : 0 < k) :
    proximalTime rho (k - 1) = proximalTime rho k - rho k := by
  rw [show k = (k - 1) + 1 by omega]
  simp [proximalTime, Finset.sum_range_succ]

private theorem le_mesh_of_pos_le (rho : ℕ → ℝ) (N j : ℕ) (hj : 0 < j)
    (hjN : j ≤ N) : rho j ≤ mesh rho N := by
  unfold mesh
  simp only [dif_pos (lt_of_lt_of_le hj hjN)]
  exact Finset.le_sup' (f := rho) (Finset.mem_Icc.mpr ⟨hj, hjN⟩)

private theorem kobayashiC_sq (s sh d dh : ℝ)
    (hR : 0 ≤ (s - sh)^2 + d * s + dh * sh) :
    kobayashiC s sh d dh ^ 2 = (s - sh)^2 + d * s + dh * sh := by
  exact Real.sq_sqrt hR

theorem kobayashi_coefficient_bound (rho rhohat : ℕ → ℝ) (sigma sigmahat : ℕ → ℝ)
    (d dhat : ℝ) (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hpositive : ∀ i, 0 < rho (i + 1) ∧ 0 < rhohat (i + 1))
    (hsigma : ∀ i, sigma i = proximalTime rho i)
    (hsigmahat : ∀ i, sigmahat i = proximalTime rhohat i)
    (N Nhat : ℕ) (hd : d = mesh rho N) (hdhat : dhat = mesh rhohat Nhat)
    (hkN : k ≤ N) (hlNhat : l ≤ Nhat)
    (alpha beta ckm1l cklm1 ckl : ℝ)
    (halpha : alpha = kobAlpha (rho k) (rhohat l))
    (hbeta : beta = kobBeta (rho k) (rhohat l))
    (hkm1l : ckm1l = kobayashiC (sigma (k - 1)) (sigmahat l) d dhat)
    (hklm1 : cklm1 = kobayashiC (sigma k) (sigmahat (l - 1)) d dhat)
    (hkl : ckl = kobayashiC (sigma k) (sigmahat l) d dhat) :
    alpha * ckm1l + beta * cklm1 ≤ ckl := by
  have ha_pos : 0 < rho k := by
    simpa only [Nat.sub_add_cancel hk] using (hpositive (k - 1)).1
  have hb_pos : 0 < rhohat l := by
    simpa only [Nat.sub_add_cancel hl] using (hpositive (l - 1)).2
  have ha_le_d : rho k ≤ d := by
    rw [hd]
    exact le_mesh_of_pos_le rho N k hk hkN
  have hb_le_dhat : rhohat l ≤ dhat := by
    rw [hdhat]
    exact le_mesh_of_pos_le rhohat Nhat l hl hlNhat
  have hsum_pos : 0 < rho k + rhohat l := add_pos ha_pos hb_pos
  have hd_nonneg : 0 ≤ d := le_trans ha_pos.le ha_le_d
  have hdhat_nonneg : 0 ≤ dhat := le_trans hb_pos.le hb_le_dhat
  have hsigma_nonneg (i : ℕ) : 0 ≤ sigma i := by
    rw [hsigma]
    apply Finset.sum_nonneg
    intro j hj
    exact (hpositive j).1.le
  have hsigmahat_nonneg (i : ℕ) : 0 ≤ sigmahat i := by
    rw [hsigmahat]
    apply Finset.sum_nonneg
    intro j hj
    exact (hpositive j).2.le
  have hsigmapred : sigma (k - 1) = sigma k - rho k := by
    rw [hsigma, hsigma]
    exact proximalTime_pred_eq_sub rho k hk
  have hsigmahatpred : sigmahat (l - 1) = sigmahat l - rhohat l := by
    rw [hsigmahat, hsigmahat]
    exact proximalTime_pred_eq_sub rhohat l hl
  subst alpha
  subst beta
  subst ckm1l
  subst cklm1
  subst ckl
  have halpha_nonneg : 0 ≤ kobAlpha (rho k) (rhohat l) :=
    div_nonneg hb_pos.le hsum_pos.le
  have hbeta_nonneg : 0 ≤ kobBeta (rho k) (rhohat l) :=
    div_nonneg ha_pos.le hsum_pos.le
  have halpha_add_beta : kobAlpha (rho k) (rhohat l) + kobBeta (rho k) (rhohat l) = 1 := by
    unfold kobAlpha kobBeta
    field_simp [hsum_pos.ne']
    ring
  have halphabeta_nonneg : 0 ≤ kobAlpha (rho k) (rhohat l) * kobBeta (rho k) (rhohat l) :=
    mul_nonneg halpha_nonneg hbeta_nonneg
  let R1 := (sigma (k - 1) - sigmahat l)^2 + d * sigma (k - 1) + dhat * sigmahat l
  let R2 := (sigma k - sigmahat (l - 1))^2 + d * sigma k + dhat * sigmahat (l - 1)
  let R := (sigma k - sigmahat l)^2 + d * sigma k + dhat * sigmahat l
  have hR1_nonneg : 0 ≤ R1 := by
    dsimp [R1]
    exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hd_nonneg (hsigma_nonneg _)))
      (mul_nonneg hdhat_nonneg (hsigmahat_nonneg _))
  have hR2_nonneg : 0 ≤ R2 := by
    dsimp [R2]
    exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hd_nonneg (hsigma_nonneg _)))
      (mul_nonneg hdhat_nonneg (hsigmahat_nonneg _))
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hd_nonneg (hsigma_nonneg _)))
      (mul_nonneg hdhat_nonneg (hsigmahat_nonneg _))
  have hckm1l_sq : kobayashiC (sigma (k - 1)) (sigmahat l) d dhat ^ 2 = R1 :=
    kobayashiC_sq _ _ _ _ hR1_nonneg
  have hcklm1_sq : kobayashiC (sigma k) (sigmahat (l - 1)) d dhat ^ 2 = R2 :=
    kobayashiC_sq _ _ _ _ hR2_nonneg
  have hckl_sq : kobayashiC (sigma k) (sigmahat l) d dhat ^ 2 = R :=
    kobayashiC_sq _ _ _ _ hR_nonneg
  have hweighted : kobAlpha (rho k) (rhohat l) * R1 + kobBeta (rho k) (rhohat l) * R2 ≤ R := by
    have hfactor_nonneg : 0 ≤ (rho k * rhohat l) / (rho k + rhohat l) :=
      div_nonneg (mul_nonneg ha_pos.le hb_pos.le) hsum_pos.le
    have hdiff_nonpos : (rho k - d) + (rhohat l - dhat) ≤ 0 := by linarith
    have hcorrection : (rho k * rhohat l) / (rho k + rhohat l) *
        ((rho k - d) + (rhohat l - dhat)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfactor_nonneg hdiff_nonpos
    have hid : kobAlpha (rho k) (rhohat l) * R1 + kobBeta (rho k) (rhohat l) * R2 =
        R + (rho k * rhohat l) / (rho k + rhohat l) * ((rho k - d) + (rhohat l - dhat)) := by
      dsimp [R1, R2, R]
      rw [hsigmapred, hsigmahatpred]
      unfold kobAlpha kobBeta
      field_simp [hsum_pos.ne']
      ring
    rw [hid]
    linarith
  have hjensen_id :
      kobAlpha (rho k) (rhohat l) * kobayashiC (sigma (k - 1)) (sigmahat l) d dhat ^ 2 +
        kobBeta (rho k) (rhohat l) * kobayashiC (sigma k) (sigmahat (l - 1)) d dhat ^ 2 -
          (kobAlpha (rho k) (rhohat l) * kobayashiC (sigma (k - 1)) (sigmahat l) d dhat +
            kobBeta (rho k) (rhohat l) * kobayashiC (sigma k) (sigmahat (l - 1)) d dhat)^2 =
        kobAlpha (rho k) (rhohat l) * kobBeta (rho k) (rhohat l) *
          (kobayashiC (sigma (k - 1)) (sigmahat l) d dhat - kobayashiC (sigma k) (sigmahat (l - 1)) d dhat)^2 := by
    have hbeta_eq : kobBeta (rho k) (rhohat l) = 1 - kobAlpha (rho k) (rhohat l) := by
      linarith [halpha_add_beta]
    rw [hbeta_eq]
    ring
  have hjensen :
      (kobAlpha (rho k) (rhohat l) * kobayashiC (sigma (k - 1)) (sigmahat l) d dhat +
        kobBeta (rho k) (rhohat l) * kobayashiC (sigma k) (sigmahat (l - 1)) d dhat)^2 ≤
      kobAlpha (rho k) (rhohat l) * kobayashiC (sigma (k - 1)) (sigmahat l) d dhat ^ 2 +
        kobBeta (rho k) (rhohat l) * kobayashiC (sigma k) (sigmahat (l - 1)) d dhat ^ 2 := by
    nlinarith [mul_nonneg halphabeta_nonneg
      (sq_nonneg (kobayashiC (sigma (k - 1)) (sigmahat l) d dhat -
        kobayashiC (sigma k) (sigmahat (l - 1)) d dhat))]
  have hsquared :
      (kobAlpha (rho k) (rhohat l) * kobayashiC (sigma (k - 1)) (sigmahat l) d dhat +
        kobBeta (rho k) (rhohat l) * kobayashiC (sigma k) (sigmahat (l - 1)) d dhat)^2 ≤
      kobayashiC (sigma k) (sigmahat l) d dhat ^ 2 := by
    calc
      _ ≤ kobAlpha (rho k) (rhohat l) * kobayashiC (sigma (k - 1)) (sigmahat l) d dhat ^ 2 +
          kobBeta (rho k) (rhohat l) * kobayashiC (sigma k) (sigmahat (l - 1)) d dhat ^ 2 := hjensen
      _ = kobAlpha (rho k) (rhohat l) * R1 + kobBeta (rho k) (rhohat l) * R2 := by rw [hckm1l_sq, hcklm1_sq]
      _ ≤ R := hweighted
      _ = _ := hckl_sq.symm
  apply (sq_le_sq₀ _ (Real.sqrt_nonneg _)).mp hsquared
  exact add_nonneg
    (mul_nonneg halpha_nonneg (Real.sqrt_nonneg _))
    (mul_nonneg hbeta_nonneg (Real.sqrt_nonneg _))

end Guler1991
