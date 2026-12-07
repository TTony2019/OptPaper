import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_1
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_3
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.thm_2
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.prop_2
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_def_1
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_def_2
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_thm_1

namespace AttouchComplexity

private theorem bestAVDConstant_le_initial_energy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (S : Set H) (α t0 : ℝ)
    (xStar : H) (x v a : ℝ → H) (hbelow : BddBelow (Set.range P.f))
    (hconvex : ConvexOn ℝ Set.univ P.f) (hxStar : xStar ∈ S)
    (hmin : ∀ z, z ∈ S ↔ P.f z = sInf (Set.range P.f)) (hα : 3 ≤ α)
    (htraj : IsAVDTrajectory P α t0 x v a) :
    bestAVDConstant P α t0 x ≤ avdLyapunovEnergy P α xStar x v t0 := by
  have hinf (z : H) : sInf (Set.range P.f) ≤ P.f z :=
    csInf_le hbelow ⟨z, rfl⟩
  have hlyap := avd_lyapunov_value_estimate P S α t0 xStar x v a hconvex
    ⟨hxStar, hmin, hinf⟩ hα htraj
  have hnonempty : {C : ℝ | 3 ≤ α ∧ ∀ t, t0 ≤ t →
      P.f (x t) - sInf (Set.range P.f) ≤ C / t ^ 2}.Nonempty :=
    ⟨avdLyapunovEnergy P α xStar x v t0, hα, hlyap.2⟩
  have hbounded : BddBelow {C : ℝ | 3 ≤ α ∧ ∀ t, t0 ≤ t →
      P.f (x t) - sInf (Set.range P.f) ≤ C / t ^ 2} := by
    refine ⟨0, ?_⟩
    rintro C ⟨_, hC⟩
    have ht0pos : 0 < t0 := htraj.2.1
    have hgap : 0 ≤ P.f (x t0) - sInf (Set.range P.f) := sub_nonneg.mpr (hinf _)
    have hdiv : 0 ≤ C / t0 ^ 2 := hgap.trans (hC t0 le_rfl)
    have hsq : 0 < t0 ^ 2 := sq_pos_of_pos ht0pos
    simpa using (le_div_iff₀ hsq).mp hdiv
  unfold bestAVDConstant
  exact csInf_le hbounded ⟨hα, hlyap.2⟩

/-- Corollary 6: the best constant has quadratic upper growth and diverges for nonminimal data. -/
theorem best_avd_constant_growth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : AVDProblem H) (S : Set H) (x0 x1 : H) (t0 : ℝ)
    (x v a : ℝ → ℝ → H) (hnotmin : x0 ∉ S)
    (hmin : ∀ z, z ∈ S ↔ P.f z = sInf (Set.range P.f))
    (hbelow : BddBelow (Set.range P.f)) (hconvex : ConvexOn ℝ Set.univ P.f)
    (hS : S.Nonempty)
    (hgrad_lipschitz : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧ ∀ u w : H,
      ‖u‖ ≤ r → ‖w‖ ≤ r → ‖P.grad u - P.grad w‖ ≤ L * ‖u - w‖)
    (hsol : ∀ α, 3 ≤ α → IsAVDTrajectory P α t0 (x α) (v α) (a α) ∧
      x α t0 = x0 ∧ v α t0 = x1) :
    (∃ C : ℝ, 0 < C ∧ ∀ α, 3 ≤ α →
      bestAVDConstant P α t0 (x α) ≤ C * (1 + α ^ 2)) ∧
    Filter.Tendsto (fun α : ℝ => bestAVDConstant P α t0 (x α)) Filter.atTop Filter.atTop := by
  rcases hS with ⟨xStar, hxStar⟩
  let gap : ℝ := P.f x0 - sInf (Set.range P.f)
  let K : ℝ := ‖x0 - xStar‖ + |t0| * ‖x1‖
  let A : ℝ := t0 ^ 2 * gap
  let C : ℝ := A + K ^ 2 / 2 + 1
  have hinf (z : H) : sInf (Set.range P.f) ≤ P.f z := csInf_le hbelow ⟨z, rfl⟩
  have hgap : 0 ≤ gap := sub_nonneg.mpr (hinf x0)
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg t0) hgap
  have hK : 0 ≤ K := by positivity
  have hC : 0 < C := by dsimp [C]; nlinarith [sq_nonneg K]
  refine ⟨⟨C, hC, ?_⟩, ?_⟩
  · intro α hα
    have htraj := (hsol α hα).1
    have hx0 := (hsol α hα).2.1
    have hv0 := (hsol α hα).2.2
    have hbest := @bestAVDConstant_le_initial_energy H _ _ P S α t0 xStar (x α) (v α) (a α)
      hbelow hconvex hxStar hmin hα htraj
    have hα0 : 0 ≤ α := by linarith
    have hαm1 : 0 ≤ α - 1 := by linarith
    have hnorm : ‖(α - 1) • (x0 - xStar) + t0 • x1‖ ≤ α * K := by
      calc
        _ ≤ ‖(α - 1) • (x0 - xStar)‖ + ‖t0 • x1‖ := norm_add_le _ _
        _ = |α - 1| * ‖x0 - xStar‖ + |t0| * ‖x1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = (α - 1) * ‖x0 - xStar‖ + |t0| * ‖x1‖ := by rw [abs_of_nonneg hαm1]
        _ ≤ α * K := by
          dsimp [K]
          nlinarith [norm_nonneg (x0 - xStar), mul_nonneg (abs_nonneg t0) (norm_nonneg x1)]
    have hnormsq : ‖(α - 1) • (x0 - xStar) + t0 • x1‖ ^ 2 ≤ (α * K) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hα0 hK)).mpr hnorm
    calc
      bestAVDConstant P α t0 (x α) ≤ avdLyapunovEnergy P α xStar (x α) (v α) t0 := hbest
      _ = A + (1 / 2 : ℝ) * ‖(α - 1) • (x0 - xStar) + t0 • x1‖ ^ 2 := by
        dsimp [avdLyapunovEnergy, A, gap]
        rw [hx0, hv0]
      _ ≤ C * (1 + α ^ 2) := by
        dsimp [C]
        nlinarith [sq_nonneg K, sq_nonneg α]
  · exact @best_avd_constant_tends_to_infinity H _ _ _ P S x0 x1 t0 x v a hnotmin hmin hbelow
      hconvex ⟨xStar, hxStar⟩ hgrad_lipschitz hsol

end AttouchComplexity
