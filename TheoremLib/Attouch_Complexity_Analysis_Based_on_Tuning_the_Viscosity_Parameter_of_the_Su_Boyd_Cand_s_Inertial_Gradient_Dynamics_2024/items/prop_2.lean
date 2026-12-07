import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_1
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_3
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.prop_1
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_thm_1

namespace AttouchComplexity

open Filter

/-- Proposition 5: the best AVD `t⁻²` constant diverges for nonminimal data. -/
theorem best_avd_constant_tends_to_infinity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : AVDProblem H) (S : Set H) (x0 x1 : H) (t0 : ℝ)
    (x v a : ℝ → ℝ → H) (hnotmin : x0 ∉ S)
    (hmin : ∀ z, z ∈ S ↔ P.f z = sInf (Set.range P.f))
    (hbelow : BddBelow (Set.range P.f)) (hconvex : ConvexOn ℝ Set.univ P.f)
    (hS : S.Nonempty) :
    (hgrad_lipschitz : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧ ∀ u w : H,
      ‖u‖ ≤ r → ‖w‖ ≤ r → ‖P.grad u - P.grad w‖ ≤ L * ‖u - w‖) →
    (∀ α, 3 ≤ α → IsAVDTrajectory P α t0 (x α) (v α) (a α) ∧
      x α t0 = x0 ∧ v α t0 = x1) →
    Tendsto (fun α : ℝ => bestAVDConstant P α t0 (x α)) atTop atTop := by
  intro hgrad_lipschitz hsol
  let delta : ℝ := P.f x0 - sInf (Set.range P.f)
  have hinf (z : H) : sInf (Set.range P.f) ≤ P.f z :=
    csInf_le hbelow ⟨z, rfl⟩
  have hdelta : 0 < delta := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (hinf x0)
    intro heq
    exact hnotmin ((hmin x0).mpr heq.symm)
  rcases hsol 3 (by norm_num) with ⟨htraj3, hx03, hv03⟩
  have hcont : Continuous P.f := htraj3.1.1.continuous
  have hfreeze : ∀ t, t0 ≤ t → Tendsto (fun α : ℝ => x α t) atTop (nhds x0) :=
    (@avd_trajectories_tend_to_initial_point H _ _ _ P hbelow t0 x0 x1 x v a
      hgrad_lipschitz hsol).1
  rcases hS with ⟨xStar, hxStar⟩
  have hnonempty : ∀ ⦃α : ℝ⦄, 3 ≤ α →
      {C : ℝ | 3 ≤ α ∧ ∀ t, t0 ≤ t →
        P.f (x α t) - sInf (Set.range P.f) ≤ C / t ^ 2}.Nonempty := by
    intro α hα
    refine ⟨avdLyapunovEnergy P α xStar (x α) (v α) t0, hα, ?_⟩
    exact (avd_lyapunov_value_estimate P S α t0 xStar (x α) (v α) (a α) hconvex
      ⟨hxStar, hmin, hinf⟩ hα (hsol α hα).1).2
  have hfixed : ∀ T : ℝ, t0 < T →
      ∀ᶠ α : ℝ in atTop, delta / 2 * T ^ 2 ≤ bestAVDConstant P α t0 (x α) := by
    intro T hT
    have hT0 : t0 ≤ T := hT.le
    have hTpos : 0 < T := (htraj3.2.1).trans_le hT0
    have hval : Tendsto (fun α : ℝ => P.f (x α T)) atTop (nhds (P.f x0)) :=
      hcont.continuousAt.tendsto.comp (hfreeze T hT0)
    have hopen : ∀ᶠ α : ℝ in atTop,
        P.f (x α T) ∈ Set.Ioi (sInf (Set.range P.f) + delta / 2) := by
      apply hval.eventually
      apply Ioi_mem_nhds
      dsimp [delta]
      linarith
    filter_upwards [hopen, eventually_ge_atTop (3 : ℝ)] with α hαval hα
    unfold bestAVDConstant
    apply le_csInf (hnonempty hα)
    intro C hC
    have hgap : delta / 2 ≤ P.f (x α T) - sInf (Set.range P.f) := by
      change sInf (Set.range P.f) + delta / 2 < P.f (x α T) at hαval
      linarith
    have hsq : 0 < T ^ 2 := sq_pos_of_pos hTpos
    exact (le_div_iff₀ hsq).mp (hgap.trans (hC.2 T hT0))
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max (max t0 1) (2 * b / delta) < n := exists_nat_gt _
  let T : ℝ := n
  have hTone : 1 < T := by
    dsimp [T]
    exact lt_of_le_of_lt (le_max_right t0 1) (lt_of_le_of_lt (le_max_left _ _) hn)
  have hT : t0 < T := by
    dsimp [T]
    exact lt_of_le_of_lt (le_max_left t0 1) (lt_of_le_of_lt (le_max_left _ _) hn)
  have hratio : 2 * b < delta * T := by
    have hraw : 2 * b / delta < T := by
      dsimp [T]
      exact lt_of_le_of_lt (le_max_right _ _) hn
    nlinarith [(div_lt_iff₀ hdelta).mp hraw]
  have htarget : b ≤ delta / 2 * T ^ 2 := by
    have hTnonneg : 0 ≤ T := by linarith
    have hTsq : T ≤ T ^ 2 := by nlinarith
    nlinarith
  filter_upwards [hfixed T hT] with α hα
  exact htarget.trans hα

end AttouchComplexity
