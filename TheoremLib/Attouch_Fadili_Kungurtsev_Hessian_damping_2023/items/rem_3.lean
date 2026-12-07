import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_10
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_12
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_13

namespace AttouchFadiliKungurtsevHessianDamping2023

open ERealFunction Set Filter MeasureTheory
open scoped Topology

/-- The zero-error specialization of Theorems 5.2 and 5.3 for system (4). -/
theorem remark_5_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ α β : ℝ) (f : H → ℝ) (x dx y dy ξ : ℝ → H)
    (ht₀ : 0 < t₀) (hα : 3 < α) (hβ : 0 < β) (hf : IsGamma0 f)
    (hbelow : BddBelow (range f)) (hmin : (minimizers f).Nonempty)
    (hglobal : ∀ T, t₀ < T → AbsolutelyContinuousOnInterval x t₀ T ∧
      AbsolutelyContinuousOnInterval y t₀ T)
    (hdx : ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt x (dx t) t)
    (hdy : ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt y (dy t) t)
    (hdx_sq : ∀ T, t₀ < T → IntervalIntegrable (fun t => ‖dx t‖ ^ 2) volume t₀ T)
    (hξ_sq : ∀ T, t₀ < T → IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) volume t₀ T)
    (hsolution : ∀ᵐ t ∂volume.restrict (Ioi t₀),
      ξ t ∈ subdifferential f (x t) ∧
      dx t + β • ξ t - (1 / β - α / t) • x t + (1 / β) • y t = 0 ∧
      dy t - (1 / β - α / t + α * β / t ^ 2) • x t + (1 / β) • y t = 0) :
    let F (t : ℝ) := f (x t) - sInf (range f)
    let V (t : ℝ) := (1 / β - α / t) • x t - (1 / β) • y t
    ((∃ C T : ℝ, 0 ≤ C ∧ t₀ ≤ T ∧ ∀ t ≥ T, F t ≤ C / t ^ 2) ∧
      IntegrableOn (fun t => t * F t) (Ici t₀) ∧
      IntegrableOn (fun t => t ^ 2 * ‖ξ t‖ ^ 2) (Ici t₀) ∧
      IntegrableOn (fun t => t * ‖dx t‖ ^ 2) (Ici t₀) ∧
      (∃ C T : ℝ, 0 ≤ C ∧ t₀ ≤ T ∧ ∀ t ≥ T, ‖V t‖ ≤ C / t)) ∧
    ((∃ z ∈ minimizers f, Tendsto (fun t => toWeakSpace ℝ H (x t)) atTop
        (𝓝 (toWeakSpace ℝ H z))) ∧
      Tendsto (fun t => t ^ 2 * F t) atTop (𝓝 0) ∧
      Tendsto (fun t => t * ‖V t‖) atTop (𝓝 0)) := by
  have he_local (T : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => (0 : H)) t₀ T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
    intro s _ t _
    simp
  have hde : ∀ᵐ t : ℝ ∂volume.restrict (Ioi t₀),
      HasDerivAt (fun _ : ℝ => (0 : H)) 0 t :=
    Eventually.of_forall fun t => hasDerivAt_const t (0 : H)
  have he : IntegrableOn (fun t => t * ‖(0 : H) + β • (0 : H)‖) (Ici t₀) := by
    simpa only [smul_zero, add_zero, norm_zero, mul_zero] using
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ici t₀))
  refine ⟨?_, ?_⟩
  · simpa using theorem_5_2 t₀ α β f (fun _ => 0) (fun _ => 0) x dx y dy ξ
      ht₀ hα hβ hf hbelow hmin hglobal hdx hdy (fun T _ => he_local T) hde he
      hdx_sq hξ_sq (by simpa using hsolution)
  · simpa using theorem_5_3 t₀ α β f (fun _ => 0) (fun _ => 0) x dx y dy ξ
      ht₀ hα hβ hf hbelow hmin hglobal hdx hdy (fun T _ => he_local T) hde he
      hdx_sq hξ_sq (by simpa using hsolution)

/-- The zero-error specialization of Theorem 4.2 for the implicit equation (65). -/
theorem remark_5_1_implicit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ μ β : ℝ) (f : H → ℝ) (gradf : H → H)
    (x dx : ℝ → H) (xstar : H) (hstrong : IsStronglyConvex f μ)
    (hmin : ∀ z, f xstar ≤ f z) (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (htrajectory : ∃ ddx : ℝ → H, ∀ t ∈ Ici t₀,
      HasDerivWithinAt x (dx t) (Ici t₀) t ∧
      HasDerivWithinAt dx (ddx t) (Ici t₀) t ∧
      ddx t + (2 * Real.sqrt μ) • dx t + gradf (x t + β • dx t) = 0)
    (hβ : 0 ≤ β ∧ β ≤ 1 / (2 * Real.sqrt μ)) :
    let E (t : ℝ) := f (x t + β • dx t) - f xstar +
      (1 / 2 : ℝ) * ‖Real.sqrt μ • (x t - xstar) + dx t‖ ^ 2
    let c := min μ 1 / (4 * max (β ^ 2 * L ^ 2) 1)
    0 ≤ Real.sqrt (E t₀ / c) ∧
    (∀ t, t₀ ≤ t → E t ≤ E t₀ * Real.exp (-Real.sqrt μ / 2 * (t - t₀))) ∧
    Tendsto E atTop (𝓝 0) ∧ Tendsto (fun t => f (x t)) atTop (𝓝 (f xstar)) ∧
    Tendsto (fun t => ‖x t - xstar‖) atTop (𝓝 0) ∧
    Tendsto (fun t => ‖gradf (x t)‖) atTop (𝓝 0) ∧
    Tendsto (fun t => ‖dx t‖) atTop (𝓝 0) ∧
    (∀ p : ℝ, 0 < p →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, E t ≤ C / t ^ p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, f (x t) - f xstar ≤ C / t ^ p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ‖x t - xstar‖ ^ 2 ≤ C / t ^ p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ‖dx t‖ ^ 2 ≤ C / t ^ p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ‖gradf (x t)‖ ^ 2 ≤ C / t ^ p)) := by
  have he : IntegrableOn (fun _ : ℝ => ‖(0 : H)‖) (Ici t₀) := by
    simpa only [norm_zero] using
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ici t₀))
  obtain ⟨hbound, hE, hf, hx, hg, hv, hrates⟩ :=
    theorem_4_2 t₀ μ β f gradf x dx xstar (fun _ => 0) hstrong hmin hgradf L hL0 hL
      (by simpa [implicitFirstOrderVariable] using htrajectory) hβ he
  refine ⟨?_, ?_, hE, hf, hx, hg, hv, ?_⟩
  · simpa using hbound.1
  · simpa using hbound.2
  · intro p hp
    exact hrates p hp ⟨0, le_rfl, Eventually.of_forall fun t => by simp⟩

end AttouchFadiliKungurtsevHessianDamping2023
