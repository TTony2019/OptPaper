import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_3
import Foundation.Differentiation.Gateaux
namespace AttouchFadiliKungurtsevHessianDamping2023

private theorem beta_pos_on_Ici {t₀ : ℝ} (β : ℝ → ℝ)
    (hβ_bdd : BddBelow (Set.image β (Set.Ici t₀)))
    (hβ_inf : 0 < sInf (Set.image β (Set.Ici t₀))) {t : ℝ} (ht : t₀ ≤ t) :
    0 < β t := by
  exact lt_of_lt_of_le hβ_inf (csInf_le hβ_bdd ⟨t, ht, rfl⟩)

private theorem firstOrderVariable_deriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t₀ t : ℝ} (ht : t ∈ Set.Ici t₀)
    {β dβ : ℝ → ℝ} {x dx y : ℝ → H} {acc : H}
    (hβ_deriv : HasDerivWithinAt β (dβ t) (Set.Ici t₀) t)
    (hddx : HasDerivWithinAt dx acc (Set.Ici t₀) t)
    (hdx : HasDerivWithinAt x (dx t) (Set.Ici t₀) t)
    (hy : ∀ s ∈ Set.Ici t₀, y s = x s + β s • dx s) :
    HasDerivWithinAt y (dx t + β t • acc + dβ t • dx t) (Set.Ici t₀) t := by
  simpa only [add_assoc] using (hdx.add (hβ_deriv.smul hddx)).congr_of_mem hy ht

/-- Theorem 2.3: equivalence of implicit second- and first-order formulations. -/
theorem theorem_2_3 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α : ℝ) (β dβ : ℝ → ℝ) (f : H → ℝ) (gradf : H → H) (e x dx y : ℝ → H)
    (x₀ dx₀ : H) (_hα : 0 ≤ α) (_ht₀ : 0 < t₀)
    (hβ_bdd : BddBelow (Set.image β (Set.Ici t₀)))
    (hβ : 0 < sInf (Set.image β (Set.Ici t₀)))
    (_hf : ContDiff ℝ 1 f) (_hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (hβ_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt β (dβ t) (Set.Ici t₀) t)
    (hdx : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (dx t) (Set.Ici t₀) t) :
    ((∀ t ∈ Set.Ici t₀, ∃ acc : H, HasDerivWithinAt dx acc (Set.Ici t₀) t ∧
        acc + (α / t) • dx t + gradf (y t) + e t = 0) ∧
      (∀ t ∈ Set.Ici t₀, y t = implicitFirstOrderVariable x dx β t) ∧
      x t₀ = x₀ ∧ dx t₀ = dx₀) ↔
    ((∀ t ∈ Set.Ici t₀, dx t + (1 / β t) • x t - (1 / β t) • y t = 0) ∧
      (∀ t ∈ Set.Ici t₀, ∃ vel : H, HasDerivWithinAt y vel (Set.Ici t₀) t ∧
        vel + β t • (gradf (y t) + e t) +
          ((1 - (α / t) * β t + dβ t) / β t) • (x t - y t) = 0) ∧
      x t₀ = x₀ ∧ y t₀ = x₀ + β t₀ • dx₀) := by
  have aux_of_first {t : ℝ} (ht : t ∈ Set.Ici t₀)
      (hfirst : dx t + (1 / β t) • x t - (1 / β t) • y t = 0) :
      y t = x t + β t • dx t := by
    have hne : β t ≠ 0 := ne_of_gt (beta_pos_on_Ici β hβ_bdd hβ ht)
    have hinv : β t * (1 / β t) = 1 := by field_simp
    have hscaled := congrArg (fun v : H => β t • v) hfirst
    simp only [smul_sub, smul_add, smul_smul, hinv, one_smul, smul_zero] at hscaled
    simpa [add_comm] using (sub_eq_zero.mp hscaled).symm
  constructor
  · rintro ⟨hode, hy, hx₀, hdx₀⟩
    change (∀ t ∈ Set.Ici t₀, y t = x t + β t • dx t) at hy
    refine ⟨?_, ?_, hx₀, ?_⟩
    · intro t ht
      have hne : β t ≠ 0 := ne_of_gt (beta_pos_on_Ici β hβ_bdd hβ ht)
      rw [hy t ht]
      simp only [smul_add, smul_smul]
      have hinv : 1 / β t * β t = 1 := by field_simp
      rw [hinv]
      simp [add_comm]
    · intro t ht
      obtain ⟨acc, hacc, hode_t⟩ := hode t ht
      have hne : β t ≠ 0 := ne_of_gt (beta_pos_on_Ici β hβ_bdd hβ ht)
      have hxy : x t - y t = -β t • dx t := by
        rw [hy t ht, neg_smul]
        abel
      refine ⟨_, firstOrderVariable_deriv ht (hβ_deriv t ht) hacc (hdx t ht) hy, ?_⟩
      have hdy' : dx t + β t • acc + dβ t • dx t =
          (1 - (α / t) * β t + dβ t) • dx t - β t • (gradf (y t) + e t) := by
        have hode'' : acc + ((α / t) • dx t + (gradf (y t) + e t)) = 0 := by
          simpa [add_assoc] using hode_t
        rw [eq_neg_of_add_eq_zero_left hode'']
        module
      rw [hdy', hxy]
      rw [neg_smul, smul_neg, smul_smul, div_mul_cancel₀ _ hne]
      abel
    · calc
        y t₀ = x t₀ + β t₀ • dx t₀ := hy t₀ Set.self_mem_Ici
        _ = x₀ + β t₀ • dx₀ := by rw [hx₀, hdx₀]
  · rintro ⟨hfirst, hsecond, hx₀, hy₀⟩
    have hy : ∀ t ∈ Set.Ici t₀, y t = x t + β t • dx t :=
      fun t ht => aux_of_first ht (hfirst t ht)
    refine ⟨?_, hy, hx₀, ?_⟩
    swap
    · have h := hy t₀ Set.self_mem_Ici
      rw [hx₀, hy₀] at h
      have hs : β t₀ • (dx t₀ - dx₀) = 0 := by
        rw [smul_sub, ← add_left_cancel h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_left
        (ne_of_gt (beta_pos_on_Ici β hβ_bdd hβ (t := t₀) le_rfl)))
    intro t ht
    have hne : β t ≠ 0 := ne_of_gt (beta_pos_on_Ici β hβ_bdd hβ ht)
    obtain ⟨vel, hvel, hsecond'⟩ := hsecond t ht
    have hquot : ∀ s ∈ Set.Ici t₀, dx s = (β s)⁻¹ • (y s - x s) := by
      intro s hs
      have hne_s : β s ≠ 0 := ne_of_gt (beta_pos_on_Ici β hβ_bdd hβ hs)
      rw [hy s hs, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne_s, one_smul]
    have hd : DifferentiableWithinAt ℝ dx (Set.Ici t₀) t :=
      (((hβ_deriv t ht).differentiableWithinAt.inv hne).smul
        (hvel.sub (hdx t ht)).differentiableWithinAt).congr hquot (hquot t ht)
    let acc := derivWithin dx (Set.Ici t₀) t
    have hacc : HasDerivWithinAt dx acc (Set.Ici t₀) t := hd.hasDerivWithinAt
    have hdy_formula := (uniqueDiffOn_Ici t₀ t ht).eq_deriv _ hvel
      (firstOrderVariable_deriv ht (hβ_deriv t ht) hacc (hdx t ht) hy)
    have hxy : x t - y t = -β t • dx t := by
      rw [hy t ht, neg_smul]
      abel
    rw [hdy_formula, hxy] at hsecond'
    rw [neg_smul, smul_neg, smul_smul, div_mul_cancel₀ _ hne] at hsecond'
    refine ⟨acc, hacc, ?_⟩
    apply (smul_eq_zero.mp ?_).resolve_left hne
    calc
      β t • (acc + (α / t) • dx t + gradf (y t) + e t) =
          dx t + β t • acc + dβ t • dx t + β t • (gradf (y t) + e t) -
            (1 - (α / t) * β t + dβ t) • dx t := by module
      _ = 0 := by simpa [sub_eq_add_neg] using hsecond'
end AttouchFadiliKungurtsevHessianDamping2023
