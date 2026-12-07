import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_2
import Foundation.Differentiation.Gateaux

namespace AttouchFadiliKungurtsevHessianDamping2023

private theorem deriv_eq_zero_of_eq_zero_on_Ici {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (t₀ t : ℝ) (F : ℝ → H) (v : H) (ht : t₀ ≤ t)
    (hF : HasDerivWithinAt F v (Set.Ici t₀) t)
    (hzero : ∀ s, t₀ ≤ s → F s = 0) : v = 0 := by
  have hEq : F =ᶠ[nhdsWithin t (Set.Ici t₀)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hzero s hs
  have hF' : HasDerivWithinAt (fun _ : ℝ => (0 : H)) v (Set.Ici t₀) t :=
    hF.congr_of_eventuallyEq hEq.symm (hzero t ht).symm
  have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : H)) 0 (Set.Ici t₀) t :=
    (hasDerivAt_const t (0 : H)).hasDerivWithinAt
  have hv := (uniqueDiffOn_Ici t₀ t ht).eq hF' h0
  simpa using congrArg (fun L : ℝ →L[ℝ] H => L 1) hv

private theorem hasDerivAt_one_sub_beta_alpha_div (α β t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 - β * α / s) (β * α / t^2) t := by
  convert ((hasDerivAt_const t (1 : ℝ)).sub
    (((hasDerivAt_const t (β * α)).div (hasDerivAt_id t) ht))) using 1;
    simp only [id_eq]; field_simp [ht]; ring

private theorem explicit_equations_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t₀ α β : ℝ) (gradf : H → H) (e de x dx ddx dgradf y dy : ℝ → H)
    (x₀ dx₀ : H) (hβ : 0 < β) (ht₀ : 0 < t₀)
    (he : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt e (de t) (Set.Ici t₀) t)
    (hdx : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (dx t) (Set.Ici t₀) t)
    (hddx : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt dx (ddx t) (Set.Ici t₀) t)
    (hdgradf : ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt (fun s => gradf (x s)) (dgradf t) (Set.Ici t₀) t)
    (hdy : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt y (dy t) (Set.Ici t₀) t) :
    ((∀ t, t₀ ≤ t → ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t = 0) ∧
      x t₀ = x₀ ∧ dx t₀ = dx₀ ∧
      (∀ t, t₀ ≤ t → y t = -β • (dx t + β • gradf (x t)) +
        (1 - β * α / t) • x t - β^2 • e t)) ↔
    ((∀ t, t₀ ≤ t → dx t + β • (gradf (x t) + e t) - (1 / β - α / t) • x t + (1 / β) • y t = 0) ∧
      (∀ t, t₀ ≤ t → dy t - (1 / β - α / t + α * β / t^2) • x t + (1 / β) • y t = 0) ∧
      x t₀ = x₀ ∧ y t₀ = -β • (dx₀ + β • gradf x₀) + (1 - β * α / t₀) • x₀ - β^2 • e t₀) := by
  have hβne : β ≠ 0 := ne_of_gt hβ
  constructor
  · rintro ⟨hODE, hx0, hdx0, hydef⟩
    refine ⟨?_, ?_, hx0, ?_⟩
    · intro t ht
      rw [hydef t ht]
      rw [show (1 / β : ℝ) • (-β • (dx t + β • gradf (x t)) +
          (1 - β * α / t) • x t - β ^ 2 • e t) =
          -(dx t + β • gradf (x t)) + (1 / β - α / t) • x t - β • e t by
            rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
            have h1 : (1 / β : ℝ) * -β = -1 := by field_simp [hβne]
            have h2 : (1 / β : ℝ) * (1 - β * α / t) = 1 / β - α / t := by
              field_simp [hβne]
            have h3 : (1 / β : ℝ) * β ^ 2 = β := by field_simp [hβne]
            rw [h1, h2, h3]
            module]
      module
    · intro t ht
      have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ht₀ ht)
      have hcoef := (hasDerivAt_one_sub_beta_alpha_div α β t htne).hasDerivWithinAt
        (s := Set.Ici t₀)
      have hY :=
        (((hddx t ht).add ((hdgradf t ht).const_smul β)).const_smul (-β)).add
          (hcoef.smul (hdx t ht)) |>.sub ((he t ht).const_smul (β ^ 2))
      have hY' : HasDerivWithinAt
          (fun s : ℝ => -β • (dx s + β • gradf (x s)) +
            (1 - β * α / s) • x s - β ^ 2 • e s)
          (-β • (ddx t + β • dgradf t) +
            (β * α / t ^ 2) • x t + (1 - β * α / t) • dx t - β ^ 2 • de t)
          (Set.Ici t₀) t := by
        convert hY using 1; module
      have hdyEq : dy t =
          -β • (ddx t + β • dgradf t) +
            (β * α / t ^ 2) • x t + (1 - β * α / t) • dx t - β ^ 2 • de t := by
        have hDiff := (hdy t ht).sub hY'
        have hzero : ∀ s, t₀ ≤ s →
            y s - (-β • (dx s + β • gradf (x s)) +
              (1 - β * α / s) • x s - β ^ 2 • e s) = 0 := by
          intro s hs
          rw [hydef s hs]
          module
        have hz := deriv_eq_zero_of_eq_zero_on_Ici t₀ t
          (fun s : ℝ => y s - (-β • (dx s + β • gradf (x s)) +
            (1 - β * α / s) • x s - β ^ 2 • e s))
          (dy t - (-β • (ddx t + β • dgradf t) +
            (β * α / t ^ 2) • x t + (1 - β * α / t) • dx t - β ^ 2 • de t)) ht hDiff hzero
        exact sub_eq_zero.mp hz
      have hddxEq : ddx t =
          -((α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t) := by
        rw [eq_neg_iff_add_eq_zero]
        simpa [add_assoc] using hODE t ht
      have hscaled : (1 / β : ℝ) •
          (-β • (dx t + β • gradf (x t)) + (1 - β * α / t) • x t - β ^ 2 • e t) =
          -(dx t + β • gradf (x t)) + (1 / β - α / t) • x t - β • e t := by
        rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
        have h1 : (1 / β : ℝ) * -β = -1 := by field_simp [hβne]
        have h2 : (1 / β : ℝ) * (1 - β * α / t) = 1 / β - α / t := by
          field_simp [hβne]
        have h3 : (1 / β : ℝ) * β ^ 2 = β := by field_simp [hβne]
        rw [h1, h2, h3]
        module
      rw [hdyEq, hydef t ht, hddxEq, hscaled]
      module
    · rw [hydef t₀ le_rfl, hx0, hdx0]
  · rintro ⟨hfirst, hsecond, hx0, hy0⟩
    refine ⟨?_, hx0, ?_, ?_⟩
    · intro t ht
      have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ht₀ ht)
      have hc : HasDerivAt (fun s : ℝ => 1 / β - α / s) (α / t ^ 2) t := by
        convert ((hasDerivAt_const t (1 / β : ℝ)).sub
          ((hasDerivAt_const t α).div (hasDerivAt_id t) htne)) using 1;
          simp only [id_eq]; field_simp [htne]; ring
      have hF :=
        (((hddx t ht).add ((hdgradf t ht).add (he t ht) |>.const_smul β)).sub
          (hc.hasDerivWithinAt.smul (hdx t ht))).add ((hdy t ht).const_smul (1 / β : ℝ))
      have hF' : HasDerivWithinAt
          (fun s : ℝ => dx s + β • (gradf (x s) + e s) -
            (1 / β - α / s) • x s + (1 / β) • y s)
          (ddx t + β • (dgradf t + de t) - (α / t ^ 2) • x t -
            (1 / β - α / t) • dx t + (1 / β) • dy t) (Set.Ici t₀) t := by
        convert hF using 1; module
      have hFzero := deriv_eq_zero_of_eq_zero_on_Ici t₀ t
        (fun s : ℝ => dx s + β • (gradf (x s) + e s) -
          (1 / β - α / s) • x s + (1 / β) • y s)
        (ddx t + β • (dgradf t + de t) - (α / t ^ 2) • x t -
          (1 / β - α / t) • dx t + (1 / β) • dy t) ht hF' hfirst
      have hdyEq : dy t =
          (1 / β - α / t + α * β / t ^ 2) • x t - (1 / β) • y t := by
        have hs := hsecond t ht
        calc
          dy t = (dy t - (1 / β - α / t + α * β / t ^ 2) • x t + (1 / β) • y t) +
              (1 / β - α / t + α * β / t ^ 2) • x t - (1 / β) • y t := by module
          _ = (1 / β - α / t + α * β / t ^ 2) • x t - (1 / β) • y t := by rw [hs]; module
      have hyEq : (1 / β) • y t =
          -(dx t + β • (gradf (x t) + e t) - (1 / β - α / t) • x t) := by
        have hs := hfirst t ht
        calc
          (1 / β) • y t =
              (dx t + β • (gradf (x t) + e t) - (1 / β - α / t) • x t + (1 / β) • y t) -
                (dx t + β • (gradf (x t) + e t) - (1 / β - α / t) • x t) := by module
          _ = -(dx t + β • (gradf (x t) + e t) - (1 / β - α / t) • x t) := by rw [hs]; module
      have hβinv : β * (1 / β : ℝ) = 1 := by
        field_simp [hβne]
      have hscaledF := congrArg (fun z : H => β • z) hFzero
      simp only [smul_zero, smul_add, smul_sub, smul_smul] at hscaledF
      rw [hβinv, one_smul] at hscaledF
      rw [hdyEq, hyEq] at hscaledF
      simp only [smul_add] at hscaledF
      have hcoefX :
          -(β * (α / t ^ 2)) + (1 / β - α / t + α * β / t ^ 2) -
            (1 / β - α / t) = 0 := by
        field_simp [hβne, htne]
        ring
      have hcoefDx : -β * (1 / β - α / t) + 1 = β * (α / t) := by
        field_simp [hβne, htne]
        ring
      have hscaledODE : β •
          (ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t) = 0 := by
        rw [smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul]
        rw [← hcoefDx]
        convert hscaledF using 1; module
      exact (smul_eq_zero.mp hscaledODE).resolve_left hβne
    · have ht₀ne : t₀ ≠ 0 := ne_of_gt ht₀
      have hcoef : β * (1 / β - α / t₀) = 1 - β * α / t₀ := by
        field_simp [hβne, ht₀ne]
      have hβinv : β * (1 / β : ℝ) = 1 := by field_simp [hβne]
      have hneg : β * (1 / β * -β) = -β := by field_simp [hβne]
      have hnegSq : β * (1 / β * (-β * β)) = -β ^ 2 := by field_simp [hβne]
      have hcoef' : β * (1 / β * (1 - β * α / t₀)) = 1 - β * α / t₀ := by
        field_simp [hβne]
      have hsq : β * (1 / β * β ^ 2) = β ^ 2 := by field_simp [hβne]
      have hinitScaled := congrArg (fun z : H => β • z) (hfirst t₀ le_rfl)
      rw [hx0, hy0] at hinitScaled
      simp only [smul_zero, smul_add, smul_sub, smul_smul] at hinitScaled
      rw [hcoef, hneg, hnegSq, hcoef', hsq] at hinitScaled
      have hinit : β • (dx t₀ - dx₀) = 0 := by
        convert hinitScaled using 1; module
      exact sub_eq_zero.mp ((smul_eq_zero.mp hinit).resolve_left hβne)
    · intro t ht
      have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ht₀ ht)
      have hcoef : β * (1 / β - α / t) = 1 - β * α / t := by
        field_simp [hβne, htne]
      have hβinv : β * (1 / β : ℝ) = 1 := by field_simp [hβne]
      have hauxScaled := congrArg (fun z : H => β • z) (hfirst t ht)
      simp only [smul_zero, smul_add, smul_sub, smul_smul] at hauxScaled
      rw [hcoef, hβinv, one_smul] at hauxScaled
      have haux : y t -
          (-β • (dx t + β • gradf (x t)) + (1 - β * α / t) • x t - β ^ 2 • e t) = 0 := by
        convert hauxScaled using 1; module
      exact sub_eq_zero.mp haux

/-- Theorem 2.1: equivalence of the classical explicit dynamics and the first-order system. -/
theorem theorem_2_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α β : ℝ) (f : H → ℝ) (e de x dx y : ℝ → H)
    (x₀ dx₀ : H) (_hα : 0 ≤ α) (hβ : 0 < β) (ht₀ : 0 < t₀)
    (hf : ContDiff ℝ 2 f) (_hde : ContinuousOn de (Set.Ici t₀))
    (he : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt e (de t) (Set.Ici t₀) t)
    (hdx : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (dx t) (Set.Ici t₀) t) :
    let g := gradient f
    let dg := derivWithin (fun s ↦ g (x s)) (Set.Ici t₀)
    ((∀ t ∈ Set.Ici t₀, ∃ acc : H, HasDerivWithinAt dx acc (Set.Ici t₀) t ∧
        acc + (α / t) • dx t + β • (dg t + de t) + g (x t) + e t = 0) ∧
      x t₀ = x₀ ∧ dx t₀ = dx₀ ∧
      (∀ t ∈ Set.Ici t₀, y t = -β • (dx t + β • g (x t)) +
        (1 - β * α / t) • x t - β ^ 2 • e t)) ↔
    ((∀ t ∈ Set.Ici t₀,
        dx t + β • (g (x t) + e t) - (1 / β - α / t) • x t + (1 / β) • y t = 0) ∧
      (∀ t ∈ Set.Ici t₀, ∃ vel : H, HasDerivWithinAt y vel (Set.Ici t₀) t ∧
        vel - (1 / β - α / t + α * β / t ^ 2) • x t + (1 / β) • y t = 0) ∧
      x t₀ = x₀ ∧ y t₀ = -β • (dx₀ + β • g x₀) +
        (1 - β * α / t₀) • x₀ - β ^ 2 • e t₀) := by
  dsimp only
  let dg := derivWithin (fun s ↦ gradient f (x s)) (Set.Ici t₀)
  let ddx := derivWithin dx (Set.Ici t₀)
  let dy := derivWithin y (Set.Ici t₀)
  have hg : Differentiable ℝ (gradient f) := by
    let dualInv : (H →L[ℝ] ℝ) →L[ℝ] H :=
      (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact dualInv.differentiable.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  have hdg (t : ℝ) (ht : t ∈ Set.Ici t₀) :
      HasDerivWithinAt (fun s ↦ gradient f (x s)) (dg t) (Set.Ici t₀) t :=
    ((hg (x t)).comp_differentiableWithinAt t (hdx t ht).differentiableWithinAt).hasDerivWithinAt
  have halg := explicit_equations_iff t₀ α β (gradient f) e de x dx ddx dg y dy x₀ dx₀
    hβ ht₀ he hdx
  constructor
  · rintro ⟨hODE, hx₀, hdx₀, hy⟩
    have hddx (t : ℝ) (ht : t ∈ Set.Ici t₀) :
        HasDerivWithinAt dx (ddx t) (Set.Ici t₀) t :=
      ((hODE t ht).choose_spec.1.differentiableWithinAt).hasDerivWithinAt
    have hdy (t : ℝ) (ht : t ∈ Set.Ici t₀) :
        HasDerivWithinAt y (dy t) (Set.Ici t₀) t := by
      have htne := ne_of_gt (ht₀.trans_le (show t₀ ≤ t from ht))
      have hc := (hasDerivAt_one_sub_beta_alpha_div α β t htne).hasDerivWithinAt
        (s := Set.Ici t₀)
      have h := (((hddx t ht).add ((hdg t ht).const_smul β)).const_smul (-β)).add
        (hc.smul (hdx t ht)) |>.sub ((he t ht).const_smul (β ^ 2))
      exact (h.congr_of_mem hy ht).differentiableWithinAt.hasDerivWithinAt
    have hODE' (t : ℝ) (ht : t₀ ≤ t) :
        ddx t + (α / t) • dx t + β • (dg t + de t) + gradient f (x t) + e t = 0 := by
      obtain ⟨acc, hacc, hz⟩ := hODE t ht
      rw [show ddx t = acc from hacc.derivWithin (uniqueDiffOn_Ici t₀ t ht)]
      exact hz
    obtain ⟨hfirst, hsecond, hx₀', hy₀⟩ :=
      (halg hddx hdg hdy).mp ⟨hODE', hx₀, hdx₀, hy⟩
    exact ⟨hfirst, fun t ht ↦ ⟨dy t, hdy t ht, hsecond t ht⟩, hx₀', hy₀⟩
  · rintro ⟨hfirst, hsecond, hx₀, hy₀⟩
    have hdy (t : ℝ) (ht : t ∈ Set.Ici t₀) :
        HasDerivWithinAt y (dy t) (Set.Ici t₀) t :=
      ((hsecond t ht).choose_spec.1.differentiableWithinAt).hasDerivWithinAt
    have hsecond' (t : ℝ) (ht : t₀ ≤ t) :
        dy t - (1 / β - α / t + α * β / t ^ 2) • x t + (1 / β) • y t = 0 := by
      obtain ⟨v, hv, hz⟩ := hsecond t ht
      rw [show dy t = v from hv.derivWithin (uniqueDiffOn_Ici t₀ t ht)]
      exact hz
    have hdxeq (s : ℝ) (hs : s ∈ Set.Ici t₀) :
        dx s = - (β • (gradient f (x s) + e s) -
          (1 / β - α / s) • x s + (1 / β) • y s) := by
      refine eq_neg_of_add_eq_zero_left ?_
      simpa only [sub_eq_add_neg, add_assoc] using hfirst s hs
    have hddx (t : ℝ) (ht : t ∈ Set.Ici t₀) :
        HasDerivWithinAt dx (ddx t) (Set.Ici t₀) t := by
      have htne := ne_of_gt (ht₀.trans_le (show t₀ ≤ t from ht))
      have hc := ((hasDerivAt_const t (1 / β : ℝ)).sub
        ((hasDerivAt_const t α).div (hasDerivAt_id t) htne)).hasDerivWithinAt (s := Set.Ici t₀)
      have h := ((((hdg t ht).add (he t ht)).const_smul β).sub
        (hc.smul (hdx t ht))).add ((hdy t ht).const_smul (1 / β : ℝ)) |>.neg
      exact (h.congr_of_mem hdxeq ht).differentiableWithinAt.hasDerivWithinAt
    obtain ⟨hODE, hx₀', hdx₀, hy⟩ := (halg hddx hdg hdy).mpr ⟨hfirst, hsecond', hx₀, hy₀⟩
    exact ⟨fun t ht ↦ ⟨ddx t, hddx t ht, hODE t ht⟩, hx₀', hdx₀, hy⟩

end AttouchFadiliKungurtsevHessianDamping2023
