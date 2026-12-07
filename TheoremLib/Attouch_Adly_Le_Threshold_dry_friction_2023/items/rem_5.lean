import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_thm_4

open ERealFunction
open scoped InnerProductSpace

/-- Remark 6.2 for shifted scalar convex quadratics. The KL certificate
can be used with the gradient of the envelope difference in the convergence theorem. -/
theorem rem_5 (a b u v c d lam : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam) :
    let F : ℝ → ℝ := fun x =>
      (({}^[⟨lam, hlam⟩] (fun t : ℝ => a * (t-u)^2 / 2 + c)) x).toReal -
        (({}^[⟨lam, hlam⟩] (fun t : ℝ => b * (t-v)^2 / 2 + d)) x).toReal
    (∀ x : ℝ, F x = a / (1 + lam * a) * (x-u)^2 / 2 + c -
          (b / (1 + lam * b) * (x-v)^2 / 2 + d)) ∧
      HasKLProperty F (gradient F) := by
  intro F
  obtain ⟨hg, hh, w, hw⟩ := ext_thm_4 a b u v c d lam ha hb hlam
  have hpoly (k p r x : ℝ) (hk : 0 ≤ k) :
      2 * (1 + lam * k) * (k / (1 + lam * k) * (x-p)^2 / 2 + r - r) -
        k * (x-p)^2 = 0 := by
    have hden : 1 + lam * k ≠ 0 := by positivity
    field_simp [hden]
    ring
  constructor
  · intro x
    have heqg := (hg x _).2 (hpoly a u c x ha)
    have heqh := (hh x _).2 (hpoly b v d x hb)
    dsimp [F]
    rw [heqg, heqh, EReal.toReal_coe, EReal.toReal_coe]
  · change HasKLProperty F w at hw
    have heq : w = gradient F := by
      funext x
      have hadd (z : ℝ) : inner ℝ (w x) z = inner ℝ (gradient F x) z := by
        rw [← hw.2.1 x z, (hw.1 x).hasGradientAt.fderiv_apply]
      exact ext_inner_right ℝ hadd
    exact heq ▸ hw
