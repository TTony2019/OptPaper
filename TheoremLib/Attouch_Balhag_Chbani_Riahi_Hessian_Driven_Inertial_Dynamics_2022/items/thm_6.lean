import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.thm_5
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_3

namespace AttouchBalhagChbaniRiahi2022

/-- Theorem 4.4 replaces `(H₂)` by its log-concave sufficient condition. -/
theorem theorem_4_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r m : ℝ) (f : H → ℝ) (x : ℝ → H) (γ b : ℝ → ℝ)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f) (z : H)
    (hz : z ∈ Optimization.argminSet f) (hx : IsClassicalIGSSolution t₀ f x γ (fun _ => 0) b)
    (hr : 0 < r) (hr_le : r ≤ 1 / 3) (hm_lo : 2 * r ≤ m) (hm_hi : m ≤ 1 - r)
    (hγ : ContDiffOn ℝ 1 γ (Set.Ici t₀)) (hb : ContDiffOn ℝ 2 b (Set.Ici t₀))
    (hγ_pos : ∀ t ∈ Set.Ici t₀, 0 < γ t) (hγ_anti : AntitoneOn γ (Set.Ici t₀))
    (hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t) (hb_mono : MonotoneOn b (Set.Ici t₀))
    (hlog : ∀ t ∈ Set.Ici t₀,
      derivWithin (derivWithin (fun s => Real.log (b s)) (Set.Ici t₀)) (Set.Ici t₀) t ≤ 0)
    (hH1plus :
      let I := Set.Ici t₀
      let σ := fun t => m * γ t + derivWithin b I t / (3 * b t)
      DifferentiableOn ℝ (derivWithin σ I) I ∧
        ∀ t ∈ I,
          0 ≤ ((1 - 2 * (r + m)) * γ t + σ t) * σ t - derivWithin σ I t ∧
          0 ≤ σ t * (σ t - (r + m) * γ t) * (2 * σ t + (1 - 2 * (r + m)) * γ t) +
            derivWithin (derivWithin σ I) I t / 2) :
    HasRate (fun t => f (x t) - Optimization.minimumValue f)
      (fun t => ((pGamma t₀ γ t) ^ (2 * r) * (b t) ^ (1 / 3 : ℝ))⁻¹) ∧
      (m > 2 * r → TailIntegrable t₀ (fun t => (pGamma t₀ γ t) ^ (2 * r) *
        (b t) ^ (1 / 3 : ℝ) * γ t * (f (x t) - Optimization.minimumValue f))) := by
  apply theorem_4_3 t₀ r m f x γ b hf z hz hx hr hr_le hm_lo hm_hi hγ hb hb_mono hγ_pos hb_pos
  let I := Set.Ici t₀
  let q := fun t => derivWithin b I t / b t
  let σ := fun t => m * γ t + derivWithin b I t / (3 * b t)
  let P := fun t => (1 - 2 * (r + m)) * γ t + σ t
  let ξ₀ := fun t => P t * σ t - derivWithin σ I t
  change DifferentiableOn ℝ ξ₀ I ∧ (∀ t ∈ I, 0 ≤ ξ₀ t) ∧
    ∀ t ∈ I, 0 ≤ ξ₀ t * (2 * σ t - (m + r) * γ t) -
      derivWithin ξ₀ I t / 2 + (m - (1 - r)) * γ t * σ t ^ 2
  have hu := uniqueDiffOn_Ici t₀
  have hγd := hγ.differentiableOn one_ne_zero
  have hbd := hb.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hqd : DifferentiableOn ℝ q I :=
    ((hb.derivWithin hu (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero).div hbd (fun t ht => (hb_pos t ht).ne')
  have hσeq : σ = fun t => m * γ t + q t / 3 := by
    funext t
    dsimp [σ, q]
    ring
  have hσd : DifferentiableOn ℝ σ I := by
    rw [hσeq]
    exact (hγd.const_mul m).add (hqd.div_const 3)
  have hPd : DifferentiableOn ℝ P I :=
    (hγd.const_mul (1 - 2 * (r + m))).add hσd
  obtain ⟨hσ₂, hpoint⟩ := hH1plus
  refine ⟨(hPd.mul hσd).sub hσ₂, fun t ht => (hpoint t ht).1, ?_⟩
  intro t ht
  have hlog_eq : Set.EqOn (derivWithin (fun s => Real.log (b s)) I) q I := by
    intro s hs
    exact (((hbd s hs).hasDerivWithinAt).log (hb_pos s hs).ne').derivWithin (hu s hs)
  have hq' : derivWithin q I t ≤ 0 := by
    rw [← derivWithin_congr hlog_eq (hlog_eq ht)]
    exact hlog t ht
  have hq₀ : 0 ≤ q t := div_nonneg hb_mono.derivWithin_nonneg (hb_pos t ht).le
  have hγ' : derivWithin γ I t ≤ 0 := hγ_anti.derivWithin_nonpos
  have hγ_at := (hγd t ht).hasDerivWithinAt
  have hσ_at : HasDerivWithinAt σ (m * derivWithin γ I t + derivWithin q I t / 3) I t := by
    rw [hσeq]
    exact (hγ_at.const_mul m).add ((hqd t ht).hasDerivWithinAt.div_const 3)
  have hP_at : HasDerivWithinAt P
      ((1 - 2 * (r + m)) * derivWithin γ I t +
        (m * derivWithin γ I t + derivWithin q I t / 3)) I t :=
    (hγ_at.const_mul (1 - 2 * (r + m))).add hσ_at
  have hξ_at := (hP_at.mul hσ_at).sub ((hσ₂ t ht).hasDerivWithinAt)
  have hξ' := hξ_at.derivWithin (hu t ht)
  change derivWithin ξ₀ I t = _ at hξ'
  let C :=
    -m * derivWithin γ I t * γ t * (1 - 3 * r) -
      ((4 * m - 2 * r + 1) / 6) * derivWithin γ I t * q t -
      (derivWithin q I t / 6) * ((1 + 2 * (m - 2 * r)) * γ t + 2 * q t)
  have hC : 0 ≤ C := by
    have hm₀ : 0 ≤ m := by linarith
    have h₁ : 0 ≤ 1 - 3 * r := by linarith
    have h₂ : 0 ≤ (4 * m - 2 * r + 1) / 6 := by linarith
    have h₃ : 0 ≤ 1 + 2 * (m - 2 * r) := by linarith
    have hlast : 0 ≤ (1 + 2 * (m - 2 * r)) * γ t + 2 * q t :=
      add_nonneg (mul_nonneg h₃ (hγ_pos t ht).le) (mul_nonneg (by norm_num) hq₀)
    have hfirst : 0 ≤ -m * derivWithin γ I t * γ t * (1 - 3 * r) :=
      mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hm₀) hγ')
        (hγ_pos t ht).le) h₁
    have hsecond : ((4 * m - 2 * r + 1) / 6) * derivWithin γ I t * q t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h₂ hγ') hq₀
    have hthird : (derivWithin q I t / 6) * ((1 + 2 * (m - 2 * r)) * γ t + 2 * q t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hq' (by norm_num)) hlast
    exact sub_nonneg.mpr (hthird.trans (sub_nonneg.mpr (hsecond.trans hfirst)))
  have hdecomp :
      ξ₀ t * (2 * σ t - (m + r) * γ t) - derivWithin ξ₀ I t / 2 +
          (m - (1 - r)) * γ t * σ t ^ 2 =
        (σ t * (σ t - (r + m) * γ t) * (2 * σ t + (1 - 2 * (r + m)) * γ t) +
          derivWithin (derivWithin σ I) I t / 2) + C := by
    rw [hξ']
    dsimp only [ξ₀, P, C, Pi.mul_apply]
    rw [hσ_at.derivWithin (hu t ht)]
    have hσt : σ t = m * γ t + q t / 3 := congrFun hσeq t
    rw [hσt]
    ring
  rw [hdecomp]
  exact add_nonneg (hpoint t ht).2 hC

end AttouchBalhagChbaniRiahi2022
