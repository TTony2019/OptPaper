import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.def_3
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_4

namespace AttouchContinuousNewton

private lemma liouville_deriv_p
    (α ε p : ℝ → ℝ) (β lam : ℝ)
    (hα : ContDiff ℝ 1 α) (hε : ContDiff ℝ 1 ε)
    (hε0 : ∀ t, ε t ≠ 0)
    (hp : ∀ t, p t = (α t + β * lam) / ε t) (t : ℝ) :
    deriv p t =
      (deriv α t * ε t - (α t + β * lam) * deriv ε t) / (ε t)^2 := by
  rw [show p = fun u : ℝ => (α u + β * lam) / ε u from funext hp]
  exact (((hα.differentiable (by norm_num) t).hasDerivAt.add_const (β * lam)).div
    (hε.differentiable (by norm_num) t).hasDerivAt (hε0 t)).deriv

private lemma liouville_y_hasDerivAt
    (x p y : ℝ → ℝ) (hx : ContDiff ℝ 1 x) (hp : ContDiff ℝ 1 p)
    (hy : ∀ t, y t = x t * Real.exp (∫ s in (0 : ℝ)..t, p s / 2)) (t : ℝ) :
    HasDerivAt y
      (Real.exp (∫ s in (0 : ℝ)..t, p s / 2) *
        (deriv x t + p t / 2 * x t)) t := by
  rw [show y = fun u : ℝ => x u * Real.exp (∫ s in (0 : ℝ)..u, p s / 2) from funext hy]
  have hI : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, p s / 2) (p t / 2) t :=
    (hp.continuous.div_const 2).integral_hasStrictDerivAt 0 t |>.hasDerivAt
  convert ((hx.differentiable (by norm_num) t).hasDerivAt.mul hI.exp) using 1 <;> ring

/-- Lemma 4.5: the exponential substitution transforms the quadratic model
into `y'' - r y = 0`, with positive `r`. -/
theorem lemma_4_5_liouville_transformation
    (α ε x p r y : ℝ → ℝ) (β lam x₀ v₀ : ℝ)
    (h4 : Assumption4 α ε β lam) (hLam : 0 < lam)
    (hmodel : Q1VMDINAVD ε α β lam hLam x)
    (hβ : 0 < β)
    (hα0 : ∀ t, 0 ≤ t → 0 ≤ α t)
    (hα' : ∀ t, 0 ≤ t → deriv α t ≤ 0)
    (hε : ∀ t, 0 < ε t)
    (hεmono : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → ε t ≤ ε s)
    (hε' : ∀ t, 0 ≤ t → deriv ε t ≤ 0)
    (hx : ContDiff ℝ 2 x)
    (hp : ∀ t, p t = (α t + β * lam) / ε t)
    (hr : ∀ t, r t = (p t)^2 / 4 + deriv p t / 2 - lam / ε t)
    (hy : ∀ t, y t = x t * Real.exp (∫ s in (0 : ℝ)..t, p s / 2))
    (hx0 : x 0 = x₀) (hv0 : deriv x 0 = v₀) :
    ContDiffOn ℝ 2 p (Set.Ici 0) ∧
      ContDiffOn ℝ 2 r (Set.Ici 0) ∧ (∀ t, 0 ≤ t → 0 < r t) ∧
      deriv y 0 = v₀ + p 0 / 2 * x₀ ∧
      ∀ t, 0 ≤ t → deriv (deriv y) t - r t * y t = 0 := by
  have hεne : ∀ t, ε t ≠ 0 := fun t => ne_of_gt (hε t)
  have hA : ContDiff ℝ 3 (fun t : ℝ => α t + β * lam) :=
    h4.alpha_three_times_continuously_differentiable.add contDiff_const
  have hpC3 : ContDiff ℝ 3 p := by
    rw [show p = fun t : ℝ => (α t + β * lam) / ε t from funext hp]
    exact hA.div h4.epsilon_three_times_continuously_differentiable hεne
  have hpC2 : ContDiff ℝ 2 (deriv p) := by
    exact hpC3.deriv'
  have hrC2 : ContDiff ℝ 2 r := by
    rw [show r = fun t : ℝ => (p t)^2 / 4 + deriv p t / 2 - lam / ε t from funext hr]
    exact (((hpC3.of_le (by norm_num)).pow 2).div_const 4).add (hpC2.div_const 2) |>.sub
      (contDiff_const.div (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num)) hεne)
  have hdp (t : ℝ) : deriv p t =
      (deriv α t * ε t - (α t + β * lam) * deriv ε t) / (ε t)^2 :=
    liouville_deriv_p α ε p β lam
      (h4.alpha_three_times_continuously_differentiable.of_le (by norm_num))
      (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num)) hεne hp t
  have hrpos : ∀ t, 0 ≤ t → 0 < r t := by
    intro t ht
    have he : 0 < ε t := hε t
    have he0 : ε t ≤ ε 0 := hεmono (by norm_num) ht
    have ha : 0 ≤ α t := hα0 t ht
    have hbl : 0 < β * lam := mul_pos hβ hLam
    have hApos : 0 < α t + β * lam := by linarith
    have hAbl : β * lam ≤ α t + β * lam := by linarith
    have hda : deriv α t ≤ 0 := hα' t ht
    have hde : deriv ε t ≤ 0 := hε' t ht
    have hbound := h4.epsilon_zero_bound t ht
    rw [hr t, hp t, hdp t]
    have hmain : 0 < (β * lam)^2 - (2 * |deriv α t| + 4 * lam) * ε t := by
      have hden : 0 < 2 * |deriv α t| + 4 * lam := by positivity
      have he0bound : (2 * |deriv α t| + 4 * lam) * ε 0 < (β * lam)^2 := by
        rw [lt_div_iff₀ hden] at hbound
        nlinarith
      have hcoef : 0 ≤ 2 * |deriv α t| + 4 * lam := by positivity
      nlinarith
    have hdaabs : |deriv α t| = -deriv α t := abs_of_nonpos hda
    field_simp [ne_of_gt he]
    nlinarith [sq_nonneg (α t + β * lam)]
  have hy' (t : ℝ) : HasDerivAt y
      (Real.exp (∫ s in (0 : ℝ)..t, p s / 2) *
        (deriv x t + p t / 2 * x t)) t :=
    liouville_y_hasDerivAt x p y (hx.of_le (by norm_num))
      (hpC3.of_le (by norm_num)) hy t
  have hy'' (t : ℝ) : HasDerivAt (deriv y)
      (Real.exp (∫ s in (0 : ℝ)..t, p s / 2) *
        (deriv (deriv x) t + p t * deriv x t +
          ((p t)^2 / 4 + deriv p t / 2) * x t)) t := by
    have hq : HasDerivAt (fun u : ℝ => deriv x u + p u / 2 * x u)
        (deriv (deriv x) t + deriv p t / 2 * x t + p t / 2 * deriv x t) t := by
      have hxd : ContDiff ℝ 1 (deriv x) := by
        exact hx.deriv'
      have hp' : HasDerivAt p (deriv p t) t :=
        (hpC3.differentiable (by norm_num) t).hasDerivAt
      have hx' : HasDerivAt x (deriv x t) t :=
        (hx.differentiable (by norm_num) t).hasDerivAt
      have hq' := (hxd.differentiable (by norm_num) t).hasDerivAt.add
        ((hp'.div_const 2).mul hx')
      convert hq' using 1 <;> ring_nf
    have hI : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, p s / 2) (p t / 2) t :=
      (hpC3.continuous.div_const 2).integral_hasStrictDerivAt 0 t |>.hasDerivAt
    have hdy : deriv y = fun u : ℝ =>
        Real.exp (∫ s in (0 : ℝ)..u, p s / 2) *
          (deriv x u + p u / 2 * x u) := funext fun u => (hy' u).deriv
    rw [hdy]
    convert (hI.exp.mul hq) using 1 <;> ring
  refine ⟨(hpC3.of_le (by norm_num)).contDiffOn, hrC2.contDiffOn, hrpos, ?_, ?_⟩
  · rw [hy' 0 |>.deriv, hv0, hx0]
    simp
  · intro t ht
    have hm := hmodel ht
    have hxx : deriv (deriv x) t = -p t * deriv x t - lam / ε t * x t := by
      rw [hp t]
      field_simp [ne_of_gt (hε t)] at hm ⊢
      linarith
    rw [hy'' t |>.deriv, hy t, hr t, hxx]
    ring

end AttouchContinuousNewton
