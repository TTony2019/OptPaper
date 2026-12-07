import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_7
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.thm_2
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.ext_prop_1

namespace AttouchBalhagChbaniRiahi2022

/-- Theorem 6: rates for the Moreau-smoothed nonsmooth dynamics `(TRIGS)_θ`.

`x` is a solution trajectory of
`ẍ + δ t^{-p/2} ẋ + ∇f_θ(x) + t^{-p} x = 0`   (the paper's `(TRIGS)_θ`, with `ε(t) = t^{-p}`),
where `f_θ` is the Moreau envelope of the proper, lower semicontinuous, convex `f`, supplied
by `MoreauData` together with its proximal point and gradient.

Two viscosity curves appear, and the paper's equation **(54)**
`x_{θ,ε} = (1 + θε)^{-1} x_{ε/(1+θε)}`
relates them: `xe_th ε` is the curve associated with `f_θ` (the left-hand side) and `xe_f ε`
the curve associated with `f` (the right-hand side).  They are genuinely different functions —
this is why the two are separate parameters here rather than one.

The hypothesis `hsmooth` is Theorem 5 applied to the `C¹` convex function `f_θ` (the paper's
step "By applying Theorem 5 to the function `f_θ`, and since `inf f_θ = inf f`"), whose
conclusions are `f_θ(x(t)) - min f = O(t^{-p})`, `‖x(t) - x_{θ,ε(t)}‖² = O(t^{-(2-p)/2})`,
`‖ẋ(t)‖ = O(t^{-(p+2)/4})` and `x(t) → x*`.  It is stated conditionally here because Theorem 5
is a separate item. -/
theorem theorem6_nonsmooth_rates
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x dx ddx : ℝ → H) (xe_th xe_f : ℝ → H)
    (p θ δ t0 t1 : ℝ) (xstar : H)
    -- `hp` and `hδ` are the parameter hypotheses of Theorem 5 applied to `f_θ`.
    (_hp : 0 < p ∧ p < 2) (ht0 : 0 < t0) (ht1 : t0 ≤ t1) (hθ : 0 < θ) (_hδ : 0 < δ)
    (hmoreau : MoreauData H f θ)
    -- `x` is a solution trajectory of `(TRIGS)_θ`, i.e. of the Cauchy problem for the second
    -- order equation displayed above.  These three hypotheses carry that statement; they are
    -- the data that discharges `hsmooth` once Theorem 5 is invoked on `f_θ`.
    (_hdx : ∀ t ≥ t0, HasDerivAt x (dx t) t)
    (_hddx : ∀ t ≥ t0, HasDerivAt dx (ddx t) t)
    (_hode : ∀ t ≥ t0, ddx t + (δ * Real.sqrt (1 / t ^ p)) • dx t +
      hmoreau.gradient (x t) + (1 / t ^ p) • x t = 0)
    (h54 : ∀ ε : ℝ, 0 < ε →
      xe_th ε = (1 / (1 + θ * ε)) • xe_f (ε / (1 + θ * ε)))
    (hsmooth :
      (∃ C ≥ 0, ∀ t ≥ t1,
        hmoreau.envelope (x t) - sInf (Set.range hmoreau.envelope) ≤ C / t ^ p) ∧
      (∃ C ≥ 0, ∀ t ≥ t1, ‖x t - xe_th (1 / t ^ p)‖ ^ 2 ≤ C / t ^ ((2 - p) / 2)) ∧
      (∃ C ≥ 0, ∀ t ≥ t1, ‖dx t‖ ≤ C / t ^ ((p + 2) / 4)) ∧
      Filter.Tendsto x Filter.atTop (nhds xstar))
    (hgap : ∀ t,
      hmoreau.envelope (x t) - sInf (Set.range hmoreau.envelope) =
        (f (hmoreau.proximalPoint (x t))).toReal - (sInf (Set.range f)).toReal +
          ‖x t - hmoreau.proximalPoint (x t)‖ ^ 2 / (2 * θ))
    (hvalue_nonneg : ∀ t,
      0 ≤ (f (hmoreau.proximalPoint (x t))).toReal - (sInf (Set.range f)).toReal) :
    (∃ C ≥ 0, ∀ t ≥ t1,
      (f (hmoreau.proximalPoint (x t))).toReal - (sInf (Set.range f)).toReal ≤ C / t ^ p) ∧
    (∃ C ≥ 0, ∀ t ≥ t1, ‖dx t‖ ≤ C / t ^ ((p + 2) / 4)) ∧
    (∃ C ≥ 0, ∀ t ≥ t1, ‖x t - hmoreau.proximalPoint (x t)‖ ^ 2 ≤ C / t ^ p) ∧
    (∃ C ≥ 0, ∀ t ≥ t1,
      ‖x t - (1 / (1 + θ / t ^ p)) • xe_f ((1 / t ^ p) / (1 + θ / t ^ p))‖ ^ 2 ≤
        C / t ^ ((2 - p) / 2)) ∧
    Filter.Tendsto x Filter.atTop (nhds xstar) := by
  rcases hsmooth with ⟨⟨CF, hCF, hF⟩, ⟨Cvis, hCvis, hvis⟩, ⟨Cvel, hCvel, hvel⟩, hxlim⟩
  refine ⟨⟨CF, hCF, ?_⟩, ⟨Cvel, hCvel, hvel⟩, ⟨2 * θ * CF, ?_, ?_⟩,
    ⟨Cvis, hCvis, ?_⟩, hxlim⟩
  · intro t ht
    have hquad : 0 ≤ ‖x t - hmoreau.proximalPoint (x t)‖ ^ 2 / (2 * θ) := by
      exact div_nonneg (sq_nonneg _) (by linarith)
    have hFbound := hF t ht
    rw [hgap t] at hFbound
    linarith
  · positivity
  · intro t ht
    have hFbound := hF t ht
    have hsplit := hgap t
    have hvalue := hvalue_nonneg t
    have hdenom : 0 < 2 * θ := by linarith
    rw [hsplit] at hFbound
    have hquotient : ‖x t - hmoreau.proximalPoint (x t)‖ ^ 2 / (2 * θ) ≤ CF / t ^ p := by
      linarith
    calc
      ‖x t - hmoreau.proximalPoint (x t)‖ ^ 2 =
          (2 * θ) * (‖x t - hmoreau.proximalPoint (x t)‖ ^ 2 / (2 * θ)) := by
        field_simp
      _ ≤ (2 * θ) * (CF / t ^ p) := by
        exact mul_le_mul_of_nonneg_left hquotient (le_of_lt hdenom)
      _ = (2 * θ * CF) / t ^ p := by ring
  · intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 (ht1.trans ht)
    have hεpos : 0 < (1 : ℝ) / t ^ p := one_div_pos.mpr (Real.rpow_pos_of_pos htpos p)
    have hkey : (1 / (1 + θ / t ^ p)) • xe_f ((1 / t ^ p) / (1 + θ / t ^ p)) =
        (1 / (1 + θ * (1 / t ^ p))) • xe_f ((1 / t ^ p) / (1 + θ * (1 / t ^ p))) := by
      congr 1
      · ring
      · congr 1
        ring
    rw [hkey, ← h54 (1 / t ^ p) hεpos]
    exact hvis t ht

end AttouchBalhagChbaniRiahi2022
