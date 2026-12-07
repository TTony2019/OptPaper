import Mathlib
import Foundation.Optimization.Argmin
import Foundation.Analysis.Sequences
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_3
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_4

namespace AttouchBalhagChbaniRiahi2022

/-! `sInf_range_eq_min` (sInf of the range equals the value at a minimizer) is
supplied canonically by `Foundation.Optimization.Argmin`:
`Optimization.mem_argminSet_iff_eq_sInf f x : x ∈ argminSet f ↔ f x = sInf (Set.range f)`
(`mp` direction: argmin membership → value equals sInf).
That iff requires `[CompleteLinearOrder R]`; for the ℝ-typed instance used in
`energy_bounds` below the same statement goes through the same module's
`Optimization.minimumValue_eq_of_mem_argminSet` (which needs only
`[ConditionallyCompleteLinearOrder R]`, and `minimumValue f` is definitionally
`sInf (Set.range f)`). -/
recall Optimization.mem_argminSet_iff_eq_sInf

/-! `tendsto_norm_of_sq_tendsto_zero` is supplied canonically by
`Foundation.Analysis.Sequences` (same name, root namespace). -/
recall tendsto_norm_of_sq_tendsto_zero

/-- The two energy bounds in Lemma 1. -/
theorem energy_bounds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε τ : ℝ → ℝ) (x xe dx ddx grad : ℝ → H) (xstar : H) (t0 δ : ℝ)
    (hε : ∀ t ≥ t0, 0 < ε t) (_hδ : 0 < δ)
    (_hode : ∀ t ≥ t0, ddx t + (δ * Real.sqrt (ε t)) • dx t + grad t + ε t • x t = 0)
    (hxe_min : ∀ t : ℝ, ∀ y : H,
      regularizedFunction f ε t (xe t) ≤ regularizedFunction f ε t y)
    (hphi_strong : ∀ t : ℝ, ∀ y : H,
      ε t / 2 * ‖y - xe t‖ ^ 2 ≤
        regularizedFunction f ε t y - regularizedFunction f ε t (xe t))
    (hxe_tendsto : Filter.Tendsto xe Filter.atTop (nhds xstar))
    (hmin : ∀ y : H, f xstar ≤ f y) (_hnorm : ∀ y : H, f y = f xstar → ‖xstar‖ ≤ ‖y‖)
    (_henergy : IsEnergy f ε τ x xe dx) :
    (∀ t ≥ t0, f (x t) - sInf (Set.range f) ≤ energy f ε τ x xe dx t + ε t / 2 * ‖xstar‖ ^ 2) ∧
    (∀ t ≥ t0, ‖x t - xe t‖ ^ 2 ≤ 2 * energy f ε τ x xe dx t / ε t) ∧
    (Filter.Tendsto (fun t => energy f ε τ x xe dx t / ε t) Filter.atTop (nhds 0) →
      Filter.Tendsto x Filter.atTop (nhds xstar)) := by
  have hsInf : sInf (Set.range f) = f xstar :=
    Optimization.minimumValue_eq_of_mem_argminSet f hmin
  have hgap : ∀ t : ℝ,
      regularizedFunction f ε t (x t) - regularizedFunction f ε t (xe t) ≤
        energy f ε τ x xe dx t := by
    intro t
    rw [energy]
    have hv_nonneg : 0 ≤ ‖energyVelocity τ x xe dx t‖ ^ 2 / 2 := by positivity
    linarith
  have hfirst : ∀ t : ℝ, t0 ≤ t →
      f (x t) - f xstar ≤
        regularizedFunction f ε t (x t) - regularizedFunction f ε t (xe t) +
          ε t / 2 * ‖xstar‖ ^ 2 := by
    intro t ht
    have hminxe := hxe_min t xstar
    have hε_nonneg : 0 ≤ ε t := (hε t ht).le
    have hdrop_norm : 0 ≤ ε t / 2 * ‖x t‖ ^ 2 := by positivity
    simp only [regularizedFunction] at hminxe ⊢
    nlinarith
  have hbound1 : ∀ t : ℝ, t0 ≤ t →
      f (x t) - sInf (Set.range f) ≤
        energy f ε τ x xe dx t + ε t / 2 * ‖xstar‖ ^ 2 := by
    intro t ht
    rw [hsInf]
    calc
      f (x t) - f xstar ≤
          regularizedFunction f ε t (x t) - regularizedFunction f ε t (xe t) +
            ε t / 2 * ‖xstar‖ ^ 2 := hfirst t ht
      _ ≤ energy f ε τ x xe dx t + ε t / 2 * ‖xstar‖ ^ 2 :=
        by linarith [hgap t]
  have hbound2 : ∀ t : ℝ, t0 ≤ t →
      ‖x t - xe t‖ ^ 2 ≤ 2 * energy f ε τ x xe dx t / ε t := by
    intro t ht
    apply (le_div_iff₀ (hε t ht)).2
    have hstrong := hphi_strong t (x t)
    have hchain : ε t / 2 * ‖x t - xe t‖ ^ 2 ≤ energy f ε τ x xe dx t :=
      hstrong.trans (hgap t)
    nlinarith
  refine ⟨hbound1, hbound2, ?_⟩
  intro hRatio
  have hr : Filter.Tendsto (fun t => 2 * (energy f ε τ x xe dx t / ε t))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hRatio :
      Filter.Tendsto (fun t => (2 : ℝ) * (energy f ε τ x xe dx t / ε t))
        Filter.atTop (nhds (2 * 0)))
  have hsq : Filter.Tendsto (fun t => ‖x t - xe t‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hlarge : ∀ᶠ t : ℝ in Filter.atTop, t0 ≤ t :=
      Filter.eventually_atTop.2 ⟨t0, fun t ht => ht⟩
    have hupper : ∀ᶠ t : ℝ in Filter.atTop,
        ‖x t - xe t‖ ^ 2 ≤ 2 * (energy f ε τ x xe dx t / ε t) := by
      filter_upwards [hlarge] with t ht
      have hb := hbound2 t ht
      calc
        ‖x t - xe t‖ ^ 2 ≤ 2 * energy f ε τ x xe dx t / ε t := hb
        _ = 2 * (energy f ε τ x xe dx t / ε t) := by ring
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall fun t => sq_nonneg (‖x t - xe t‖)
    · exact hupper
    · exact hr
  have hdisp : Filter.Tendsto (fun t => x t - xe t) Filter.atTop (nhds 0) :=
    tendsto_norm_of_sq_tendsto_zero hsq
  simpa only [sub_add_cancel, zero_add] using hdisp.add hxe_tendsto

end AttouchBalhagChbaniRiahi2022
