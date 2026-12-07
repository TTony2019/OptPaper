import Mathlib

open Set Filter

namespace Attouch_Bot_Csetnek_Closed_loop_damping_2023

/-- A positive initial derivative and the quadratic lower bound force growth on the half-line. -/
theorem increasing_unbounded_of_second_derivative_bound
    (v : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hv : ContDiffOn ℝ 2 v (Ici 0))
    (hv0 : 0 < derivWithin v (Ici 0) 0)
    (hvv : ∀ t ≥ 0, -c * (derivWithin v (Ici 0) t)^2 ≤
      derivWithin (derivWithin v (Ici 0)) (Ici 0) t) :
    MonotoneOn v (Ici 0) ∧ Tendsto v atTop atTop := by
  let D : Set ℝ := Ici 0
  let v' : ℝ → ℝ := derivWithin v D
  let w : ℝ → ℝ := fun t ↦ Real.exp (c * v t)
  let w' : ℝ → ℝ := fun t ↦ c * w t * v' t
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_Ici _
  have hzero : (0 : ℝ) ∈ D := mem_Ici.mpr le_rfl
  have hv' : ContDiffOn ℝ 1 v' D := hv.derivWithin hD (by norm_num)
  have hvd (t : ℝ) (ht : t ∈ D) : HasDerivWithinAt v (v' t) D t :=
    (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hvdd (t : ℝ) (ht : t ∈ D) :
      HasDerivWithinAt v' (derivWithin v' D t) D t :=
    (hv'.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hw (t : ℝ) (ht : t ∈ D) : HasDerivWithinAt w (w' t) D t := by
    convert ((hvd t ht).const_mul c).exp using 1
    dsimp [w, w']
    ring
  have hwd (t : ℝ) (ht : t ∈ D) : HasDerivWithinAt w'
      (c * w t * (derivWithin v' D t + c * (v' t)^2)) D t := by
    convert ((hw t ht).const_mul c).mul (hvdd t ht) using 1
    dsimp [w']
    ring
  have hnhds (t : ℝ) (ht : t ∈ interior D) : D ∈ nhds t :=
    mem_interior_iff_mem_nhds.mp ht
  have hw'mono : MonotoneOn w' D :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hwd t ht).continuousWithinAt)
      (fun t ht ↦ ((hwd t (interior_subset ht)).hasDerivAt (hnhds t ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [((hwd t (interior_subset ht)).hasDerivAt (hnhds t ht)).deriv]
        exact mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le)
          (by linarith [hvv t (interior_subset ht)]))
  have hw'0 : 0 < w' 0 := mul_pos (mul_pos hc (Real.exp_pos _)) hv0
  have hpos (t : ℝ) (ht : t ∈ D) : 0 < v' t := by
    have ht' : 0 < c * w t * v' t := hw'0.trans_le (hw'mono hzero ht ht)
    exact pos_of_mul_pos_right ht' (mul_nonneg hc.le (Real.exp_pos _).le)
  refine ⟨monotoneOn_of_deriv_nonneg (convex_Ici 0) hv.continuousOn
      ((hv.differentiableOn (by norm_num)).mono interior_subset) ?_, ?_⟩
  · intro t ht
    rw [← derivWithin_of_mem_nhds (hnhds t ht)]
    exact (hpos t (interior_subset ht)).le
  let q : ℝ → ℝ := fun t ↦ w t - w' 0 * t
  have hq (t : ℝ) (ht : t ∈ D) : HasDerivWithinAt q (w' t - w' 0) D t := by
    simpa [q] using (hw t ht).sub ((hasDerivWithinAt_id t D).const_mul (w' 0))
  have hmono : MonotoneOn q D :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hq t ht).continuousWithinAt)
      (fun t ht ↦ ((hq t (interior_subset ht)).hasDerivAt (hnhds t ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [((hq t (interior_subset ht)).hasDerivAt (hnhds t ht)).deriv]
        exact sub_nonneg.mpr (hw'mono hzero (interior_subset ht) (interior_subset ht)))
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max 0 (Real.exp (c * b) / w' 0))] with t ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hline : w 0 + w' 0 * t ≤ w t := by
    have hb := hmono hzero (mem_Ici.mpr ht0) ht0
    dsimp [q] at hb
    linarith
  have hbt : Real.exp (c * b) ≤ w' 0 * t := by
    simpa only [mul_comm t (w' 0)] using
      (div_le_iff₀ hw'0).mp ((le_max_right _ _).trans ht)
  have hexp : Real.exp (c * b) ≤ Real.exp (c * v t) := by
    change Real.exp (c * b) ≤ w t
    linarith [Real.exp_pos (c * v 0)]
  exact le_of_mul_le_mul_left (Real.exp_le_exp.mp hexp) hc

end Attouch_Bot_Csetnek_Closed_loop_damping_2023
