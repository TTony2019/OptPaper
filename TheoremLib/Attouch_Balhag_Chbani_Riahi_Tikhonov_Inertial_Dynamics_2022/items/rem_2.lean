import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_2
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.thm_1

namespace AttouchBalhagChbaniRiahi2022

/-! Remark 2 of the paper states that the controlled decay property `(CD)_λ` used in
Attouch--László corresponds to the limiting case `c → +∞`, `a → +∞` of condition `(H₁)`
of Theorem 4.

`(H₁)` is
`(1/√ε)' ≤ min (2λ - δ) (δ - (a+1)/a * λ)`, with admissible `λ` satisfying
`δ/2 < λ < a/(a+1) * δ` when `0 < δ ≤ 2 - 1/c`, and
`(δ + 1/c + √((δ + 1/c)² - 4))/2 < λ < a/(a+1) * δ` when `δ > 2 - 1/c`,
while `(CD)_λ` is `(1/√ε)' ≤ min (2λ - δ) (δ - λ)` with
`δ/2 < λ < δ` when `0 < δ ≤ 2`, and `(δ + √(δ² - 4))/2 < λ < δ` when `δ > 2`.

The theorems below record the two limits that make the correspondence rigorous: as `a → +∞`
the bound `min (2λ - δ) (δ - (a+1)/a * λ)` tends to `min (2λ - δ) (δ - λ)` and the upper
endpoint `a/(a+1) * δ` tends to `δ`; as `c → +∞` the case-2 lower endpoint
`(δ + 1/c + √((δ + 1/c)² - 4))/2` tends to `(δ + √(δ² - 4))/2` and the case-2 trigger
`δ > 2 - 1/c` tends to `δ > 2`. -/

/-- Remark 2, main content: as `a → +∞` the coefficient bound in `(H₁)` tends to the
coefficient bound in `(CD)_λ`. -/
theorem remark2_h1_bound_tendsto_cd_bound (δ ell : ℝ) :
    Filter.Tendsto (fun a : ℝ => min (2 * ell - δ) (δ - (a + 1) / a * ell))
      Filter.atTop (nhds (min (2 * ell - δ) (δ - ell))) := by
  have hratio : Filter.Tendsto (fun a : ℝ => (a + 1) / a) Filter.atTop (nhds 1) := by
    have heq : (fun a : ℝ => (a + 1) / a) =ᶠ[Filter.atTop] fun a : ℝ => 1 + a⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha
      have ha0 : a ≠ 0 := ne_of_gt ha
      field_simp
    have h0 : Filter.Tendsto (fun a : ℝ => 1 + a⁻¹) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    exact Filter.Tendsto.congr' heq.symm (by simpa only [add_zero] using h0)
  have hlim : Filter.Tendsto (fun a : ℝ => δ - (a + 1) / a * ell) Filter.atTop
      (nhds (δ - ell)) := by
    have h := hratio.mul_const ell
    simpa using tendsto_const_nhds.sub h
  exact tendsto_const_nhds.min hlim

/-- Remark 2: as `a → +∞` the upper endpoint `a/(a+1) * δ` of the admissible `λ`-interval in
`(H₁)` tends to the upper endpoint `δ` of `(CD)_λ`. -/
theorem remark2_h1_upper_endpoint_tendsto (δ : ℝ) :
    Filter.Tendsto (fun a : ℝ => a / (a + 1) * δ) Filter.atTop (nhds δ) := by
  have hratio : Filter.Tendsto (fun a : ℝ => a / (a + 1)) Filter.atTop (nhds 1) := by
    have heq : (fun a : ℝ => a / (a + 1)) =ᶠ[Filter.atTop] fun a : ℝ => (1 + a⁻¹)⁻¹ := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with a ha
      have ha0 : a ≠ 0 := ne_of_gt ha
      have ha1 : a + 1 ≠ 0 := by positivity
      field_simp
    have h : Filter.Tendsto (fun a : ℝ => 1 + a⁻¹) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    exact Filter.Tendsto.congr' heq.symm (by simpa using h.inv₀ (by norm_num))
  simpa using hratio.mul_const δ

/-- Remark 2: as `c → +∞` the case-2 lower endpoint of the admissible `λ`-interval in `(H₁)`
tends to the case-2 lower endpoint of `(CD)_λ`. -/
theorem remark2_h1_lower_endpoint_tendsto (δ : ℝ) :
    Filter.Tendsto (fun c : ℝ => (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2)
      Filter.atTop (nhds ((δ + Real.sqrt (δ ^ 2 - 4)) / 2)) := by
  have hc : Filter.Tendsto (fun c : ℝ => 1 / c) Filter.atTop (nhds 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have h1 : Filter.Tendsto (fun c : ℝ => δ + 1 / c) Filter.atTop (nhds (δ + 0)) :=
    tendsto_const_nhds.add hc
  have h2 : Filter.Tendsto (fun c : ℝ => (δ + 1 / c) ^ 2 - 4) Filter.atTop
      (nhds (δ ^ 2 - 4)) := by
    have := h1.pow 2
    simpa using this.sub_const 4
  have h3 : Filter.Tendsto (fun c : ℝ => Real.sqrt ((δ + 1 / c) ^ 2 - 4)) Filter.atTop
      (nhds (Real.sqrt (δ ^ 2 - 4))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp h2
  have h4 : Filter.Tendsto (fun c : ℝ => δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4))
      Filter.atTop (nhds (δ + 0 + Real.sqrt (δ ^ 2 - 4))) :=
    h1.add h3
  simpa using h4.div_const 2

/-- Remark 2: as `c → +∞` the trigger `δ > 2 - 1/c` of case 2 in `(H₁)` tends to the trigger
`δ > 2` of case 2 in `(CD)_λ`. -/
theorem remark2_h1_case2_trigger_tendsto :
    Filter.Tendsto (fun c : ℝ => 2 - 1 / c) Filter.atTop (nhds 2) := by
  have hc : Filter.Tendsto (fun c : ℝ => 1 / c) Filter.atTop (nhds 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  simpa using tendsto_const_nhds.sub hc

end AttouchBalhagChbaniRiahi2022
