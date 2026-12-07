import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Sign.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.asm_1

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

open MeasureTheory
open scoped BigOperators

/-!
A corrected, restricted finite-grid version of (2.7)--(2.9). The original
paper does not settle the normalization, summation bounds, endpoint stencil,
or singular quotients. This variant selects the amplitude `√2 * σ`, sums over
`0 ≤ i,j < N` with cell weight `h²`, updates only `1 ≤ i,j < N`, copies all
four boundary faces, and defines every zero-denominator quotient to be zero.
The separate statement-revision draft records the source and lost scope.
-/

/-- Configuration in (2.7), including the standing image/noise assumption,
the unit perturbation normalization, and the restriction (2.9d).
The physical image domain is the unit square determined by Nh = 1. -/
structure TwoDimensionalDenoisingConfig where
  N : ℕ
  N_ge_two : 2 ≤ N
  h : ℝ
  dt : ℝ
  stabilityConstant : ℝ
  sigma : ℝ
  observed : ℝ → ℝ → ℝ
  clean : ℝ → ℝ → ℝ
  noise : ℝ → ℝ → ℝ
  perturbation : ℝ → ℝ → ℝ
  noise_statistics :
    WhiteNoiseStatistics (Set.Icc (0, 0) (1, 1)) observed clean noise sigma
  mesh_positive : 0 < h
  mesh_identity : (N : ℝ) * h = 1
  time_step_positive : 0 < dt
  stability_restriction : dt / h ^ 2 ≤ stabilityConstant
  perturbation_memLp :
    MemLp (fun p : ℝ × ℝ => perturbation p.1 p.2) 2
      (volume.restrict (Set.Icc (0, 0) (1, 1)))
  perturbation_mean_zero :
    (∫ p : ℝ × ℝ in Set.Icc (0, 0) (1, 1), perturbation p.1 p.2) = 0
  perturbation_l2_norm_one :
    eLpNorm (fun p : ℝ × ℝ => perturbation p.1 p.2) 2
      (volume.restrict (Set.Icc (0, 0) (1, 1))) = 1
  initial_boundary_compatible :
    (∀ (j : ℤ), 0 ≤ j → j ≤ (N : ℤ) →
      observed 0 ((j : ℝ) * h) + Real.sqrt 2 * sigma * perturbation 0 ((j : ℝ) * h) =
      observed h ((j : ℝ) * h) + Real.sqrt 2 * sigma * perturbation h ((j : ℝ) * h)) ∧
    (∀ (j : ℤ), 0 ≤ j → j ≤ (N : ℤ) →
      observed ((N : ℝ) * h) ((j : ℝ) * h) +
          Real.sqrt 2 * sigma * perturbation ((N : ℝ) * h) ((j : ℝ) * h) =
      observed (((N : ℝ) - 1) * h) ((j : ℝ) * h) +
          Real.sqrt 2 * sigma * perturbation (((N : ℝ) - 1) * h) ((j : ℝ) * h)) ∧
    (∀ (i : ℤ), 0 ≤ i → i ≤ (N : ℤ) →
      observed ((i : ℝ) * h) 0 + Real.sqrt 2 * sigma * perturbation ((i : ℝ) * h) 0 =
      observed ((i : ℝ) * h) h + Real.sqrt 2 * sigma * perturbation ((i : ℝ) * h) h) ∧
    (∀ (i : ℤ), 0 ≤ i → i ≤ (N : ℤ) →
      observed ((i : ℝ) * h) ((N : ℝ) * h) +
          Real.sqrt 2 * sigma * perturbation ((i : ℝ) * h) ((N : ℝ) * h) =
      observed ((i : ℝ) * h) (((N : ℝ) - 1) * h) +
          Real.sqrt 2 * sigma * perturbation ((i : ℝ) * h) (((N : ℝ) - 1) * h))

/-- Grid coordinates, used for both x_i and y_j in (2.7a). -/
noncomputable def denoisingGridCoordinate
    (cfg : TwoDimensionalDenoisingConfig) (i : ℤ) : ℝ :=
  (i : ℝ) * cfg.h

/-- Sampling times t_n = n dt in (2.7b). -/
noncomputable def denoisingSamplingTime
    (cfg : TwoDimensionalDenoisingConfig) (n : ℕ) : ℝ :=
  (n : ℝ) * cfg.dt

/-- A grid state. The method relation constrains only physical nodes `0,...,N`. -/
structure DenoisingGridState where
  values : ℤ → ℤ → ℝ

/-- Mean preservation under the selected initial perturbation amplitude. -/
theorem denoising_initial_mean
    (cfg : TwoDimensionalDenoisingConfig) (a : ℝ)
    (hobs : Integrable (fun p : ℝ × ℝ => cfg.observed p.1 p.2)
      (volume.restrict (Set.Icc (0, 0) (1, 1)))) :
    (∫ p : ℝ × ℝ in Set.Icc (0, 0) (1, 1),
      (cfg.observed p.1 p.2 + a * cfg.perturbation p.1 p.2)) =
    (∫ p : ℝ × ℝ in Set.Icc (0, 0) (1, 1), cfg.observed p.1 p.2) := by
  letI : IsFiniteMeasure
      ((volume : Measure (ℝ × ℝ)).restrict
        (Set.Icc ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)))) :=
    isFiniteMeasure_restrict.mpr
      (isCompact_Icc.measure_ne_top (μ := (volume : Measure (ℝ × ℝ))))
  have hpert : Integrable (fun p : ℝ × ℝ => cfg.perturbation p.1 p.2)
      (volume.restrict (Set.Icc (0, 0) (1, 1))) :=
    memLp_one_iff_integrable.mp
      (cfg.perturbation_memLp.mono_exponent (by norm_num : (1 : ENNReal) ≤ 2))
  rw [integral_add hobs (hpert.const_mul a), integral_const_mul,
    cfg.perturbation_mean_zero, mul_zero, add_zero]

private theorem denoising_perturbation_sq_integral_one
    (cfg : TwoDimensionalDenoisingConfig) :
    (∫ p : ℝ × ℝ in Set.Icc (0, 0) (1, 1),
      cfg.perturbation p.1 p.2 ^ 2) = 1 := by
  let μ : Measure (ℝ × ℝ) := volume.restrict (Set.Icc (0, 0) (1, 1))
  let f : ℝ × ℝ → ℝ := fun p => cfg.perturbation p.1 p.2
  let F : Lp ℝ 2 μ := cfg.perturbation_memLp.toLp f
  have hnorm : ‖F‖ = 1 := by
    rw [Lp.norm_toLp, cfg.perturbation_l2_norm_one]
    norm_num
  have hsq : (∫ p, (F p) ^ 2 ∂μ) = 1 := by
    calc
      _ = inner ℝ F F := by
        rw [L2.inner_def]
        simp [Real.norm_eq_abs, sq_abs]
      _ = ‖F‖ ^ 2 := real_inner_self_eq_norm_sq F
      _ = 1 := by rw [hnorm]; norm_num
  have hae : F =ᵐ[μ] f := MemLp.coeFn_toLp cfg.perturbation_memLp
  calc
    _ = ∫ p, (F p) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hae] with p hp
      simp [f, hp]
    _ = 1 := hsq

/-- Unit L² normalization makes the half-squared residual equal to `a²/2`. -/
theorem denoising_initial_half_residual
    (cfg : TwoDimensionalDenoisingConfig) (a : ℝ) :
    (∫ p : ℝ × ℝ in Set.Icc (0, 0) (1, 1),
      (1 / 2 : ℝ) *
        ((cfg.observed p.1 p.2 + a * cfg.perturbation p.1 p.2) -
          cfg.observed p.1 p.2) ^ 2) = a ^ 2 / 2 := by
  simp_rw [add_sub_cancel_left]
  simp_rw [mul_pow]
  have heq (p : ℝ × ℝ) :
      (1 / 2 : ℝ) * (a ^ 2 * cfg.perturbation p.1 p.2 ^ 2) =
        (a ^ 2 / 2) * cfg.perturbation p.1 p.2 ^ 2 := by ring
  simp_rw [heq]
  rw [integral_const_mul, denoising_perturbation_sq_integral_one cfg]
  ring

/-- The literal amplitude `σ` misses the half-squared fidelity target. -/
theorem denoising_literal_initial_fidelity_ne
    (cfg : TwoDimensionalDenoisingConfig) :
    (∫ p : ℝ × ℝ in Set.Icc (0, 0) (1, 1),
      (1 / 2 : ℝ) *
        ((cfg.observed p.1 p.2 + cfg.sigma * cfg.perturbation p.1 p.2) -
          cfg.observed p.1 p.2) ^ 2) ≠ cfg.sigma ^ 2 := by
  rw [denoising_initial_half_residual]
  have hsigma : 0 < cfg.sigma := cfg.noise_statistics.2.2.2.2.1
  nlinarith [sq_pos_of_pos hsigma]

/-- The corrected amplitude `√2 σ` meets the source's fidelity target. -/
theorem denoising_corrected_initial_fidelity
    (cfg : TwoDimensionalDenoisingConfig) :
    (∫ p : ℝ × ℝ in Set.Icc (0, 0) (1, 1),
      (1 / 2 : ℝ) *
        ((cfg.observed p.1 p.2 + Real.sqrt 2 * cfg.sigma * cfg.perturbation p.1 p.2) -
          cfg.observed p.1 p.2) ^ 2) = cfg.sigma ^ 2 := by
  rw [denoising_initial_half_residual, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The h-scaled forward x difference (2.9a). -/
noncomputable def denoisingForwardX
    (h : ℝ) (v : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  fwdDiff 1 (fun k => v k j) i / h

/-- The analogous forward y difference. -/
noncomputable def denoisingForwardY
    (h : ℝ) (v : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  fwdDiff 1 (fun k => v i k) j / h

/-- The backward x difference (v(i,j) - v(i-1,j)) / h. -/
noncomputable def denoisingBackwardX
    (h : ℝ) (v : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  fwdDiff 1 (fun k => v k j) (i - 1) / h

/-- The analogous backward y difference. -/
noncomputable def denoisingBackwardY
    (h : ℝ) (v : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  fwdDiff 1 (fun k => v i k) (j - 1) / h

/-- The minmod slope limiter (2.9b), using the canonical sign function. -/
noncomputable def denoisingMinmod (a b : ℝ) : ℝ :=
  ((SignType.sign a : ℝ) + (SignType.sign b : ℝ)) / 2 * min |a| |b|

/-- The slope limiter is positively homogeneous. -/
theorem denoising_minmod_scale (a b c : ℝ) (hc : 0 < c) :
    denoisingMinmod (c * a) (c * b) = c * denoisingMinmod a b := by
  have hsign (x : ℝ) : SignType.sign (c * x) = SignType.sign x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [sign_neg hx, sign_neg (mul_neg_of_pos_of_neg hc hx)]
    · simp
    · rw [sign_pos hx, sign_pos (mul_pos hc hx)]
  simp only [denoisingMinmod, hsign, abs_mul, abs_of_pos hc]
  rw [← mul_min_of_nonneg |a| |b| hc.le]
  ring

/-- A zero first slope makes minmod vanish. -/
theorem denoising_minmod_zero_left (b : ℝ) :
    denoisingMinmod 0 b = 0 := by
  simp [denoisingMinmod]

/-- A zero second slope makes minmod vanish. -/
theorem denoising_minmod_zero_right (a : ℝ) :
    denoisingMinmod a 0 = 0 := by
  simp [denoisingMinmod]

/-- Explicit convention for the singular flux and multiplier quotients. -/
noncomputable def denoisingZeroQuotient (numerator denominator : ℝ) : ℝ :=
  if denominator = 0 then 0 else numerator / denominator

/-- Scaling all three increments by `1/h` preserves the normalized flux. -/
theorem denoising_flux_scale (a b d h : ℝ) (hh : 0 < h) :
    denoisingZeroQuotient (a / h)
      (Real.sqrt ((a / h) ^ 2 + (denoisingMinmod (b / h) (d / h)) ^ 2)) =
    denoisingZeroQuotient a
      (Real.sqrt (a ^ 2 + (denoisingMinmod b d) ^ 2)) := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hm : denoisingMinmod (b / h) (d / h) =
      denoisingMinmod b d / h := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      denoising_minmod_scale b d h⁻¹ (inv_pos.mpr hh)
  have hs : Real.sqrt ((a / h) ^ 2 + (denoisingMinmod (b / h) (d / h)) ^ 2) =
      Real.sqrt (a ^ 2 + (denoisingMinmod b d) ^ 2) / h := by
    rw [hm]
    have heq : (a / h) ^ 2 + (denoisingMinmod b d / h) ^ 2 =
        (a ^ 2 + (denoisingMinmod b d) ^ 2) / h ^ 2 := by ring
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_pos hh]
  rw [hs]
  unfold denoisingZeroQuotient
  by_cases hz : Real.sqrt (a ^ 2 + denoisingMinmod b d ^ 2) = 0
  · simp [hz]
  · have hzh : Real.sqrt (a ^ 2 + denoisingMinmod b d ^ 2) / h ≠ 0 :=
      div_ne_zero hz hh0
    simp only [if_neg hz, if_neg hzh]
    field_simp

/-- The x flux inside the first backward difference in (2.8a). -/
noncomputable def denoisingFluxX
    (h : ℝ) (v : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  denoisingZeroQuotient (denoisingForwardX h v i j)
    (Real.sqrt ((denoisingForwardX h v i j) ^ 2 +
      (denoisingMinmod (denoisingForwardY h v i j)
        (denoisingBackwardY h v i j)) ^ 2))

/-- The y flux inside the second backward difference in (2.8a). -/
noncomputable def denoisingFluxY
    (h : ℝ) (v : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  denoisingZeroQuotient (denoisingForwardY h v i j)
    (Real.sqrt ((denoisingForwardY h v i j) ^ 2 +
      (denoisingMinmod (denoisingForwardX h v i j)
        (denoisingBackwardX h v i j)) ^ 2))

/-- The rectangular quadrature sites selected for this restricted variant. -/
noncomputable def denoisingSummationSites (cfg : TwoDimensionalDenoisingConfig) : Finset (ℤ × ℤ) :=
  (Finset.Ico 0 (cfg.N : ℤ)).product (Finset.Ico 0 (cfg.N : ℤ))

/-- One discrete multiplier summand, with the selected singular convention. -/
noncomputable def denoisingMultiplierBracket (A G : ℝ × ℝ) : ℝ :=
  let magnitude := Real.sqrt (G.1 ^ 2 + G.2 ^ 2)
  magnitude - denoisingZeroQuotient (A.1 * G.1 + A.2 * G.2) magnitude

private theorem denoising_multiplier_bracket_scale (A G : ℝ × ℝ) (h : ℝ)
    (hh : 0 < h) :
    denoisingMultiplierBracket (A.1 / h, A.2 / h) (G.1 / h, G.2 / h) =
      denoisingMultiplierBracket A G / h := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hs : Real.sqrt ((G.1 / h) ^ 2 + (G.2 / h) ^ 2) =
      Real.sqrt (G.1 ^ 2 + G.2 ^ 2) / h := by
    have heq : (G.1 / h) ^ 2 + (G.2 / h) ^ 2 =
        (G.1 ^ 2 + G.2 ^ 2) / h ^ 2 := by ring
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_pos hh]
  have hd : A.1 / h * (G.1 / h) + A.2 / h * (G.2 / h) =
      (A.1 * G.1 + A.2 * G.2) / h ^ 2 := by ring
  unfold denoisingMultiplierBracket
  dsimp
  rw [hs, hd]
  unfold denoisingZeroQuotient
  by_cases hz : Real.sqrt (G.1 ^ 2 + G.2 ^ 2) = 0
  · simp [hz]
  · have hzh : Real.sqrt (G.1 ^ 2 + G.2 ^ 2) / h ≠ 0 := div_ne_zero hz hh0
    simp only [if_neg hz, if_neg hzh]
    field_simp

/-- Conversion of the unscaled printed prefactor to scaled differences. -/
theorem denoising_multiplier_scale {α : Type*} (S : Finset α)
    (A G : α → ℝ × ℝ) (h sigma : ℝ) (hh : 0 < h) (hsigma : 0 < sigma) :
    -(h / (2 * sigma ^ 2)) * ∑ s ∈ S, denoisingMultiplierBracket (A s) (G s) =
      -(h ^ 2 / (2 * sigma ^ 2)) *
        ∑ s ∈ S,
          denoisingMultiplierBracket
            ((A s).1 / h, (A s).2 / h) ((G s).1 / h, (G s).2 / h) := by
  simp_rw [denoising_multiplier_bracket_scale (hh := hh)]
  rw [← Finset.sum_div]
  field_simp

/-- The discrete multiplier with fixed rectangular sites and `h²` cell weight.
The reference increments are from the time-zero iterate, as printed. -/
noncomputable def denoisingDiscreteMultiplier
    (cfg : TwoDimensionalDenoisingConfig)
    (initial current : DenoisingGridState) : ℝ :=
  -(cfg.h ^ 2) / (2 * cfg.sigma ^ 2) *
    ∑ p ∈ denoisingSummationSites cfg,
      let dx := denoisingForwardX cfg.h current.values p.1 p.2
      let dy := denoisingForwardY cfg.h current.values p.1 p.2
      denoisingMultiplierBracket
        (denoisingForwardX cfg.h initial.values p.1 p.2,
          denoisingForwardY cfg.h initial.values p.1 p.2) (dx, dy)

/-- The explicit Euler stencil (2.8a); the method applies it only at interior nodes. -/
noncomputable def denoisingIterationStep
    (cfg : TwoDimensionalDenoisingConfig)
    (initial current : DenoisingGridState) : DenoisingGridState where
  values i j :=
    current.values i j + cfg.dt *
        (denoisingBackwardX cfg.h (denoisingFluxX cfg.h current.values) i j +
          denoisingBackwardY cfg.h (denoisingFluxY cfg.h current.values) i j) -
      cfg.dt * denoisingDiscreteMultiplier cfg initial current *
        (current.values i j -
          cfg.observed (denoisingGridCoordinate cfg i) (denoisingGridCoordinate cfg j))

/-- Sampling, initialization, interior update and copied boundary equations for
the corrected restricted variant. `image` is time-first. No convergence or
exact discrete constraint preservation is asserted. -/
structure TwoDimensionalDenoisingMethod
    (cfg : TwoDimensionalDenoisingConfig) where
  state : ℕ → DenoisingGridState
  image : ℝ → ℝ → ℝ → ℝ
  sampling : ∀ (n : ℕ) (i j : ℤ),
    0 ≤ i → i ≤ (cfg.N : ℤ) → 0 ≤ j → j ≤ (cfg.N : ℤ) →
    (state n).values i j = image (denoisingSamplingTime cfg n)
      (denoisingGridCoordinate cfg i) (denoisingGridCoordinate cfg j)
  initial_condition : ∀ (i j : ℤ),
    0 ≤ i → i ≤ (cfg.N : ℤ) → 0 ≤ j → j ≤ (cfg.N : ℤ) →
    (state 0).values i j =
      cfg.observed (denoisingGridCoordinate cfg i) (denoisingGridCoordinate cfg j) +
        (Real.sqrt 2 * cfg.sigma) *
          cfg.perturbation (denoisingGridCoordinate cfg i) (denoisingGridCoordinate cfg j)
  update : ∀ (n : ℕ) (i j : ℤ),
    1 ≤ i → i < (cfg.N : ℤ) → 1 ≤ j → j < (cfg.N : ℤ) →
    (state (n + 1)).values i j =
      (denoisingIterationStep cfg (state 0) (state n)).values i j
  boundary_left : ∀ (n : ℕ) (j : ℤ), 0 ≤ j → j ≤ (cfg.N : ℤ) →
    (state n).values 0 j = (state n).values 1 j
  boundary_right : ∀ (n : ℕ) (j : ℤ), 0 ≤ j → j ≤ (cfg.N : ℤ) →
    (state n).values (cfg.N : ℤ) j = (state n).values ((cfg.N : ℤ) - 1) j
  boundary_bottom : ∀ (n : ℕ) (i : ℤ), 0 ≤ i → i ≤ (cfg.N : ℤ) →
    (state n).values i 0 = (state n).values i 1
  boundary_top : ∀ (n : ℕ) (i : ℤ), 0 ≤ i → i ≤ (cfg.N : ℤ) →
    (state n).values i (cfg.N : ℤ) = (state n).values i ((cfg.N : ℤ) - 1)

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
