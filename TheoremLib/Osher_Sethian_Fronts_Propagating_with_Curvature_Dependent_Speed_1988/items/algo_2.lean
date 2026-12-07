import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.algo_1
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.ext_def_3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Godunov's one-dimensional upwind update: affine restricted variant

This worker-proposed specialization takes `H r = speed * r + offset`.
The grid state and conservative update form are reused from `algo_1`.
Reconstruction uses left-closed, right-open cells, and its evolution is
explicit characteristic translation. Under `|speed| * dt ≤ dx`, cell
averaging is to be identified with the conservative upwind step.

The numerical flux uses the explicit transported Riemann datum from
`ext_def_3`, not its unconstrained pointwise interface-state field. Local
spatial constancy of the physical flux also specifies its essential trace.
The corrected extremum formula uses the closed state interval, the minimand
`chi * H`, and a separate diagonal value. The source's unexplained `f` is `H`.

These are documented revisions, not attributed corrections of the paper.
The general nonlinear entropy-solution theorem and the PSC Hamiltonians are
outside this variant. In particular, the file does not claim to construct
the dependency's full weak/entropy Riemann-solution structure. The lemmas below identify its cell averages with the conservative step and
prove the corresponding CFL order preservation.
-/

noncomputable section

namespace OsherSethian1988

/-- Positive mesh and an explicit affine physical flux. The CFL restriction
is a hypothesis of the evolution/averaging and monotonicity results below. -/
structure GodunovConfig (H : ℝ → ℝ) where
  dx : ℝ
  dt : ℝ
  dx_pos : 0 < dx
  dt_pos : 0 < dt
  speed : ℝ
  offset : ℝ
  affine_flux : ∀ r : ℝ, H r = speed * r + offset

/-- The interface labelled `j+1/2`, on a uniform grid centered at `j*dx`. -/
def godunovInterface {H : ℝ → ℝ} (c : GodunovConfig H) (j : ℤ) : ℝ :=
  ((j : ℝ) + 1 / 2) * c.dx

/-- The documented half-open endpoint correction of (3.6). -/
structure GodunovReconstruction {H : ℝ → ℝ} (c : GodunovConfig H)
    (s : ConservationGridState) (profile : ℝ → ℝ) : Prop where
  cell_value : ∀ (j : ℤ) (x : ℝ),
    godunovInterface c (j - 1) ≤ x → x < godunovInterface c j →
      profile x = s.values j

/-- Canonical half-open reconstruction using the integer floor. -/
def godunovReconstruction {H : ℝ → ℝ} (c : GodunovConfig H)
    (s : ConservationGridState) (x : ℝ) : ℝ :=
  s.values (Int.floor (x / c.dx + 1 / 2))

/-- Explicit characteristic evolution from the current grid state.
Space precedes time, as in the scalar Riemann dependency. -/
def godunovExactSolution {H : ℝ → ℝ} (c : GodunovConfig H)
    (s : ConservationGridState) (x t : ℝ) : ℝ :=
  godunovReconstruction c s (x - c.speed * t)

/-- Transport of the dependency's Riemann initial datum at interface zero. -/
def godunovRiemannSolution {H : ℝ → ℝ} (c : GodunovConfig H)
    (uL uR x t : ℝ) : ℝ :=
  scalarRiemannInitialData 0 uL uR (x - c.speed * t)

/-- Affine upwind flux. At zero speed the physical flux is constant. -/
def godunovFlux {H : ℝ → ℝ} (c : GodunovConfig H) (uL uR : ℝ) : ℝ :=
  if 0 ≤ c.speed then H uL else H uR

/-- Equation (3.5) with the neighboring-state Riemann fluxes.
The flux on the left of cell `j` uses `(u_(j-1), u_j)`. -/
def godunovStep {H : ℝ → ℝ} (c : GodunovConfig H)
    (s : ConservationGridState) : ConservationGridState where
  values j := s.values j - (c.dt / c.dx) *
    (godunovFlux c (s.values j) (s.values (j + 1)) -
      godunovFlux c (s.values (j - 1)) (s.values j))

/-- The conservative Godunov relation between successive grid states. -/
structure GodunovUpdate {H : ℝ → ℝ} (c : GodunovConfig H)
    (current next : ConservationGridState) : Prop where
  equation : ∀ j, next.values j = (godunovStep c current).values j

/-- Repeated conservative Godunov steps from specified initial data. -/
structure GodunovEvolution {H : ℝ → ℝ} (c : GodunovConfig H)
    (initial : ConservationGridState) where
  state : ℕ → ConservationGridState
  initial_value : state 0 = initial
  update : ∀ n, GodunovUpdate c (state n) (state (n + 1))

/-- Cell averaging at `dt`; the main result uses `godunovExactSolution c s`. -/
def godunovCellAverage {H : ℝ → ℝ} (c : GodunovConfig H)
    (solution : ℝ → ℝ → ℝ) : ConservationGridState where
  values j := c.dx⁻¹ *
    ∫ x in godunovInterface c (j - 1)..godunovInterface c j,
      solution x c.dt

/-- Exact-evolve-and-average update from the specified current grid state. -/
structure GodunovCellAverageUpdate {H : ℝ → ℝ} (c : GodunovConfig H)
    (current next : ConservationGridState) : Prop where
  cell_integrable : ∀ j : ℤ,
    IntervalIntegrable (fun x => godunovExactSolution c current x c.dt)
      MeasureTheory.volume
      (godunovInterface c (j - 1)) (godunovInterface c j)
  equation : ∀ j, next.values j =
    (godunovCellAverage c (godunovExactSolution c current)).values j

/-! ## Item-local prerequisites and algorithm conclusions

The floor and interval-integral APIs listed in the plan are reused directly.
-/

open Filter MeasureTheory Set
open scoped Topology

variable {H : ℝ → ℝ} (c : GodunovConfig H)

/-- Cell bounds correspond exactly to the canonical floor index. -/
lemma godunov_cell_index_iff (j : ℤ) (x : ℝ) :
    (godunovInterface c (j - 1) ≤ x ∧ x < godunovInterface c j) ↔
      Int.floor (x / c.dx + 1 / 2) = j := by
  rw [Int.floor_eq_iff]
  simp only [godunovInterface, Int.cast_sub, Int.cast_one]
  constructor
  · rintro ⟨hl, hr⟩
    constructor
    · have := (le_div_iff₀ c.dx_pos).2 (show ((j : ℝ) - 1 / 2) * c.dx ≤ x by nlinarith)
      nlinarith
    · have := (div_lt_iff₀ c.dx_pos).2 hr
      nlinarith
  · rintro ⟨hl, hr⟩
    have hdiv : x / c.dx * c.dx = x := div_mul_cancel₀ x (ne_of_gt c.dx_pos)
    constructor <;> nlinarith [c.dx_pos]

lemma godunovReconstruction_cell_value (s : ConservationGridState)
    (j : ℤ) (x : ℝ) (hl : godunovInterface c (j - 1) ≤ x)
    (hr : x < godunovInterface c j) :
    godunovReconstruction c s x = s.values j := by
  unfold godunovReconstruction
  rw [(godunov_cell_index_iff c j x).1 ⟨hl, hr⟩]

lemma godunovReconstruction_spec (s : ConservationGridState) :
    GodunovReconstruction c s (godunovReconstruction c s) := by
  exact ⟨fun j x hl hr => godunovReconstruction_cell_value c s j x hl hr⟩

lemma godunovExactSolution_initial (s : ConservationGridState) (x : ℝ) :
    godunovExactSolution c s x 0 = godunovReconstruction c s x := by
  simp [godunovExactSolution]

/-- Exact evolution along every affine characteristic, for all real times. -/
lemma godunovExactSolution_characteristic (s : ConservationGridState) (y t : ℝ) :
    godunovExactSolution c s (y + c.speed * t) t =
      godunovReconstruction c s y := by
  simp [godunovExactSolution]

/-- The speed sign is exactly the physical-flux derivative sign on ℝ. -/
lemma godunov_physical_flux_derivative (r : ℝ) :
    HasDerivAt H c.speed r := by
  have heq : H = fun x => c.speed * x + c.offset := funext c.affine_flux
  have hp : HasDerivAt (fun x => c.speed * x + c.offset) c.speed r := by
    simpa using ((hasDerivAt_id r).const_mul c.speed).add_const c.offset
  convert hp using 1

lemma godunovFlux_consistent (r : ℝ) : godunovFlux c r r = H r := by
  simp [godunovFlux]

lemma godunovFlux_of_nonneg (ha : 0 ≤ c.speed) (uL uR : ℝ) :
    godunovFlux c uL uR = H uL := by
  simp [godunovFlux, ha]

lemma godunovFlux_of_pos (ha : 0 < c.speed) (uL uR : ℝ) :
    godunovFlux c uL uR = H uL := by
  exact godunovFlux_of_nonneg c ha.le uL uR

lemma godunovFlux_of_neg (ha : c.speed < 0) (uL uR : ℝ) :
    godunovFlux c uL uR = H uR := by
  simp [godunovFlux, not_le.mpr ha]

/-- At any positive time the Riemann physical flux is constant near zero,
including zero speed even when the states themselves jump at zero. -/
lemma godunovRiemannSolution_flux_locally_constant (uL uR t : ℝ) (ht : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x| < ε →
      H (godunovRiemannSolution c uL uR x t) = godunovFlux c uL uR := by
  rcases lt_trichotomy c.speed 0 with ha | ha | ha
  · refine ⟨-c.speed * t, mul_pos (neg_pos.mpr ha) ht, ?_⟩
    intro x hx
    have hx' := (abs_lt.mp hx).1
    have hxt : ¬ x - c.speed * t ≤ 0 := by nlinarith
    simp [godunovRiemannSolution, scalarRiemannInitialData, hxt,
      godunovFlux, not_le.mpr ha]
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    simp only [c.affine_flux, ha, zero_mul, zero_add, godunovFlux,
      le_refl, if_true]
  · refine ⟨c.speed * t, mul_pos ha ht, ?_⟩
    intro x hx
    have hxt : x - c.speed * t ≤ 0 := by linarith [(abs_lt.mp hx).2]
    simp [godunovRiemannSolution, scalarRiemannInitialData, hxt,
      godunovFlux, ha.le]

lemma godunovRiemannSolution_flux_trace (uL uR t : ℝ) (ht : 0 < t) :
    Tendsto (fun x => H (godunovRiemannSolution c uL uR x t))
      (𝓝 0) (𝓝 (godunovFlux c uL uR)) := by
  obtain ⟨ε, hε, he⟩ := godunovRiemannSolution_flux_locally_constant c uL uR t ht
  apply Tendsto.congr' (f₁ := fun _ : ℝ => godunovFlux c uL uR) _ tendsto_const_nhds
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with x hx
  exact (he x (by simpa [Real.dist_eq] using hx)).symm

/-- An a.e.-equal representative has the same local a.e. constant flux.
No pointwise value on the interface line is required. -/
lemma godunovRiemannSolution_essential_flux_trace (uL uR t : ℝ) (ht : 0 < t)
    (v : ℝ → ℝ)
    (hv : ∀ᵐ x ∂volume, v x = godunovRiemannSolution c uL uR x t) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ᵐ x ∂(volume.restrict (Ioo (-ε) ε)), H (v x) = godunovFlux c uL uR := by
  obtain ⟨ε, hε, he⟩ := godunovRiemannSolution_flux_locally_constant c uL uR t ht
  refine ⟨ε, hε, ?_⟩
  apply (ae_restrict_iff' measurableSet_Ioo).2
  filter_upwards [hv] with x hx
  intro hmem
  rw [hx]
  exact he x (abs_lt.mpr hmem)

/-- Only neighboring initial states determine the interface flux before
one full cell crossing. Endpoint time is unnecessary for time integration. -/
lemma godunovExactSolution_interface_flux (s : ConservationGridState)
    (j : ℤ) (t : ℝ) (ht : 0 < t) (hc : |c.speed| * t < c.dx) :
    H (godunovExactSolution c s (godunovInterface c j) t) =
      godunovFlux c (s.values j) (s.values (j + 1)) := by
  rcases lt_trichotomy c.speed 0 with ha | ha | ha
  · rw [godunovFlux_of_neg c ha]
    congr 1
    unfold godunovExactSolution
    apply godunovReconstruction_cell_value c s (j + 1)
    all_goals
      simp only [godunovInterface, Int.cast_add, Int.cast_sub, Int.cast_one,
        abs_of_neg ha] at *
      nlinarith [mul_neg_of_neg_of_pos ha ht]
  · simp [c.affine_flux, ha, godunovFlux]
  · rw [godunovFlux_of_pos c ha]
    congr 1
    unfold godunovExactSolution
    apply godunovReconstruction_cell_value c s j
    all_goals
      simp only [godunovInterface, Int.cast_sub, Int.cast_one, abs_of_pos ha] at *
      nlinarith [mul_pos ha ht]

/-- The increasing-state flux is an attained minimum on a closed interval. -/
lemma godunovFlux_isLeast (uL uR : ℝ) (h : uL ≤ uR) :
    IsLeast (H '' Icc uL uR) (godunovFlux c uL uR) := by
  by_cases ha : 0 ≤ c.speed
  · rw [godunovFlux_of_nonneg c ha]
    refine ⟨⟨uL, ⟨le_rfl, h⟩, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    simp only [c.affine_flux]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hv.1)]
  · have hn := lt_of_not_ge ha
    rw [godunovFlux_of_neg c hn]
    refine ⟨⟨uR, ⟨h, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    simp only [c.affine_flux]
    nlinarith [mul_nonneg (neg_nonneg.mpr hn.le) (sub_nonneg.mpr hv.2)]

/-- The decreasing-state flux is an attained maximum on a closed interval. -/
lemma godunovFlux_isGreatest (uL uR : ℝ) (h : uR < uL) :
    IsGreatest (H '' Icc uR uL) (godunovFlux c uL uR) := by
  by_cases ha : 0 ≤ c.speed
  · rw [godunovFlux_of_nonneg c ha]
    refine ⟨⟨uL, ⟨h.le, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    simp only [c.affine_flux]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hv.2)]
  · have hn := lt_of_not_ge ha
    rw [godunovFlux_of_neg c hn]
    refine ⟨⟨uR, ⟨le_rfl, h.le⟩, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    simp only [c.affine_flux]
    nlinarith [mul_nonneg (neg_nonneg.mpr hn.le) (sub_nonneg.mpr hv.1)]

/-- Attainment prevents the signed minimum from being a totalized empty infimum. -/
lemma godunovFlux_signed_minimum_attained (uL uR : ℝ) (h : uL ≠ uR) :
    IsLeast
      ((fun v => (uR - uL).sign * H v) '' Icc (min uL uR) (max uL uR))
      ((uR - uL).sign * godunovFlux c uL uR) := by
  rcases lt_or_gt_of_ne h with hu | hu
  · simpa [Real.sign_of_pos (sub_pos.mpr hu), min_eq_left hu.le,
      max_eq_right hu.le] using godunovFlux_isLeast c uL uR hu.le
  · rw [Real.sign_of_neg (sub_neg.mpr hu), min_eq_right hu.le, max_eq_left hu.le]
    obtain ⟨⟨v, hv, he⟩, hlo⟩ := godunovFlux_isGreatest c uL uR hu
    refine ⟨⟨v, hv, by simp [he]⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have := hlo ⟨w, hw, rfl⟩
    linarith

/-- Corrected signed-minimum formula for unequal states. The diagonal is
`godunovFlux_consistent`, rather than a zero sign times an infimum. -/
lemma godunovFlux_signed_minimum (uL uR : ℝ) (h : uL ≠ uR) :
    godunovFlux c uL uR = (uR - uL).sign *
      sInf ((fun v => (uR - uL).sign * H v) ''
        Icc (min uL uR) (max uL uR)) := by
  rw [(godunovFlux_signed_minimum_attained c uL uR h).csInf_eq]
  rcases lt_or_gt_of_ne h with hu | hu
  · simp [Real.sign_of_pos (sub_pos.mpr hu)]
  · simp [Real.sign_of_neg (sub_neg.mpr hu)]

/-- Positive displacement partitions the cell into its upstream and current pieces. -/
lemma godunovExactSolution_split_nonneg (s : ConservationGridState) (j : ℤ)
    (ha : 0 ≤ c.speed) (hcfl : |c.speed| * c.dt ≤ c.dx) :
    (∀ x ∈ Ico (godunovInterface c (j - 1))
        (godunovInterface c (j - 1) + c.speed * c.dt),
      godunovExactSolution c s x c.dt = s.values (j - 1)) ∧
    (∀ x ∈ Ico (godunovInterface c (j - 1) + c.speed * c.dt)
        (godunovInterface c j),
      godunovExactSolution c s x c.dt = s.values j) := by
  rw [abs_of_nonneg ha] at hcfl
  have hd := mul_nonneg ha c.dt_pos.le
  constructor
  · intro x hx
    unfold godunovExactSolution
    apply godunovReconstruction_cell_value c s (j - 1)
    all_goals
      simp only [godunovInterface, Int.cast_sub, Int.cast_one] at *
      nlinarith [hx.1, hx.2]
  · intro x hx
    unfold godunovExactSolution
    apply godunovReconstruction_cell_value c s j
    all_goals
      simp only [godunovInterface, Int.cast_sub, Int.cast_one] at *
      nlinarith [hx.1, hx.2]

/-- Negative displacement partitions the cell into its current and upstream pieces. -/
lemma godunovExactSolution_split_neg (s : ConservationGridState) (j : ℤ)
    (ha : c.speed < 0) (hcfl : |c.speed| * c.dt ≤ c.dx) :
    (∀ x ∈ Ico (godunovInterface c (j - 1))
        (godunovInterface c j + c.speed * c.dt),
      godunovExactSolution c s x c.dt = s.values j) ∧
    (∀ x ∈ Ico (godunovInterface c j + c.speed * c.dt)
        (godunovInterface c j),
      godunovExactSolution c s x c.dt = s.values (j + 1)) := by
  rw [abs_of_neg ha] at hcfl
  have hd := mul_neg_of_neg_of_pos ha c.dt_pos
  constructor
  · intro x hx
    unfold godunovExactSolution
    apply godunovReconstruction_cell_value c s j
    all_goals
      simp only [godunovInterface, Int.cast_sub, Int.cast_one] at *
      nlinarith [hx.1, hx.2]
  · intro x hx
    unfold godunovExactSolution
    apply godunovReconstruction_cell_value c s (j + 1)
    all_goals
      simp only [godunovInterface, Int.cast_add, Int.cast_sub, Int.cast_one] at *
      nlinarith [hx.1, hx.2]

private lemma godunov_ae_const {f : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Ico a b, f x = k) :
    f =ᵐ[volume.restrict (uIoc a b)] (fun _ => k) := by
  rw [uIoc_of_le hab]
  apply (ae_restrict_iff' measurableSet_Ioc).2
  have hb : ∀ᵐ x : ℝ ∂volume, x ≠ b := by simp [ae_iff]
  filter_upwards [hb] with x hxb
  intro hx
  exact hf x ⟨hx.1.le, lt_of_le_of_ne hx.2 hxb⟩

private lemma godunov_integrable_const {f : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Ico a b, f x = k) : IntervalIntegrable f volume a b := by
  exact (intervalIntegrable_congr_ae (godunov_ae_const hab hf)).2 intervalIntegrable_const

private lemma godunov_integral_const {f : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Ico a b, f x = k) : (∫ x in a..b, f x) = (b - a) * k := by
  calc
    (∫ x in a..b, f x) = ∫ _ in a..b, k :=
      intervalIntegral.integral_congr_ae_restrict (godunov_ae_const hab hf)
    _ = (b - a) * k := by simp

lemma godunovExactSolution_split_integrable_nonneg (s : ConservationGridState)
    (j : ℤ) (ha : 0 ≤ c.speed) (hcfl : |c.speed| * c.dt ≤ c.dx) :
    IntervalIntegrable (fun x => godunovExactSolution c s x c.dt) volume
      (godunovInterface c (j - 1))
      (godunovInterface c (j - 1) + c.speed * c.dt) ∧
    IntervalIntegrable (fun x => godunovExactSolution c s x c.dt) volume
      (godunovInterface c (j - 1) + c.speed * c.dt)
      (godunovInterface c j) := by
  obtain ⟨hl, hr⟩ := godunovExactSolution_split_nonneg c s j ha hcfl
  have hab : godunovInterface c (j - 1) ≤
      godunovInterface c (j - 1) + c.speed * c.dt := by
    nlinarith [mul_nonneg ha c.dt_pos.le]
  have hbc : godunovInterface c (j - 1) + c.speed * c.dt ≤ godunovInterface c j := by
    rw [abs_of_nonneg ha] at hcfl
    simp only [godunovInterface, Int.cast_sub, Int.cast_one]
    nlinarith
  exact ⟨godunov_integrable_const hab hl, godunov_integrable_const hbc hr⟩

lemma godunovExactSolution_split_integrable_neg (s : ConservationGridState)
    (j : ℤ) (ha : c.speed < 0) (hcfl : |c.speed| * c.dt ≤ c.dx) :
    IntervalIntegrable (fun x => godunovExactSolution c s x c.dt) volume
      (godunovInterface c (j - 1))
      (godunovInterface c j + c.speed * c.dt) ∧
    IntervalIntegrable (fun x => godunovExactSolution c s x c.dt) volume
      (godunovInterface c j + c.speed * c.dt)
      (godunovInterface c j) := by
  obtain ⟨hl, hr⟩ := godunovExactSolution_split_neg c s j ha hcfl
  have hab : godunovInterface c (j - 1) ≤ godunovInterface c j + c.speed * c.dt := by
    rw [abs_of_neg ha] at hcfl
    simp only [godunovInterface, Int.cast_sub, Int.cast_one]
    nlinarith
  have hbc : godunovInterface c j + c.speed * c.dt ≤ godunovInterface c j := by
    nlinarith [mul_neg_of_neg_of_pos ha c.dt_pos]
  exact ⟨godunov_integrable_const hab hl, godunov_integrable_const hbc hr⟩

lemma godunovExactSolution_cell_integrable (s : ConservationGridState) (j : ℤ)
    (hcfl : |c.speed| * c.dt ≤ c.dx) :
    IntervalIntegrable (fun x => godunovExactSolution c s x c.dt) volume
      (godunovInterface c (j - 1)) (godunovInterface c j) := by
  by_cases ha : 0 ≤ c.speed
  · obtain ⟨hl, hr⟩ := godunovExactSolution_split_integrable_nonneg c s j ha hcfl
    exact hl.trans hr
  · obtain ⟨hl, hr⟩ := godunovExactSolution_split_integrable_neg c s j (lt_of_not_ge ha) hcfl
    exact hl.trans hr

lemma godunovExactSolution_integral_nonneg (s : ConservationGridState) (j : ℤ)
    (ha : 0 ≤ c.speed) (hcfl : |c.speed| * c.dt ≤ c.dx) :
    (∫ x in godunovInterface c (j - 1)..godunovInterface c j,
      godunovExactSolution c s x c.dt) =
      (c.speed * c.dt) * s.values (j - 1) +
        (c.dx - c.speed * c.dt) * s.values j := by
  obtain ⟨hl, hr⟩ := godunovExactSolution_split_nonneg c s j ha hcfl
  obtain ⟨hil, hir⟩ := godunovExactSolution_split_integrable_nonneg c s j ha hcfl
  have hab : godunovInterface c (j - 1) ≤
      godunovInterface c (j - 1) + c.speed * c.dt := by
    nlinarith [mul_nonneg ha c.dt_pos.le]
  have hbc : godunovInterface c (j - 1) + c.speed * c.dt ≤ godunovInterface c j := by
    rw [abs_of_nonneg ha] at hcfl
    simp only [godunovInterface, Int.cast_sub, Int.cast_one]
    nlinarith
  rw [← intervalIntegral.integral_add_adjacent_intervals hil hir,
    godunov_integral_const hab hl, godunov_integral_const hbc hr]
  simp only [godunovInterface, Int.cast_sub, Int.cast_one]
  ring

lemma godunovExactSolution_integral_neg (s : ConservationGridState) (j : ℤ)
    (ha : c.speed < 0) (hcfl : |c.speed| * c.dt ≤ c.dx) :
    (∫ x in godunovInterface c (j - 1)..godunovInterface c j,
      godunovExactSolution c s x c.dt) =
      (c.dx + c.speed * c.dt) * s.values j -
        (c.speed * c.dt) * s.values (j + 1) := by
  obtain ⟨hl, hr⟩ := godunovExactSolution_split_neg c s j ha hcfl
  obtain ⟨hil, hir⟩ := godunovExactSolution_split_integrable_neg c s j ha hcfl
  have hab : godunovInterface c (j - 1) ≤ godunovInterface c j + c.speed * c.dt := by
    rw [abs_of_neg ha] at hcfl
    simp only [godunovInterface, Int.cast_sub, Int.cast_one]
    nlinarith
  have hbc : godunovInterface c j + c.speed * c.dt ≤ godunovInterface c j := by
    nlinarith [mul_neg_of_neg_of_pos ha c.dt_pos]
  rw [← intervalIntegral.integral_add_adjacent_intervals hil hir,
    godunov_integral_const hab hl, godunov_integral_const hbc hr]
  simp only [godunovInterface, Int.cast_sub, Int.cast_one]
  ring

lemma godunov_cfl_weight (hcfl : |c.speed| * c.dt ≤ c.dx) :
    |c.speed| * c.dt / c.dx ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (mul_nonneg (abs_nonneg _) c.dt_pos.le) c.dx_pos.le
  · exact (div_le_iff₀ c.dx_pos).2 (by simpa using hcfl)

/-- Algebraic convex-combination identity; CFL is only needed for positivity. -/
lemma godunovStep_convex_nonneg (s : ConservationGridState) (j : ℤ)
    (ha : 0 ≤ c.speed) :
    (godunovStep c s).values j =
      (1 - |c.speed| * c.dt / c.dx) * s.values j +
        (|c.speed| * c.dt / c.dx) * s.values (j - 1) := by
  simp only [godunovStep, godunovFlux, if_pos ha, c.affine_flux, abs_of_nonneg ha]
  ring

lemma godunovStep_convex_neg (s : ConservationGridState) (j : ℤ)
    (ha : c.speed < 0) :
    (godunovStep c s).values j =
      (1 - |c.speed| * c.dt / c.dx) * s.values j +
        (|c.speed| * c.dt / c.dx) * s.values (j + 1) := by
  simp only [godunovStep, godunovFlux, if_neg (not_le.mpr ha), c.affine_flux, abs_of_neg ha]
  ring

/-- Order preservation for arbitrary grid data under the explicit CFL bound. -/
theorem godunovStep_monotone (hcfl : |c.speed| * c.dt ≤ c.dx)
    (s v : ConservationGridState) (hsv : ∀ k, s.values k ≤ v.values k) (j : ℤ) :
    (godunovStep c s).values j ≤ (godunovStep c v).values j := by
  obtain ⟨hθ, hθ1⟩ := godunov_cfl_weight c hcfl
  by_cases ha : 0 ≤ c.speed
  · rw [godunovStep_convex_nonneg c s j ha, godunovStep_convex_nonneg c v j ha]
    exact add_le_add (mul_le_mul_of_nonneg_left (hsv j) (sub_nonneg.mpr hθ1))
      (mul_le_mul_of_nonneg_left (hsv (j - 1)) hθ)
  · rw [godunovStep_convex_neg c s j (lt_of_not_ge ha),
      godunovStep_convex_neg c v j (lt_of_not_ge ha)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hsv j) (sub_nonneg.mpr hθ1))
      (mul_le_mul_of_nonneg_left (hsv (j + 1)) hθ)

/-- Main identification: exact characteristic evolution and cell averaging
produce precisely the conservative Godunov update from the same grid state. -/
theorem godunovCellAverage_exact_eq_step (s : ConservationGridState)
    (hcfl : |c.speed| * c.dt ≤ c.dx) (j : ℤ) :
    (godunovCellAverage c (godunovExactSolution c s)).values j =
      (godunovStep c s).values j := by
  change c.dx⁻¹ * (∫ x in godunovInterface c (j - 1)..godunovInterface c j,
    godunovExactSolution c s x c.dt) = _
  by_cases ha : 0 ≤ c.speed
  · rw [godunovExactSolution_integral_nonneg c s j ha hcfl,
      godunovStep_convex_nonneg c s j ha, abs_of_nonneg ha]
    field_simp [ne_of_gt c.dx_pos]
    ring
  · rw [godunovExactSolution_integral_neg c s j (lt_of_not_ge ha) hcfl,
      godunovStep_convex_neg c s j (lt_of_not_ge ha), abs_of_neg (lt_of_not_ge ha)]
    field_simp [ne_of_gt c.dx_pos]
    ring

theorem godunovStep_cellAverageUpdate (s : ConservationGridState)
    (hcfl : |c.speed| * c.dt ≤ c.dx) :
    GodunovCellAverageUpdate c s (godunovStep c s) := by
  exact ⟨fun j => godunovExactSolution_cell_integrable c s j hcfl,
    fun j => (godunovCellAverage_exact_eq_step c s hcfl j).symm⟩

end OsherSethian1988
