import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_3

open scoped InnerProductSpace

open ERealFunction

private theorem subgradient_zero_iff_conjugate_subgradient_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi : H → ℝ) (hmin : ∀ x, 0 ≤ phi x) (hzero : phi 0 = 0) (g : H) :
    g ∈ subdifferential (fun x => (phi x : EReal)) 0 ↔
      (0 : H) ∈ subdifferential (conjugate (fun x => (phi x : EReal))) g := by
  let dual := conjugate (fun x => (phi x : EReal))
  have hdual (z : H) : dual z = ⨆ x : H, (⟪x, z⟫_ℝ : EReal) - phi x :=
    conjugate_apply _ _
  have hterm (z x : H) : (⟪x, z⟫_ℝ : EReal) - phi x ≤ dual z := by
    rw [hdual]
    exact le_iSup (fun y : H => (⟪y, z⟫_ℝ : EReal) - phi y) x
  have hnonneg (z : H) : 0 ≤ dual z := by
    simpa only [inner_zero_left, hzero, EReal.coe_zero, sub_zero] using hterm z 0
  have hdual_zero : dual 0 = 0 := by
    refine le_antisymm ?_ (hnonneg 0)
    rw [hdual]
    apply iSup_le
    intro x
    rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff, inner_zero_right]
    exact sub_nonpos.mpr (hmin x)
  constructor
  · intro hg
    have hle : dual g ≤ 0 := by
      rw [hdual]
      apply iSup_le
      intro x
      have hx := hg x
      change (⟪x - 0, g⟫_ℝ : EReal) + (phi 0 : EReal) ≤ (phi x : EReal) at hx
      simp only [sub_zero, hzero, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff] at hx
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact sub_nonpos.mpr hx
    intro x
    change (⟪x - g, (0 : H)⟫_ℝ : EReal) + dual g ≤ dual x
    simpa only [inner_zero_right, EReal.coe_zero, zero_add] using hle.trans (hnonneg x)
  · intro hg
    have hle := hg 0
    change (⟪0 - g, (0 : H)⟫_ℝ : EReal) + dual g ≤ dual 0 at hle
    simp only [inner_zero_right, EReal.coe_zero, zero_add, hdual_zero] at hle
    intro x
    have hx := (hterm g x).trans hle
    rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hx
    change (⟪x - 0, g⟫_ℝ : EReal) + (phi 0 : EReal) ≤ (phi x : EReal)
    simp only [sub_zero, hzero, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff]
    exact sub_nonpos.mp hx

/-- Equivalent interior-ball, coercivity, and conjugate formulations of dry friction. -/
theorem dry_friction_formulations_equivalent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi : H → ℝ)
    (_hconvex : ConvexOn ℝ Set.univ phi) (_hlsc : LowerSemicontinuous phi)
    (hmin : ∀ xi, 0 ≤ phi xi) (hzero : phi 0 = 0) :
    let subgrad := subdifferential (fun x => (phi x : EReal)) (0 : H)
    ((0 : H) ∈ interior subgrad ↔ ∃ r > 0, Metric.ball (0 : H) r ⊆ subgrad) ∧
    ((0 : H) ∈ interior subgrad ↔ ∃ r > 0, ∀ xi, r * ‖xi‖ ≤ phi xi) ∧
    ((0 : H) ∈ interior subgrad ↔ ∃ r > 0, ∀ g, ‖g‖ ≤ r →
      (0 : H) ∈ subdifferential (conjugate (fun x => (phi x : EReal))) g) := by
  have ball_to_coercive :
      (∃ r > 0, (Metric.ball (0 : H) r : Set H) ⊆ subdifferential (fun x => (phi x : EReal)) 0) →
        ∃ s > 0, ∀ xi, s * ‖xi‖ ≤ phi xi := by
    rintro ⟨r, hr, hball⟩
    refine ⟨r / 2, half_pos hr, ?_⟩
    intro xi
    by_cases hxi : xi = 0
    · simp [hxi, hzero]
    · let s : ℝ := r / 2
      let g : H := (s / ‖xi‖) • xi
      have hs : 0 < s := half_pos hr
      have hxi_norm : ‖xi‖ ≠ 0 := norm_ne_zero_iff.mpr hxi
      have hxi_norm_pos : 0 < ‖xi‖ := norm_pos_iff.mpr hxi
      have hgnorm : ‖g‖ = s := by
        dsimp [g]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hxi_norm_pos)]
        field_simp
      have hgball : g ∈ Metric.ball (0 : H) r := by
        rw [Metric.mem_ball, dist_zero_right, hgnorm]
        dsimp [s]
        linarith
      have hg := hball hgball
      rw [subdifferential] at hg
      have hineq : (phi xi : EReal) ≥ (phi 0 : EReal) + (inner ℝ g (xi - 0) : EReal) := by
        simpa [real_inner_comm, add_comm] using hg xi
      have hinner : @inner ℝ H _ g xi = s * ‖xi‖ := by
        dsimp [g]
        rw [inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [starRingEnd_apply, star_trivial]
        field_simp
      norm_cast at hineq
      simpa [hzero, sub_zero, hinner] using hineq
  have coercive_to_ball :
      (∃ r > 0, ∀ xi, r * ‖xi‖ ≤ phi xi) →
        ∃ r > 0, (Metric.ball (0 : H) r : Set H) ⊆ subdifferential (fun x => (phi x : EReal)) 0 := by
    rintro ⟨r, hr, hcoercive⟩
    refine ⟨r, hr, ?_⟩
    intro g hg
    rw [subdifferential]
    intro y
    have hgr : ‖g‖ ≤ r := by
      rw [Metric.mem_ball, dist_zero_right] at hg
      exact le_of_lt hg
    have hreal : phi 0 + @inner ℝ H _ g (y - 0) ≤ phi y := by
      calc
        phi 0 + @inner ℝ H _ g (y - 0) = @inner ℝ H _ g y := by simp [hzero]
        _ ≤ ‖g‖ * ‖y‖ := real_inner_le_norm g y
        _ ≤ r * ‖y‖ := mul_le_mul_of_nonneg_right hgr (norm_nonneg y)
        _ ≤ phi y := hcoercive y
    have hreal_cast : (phi 0 : EReal) + (inner ℝ g (y - 0) : EReal) ≤ (phi y : EReal) := by
      exact_mod_cast hreal
    simpa [real_inner_comm, add_comm] using hreal_cast
  have coercive_to_conjugate :
      (∃ r > 0, ∀ xi, r * ‖xi‖ ≤ phi xi) →
        ∃ r > 0, ∀ g, ‖g‖ ≤ r →
          (0 : H) ∈ subdifferential (conjugate (fun x => (phi x : EReal))) g := by
    rintro ⟨r, hr, hcoercive⟩
    refine ⟨r, hr, ?_⟩
    intro g hg
    apply (subgradient_zero_iff_conjugate_subgradient_zero phi hmin hzero g).mp
    rw [subdifferential]
    intro y
    have hreal : phi 0 + @inner ℝ H _ g (y - 0) ≤ phi y := by
      calc
        phi 0 + @inner ℝ H _ g (y - 0) = @inner ℝ H _ g y := by simp [hzero]
        _ ≤ ‖g‖ * ‖y‖ := real_inner_le_norm g y
        _ ≤ r * ‖y‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg y)
        _ ≤ phi y := hcoercive y
    have hreal_cast : (phi 0 : EReal) + (inner ℝ g (y - 0) : EReal) ≤ (phi y : EReal) := by
      exact_mod_cast hreal
    simpa [real_inner_comm, add_comm] using hreal_cast
  have conjugate_to_ball :
      (∃ r > 0, ∀ g, ‖g‖ ≤ r →
        (0 : H) ∈ subdifferential (conjugate (fun x => (phi x : EReal))) g) →
        ∃ r > 0, (Metric.ball (0 : H) r : Set H) ⊆ subdifferential (fun x => (phi x : EReal)) 0 := by
    rintro ⟨r, hr, hconjugate⟩
    refine ⟨r, hr, ?_⟩
    intro g hg
    apply (subgradient_zero_iff_conjugate_subgradient_zero phi hmin hzero g).mpr
    apply hconjugate g
    rw [Metric.mem_ball, dist_zero_right] at hg
    exact le_of_lt hg
  have hinterior_ball :
      (0 : H) ∈ interior (subdifferential (fun x => (phi x : EReal)) 0) ↔
        ∃ r > 0, Metric.ball (0 : H) r ⊆ subdifferential (fun x => (phi x : EReal)) 0 := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  exact ⟨hinterior_ball,
    ⟨fun h => ball_to_coercive (hinterior_ball.mp h),
      fun h => hinterior_ball.mpr (coercive_to_ball h)⟩,
    ⟨fun h => coercive_to_conjugate (ball_to_coercive (hinterior_ball.mp h)),
      fun h => hinterior_ball.mpr (conjugate_to_ball h)⟩⟩
