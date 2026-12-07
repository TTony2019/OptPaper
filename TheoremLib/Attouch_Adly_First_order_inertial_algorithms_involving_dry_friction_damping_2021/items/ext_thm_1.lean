import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2
import Foundation.Hilbert.WeakConvergence

open ERealFunction

private lemma tendsto_inner_un_sub_xn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {xn un : ℕ → H} {x u y : H}
    (hx : Filter.Tendsto xn Filter.atTop (nhds x))
    (hu : Filter.Tendsto (fun n => toWeakSpace ℝ H (un n)) Filter.atTop
      (nhds (toWeakSpace ℝ H u))) :
    Filter.Tendsto (fun n => inner ℝ (un n) (y - xn n)) Filter.atTop
      (nhds (inner ℝ u (y - x))) := by
  have hzero : Filter.Tendsto (fun n => inner ℝ (un n) (x - xn n)) Filter.atTop
      (nhds 0) := by
    have hdelta : Filter.Tendsto (fun n => x - xn n) Filter.atTop (nhds (0 : H)) := by
      simpa [sub_self] using
        ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => x) Filter.atTop (nhds x)).sub hx)
    rcases isBounded_iff_forall_norm_le.mp (bounded_range_of_tendsto_weakly hu) with ⟨M, hM⟩
    have hM0 : 0 ≤ M := le_trans (norm_nonneg (un 0)) (hM _ (Set.mem_range_self _))
    have hnorm : Filter.Tendsto (fun n => ‖x - xn n‖) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using hdelta.norm
    have hprod : Filter.Tendsto (fun n => M * ‖x - xn n‖) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using hnorm.const_mul M
    have habs : Filter.Tendsto (fun n => |inner ℝ (un n) (x - xn n)|) Filter.atTop
        (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0)) hprod
      · exact fun _ => abs_nonneg _
      · intro n
        calc
          |inner ℝ (un n) (x - xn n)| ≤ ‖un n‖ * ‖x - xn n‖ := abs_real_inner_le_norm _ _
          _ ≤ M * ‖x - xn n‖ :=
            mul_le_mul_of_nonneg_right (hM _ (Set.mem_range_self _)) (norm_nonneg _)
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have hfixed := (weakConvergence_iff_forall_tendsto_inner_right un u).1 hu (y - x)
  have hdecomp : (fun n => inner ℝ (un n) (y - xn n)) =
      (fun n => inner ℝ (un n) (y - x) + inner ℝ (un n) (x - xn n)) := by
    funext n
    rw [show y - xn n = (y - x) + (x - xn n) by abel, inner_add_right]
  rw [hdecomp]
  simpa using hfixed.add hzero

private lemma finite_limit_value_of_subgradients {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F : H → EReal} {xn un : ℕ → H} {x u : H}
    (hproper : ERealFunction.IsProper F) (hlsc : LowerSemicontinuous F)
    (hx : Filter.Tendsto xn Filter.atTop (nhds x))
    (hu : Filter.Tendsto (fun n => toWeakSpace ℝ H (un n)) Filter.atTop
      (nhds (toWeakSpace ℝ H u)))
    (hmem : ∀ n, un n ∈ subdifferential F (xn n)) :
    F x ≠ ⊤ ∧ F x ≠ ⊥ := by
  rcases hproper with ⟨hnoBot, hz_dom⟩
  rcases hz_dom with ⟨z, hz_dom⟩
  have hz_top : F z ≠ ⊤ := ((ERealFunction.mem_dom_iff F z).1 hz_dom).ne
  have hz_bot : F z ≠ ⊥ := hnoBot z
  have hinner : Filter.Tendsto (fun n => inner ℝ (un n) (z - xn n)) Filter.atTop
      (nhds (inner ℝ u (z - x))) := tendsto_inner_un_sub_xn hx hu
  rcases isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hinner) with ⟨B, hB⟩
  have hupper : ∀ n, F (xn n) ≤ ((F z).toReal + B : ℝ) := by
    intro n
    have hn := hmem n
    rw [subdifferential, Set.mem_setOf_eq] at hn
    have hn_top : F (xn n) ≠ ⊤ := by
      intro htop
      have hz0 := hn z
      change (inner ℝ (z - xn n) (un n) : EReal) + (F (xn n) : EReal) ≤ F z at hz0
      rw [htop] at hz0
      have hle : (⊤ : EReal) ≤ F z := by simpa using hz0
      exact hz_top (top_unique hle)
    have hn_bot : F (xn n) ≠ ⊥ := hnoBot (xn n)
    have hsum : (inner ℝ (z - xn n) (un n) : EReal) + F (xn n) ≤ F z := by
      have hz0 := hn z
      change (inner ℝ (z - xn n) (un n) : EReal) + (F (xn n) : EReal) ≤ F z at hz0
      exact hz0
    have hsum_real := EReal.toReal_le_toReal hsum
      (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hn_bot⟩) hz_top
    rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hn_top hn_bot] at hsum_real
    simp only [EReal.toReal_coe] at hsum_real
    rw [real_inner_comm] at hsum_real
    have hinner_lower : -B ≤ inner ℝ (un n) (z - xn n) :=
      neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using hB _ (Set.mem_range_self _))
    have hreal : (F (xn n)).toReal ≤ (F z).toReal + B := by linarith
    rw [← EReal.coe_toReal hn_top hn_bot, ← EReal.coe_toReal hz_top hz_bot]
    exact_mod_cast hreal
  have hx_upper : F x ≤ ((F z).toReal + B : ℝ) := by
    have hclosed : IsClosed (F ⁻¹' Set.Iic (((F z).toReal + B : ℝ) : EReal)) :=
      hlsc.isClosed_preimage _
    apply hclosed.mem_of_tendsto hx
    exact Filter.Eventually.of_forall hupper
  constructor
  · intro htop
    rw [htop] at hx_upper
    exact EReal.coe_ne_top _ (top_unique hx_upper)
  · exact hnoBot x

/-- Strong-weak closedness of the graph of a convex subdifferential. -/
theorem convexSubdifferential_strong_weak_closed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → EReal) (x u : H) (xn un : ℕ → H)
    (hproper : ERealFunction.IsProper F)
    (_hconvex : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous F)
    (hx : Filter.Tendsto xn Filter.atTop (nhds x))
    (hu : Filter.Tendsto (fun n => toWeakSpace ℝ H (un n)) Filter.atTop (nhds (toWeakSpace ℝ H u)))
    (hmem : ∀ n, un n ∈ subdifferential F (xn n)) :
    u ∈ subdifferential F x := by
  rw [subdifferential, Set.mem_setOf_eq]
  have hfinite := finite_limit_value_of_subgradients hproper hlsc hx hu hmem
  intro y
  by_cases hy_top : F y = ⊤
  · rw [hy_top]
    exact le_top
  · have hy_bot : F y ≠ ⊥ := hproper.1 y
    have hsupport := tendsto_inner_un_sub_xn (y := y) hx hu
    have hreal : (F x).toReal + inner ℝ u (y - x) ≤ (F y).toReal := by
      apply le_of_forall_pos_le_add
      intro eps heps
      have hx_coe : F x = ((F x).toReal : EReal) :=
        (EReal.coe_toReal hfinite.1 hfinite.2).symm
      have hbelow : (((F x).toReal - eps / 2 : ℝ) : EReal) < F x := by
        rw [hx_coe]
        exact_mod_cast (sub_lt_self (F x).toReal (by linarith))
      have hF_ev : ∀ᶠ n in Filter.atTop,
          (((F x).toReal - eps / 2 : ℝ) : EReal) ≤ F (xn n) := by
        have hnhds : F ⁻¹' Set.Ioi (((F x).toReal - eps / 2 : ℝ) : EReal) ∈ nhds x :=
          (hlsc.isOpen_preimage _).mem_nhds hbelow
        filter_upwards [hx hnhds] with n hn
        exact hn.le
      have hinner_ev : ∀ᶠ n in Filter.atTop,
          inner ℝ u (y - x) - eps / 2 ≤ inner ℝ (un n) (y - xn n) := by
        filter_upwards [hsupport (Metric.ball_mem_nhds _ (by linarith : eps / 2 > 0))] with n hn
        have hdist : |inner ℝ (un n) (y - xn n) - inner ℝ u (y - x)| < eps / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hn
        rw [abs_lt] at hdist
        linarith
      rcases (hF_ev.and hinner_ev).exists with ⟨n, hnF, hninner⟩
      have hn := hmem n
      rw [subdifferential, Set.mem_setOf_eq] at hn
      have hn_top : F (xn n) ≠ ⊤ := by
        rcases hproper with ⟨_, ⟨w, hw⟩⟩
        intro htop
        have hw0 := hn w
        change (inner ℝ (w - xn n) (un n) : EReal) + (F (xn n) : EReal) ≤ F w at hw0
        rw [htop] at hw0
        have hle : (⊤ : EReal) ≤ F w := by simpa using hw0
        exact ((ERealFunction.mem_dom_iff F w).1 hw).ne (top_unique hle)
      have hn_bot : F (xn n) ≠ ⊥ := hproper.1 (xn n)
      have hn_sub : (inner ℝ (y - xn n) (un n) : EReal) + F (xn n) ≤ F y := by
        have hy0 := hn y
        change (inner ℝ (y - xn n) (un n) : EReal) + (F (xn n) : EReal) ≤ F y at hy0
        exact hy0
      have hn_sub_real := EReal.toReal_le_toReal hn_sub
        (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hn_bot⟩) hy_top
      rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hn_top hn_bot] at hn_sub_real
      simp only [EReal.toReal_coe] at hn_sub_real
      rw [real_inner_comm] at hn_sub_real
      have hnF_real := EReal.toReal_le_toReal hnF (EReal.coe_ne_bot _) hn_top
      simp only [EReal.toReal_coe] at hnF_real
      linarith
    rw [← EReal.coe_toReal hfinite.1 hfinite.2, ← EReal.coe_toReal hy_top hy_bot]
    change (inner ℝ (y - x) u : EReal) + ((F x).toReal : EReal) ≤ ((F y).toReal : EReal)
    norm_cast
    simpa [real_inner_comm, add_comm] using hreal
