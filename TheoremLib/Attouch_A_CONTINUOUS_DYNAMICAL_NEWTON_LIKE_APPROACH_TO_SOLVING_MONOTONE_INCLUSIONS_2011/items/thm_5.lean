import Mathlib.Tactic
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.prop_2
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.cor_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.cor_2
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_def_1

open scoped InnerProductSpace

namespace AttouchSvaiter2011

open Filter Topology MeasureTheory
open ERealFunction

/-- A subgradient of a proper function can only occur at a finite upper value. -/
private theorem subgradient_value_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hf : ERealFunction.IsProper f)
    {x u : H} (hu : u ∈ subdifferential f x) : f x ≠ ⊤ := by
  obtain ⟨w, hw⟩ := hf.2
  have hwtop : f w < ⊤ := (ERealFunction.mem_dom_iff f w).mp hw
  intro hxtop
  have hs : f x + (inner ℝ u (w - x) : EReal) ≤ f w := by
    simpa [real_inner_comm, add_comm] using hu w
  rw [hxtop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hs
  exact (not_le_of_gt hwtop) hs

/-- Subgradient membership forces effective-domain membership of the base point. -/
private theorem subgradient_mem_dom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hf : ERealFunction.IsProper f)
    {x u : H} (hu : u ∈ subdifferential f x) : x ∈ ERealFunction.dom f := by
  rw [ERealFunction.mem_dom_iff]
  exact lt_of_le_of_ne le_top (subgradient_value_ne_top hf hu)

private theorem convexSubdifferential_isMonotone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (hf : ERealFunction.IsProper f) :
    SetValuedOperator.IsMonotone (subdifferential f) := by
  intro x y u hu v hv
  have hxtop : f x ≠ ⊤ := subgradient_value_ne_top hf hu
  have hytop : f y ≠ ⊤ := subgradient_value_ne_top hf hv
  have hxbot : f x ≠ ⊥ := hf.1 x
  have hybot : f y ≠ ⊥ := hf.1 y
  have hux : f x + (inner ℝ u (y - x) : EReal) ≤ f y := by
    simpa [real_inner_comm, add_comm] using hu y
  have hvy : f y + (inner ℝ v (x - y) : EReal) ≤ f x := by
    simpa [real_inner_comm, add_comm] using hv x
  rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_toReal hxtop hxbot] at hux
  rw [← EReal.coe_toReal hxtop hxbot, ← EReal.coe_toReal hytop hybot] at hvy
  norm_cast at hux hvy
  have hident : inner ℝ (u - v) (x - y) =
      -(inner ℝ u (y - x) + inner ℝ v (x - y)) := by
    rw [inner_sub_left, inner_sub_right]
    conv_rhs => rw [inner_sub_right]
    rw [real_inner_comm x u, real_inner_comm y u]
    ring
  rw [hident]
  linarith

private theorem subgradient_toReal_sandwich
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (hf : ERealFunction.IsProper f) {a b u w : H}
    (hu : u ∈ subdifferential f a) (hw : w ∈ subdifferential f b) :
    inner ℝ u (b - a) ≤ (f b).toReal - (f a).toReal ∧
      (f b).toReal - (f a).toReal ≤ inner ℝ w (b - a) := by
  have hatop : f a ≠ ⊤ := subgradient_value_ne_top hf hu
  have hbtop : f b ≠ ⊤ := subgradient_value_ne_top hf hw
  have habot : f a ≠ ⊥ := hf.1 a
  have hbbot : f b ≠ ⊥ := hf.1 b
  have hub : f a + (inner ℝ u (b - a) : EReal) ≤ f b := by
    simpa [real_inner_comm, add_comm] using hu b
  have hwa : f b + (inner ℝ w (a - b) : EReal) ≤ f a := by
    simpa [real_inner_comm, add_comm] using hw a
  rw [← EReal.coe_toReal hbtop hbbot, ← EReal.coe_toReal hatop habot] at hub
  rw [← EReal.coe_toReal hatop habot, ← EReal.coe_toReal hbtop hbbot] at hwa
  norm_cast at hub hwa
  have hneg : a - b = -(b - a) := by abel
  rw [hneg, inner_neg_right] at hwa
  constructor <;> linarith

/-- A two-sided subgradient estimate gives the ordinary chain rule.  This is
the analytic form of the difference-quotient argument used in Theorem 4.1. -/
private theorem hasDerivAt_of_local_subgradient_sandwich
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : ℝ → ℝ} {x v : ℝ → H} {t : ℝ} {dx : H}
    (hxd : HasDerivAt x dx t) (hv : ContinuousAt v t)
    (hsand : ∀ᶠ s in 𝓝 t,
      inner ℝ (v t) (x s - x t) ≤ F s - F t ∧
        F s - F t ≤ inner ℝ (v s) (x s - x t)) :
    HasDerivAt F (inner ℝ dx (v t)) t := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  let L : ℝ → ℝ := fun s => inner ℝ (v t) ((s - t)⁻¹ • (x s - x t))
  let R : ℝ → ℝ := fun s => inner ℝ (v s) ((s - t)⁻¹ • (x s - x t))
  have hxlim : Tendsto (slope x t) (𝓝[≠] t) (𝓝 dx) :=
    hxd.tendsto_slope
  have hvlim : Tendsto v (𝓝[≠] t) (𝓝 (v t)) :=
    hv.tendsto.mono_left inf_le_left
  have hLlim : Tendsto L (𝓝[≠] t) (𝓝 (inner ℝ dx (v t))) := by
    have h := Filter.Tendsto.inner (𝕜 := ℝ) (E := H)
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => v t) (𝓝[≠] t) (𝓝 (v t))) hxlim
    simpa [L, slope, real_inner_comm] using h
  have hRlim : Tendsto R (𝓝[≠] t) (𝓝 (inner ℝ dx (v t))) := by
    have h : Tendsto (fun s => inner ℝ (v s) (slope x t s)) (𝓝[≠] t)
        (𝓝 (inner ℝ (v t) dx)) := Filter.Tendsto.inner (𝕜 := ℝ) (E := H) hvlim hxlim
    simpa [R, slope, real_inner_comm] using h
  have hminlim : Tendsto (fun s => min (L s) (R s)) (𝓝[≠] t) (𝓝 (inner ℝ dx (v t))) := by
    simpa using hLlim.min hRlim
  have hmaxlim : Tendsto (fun s => max (L s) (R s)) (𝓝[≠] t) (𝓝 (inner ℝ dx (v t))) := by
    simpa using hLlim.max hRlim
  have hbounds : ∀ᶠ s in 𝓝[≠] t,
      min (L s) (R s) ≤ slope F t s ∧ slope F t s ≤ max (L s) (R s) := by
    filter_upwards [hsand.filter_mono inf_le_left, self_mem_nhdsWithin] with s hs hst
    rcases hs with ⟨hsL, hsR⟩
    rcases lt_or_gt_of_ne hst with hstlt | htlt
    · have hneg : s - t < 0 := sub_neg.mpr hstlt
      have hRq : R s ≤ slope F t s := by
        dsimp [R, slope]
        simpa only [real_inner_smul_right] using
          (mul_le_mul_of_nonpos_left hsR (inv_nonpos.mpr hneg.le))
      have hqL : slope F t s ≤ L s := by
        dsimp [L, slope]
        simpa only [real_inner_smul_right] using
          (mul_le_mul_of_nonpos_left hsL (inv_nonpos.mpr hneg.le))
      exact ⟨le_trans (min_le_right _ _) hRq, le_trans hqL (le_max_left _ _)⟩
    · have hpos : 0 < s - t := sub_pos.mpr htlt
      have hLq : L s ≤ slope F t s := by
        dsimp [L, slope]
        simpa only [real_inner_smul_right] using
          (mul_le_mul_of_nonneg_left hsL (inv_nonneg.mpr hpos.le))
      have hqR : slope F t s ≤ R s := by
        dsimp [R, slope]
        simpa only [real_inner_smul_right] using
          (mul_le_mul_of_nonneg_left hsR (inv_nonneg.mpr hpos.le))
      exact ⟨le_trans (min_le_left _ _) hLq, le_trans hqR (le_max_right _ _)⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hminlim hmaxlim
  · filter_upwards [hbounds] with s hs
    exact hs.1
  · filter_upwards [hbounds] with s hs
    exact hs.2

private theorem ac_real_inner_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : ℝ → H} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun u => inner ℝ (f u) (g u)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  unfold AbsolutelyContinuousOnInterval at hf hg ⊢
  apply squeeze_zero' ?_ ?_ (by simpa using (hg.const_mul C).add (hf.const_mul D))
  · exact Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  · rw [Filter.eventually_inf_principal]
    filter_upwards with E hE
    simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_setOf_eq] at hE
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hleft := hE.left i hi
    have hright := hleft
    rw [Real.dist_eq]
    calc
      |inner ℝ (f (E.2 i).1) (g (E.2 i).1) - inner ℝ (f (E.2 i).2) (g (E.2 i).2)| =
          |inner ℝ (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2) +
              inner ℝ (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)| := by
            congr 1
            rw [inner_sub_right, inner_sub_left]
            ring
      _ ≤ |inner ℝ (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2)| +
            |inner ℝ (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)| := abs_add_le _ _
      _ ≤ C * dist (g (E.2 i).1) (g (E.2 i).2) +
            D * dist (f (E.2 i).1) (f (E.2 i).2) := by
            gcongr
            · calc
                |inner ℝ (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2)| ≤
                    ‖f (E.2 i).1‖ * ‖g (E.2 i).1 - g (E.2 i).2‖ := abs_real_inner_le_norm _ _
                _ ≤ C * dist (g (E.2 i).1) (g (E.2 i).2) := by
                  rw [dist_eq_norm_sub]
                  exact mul_le_mul_of_nonneg_right (hC _ hleft.left) (norm_nonneg _)
            · calc
                |inner ℝ (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)| ≤
                    ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖g (E.2 i).2‖ := abs_real_inner_le_norm _ _
                _ ≤ D * dist (f (E.2 i).1) (f (E.2 i).2) := by
                  rw [dist_eq_norm_sub]
                  calc
                    ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖g (E.2 i).2‖ ≤
                        ‖f (E.2 i).1 - f (E.2 i).2‖ * D :=
                      mul_le_mul_of_nonneg_left (hD _ hright.right) (norm_nonneg _)
                    _ = D * ‖f (E.2 i).1 - f (E.2 i).2‖ := mul_comm _ _

/- Coercing a nonempty, bounded-below real range into `EReal` preserves its
infimum.  This is the order bridge needed when the Lyapunov comparison is
converted from finite energy values to the extended-real statement. -/
private theorem ereal_sInf_coe_range_eq {H : Type*} [Nonempty H] (g : H → ℝ)
    (hBdd : BddBelow (Set.range g)) :
    sInf (Set.range fun z => (g z : EReal)) = ((sInf (Set.range g) : ℝ) : EReal) := by
  have hBdd₁ : BddBelow (WithTop.some '' Set.range g) :=
    Monotone.map_bddBelow (fun _ _ h => WithTop.coe_le_coe.2 h) hBdd
  change sInf (Set.range (fun z => WithBot.some (WithTop.some (g z)))) =
    WithBot.some (WithTop.some (sInf (Set.range g)))
  rw [Set.range_comp' (fun z : WithTop ℝ => WithBot.some z)
    (fun z => WithTop.some (g z))]
  rw [Set.range_comp' (fun z : ℝ => WithTop.some z) g]
  symm
  rw [WithTop.coe_sInf' (Set.range_nonempty g) hBdd, WithBot.coe_sInf' hBdd₁]

/- If the real range is unbounded below, its `EReal` coercion has infimum
`⊥`.  The theorem deliberately isolates the non-finite limit case. -/
private theorem ereal_sInf_coe_range_eq_bot_of_not_bddBelow {H : Type*} [Nonempty H]
    (g : H → ℝ) (hUnbdd : ¬ BddBelow (Set.range g)) :
    sInf (Set.range fun z => (g z : EReal)) = ⊥ := by
  apply eq_bot_iff.mpr
  rw [sInf_le_iff]
  intro b hb
  by_cases hbot : b = ⊥
  · exact hbot.le
  obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp hbot
  by_cases htop : a = ⊤
  · obtain ⟨z⟩ := ‹Nonempty H›
    have hz := hb (show (g z : EReal) ∈ Set.range fun z => (g z : EReal) from ⟨z, rfl⟩)
    have hnot : ¬ (⊤ : EReal) ≤ (g z : EReal) := by simp
    exact (hnot (by simpa only [htop] using hz)).elim
  obtain ⟨R, rfl⟩ := WithTop.ne_top_iff_exists.mp htop
  exfalso
  apply hUnbdd
  refine ⟨R, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact EReal.coe_le_coe_iff.mp
    (hb (show (g z : EReal) ∈ Set.range fun z => (g z : EReal) from ⟨z, rfl⟩))

/- A comparison estimate against every finite competitor identifies the
finite lower limit.  The time parameter is real because it is used for the
continuous trajectory in Theorem 4.1. -/
private theorem comparison_tendsto_csInf_real_time {H : Type*} [Nonempty H]
    (g : H → ℝ) (u : ℝ → H) (hBdd : BddBelow (Set.range g))
    (hcomp : ∀ z : H, ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop, g (u t) - g z ≤ η) :
    Tendsto (fun t => g (u t)) atTop (𝓝 (sInf (Set.range g))) := by
  let m : ℝ := sInf (Set.range g)
  have hmle : ∀ z : H, m ≤ g z := fun z => csInf_le hBdd ⟨z, rfl⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨w, hw, hwlt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty g)
    (show sInf (Set.range g) < m + η / 2 by dsimp [m]; linarith)
  rcases hw with ⟨z, rfl⟩
  have hgap : g z - m < η / 2 := by
    dsimp [m] at hwlt ⊢
    linarith
  obtain ⟨T, hT⟩ := (eventually_atTop.1 (hcomp z (η / 2) (by linarith)))
  refine ⟨T, fun t ht => ?_⟩
  have hupper : g (u t) - m < η := by
    calc
      g (u t) - m = (g (u t) - g z) + (g z - m) := by ring
      _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt (hT t ht) hgap
      _ = η := by ring
  have hlower : 0 ≤ g (u t) - m := sub_nonneg.mpr (hmle (u t))
  rw [Real.dist_eq, abs_of_nonneg hlower]
  exact hupper

private theorem comparison_tendsto_ereal_bot_real_time {H : Type*} [Nonempty H]
    (g : H → ℝ) (u : ℝ → H) (hUnbdd : ¬ BddBelow (Set.range g))
    (hcomp : ∀ z : H, ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop, g (u t) - g z ≤ η) :
    Tendsto (fun t => (g (u t) : EReal)) atTop (𝓝 ⊥) := by
  apply EReal.tendsto_coe_atBot.comp
  rw [Filter.tendsto_atBot]
  intro R
  by_contra! hR
  apply hUnbdd
  refine ⟨R - 1, ?_⟩
  rintro _ ⟨z, rfl⟩
  by_contra! hz
  obtain ⟨T, hT⟩ := (eventually_atTop.1 (hcomp z 1 (by norm_num)))
  obtain ⟨t, htR, htT⟩ := (hR.and_eventually (eventually_ge_atTop T)).exists
  have h := hT t htT
  linarith

/-- Theorem 4.1: energy dissipation for a subdifferential trajectory. -/
theorem subdifferential_flow_energy_dissipation :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (f : H → EReal) (_hf : ERealFunction.IsProper f) (x v : ℝ → H) (lambda : ℝ → ℝ) (x0 v0 : H),
      ConvexOn ℝ Set.univ (fun y => (f y).toReal) → LowerSemicontinuous f →
      Continuous lambda →
      (∀ t, 0 ≤ t → 0 < lambda t) →
      (∀ b, 0 < b →
        AbsolutelyContinuousOnInterval x 0 b ∧ AbsolutelyContinuousOnInterval v 0 b) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval lambda 0 b) →
      IsStrongGlobalSolution (subdifferential f) lambda x v x0 v0 →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) →
      (∀ s t, 0 ≤ s → s ≤ t → f (x t) ≤ f (x s)) ∧
      (∀ b, 0 < b → ∃ L, ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b → |(f (x t)).toReal - (f (x s)).toReal| ≤ L * |t - s|) ∧
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt (fun s => (f (x s)).toReal) (⟪deriv x t, v t⟫_ℝ) t ∧
        ⟪deriv x t, v t⟫_ℝ = -lambda t * ‖deriv x t‖ ^ 2 -
          ⟪deriv x t, deriv v t⟫_ℝ ∧
        ⟪deriv x t, v t⟫_ℝ ≤ -lambda t * ‖deriv x t‖ ^ 2) ∧
      ((∀ s t, 0 ≤ s → s ≤ t → lambda t ≤ lambda s) →
        Tendsto (fun t => f (x t)) atTop
          (𝓝 (sInf (f '' ERealFunction.dom f))) ∧
        ((∃ m : ℝ, ∀ y, (m : EReal) ≤ f y) →
          MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (Set.Ici 0)) ∧ Tendsto v atTop (𝓝 0))) := by
  intro H _ _ _ f hf x v lambda x0 v0 hconv hlsc hlambda_cont hlambda_pos hac hLambdaAC hsol hderiv
  have hT : SetValuedOperator.IsMonotone (subdifferential f) :=
    convexSubdifferential_isMonotone f hf
  have hcor := velocity_norm_and_lipschitz_bounds
    (subdifferential f) x v lambda x0 v0 hT hlambda_cont hlambda_pos hac hsol hderiv
  have henergy := strong_solution_energy_inequalities
    (subdifferential f) x v lambda x0 v0 hT hsol hlambda_pos
  rcases hsol with ⟨hxcont, hvcont, htrajAC, hmem, hode, hxzero, hvzero⟩
  have hsandwich : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      inner ℝ (v s) (x t - x s) ≤ (f (x t)).toReal - (f (x s)).toReal ∧
        (f (x t)).toReal - (f (x s)).toReal ≤ inner ℝ (v t) (x t - x s) := by
    intro s t hs ht
    exact subgradient_toReal_sandwich f hf (hmem s hs) (hmem t ht)
  have hAEenergy : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      inner ℝ (deriv x t) (v t) = -lambda t * ‖deriv x t‖ ^ 2 -
          inner ℝ (deriv x t) (deriv v t) ∧
        inner ℝ (deriv x t) (v t) ≤ -lambda t * ‖deriv x t‖ ^ 2 := by
    filter_upwards [henergy] with t ht ht0
    exact ⟨by linarith [(ht ht0).2.1], (ht ht0).2.2.1⟩
  have hne0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp [MeasureTheory.NoAtoms.measure_singleton (μ := MeasureTheory.volume) (0 : ℝ)]
  have hAEchain : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      HasDerivAt (fun s => (f (x s)).toReal) (inner ℝ (deriv x t) (v t)) t := by
    filter_upwards [hderiv, hne0] with t htder htne ht0
    have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne)
    apply hasDerivAt_of_local_subgradient_sandwich (htder ht0).1 hvcont.continuousAt
    refine Metric.eventually_nhds_iff.2 ⟨t / 2, half_pos htpos, ?_⟩
    intro s hs
    have habs : |s - t| < t / 2 := by
      simpa [Real.dist_eq] using hs
    have hs0 : 0 ≤ s := by
      have := (abs_lt.mp habs).1
      nlinarith
    rcases le_total s t with hst | hts
    · rcases hsandwich s t hs0 ht0 with ⟨hL, hR⟩
      constructor
      · rw [show x s - x t = -(x t - x s) by abel, inner_neg_right]
        linarith
      · rw [show x s - x t = -(x t - x s) by abel, inner_neg_right]
        linarith
    · exact hsandwich t s ht0 hs0
  have hAEderiv : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      HasDerivAt (fun s => (f (x s)).toReal) (inner ℝ (deriv x t) (v t)) t ∧
        inner ℝ (deriv x t) (v t) = -lambda t * ‖deriv x t‖ ^ 2 -
          inner ℝ (deriv x t) (deriv v t) ∧
        inner ℝ (deriv x t) (v t) ≤ -lambda t * ‖deriv x t‖ ^ 2 := by
    filter_upwards [hAEchain, hAEenergy] with t hchain henergy ht0
    exact ⟨hchain ht0, (henergy ht0).1, (henergy ht0).2⟩
  let F : ℝ → ℝ := fun t => (f (x t)).toReal
  have hFlipschitz : ∀ b, 0 < b → ∃ L, 0 ≤ L ∧ ∀ s t, s ∈ Set.Icc 0 b →
      t ∈ Set.Icc 0 b → |F t - F s| ≤ L * |t - s| := by
    intro b hb
    have hdenpos : 0 < sInf (lambda '' Set.Icc 0 b) := by
      obtain ⟨z, hz, hmin, _⟩ :=
        isCompact_Icc.exists_sInf_image_eq_and_le (Set.nonempty_Icc.mpr hb.le)
          hlambda_cont.continuousOn
      rw [hmin]
      exact hlambda_pos z hz.1
    refine ⟨‖v0‖ * (‖v0‖ / sInf (lambda '' Set.Icc 0 b)),
      mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hdenpos.le), ?_⟩
    intro s t hs ht
    have hord : ∀ a c, a ≤ c → a ∈ Set.Icc 0 b → c ∈ Set.Icc 0 b →
        |F c - F a| ≤ (‖v0‖ * (‖v0‖ / sInf (lambda '' Set.Icc 0 b))) * |c - a| := by
      intro a c hac ha hc
      have ha0 : 0 ≤ a := ha.1
      have hc0 : 0 ≤ c := hc.1
      have hsand := hsandwich a c ha0 hc0
      have hvts : ‖v c‖ ≤ ‖v0‖ := by simpa [hvzero] using hcor.1 0 c (by norm_num) hc0
      have hvss : ‖v a‖ ≤ ‖v0‖ := by simpa [hvzero] using hcor.1 0 a (by norm_num) ha0
      have hupper : F c - F a ≤ ‖v0‖ * ‖x c - x a‖ := by
        calc
          F c - F a ≤ inner ℝ (v c) (x c - x a) := hsand.2
          _ ≤ ‖v c‖ * ‖x c - x a‖ := real_inner_le_norm _ _
          _ ≤ ‖v0‖ * ‖x c - x a‖ :=
            mul_le_mul_of_nonneg_right hvts (norm_nonneg _)
      have hlower : -(‖v0‖ * ‖x c - x a‖) ≤ F c - F a := by
        have h : -(F c - F a) ≤ ‖v0‖ * ‖x c - x a‖ := by
          calc
            -(F c - F a) ≤ -inner ℝ (v a) (x c - x a) := by linarith [hsand.1]
            _ = inner ℝ (v a) (x a - x c) := by
              rw [show x a - x c = -(x c - x a) by abel, inner_neg_right]
            _ ≤ ‖v a‖ * ‖x a - x c‖ := real_inner_le_norm _ _
            _ = ‖v a‖ * ‖x c - x a‖ := by rw [norm_sub_rev]
            _ ≤ ‖v0‖ * ‖x c - x a‖ :=
              mul_le_mul_of_nonneg_right hvss (norm_nonneg _)
        linarith
      have hbase : |F c - F a| ≤ ‖v0‖ * ‖x c - x a‖ :=
        abs_le.mpr ⟨hlower, hupper⟩
      have hx := hcor.2.2.1 b hb a c ha hc
      calc
        |F c - F a| ≤ ‖v0‖ * ‖x c - x a‖ := hbase
        _ ≤ ‖v0‖ * ((‖v0‖ / sInf (lambda '' Set.Icc 0 b)) * |c - a|) :=
          mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ = (‖v0‖ * (‖v0‖ / sInf (lambda '' Set.Icc 0 b))) * |c - a| := by ring
    rcases le_total s t with hst | hts
    · exact hord s t hst hs ht
    · have hts' := hord t s hts ht hs
      simpa only [abs_sub_comm] using hts'
  have hFAC : ∀ b, 0 < b → AbsolutelyContinuousOnInterval F 0 b := by
    intro b hb
    obtain ⟨L, hLnon, hL⟩ := hFlipschitz b hb
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [Set.uIcc_of_le (le_of_lt hb)]
    apply LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L)
    intro s hs t ht
    simpa [Real.dist_eq, abs_sub_comm, Real.coe_toNNReal _ hLnon] using hL s t hs ht
  have hFmono : ∀ s t, 0 ≤ s → s ≤ t → F t ≤ F s := by
    intro s t hs hst
    rcases hst.eq_or_lt with rfl | hlt
    · rfl
    have htpos : 0 < t + 1 := by linarith
    have hFst : AbsolutelyContinuousOnInterval F s t :=
      (hFAC (t + 1) htpos).mono (by
        rw [Set.uIcc_of_le hst, Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc hs (by linarith))
    have hderiv : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.Icc s t → deriv F u ≤ 0 := by
      filter_upwards [hAEderiv] with u hu hus
      have hder := hu (le_trans hs hus.1)
      rw [hder.1.deriv]
      calc
        inner ℝ (deriv x u) (v u) ≤ -lambda u * ‖deriv x u‖ ^ 2 := hder.2.2
        _ ≤ 0 := by
          have hprod := mul_nonneg
            (le_of_lt (hlambda_pos u (le_trans hs hus.1))) (sq_nonneg ‖deriv x u‖)
          nlinarith
    have hderiv' : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Icc s t)), deriv F u ≤ 0 := by
      filter_upwards [MeasureTheory.ae_restrict_of_ae hderiv,
        MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu hus
      exact hu hus
    have hint : ∫ u in s..t, deriv F u ≤ ∫ _u in s..t, (0 : ℝ) :=
      intervalIntegral.integral_mono_ae_restrict hst hFst.intervalIntegrable_deriv
        intervalIntegrable_const hderiv'
    rw [hFst.integral_deriv_eq_sub, intervalIntegral.integral_const] at hint
    have hzero : F t - F s ≤ 0 := by simpa using hint
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hs hst
    have hreal := hFmono s t hs hst
    have hsttop : f (x t) ≠ ⊤ := subgradient_value_ne_top hf (hmem t (le_trans hs hst))
    have hsstop : f (x s) ≠ ⊤ := subgradient_value_ne_top hf (hmem s hs)
    rw [← EReal.coe_toReal hsttop (hf.1 _), ← EReal.coe_toReal hsstop (hf.1 _)]
    exact_mod_cast hreal
  · intro b hb
    rcases hFlipschitz b hb with ⟨L, _, hL⟩
    exact ⟨L, by simpa [F] using hL⟩
  · simpa [F] using hAEderiv
  · intro hlambdaAnti
    let phi : H → ℝ → ℝ := fun y t =>
      (f y).toReal - (F t + inner ℝ (y - x t) (v t)) +
        (lambda t / 2) * ‖y - x t‖ ^ 2
    have hphi_nonneg : ∀ y : H, y ∈ ERealFunction.dom f → ∀ t, 0 ≤ t → 0 ≤ phi y t := by
      intro y hy t ht
      have hsub := hmem t ht
      have hytop : f y ≠ ⊤ := ne_of_lt hy
      have hybot : f y ≠ ⊥ := hf.1 y
      have hxtop : f (x t) ≠ ⊤ := subgradient_value_ne_top hf hsub
      have hsuby : f (x t) + (inner ℝ (v t) (y - x t) : EReal) ≤ f y := by
        simpa [real_inner_comm, add_comm] using hsub y
      rw [← EReal.coe_toReal hytop hybot,
        ← EReal.coe_toReal hxtop (hf.1 _)] at hsuby
      norm_cast at hsuby
      have hlin : 0 ≤ (f y).toReal - (F t + inner ℝ (y - x t) (v t)) := by
        dsimp [F]
        rw [real_inner_comm]
        linarith
      have hquad : 0 ≤ (lambda t / 2) * ‖y - x t‖ ^ 2 :=
        mul_nonneg (div_nonneg (hlambda_pos t ht).le (by norm_num)) (sq_nonneg _)
      dsimp [phi]
      linarith
    have hlambda_deriv_nonpos : ∀ {t : ℝ}, 0 < t → DifferentiableAt ℝ lambda t →
        deriv lambda t ≤ 0 := by
      intro t ht hd
      apply le_of_tendsto hd.hasDerivAt.tendsto_slope
      refine (Metric.eventually_nhds_iff.2 ⟨t, ht, ?_⟩).filter_mono inf_le_left
      intro s hs
      rw [slope_fun_def_field]
      have hs0 : 0 ≤ s := by
        rw [Real.dist_eq] at hs
        nlinarith [abs_lt.mp hs]
      rcases le_total s t with hst | hts
      · exact div_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hlambdaAnti s t hs0 hst)) (sub_nonpos.mpr hst)
      · exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hlambdaAnti t s ht.le hts)) (sub_nonneg.mpr hts)
    have hphiAC : ∀ y : H, ∀ b, 0 < b → AbsolutelyContinuousOnInterval (phi y) 0 b := by
      intro y b hb
      have hyconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => y) 0 b :=
        (LipschitzWith.const y).lipschitzOnWith.absolutelyContinuousOnInterval
      have hymx : AbsolutelyContinuousOnInterval (fun t => y - x t) 0 b :=
        hyconst.sub (hac b hb).1
      have hinner : AbsolutelyContinuousOnInterval
          (fun t => inner ℝ (y - x t) (v t)) 0 b :=
        ac_real_inner_local hymx (hac b hb).2
      have hsq0 := ac_real_inner_local hymx hymx
      have hsq : AbsolutelyContinuousOnInterval (fun t => ‖y - x t‖ ^ 2) 0 b := by
        simpa [real_inner_self_eq_norm_sq] using hsq0
      have hquad : AbsolutelyContinuousOnInterval
          (fun t => (lambda t / 2) * ‖y - x t‖ ^ 2) 0 b := by
        convert ((hLambdaAC b hb).const_mul ((2 : ℝ)⁻¹)).mul hsq using 1
        ext t
        change lambda t / 2 * ‖y - x t‖ ^ 2 =
          (2⁻¹ * lambda t) * ‖y - x t‖ ^ 2
        rw [div_eq_mul_inv]
        ring
      have hmain : AbsolutelyContinuousOnInterval
          (fun t => F t + inner ℝ (y - x t) (v t)) 0 b :=
        (hFAC b hb).add hinner
      have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => (f y).toReal) 0 b :=
        (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
      convert (hconst.sub hmain).add hquad using 1
    have hphiDeriv : ∀ y : H, y ∈ ERealFunction.dom f → ∀ T, 0 < T →
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T),
          deriv (phi y) t ≤ (f y).toReal - F t := by
      intro y hy T hT
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
        MeasureTheory.ae_restrict_of_ae hAEderiv,
        MeasureTheory.ae_restrict_of_ae hderiv,
        MeasureTheory.ae_restrict_of_ae hode,
        MeasureTheory.ae_restrict_of_ae hne0,
        MeasureTheory.ae_restrict_of_ae (hLambdaAC T hT |>.ae_differentiableAt)] with
          t ht hF hdxv htode htne hdl
      have htui : t ∈ Set.uIcc 0 T := by
        simpa [Set.uIcc_of_le hT.le] using ht
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have hlamderiv : deriv lambda t ≤ 0 :=
        hlambda_deriv_nonpos htpos (hdl htui)
      rcases hF ht.1 with ⟨hF', _, _⟩
      rcases hdxv ht.1 with ⟨hxd, hvd⟩
      have hvm : HasDerivAt (fun s => y - x s) (-deriv x t) t :=
        by simpa using (hasDerivAt_const t y).sub hxd
      have hinter : HasDerivAt (fun s => inner ℝ (y - x s) (v s))
          (inner ℝ (-deriv x t) (v t) + inner ℝ (y - x t) (deriv v t)) t :=
        by simpa [add_comm] using hvm.inner ℝ hvd
      have hsq : HasDerivAt (fun s => ‖y - x s‖ ^ 2)
          (inner ℝ (-deriv x t) (y - x t) +
            inner ℝ (y - x t) (-deriv x t)) t := by
        simpa [real_inner_self_eq_norm_sq, add_comm] using hvm.inner ℝ hvm
      have hl : HasDerivAt (fun s => lambda s / 2) (deriv lambda t / 2) t :=
        (hdl htui).hasDerivAt.div_const 2
      have hquad := hl.mul hsq
      have hsum := hF'.add hinter
      have hphi' := ((hasDerivAt_const t (f y).toReal).sub hsum).add hquad
      have hderphi := hphi'.deriv
      have hderphi' : deriv (phi y) t =
          -inner ℝ (y - x t) (deriv v t) +
            lambda t * inner ℝ (x t - y) (deriv x t) +
            (deriv lambda t / 2) * ‖y - x t‖ ^ 2 := by
        change deriv (fun s => (f y).toReal -
          ((f (x s)).toReal + inner ℝ (y - x s) (v s)) +
          (lambda s / 2) * ‖y - x s‖ ^ 2) t = _ at hderphi ⊢
        rw [hderphi]
        simp only [inner_neg_left, inner_neg_right, inner_sub_left, inner_sub_right,
          real_inner_comm]
        ring
      have hode' := congrArg (fun z : H => inner ℝ (y - x t) z) (htode ht.1)
      change inner ℝ (y - x t)
        ((lambda t) • deriv x t + deriv v t + v t) =
        inner ℝ (y - x t) 0 at hode'
      simp only [inner_zero_right] at hode'
      rw [inner_add_right, inner_add_right, real_inner_smul_right] at hode'
      have hmain_eq : -inner ℝ (y - x t) (deriv v t) +
          lambda t * inner ℝ (x t - y) (deriv x t) = inner ℝ (y - x t) (v t) := by
        simp only [inner_sub_left] at hode' ⊢
        linarith [hode']
      have hsub := hmem t ht.1
      have hytop : f y ≠ ⊤ := ne_of_lt hy
      have hybot : f y ≠ ⊥ := hf.1 y
      have hxtop : f (x t) ≠ ⊤ := subgradient_value_ne_top hf hsub
      have hsuby : f (x t) + (inner ℝ (v t) (y - x t) : EReal) ≤ f y := by
        simpa [real_inner_comm, add_comm] using hsub y
      rw [← EReal.coe_toReal hytop hybot,
        ← EReal.coe_toReal hxtop (hf.1 _)] at hsuby
      norm_cast at hsuby
      have hsubgap : inner ℝ (y - x t) (v t) ≤ (f y).toReal - F t := by
        dsimp [F]
        rw [real_inner_comm] at hsuby
        linarith
      have hquad_nonpos : (deriv lambda t / 2) * ‖y - x t‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      rw [hderphi', hmain_eq]
      linarith
    have hcomparison : ∀ y : H, y ∈ ERealFunction.dom f → ∀ t, 0 < t →
        F t - (f y).toReal ≤ phi y 0 / t := by
      intro y hy t ht
      have hint : IntervalIntegrable (fun s => (f y).toReal - F s)
          MeasureTheory.volume 0 t := by
        exact (continuousOn_const.sub (hFAC t ht).continuousOn).intervalIntegrable
      have hdphi : IntervalIntegrable (deriv (phi y)) MeasureTheory.volume 0 t :=
        (hphiAC y t ht).intervalIntegrable_deriv
      have hpoint : (deriv (phi y)) ≤ᶠ[MeasureTheory.ae
          (MeasureTheory.volume.restrict (Set.Icc 0 t))] (fun s => (f y).toReal - F s) :=
        hphiDeriv y hy t ht
      have hderiv_le : (∫ s in 0..t, deriv (phi y) s) ≤
          ∫ s in 0..t, (f y).toReal - F s :=
        intervalIntegral.integral_mono_ae_restrict ht.le hdphi hint hpoint
      have hconstint : IntervalIntegrable (fun _ : ℝ => (f y).toReal - F t)
          MeasureTheory.volume 0 t := intervalIntegrable_const
      have hgap_le : (∫ s in 0..t, (f y).toReal - F s) ≤
          ∫ _s in 0..t, (f y).toReal - F t := by
        apply intervalIntegral.integral_mono_on ht.le hint hconstint
        intro s hs
        linarith [hFmono s t hs.1 hs.2]
      have hphi0 : 0 ≤ phi y t := hphi_nonneg y hy t ht.le
      have hchain : -phi y 0 ≤ t * ((f y).toReal - F t) := by
        calc
          -phi y 0 ≤ phi y t - phi y 0 := by linarith
          _ = ∫ s in 0..t, deriv (phi y) s := by
            rw [(hphiAC y t ht).integral_deriv_eq_sub]
          _ ≤ ∫ s in 0..t, (f y).toReal - F s := hderiv_le
          _ ≤ ∫ _s in 0..t, (f y).toReal - F t := hgap_le
          _ = t * ((f y).toReal - F t) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      apply (le_div_iff₀ ht).mpr
      nlinarith
    let D := {y : H // y ∈ ERealFunction.dom f}
    let yD : D := ⟨hf.2.choose, hf.2.choose_spec⟩
    let g : D → ℝ := fun y => (f y.1).toReal
    let u : ℝ → D := fun t => if ht : 0 ≤ t then ⟨x t, subgradient_mem_dom hf (hmem t ht)⟩ else yD
    letI : Nonempty D := ⟨yD⟩
    have hcoe : ∀ z : D, ((g z : ℝ) : EReal) = f z.1 := by
      intro z
      dsimp [g]
      exact EReal.coe_toReal (ne_of_lt z.2) (hf.1 z.1)
    have hrange : Set.range (fun z : D => ((g z : ℝ) : EReal)) =
        f '' ERealFunction.dom f := by
      ext q
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z.1, z.2, (hcoe z).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, hcoe ⟨z, hz⟩⟩
    have hcomp : ∀ z : D, ∀ η : ℝ, 0 < η →
        ∀ᶠ t in atTop, g (u t) - g z ≤ η := by
      intro z η hη
      let T := max 1 (phi z.1 0 / η)
      filter_upwards [eventually_ge_atTop T] with t ht
      have ht0 : 0 ≤ t := by dsimp [T] at ht; linarith [le_max_left 1 (phi z.1 0 / η)]
      have htpos : 0 < t := by dsimp [T] at ht; linarith [le_max_left 1 (phi z.1 0 / η)]
      have hT : phi z.1 0 / η ≤ t := by
        dsimp [T] at ht
        exact le_trans (le_max_right _ _) ht
      have hnum : phi z.1 0 ≤ η * t := by
        have := (div_le_iff₀ hη).mp hT
        nlinarith
      have hdiv : phi z.1 0 / t ≤ η := by
        apply (div_le_iff₀ htpos).mpr
        nlinarith
      rw [show u t = ⟨x t, subgradient_mem_dom hf (hmem t ht0)⟩ by simp [u, ht0]]
      change F t - (f z.1).toReal ≤ η
      exact (hcomparison z.1 z.2 t htpos).trans hdiv
    have heventual : (fun t => f (x t)) =ᶠ[atTop]
        fun t => ((g (u t) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [show u t = ⟨x t, subgradient_mem_dom hf (hmem t ht)⟩ by simp [u, ht]]
      exact (hcoe ⟨x t, subgradient_mem_dom hf (hmem t ht)⟩).symm
    constructor
    · by_cases hBdd : BddBelow (Set.range g)
      · have hlim := comparison_tendsto_csInf_real_time g u hBdd hcomp
        have hlim' : Tendsto (fun t => ((g (u t) : ℝ) : EReal)) atTop
            (𝓝 ((sInf (Set.range g) : ℝ) : EReal)) :=
          EReal.tendsto_coe.mpr hlim
        rw [← ereal_sInf_coe_range_eq g hBdd, hrange] at hlim'
        exact hlim'.congr' heventual.symm
      · have hlim := comparison_tendsto_ereal_bot_real_time g u hBdd hcomp
        rw [← ereal_sInf_coe_range_eq_bot_of_not_bddBelow g hBdd, hrange] at hlim
        exact hlim.congr' heventual.symm
    · intro hbelow
      rcases hbelow with ⟨m, hm⟩
      let q : ℝ → ℝ := fun t => lambda t * ‖deriv x t‖ ^ 2
      have hmF : ∀ t, 0 ≤ t → m ≤ F t := by
        intro t ht
        have hmt := hm (x t)
        have hxtop : f (x t) ≠ ⊤ := subgradient_value_ne_top hf (hmem t ht)
        rw [← EReal.coe_toReal hxtop (hf.1 _)] at hmt
        exact_mod_cast hmt
      have hlocal : ∀ R : ℝ, 0 ≤ R →
          IntervalIntegrable q MeasureTheory.volume 0 R ∧ ∫ s in 0..R, q s ≤ F 0 - m := by
        intro R hR
        by_cases hzero : R = 0
        · subst R
          simp
          linarith [hmF 0 le_rfl]
        · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hzero)
          let g : ℝ → ℝ := fun s => -deriv F s
          have hg : IntervalIntegrable g MeasureTheory.volume 0 R := by
            simpa [g] using (hFAC R hRpos).intervalIntegrable_deriv.neg
          have hdxrep : deriv x =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 R)]
              fun s => derivWithin x (Set.Ici s) s := by
            filter_upwards [ae_restrict_of_ae hderiv,
              ae_restrict_mem measurableSet_Ioc] with s hs hmems
            rcases hs hmems.1.le with ⟨hxd, _⟩
            symm
            exact hxd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s)
          have hmeas : AEStronglyMeasurable q (MeasureTheory.volume.restrict (Set.Ioc 0 R)) := by
            exact (hlambda_cont.aestronglyMeasurable.mul
              (((aestronglyMeasurable_derivWithin_Ici x _).congr hdxrep.symm).norm.pow 2))
          have hdom : (fun s : ℝ => ‖q s‖) ≤ᶠ[ae (MeasureTheory.volume.restrict (Set.uIoc 0 R))] g := by
            rw [Set.uIoc_of_le hR]
            filter_upwards [ae_restrict_of_ae hAEderiv,
              ae_restrict_mem measurableSet_Ioc] with s hs hmems
            have hder := hs hmems.1.le
            have hqnonneg : 0 ≤ q s := by
              dsimp [q]
              exact mul_nonneg (hlambda_pos s hmems.1.le).le (sq_nonneg _)
            rw [Real.norm_eq_abs, abs_of_nonneg hqnonneg]
            change q s ≤ -deriv F s
            rw [(hder.1).deriv]
            dsimp [q]
            linarith [hder.2.2]
          have hqint : IntervalIntegrable q MeasureTheory.volume 0 R :=
            hg.mono_fun' (by simpa only [Set.uIoc_of_le hR] using hmeas) hdom
          refine ⟨hqint, ?_⟩
          have hcompare : q ≤ᵐ[volume.restrict (Set.Icc 0 R)] g := by
            filter_upwards [ae_restrict_of_ae hAEderiv,
              ae_restrict_mem measurableSet_Icc] with s hs hmems
            have hder := hs hmems.1
            change q s ≤ -deriv F s
            rw [(hder.1).deriv]
            dsimp [q]
            linarith [hder.2.2]
          calc
            (∫ s in 0..R, q s) ≤ ∫ s in 0..R, g s :=
              intervalIntegral.integral_mono_ae_restrict hR hqint hg hcompare
            _ = -(∫ s in 0..R, deriv F s) := by
              rw [show g = fun s => -(1 : ℝ) * deriv F s by
                funext s
                dsimp [g]
                ring, intervalIntegral.integral_const_mul]
              ring
            _ = F 0 - F R := by
              rw [(hFAC R hRpos).integral_deriv_eq_sub]
              ring
            _ ≤ F 0 - m := by linarith [hmF R hR]
      have hq : MeasureTheory.IntegrableOn q (Set.Ici 0) := by
        apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (F 0 - m) 0
          (fun R => by
            by_cases hR : 0 ≤ R
            · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp (hlocal R hR).1
            · simpa only [id, Set.Ioc_eq_empty_of_le (le_of_not_ge hR)] using integrableOn_empty)
          tendsto_id
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        have h := (hlocal R hR).2
        simpa only [id] using (show (∫ s in 0..R, ‖q s‖) ≤ F 0 - m from by
          calc
            (∫ s in 0..R, ‖q s‖) = ∫ s in Set.Ioc 0 R, ‖q s‖ :=
              intervalIntegral.integral_of_le hR
            _ = ∫ s in Set.Ioc 0 R, q s := by
              apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
              intro s hs
              change |q s| = q s
              rw [abs_of_nonneg]
              dsimp [q]
              exact mul_nonneg (hlambda_pos s hs.1.le).le (sq_nonneg _)
            _ = ∫ s in 0..R, q s := (intervalIntegral.integral_of_le hR).symm
            _ ≤ F 0 - m := h)
      have hdvSq : MeasureTheory.IntegrableOn (fun t : ℝ => ‖deriv v t‖ ^ 2) (Set.Ici 0) := by
        have hdecay := velocity_energy_decay
          (subdifferential f) x v lambda x0 v0 hT hlambda_pos
          (fun b hb => (hac b hb).2)
          ⟨hxcont, hvcont, htrajAC, hmem, hode, hxzero, hvzero⟩ hderiv
        exact hdecay.2.2
      let L0 : ℝ := lambda 0
      have hL0 : 0 ≤ L0 := (hlambda_pos 0 le_rfl).le
      have hsum : MeasureTheory.IntegrableOn
          (fun t : ℝ => 2 * (L0 * q t + ‖deriv v t‖ ^ 2))
          (Set.Ici 0) := by
        exact ((hq.const_mul L0).add hdvSq).const_mul 2
      have hvSq : MeasureTheory.IntegrableOn (fun t : ℝ => ‖v t‖ ^ 2) (Set.Ici 0) := by
        apply hsum.mono' (hvcont.aestronglyMeasurable.norm.pow 2)
        filter_upwards [ae_restrict_mem measurableSet_Ici,
          ae_restrict_of_ae hode] with t ht htode
        have ht0 : 0 ≤ t := ht
        have hlt : lambda t ≤ L0 := by
          dsimp [L0]
          exact hlambdaAnti 0 t le_rfl ht0
        have hpos : 0 ≤ lambda t := (hlambda_pos t ht0).le
        have hqnonneg : 0 ≤ q t := by
          dsimp [q]
          exact mul_nonneg hpos (sq_nonneg _)
        have hdxbound : lambda t ^ 2 * ‖deriv x t‖ ^ 2 ≤ L0 * q t := by
          dsimp [q, L0] at *
          nlinarith [mul_nonneg hpos (sq_nonneg ‖deriv x t‖)]
        have hode' : v t = -((lambda t) • deriv x t + deriv v t) := by
          apply eq_neg_of_add_eq_zero_left
          rw [add_comm]
          exact htode ht0
        simp only [Pi.pow_apply, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (‖v t‖))]
        rw [hode', norm_neg]
        calc
          ‖(lambda t) • deriv x t + deriv v t‖ ^ 2 ≤
              2 * (‖(lambda t) • deriv x t‖ ^ 2 + ‖deriv v t‖ ^ 2) := by
                have htri := norm_add_le ((lambda t) • deriv x t) (deriv v t)
                calc
                  ‖(lambda t) • deriv x t + deriv v t‖ ^ 2 ≤
                      (‖(lambda t) • deriv x t‖ + ‖deriv v t‖) ^ 2 :=
                    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htri
                  _ ≤ 2 * (‖(lambda t) • deriv x t‖ ^ 2 + ‖deriv v t‖ ^ 2) := by
                    nlinarith [sq_nonneg (‖(lambda t) • deriv x t‖ - ‖deriv v t‖)]
          _ = 2 * (lambda t ^ 2 * ‖deriv x t‖ ^ 2 + ‖deriv v t‖ ^ 2) := by
                rw [norm_smul, Real.norm_of_nonneg hpos]
                ring
          _ ≤ 2 * (L0 * q t + ‖deriv v t‖ ^ 2) := by
                gcongr
      have hLv : MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (Set.Ici 0)) :=
        MeasureTheory.memLp_two_iff_integrable_sq_norm hvcont.aestronglyMeasurable |>.mpr hvSq
      have hsmall : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ‖v R‖ < ε := by
        intro ε hε
        let B : ℝ := ∫ t in Set.Ici 0, ‖v t‖ ^ 2
        let R : ℝ := max 0 (B / (ε ^ 2) + 1)
        have hepssq : 0 < ε ^ 2 := sq_pos_of_pos hε
        have hR0 : 0 ≤ R := le_max_left _ _
        have hRlarge : B / (ε ^ 2) + 1 ≤ R := le_max_right _ _
        refine ⟨R, hR0, ?_⟩
        by_contra hnot
        have heps : ε ≤ ‖v R‖ := le_of_not_gt hnot
        have hlower : ∀ t ∈ Set.Icc 0 R, ε ^ 2 ≤ ‖v t‖ ^ 2 := by
          intro t ht
          have hdec := hcor.1 t R ht.1 ht.2
          nlinarith [norm_nonneg (v t), norm_nonneg (v R)]
        have hqint : IntervalIntegrable (fun t : ℝ => ‖v t‖ ^ 2) MeasureTheory.volume 0 R :=
          (hvcont.norm.pow 2).intervalIntegrable 0 R
        have hle := intervalIntegral.integral_mono_on hR0 intervalIntegrable_const hqint hlower
        have hupper : (∫ t in 0..R, ‖v t‖ ^ 2) ≤ B := by
          rw [intervalIntegral.integral_of_le hR0]
          apply setIntegral_mono_set hvSq
          · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
            exact sq_nonneg _
          · filter_upwards with t ht
            exact ht.1.le
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
        have hdiv : (B / (ε ^ 2)) * ε ^ 2 = B :=
          div_mul_cancel₀ _ (ne_of_gt hepssq)
        have hmult := mul_le_mul_of_nonneg_right hRlarge hepssq.le
        linarith
      have hnorm_zero : Tendsto (fun t : ℝ => ‖v t‖) atTop (𝓝 0) := by
        apply Metric.tendsto_atTop.2
        intro ε hε
        rcases hsmall ε hε with ⟨R, hR0, hRε⟩
        refine ⟨R, fun t ht => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact lt_of_le_of_lt (hcor.1 R t hR0 ht) hRε
      exact ⟨hLv, (tendsto_zero_iff_norm_tendsto_zero).2 hnorm_zero⟩

end AttouchSvaiter2011
