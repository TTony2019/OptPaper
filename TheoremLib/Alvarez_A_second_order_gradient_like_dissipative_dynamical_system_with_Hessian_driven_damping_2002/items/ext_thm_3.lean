import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
-- NB: the second-order paper's own `ext_def_1` is deliberately not imported
-- here: both it and `Alvarez_Optimizing_..._2002.items.ext_def_1` (pulled in
-- transitively by `ext_thm_7` below) declare `Alvarez2002.argmin`/`argminOn`
-- in the shared `Alvarez2002` namespace, so importing both is a name clash.
-- The generic `sInf`-based `argmin`/`argminOn` of the Optimizing paper is
-- therefore what is in scope for this file; a file-local notation (below)
-- re-routes the unqualified `argmin`/`argminOn` of this file to the intended
-- ∀-form definitions, so the statements keep their original meaning.
import Foundation.Convex.Subdifferential
import Foundation.Hilbert.LipschitzCurve
import Foundation.Convex.WeakClosed
import Foundation.Hilbert.WeakTopology
import Foundation.Hilbert.WeakConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/- Inlined from `TheoremLib.Alvarez_Optimizing_properties_of_an_inertial_dynamical_system_with_geometric_damping_2002.items.ext_def_1`. -/
section
namespace Alvarez2002

/-- Points of `C` at which `f` attains its infimum over `C`. -/
def argminOn {X E : Type*} [ConditionallyCompleteLinearOrder E] (C : Set X) (f : X → E) : Set X :=
  {x | x ∈ C ∧ f x = sInf (f '' C)}

/-- The unrestricted set of minimizers. -/
def argmin {X E : Type*} [ConditionallyCompleteLinearOrder E] (f : X → E) : Set X :=
  argminOn Set.univ f

end Alvarez2002
end

/- Inlined from `TheoremLib.Alvarez_Optimizing_properties_of_an_inertial_dynamical_system_with_geometric_damping_2002.items.ext_def_2`. -/
section
/-! The convex subdifferential is supplied canonically by Foundation; recalled here for
paper-local use. -/
recall ERealFunction.subdifferential

open scoped InnerProductSpace

namespace Alvarez2002

open ERealFunction

/-- A subgradient of a proper function forces the base-point value to be finite.  This
recovers the "empty outside its domain" clause of the paper's local definition, which is
not bundled into the canonical subdifferential. -/
theorem mem_subdifferential_ne_top_of_proper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → EReal) (hproper : ERealFunction.IsProper f)
    {x p : E} (hp : p ∈ subdifferential f x) : f x ≠ ⊤ := by
  intro hx_top
  rcases hproper.2 with ⟨z, hz⟩
  have hz' : f z ≠ ⊤ := ne_of_lt ((ERealFunction.mem_dom_iff f z).mp hz)
  have h := hp z
  change (⟪z - x, p⟫_ℝ : EReal) + (f x : EReal) ≤ (f z : EReal) at h
  rw [hx_top] at h
  have htop_le : (⊤ : EReal) ≤ f z := by simpa using h
  exact hz' (le_antisymm le_top htop_le)

end Alvarez2002
end

/- Inlined from `TheoremLib.Alvarez_Optimizing_properties_of_an_inertial_dynamical_system_with_geometric_damping_2002.items.ext_thm_6`. -/
section
namespace Alvarez2002

open ERealFunction

/-- Values of a proper objective are finite along a positive-time subgradient flow. -/
theorem subgradient_flow_value_ne_top_ne_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal)
    (hproper : ERealFunction.IsProper f) (u : Set.Ici (0 : ℝ) → E)
    (uExt : ℝ → E) (hagree : ∀ t : Set.Ici (0 : ℝ), uExt t = u t)
    (hdom : ∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤)
    {t : ℝ} (ht : 0 < t) : f (uExt t) ≠ ⊤ ∧ f (uExt t) ≠ ⊥ := by
  have ht0 : t ∈ Set.Ici (0 : ℝ) := le_of_lt ht
  have htop : f (uExt t) ≠ ⊤ := by
    rw [hagree ⟨t, ht0⟩]
    exact hdom ⟨t, ht0⟩ ht
  exact ⟨htop, hproper.1 (uExt t)⟩

/-- The subgradient inclusion gives the real-valued distance support inequality. -/
theorem subgradient_flow_support_inequality {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → EReal) (hproper : ERealFunction.IsProper f)
    (_hconvex : Convex ℝ (ERealFunction.epigraph f)) (uExt : ℝ → E) {t : ℝ} {z : E}
    (ht : -deriv uExt t ∈ subdifferential f (uExt t))
    (hz_top : f z ≠ ⊤) (hx_top : f (uExt t) ≠ ⊤) :
    inner ℝ (deriv uExt t) (uExt t - z) ≤ (f z).toReal - (f (uExt t)).toReal := by
  have hz_bot : f z ≠ ⊥ := hproper.1 z
  have hx_bot : f (uExt t) ≠ ⊥ := hproper.1 (uExt t)
  have hs := ht z
  rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal hx_top hx_bot] at hs
  have hs_real :
      inner ℝ (z - uExt t) (-deriv uExt t) + (f (uExt t)).toReal ≤ (f z).toReal := by
    exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_add] using hs)
  have hsub : z - uExt t = -(uExt t - z) := by abel
  rw [hsub, inner_neg_left, inner_neg_right, real_inner_comm] at hs_real
  linarith

/-- On every positive-time tail, the flow inclusion yields the distance support
inequality almost everywhere.  This is the measurable input needed by the
interval argument for a subgradient flow. -/
theorem subgradient_flow_support_inequality_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal)
    (hproper : ERealFunction.IsProper f) (hconvex : Convex ℝ (ERealFunction.epigraph f))
    (uExt : ℝ → E) (hfinite : ∀ t, 0 < t → f (uExt t) ≠ ⊤)
    (hinc : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      0 ≤ t → -deriv uExt t ∈ subdifferential f (uExt t))
    {s : ℝ} (hs : 0 < s) {z : E} (hz : f z ≠ ⊤) :
    ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), s ≤ t →
      inner ℝ (deriv uExt t) (uExt t - z) ≤
        (f z).toReal - (f (uExt t)).toReal := by
  filter_upwards [hinc] with t ht hst
  have ht_pos : 0 < t := lt_of_lt_of_le hs hst
  exact subgradient_flow_support_inequality f hproper hconvex uExt (ht (le_of_lt ht_pos)) hz
    (hfinite t ht_pos)

/-- The local Lipschitz part of the flow package gives absolute continuity on
each compact interval bounded away from the initial time. -/
theorem subgradient_flow_absolutelyContinuousOnInterval {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (uExt : ℝ → E)
    (hLip : ∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K uExt (Set.Ici δ))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval uExt s t := by
  obtain ⟨K, hK⟩ := hLip s hs
  apply (hK.mono ?_).absolutelyContinuousOnInterval
  intro r hr
  change min s t ≤ r ∧ r ≤ max s t at hr
  rw [min_eq_left hst] at hr
  exact hr.1

/-- Squared distance to a fixed point is absolutely continuous on an interval
whenever the underlying curve is.  This elementary chain-rule fragment is
reused by the distance estimate in the subgradient-flow argument. -/
theorem subgradient_flow_sqdist_absolutelyContinuousOnInterval
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {uExt : ℝ → E} {z : E} {s t : ℝ}
    (hAC : AbsolutelyContinuousOnInterval uExt s t) :
    AbsolutelyContinuousOnInterval (fun r => ‖uExt r - z‖ ^ 2) s t := by
  have hconst : LipschitzOnWith (0 : NNReal) (fun _ : ℝ => z) Set.univ := by
    intro x hx y hy
    simp
  have hconstAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => z) s t :=
    (hconst.mono (by simp)).absolutelyContinuousOnInterval
  have hsub : AbsolutelyContinuousOnInterval (fun r => uExt r - z) s t := by
    simpa using hAC.sub hconstAC
  obtain ⟨C, hC⟩ := hsub.exists_bound
  have hCnonneg : 0 ≤ C :=
    le_trans (norm_nonneg _) (hC s (by simp))
  unfold AbsolutelyContinuousOnInterval at hsub ⊢
  apply squeeze_zero' ?_ ?_ (by simpa using (hsub.const_mul (2 * C)))
  · exact Filter.Eventually.of_forall fun _ =>
      Finset.sum_nonneg fun _ _ => dist_nonneg
  · rw [Filter.eventually_inf_principal]
    filter_upwards with P hP
    simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_setOf_eq] at hP
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hleft := hP.left i hi
    have hright := hleft
    calc
      dist (‖uExt (P.2 i).1 - z‖ ^ 2) (‖uExt (P.2 i).2 - z‖ ^ 2)
          = |‖uExt (P.2 i).1 - z‖ ^ 2 - ‖uExt (P.2 i).2 - z‖ ^ 2| := by
              rw [Real.dist_eq]
      _ ≤ (2 * C) * dist (uExt (P.2 i).1 - z) (uExt (P.2 i).2 - z) := by
          have hbound₁ := hC _ hleft.left
          have hbound₂ := hC _ hright.right
          rw [sq_sub_sq, abs_mul]
          rw [mul_comm]
          calc
            |‖uExt (P.2 i).1 - z‖ - ‖uExt (P.2 i).2 - z‖| *
                |‖uExt (P.2 i).1 - z‖ + ‖uExt (P.2 i).2 - z‖|
                ≤ ‖(uExt (P.2 i).1 - z) - (uExt (P.2 i).2 - z)‖ * (2 * C) := by
                  gcongr
                  · exact abs_norm_sub_norm_le _ _
                  · rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
                    nlinarith
            _ = (2 * C) * dist (uExt (P.2 i).1 - z) (uExt (P.2 i).2 - z) := by
                  rw [dist_eq_norm_sub]
                  ring_nf
      _ = (2 * C) * dist (uExt (P.2 i).1) (uExt (P.2 i).2) := by
          simp [dist_eq_norm_sub, sub_eq_add_neg]

/-- The derivative of the squared distance along a differentiable Hilbert
curve.  This is the pointwise part of the interval distance comparison used
for subgradient flows, and is useful independently of any objective. -/
theorem subgradient_flow_deriv_sqdist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {uExt : ℝ → E} {z : E} {t : ℝ}
    (hu : DifferentiableAt ℝ uExt t) :
    deriv (fun r => ‖uExt r - z‖ ^ 2) t =
      2 * inner ℝ (deriv uExt t) (uExt t - z) := by
  have h := (hu.hasDerivAt.sub_const z).norm_sq
  rw [h.deriv, real_inner_comm]

/-- At positive times the extended-real objective value is exactly the
coercion of its ordinary real representative.  Keeping this conversion in a
separate lemma avoids repeatedly reopening the properness and domain facts in
the interval estimates for a subgradient flow. -/
theorem subgradient_flow_value_eq_coe_toReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal)
    (hproper : ERealFunction.IsProper f) (u : Set.Ici (0 : ℝ) → E)
    (uExt : ℝ → E) (hagree : ∀ t : Set.Ici (0 : ℝ), uExt t = u t)
    (hdom : ∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤)
    {t : ℝ} (ht : 0 < t) : f (uExt t) = ((f (uExt t)).toReal : EReal) := by
  obtain ⟨htop, hbot⟩ :=
    subgradient_flow_value_ne_top_ne_bot f hproper u uExt hagree hdom ht
  symm
  exact EReal.coe_toReal htop hbot

/-- Every objective value bounds the infimum of the objective range from
above.  This is the lower estimate in the final extended-real convergence
argument. -/
theorem sInf_range_le_objective_value {E : Type*} (f : E → EReal) (x : E) :
    sInf (Set.range f) ≤ f x :=
  sInf_le ⟨x, rfl⟩

/-- The integrated EVI gives an eventual objective comparison with every
finite competitor. -/
private theorem subgradient_flow_eventually_le_competitor_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (uExt : ℝ → E)
    (hEVI : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → ∀ z : E, f z ≠ ⊤ →
      2 * (t - s) * ((f (uExt t)).toReal - (f z).toReal) ≤ ‖uExt s - z‖ ^ 2)
    {s : ℝ} (hs : 0 < s) (z : E) (hz : f z ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, (f (uExt t)).toReal ≤ (f z).toReal + ε := by
  let D : ℝ := ‖uExt s - z‖ ^ 2
  let T : ℝ := s + (D + 1) / (2 * ε)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hden : 0 < 2 * ε := by linarith
  have hgap : 0 < T - s := by
    have hDplus : 0 < D + 1 := by linarith
    dsimp [T]
    nlinarith [div_pos hDplus hden]
  have hT : s ≤ T := by linarith
  refine Filter.eventually_atTop.2 ⟨T, ?_⟩
  intro t ht
  have hst : s ≤ t := hT.trans ht
  have hts : 0 < t - s := by linarith
  have hfactor : 0 < 2 * (t - s) := by nlinarith [hts]
  have hcomp := hEVI hs hst z hz
  have hfactor_eps : D < 2 * (t - s) * ε := by
    calc
      D < D + 1 := by linarith
      _ = (2 * ε) * ((D + 1) / (2 * ε)) := by
        field_simp [ne_of_gt hden]
      _ = (2 * ε) * (T - s) := by
        dsimp [T]
        ring
      _ ≤ (2 * ε) * (t - s) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hden)
      _ = 2 * (t - s) * ε := by ring
  by_contra! hnot
  have hpos : 0 < (f (uExt t)).toReal - (f z).toReal := by linarith
  nlinarith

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

private theorem comparison_tendsto_csInf_real_time {H : Type*} [Nonempty H]
    (g : H → ℝ) (u : ℝ → H) (hBdd : BddBelow (Set.range g))
    (hcomp : ∀ z : H, ∀ η : ℝ, 0 < η → ∀ᶠ t in Filter.atTop, g (u t) - g z ≤ η) :
    Filter.Tendsto (fun t => g (u t)) Filter.atTop (nhds (sInf (Set.range g))) := by
  let m : ℝ := sInf (Set.range g)
  have hmle : ∀ z : H, m ≤ g z := fun z => csInf_le hBdd ⟨z, rfl⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨w, hw, hwlt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty g)
    (show sInf (Set.range g) < m + η / 2 by dsimp [m]; linarith)
  rcases hw with ⟨z, rfl⟩
  have hgap : g z - m < η / 2 := by dsimp [m] at hwlt ⊢; linarith
  obtain ⟨T, hT⟩ := (Filter.eventually_atTop.1 (hcomp z (η / 2) (by linarith)))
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
    (hcomp : ∀ z : H, ∀ η : ℝ, 0 < η → ∀ᶠ t in Filter.atTop, g (u t) - g z ≤ η) :
    Filter.Tendsto (fun t => (g (u t) : EReal)) Filter.atTop (nhds ⊥) := by
  apply EReal.tendsto_coe_atBot.comp
  rw [Filter.tendsto_atBot]
  intro R
  by_contra! hR
  apply hUnbdd
  refine ⟨R - 1, ?_⟩
  rintro _ ⟨z, rfl⟩
  by_contra! hz
  obtain ⟨T, hT⟩ := (Filter.eventually_atTop.1 (hcomp z 1 (by norm_num)))
  obtain ⟨t, htR, htT⟩ := (hR.and_eventually (Filter.eventually_ge_atTop T)).exists
  linarith [hT t htT]

private theorem subgradient_flow_tendsto_sInf_of_energy_package
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → EReal) (hproper : ERealFunction.IsProper f) (uExt : ℝ → E)
    (hfinite : ∀ t, 0 < t → f (uExt t) ≠ ⊤)
    (hEVI : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → ∀ z : E, f z ≠ ⊤ →
      2 * (t - s) * ((f (uExt t)).toReal - (f z).toReal) ≤ ‖uExt s - z‖ ^ 2) :
    Filter.Tendsto (fun t => f (uExt t)) Filter.atTop (nhds (sInf (Set.range f))) := by
  let D := {z : E // z ∈ ERealFunction.dom f}
  let zD : D := ⟨hproper.2.choose, hproper.2.choose_spec⟩
  let g : D → ℝ := fun z => (f z.1).toReal
  let v : ℝ → D := fun t => if ht : 0 < t then
    ⟨uExt t, lt_top_iff_ne_top.mpr (hfinite t ht)⟩ else zD
  letI : Nonempty D := ⟨zD⟩
  have hcoe : ∀ z : D, ((g z : ℝ) : EReal) = f z.1 := by
    intro z
    dsimp [g]
    exact EReal.coe_toReal (ne_of_lt z.2) (hproper.1 z.1)
  have hrange : sInf (Set.range fun z : D => ((g z : ℝ) : EReal)) = sInf (Set.range f) := by
    apply le_antisymm
    · apply le_sInf
      rintro y ⟨x, rfl⟩
      by_cases hx : f x = ⊤
      · simp [hx]
      · let zx : D := ⟨x, lt_top_iff_ne_top.mpr hx⟩
        exact sInf_le ⟨zx, hcoe zx⟩
    · apply le_sInf
      rintro y ⟨z, rfl⟩
      simpa only [hcoe z] using (sInf_range_le_objective_value f z.1)
  have hcomp : ∀ z : D, ∀ η : ℝ, 0 < η → ∀ᶠ t in Filter.atTop, g (v t) - g z ≤ η := by
    intro z η hη
    filter_upwards [subgradient_flow_eventually_le_competitor_add f uExt hEVI (s := 1)
      (by norm_num) z.1 (ne_of_lt z.2) hη, Filter.eventually_gt_atTop (0 : ℝ)] with t ht htpos
    rw [show v t = ⟨uExt t, lt_top_iff_ne_top.mpr (hfinite t htpos)⟩ by
      simp [v, htpos]]
    change (f (uExt t)).toReal - (f z.1).toReal ≤ η
    linarith
  have heventual : (fun t => f (uExt t)) =ᶠ[Filter.atTop] fun t => ((g (v t) : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [show v t = ⟨uExt t, lt_top_iff_ne_top.mpr (hfinite t ht)⟩ by
      simp [v, ht]]
    exact (hcoe ⟨uExt t, lt_top_iff_ne_top.mpr (hfinite t ht)⟩).symm
  by_cases hBdd : BddBelow (Set.range g)
  · have hlim := comparison_tendsto_csInf_real_time g v hBdd hcomp
    have hlim' : Filter.Tendsto (fun t => ((g (v t) : ℝ) : EReal)) Filter.atTop
        (nhds ((sInf (Set.range g) : ℝ) : EReal)) := EReal.tendsto_coe.mpr hlim
    rw [← ereal_sInf_coe_range_eq g hBdd, hrange] at hlim'
    exact hlim'.congr' heventual.symm
  · have hlim := comparison_tendsto_ereal_bot_real_time g v hBdd hcomp
    rw [← ereal_sInf_coe_range_eq_bot_of_not_bddBelow g hBdd, hrange] at hlim
    exact hlim.congr' heventual.symm

/-- An absolutely continuous scalar function with nonpositive derivative
almost everywhere is nonincreasing on its interval.  This endpoint form of
the fundamental theorem of calculus is reusable for both objective values and
squared-distance estimates in subgradient-flow arguments. -/
theorem absolutelyContinuousOnInterval_le_of_ae_deriv_nonpos
    {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hderiv : ∀ᵐ r ∂MeasureTheory.volume,
      r ∈ Set.Icc a b → deriv g r ≤ 0) :
    g b ≤ g a := by
  have hderiv' : deriv g ≤ᶠ[MeasureTheory.ae
      (MeasureTheory.volume.restrict (Set.Icc a b))] fun _ => (0 : ℝ) := by
    change ∀ᵐ r ∂MeasureTheory.volume.restrict (Set.Icc a b), deriv g r ≤ 0
    filter_upwards [MeasureTheory.ae_restrict_of_ae hderiv,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with r hr hmem
    exact hr hmem
  have hint : ∫ r in a..b, deriv g r ≤ ∫ _r in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_ae_restrict hab hg.intervalIntegrable_deriv
      intervalIntegrable_const
    exact hderiv'
  rw [hg.integral_deriv_eq_sub, intervalIntegral.integral_const] at hint
  simpa using hint

/-- Along an integrated subgradient-flow certificate, values converge to the
infimum.  The certificate explicitly contains the standard EVI consequence
of the differential inclusion used by this convergence argument. -/
theorem lemaire_energy_convergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal) (hproper : ERealFunction.IsProper f)
    (_hlsc : LowerSemicontinuous f) (_hconvex : Convex ℝ (ERealFunction.epigraph f))
    (u : Set.Ici (0 : ℝ) → E)
    (hsol : ∃ uExt : ℝ → E, (∀ t : Set.Ici (0 : ℝ), uExt t = u t) ∧
      (∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤) ∧
      (∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K uExt (Set.Ici δ)) ∧
      ContinuousOn uExt (Set.Ici 0) ∧
      (∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
        0 ≤ t → -deriv uExt t ∈ subdifferential f (uExt t)) ∧
      (∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → f (uExt t) ≤ f (uExt s)) ∧
      (∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → ∀ z : E, f z ≠ ⊤ →
        2 * (t - s) * ((f (uExt t)).toReal - (f z).toReal) ≤ ‖uExt s - z‖ ^ 2)) :
    Filter.Tendsto (fun t => f (u t)) Filter.atTop (nhds (sInf (Set.range f))) := by
  rcases hsol with ⟨uExt, hagree, hdom, hLip, hcont, hinc, henergy_antitone, hEVI⟩
  have hfinite : ∀ t : ℝ, 0 < t → f (uExt t) ≠ ⊤ := by
    intro t ht
    exact (subgradient_flow_value_ne_top_ne_bot f hproper u uExt hagree hdom ht).1
  have hlim := subgradient_flow_tendsto_sInf_of_energy_package f hproper uExt hfinite hEVI
  have hcoe : Filter.Tendsto (fun t : Set.Ici (0 : ℝ) => (t : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro a
    refine Filter.eventually_atTop.2 ⟨⟨max a 0, le_max_right a 0⟩, ?_⟩
    intro t ht
    exact le_trans (le_max_left _ _) ht
  apply (hlim.comp hcoe).congr'
  filter_upwards [Filter.eventually_gt_atTop (⟨0, by simp⟩ : Set.Ici (0 : ℝ))] with t ht
  exact congrArg f (hagree t)

end Alvarez2002
end

/- Inlined from `TheoremLib.Alvarez_Optimizing_properties_of_an_inertial_dynamical_system_with_geometric_damping_2002.items.ext_thm_7`. -/
section
namespace Alvarez2002

open ERealFunction

/-- The flow inclusion gives the usual subgradient support estimate almost
everywhere at positive times.  This is the pointwise analytic input to the
Fejér argument in Bruck's theorem. -/
private theorem bruck_support_inequality_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal)
    (hproper : ERealFunction.IsProper f)
    (hconvex : Convex ℝ (ERealFunction.epigraph f))
    (u : Set.Ici (0 : ℝ) → E) (uExt : ℝ → E)
    (hagree : ∀ t : Set.Ici (0 : ℝ), uExt t = u t)
    (hdom : ∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤)
    (hAE : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      0 ≤ t → -deriv uExt t ∈ subdifferential f (uExt t))
    (z : E) (hz : z ∈ argmin f) :
    ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), 0 < t →
      inner ℝ (deriv uExt t) (uExt t - z) ≤
        (f z).toReal - (f (uExt t)).toReal := by
  have hz_top : f z ≠ ⊤ := by
    intro htop
    rcases hproper.2 with ⟨x, hx⟩
    have hxf : f x < ⊤ := by simpa [ERealFunction.dom] using hx
    have hxne : f x ≠ ⊤ := ne_of_lt hxf
    have hle : f z ≤ f x := by
      rw [hz.2]
      exact sInf_le ⟨x, by simp, rfl⟩
    rw [htop] at hle
    exact hxne (top_unique hle)
  filter_upwards [hAE] with t htAE ht
  obtain ⟨hxtop, _⟩ :=
    subgradient_flow_value_ne_top_ne_bot f hproper u uExt hagree hdom ht
  exact subgradient_flow_support_inequality f hproper hconvex uExt
    (htAE (le_of_lt ht)) hz_top hxtop

/-- At almost every positive time, the squared-distance derivative has the
nonpositive sign required for the Fejér part of Bruck's argument. -/
private theorem bruck_fejer_inequality_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal)
    (hproper : ERealFunction.IsProper f)
    (hconvex : Convex ℝ (ERealFunction.epigraph f))
    (u : Set.Ici (0 : ℝ) → E) (uExt : ℝ → E)
    (hagree : ∀ t : Set.Ici (0 : ℝ), uExt t = u t)
    (hdom : ∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤)
    (hAE : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      0 ≤ t → -deriv uExt t ∈ subdifferential f (uExt t))
    (z : E) (hz : z ∈ argmin f) :
    ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), 0 < t →
      2 * inner ℝ (deriv uExt t) (uExt t - z) ≤ 0 := by
  filter_upwards [bruck_support_inequality_ae f hproper hconvex u uExt hagree hdom hAE z hz]
    with t hsupport ht
  obtain ⟨hxtop, hxbot⟩ :=
    subgradient_flow_value_ne_top_ne_bot f hproper u uExt hagree hdom ht
  have hmin : f z ≤ f (uExt t) := by
    rw [hz.2]
    exact sInf_le ⟨uExt t, by simp, rfl⟩
  have hz_top : f z ≠ ⊤ := by
    intro htop
    rw [htop] at hmin
    exact hxtop (top_unique hmin)
  have hreal : (f z).toReal ≤ (f (uExt t)).toReal :=
    EReal.toReal_le_toReal hmin (hproper.1 z) hxtop
  have hinner := hsupport ht
  nlinarith

/-- Squared distance to a fixed point is absolutely continuous on every
positive compact interval on which the trajectory is absolutely continuous. -/
private theorem bruck_sqdist_absolutelyContinuousOnInterval
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {uExt : ℝ → E} {z : E} {s t : ℝ}
    (hAC : AbsolutelyContinuousOnInterval uExt s t) :
    AbsolutelyContinuousOnInterval (fun r => ‖uExt r - z‖ ^ 2) s t := by
  have hconst : LipschitzOnWith (0 : NNReal) (fun _ : ℝ => z) Set.univ := by
    intro x hx y hy
    simp
  have hconstAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => z) s t :=
    (hconst.mono (by simp)).absolutelyContinuousOnInterval
  have hsub : AbsolutelyContinuousOnInterval (fun r => uExt r - z) s t := by
    simpa using hAC.sub hconstAC
  obtain ⟨C, hC⟩ := hsub.exists_bound
  have hCnonneg : 0 ≤ C :=
    le_trans (norm_nonneg _) (hC s (by simp))
  unfold AbsolutelyContinuousOnInterval at hsub ⊢
  apply squeeze_zero' ?_ ?_ (by simpa using (hsub.const_mul (2 * C)))
  · exact Filter.Eventually.of_forall fun _ =>
      Finset.sum_nonneg fun _ _ => dist_nonneg
  · rw [Filter.eventually_inf_principal]
    filter_upwards with P hP
    simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_setOf_eq] at hP
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hleft := hP.left i hi
    have hright := hleft
    calc
      dist (‖uExt (P.2 i).1 - z‖ ^ 2) (‖uExt (P.2 i).2 - z‖ ^ 2)
          = |‖uExt (P.2 i).1 - z‖ ^ 2 - ‖uExt (P.2 i).2 - z‖ ^ 2| := by
              rw [Real.dist_eq]
      _ ≤ (2 * C) * dist (uExt (P.2 i).1 - z) (uExt (P.2 i).2 - z) := by
          have hbound₁ := hC _ hleft.left
          have hbound₂ := hC _ hright.right
          rw [sq_sub_sq, abs_mul]
          rw [mul_comm]
          calc
            |‖uExt (P.2 i).1 - z‖ - ‖uExt (P.2 i).2 - z‖| *
                |‖uExt (P.2 i).1 - z‖ + ‖uExt (P.2 i).2 - z‖|
                ≤ ‖(uExt (P.2 i).1 - z) - (uExt (P.2 i).2 - z)‖ * (2 * C) := by
                  gcongr
                  · exact abs_norm_sub_norm_le _ _
                  · rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
                    nlinarith
            _ = (2 * C) * dist (uExt (P.2 i).1 - z) (uExt (P.2 i).2 - z) := by
                  rw [dist_eq_norm_sub]
                  ring
      _ = (2 * C) * dist (uExt (P.2 i).1) (uExt (P.2 i).2) := by
          simp [dist_eq_norm_sub, sub_eq_add_neg]

/-- The half squared distance is absolutely continuous whenever the path is.
This normalization is the one whose derivative is the usual inner product. -/
private theorem bruck_sqdist_half_absolutelyContinuousOnInterval
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {uExt : ℝ → E} {z : E} {s t : ℝ}
    (hAC : AbsolutelyContinuousOnInterval uExt s t) :
    AbsolutelyContinuousOnInterval (fun r => ‖uExt r - z‖ ^ 2 / 2) s t := by
  have hsq := bruck_sqdist_absolutelyContinuousOnInterval (uExt := uExt) (z := z) hAC
  have hhalf := hsq.const_mul (1 / 2 : ℝ)
  convert hhalf using 1
  ext r
  ring

/-- The derivative of the half squared distance along a differentiable Hilbert
space curve is the usual inner-product expression. -/
private theorem hilbert_deriv_sqdist_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℝ → E} {z : E} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    deriv (fun r => ‖u r - z‖ ^ 2 / 2) t = inner ℝ (deriv u t) (u t - z) := by
  have h := ((hu.hasDerivAt.sub_const z).norm_sq.div_const (2 : ℝ))
  rw [h.deriv]
  rw [real_inner_comm]
  ring

/-- An absolutely continuous real function whose derivative is nonpositive
almost everywhere on an ordered interval has nonincreasing endpoints. -/
private theorem bruck_ac_le_of_ae_deriv_nonpos
    {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hderiv : ∀ᵐ r ∂MeasureTheory.volume,
      r ∈ Set.Icc a b → deriv g r ≤ 0) :
    g b ≤ g a := by
  have hderiv' : deriv g ≤ᶠ[MeasureTheory.ae
      (MeasureTheory.volume.restrict (Set.Icc a b))] fun _ => (0 : ℝ) := by
    change ∀ᵐ r ∂MeasureTheory.volume.restrict (Set.Icc a b), deriv g r ≤ 0
    filter_upwards [MeasureTheory.ae_restrict_of_ae hderiv,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with r hr hmem
    exact hr hmem
  have hint : ∫ r in a..b, deriv g r ≤ ∫ _r in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_ae_restrict hab hg.intervalIntegrable_deriv
      intervalIntegrable_const
    exact hderiv'
  rw [hg.integral_deriv_eq_sub, intervalIntegral.integral_const] at hint
  simpa using hint

/-- The endpoints of the compact interval are a null set, so the
Hilbert-space differentiability theorem on the interior suffices. -/
private theorem bruck_ae_differentiable_on_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : ℝ → E} {s t : ℝ} {K : NNReal}
    (hLip : LipschitzOnWith K v (Set.Ici s)) :
    ∀ᵐ r ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      r ∈ Set.Icc s t → DifferentiableAt ℝ v r := by
  rw [← MeasureTheory.ae_restrict_iff' measurableSet_Icc,
    ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
  filter_upwards [InnerProductSpace.lipschitzOnWith_ae_hasDerivAt_Ioo
    (a := s) (b := t) (hLip.mono fun _ h => h.1)] with r hr
  exact hr.differentiableAt

/-- The support inequality bounds the variation of the objective on positive
time intervals. Lower semicontinuity extends the bound from the full-measure
set where the differential inclusion holds to all positive times. -/
private theorem bruck_energy_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → EReal) (hproper : ERealFunction.IsProper f)
    (hlsc : LowerSemicontinuous f) (hconvex : Convex ℝ (ERealFunction.epigraph f))
    (v : ℝ → E) (hfinite : ∀ t, 0 < t → f (v t) ≠ ⊤)
    (hAE : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t → -deriv v t ∈ subdifferential f (v t))
    {δ : ℝ} (hδ : 0 < δ) {K : NNReal} (hK : LipschitzOnWith K v (Set.Ici δ)) :
    LipschitzOnWith (K * K) (fun t => (f (v t)).toReal) (Set.Ioi δ) := by
  let e : ℝ → ℝ := fun t => (f (v t)).toReal
  let G : Set ℝ := Set.Ioi δ ∩ {t | 0 ≤ t → -deriv v t ∈ subdifferential f (v t)}
  have hG (t : ℝ) (ht : δ < t) : t ∈ closure G :=
    isOpen_Ioi.inter_closure ⟨ht, (MeasureTheory.Measure.dense_of_ae hAE) t⟩
  have hcoe (t : ℝ) (ht : δ < t) : ((e t : ℝ) : EReal) = f (v t) :=
    EReal.coe_toReal (hfinite t (hδ.trans ht)) (hproper.1 _)
  have hone (r s : ℝ) (hr : r ∈ G) (hs : δ < s) :
      e r ≤ e s + (K : ℝ) * K * dist r s := by
    have hrpos : 0 < r := hδ.trans hr.1
    have hspos : 0 < s := hδ.trans hs
    have hsupport := subgradient_flow_support_inequality f hproper hconvex v
      (hr.2 hrpos.le) (hfinite s hspos) (hfinite r hrpos)
    have hnorm := norm_deriv_le_of_lipschitzOn (Ici_mem_nhds hr.1) hK
    have hv := hK.dist_le_mul r (Set.mem_Ici.mpr (show δ < r from hr.1).le)
      s (Set.mem_Ici.mpr hs.le)
    have hinner : |inner ℝ (deriv v r) (v r - v s)| ≤ (K : ℝ) * K * dist r s := by
      calc
        _ ≤ ‖deriv v r‖ * ‖v r - v s‖ := abs_real_inner_le_norm _ _
        _ ≤ (K : ℝ) * ((K : ℝ) * dist r s) := by
          rw [← dist_eq_norm]
          exact mul_le_mul hnorm hv dist_nonneg K.coe_nonneg
        _ = _ := by ring
    dsimp [e]
    linarith [neg_abs_le (inner ℝ (deriv v r) (v r - v s))]
  have hgood (r s : ℝ) (hr : r ∈ G) (hs : δ < s) :
      e s ≤ e r + (K : ℝ) * K * dist s r := by
    have hmap : ContinuousAt (fun t : ℝ =>
        (v t, ((e r + (K : ℝ) * K * dist t r : ℝ) : EReal))) s :=
      (hK.continuousOn.continuousAt (Ici_mem_nhds hs)).prodMk
        (continuous_coe_real_ereal.continuousAt.comp
          (continuousAt_const.add (continuousAt_const.mul (continuous_id.dist continuous_const).continuousAt)))
    haveI : Filter.NeBot (nhdsWithin s G) := mem_closure_iff_nhdsWithin_neBot.mp (hG s hs)
    have hevent : ∀ᶠ t in nhdsWithin s G,
        (v t, ((e r + (K : ℝ) * K * dist t r : ℝ) : EReal)) ∈
          {p : E × EReal | f p.1 ≤ p.2} := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← hcoe t ht.1, EReal.coe_le_coe_iff]
      exact hone t r ht hr.1
    have hm := hlsc.isClosed_epigraph.mem_of_tendsto
      (hmap.tendsto.mono_left nhdsWithin_le_nhds) hevent
    change f (v s) ≤ ((e r + (K : ℝ) * K * dist s r : ℝ) : EReal) at hm
    rwa [← hcoe s hs, EReal.coe_le_coe_iff] at hm
  have hall (s t : ℝ) (hs : δ < s) (ht : δ < t) :
      e s ≤ e t + (K : ℝ) * K * dist s t := by
    haveI : Filter.NeBot (nhdsWithin t G) := mem_closure_iff_nhdsWithin_neBot.mp (hG t ht)
    have hlim : ContinuousAt (fun r : ℝ => e t + (K : ℝ) * K * dist r t +
        (K : ℝ) * K * dist s r) t := by fun_prop
    have hbound : ∀ᶠ r in nhdsWithin t G,
        e s ≤ e t + (K : ℝ) * K * dist r t + (K : ℝ) * K * dist s r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      linarith [hgood r s hr hs, hone r t hr ht]
    simpa using ge_of_tendsto (hlim.tendsto.mono_left nhdsWithin_le_nhds) hbound
  refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
  intro s hs t ht
  change dist (e s) (e t) ≤ ↑(K * K) * dist s t
  rw [Real.dist_eq, NNReal.coe_mul, abs_le]
  constructor
  · have h := hall t s ht hs
    rw [dist_comm t s] at h
    linarith
  · linarith [hall s t hs ht]

open Filter in
/-- On a positive compact interval, the scalar energy is absolutely continuous.
The supporting affine function at a differentiability point gives a local
minimum of the difference and therefore identifies the energy derivative. -/
private theorem bruck_energy_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal)
    (hproper : ERealFunction.IsProper f) (hlsc : LowerSemicontinuous f)
    (hconvex : Convex ℝ (ERealFunction.epigraph f)) (v : ℝ → E)
    (hfinite : ∀ t, 0 < t → f (v t) ≠ ⊤)
    (hLip : ∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K v (Set.Ici δ))
    (hAE : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t → -deriv v t ∈ subdifferential f (v t))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : f (v t) ≤ f (v s) := by
  let δ := s / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδs : δ < s := by dsimp [δ]; linarith
  obtain ⟨K, hK⟩ := hLip δ hδ
  let e : ℝ → ℝ := fun r => (f (v r)).toReal
  have huv : Set.uIcc s t ⊆ Set.Ioi δ := by
    rw [Set.uIcc_of_le hst]
    exact fun _ hr => hδs.trans_le hr.1
  have hAC : AbsolutelyContinuousOnInterval v s t :=
    (hK.mono fun r hr => Set.mem_Ici.mpr (huv hr).le).absolutelyContinuousOnInterval
  have heAC : AbsolutelyContinuousOnInterval e s t :=
    ((bruck_energy_lipschitz f hproper hlsc hconvex v hfinite hAE hδ hK).mono huv
      ).absolutelyContinuousOnInterval
  have heDiff := heAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hderiv : ∀ᵐ r ∂MeasureTheory.volume, r ∈ Set.Icc s t → deriv e r ≤ 0 := by
    filter_upwards [hAE, bruck_ae_differentiable_on_Icc (t := t)
        (hK.mono fun _ hr => Set.mem_Ici.mpr (hδs.le.trans hr)), heDiff] with r hrAE hvDiff heDiff hr
    have hrpos : 0 < r := hs.trans_le hr.1
    have hrU : r ∈ Set.uIcc s t := by rwa [Set.uIcc_of_le hst]
    let L : E →L[ℝ] ℝ := innerSL ℝ (-deriv v r)
    have hL : HasDerivAt (fun q => L (v q)) (L (deriv v r)) r :=
      by simpa using (hasDerivAt_const r L).clm_apply (hvDiff hr).hasDerivAt
    have hmin : IsLocalMin (fun q => e q - L (v q)) r := by
      filter_upwards [Ioi_mem_nhds hrpos] with q hq
      have happ := subgradient_flow_support_inequality f hproper hconvex v
        (hrAE hrpos.le) (hfinite q hq) (hfinite r hrpos)
      change e r - L (v r) ≤ e q - L (v q)
      have hlin : L (v q) - L (v r) = inner ℝ (deriv v r) (v r - v q) := by
        rw [← map_sub]
        simp [L, inner_sub_right]
      dsimp [e]
      linarith
    have hd := hmin.hasDerivAt_eq_zero ((heDiff hrU).hasDerivAt.sub hL)
    have hnorm : L (deriv v r) = -‖deriv v r‖ ^ 2 := by
      simp [L]
    rw [hnorm] at hd
    nlinarith [sq_nonneg ‖deriv v r‖]
  have hreal := bruck_ac_le_of_ae_deriv_nonpos hst heAC hderiv
  change (f (v t)).toReal ≤ (f (v s)).toReal at hreal
  rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal (hfinite t (hs.trans_le hst)) (hproper.1 _),
    EReal.coe_toReal (hfinite s hs) (hproper.1 _)] at hreal

set_option maxHeartbeats 2000000
/-- The analytic assumptions in a subgradient-flow package already imply the
Fejér distance comparison at any two strictly positive times.  This is the
part of Bruck's argument that does not require the missing semigroup theorem.
-/
private theorem bruck_distance_antitone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal)
    (hproper : ERealFunction.IsProper f)
    (hconvex : Convex ℝ (ERealFunction.epigraph f))
    (u : Set.Ici (0 : ℝ) → E) (uExt : ℝ → E)
    (hagree : ∀ t : Set.Ici (0 : ℝ), uExt t = u t)
    (hdom : ∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤)
    (hLip : ∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K uExt (Set.Ici δ))
    (hAE : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      0 ≤ t → -deriv uExt t ∈ subdifferential f (uExt t))
    (z : E) (hz : z ∈ argmin f) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖uExt t - z‖ ≤ ‖uExt s - z‖ := by
  obtain ⟨K, hK⟩ := hLip s hs
  by_cases hKzero : K = 0
  · have hust : uExt s = uExt t := by
      rw [← dist_eq_zero]
      apply le_antisymm
      · simpa [hKzero] using hK (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hst)
      · exact dist_nonneg
    rw [← hust]
  have hAC : AbsolutelyContinuousOnInterval uExt s t := by
    apply (hK.mono ?_).absolutelyContinuousOnInterval
    intro r hr
    change min s t ≤ r ∧ r ≤ max s t at hr
    rw [min_eq_left hst] at hr
    exact hr.1
  have hg : AbsolutelyContinuousOnInterval (fun r => ‖uExt r - z‖ ^ 2 / 2) s t :=
    bruck_sqdist_half_absolutelyContinuousOnInterval hAC
  have hfejer := bruck_fejer_inequality_ae f hproper hconvex u uExt hagree hdom hAE z hz
  have hdiff := bruck_ae_differentiable_on_Icc (t := t) hK
  have hderiv : ∀ᵐ r ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      r ∈ Set.Icc s t → deriv (fun q => ‖uExt q - z‖ ^ 2 / 2) r ≤ 0 := by
    filter_upwards [hfejer, hdiff] with r hr hdiffr hmem
    have hrpos : 0 < r := lt_of_lt_of_le hs hmem.1
    rw [hilbert_deriv_sqdist_half (hdiffr hmem)]
    nlinarith [hr hrpos]
  have hhalf := bruck_ac_le_of_ae_deriv_nonpos hst hg hderiv
  have hsq : ‖uExt t - z‖ ^ 2 ≤ ‖uExt s - z‖ ^ 2 := by
    nlinarith
  nlinarith [norm_nonneg (uExt t - z), norm_nonneg (uExt s - z)]

/-- The Fejér distance to each minimizer has a finite limit. -/
private theorem bruck_distance_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal)
    (hproper : ERealFunction.IsProper f)
    (hconvex : Convex ℝ (ERealFunction.epigraph f))
    (u : Set.Ici (0 : ℝ) → E) (uExt : ℝ → E)
    (hagree : ∀ t : Set.Ici (0 : ℝ), uExt t = u t)
    (hdom : ∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤)
    (hLip : ∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K uExt (Set.Ici δ))
    (hAE : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      0 ≤ t → -deriv uExt t ∈ subdifferential f (uExt t))
    (z : E) (hz : z ∈ argmin f) :
    ∃ l : ℝ, Filter.Tendsto (fun t => ‖uExt t - z‖) Filter.atTop (nhds l) := by
  let q : ℝ → ℝ := fun r => ‖uExt (max r 1) - z‖
  have hqanti : Antitone q := by
    intro a b hab
    dsimp [q]
    exact bruck_distance_antitone f hproper hconvex u uExt hagree hdom hLip hAE z hz
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (max_le_max_right _ hab)
  have hqbelow : BddBelow (Set.range q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact norm_nonneg _
  refine ⟨⨅ r, q r, ?_⟩
  apply Filter.Tendsto.congr' ?_ (tendsto_atTop_ciInf hqanti hqbelow)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  simp [q, max_eq_left hr]

set_option maxHeartbeats 200000

/-- A positive-time convex subgradient trajectory is Fejér monotone with
respect to every minimizer.  This is exposed for later flow arguments. -/
theorem subgradient_flow_distance_to_minimizer_antitone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → EReal) (hproper : ERealFunction.IsProper f)
    (hconvex : Convex ℝ (ERealFunction.epigraph f))
    (u : Set.Ici (0 : ℝ) → E) (uExt : ℝ → E)
    (hagree : ∀ t : Set.Ici (0 : ℝ), uExt t = u t)
    (hdom : ∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤)
    (hLip : ∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K uExt (Set.Ici δ))
    (hAE : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      0 ≤ t → -deriv uExt t ∈ subdifferential f (uExt t))
    (z : E) (hz : z ∈ argmin f) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖uExt t - z‖ ≤ ‖uExt s - z‖ :=
  bruck_distance_antitone f hproper hconvex u uExt hagree hdom hLip hAE z hz hs hst

/-- The Fejér distance of a positive-time convex subgradient trajectory to a
minimizer has a finite limit. -/
theorem subgradient_flow_distance_to_minimizer_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → EReal) (hproper : ERealFunction.IsProper f)
    (hconvex : Convex ℝ (ERealFunction.epigraph f))
    (u : Set.Ici (0 : ℝ) → E) (uExt : ℝ → E)
    (hagree : ∀ t : Set.Ici (0 : ℝ), uExt t = u t)
    (hdom : ∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤)
    (hLip : ∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K uExt (Set.Ici δ))
    (hAE : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      0 ≤ t → -deriv uExt t ∈ subdifferential f (uExt t))
    (z : E) (hz : z ∈ argmin f) :
    ∃ l : ℝ, Filter.Tendsto (fun t => ‖uExt t - z‖) Filter.atTop (nhds l) :=
  bruck_distance_tendsto f hproper hconvex u uExt hagree hdom hLip hAE z hz

/-- For an even potential whose energy is nonincreasing, compare the path
on a positive interval with the reflection of its final point. -/
private theorem bruck_even_sum_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal)
    (hproper : ERealFunction.IsProper f)
    (hconvex : Convex ℝ (ERealFunction.epigraph f))
    (u : Set.Ici (0 : ℝ) → E) (uExt : ℝ → E)
    (hagree : ∀ t : Set.Ici (0 : ℝ), uExt t = u t)
    (hdom : ∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤)
    (hLip : ∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K uExt (Set.Ici δ))
    (hAE : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      0 ≤ t → -deriv uExt t ∈ subdifferential f (uExt t))
    (henergy : ∀ s t : ℝ, 0 < s → s ≤ t → f (uExt t) ≤ f (uExt s))
    (heven : ∀ x : E, f (-x) = f x)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    2 * ‖uExt t‖ ≤ ‖uExt s + uExt t‖ := by
  obtain ⟨K, hK⟩ := hLip s hs
  have hAC : AbsolutelyContinuousOnInterval uExt s t := by
    apply (hK.mono ?_).absolutelyContinuousOnInterval
    rw [Set.uIcc_of_le hst]
    exact fun _ hr => hr.1
  have hg := bruck_sqdist_half_absolutelyContinuousOnInterval (z := -uExt t) hAC
  have hdiff := bruck_ae_differentiable_on_Icc (t := t) hK
  have htpos := lt_of_lt_of_le hs hst
  have htfin := (subgradient_flow_value_ne_top_ne_bot f hproper u uExt hagree hdom htpos).1
  have hderiv : ∀ᵐ r ∂MeasureTheory.volume, r ∈ Set.Icc s t →
      deriv (fun r => ‖uExt r - -uExt t‖ ^ 2 / 2) r ≤ 0 := by
    filter_upwards [hAE, hdiff] with r hrAE hrDiff hr
    have hrpos := lt_of_lt_of_le hs hr.1
    have hrfin := (subgradient_flow_value_ne_top_ne_bot f hproper u uExt hagree hdom hrpos).1
    have hnegfin : f (-uExt t) ≠ ⊤ := by rwa [heven]
    rw [hilbert_deriv_sqdist_half (hrDiff hr)]
    apply le_trans (subgradient_flow_support_inequality f hproper hconvex uExt
      (hrAE hrpos.le) hnegfin hrfin)
    rw [heven, sub_nonpos]
    exact EReal.toReal_le_toReal (henergy r t hrpos hr.2) (hproper.1 _) hrfin
  have hhalf := bruck_ac_le_of_ae_deriv_nonpos hst hg hderiv
  have htwice : ‖uExt t - -uExt t‖ = 2 * ‖uExt t‖ := by
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  rw [htwice, sub_neg_eq_add] at hhalf
  by_contra! hlt
  have hlt' := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  nlinarith

open Filter in
/-- The comparison estimate for the even flow makes the trajectory Cauchy
by the parallelogram identity. Its strong limit equals its weak limit. -/
private theorem bruck_strong_of_sum_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : Set.Ici (0 : ℝ) → E)
    (z : E) (hweak : Tendsto (fun t => toWeakSpace ℝ E (u t)) atTop
      (nhds (toWeakSpace ℝ E z)))
    (hnorm : ∃ l : ℝ, Tendsto (fun t => ‖u t‖) atTop (nhds l))
    (hsum : ∀ s t : Set.Ici (0 : ℝ), 0 < (s : ℝ) → s ≤ t →
      2 * ‖u t‖ ≤ ‖u s + u t‖) :
    Tendsto u atTop (nhds z) := by
  obtain ⟨l, hl⟩ := hnorm
  have hsq : Tendsto (fun t => ‖u t‖ ^ 2) atTop (nhds (l ^ 2)) := hl.pow 2
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.2 ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((Metric.tendsto_nhds.1 hsq) (ε ^ 2 / 4) (by positivity))
    let one : Set.Ici (0 : ℝ) := ⟨1, by norm_num⟩
    refine ⟨max N one, ?_⟩
    have hbound (s t : Set.Ici (0 : ℝ)) (hs : max N one ≤ s)
        (ht : max N one ≤ t) (hst : s ≤ t) :
        dist (u s) (u t) < ε := by
      have hsone : (1 : ℝ) ≤ (s : ℝ) := le_trans (le_max_right N one) hs
      have hspos : 0 < (s : ℝ) := lt_of_lt_of_le zero_lt_one hsone
      have h1 := hN s (le_trans (le_max_left _ _) hs)
      have h2 := hN t (le_trans (le_max_left _ _) ht)
      rw [Real.dist_eq, abs_lt] at h1 h2
      have h3 := hsum s t hspos hst
      have h4 : (2 * ‖u t‖) ^ 2 ≤ ‖u s + u t‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
      have h5 := parallelogram_law_with_norm ℝ (u s) (u t)
      rw [dist_eq_norm]
      by_contra! hn
      have h6 : ε ^ 2 ≤ ‖u s - u t‖ ^ 2 :=
        pow_le_pow_left₀ hε.le hn 2
      nlinarith [h1.2, h2.1]
    intro s hs t ht
    rcases le_total s t with hst | hts
    · exact hbound s t hs ht hst
    · rw [dist_comm]
      exact hbound t s ht hs hts
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have hweakw : Tendsto (fun t => toWeakSpace ℝ E (u t)) atTop
      (nhds (toWeakSpace ℝ E w)) := by
    simpa [toWeakSpaceCLM_eq_toWeakSpace] using
      ((toWeakSpaceCLM ℝ E).continuous.tendsto w).comp hw
  have hwz : w = z := (toWeakSpace ℝ E).injective (tendsto_nhds_unique hweakw hweak)
  simpa only [hwz] using hw

/-- Weak convergence of convex subgradient flow and strong convergence for
an even potential, following Bruck (1975), J. Funct. Anal. 18, 15?26. -/
theorem bruck_subgradient_flow_convergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal)
    (hproper : ERealFunction.IsProper f) (hlsc : LowerSemicontinuous f)
    (hconvex : Convex ℝ (ERealFunction.epigraph f)) (u : Set.Ici (0 : ℝ) → E)
    (hmin : ∃ z, z ∈ argmin f)
    (hsol : ∃ uExt : ℝ → E, (∀ t : Set.Ici (0 : ℝ), uExt t = u t) ∧
      (∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → f (u t) ≠ ⊤) ∧
      (∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K uExt (Set.Ici δ)) ∧
      ContinuousOn uExt (Set.Ici 0) ∧
      ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
        0 ≤ t → -deriv uExt t ∈ subdifferential f (uExt t)) :
    ∃ uLimit ∈ argmin f,
      Filter.Tendsto (fun t => toWeakSpace ℝ E (u t)) Filter.atTop
        (nhds (toWeakSpace ℝ E uLimit)) ∧
      ((∀ x : E, f (-x) = f x) →
        Filter.Tendsto (fun t => u t) Filter.atTop (nhds uLimit)) := by
  rcases hsol with ⟨uExt, hagree, hdom, hLip, hcont, hAE⟩
  have hdistExt : ∀ z ∈ argmin f, ∃ l : ℝ,
      Filter.Tendsto (fun t => ‖uExt t - z‖) Filter.atTop (nhds l) := by
    intro z hz
    exact bruck_distance_tendsto f hproper hconvex u uExt hagree hdom hLip hAE z hz
  have hcoe : Filter.Tendsto (fun t : Set.Ici (0 : ℝ) => (t : ℝ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro a
    refine Filter.eventually_atTop.2 ⟨⟨max a 0, le_max_right a 0⟩, ?_⟩
    intro t ht
    exact le_trans (le_max_left _ _) ht
  have hdist : ∀ z ∈ argmin f, ∃ l : ℝ,
      Filter.Tendsto (fun t => ‖u t - z‖) Filter.atTop (nhds l) := by
    intro z hz
    obtain ⟨l, hl⟩ := hdistExt z hz
    refine ⟨l, (hl.comp hcoe).congr' ?_⟩
    exact Filter.Eventually.of_forall fun t =>
      congrArg (fun x => ‖x - z‖) (hagree t)
  obtain ⟨z₀, hz₀⟩ := hmin
  have hu_bounded : Bornology.IsBounded (Set.range u) := by
    have hinitial : Bornology.IsBounded (uExt '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn
        (hcont.mono fun _ ht => ht.1)).isBounded
    have htail : Bornology.IsBounded
        (Metric.closedBall z₀ ‖uExt 1 - z₀‖) :=
      Metric.isBounded_closedBall
    refine (hinitial.union htail).subset ?_
    rintro y ⟨t, rfl⟩
    by_cases ht : (t : ℝ) ≤ 1
    · left
      exact ⟨t, ⟨t.2, ht⟩, hagree t⟩
    · right
      rw [Metric.mem_closedBall, dist_eq_norm, ← hagree t]
      exact bruck_distance_antitone f hproper hconvex u uExt hagree hdom hLip hAE
        z₀ hz₀ zero_lt_one (le_of_not_ge ht)
  let v : ℕ → E := fun n => u ⟨(n : ℝ), by simp⟩
  have hv_bounded : Bornology.IsBounded (Set.range v) := by
    apply hu_bounded.subset
    rintro y ⟨n, rfl⟩
    exact ⟨⟨(n : ℝ), by simp⟩, rfl⟩
  have hweak_cluster : ∃ z : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun n => toWeakSpace ℝ E (v (φ n))) Filter.atTop
        (nhds (toWeakSpace ℝ E z)) :=
    bounded_sequence_has_weakly_convergent_subsequence v hv_bounded
  have hweak_of_cluster_minimizing
      (hcluster : ∀ z : E, (∃ t : ℕ → ℝ,
        Filter.Tendsto t Filter.atTop Filter.atTop ∧
        ∀ g : E →L[ℝ] ℝ,
          Filter.Tendsto (fun n => g (uExt (t n))) Filter.atTop (nhds (g z))) →
        z ∈ argmin f) :
      ∃ z ∈ argmin f,
        Filter.Tendsto (fun t => toWeakSpace ℝ E (u t)) Filter.atTop
          (nhds (toWeakSpace ℝ E z)) := by
    obtain ⟨z, hz, hzfun⟩ :=
      opial_lemma_continuous_weak uExt (argmin f) ⟨z₀, hz₀⟩ hdistExt hcluster
    have hzweak : Filter.Tendsto (fun t => toWeakSpace ℝ E (uExt t))
        Filter.atTop (nhds (toWeakSpace ℝ E z)) := by
      apply (weakConvergence_iff_forall_tendsto_inner_right uExt z).2
      intro y
      simpa [real_inner_comm] using hzfun (innerSL ℝ y)
    refine ⟨z, hz, (hzweak.comp hcoe).congr' ?_⟩
    exact Filter.Eventually.of_forall fun t => congrArg (toWeakSpace ℝ E) (hagree t)
  have hzero_min_of_even (heven : ∀ x : E, f (-x) = f x) :
      (0 : E) ∈ argmin f := by
    have hzero_le : ∀ x : E, f 0 ≤ f x := by
      intro x
      by_cases hxtop : f x = ⊤
      · simp [hxtop]
      · have hxdom : x ∈ ERealFunction.dom f :=
          ERealFunction.mem_dom_iff_ne_top.2 hxtop
        have hnegdom : -x ∈ ERealFunction.dom f :=
          ERealFunction.mem_dom_iff_ne_top.2 (by simpa [heven x] using hxtop)
        have hmid := (ERealFunction.convex_epigraph_iff_jensen_on_dom f).1 hconvex
          hxdom hnegdom (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        have hzero : (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • (-x) = 0 := by
          module
        rw [hzero, heven x] at hmid
        rw [← EReal.coe_toReal hxtop (hproper.1 x)] at hmid ⊢
        have haverage :
            ((1 / 2 : ℝ) : EReal) * ((f x).toReal : EReal) +
                ((1 - 1 / 2 : ℝ) : EReal) * ((f x).toReal : EReal) =
              ((f x).toReal : EReal) := by
          rw [← EReal.coe_mul]
          rw [← EReal.coe_mul]
          rw [← EReal.coe_add]
          congr 1
          ring
        rw [haverage] at hmid
        exact hmid
    rw [argmin, argminOn]
    refine ⟨Set.mem_univ 0, le_antisymm ?_ ?_⟩
    · apply le_sInf
      rintro _ ⟨x, _, rfl⟩
      exact hzero_le x
    · exact sInf_le ⟨0, Set.mem_univ 0, rfl⟩
  have hnorm_tendsto_of_even (heven : ∀ x : E, f (-x) = f x) :
      ∃ l : ℝ, Filter.Tendsto (fun t => ‖u t‖) Filter.atTop (nhds l) := by
    simpa using hdist 0 (hzero_min_of_even heven)
  have henergy : ∀ s t : ℝ, 0 < s → s ≤ t → f (uExt t) ≤ f (uExt s) := by
    intro s t hs hst
    exact bruck_energy_antitone f hproper hlsc hconvex uExt
      (fun r hr => (subgradient_flow_value_ne_top_ne_bot f hproper u uExt hagree hdom hr).1)
      hLip hAE hs hst
  have hzmin (x : E) : f z₀ ≤ f x := by
    rw [hz₀.2]
    exact sInf_le ⟨x, by simp, rfl⟩
  have hzfin : f z₀ ≠ ⊤ := by
    obtain ⟨x, hx⟩ := hproper.2
    exact ne_of_lt ((hzmin x).trans_lt (by simpa [ERealFunction.dom] using hx))
  have hlevel (c : ℝ) (hc : f z₀ < (c : EReal)) :
      ∀ᶠ r in Filter.atTop, f (uExt r) ≤ (c : EReal) := by
    suffices ∃ r : ℝ, 0 < r ∧ f (uExt r) ≤ (c : EReal) by
      obtain ⟨r, hr, hrc⟩ := this
      filter_upwards [Filter.eventually_ge_atTop r] with t ht
      exact (henergy r t hr ht).trans hrc
    by_contra! hno
    let gap : ℝ := c - (f z₀).toReal
    have hgap : 0 < gap := by
      have h : (f z₀).toReal < c := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hzfin (hproper.1 z₀)]
        exact hc
      exact sub_pos.mpr h
    let g : ℝ → ℝ := fun r => ‖uExt r - z₀‖ ^ 2 / 2 + gap * r
    let T : ℝ := max 1 (g 1 / gap + 1)
    have hT : 1 ≤ T := le_max_left _ _
    obtain ⟨K, hK⟩ := hLip 1 zero_lt_one
    have hAC : AbsolutelyContinuousOnInterval uExt 1 T := by
      apply (hK.mono ?_).absolutelyContinuousOnInterval
      rw [Set.uIcc_of_le hT]
      exact fun _ hr => hr.1
    have hid : LipschitzOnWith 1 (fun r : ℝ => r) (Set.uIcc 1 T) := by
      intro x hx y hy
      simp
    have hlin : AbsolutelyContinuousOnInterval (fun r : ℝ => gap * r) 1 T :=
      hid.absolutelyContinuousOnInterval.const_mul gap
    have hg : AbsolutelyContinuousOnInterval g 1 T :=
      (bruck_sqdist_half_absolutelyContinuousOnInterval (z := z₀) hAC).add hlin
    have hderiv : ∀ᵐ r ∂MeasureTheory.volume, r ∈ Set.Icc (1 : ℝ) T → deriv g r ≤ 0 := by
      filter_upwards [bruck_ae_differentiable_on_Icc (t := T) hK,
        bruck_support_inequality_ae f hproper hconvex u uExt hagree hdom hAE z₀ hz₀]
        with r hrDiff hrSupport hr
      have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
      have hrfin := (subgradient_flow_value_ne_top_ne_bot f hproper u uExt hagree hdom hrpos).1
      have hreal : c < (f (uExt r)).toReal := by
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hrfin (hproper.1 _)]
        exact hno r hrpos
      have hq := (hrDiff hr).hasDerivAt.sub_const z₀ |>.norm_sq |>.div_const (2 : ℝ)
      have hgDeriv := (hq.add ((hasDerivAt_id r).const_mul gap)).deriv
      change deriv g r = _ at hgDeriv
      rw [hgDeriv, mul_one, real_inner_comm]
      have hsupp := hrSupport hrpos
      dsimp [gap]
      nlinarith
    have hgT := bruck_ac_le_of_ae_deriv_nonpos hT hg hderiv
    have hlarge : g 1 / gap + 1 ≤ T := le_max_right _ _
    have hmul := (div_le_iff₀ hgap).1 (show g 1 / gap ≤ T - 1 by linarith)
    change ‖uExt T - z₀‖ ^ 2 / 2 + gap * T ≤ g 1 at hgT
    nlinarith [sq_nonneg ‖uExt T - z₀‖]
  have hcluster : ∀ z : E, (∃ t : ℕ → ℝ,
      Filter.Tendsto t Filter.atTop Filter.atTop ∧
      ∀ g : E →L[ℝ] ℝ,
        Filter.Tendsto (fun n => g (uExt (t n))) Filter.atTop (nhds (g z))) →
      z ∈ argmin f := by
    rintro z ⟨t, ht, hfun⟩
    have hweak : Filter.Tendsto (fun n => toWeakSpace ℝ E (uExt (t n))) Filter.atTop
        (nhds (toWeakSpace ℝ E z)) := by
      apply (weakConvergence_iff_forall_tendsto_inner_right (fun n => uExt (t n)) z).2
      intro y
      simpa [real_inner_comm] using hfun (innerSL ℝ y)
    have hzle : f z ≤ f z₀ := by
      by_contra! hlt
      obtain ⟨c, hzc, hcz⟩ := EReal.exists_between_coe_real hlt
      let C : Set E := {x | f x ≤ (c : EReal)}
      have hCclosed : IsClosed C := hlsc.isClosed_preimage c
      have hCconvex : Convex ℝ C := by
        intro x hx y hy a b ha hb hab
        have h := hconvex (show (x, c) ∈ ERealFunction.epigraph f from hx)
          (show (y, c) ∈ ERealFunction.epigraph f from hy) ha hb hab
        change f (a • x + b • y) ≤ ((a * c + b * c : ℝ) : EReal) at h
        have hs : a * c + b * c = c := by linear_combination c * hab
        rw [hs] at h
        exact h
      have hweakClosed := (isClosed_iff_weak_image_isClosed_of_convex hCconvex).1 hCclosed
      obtain ⟨x, hx, hxz⟩ := hweakClosed.mem_of_tendsto hweak (by
        filter_upwards [ht.eventually (hlevel c hzc)] with n hn
        exact ⟨uExt (t n), hn, rfl⟩)
      exact (not_le_of_gt hcz) (by simpa only [(toWeakSpace ℝ E).injective hxz] using hx)
    exact ⟨Set.mem_univ z, (hzle.antisymm (hzmin z)).trans hz₀.2⟩
  obtain ⟨z, hz, hzweak⟩ := hweak_of_cluster_minimizing hcluster
  refine ⟨z, hz, hzweak, ?_⟩
  intro heven
  by_cases hfin : Nonempty (FiniteDimensional ℝ E)
  · letI : FiniteDimensional ℝ E := hfin.some
    let b := Module.Basis.ofVectorSpace ℝ E
    have hcoords : Continuous fun x : WeakSpace ℝ E ↦
        b.equivFun ((toWeakSpace ℝ E).symm x) := by
      rw [continuous_pi_iff]
      intro i
      let g : E →L[ℝ] ℝ :=
        ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
      simpa [Module.Basis.equivFun_apply, g] using
        (WeakBilin.eval_continuous ((topDualPairing ℝ E).flip) g)
    have hsymm : Continuous b.equivFun.symm := b.equivFunL.symm.continuous
    have hweak_symm : Continuous
        ((toWeakSpace ℝ E).symm : WeakSpace ℝ E → E) := by
      have hcomp :
          (fun x : WeakSpace ℝ E ↦
            b.equivFun.symm (b.equivFun ((toWeakSpace ℝ E).symm x))) =
            ((toWeakSpace ℝ E).symm : WeakSpace ℝ E → E) := by
        funext x
        exact b.equivFun.symm_apply_apply _
      rw [← hcomp]
      exact hsymm.comp hcoords
    have hstrong := (hweak_symm.tendsto (toWeakSpace ℝ E z)).comp hzweak
    simpa only [LinearEquiv.symm_apply_apply] using hstrong
  · apply bruck_strong_of_sum_bound u z hzweak (hnorm_tendsto_of_even heven)
    intro s t hs hst
    rw [← hagree s, ← hagree t]
    exact bruck_even_sum_bound f hproper hconvex u uExt hagree hdom hLip hAE henergy heven hs hst

end Alvarez2002
end

namespace Alvarez2002

open ERealFunction

/-- ∀-form minimizer, matching the real-valued `Alvarez2002.argmin` of the
second-order paper's `ext_def_1` (not importable here, see above). -/
private def argmin_any {X E : Type*} [LE E] (f : X → E) : Set X := {z | ∀ y, f z ≤ f y}

/-- ∀-form restricted minimizer, matching `Alvarez2002.argminOn` of the
second-order paper's `ext_def_1`. -/
private def argminOn_any {X E : Type*} [LE E] (C : Set X) (f : X → E) : Set X :=
  {z | z ∈ C ∧ ∀ y ∈ C, f z ≤ f y}

-- Keep the intended ∀-form meaning for the statements of this file.
local notation "argmin" => argmin_any
local notation "argminOn" => argminOn_any

/-- The ∀-form minimizer agrees with the generic (`sInf`-based) minimizer of
`Alvarez2002.ext_def_1` on complete linear orders (e.g. `EReal`). -/
private theorem forall_min_of_mem_argmin {X E : Type*} [CompleteLinearOrder E]
    (f : X → E) {z : X} (hz : z ∈ Alvarez2002.argmin f) : ∀ y, f z ≤ f y := by
  rw [Alvarez2002.argmin, Alvarez2002.argminOn] at hz
  intro y
  exact hz.2.symm ▸ sInf_le (Set.mem_image_of_mem _ (Set.mem_univ y))

/-- The converse of `forall_min_of_mem_argmin`. -/
private theorem mem_argmin_of_forall {X E : Type*} [CompleteLinearOrder E]
    (f : X → E) {z : X} (hz : ∀ y, f z ≤ f y) : z ∈ Alvarez2002.argmin f := by
  rw [Alvarez2002.argmin, Alvarez2002.argminOn]
  refine ⟨Set.mem_univ z, ?_⟩
  apply le_antisymm
  · exact le_sInf (by intro b hb; rcases hb with ⟨y, hy, rfl⟩; exact hz y)
  · exact sInf_le (Set.mem_image_of_mem _ (Set.mem_univ z))

/-- Bruck's strong-convergence theorem for an even convex gradient flow. -/
theorem bruck_strong_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (E : H → ℝ) (X : ℝ → H) (M : Set H)
    (hconvex : ConvexOn ℝ Set.univ E) (heven : ∀ x, E (-x) = E x)
    (hmin : M = argmin E) (hM : M.Nonempty)
    (hproper : ERealFunction.IsProper fun x => (E x : EReal))
    (hlsc : LowerSemicontinuous fun x => (E x : EReal))
    (hconvexEpi : Convex ℝ (ERealFunction.epigraph fun x => (E x : EReal)))
    (hsol : ∃ uExt : ℝ → H,
      (∀ t : Set.Ici (0 : ℝ), uExt t = X t) ∧
      (∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → (E (X t) : EReal) ≠ ⊤) ∧
      (∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K uExt (Set.Ici δ)) ∧
      ContinuousOn uExt (Set.Ici 0) ∧
      ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
        0 ≤ t → -deriv uExt t ∈ subdifferential (fun x => (E x : EReal)) (uExt t)) :
    ∃ m ∈ M, Filter.Tendsto X Filter.atTop (nhds m) := by
  rcases hM with ⟨z, hzM⟩
  rw [hmin] at hzM
  have hminEreal : ∃ z : H, z ∈ argmin (fun x => (E x : EReal)) := by
    refine ⟨z, ?_⟩
    intro y
    exact EReal.coe_le_coe (hzM y)
  have hminEreal' : ∃ z : H, z ∈ Alvarez2002.argmin (fun x => (E x : EReal)) := by
    rcases hminEreal with ⟨w, hw⟩
    exact ⟨w, mem_argmin_of_forall (fun x => (E x : EReal)) hw⟩
  let u : Set.Ici (0 : ℝ) → H := fun t => X t
  have hsol' : ∃ uExt : ℝ → H,
      (∀ t : Set.Ici (0 : ℝ), uExt t = u t) ∧
      (∀ t : Set.Ici (0 : ℝ), (0 : ℝ) < t → (E (u t) : EReal) ≠ ⊤) ∧
      (∀ δ : ℝ, 0 < δ → ∃ K : NNReal, LipschitzOnWith K uExt (Set.Ici δ)) ∧
      ContinuousOn uExt (Set.Ici 0) ∧
      ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
        0 ≤ t → -deriv uExt t ∈ subdifferential (fun x => (E x : EReal)) (uExt t) := by
    simpa [u] using hsol
  rcases bruck_subgradient_flow_convergence (E := H) (fun x => (E x : EReal))
      hproper hlsc hconvexEpi u hminEreal' hsol' with ⟨m, hm, _, hstrong⟩
  have hevenEreal : ∀ x : H, (E (-x) : EReal) = (E x : EReal) := by
    intro x
    exact congrArg (fun r : ℝ => (r : EReal)) (heven x)
  have hu : Filter.Tendsto u Filter.atTop (nhds m) := hstrong hevenEreal
  have hmReal : m ∈ argmin E := by
    intro y
    exact EReal.coe_le_coe_iff.mp (forall_min_of_mem_argmin (fun x => (E x : EReal)) hm y)
  have hmM : m ∈ M := by
    rw [hmin]
    exact hmReal
  have hX : Filter.Tendsto X Filter.atTop (nhds m) := by
    have hg : Filter.Tendsto (fun t : ℝ =>
        (⟨max t (0 : ℝ), le_max_right t (0 : ℝ)⟩ : Set.Ici (0 : ℝ)))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro a
      refine Filter.eventually_atTop.2 ⟨(max (a : ℝ) (0 : ℝ) : ℝ), ?_⟩
      intro t ht
      change (a : ℝ) ≤ (max t (0 : ℝ) : ℝ)
      exact le_trans (le_trans (le_max_left (a : ℝ) (0 : ℝ)) ht) (le_max_left t (0 : ℝ))
    have hcomp : Filter.Tendsto
        (fun t : ℝ => X (⟨max t (0 : ℝ), le_max_right t (0 : ℝ)⟩ : Set.Ici (0 : ℝ)))
        Filter.atTop (nhds m) := hu.comp hg
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hmax : max t (0 : ℝ) = t := max_eq_left (le_of_lt ht)
    simp [u, hmax]
  exact ⟨m, hmM, hX⟩

end Alvarez2002
