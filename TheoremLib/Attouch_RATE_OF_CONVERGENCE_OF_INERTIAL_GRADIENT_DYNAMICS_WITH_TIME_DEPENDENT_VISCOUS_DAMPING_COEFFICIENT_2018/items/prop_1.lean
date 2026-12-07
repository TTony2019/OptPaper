import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_3
import Foundation.Hilbert.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Tactic

recall cauchy_schwarz_and_eq_iff_linearly_dependent_pair

private theorem minimumValue_le (Φ : H → ℝ) (z y : H)
    (hz : Φ z = sInf (Set.range Φ)) (hmin : ∀ w, Φ z ≤ Φ w) : sInf (Set.range Φ) ≤ Φ y := by
  rw [← hz]
  exact hmin y

private theorem globalEnergy_hasDerivAt_of_IGS
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → ℝ) (hmin : ∃ z, ∀ y, Φ z ≤ Φ y)
    (x v a : ℝ → H) (γ : ℝ → ℝ) (gradΦ : H → H) (s : ℝ)
    (hgrad : HasGradientAt Φ (gradΦ (x s)) (x s))
    (hx1 : HasDerivAt x (v s) s)
    (hx2 : HasDerivAt v (a s) s)
    (hode : a s + γ s • v s + gradΦ (x s) = 0) :
    HasDerivAt (fun u => Φ (x u) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v u‖ ^ 2)
      (-γ s * ‖v s‖ ^ 2) s := by
  have hpot : HasDerivAt (fun u => Φ (x u))
      (inner ℝ (gradΦ (x s)) (v s)) s := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad.hasFDerivAt.comp_hasDerivAt s hx1
  have hkin : HasDerivAt (fun u => (1 / 2 : ℝ) * ‖v u‖ ^ 2)
      (inner ℝ (v s) (a s)) s := by
    have hnorm : HasDerivAt (fun u => ‖v u‖ ^ 2)
        (2 * inner ℝ (v s) (a s)) s := hx2.norm_sq
    convert (hnorm.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have henergy := (hpot.sub_const (minimumValue Φ hmin)).add hkin
  have hode_inner := congrArg (fun z => inner ℝ (v s) z) hode
  have hscalar : inner ℝ (gradΦ (x s)) (v s) +
      inner ℝ (v s) (a s) = -γ s * ‖v s‖ ^ 2 := by
    dsimp at hode_inner
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_zero_right] at hode_inner
    rw [real_inner_self_eq_norm_sq] at hode_inner
    rw [real_inner_comm (gradΦ (x s)) (v s)] at hode_inner
    linarith
  simpa [hscalar] using henergy

/-- Energy continuity up to the initial time and dissipation in the interior.
The scalar expression is the total expression underlying `globalEnergy`. -/
private lemma globalEnergy_regularity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (Φ : H → ℝ) (hmin : ∃ z, ∀ y, Φ z ≤ Φ y)
    (x v a : ℝ → H) (γ : ℝ → ℝ) (gradΦ : H → H)
    (hΦ : ContDiff ℝ 1 Φ)
    (hvel : ∀ s, t₀ ≤ s → HasDerivWithinAt x (v s) (Set.Ici t₀) s)
    (hacc : ∀ s, t₀ ≤ s → HasDerivWithinAt v (a s) (Set.Ici t₀) s)
    (hgrad : ∀ s, t₀ ≤ s → HasGradientAt Φ (gradΦ (x s)) (x s))
    (hode : ∀ s, t₀ ≤ s → a s + γ s • v s + gradΦ (x s) = 0) :
    ContinuousOn (fun u => Φ (x u) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v u‖ ^ 2)
      (Set.Ici t₀) ∧
    ∀ s, t₀ < s →
      HasDerivAt (fun u => Φ (x u) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v u‖ ^ 2)
        (-γ s * ‖v s‖ ^ 2) s := by
  have hxcont : ContinuousOn x (Set.Ici t₀) :=
    fun s hs => (hvel s hs).continuousWithinAt
  have hvcont : ContinuousOn v (Set.Ici t₀) :=
    fun s hs => (hacc s hs).continuousWithinAt
  constructor
  · exact ((hΦ.continuous.comp_continuousOn hxcont).sub continuousOn_const).add
      ((hvcont.norm.pow 2).const_mul (1 / 2 : ℝ))
  · intro s hs
    exact globalEnergy_hasDerivAt_of_IGS Φ hmin x v a γ gradΦ s
      (hgrad s hs.le)
      ((hvel s hs.le).hasDerivAt (Ici_mem_nhds hs))
      ((hacc s hs.le).hasDerivAt (Ici_mem_nhds hs)) (hode s hs.le)

/-- The potential gap from an attained global minimum is nonnegative. -/
private lemma potential_gap_nonneg {H : Type*} (Φ : H → ℝ)
    (hmin : ∃ z, ∀ y, Φ z ≤ Φ y) (y : H) :
    0 ≤ Φ y - minimumValue Φ hmin := by
  exact sub_nonneg.mpr (hmin.choose_spec y)

/-- The integrating-factor product is continuous on compact time intervals;
its interior derivative is the nonnegative weighted potential gap. -/
private lemma integratingFactor_product_regularity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (Φ : H → ℝ) (hmin : ∃ z, ∀ y, Φ z ≤ Φ y)
    (x v : ℝ → H) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγ_nonneg : ∀ s, t₀ ≤ s → 0 ≤ γ s)
    (hEcont : ContinuousOn
      (fun u => Φ (x u) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v u‖ ^ 2) (Set.Ici t₀))
    (hEderiv : ∀ s, t₀ < s → HasDerivAt
      (fun u => Φ (x u) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v u‖ ^ 2)
      (-γ s * ‖v s‖ ^ 2) s)
    (T : ℝ) (hT : t₀ ≤ T) :
    ContinuousOn (fun u => Real.exp (2 * ∫ r in t₀..u, γ r) *
      (Φ (x u) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v u‖ ^ 2)) (Set.Icc t₀ T) ∧
    ∀ s ∈ Set.Ioo t₀ T,
      HasDerivAt (fun u => Real.exp (2 * ∫ r in t₀..u, γ r) *
        (Φ (x u) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v u‖ ^ 2))
        (Real.exp (2 * ∫ r in t₀..s, γ r) * 2 * γ s *
          (Φ (x s) - minimumValue Φ hmin)) s ∧
      0 ≤ Real.exp (2 * ∫ r in t₀..s, γ r) * 2 * γ s *
        (Φ (x s) - minimumValue Φ hmin) := by
  let I : ℝ → ℝ := fun u => ∫ r in t₀..u, γ r
  let P : ℝ → ℝ := fun u => Real.exp (2 * I u)
  let W : ℝ → ℝ := fun u => Φ (x u) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v u‖ ^ 2
  have hγint : IntervalIntegrable γ MeasureTheory.volume t₀ T := by
    have hu : ContinuousOn γ (Set.uIcc t₀ T) := by
      rw [Set.uIcc_of_le hT]
      exact hγ.mono fun _ hs => hs.1
    exact hu.intervalIntegrable
  have hIcont : ContinuousOn I (Set.Icc t₀ T) := by
    have hac := hγint.absolutelyContinuousOnInterval_intervalIntegral
      (show t₀ ∈ Set.uIcc t₀ T by simp only [Set.left_mem_uIcc])
    simpa [I, Set.uIcc_of_le hT] using hac.continuousOn
  have hPcont : ContinuousOn P (Set.Icc t₀ T) := by
    simpa [P, Function.comp_def] using
      Real.continuous_exp.continuousOn.comp (hIcont.const_mul 2)
        (Set.mapsTo_univ _ _)
  constructor
  · exact hPcont.mul (hEcont.mono fun _ hs => hs.1)
  · intro s hs
    have hγat : ContinuousAt γ s := hγ.continuousAt (Ici_mem_nhds hs.1)
    have hγints : IntervalIntegrable γ MeasureTheory.volume t₀ s :=
      hγint.mono_set (by
        rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le hT]
        intro y hy
        exact ⟨hy.1, le_trans hy.2 hs.2.le⟩)
    have hγmeas : StronglyMeasurableAtFilter γ (nhds s) MeasureTheory.volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun y hy => hγ.continuousAt (Ici_mem_nhds hy)) s hs.1
    have hIderiv : HasDerivAt I (γ s) s := by
      exact intervalIntegral.integral_hasDerivAt_right hγints hγmeas hγat
    have hPderiv : HasDerivAt P (2 * γ s * P s) s := by
      simpa [P, mul_assoc, mul_left_comm, mul_comm] using (hIderiv.const_mul 2).exp
    constructor
    · convert hPderiv.mul (hEderiv s hs.1) using 1 <;> dsimp [P, W] <;> ring
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by norm_num))
          (hγ_nonneg s hs.1.le)) (potential_gap_nonneg Φ hmin (x s))

/-- Proposition 1: the global energy has the integrating-factor lower bound. -/
theorem globalEnergy_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (Φ : H → ℝ) (x v a : ℝ → H) (γ : ℝ → ℝ) (gradΦ : H → H)
    (hΦ : ContDiff ℝ 1 Φ) (hmin : ∃ z, ∀ y, Φ z ≤ Φ y)
    (hgrad : ∀ s, t₀ ≤ s → HasGradientAt Φ (gradΦ (x s)) (x s))
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγ_nonneg : ∀ s, t₀ ≤ s → 0 ≤ γ s)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀))
    (hvel : ∀ s, t₀ ≤ s → HasDerivWithinAt x (v s) (Set.Ici t₀) s)
    (hacc : ∀ s, t₀ ≤ s → HasDerivWithinAt v (a s) (Set.Ici t₀) s)
    (hode : ∀ s, t₀ ≤ s → a s + γ s • v s + gradΦ (x s) = 0)
    (t : ℝ) (ht : t₀ ≤ t) :
    globalEnergy t₀ Φ hmin x v hvel t ht ≥
      globalEnergy t₀ Φ hmin x v hvel t₀ le_rfl *
        Real.exp (-2 * ∫ s in t₀..t, γ s) := by
  by_cases hEq : t = t₀
  · subst t
    simp
  have ht' : t₀ < t := lt_of_le_of_ne ht (Ne.symm hEq)
  let I : ℝ → ℝ := fun u => ∫ r in t₀..u, γ r
  let P : ℝ → ℝ := fun u => Real.exp (2 * I u)
  let W : ℝ → ℝ := fun u => Φ (x u) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v u‖ ^ 2
  have hE := globalEnergy_regularity t₀ Φ hmin x v a γ gradΦ hΦ hvel hacc hgrad hode
  have hF := integratingFactor_product_regularity t₀ Φ hmin x v γ hγ hγ_nonneg
    hE.1 hE.2 t ht
  have hFcont : ContinuousOn (fun u => P u * W u) (Set.Icc t₀ t) := hF.1
  have hderiv_nonneg : ∀ s ∈ interior (Set.Icc t₀ t),
      0 ≤ deriv (fun u => P u * W u) s := by
    intro s hs
    have hs' : s ∈ Set.Ioo t₀ t := by simpa using hs
    have hFs := hF.2 s hs'
    change 0 ≤ deriv
      (fun u => Real.exp (2 * ∫ r in t₀..u, γ r) *
        (Φ (x u) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v u‖ ^ 2)) s
    rw [hFs.1.deriv]
    exact hFs.2
  have hFdiff : DifferentiableOn ℝ (fun u => P u * W u) (interior (Set.Icc t₀ t)) := by
    intro s hs
    have hs' : s ∈ Set.Ioo t₀ t := by simpa using hs
    exact (hF.2 s hs').1.differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₀ t) hFcont hFdiff hderiv_nonneg
  have hprod : P t₀ * W t₀ ≤ P t * W t :=
    hmono (by exact ⟨le_rfl, ht⟩) (by exact ⟨ht, le_rfl⟩) ht
  have hprod' : W t₀ ≤ P t * W t := by simpa [P, I] using hprod
  apply le_of_mul_le_mul_left _ (Real.exp_pos (2 * ∫ s in t₀..t, γ s))
  calc
    Real.exp (2 * ∫ s in t₀..t, γ s) *
        (globalEnergy t₀ Φ hmin x v hvel t₀ le_rfl * Real.exp (-2 * ∫ s in t₀..t, γ s)) =
        globalEnergy t₀ Φ hmin x v hvel t₀ le_rfl := by
          calc
            Real.exp (2 * ∫ s in t₀..t, γ s) *
                (globalEnergy t₀ Φ hmin x v hvel t₀ le_rfl * Real.exp (-2 * ∫ s in t₀..t, γ s)) =
                Real.exp (2 * ∫ s in t₀..t, γ s) * globalEnergy t₀ Φ hmin x v hvel t₀ le_rfl *
                  Real.exp (-2 * ∫ s in t₀..t, γ s) := by ring
            _ = globalEnergy t₀ Φ hmin x v hvel t₀ le_rfl *
                  (Real.exp (2 * ∫ s in t₀..t, γ s) *
                    Real.exp (-2 * ∫ s in t₀..t, γ s)) := by ring
            _ = globalEnergy t₀ Φ hmin x v hvel t₀ le_rfl := by
              have hexp : Real.exp (2 * ∫ s in t₀..t, γ s) *
                  Real.exp (-2 * ∫ s in t₀..t, γ s) = 1 := by
                rw [← Real.exp_add]
                convert Real.exp_zero using 1 <;> ring
              rw [hexp]
              ring
    _ ≤ Real.exp (2 * ∫ s in t₀..t, γ s) * globalEnergy t₀ Φ hmin x v hvel t ht := hprod'
