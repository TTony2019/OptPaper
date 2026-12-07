import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_4

private theorem energy_hasDerivWithinAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {t₀ t : ℝ}
    {p q r : ℝ → ℝ} {x : ℝ → H} {Phi : H → ℝ}
    (ht : t₀ ≤ t) (hr : 0 < r t)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀)) (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hx : IsGeneralSecondOrderGradientTrajectory t₀ p q r Phi x) :
    let I := Set.Ici t₀
    let v := derivWithin x I
    HasDerivWithinAt (fun s => (1 / 2 : ℝ) * (p s / r s) * ‖v s‖ ^ 2 + Phi (x s))
      (-(2 * q t * r t - derivWithin p I t * r t + p t * derivWithin r I t) /
        (2 * r t ^ 2) * ‖v t‖ ^ 2) I t := by
  intro I v
  obtain ⟨_, _, _, hxC2, _, hODE⟩ := hx
  obtain ⟨hPhi, heq⟩ := hODE t ht
  have hp' := (hpC1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hr' := (hrC1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hx' := (hxC2.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hvC1 : ContDiffOn ℝ 1 v I := hxC2.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
  have hv' := (hvC1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hratio := hp'.div hr' hr.ne'
  have hkin := (hratio.const_mul (1 / 2 : ℝ)).mul hv'.norm_sq
  have hpot : HasDerivWithinAt (fun s => Phi (x s))
      (inner ℝ (gradient Phi (x t)) (v t)) I t := by
    rw [inner_gradient_left hPhi]
    exact hPhi.hasFDerivAt.comp_hasDerivWithinAt t hx'
  convert hkin.add hpot using 1
  have hinner : p t * inner ℝ (derivWithin v I t) (v t) +
      q t * ‖v t‖ ^ 2 + r t * inner ℝ (gradient Phi (x t)) (v t) = 0 := by
    change p t • derivWithin v I t + q t • v t + r t • gradient Phi (x t) = 0 at heq
    have := congrArg (fun z : H => inner ℝ z (v t)) heq
    simpa [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      mul_assoc, mul_left_comm, mul_comm] using this
  have hinner' : p t * inner ℝ (v t) (derivWithin v I t) +
      q t * ‖v t‖ ^ 2 + r t * inner ℝ (gradient Phi (x t)) (v t) = 0 := by
    simpa [real_inner_comm] using hinner
  dsimp at ⊢
  field_simp [hr.ne']
  ring_nf at hinner' ⊢
  nlinarith [hinner']

/-- The energy and convergence conclusions of Proposition 5.2 for a given forward solution. -/
theorem prop_11 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (p q r : ℝ → ℝ) (Phi : H → ℝ) (x : ℝ → H)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀)) (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hcoeff : ∀ t ≥ t₀,
      0 ≤ 2 * q t * r t - derivWithin p (Set.Ici t₀) t * r t + p t * derivWithin r (Set.Ici t₀) t)
    (hPhi : BddBelow (Set.range Phi))
    (hx : IsGeneralSecondOrderGradientTrajectory t₀ p q r Phi x) :
    let I := Set.Ici t₀
    let v := derivWithin x I
    let W := fun t => (1 / 2 : ℝ) * (p t / r t) * ‖v t‖ ^ 2 + Phi (x t)
    let dissipation := fun t =>
      -(2 * q t * r t - derivWithin p I t * r t + p t * derivWithin r I t) /
        (2 * r t ^ 2) * ‖v t‖ ^ 2
    (∀ t ∈ I, derivWithin W I t = dissipation t ∧ dissipation t ≤ 0) ∧
    (MeasureTheory.IntegrableOn (fun t => Real.sqrt (r t / p t)) I →
      MeasureTheory.IntegrableOn (fun t => ‖v t‖) I ∧
        ∃ l, Filter.Tendsto x Filter.atTop (nhds l)) := by
  intro I v W dissipation
  have hxC2 : ContDiffOn ℝ 2 x I := hx.2.2.2.1
  have hWderiv : ∀ t ∈ I, HasDerivWithinAt W (dissipation t) I t :=
    fun t ht => energy_hasDerivWithinAt ht (hpos t ht).2 hpC1 hrC1 hx
  have hsign : ∀ t ∈ I, dissipation t ≤ 0 := by
    intro t ht
    have hden : 0 < 2 * r t ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos (hpos t ht).2)
    dsimp [dissipation]
    rw [neg_div]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (hcoeff t ht) hden.le)) (sq_nonneg _)
  constructor
  · intro t ht
    exact ⟨(hWderiv t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht), hsign t ht⟩
  · intro hsqrt
    have hcont : ContinuousOn W I := fun t ht => (hWderiv t ht).continuousWithinAt
    have hanti : AntitoneOn W I := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) hcont
      · intro t ht
        exact (hWderiv t (interior_subset ht)).mono interior_subset
      · intro t ht
        exact hsign t (interior_subset ht)
    rcases hPhi with ⟨m, hm⟩
    have hkin_nonneg : ∀ t ≥ t₀, 0 ≤ (1 / 2 : ℝ) * (p t / r t) * ‖v t‖ ^ 2 := by
      intro t ht
      exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (div_pos (hpos t ht).1 (hpos t ht).2)))
        (sq_nonneg _)
    have hkin_bound : ∀ t ≥ t₀,
        (1 / 2 : ℝ) * (p t / r t) * ‖v t‖ ^ 2 ≤ W t₀ - m := by
      intro t ht
      have hmono := hanti (Set.mem_Ici.mpr (le_rfl : t₀ ≤ t₀)) (Set.mem_Ici.mpr ht) ht
      have hphi : m ≤ Phi (x t) := hm ⟨x t, rfl⟩
      dsimp [W] at hmono ⊢
      linarith
    have hgap : 0 ≤ W t₀ - m := by
      have := hkin_bound t₀ le_rfl
      exact le_trans (hkin_nonneg t₀ le_rfl) this
    let C : ℝ := Real.sqrt (2 * (W t₀ - m))
    have hC : 0 ≤ C := Real.sqrt_nonneg _
    have hdom : ∀ t ≥ t₀, ‖v t‖ ≤ C * Real.sqrt (r t / p t) := by
      intro t ht
      have hscale : 0 ≤ 2 * r t / p t := by
        exact (div_pos (mul_pos (by norm_num) (hpos t ht).2) (hpos t ht).1).le
      have hscaled := mul_le_mul_of_nonneg_left (hkin_bound t ht) hscale
      have hvelsq : ‖v t‖ ^ 2 ≤ 2 * (W t₀ - m) * (r t / p t) := by
        convert hscaled using 1 <;> field_simp [(hpos t ht).1.ne', (hpos t ht).2.ne']
      have hratio : 0 ≤ r t / p t := (div_pos (hpos t ht).2 (hpos t ht).1).le
      have hC_sq : C ^ 2 = 2 * (W t₀ - m) := by
        dsimp [C]
        exact Real.sq_sqrt (by linarith)
      have hsqrt_sq : Real.sqrt (r t / p t) ^ 2 = r t / p t := Real.sq_sqrt hratio
      have htarget : ‖v t‖ ^ 2 ≤ (C * Real.sqrt (r t / p t)) ^ 2 := by
        rw [mul_pow, hC_sq, hsqrt_sq]
        exact hvelsq
      have hright : 0 ≤ C * Real.sqrt (r t / p t) :=
        mul_nonneg hC (Real.sqrt_nonneg _)
      nlinarith [norm_nonneg (v t)]
    have hmajor : MeasureTheory.IntegrableOn (fun t => C * Real.sqrt (r t / p t)) (Set.Ici t₀) :=
      hsqrt.const_mul C
    have hvC1 : ContDiffOn ℝ 1 v I := hxC2.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
    have hnormint : MeasureTheory.IntegrableOn (fun t => ‖v t‖) I := by
      refine hmajor.mono' (hvC1.continuousOn.norm.aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      simpa using hdom t ht
    refine ⟨hnormint, Filter.atTop.limUnder x, ?_⟩
    have hvecint : MeasureTheory.IntegrableOn v I := by
      refine hnormint.mono' (hvC1.continuousOn.aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards with t
      rfl
    exact MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      (f := x) (f' := v) (a := t₀)
      (fun t ht => by
        have hlt : t₀ < t := ht
        exact ((hxC2.differentiableOn (by norm_num) t
          (Set.mem_Ici.mpr hlt.le)).hasDerivWithinAt).hasDerivAt (Ici_mem_nhds hlt))
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hvecint)
