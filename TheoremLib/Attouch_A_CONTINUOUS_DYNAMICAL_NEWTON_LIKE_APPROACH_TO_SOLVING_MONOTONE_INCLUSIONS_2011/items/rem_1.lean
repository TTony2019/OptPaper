import Mathlib.Tactic
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.thm_1

namespace AttouchSvaiter2011

private theorem local_lipschitz_inv {lambda : ℝ → ℝ}
    (hlambda : ∀ t, 0 ≤ t → 0 < lambda t)
    (hLip : ∀ b, 0 < b → ∃ L, ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b →
      |lambda t - lambda s| ≤ L * |t - s|) :
    ∀ b, 0 < b → ∃ L, ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b →
      |(lambda t)⁻¹ - (lambda s)⁻¹| ≤ L * |t - s| := by
  intro b hb
  rcases hLip b hb with ⟨A, hA⟩
  have hA0 : 0 ≤ A := by
    have h := hA 0 b (by simp [hb.le]) (by simp [hb.le])
    have hbabs : |b - 0| = b := by simp [abs_of_pos hb]
    rw [hbabs] at h
    nlinarith [abs_nonneg (lambda b - lambda 0)]
  have hLipOn : LipschitzOnWith A.toNNReal lambda (Set.Icc 0 b) := by
    apply LipschitzOnWith.of_dist_le'
    intro s hs t ht
    simpa [Real.dist_eq, Real.toNNReal_of_nonneg hA0, abs_sub_comm] using hA t s ht hs
  obtain ⟨a, ha, hmin⟩ :=
    hLipOn.continuousOn.lowerSemicontinuousOn.exists_isMinOn
      ⟨0, by simp [hb.le]⟩ isCompact_Icc
  let m : ℝ := lambda a
  have hm0 : 0 < m := hlambda a ha.1
  have hm : ∀ r ∈ Set.Icc 0 b, m ≤ lambda r := by
    intro r hr
    exact hmin hr
  refine ⟨A / m ^ 2, ?_⟩
  intro s t hs ht
  have hs0 : 0 < lambda s := hlambda s hs.1
  have ht0 : 0 < lambda t := hlambda t ht.1
  have hprod0 : 0 < lambda t * lambda s := mul_pos ht0 hs0
  have hden : m ^ 2 ≤ lambda t * lambda s := by
    calc
      m ^ 2 = m * m := by ring
      _ ≤ lambda t * m := mul_le_mul_of_nonneg_right (hm t ht) hm0.le
      _ ≤ lambda t * lambda s := mul_le_mul_of_nonneg_left (hm s hs)
        (le_trans hm0.le (hm t ht))
  have hnum : 0 ≤ A * |t - s| := mul_nonneg hA0 (abs_nonneg _)
  have hinv : (lambda t)⁻¹ - (lambda s)⁻¹ =
      (lambda s - lambda t) / (lambda t * lambda s) := by
    field_simp [hs0.ne', ht0.ne']
  rw [hinv, abs_div]
  calc
    |lambda s - lambda t| / |lambda t * lambda s| =
        |lambda t - lambda s| / (lambda t * lambda s) := by
          rw [abs_mul, abs_of_pos ht0, abs_of_pos hs0]
          congr 1
          exact abs_sub_comm _ _
    _ ≤ (A * |t - s|) / (lambda t * lambda s) :=
      div_le_div_of_nonneg_right (hA s t hs ht) hprod0.le
    _ ≤ (A * |t - s|) / m ^ 2 := by
      exact div_le_div_of_nonneg_left hnum (by positivity) hden
    _ = (A / m ^ 2) * |t - s| := by ring

private theorem continuous_norm_bounded_on_Icc {H : Type*} [NormedAddCommGroup H]
    {f : ℝ → H} (hf : Continuous f) (b : ℝ) (_hb : 0 < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Set.Icc 0 b, ‖f r‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro r hr
  exact (hM r hr).trans (le_max_left _ _)

private theorem resolvent_trajectory_cross_parameter_estimate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : SetValuedOperator H H} (hmono : T.IsMonotone) {lambda : ℝ → ℝ} {x v z : ℝ → H}
    (hlambda : ∀ r, 0 ≤ r → 0 < lambda r)
    (hz : ∀ r, 0 ≤ r → z r = x r + (lambda r)⁻¹ • v r)
    (hv : ∀ r, 0 ≤ r → v r ∈ T (x r)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖x t - x s‖ ≤ ‖z t - z s‖ + |(lambda t)⁻¹ - (lambda s)⁻¹| * ‖v s‖ := by
  have hzt := hz t ht
  have hzs := hz s hs
  have hq : z t - z s = (x t - x s) + (lambda t)⁻¹ • (v t - v s) +
      ((lambda t)⁻¹ - (lambda s)⁻¹) • v s := by
    rw [hzt, hzs, smul_sub]
    module
  have hmon : 0 ≤ inner ℝ (v t - v s) (x t - x s) :=
    hmono (v t) (hv t ht) (v s) (hv s hs)
  have hmu : 0 ≤ (lambda t)⁻¹ := (inv_pos.mpr (hlambda t ht)).le
  have hsq : ‖x t - x s‖ ^ 2 ≤
      inner ℝ (x t - x s) (z t - z s - ((lambda t)⁻¹ - (lambda s)⁻¹) • v s) := by
    rw [hq]
    simp only [add_sub_cancel_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hmon' : 0 ≤ inner ℝ (x t - x s) (v t - v s) := by
      rw [real_inner_comm]
      exact hmon
    nlinarith [mul_nonneg hmu hmon']
  have hcs : inner ℝ (x t - x s)
      (z t - z s - ((lambda t)⁻¹ - (lambda s)⁻¹) • v s) ≤
      ‖x t - x s‖ * ‖z t - z s - ((lambda t)⁻¹ - (lambda s)⁻¹) • v s‖ :=
    real_inner_le_norm _ _
  have hmul : ‖x t - x s‖ ^ 2 ≤ ‖x t - x s‖ *
      (‖z t - z s‖ + |(lambda t)⁻¹ - (lambda s)⁻¹| * ‖v s‖) := by
    calc
      ‖x t - x s‖ ^ 2 ≤ ‖x t - x s‖ *
          ‖z t - z s - ((lambda t)⁻¹ - (lambda s)⁻¹) • v s‖ := hsq.trans hcs
      _ ≤ ‖x t - x s‖ * (‖z t - z s‖ +
          ‖((lambda t)⁻¹ - (lambda s)⁻¹) • v s‖) := by
        gcongr
        exact norm_sub_le _ _
      _ = ‖x t - x s‖ * (‖z t - z s‖ +
          |(lambda t)⁻¹ - (lambda s)⁻¹| * ‖v s‖) := by
        rw [norm_smul, Real.norm_eq_abs]
  by_cases hzero : ‖x t - x s‖ = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < ‖x t - x s‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    nlinarith

/-- Remark 2.5, in the source's equation-(49) form: the regularity of `z`,
obtained separately from (46), transfers to `x` and `v`. -/
theorem local_lipschitz_regularization_of_solution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : SetValuedOperator H H)
    (lambda : ℝ → ℝ) (x v z : ℝ → H) (x0 v0 : H) :
    T.IsMaximalMonotone →
    IsStrongGlobalSolution T lambda x v x0 v0 →
    (hlambda : ∀ t, 0 ≤ t → 0 < lambda t) →
    (∀ t, 0 ≤ t → z t = auxiliaryZ lambda hlambda x v t) →
    (∀ b, 0 < b → ∃ L, ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b →
      |lambda t - lambda s| ≤ L * |t - s|) →
    (∀ b, 0 < b → ∃ L, ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b →
      ‖z t - z s‖ ≤ L * |t - s|) →
    (∀ b, 0 < b → ∃ L, ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b →
      ‖x t - x s‖ ≤ L * |t - s|) ∧
    (∀ b, 0 < b → ∃ L, ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b →
      ‖v t - v s‖ ≤ L * |t - s|) := by
  intro hT hsolution hlambda hz hlambdaLip hzLip
  rcases hsolution with ⟨hxcont, hvcont, hAC, hvgraph, hode, hx0, hv0⟩
  have hz' : ∀ r, 0 ≤ r → z r = x r + (lambda r)⁻¹ • v r := by
    intro r hr
    simpa [auxiliaryZ] using hz r hr
  have hcross : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      ‖x t - x s‖ ≤ ‖z t - z s‖ + |(lambda t)⁻¹ - (lambda s)⁻¹| * ‖v s‖ := by
    intro s t hs ht
    exact resolvent_trajectory_cross_parameter_estimate hT.1 hlambda hz' hvgraph hs ht
  have hmuLip := local_lipschitz_inv hlambda hlambdaLip
  constructor
  · intro b hb
    rcases hzLip b hb with ⟨Lz, hLz⟩
    rcases hmuLip b hb with ⟨Lmu, hLmu⟩
    rcases continuous_norm_bounded_on_Icc hvcont b hb with ⟨Mv, hMv0, hMv⟩
    refine ⟨|Lz| + |Lmu| * Mv, ?_⟩
    intro s t hs ht
    calc
      ‖x t - x s‖ ≤ ‖z t - z s‖ + |(lambda t)⁻¹ - (lambda s)⁻¹| * ‖v s‖ :=
        hcross hs.1 ht.1
      _ ≤ |Lz| * |t - s| + (|Lmu| * |t - s|) * Mv := by
        apply add_le_add
        · exact (hLz s t hs ht).trans (by gcongr; exact le_abs_self Lz)
        · calc
            |(lambda t)⁻¹ - (lambda s)⁻¹| * ‖v s‖ ≤
                (Lmu * |t - s|) * ‖v s‖ :=
              mul_le_mul_of_nonneg_right (hLmu s t hs ht) (norm_nonneg _)
            _ ≤ (|Lmu| * |t - s|) * ‖v s‖ := by gcongr; exact le_abs_self Lmu
            _ ≤ (|Lmu| * |t - s|) * Mv := by
              exact mul_le_mul_of_nonneg_left (hMv s hs)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (|Lz| + |Lmu| * Mv) * |t - s| := by ring
  · intro b hb
    rcases hlambdaLip b hb with ⟨A, hA⟩
    rcases hzLip b hb with ⟨Lz, hLz⟩
    rcases hmuLip b hb with ⟨Lmu, hLmu⟩
    rcases continuous_norm_bounded_on_Icc hvcont b hb with ⟨Mv, hMv0, hMv⟩
    let Lx := |Lz| + |Lmu| * Mv
    have hxLip : ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b →
        ‖x t - x s‖ ≤ Lx * |t - s| := by
      intro s t hs ht
      calc
        ‖x t - x s‖ ≤ ‖z t - z s‖ + |(lambda t)⁻¹ - (lambda s)⁻¹| * ‖v s‖ :=
          hcross hs.1 ht.1
        _ ≤ |Lz| * |t - s| + (|Lmu| * |t - s|) * Mv := by
          apply add_le_add
          · exact (hLz s t hs ht).trans (by gcongr; exact le_abs_self Lz)
          · calc
              |(lambda t)⁻¹ - (lambda s)⁻¹| * ‖v s‖ ≤
                  (Lmu * |t - s|) * ‖v s‖ :=
                mul_le_mul_of_nonneg_right (hLmu s t hs ht) (norm_nonneg _)
              _ ≤ (|Lmu| * |t - s|) * ‖v s‖ := by gcongr; exact le_abs_self Lmu
              _ ≤ (|Lmu| * |t - s|) * Mv := by
                exact mul_le_mul_of_nonneg_left (hMv s hs)
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = Lx * |t - s| := by dsimp [Lx]; ring
    let Lw := |Lz| + Lx
    have hwLip : ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b →
        ‖(z t - x t) - (z s - x s)‖ ≤ Lw * |t - s| := by
      intro s t hs ht
      calc
        ‖(z t - x t) - (z s - x s)‖ = ‖(z t - z s) - (x t - x s)‖ := by
          congr 1
          abel
        _ ≤ ‖z t - z s‖ + ‖x t - x s‖ := norm_sub_le _ _
        _ ≤ |Lz| * |t - s| + Lx * |t - s| := by
          apply add_le_add
          · exact (hLz s t hs ht).trans (by gcongr; exact le_abs_self Lz)
          · exact hxLip s t hs ht
        _ = Lw * |t - s| := by dsimp [Lw]; ring
    have hA0 : 0 ≤ A := by
      have h := hA 0 b (by simp [hb.le]) (by simp [hb.le])
      have hbabs : |b - 0| = b := by simp [abs_of_pos hb]
      rw [hbabs] at h
      nlinarith [abs_nonneg (lambda b - lambda 0)]
    let Mw := ‖z 0 - x 0‖ + Lw * b
    have hMw0 : 0 ≤ Mw := by
      dsimp [Mw]
      dsimp [Lw]
      positivity
    have hLw0 : 0 ≤ Lw := by
      dsimp [Lw, Lx]
      positivity
    have hMw : ∀ r ∈ Set.Icc 0 b, ‖z r - x r‖ ≤ Mw := by
      intro r hr
      have h0 : (0 : ℝ) ∈ Set.Icc 0 b := by simp [hb.le]
      calc
        ‖z r - x r‖ = ‖(z r - x r) - (z 0 - x 0) + (z 0 - x 0)‖ := by
          congr 1
          abel
        _ ≤ ‖(z r - x r) - (z 0 - x 0)‖ + ‖z 0 - x 0‖ := norm_add_le _ _
        _ ≤ Lw * |r - 0| + ‖z 0 - x 0‖ := by
          gcongr
          exact hwLip 0 r h0 hr
        _ = ‖z 0 - x 0‖ + Lw * |r - 0| := by ring
        _ ≤ ‖z 0 - x 0‖ + Lw * b := by
          apply add_le_add_right
          apply mul_le_mul_of_nonneg_left _ hLw0
          simpa [abs_of_nonneg hr.1] using hr.2
        _ = Mw := rfl
    have hlambdaBound : ∀ r ∈ Set.Icc 0 b, |lambda r| ≤ lambda 0 + A * b := by
      intro r hr
      have hzero : (0 : ℝ) ∈ Set.Icc 0 b := by simp [hb.le]
      rw [abs_of_pos (hlambda r hr.1)]
      calc
        lambda r ≤ lambda 0 + |lambda r - lambda 0| := by linarith [le_abs_self (lambda r - lambda 0)]
        _ ≤ lambda 0 + A * |r - 0| := by gcongr; exact hA 0 r hzero hr
        _ ≤ lambda 0 + A * b := by
          apply add_le_add_right
          apply mul_le_mul_of_nonneg_left _ hA0
          simpa [abs_of_nonneg hr.1] using hr.2
    have hB0 : 0 ≤ lambda 0 + A * b := by
      nlinarith [hlambda 0 le_rfl, mul_nonneg hA0 hb.le]
    refine ⟨(lambda 0 + A * b) * Lw + A * Mw, ?_⟩
    intro s t hs ht
    have hvs : v s = lambda s • (z s - x s) := by
      rw [hz' s hs.1]
      rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ (hlambda s hs.1).ne']
      module
    have hvt : v t = lambda t • (z t - x t) := by
      rw [hz' t ht.1]
      rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ (hlambda t ht.1).ne']
      module
    calc
      ‖v t - v s‖ = ‖lambda t • ((z t - x t) - (z s - x s)) +
          (lambda t - lambda s) • (z s - x s)‖ := by
            rw [hvt, hvs, smul_sub, sub_smul]
            congr 1
            module
      _ ≤ ‖lambda t • ((z t - x t) - (z s - x s))‖ +
          ‖(lambda t - lambda s) • (z s - x s)‖ := norm_add_le _ _
      _ = |lambda t| * ‖(z t - x t) - (z s - x s)‖ +
          |lambda t - lambda s| * ‖z s - x s‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (lambda 0 + A * b) * (Lw * |t - s|) + (A * |t - s|) * Mw := by
        apply add_le_add
        · calc
            |lambda t| * ‖(z t - x t) - (z s - x s)‖ ≤
                (lambda 0 + A * b) * ‖(z t - x t) - (z s - x s)‖ :=
              mul_le_mul_of_nonneg_right (hlambdaBound t ht) (norm_nonneg _)
            _ ≤ (lambda 0 + A * b) * (Lw * |t - s|) :=
              mul_le_mul_of_nonneg_left (hwLip s t hs ht) hB0
        · calc
            |lambda t - lambda s| * ‖z s - x s‖ ≤
                (A * |t - s|) * ‖z s - x s‖ :=
              mul_le_mul_of_nonneg_right (hA s t hs ht) (norm_nonneg _)
            _ ≤ (A * |t - s|) * Mw := by
              exact mul_le_mul_of_nonneg_left (hMw s hs) ((abs_nonneg _).trans (hA s t hs ht))
      _ = ((lambda 0 + A * b) * Lw + A * Mw) * |t - s| := by ring

end AttouchSvaiter2011
