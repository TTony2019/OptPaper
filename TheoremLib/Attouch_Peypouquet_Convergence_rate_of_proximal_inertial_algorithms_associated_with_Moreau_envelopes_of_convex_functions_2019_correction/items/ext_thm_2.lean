import Mathlib

/-- On a compact time interval, continuity of the vector field provides a uniform bound at zero. -/
private theorem finite_time_zero_bound {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → E → E) (t₀ T : ℝ) (_hT : t₀ ≤ T)
    (hcont : ContinuousOn (Function.uncurry F) (Set.Ici t₀ ×ˢ Set.univ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc t₀ T, ‖F t 0‖ ≤ M := by
  have hzero : ContinuousOn (fun t : ℝ => F t 0) (Set.Icc t₀ T) := by
    have hmaps : Set.MapsTo (fun t : ℝ => (t, (0 : E))) (Set.Icc t₀ T)
        (Set.Ici t₀ ×ˢ Set.univ) := by
      intro t ht
      exact ⟨by simpa using ht.1, Set.mem_univ _⟩
    simpa only [Function.comp_apply] using
      hcont.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hzero.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  exact le_trans (by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC t ht)
    (le_max_left _ _)

/-- On a compact time interval, a uniform Lipschitz bound gives affine growth. -/
private theorem finite_time_affine_growth_bound {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → E → E) (t₀ T L : ℝ) (hT : t₀ ≤ T)
    (hcont : ContinuousOn (Function.uncurry F) (Set.Ici t₀ ×ˢ Set.univ)) (_hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Ici t₀, ∀ u v, ‖F t u - F t v‖ ≤ L * ‖u - v‖) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc t₀ T, ∀ x : E, ‖F t x‖ ≤ M + L * ‖x‖ := by
  obtain ⟨M, hM0, hM⟩ := finite_time_zero_bound F t₀ T hT hcont
  refine ⟨M, hM0, ?_⟩
  intro t ht x
  calc
    ‖F t x‖ = ‖(F t x - F t 0) + F t 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖F t x - F t 0‖ + ‖F t 0‖ := norm_add_le _ _
    _ ≤ L * ‖x - 0‖ + M := by
      gcongr
      · exact hlip t ht.1 x 0
      · exact hM t ht
    _ = M + L * ‖x‖ := by simp [add_comm]

/-- The norm form of a uniform Lipschitz bound gives Mathlib's `LipschitzWith` form. -/
theorem cauchy_lipschitz_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → E → E) (t₀ L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Ici t₀, ∀ u v, ‖F t u - F t v‖ ≤ L * ‖u - v‖) :
    ∀ t ∈ Set.Ici t₀, LipschitzWith (Real.toNNReal L) (F t) := by
  intro t ht
  refine LipschitzWith.of_dist_le_mul ?_
  intro u v
  simpa only [dist_eq_norm_sub, Real.coe_toNNReal L hL] using hlip t ht u v

/-- Two right-derivative solutions with the same initial value agree on a compact interval. -/
private theorem cauchy_lipschitz_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (t₀ T L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Ici t₀, ∀ u v, ‖F t u - F t v‖ ≤ L * ‖u - v‖)
    {α β : ℝ → E} (hα : ContinuousOn α (Set.Icc t₀ T))
    (hα' : ∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt α (F t (α t)) (Set.Ici t) t)
    (hβ : ContinuousOn β (Set.Icc t₀ T))
    (hβ' : ∀ t ∈ Set.Ico t₀ T, HasDerivWithinAt β (F t (β t)) (Set.Ici t) t)
    (h0 : α t₀ = β t₀) : Set.EqOn α β (Set.Icc t₀ T) := by
  apply ODE_solution_unique_of_mem_Icc_right
    (fun t ht => (cauchy_lipschitz_lipschitzWith F t₀ L hL hlip t ht.1).lipschitzOnWith)
    hα hα' (fun _ _ => Set.mem_univ _) hβ hβ' (fun _ _ => Set.mem_univ _) h0

/-- A Picard--Lindelöf step whose length is controlled by a compact affine-growth bound. -/
private theorem cauchy_lipschitz_local_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ℝ → E → E) (t₀ T L M s : ℝ) (_hT : t₀ ≤ T) (hs : s ∈ Set.Icc t₀ T)
    (hcont : ContinuousOn (Function.uncurry F) (Set.Ici t₀ ×ˢ Set.univ)) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Ici t₀, ∀ u v, ‖F t u - F t v‖ ≤ L * ‖u - v‖)
    (hM : ∀ t ∈ Set.Icc t₀ T, ∀ z : E, ‖F t z‖ ≤ M + L * ‖z‖) (x : E) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ α : ℝ → E, α s = x ∧
      ∀ q ∈ Set.Icc s (min T (s + δ)),
        HasDerivWithinAt α (F q (α q)) (Set.Icc s (min T (s + δ))) q := by
  let A : ℝ := max 1 (M + L * (‖x‖ + 1))
  have hA : 0 < A := by
    dsimp [A]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min 1 (1 / A)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min zero_lt_one (one_div_pos.mpr hA)
  have hδle : δ ≤ 1 / A := min_le_right _ _
  have hsmax : s ≤ min T (s + δ) := by
    apply le_min hs.2
    linarith
  have hPL : IsPicardLindelof F (tmin := s) (tmax := min T (s + δ))
      ⟨s, le_rfl, hsmax⟩ x 1 0 (Real.toNNReal A) (Real.toNNReal L) := by
    refine
      { lipschitzOnWith := ?_
        continuousOn := ?_
        norm_le := ?_
        mul_max_le := ?_ }
    · intro q hq
      exact (cauchy_lipschitz_lipschitzWith F t₀ L hL hlip q
        (hs.1.trans hq.1)).lipschitzOnWith
    · intro z hz
      have hmaps : Set.MapsTo (fun q : ℝ => (q, z)) (Set.Icc s (min T (s + δ)))
          (Set.Ici t₀ ×ˢ Set.univ) := by
        intro q hq
        exact ⟨hs.1.trans hq.1, Set.mem_univ _⟩
      simpa only [Function.comp_apply] using
        hcont.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
    · intro q hq z hz
      have hqT : q ∈ Set.Icc t₀ T := ⟨hs.1.trans hq.1, hq.2.trans (min_le_left _ _)⟩
      have hz' : ‖z - x‖ ≤ 1 := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hz
      have hnz : ‖z‖ ≤ ‖x‖ + 1 := by
        calc
          ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ ‖x‖ + 1 := by linarith
      have hbound := hM q hqT z
      rw [Real.coe_toNNReal A hA.le]
      calc
        ‖F q z‖ ≤ M + L * ‖z‖ := hbound
        _ ≤ M + L * (‖x‖ + 1) := by gcongr
        _ ≤ A := le_max_right _ _
    · rw [show s - s = 0 by ring, max_eq_left (sub_nonneg.mpr hsmax)]
      rw [Real.coe_toNNReal A hA.le]
      norm_num
      have htop : min T (s + δ) - s ≤ δ := by
        have : min T (s + δ) ≤ s + δ := min_le_right _ _
        linarith
      have hmul : A * δ ≤ 1 := by
        calc
          A * δ ≤ A * (1 / A) := mul_le_mul_of_nonneg_left hδle hA.le
          _ = 1 := by field_simp [ne_of_gt hA]
      exact htop |> (mul_le_mul_of_nonneg_left · hA.le) |>.trans hmul
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨δ, hδ, α, hα0, hα⟩

/-- A Picard step on a prescribed interval, provided the usual ball and time bounds hold. -/
private theorem cauchy_lipschitz_fixed_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : ℝ → E → E)
    (t₀ T L M R A s δ : ℝ) (hs : s ∈ Set.Icc t₀ T)
    (hcont : ContinuousOn (Function.uncurry F) (Set.Ici t₀ ×ˢ Set.univ)) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Ici t₀, ∀ u v, ‖F t u - F t v‖ ≤ L * ‖u - v‖)
    (hM : ∀ t ∈ Set.Icc t₀ T, ∀ z : E, ‖F t z‖ ≤ M + L * ‖z‖)
    (hA : 0 ≤ A) (hAdef : A = max 1 (M + L * (R + 1)))
    (hδ : 0 < δ) (hAδ : A * δ ≤ 1) (x : E) (hxR : ‖x‖ ≤ R) :
    ∃ γ : ℝ → E, γ s = x ∧ ∀ q ∈ Set.Icc s (min T (s + δ)),
      HasDerivWithinAt γ (F q (γ q)) (Set.Icc s (min T (s + δ))) q := by
  have hse : s ≤ min T (s + δ) := by
    exact le_min hs.2 (by linarith)
  have hPL : IsPicardLindelof F (tmin := s) (tmax := min T (s + δ))
      ⟨s, le_rfl, hse⟩ x 1 0 (Real.toNNReal A) (Real.toNNReal L) := by
    refine { lipschitzOnWith := ?_, continuousOn := ?_, norm_le := ?_, mul_max_le := ?_ }
    · intro q hq
      exact (cauchy_lipschitz_lipschitzWith F t₀ L hL hlip q
        (hs.1.trans hq.1)).lipschitzOnWith
    · intro z hz
      have hmaps : Set.MapsTo (fun q : ℝ => (q, z)) (Set.Icc s (min T (s + δ)))
          (Set.Ici t₀ ×ˢ Set.univ) := by
        intro q hq
        exact ⟨hs.1.trans hq.1, Set.mem_univ _⟩
      simpa only [Function.comp_apply] using
        hcont.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
    · intro q hq z hz
      have hqT : q ∈ Set.Icc t₀ T := ⟨hs.1.trans hq.1, hq.2.trans (min_le_left _ _)⟩
      have hzx : ‖z - x‖ ≤ 1 := by
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hz
      have hnz : ‖z‖ ≤ R + 1 := by
        calc
          ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
          _ ≤ R + 1 := by linarith
      rw [Real.coe_toNNReal A hA]
      calc
        ‖F q z‖ ≤ M + L * ‖z‖ := hM q hqT z
        _ ≤ M + L * (R + 1) := by gcongr
        _ ≤ A := by rw [hAdef]; exact le_max_right _ _
    · rw [show s - s = 0 by ring, max_eq_left (sub_nonneg.mpr hse)]
      rw [Real.coe_toNNReal A hA]
      norm_num
      have htop : min T (s + δ) - s ≤ δ := by linarith [min_le_right T (s + δ)]
      exact (mul_le_mul_of_nonneg_left htop hA).trans (by simpa using hAδ)
  obtain ⟨γ, hγ0, hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, hγ0, hγ⟩

/-- A partial solution on a finite horizon has the standard Grönwall bound. -/
private theorem cauchy_lipschitz_partial_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (t₀ b T L M : ℝ) (u₀ : E)
    (_hb0 : t₀ ≤ b) (hbT : b ≤ T) (_hL : 0 ≤ L)
    (hM : ∀ t ∈ Set.Icc t₀ T, ∀ z : E, ‖F t z‖ ≤ M + L * ‖z‖)
    {α : ℝ → E} (hα0 : α t₀ = u₀) (hα : ContinuousOn α (Set.Icc t₀ b))
    (hα' : ∀ t ∈ Set.Ico t₀ b, HasDerivWithinAt α (F t (α t)) (Set.Ici t) t) :
    ∀ q ∈ Set.Icc t₀ b, ‖α q‖ ≤ gronwallBound ‖u₀‖ L M (q - t₀) := by
  apply norm_le_gronwallBound_of_norm_deriv_right_le hα hα'
  · simp [hα0]
  · intro q hq
    have hqT : q ∈ Set.Icc t₀ T := ⟨hq.1, hq.2.le.trans hbT⟩
    simpa [add_comm] using hM q hqT (α q)

/-- A derivative obtained on a closed local interval is also a right derivative before
the local endpoint. -/
private theorem cauchy_lipschitz_Icc_deriv_to_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b q : ℝ} {f' : E}
    (hq : q ∈ Set.Ico a b)
    (h : HasDerivWithinAt f f' (Set.Icc a b) q) :
    HasDerivWithinAt f f' (Set.Ici q) q := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Set.Iio b, ?_, ?_⟩
  · exact Iio_mem_nhds hq.2
  · intro x hx
    exact ⟨hq.1.trans hx.2, hx.1.le⟩

/-- Closed-interval pasting of continuous curves at a common endpoint. -/
private theorem cauchy_lipschitz_paste_continuousOn
    {E : Type*} [TopologicalSpace E] {t₀ s e : ℝ} (_hts : t₀ ≤ s) (_hse : s ≤ e)
    {α γ : ℝ → E} (hα : ContinuousOn α (Set.Icc t₀ s))
    (hγ : ContinuousOn γ (Set.Icc s e)) (hjoin : α s = γ s) :
    ContinuousOn (Set.piecewise (Set.Iic s) α γ) (Set.Icc t₀ e) := by
  apply ContinuousOn.piecewise (s := Set.Icc t₀ e)
  · intro x hx
    rw [frontier_Iic] at hx
    have hxs : x = s := by simpa using hx.2
    subst x
    exact hjoin
  · rw [closure_Iic]
    apply hα.mono
    intro x hx
    exact ⟨hx.1.1, hx.2⟩
  · have hclosure : closure (Set.Iic s)ᶜ = Set.Ici s := by
      rw [closure_compl, interior_Iic]
      ext x
      simp
    rw [hclosure]
    apply hγ.mono
    intro x hx
    exact ⟨hx.2, hx.1.2⟩

/-- Pasting adjacent right solutions preserves the right derivative equation. -/
private theorem cauchy_lipschitz_paste_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E → E)
    {t₀ s e : ℝ} (hts : t₀ ≤ s) (hse : s < e) {α γ : ℝ → E}
    (hα : ContinuousOn α (Set.Icc t₀ s))
    (hα' : ∀ q ∈ Set.Ico t₀ s, HasDerivWithinAt α (F q (α q)) (Set.Ici q) q)
    (hγ : ContinuousOn γ (Set.Icc s e))
    (hγ' : ∀ q ∈ Set.Ico s e, HasDerivWithinAt γ (F q (γ q)) (Set.Ici q) q)
    (hjoin : α s = γ s) : ∃ β : ℝ → E, Set.EqOn β α (Set.Icc t₀ s) ∧
      β s = α s ∧ ContinuousOn β (Set.Icc t₀ e) ∧
      ∀ q ∈ Set.Ico t₀ e, HasDerivWithinAt β (F q (β q)) (Set.Ici q) q := by
  let β : ℝ → E := Set.piecewise (Set.Iic s) α γ
  have hβeq : Set.EqOn β α (Set.Icc t₀ s) := by
    intro q hq
    simp [β, hq.2]
  have hβs : β s = α s := by simp [β]
  have hβcont : ContinuousOn β (Set.Icc t₀ e) := by
    exact cauchy_lipschitz_paste_continuousOn hts hse.le hα hγ hjoin
  refine ⟨β, hβeq, hβs, hβcont, ?_⟩
  intro q hq
  rcases lt_trichotomy q s with hqs | hqs | hsq
  · have ha := hα' q ⟨hq.1, hqs⟩
    have heq : β =ᶠ[nhdsWithin q (Set.Ici q)] α := by
      filter_upwards [show Set.Iio s ∈ nhdsWithin q (Set.Ici q) from
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqs)] with x hx
      change x < s at hx
      simp [β, hx.le]
    have hval : β q = α q := by simp [β, hqs.le]
    simpa [hval] using ha.congr_of_eventuallyEq heq
  · subst q
    have hg := hγ' s ⟨le_rfl, hse⟩
    have heq : β =ᶠ[nhdsWithin s (Set.Ici s)] γ := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      change s ≤ x at hx
      rcases hx.eq_or_lt with rfl | hlt
      · simp [β, hjoin]
      · simp [β, not_le_of_gt hlt]
    have hval : β s = γ s := hβs.trans hjoin
    simpa [hval] using hg.congr_of_eventuallyEq heq
  · have hg := hγ' q ⟨hsq.le, hq.2⟩
    have heq : β =ᶠ[nhdsWithin q (Set.Ici q)] γ := by
      filter_upwards [show Set.Ioi s ∈ nhdsWithin q (Set.Ici q) from
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hsq)] with x hx
      change s < x at hx
      simp [β, not_le_of_gt hx]
    have hval : β q = γ q := by simp [β, not_le_of_gt hsq]
    simpa [hval] using hg.congr_of_eventuallyEq heq

/-- One prescribed Picard step extends a bounded partial solution, without losing
the Grönwall bound used to choose the step size. -/
private theorem cauchy_lipschitz_mesh_extend
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E → E) (t₀ T L M R A s δ : ℝ) (u₀ : E)
    (hs : s ∈ Set.Icc t₀ T)
    (hcont : ContinuousOn (Function.uncurry F) (Set.Ici t₀ ×ˢ Set.univ))
    (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Ici t₀, ∀ u v, ‖F t u - F t v‖ ≤ L * ‖u - v‖)
    (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Set.Icc t₀ T, ∀ z : E, ‖F t z‖ ≤ M + L * ‖z‖)
    (hA0 : 0 ≤ A) (hAdef : A = max 1 (M + L * (R + 1)))
    (hδ : 0 < δ) (hAδ : A * δ ≤ 1)
    (hR : R = gronwallBound ‖u₀‖ L M (T - t₀))
    {α : ℝ → E} (hα0 : α t₀ = u₀) (hα : ContinuousOn α (Set.Icc t₀ s))
    (hα' : ∀ q ∈ Set.Ico t₀ s, HasDerivWithinAt α (F q (α q)) (Set.Ici q) q)
    (hαR : ∀ q ∈ Set.Icc t₀ s, ‖α q‖ ≤ R) :
    ∃ β : ℝ → E, β t₀ = u₀ ∧ ContinuousOn β (Set.Icc t₀ (min T (s + δ))) ∧
      (∀ q ∈ Set.Ico t₀ (min T (s + δ)),
        HasDerivWithinAt β (F q (β q)) (Set.Ici q) q) ∧
      ∀ q ∈ Set.Icc t₀ (min T (s + δ)), ‖β q‖ ≤ R := by
  by_cases hsT : s = T
  · subst s
    have he : min T (T + δ) = T := min_eq_left (by linarith)
    refine ⟨α, hα0, ?_, ?_, ?_⟩
    · simpa [he] using hα
    · simpa [he] using hα'
    · simpa [he] using hαR
  · have hslt : s < T := lt_of_le_of_ne hs.2 hsT
    have hse : s < min T (s + δ) := lt_min hslt (by linarith)
    obtain ⟨γ, hγs, hγ⟩ := cauchy_lipschitz_fixed_step F t₀ T L M R A s δ hs
      hcont hL hlip hM hA0 hAdef hδ hAδ (α s) (hαR s ⟨hs.1, le_rfl⟩)
    have hγcont : ContinuousOn γ (Set.Icc s (min T (s + δ))) := by
      exact HasDerivWithinAt.continuousOn hγ
    have hγright : ∀ q ∈ Set.Ico s (min T (s + δ)),
        HasDerivWithinAt γ (F q (γ q)) (Set.Ici q) q := by
      intro q hq
      exact cauchy_lipschitz_Icc_deriv_to_Ici hq (hγ q ⟨hq.1, hq.2.le⟩)
    obtain ⟨β, hβα, hβs, hβ, hβ'⟩ :=
      cauchy_lipschitz_paste_right F hs.1 hse hα hα' hγcont hγright hγs.symm
    refine ⟨β, ?_, hβ, hβ', ?_⟩
    · exact (hβα ⟨le_rfl, hs.1⟩).trans hα0
    · intro q hq
      have hbound := cauchy_lipschitz_partial_bound F t₀ (min T (s + δ)) T L M u₀
        (hs.1.trans hse.le) (min_le_left _ _) hL hM
        (by simpa using (hβα ⟨le_rfl, hs.1⟩).trans hα0) hβ hβ' q hq
      rw [hR]
      refine hbound.trans ?_
      apply gronwallBound_mono (norm_nonneg u₀) hM0 hL
      linarith [hq.2, min_le_left T (s + δ)]

/-- The mesh construction gives a solution on every compact forward interval. -/
private theorem cauchy_lipschitz_exists_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E → E) (t₀ T L : ℝ) (hT : t₀ ≤ T)
    (hcont : ContinuousOn (Function.uncurry F) (Set.Ici t₀ ×ˢ Set.univ))
    (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Ici t₀, ∀ u v, ‖F t u - F t v‖ ≤ L * ‖u - v‖)
    (u₀ : E) : ∃ α : ℝ → E, α t₀ = u₀ ∧ ContinuousOn α (Set.Icc t₀ T) ∧
      ∀ q ∈ Set.Ico t₀ T, HasDerivWithinAt α (F q (α q)) (Set.Ici q) q := by
  obtain ⟨M, hM0, hM⟩ := finite_time_affine_growth_bound F t₀ T L hT hcont hL hlip
  let R : ℝ := gronwallBound ‖u₀‖ L M (T - t₀)
  have hR0 : ‖u₀‖ ≤ R := by
    rw [show R = gronwallBound ‖u₀‖ L M (T - t₀) by rfl]
    have htime : 0 ≤ T - t₀ := sub_nonneg.mpr hT
    calc
      ‖u₀‖ = gronwallBound ‖u₀‖ L M 0 := (gronwallBound_x0 _ _ _).symm
      _ ≤ gronwallBound ‖u₀‖ L M (T - t₀) :=
        gronwallBound_mono (norm_nonneg _) hM0 hL htime
  let A : ℝ := max 1 (M + L * (R + 1))
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA0 : 0 ≤ A := hApos.le
  have hAdef : A = max 1 (M + L * (R + 1)) := rfl
  let δ : ℝ := min 1 (1 / A)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min zero_lt_one (one_div_pos.mpr hApos)
  have hAδ : A * δ ≤ 1 := by
    calc
      A * δ ≤ A * (1 / A) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA0
      _ = 1 := by field_simp [ne_of_gt hApos]
  let s : ℕ → ℝ := fun n => min T (t₀ + (n : ℝ) * δ)
  have hs_mem (n : ℕ) : s n ∈ Set.Icc t₀ T := by
    dsimp [s]
    constructor
    · apply le_min hT
      have : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
      linarith
    · exact min_le_left _ _
  have hs_zero : s 0 = t₀ := by simp [s, min_eq_right hT]
  have hs_succ (n : ℕ) : min T (s n + δ) = s (n + 1) := by
    dsimp [s]
    rcases le_total T (t₀ + (n : ℝ) * δ) with h | h
    · have hnext : T ≤ t₀ + ((n + 1 : ℕ) : ℝ) * δ := by
        have : (n : ℝ) * δ ≤ ((n + 1 : ℕ) : ℝ) * δ := by
          norm_num [Nat.cast_add]
          nlinarith [hδ.le]
        linarith
      rw [min_eq_left h, min_eq_left (by linarith), min_eq_left hnext]
    · rw [min_eq_right h]
      congr 1
      push_cast
      ring
  have hpackages : ∀ n : ℕ, ∃ α : ℝ → E, α t₀ = u₀ ∧ ContinuousOn α (Set.Icc t₀ (s n)) ∧
      (∀ q ∈ Set.Ico t₀ (s n), HasDerivWithinAt α (F q (α q)) (Set.Ici q) q) ∧
      ∀ q ∈ Set.Icc t₀ (s n), ‖α q‖ ≤ R := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => u₀, rfl, ?_, ?_, ?_⟩
      · exact continuous_const.continuousOn
      · simp [hs_zero]
      · intro q hq
        simpa using hR0
    | succ n ih =>
      obtain ⟨α, hα0, hα, hα', hαR⟩ := ih
      obtain ⟨β, hβ0, hβ, hβ', hβR⟩ := cauchy_lipschitz_mesh_extend F t₀ T L M R A
        (s n) δ u₀ (hs_mem n) hcont hL hlip hM0 hM hA0 hAdef hδ hAδ rfl hα0 hα hα' hαR
      rw [hs_succ n] at hβ hβ' hβR
      exact ⟨β, hβ0, hβ, hβ', hβR⟩
  let N : ℕ := ⌈(T - t₀) / δ⌉₊
  have hN : T ≤ t₀ + (N : ℝ) * δ := by
    have hceil : (T - t₀) / δ ≤ (N : ℝ) := Nat.le_ceil _
    have := (div_le_iff₀ hδ).mp hceil
    linarith
  have hsN : s N = T := by
    dsimp [s]
    exact min_eq_left hN
  obtain ⟨α, hα0, hα, hα', hαR⟩ := hpackages N
  refine ⟨α, hα0, ?_, ?_⟩
  · simpa [hsN] using hα
  · simpa [hsN] using hα'

/-- An integer horizon chosen strictly beyond a forward time covers that time. -/
private theorem cauchy_lipschitz_ceil_cover (t₀ q : ℝ) :
    q < t₀ + ((⌈q - t₀⌉₊ + 1 : ℕ) : ℝ) := by
  have hceil : q - t₀ ≤ (⌈q - t₀⌉₊ : ℝ) := Nat.le_ceil _
  have hlt : (⌈q - t₀⌉₊ : ℝ) < ((⌈q - t₀⌉₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_self ⌈q - t₀⌉₊
  linarith

/-- Chosen finite-horizon solutions agree with any sufficiently long finite solution. -/
private theorem cauchy_lipschitz_global_local_agreement
    {E : Type*} (t₀ : ℝ) (α : ℕ → ℝ → E)
    (hcompat : ∀ {m n : ℕ}, m ≤ n →
      Set.EqOn (α m) (α n) (Set.Icc t₀ (t₀ + (m : ℝ))))
    (B : ℝ) (N : ℕ) (hBN : B + 1 ≤ t₀ + (N : ℝ)) :
    Set.EqOn (fun q : ℝ => α (⌈q - t₀⌉₊ + 1) q) (α N) (Set.Icc t₀ B) := by
  intro q hq
  let m : ℕ := ⌈q - t₀⌉₊ + 1
  have hm : q < t₀ + (m : ℝ) := by
    exact cauchy_lipschitz_ceil_cover t₀ q
  have hN : q < t₀ + (N : ℝ) := by linarith [hq.2, hBN, lt_add_one B]
  rcases le_total m N with hmn | hNm
  · exact hcompat hmn ⟨hq.1, hm.le⟩
  · exact (hcompat hNm ⟨hq.1, hN.le⟩).symm

/-- A continuous curve satisfying a continuous right-hand side equation is differentiable on its
closed interval, not merely from the right. -/
private theorem cauchy_lipschitz_hasDerivWithinAt_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {α g : ℝ → E} (_hab : a ≤ b)
    (hα : ContinuousOn α (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt α (g x) (Set.Ici x) x) :
    ∀ x ∈ Set.Icc a b, HasDerivWithinAt α (g x) (Set.Icc a b) x := by
  intro x hx
  have heq (y : ℝ) (hy : y ∈ Set.Icc a b) :
      α y = α a + ∫ z in a..y, g z := by
    have hInt : ∫ z in a..y, g z = α y - α a := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hy.1
      · apply hα.mono
        intro z hz
        exact ⟨hz.1, hz.2.trans hy.2⟩
      · intro z hz
        have hz' : z ∈ Set.Ioo a y := by
          simpa [min_eq_left hy.1, max_eq_right hy.1] using hz
        exact (hderiv z ⟨hz'.1.le, lt_of_lt_of_le hz'.2 hy.2⟩).Ioi_of_Ici
      · have hgy : ContinuousOn g (Set.Icc a y) :=
          hg.mono fun z hz => ⟨hz.1, hz.2.trans hy.2⟩
        have hgy' : ContinuousOn g (Set.uIcc a y) := by
          simpa [Set.uIcc_of_le hy.1] using hgy
        exact hgy'.intervalIntegrable
    rw [hInt]
    abel
  have hP : HasDerivWithinAt (fun y : ℝ => α a + ∫ z in a..y, g z) (g x)
      (Set.Icc a b) x := by
    apply HasDerivWithinAt.const_add
    letI : Fact (x ∈ Set.Icc a b) := ⟨hx⟩
    apply intervalIntegral.integral_hasDerivWithinAt_right
    · have hgx : ContinuousOn g (Set.Icc a x) :=
        hg.mono fun z hz => ⟨hz.1, hz.2.trans hx.2⟩
      have hgx' : ContinuousOn g (Set.uIcc a x) := by
        simpa [Set.uIcc_of_le hx.1] using hgx
      exact hgx'.intervalIntegrable
    · exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    · exact hg x hx
  apply hP.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact heq y hy
  · exact heq x hx

/-- Cauchy--Lipschitz (Picard--Lindelöf) global existence and uniqueness. -/
theorem cauchy_lipschitz_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E → E) (t₀ : ℝ)
    (hcont : ContinuousOn (Function.uncurry F) (Set.Ici t₀ ×ˢ Set.univ))
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Ici t₀, ∀ u v, ‖F t u - F t v‖ ≤ L * ‖u - v‖) (u₀ : E) :
    ∃! u : Set.Ici t₀ → E, u ⟨t₀, by simp⟩ = u₀ ∧ Continuous u ∧
      ContDiffOn ℝ 1 (fun q : ℝ => u ⟨max q t₀, by simp⟩) (Set.Ici t₀) ∧
      ∀ t : Set.Ici t₀, HasDerivWithinAt (fun q : ℝ => u ⟨max q t₀, by simp⟩)
        (F t (u t)) (Set.Ici t₀) t := by
  classical
  have hfinite : ∀ N : ℕ, ∃ α : ℝ → E, α t₀ = u₀ ∧
      ContinuousOn α (Set.Icc t₀ (t₀ + (N : ℝ))) ∧
      ∀ q ∈ Set.Ico t₀ (t₀ + (N : ℝ)),
        HasDerivWithinAt α (F q (α q)) (Set.Ici q) q := by
    intro N
    exact cauchy_lipschitz_exists_Icc F t₀ (t₀ + (N : ℝ)) L
      (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]) hcont hL hlip u₀
  choose α hα0 hαcont hαderiv using hfinite
  have hcompat : ∀ {m n : ℕ}, m ≤ n →
      Set.EqOn (α m) (α n) (Set.Icc t₀ (t₀ + (m : ℝ))) := by
    intro m n hmn
    apply cauchy_lipschitz_eqOn_Icc F t₀ (t₀ + (m : ℝ)) L hL hlip
    · exact hαcont m
    · exact fun q hq => hαderiv m q hq
    · apply (hαcont n).mono
      intro q hq
      have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      exact ⟨hq.1, by linarith [hq.2, hmn']⟩
    · intro q hq
      have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      exact hαderiv n q ⟨hq.1, by linarith [hq.2, hmn']⟩
    · exact (hα0 m).trans (hα0 n).symm
  let u : Set.Ici t₀ → E := fun q => α (⌈(q : ℝ) - t₀⌉₊ + 1) q
  let U : ℝ → E := fun q => u ⟨max q t₀, by simp⟩
  have hlocal (B : ℝ) (N : ℕ) (hBN : B + 1 ≤ t₀ + (N : ℝ)) :
      Set.EqOn U (α N) (Set.Icc t₀ B) := by
    intro q hq
    simp only [U, u, max_eq_left hq.1]
    exact cauchy_lipschitz_global_local_agreement t₀ α hcompat B N hBN hq
  have hu0 : u ⟨t₀, by simp⟩ = u₀ := hα0 _
  have hGcont (N : ℕ) : ContinuousOn (fun q : ℝ => F q (α N q))
      (Set.Icc t₀ (t₀ + (N : ℝ))) := by
    apply hcont.comp (continuous_id.continuousOn.prodMk (hαcont N))
    intro q hq
    exact ⟨hq.1, Set.mem_univ _⟩
  have hαfull (N : ℕ) : ∀ q ∈ Set.Icc t₀ (t₀ + (N : ℝ)),
      HasDerivWithinAt (α N) (F q (α N q)) (Set.Icc t₀ (t₀ + (N : ℝ))) q := by
    apply cauchy_lipschitz_hasDerivWithinAt_Icc
    · linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
    · exact hαcont N
    · exact hGcont N
    · exact hαderiv N
  have hUon : ContinuousOn U (Set.Ici t₀) := by
    intro q hq
    let N : ℕ := ⌈(q + 2) - t₀⌉₊ + 1
    have hN : q + 2 < t₀ + (N : ℝ) := cauchy_lipschitz_ceil_cover t₀ (q + 2)
    have hBN : (q + 1) + 1 ≤ t₀ + (N : ℝ) := by linarith [hN]
    have hmem : q ∈ Set.Icc t₀ (t₀ + (N : ℝ)) := ⟨hq, by linarith⟩
    have hcont : ContinuousWithinAt (α N) (Set.Ici t₀) q := by
      apply (hαcont N q hmem).mono_of_mem_nhdsWithin
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio (q + 1), Iio_mem_nhds (lt_add_one q), ?_⟩
      intro x hx
      have hxl : x < q + 1 := hx.1
      exact ⟨hx.2, by linarith [hxl, hN]⟩
    have heq : U =ᶠ[nhdsWithin q (Set.Ici t₀)] α N := by
      filter_upwards [self_mem_nhdsWithin,
        show Set.Iio (q + 1) ∈ nhdsWithin q (Set.Ici t₀) from
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one q))] with x hxt hx
      exact hlocal (q + 1) N hBN ⟨hxt, hx.le⟩
    exact hcont.congr_of_eventuallyEq heq (hlocal (q + 1) N hBN ⟨hq, by linarith⟩)
  have hucont : Continuous u := by
    have hrestrict : Continuous (Set.restrict (Set.Ici t₀) U) :=
      continuousOn_iff_continuous_restrict.mp hUon
    convert hrestrict using 1
    ext q
    change u q = U q
    simp [U, max_eq_left (show t₀ ≤ (q : ℝ) from q.property)]
  have hUderiv : ∀ t : Set.Ici t₀,
      HasDerivWithinAt U (F t (u t)) (Set.Ici t₀) t := by
    intro t
    let N : ℕ := ⌈((t : ℝ) + 2) - t₀⌉₊ + 1
    have hN : (t : ℝ) + 2 < t₀ + (N : ℝ) :=
      cauchy_lipschitz_ceil_cover t₀ ((t : ℝ) + 2)
    have hBN : ((t : ℝ) + 1) + 1 ≤ t₀ + (N : ℝ) := by linarith [hN]
    have hmem : (t : ℝ) ∈ Set.Icc t₀ (t₀ + (N : ℝ)) := ⟨t.property, by linarith⟩
    have hfin : HasDerivWithinAt (α N) (F t (α N t)) (Set.Ici t₀) t := by
      apply (hαfull N t hmem).mono_of_mem_nhdsWithin
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio ((t : ℝ) + 1), Iio_mem_nhds (lt_add_one _), ?_⟩
      intro x hx
      have hxl : x < (t : ℝ) + 1 := hx.1
      exact ⟨hx.2, by linarith [hxl, hN]⟩
    have heq : U =ᶠ[nhdsWithin (t : ℝ) (Set.Ici t₀)] α N := by
      filter_upwards [self_mem_nhdsWithin,
        show Set.Iio ((t : ℝ) + 1) ∈ nhdsWithin (t : ℝ) (Set.Ici t₀) from
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one _))] with x hxt hx
      exact hlocal ((t : ℝ) + 1) N hBN ⟨hxt, hx.le⟩
    have hval : U t = α N t := hlocal ((t : ℝ) + 1) N hBN ⟨t.property, by linarith⟩
    have hval' : u t = α N t := by
      simpa [U, max_eq_left (show t₀ ≤ (t : ℝ) from t.property)] using hval
    change HasDerivWithinAt U (F t (u t)) (Set.Ici t₀) t
    simpa only [hval'] using hfin.congr_of_eventuallyEq heq hval
  have hUcdiff : ContDiffOn ℝ 1 U (Set.Ici t₀) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)).2
    refine ⟨?_, ?_⟩
    · intro q hq
      exact (hUderiv ⟨q, hq⟩).differentiableWithinAt
    · have hF : ContinuousOn (fun q : ℝ => F q (U q)) (Set.Ici t₀) := by
        apply hcont.comp (continuous_id.continuousOn.prodMk hUon)
        intro q hq
        exact ⟨hq, Set.mem_univ _⟩
      apply hF.congr
      intro q hq
      simpa [U, max_eq_left (show t₀ ≤ q from hq)] using
        (hUderiv ⟨q, hq⟩).derivWithin (uniqueDiffOn_Ici t₀ q hq)
  refine ⟨u, ⟨hu0, hucont, hUcdiff, hUderiv⟩, ?_⟩
  intro v hv
  rcases hv with ⟨hv0, hvcont, hvcdiff, hvderiv⟩
  let V : ℝ → E := fun q => v ⟨max q t₀, by simp⟩
  have hVcontinuous : Continuous V := by
    apply hvcont.comp
    exact Continuous.subtype_mk (continuous_id.max continuous_const) _
  have hVcont : ContinuousOn V (Set.Ici t₀) := hVcontinuous.continuousOn
  have hstart : U t₀ = V t₀ := by
    calc
      U t₀ = u ⟨t₀, by simp⟩ := by simp [U]
      _ = u₀ := hu0
      _ = v ⟨t₀, by simp⟩ := hv0.symm
      _ = V t₀ := by simp [V]
  funext t
  have hU_Icc : ContinuousOn U (Set.Icc t₀ (t : ℝ)) :=
    hUon.mono (by intro q hq; exact hq.1)
  have hV_Icc : ContinuousOn V (Set.Icc t₀ (t : ℝ)) :=
    hVcont.mono (by intro q hq; exact hq.1)
  have hU_Ico : ∀ q ∈ Set.Ico t₀ (t : ℝ),
      HasDerivWithinAt U (F q (U q)) (Set.Ici q) q := by
    intro q hq
    have hqright := (hUderiv ⟨q, hq.1⟩).mono (by
      intro x hx
      exact hq.1.trans hx)
    simpa [U, max_eq_left hq.1] using hqright
  have hV_Ico : ∀ q ∈ Set.Ico t₀ (t : ℝ),
      HasDerivWithinAt V (F q (V q)) (Set.Ici q) q := by
    intro q hq
    have hqright := (hvderiv ⟨q, hq.1⟩).mono (by
      intro x hx
      exact hq.1.trans hx)
    simpa [V, max_eq_left hq.1] using hqright
  have heq : Set.EqOn U V (Set.Icc t₀ (t : ℝ)) := by
    apply cauchy_lipschitz_eqOn_Icc F t₀ (t : ℝ) L hL hlip
    · exact hU_Icc
    · exact hU_Ico
    · exact hV_Icc
    · exact hV_Ico
    · exact hstart
  have htmem : (t : ℝ) ∈ Set.Icc t₀ (t : ℝ) := ⟨t.property, le_rfl⟩
  have hUV : U t = V t := heq htmem
  simpa [U, V, max_eq_left (show t₀ ≤ (t : ℝ) from t.property)] using hUV.symm
