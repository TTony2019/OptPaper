import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_2

open ERealFunction Filter

/-- On the constraint set, the extended-real objective tests only feasible points. -/
theorem constrained_objective_subgradient_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (C : Set H) {x w : H} (hx : x ∈ C) :
    w ∈ subdifferential (fun y => (f y : EReal) + indicatorFunction C y) x ↔
      ∀ y ∈ C, inner ℝ (y - x) w + f x ≤ f y := by
  classical
  rw [mem_subdifferential_iff]
  change (∀ y, (inner ℝ (y - x) w : EReal) + ((f x : EReal) + indicatorFunction C x) ≤
    (f y : EReal) + indicatorFunction C y) ↔ _
  rw [indicatorFunction_apply, if_pos hx, add_zero]
  constructor
  · intro h y hy
    simpa only [indicatorFunction_apply, if_pos hy, add_zero, ← EReal.coe_add,
      EReal.coe_le_coe_iff] using h y
  · intro h y
    by_cases hy : y ∈ C
    · simpa only [indicatorFunction_apply, if_pos hy, add_zero, ← EReal.coe_add,
        EReal.coe_le_coe_iff] using h y hy
    · simp [hy]

private noncomputable def impactIncoming (t : ℝ) : ℝ := 1 - Real.exp (1 - t)

private noncomputable def impactOutgoing (r t : ℝ) : ℝ := r * (Real.exp (1 - t) - 1)

private noncomputable def impactPath (r t : ℝ) : ℝ :=
  if t ≤ 1 then impactIncoming t else impactOutgoing r t

private theorem impactIncoming_deriv (t : ℝ) :
    HasDerivAt impactIncoming (Real.exp (1 - t)) t := by
  have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).exp
  simpa [impactIncoming] using (hasDerivAt_const t (1 : ℝ)).sub h

private theorem impactOutgoing_deriv (r t : ℝ) :
    HasDerivAt (impactOutgoing r) (-r * Real.exp (1 - t)) t := by
  have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).exp
  simpa [impactOutgoing] using (h.sub_const 1).const_mul r

private theorem impactPath_left (r : ℝ) :
    Set.EqOn (impactPath r) impactIncoming (Set.Iic 1) :=
  fun t ht => if_pos (Set.mem_Iic.mp ht)

private theorem impactPath_right (r : ℝ) :
    Set.EqOn (impactPath r) (impactOutgoing r) (Set.Ici 1) := by
  intro t ht
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht'
  · simp [impactPath, impactIncoming, impactOutgoing]
  · exact if_neg ht'.not_ge

/-- A half-line example with linear viscous damping and dissipative velocity jumps. -/
theorem constrained_adige_v_remark :
    ∃ x : Set.Icc (0 : ℝ) 1 → ℝ → ℝ,
      (∀ r, Continuous (x r) ∧ x r 0 = 1 - Real.exp 1 ∧
        HasDerivAt (x r) (Real.exp 1) 0 ∧ x r 1 = 0 ∧
        (∀ t ≥ 0, x r t ∈ Set.Iic 0) ∧
        HasDerivWithinAt (x r) 1 (Set.Iic 1) 1 ∧
        HasDerivWithinAt (x r) (-(r : ℝ)) (Set.Ici 1) 1 ∧
        ∀ t ≥ 0, t ≠ 1 → DifferentiableAt ℝ (x r) t ∧
          ∃ a, HasDerivAt (deriv (x r)) a t ∧
            ∃ w ∈ subdifferential
                (fun y : ℝ => (0 : EReal) + indicatorFunction (Set.Iic 0) y) (x r t),
              a + deriv (x r) t + w = 0) ∧
      ∀ r s, r ≠ s → x r 2 ≠ x s 2 := by
  refine ⟨fun r => impactPath r, ?_, ?_⟩
  · intro r
    have hbefore (t : ℝ) (ht : t < 1) :
        impactPath r =ᶠ[nhds t] impactIncoming := by
      have h : ∀ᶠ s : ℝ in nhds t, s < 1 := Iio_mem_nhds ht
      filter_upwards [h] with s hs
      exact impactPath_left r (Set.mem_Iic.mpr hs.le)
    have hafter (t : ℝ) (ht : 1 < t) :
        impactPath r =ᶠ[nhds t] impactOutgoing r := by
      have h : ∀ᶠ s : ℝ in nhds t, 1 < s := Ioi_mem_nhds ht
      filter_upwards [h] with s hs
      exact impactPath_right r (Set.mem_Ici.mpr hs.le)
    have hleft : HasDerivWithinAt (impactPath r) 1 (Set.Iic 1) 1 := by
      simpa using (impactIncoming_deriv 1).hasDerivWithinAt.congr_of_mem
        (impactPath_left r) (Set.mem_Iic.mpr le_rfl)
    have hright : HasDerivWithinAt (impactPath r) (-(r : ℝ)) (Set.Ici 1) 1 := by
      simpa using (impactOutgoing_deriv r 1).hasDerivWithinAt.congr_of_mem
        (impactPath_right r) (Set.mem_Ici.mpr le_rfl)
    have hcont : Continuous (impactPath r) := by
      rw [continuous_iff_continuousAt]
      intro t
      rcases lt_trichotomy t 1 with ht | rfl | ht
      · exact ((impactIncoming_deriv t).congr_of_eventuallyEq (hbefore t ht)).continuousAt
      · rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici, continuousWithinAt_union]
        exact ⟨hleft.continuousWithinAt, hright.continuousWithinAt⟩
      · exact ((impactOutgoing_deriv r t).congr_of_eventuallyEq (hafter t ht)).continuousAt
    have hfeas (t : ℝ) : impactPath r t ∈ Set.Iic 0 := by
      rcases le_or_gt t 1 with ht | ht
      · rw [impactPath_left r ht, Set.mem_Iic, impactIncoming, sub_nonpos]
        simpa using Real.exp_le_exp.mpr (sub_nonneg.mpr ht)
      · rw [impactPath_right r ht.le, Set.mem_Iic, impactOutgoing]
        apply mul_nonpos_of_nonneg_of_nonpos r.2.1
        rw [sub_nonpos]
        simpa using Real.exp_le_exp.mpr (sub_nonpos.mpr ht.le)
    refine ⟨hcont, by simp [impactPath, impactIncoming],
      ?_, by simp [impactPath, impactIncoming], fun t _ => hfeas t, hleft, hright, ?_⟩
    · simpa using (impactIncoming_deriv 0).congr_of_eventuallyEq (hbefore 0 zero_lt_one)
    · intro t _ ht
      have hw : (0 : ℝ) ∈ subdifferential
          (fun y : ℝ => (0 : EReal) + indicatorFunction (Set.Iic 0) y) (impactPath r t) := by
        apply (constrained_objective_subgradient_iff (fun _ : ℝ => 0)
          (Set.Iic 0) (w := 0) (hfeas t)).mpr
        intro y _
        simp
      rcases lt_or_gt_of_ne ht with ht | ht
      · have hx := (impactIncoming_deriv t).congr_of_eventuallyEq (hbefore t ht)
        have hv : deriv (impactPath r) =ᶠ[nhds t] fun s => Real.exp (1 - s) :=
          Filter.Eventually.mono (Iio_mem_nhds ht) fun s hs =>
            ((impactIncoming_deriv s).congr_of_eventuallyEq (hbefore s hs)).deriv
        have ha : HasDerivAt (fun s : ℝ => Real.exp (1 - s)) (-Real.exp (1 - t)) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).exp
        exact ⟨hx.differentiableAt, _, ha.congr_of_eventuallyEq hv, 0, hw, by simp [hx.deriv]⟩
      · have hx := (impactOutgoing_deriv r t).congr_of_eventuallyEq (hafter t ht)
        have hv : deriv (impactPath r) =ᶠ[nhds t] fun s => -(r : ℝ) * Real.exp (1 - s) :=
          Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs =>
            ((impactOutgoing_deriv r s).congr_of_eventuallyEq (hafter s hs)).deriv
        have ha : HasDerivAt (fun s : ℝ => -(r : ℝ) * Real.exp (1 - s))
            ((r : ℝ) * Real.exp (1 - t)) t := by
          simpa using ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).exp).const_mul (-(r : ℝ)))
        exact ⟨hx.differentiableAt, _, ha.congr_of_eventuallyEq hv, 0, hw, by simp [hx.deriv]⟩
  · intro r s hrs heq
    have ht : (1 : ℝ) ≤ 2 := by norm_num
    change impactPath r 2 = impactPath s 2 at heq
    rw [impactPath_right r ht, impactPath_right s ht, impactOutgoing, impactOutgoing] at heq
    have he : Real.exp (1 - 2) - 1 ≠ 0 := by
      apply ne_of_lt
      rw [sub_neg, ← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      norm_num
    exact hrs (Subtype.ext (mul_right_cancel₀ he heq))
