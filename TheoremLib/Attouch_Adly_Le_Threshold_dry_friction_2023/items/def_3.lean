import Mathlib
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_2
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_6

recall ERealFunction.moreauEnvelope

/-- The Moreau envelope of a proper lower semicontinuous convex function on a real
Hilbert space attains its defining minimum. -/
theorem def_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (_hproper : ERealFunction.IsProper fun y => (f y : EReal))
    (lam : ERealFunction.PosReal) (x : H) :
    ∃ p : H, ERealFunction.moreauEnvelope f lam x =
        (f p : EReal) + ((‖x - p‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) ∧
      ∀ y : H, ERealFunction.moreauEnvelope f lam x ≤
        (f y : EReal) + ((‖x - y‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal) := by
  let obj (y : H) : EReal := (f y : EReal) + ((‖x - y‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal)
  let c : EReal := ((lam : ℝ) : EReal)
  have hc : 0 < c := EReal.coe_pos.mpr lam.2
  have hct : c ≠ ⊤ := EReal.coe_ne_top _
  have hscale (y : H) : ERealFunction.proximalObjective (lam • f) x y = c * obj y := by
    have hquad : (lam : ℝ) * (‖x - y‖ ^ 2 / (2 * (lam : ℝ))) =
        (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
      field_simp [lam.2.ne']
    dsimp only [obj]
    rw [ERealFunction.proximalObjective, ERealFunction.posReal_smul_apply,
      EReal.left_distrib_of_nonneg_of_ne_top hc.le hct]
    change c * (f y : EReal) + _ =
      c * (f y : EReal) + ((lam : ℝ) : EReal) * ((‖x - y‖ ^ 2 / (2 * (lam : ℝ)) : ℝ) : EReal)
    rw [← EReal.coe_mul, hquad]
  obtain ⟨p, hp, _⟩ := ERealFunction.hasUniqueProxPoint_of_mem_gammaZero
    (ERealFunction.smul_mem_gammaZero f hf lam) x
  unfold ERealFunction.proximalPoints at hp
  rw [ERealFunction.mem_argmin_iff, isMinOn_univ_iff] at hp
  have hmin (y : H) : obj p ≤ obj y := by
    have h := hp y
    rw [hscale, hscale, EReal.mul_comm c (obj p)] at h
    have hdiv := (EReal.le_div_iff_mul_le hc hct).2 h
    rwa [← EReal.mul_div, EReal.mul_div_cancel (ne_bot_of_gt hc) hct hc.ne'] at hdiv
  have henv : ERealFunction.moreauEnvelope f lam x = ⨅ y : H, obj y := by
    simp only [ERealFunction.moreauEnvelope_apply, obj, div_eq_mul_inv, one_mul, mul_comm]
    rfl
  rw [henv]
  exact ⟨p, le_antisymm (iInf_le obj p) (le_iInf hmin), iInf_le obj⟩
