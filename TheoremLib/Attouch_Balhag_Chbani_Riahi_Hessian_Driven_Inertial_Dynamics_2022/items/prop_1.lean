import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_5
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.thm_2
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_2

namespace AttouchBalhagChbaniRiahi2022

private theorem proposition1_w_eq (t0 beta : ℝ) (d : ℝ -> ℝ) (alpha t : ℝ) :
    wCoefficientOn t0 (fun s => beta / s + d s * s ^ (alpha - 3)) (fun _ => beta) t =
      d t * t ^ (alpha - 3) := by
  simp [wCoefficientOn]

private theorem proposition1_w_deriv_identity {t0 alpha : ℝ} {d : ℝ -> ℝ}
    (ht0 : 0 < t0) (hd : ContDiffOn ℝ 1 d (Set.Ici t0)) {t : ℝ} (ht : t ∈ Set.Ici t0) :
    t * derivWithin (fun s => d s * s ^ (alpha - 3)) (Set.Ici t0) t =
      (alpha - 3) * (d t * t ^ (alpha - 3)) +
        t ^ (alpha - 2) * derivWithin d (Set.Ici t0) t := by
  have htpos : 0 < t := ht0.trans_le ht
  have htne : t ≠ 0 := ne_of_gt htpos
  have hd' := (hd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hp : HasDerivAt (fun s : ℝ => s ^ (alpha - 3))
      ((alpha - 3) * t ^ ((alpha - 3) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl htne)
  have hpow1 : t * t ^ (alpha - 4) = t ^ (alpha - 3) := by
    calc
      t * t ^ (alpha - 4) = t ^ (1 : ℝ) * t ^ (alpha - 4) := by rw [Real.rpow_one]
      _ = t ^ (1 + (alpha - 4)) := (Real.rpow_add htpos _ _).symm
      _ = t ^ (alpha - 3) := by ring_nf
  have hpow2 : t * t ^ (alpha - 3) = t ^ (alpha - 2) := by
    calc
      t * t ^ (alpha - 3) = t ^ (1 : ℝ) * t ^ (alpha - 3) := by rw [Real.rpow_one]
      _ = t ^ (1 + (alpha - 3)) := (Real.rpow_add htpos _ _).symm
      _ = t ^ (alpha - 2) := by ring_nf
  change t * derivWithin (d * fun s : ℝ => s ^ (alpha - 3)) (Set.Ici t0) t = _
  rw [(hd'.mul hp.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici t0 t ht)]
  rw [show alpha - 3 - 1 = alpha - 4 by ring]
  calc
    t * (derivWithin d (Set.Ici t0) t * t ^ (alpha - 3) + d t * ((alpha - 3) * t ^ (alpha - 4))) =
        (t * t ^ (alpha - 3)) * derivWithin d (Set.Ici t0) t + (alpha - 3) * d t *
          (t * t ^ (alpha - 4)) := by ring
    _ = _ := by rw [hpow1, hpow2]; ring

private theorem tailIntegrable_of_nonzero_const_mul {t0 c : ℝ} {u : ℝ -> ℝ}
  (hc : c ≠ 0) (h : TailIntegrable t0 (fun t => c * u t)) :
    TailIntegrable t0 u := by
  unfold TailIntegrable at h ⊢
  simpa [hc, mul_assoc] using h.const_mul c⁻¹

/-- Proposition 1, the nonincreasing positive `d` specialization. -/
theorem proposition_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 alpha beta : ℝ) (d : ℝ -> ℝ) (f : H -> ℝ) (x : ℝ -> H)
    (ht0 : 0 < t0) (halpha : 1 < alpha) (hbeta_pos : 0 < beta)
    (hdpos : ∀ t ∈ Set.Ici t0, 0 < d t) (hdmono : AntitoneOn d (Set.Ici t0))
    (hd : ContDiffOn ℝ 1 d (Set.Ici t0))
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f)
    (hmin : (Optimization.argminSet f).Nonempty)
    (hx : IsClassicalIGSSolution t0 f x (fun t => alpha / t) (fun _ => beta)
      (fun t => beta / t + d t * t ^ (alpha - 3))) :
    HasRate (fun t => f (x t) - Optimization.minimumValue f) (fun t => (t ^ (alpha - 1) * d t)⁻¹) ∧
      TailIntegrable t0 (fun t => -derivWithin d (Set.Ici t0) t * t ^ (alpha - 1) *
        (f (x t) - Optimization.minimumValue f)) ∧
      TailIntegrable t0 (fun t => t ^ (alpha - 1) * d t * ‖gradient f (x t)‖ ^ 2) := by
  rcases hmin with ⟨z, hz⟩
  let b := fun t : ℝ => beta / t + d t * t ^ (alpha - 3)
  have hw_eq : wCoefficientOn t0 b (fun _ => beta) = fun t => d t * t ^ (alpha - 3) :=
    funext (proposition1_w_eq t0 beta d alpha)
  have htpos (t : ℝ) (ht : t ∈ Set.Ici t0) : 0 < t := ht0.trans_le ht
  have hW : ContDiffOn ℝ 1 (fun t => d t * t ^ (alpha - 3)) (Set.Ici t0) :=
    hd.mul (contDiffOn_id.rpow_const_of_ne (fun t ht => (htpos t ht).ne'))
  have hB : ContDiffOn ℝ 1 b (Set.Ici t0) :=
    (contDiffOn_const.div contDiffOn_id (fun t ht => (htpos t ht).ne')).add hW
  have hB_pos (t : ℝ) (ht : t ∈ Set.Ici t0) : 0 < b t :=
    add_pos (div_pos hbeta_pos (htpos t ht))
      (mul_pos (hdpos t ht) (Real.rpow_pos_of_pos (htpos t ht) _))
  have hG2 : ∀ t ∈ Set.Ici t0,
      derivWithin (fun _ : ℝ => beta) (Set.Ici t0) t + beta / t < b t := by
    intro t ht
    have hpos : 0 < d t * t ^ (alpha - 3) :=
      mul_pos (hdpos t ht) (Real.rpow_pos_of_pos (htpos t ht) _)
    simpa [b] using hpos
  have hG3 : ∀ t ∈ Set.Ici t0,
      t * derivWithin (wCoefficientOn t0 b (fun _ => beta)) (Set.Ici t0) t ≤
        (alpha - 3) * wCoefficientOn t0 b (fun _ => beta) t := by
    intro t ht
    rw [hw_eq, proposition1_w_deriv_identity ht0 hd ht]
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg (htpos t ht).le (alpha - 2)) (hdmono.derivWithin_nonpos (x := t))
    linarith
  have hw_diff : DifferentiableOn ℝ (wCoefficientOn t0 b (fun _ => beta)) (Set.Ici t0) := by
    rw [hw_eq]
    exact hW.differentiableOn one_ne_zero
  rcases theorem_3_2 t0 alpha f x (fun _ : ℝ => beta) b z hf hz hx ht0 halpha
      contDiffOn_const hB hw_diff hB_pos (fun _ _ => hbeta_pos.le) hG2 hG3 with
    ⟨_, hrate, hvalue, hgradient⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold HasRate at hrate ⊢
    rw [Asymptotics.isBigO_iff] at hrate ⊢
    rcases hrate with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    filter_upwards [hc, Filter.eventually_ge_atTop t0] with t hrate_t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    have hpow : t ^ 2 * (d t * t ^ (alpha - 3)) = t ^ (alpha - 1) * d t := by
      calc
        t ^ 2 * (d t * t ^ (alpha - 3)) = d t * (t ^ 2 * t ^ (alpha - 3)) := by ring
        _ = d t * (t ^ (2 : ℝ) * t ^ (alpha - 3)) := by norm_num
        _ = d t * t ^ (2 + (alpha - 3)) := by rw [Real.rpow_add htpos]
        _ = t ^ (alpha - 1) * d t := by ring_nf
    rw [hw_eq] at hrate_t
    rw [hpow] at hrate_t
    exact hrate_t
  · unfold TailIntegrable at hvalue ⊢
    apply hvalue.congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    have hid := proposition1_w_deriv_identity (alpha := alpha) ht0 hd ht
    rw [hw_eq]
    have htpos : 0 < t := htpos t ht
    have hpow : t * t ^ (alpha - 2) = t ^ (alpha - 1) := by
      calc
        t * t ^ (alpha - 2) = t ^ (1 : ℝ) * t ^ (alpha - 2) := by rw [Real.rpow_one]
        _ = t ^ (1 + (alpha - 2)) := (Real.rpow_add htpos _ _).symm
        _ = t ^ (alpha - 1) := by ring_nf
    rw [hid]
    calc
      t * ((alpha - 3) * (d t * t ^ (alpha - 3)) -
          ((alpha - 3) * (d t * t ^ (alpha - 3)) + t ^ (alpha - 2) *
            derivWithin d (Set.Ici t0) t)) *
          (f (x t) - Optimization.minimumValue f) =
          -(t * t ^ (alpha - 2)) * derivWithin d (Set.Ici t0) t *
            (f (x t) - Optimization.minimumValue f) := by ring
      _ = -derivWithin d (Set.Ici t0) t * t ^ (alpha - 1) *
          (f (x t) - Optimization.minimumValue f) := by rw [hpow]; ring
  · apply tailIntegrable_of_nonzero_const_mul (ne_of_gt hbeta_pos)
    unfold TailIntegrable at hgradient ⊢
    apply hgradient.congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    have hpow : t ^ 2 * (d t * t ^ (alpha - 3)) = t ^ (alpha - 1) * d t := by
      calc
        t ^ 2 * (d t * t ^ (alpha - 3)) = d t * (t ^ 2 * t ^ (alpha - 3)) := by ring
        _ = d t * (t ^ (2 : ℝ) * t ^ (alpha - 3)) := by norm_num
        _ = d t * t ^ (2 + (alpha - 3)) := by rw [Real.rpow_add htpos]
        _ = t ^ (alpha - 1) * d t := by ring_nf
    rw [hw_eq]
    calc
      t ^ 2 * beta * (d t * t ^ (alpha - 3)) * ‖gradient f (x t)‖ ^ 2 =
          beta * (t ^ 2 * (d t * t ^ (alpha - 3))) * ‖gradient f (x t)‖ ^ 2 := by ring
      _ = beta * (t ^ (alpha - 1) * d t * ‖gradient f (x t)‖ ^ 2) := by rw [hpow]; ring

end AttouchBalhagChbaniRiahi2022
