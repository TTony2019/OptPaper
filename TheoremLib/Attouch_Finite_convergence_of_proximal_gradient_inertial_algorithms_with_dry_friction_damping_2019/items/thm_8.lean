import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.thm_2
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.algo_8
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_2
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_3
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_5
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_6
import Mathlib

namespace Attouch2019

private theorem selected_extended_prox_value_ne_top_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (hproper : ERealFunction.IsProper f) {lam : ℝ} (hlam : 0 < lam)
    (x p : H) (hp : IsExtendedProximalPoint f lam x p) : f p ≠ ⊤ := by
  obtain ⟨w, hw⟩ := hproper.2
  have hw_top : f w ≠ ⊤ := ne_of_lt ((ERealFunction.mem_dom_iff f w).mp hw)
  intro hp_top
  have h := hp w
  rw [hp_top, EReal.mul_top_of_pos (by exact_mod_cast hlam),
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h
  exact (not_le_of_gt (EReal.add_lt_top
    ((EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
      Or.inl (by exact_mod_cast hlam.le), Or.inl (EReal.coe_ne_top _), Or.inr hw_top⟩)
    (EReal.coe_ne_top _))) h

private theorem extended_moreau_lower_bound_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (prox : ℝ → H → H) (hproper : ERealFunction.IsProper f)
    {lam : ℝ} (hlam : 0 < lam)
    (hprox : ∀ x, IsExtendedProximalPoint f lam x (prox lam x))
    (hinf : ∃ m : ℝ, ∀ z, (m : EReal) ≤ f z) :
    ∃ m : ℝ, ∀ x, m ≤ (extendedMoreauEnvelope f lam x).toReal := by
  rcases hinf with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  intro x
  have hbelow : (m : EReal) ≤ extendedMoreauEnvelope f lam x := by
    unfold extendedMoreauEnvelope
    apply le_iInf
    intro z
    exact (hm z).trans (le_add_of_nonneg_right (by
      exact_mod_cast div_nonneg (sq_nonneg ‖x - z‖) (by positivity : 0 ≤ 2 * lam)))
  have hp_top := selected_extended_prox_value_ne_top_local f hproper hlam x (prox lam x) (hprox x)
  have hterm_top : f (prox lam x) + (‖x - prox lam x‖ ^ 2 / (2 * lam) : ℝ) ≠ ⊤ :=
    EReal.add_ne_top hp_top (EReal.coe_ne_top _)
  have henv_top : extendedMoreauEnvelope f lam x ≠ ⊤ := by
    apply ne_top_of_le_ne_top hterm_top
    unfold extendedMoreauEnvelope
    exact iInf_le _ (prox lam x)
  exact EReal.toReal_le_toReal hbelow (EReal.coe_ne_bot _) henv_top

/-- Theorem 5.1: IPP-DF inherits convergence and finite stopping from the Moreau envelope. -/
theorem ipp_df_converges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (φ : H → ℝ) (subd : H → Set H) (proxφ proxf : ℝ → H → H) (h γ lam r : ℝ)
    (hproper : ERealFunction.IsProper f) (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ (ERealFunction.epigraph f))
    (hinf : ∃ m : ℝ, ∀ z, (m : EReal) ≤ f z) (hlam : 0 < lam)
    (hh : 0 < h) (hγ : 0 < γ) (hφconv : ConvexOn ℝ Set.univ φ) (hφcont : Continuous φ)
    (hφ0 : φ 0 = 0) (hφproper : ∃ z, φ z = φ z)
    (hDF : HasDryFriction φ subd r) (hstep : h ≤ 2 * γ * lam) (x : ℕ → H)
    (halgo : IsIPPDF φ f proxφ proxf h γ lam x) :
    ∃ xlim, Filter.Tendsto x Filter.atTop (nhds xlim) ∧ Summable (fun k => ‖x (k + 1) - x k‖) ∧
      (∃ p ∈ subd 0, p + lam⁻¹ • (xlim - proxf lam xlim) = 0) ∧
      (-lam⁻¹ • (xlim - proxf lam xlim) ∈ interior (subd 0) →
        ∃ K, ∀ k ≥ K, ‖x k - xlim‖ ≤
          ((1 / Real.sqrt (1 + 2 * h * γ)) ^ (k - K) /
            (1 - 1 / Real.sqrt (1 + 2 * h * γ))) * ‖x (K + 1) - x K‖) ∧
      (‖lam⁻¹ • (xlim - proxf lam xlim)‖ < r → ∃ N, ∀ k ≥ N, x k = x N) := by
  let F : H → ℝ := fun z => (extendedMoreauEnvelope f lam z).toReal
  let G : H → H := fun z => lam⁻¹ • (z - proxf lam z)
  have hprox : ∀ z, IsExtendedProximalPoint f lam z (proxf lam z) := fun z => halgo.2.1 lam z hlam
  rcases moreauEnvelope_gradient f proxf hproper hlsc hconv hlam hprox with ⟨hDiff, hDeriv, hLip⟩
  have hgradF : HasGradient F G := by
    refine ⟨hDiff, ?_⟩
    intro z v
    exact congrFun (hDeriv z) v
  have hLpos : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hstepF : h ≤ 2 * γ / lam⁻¹ := by
    field_simp [hlam.ne']
    nlinarith [hstep]
  have hFin : ∃ m : ℝ, ∀ z, m ≤ F z :=
    extended_moreau_lower_bound_local f proxf hproper hlam hprox hinf
  have hIPGDF : IsIPGDF φ F proxφ G h γ x := by
    refine ⟨halgo.1, halgo.2.2.1, ?_⟩
    intro k hk
    refine ⟨?_, ?_⟩
    · rw [hasGradientAt_iff_hasFDerivAt]
      convert (hgradF.1 (x k)).hasFDerivAt using 1
      ext v
      exact (hgradF.2 (x k) v).symm
    have hrec := halgo.2.2.2.2 k hk
    have hscalar : h / (1 + h * γ) * lam⁻¹ = h / (lam * (1 + h * γ)) := by
      field_simp [hlam.ne', (show 0 < 1 + h * γ by positivity).ne']
    simpa [G, smul_smul, hscalar] using hrec
  rcases ipgdf_converges F φ subd proxφ G hgradF lam⁻¹ h γ r hLip hFin hh hγ hLpos
    hφconv hφcont hφ0 hφproper hDF hstepF x hIPGDF with
    ⟨xlim, hlim, hsum, _, _, ⟨p, hp, hpzero⟩⟩
  refine ⟨xlim, hlim, ?_, ⟨p, hp, ?_⟩, ?_, ?_⟩
  · apply (summable_nat_add_iff 1).mp
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsum
  · simpa [G] using hpzero
  · intro hinterior
    have hball : Metric.ball 0 r ⊆ subd 0 := by
      simpa [hDF.subd_eq] using hDF.ball_subset
    rcases ipgdf_geometric_and_finite F φ subd proxφ G lam⁻¹ h γ r x xlim
      hgradF hLip hFin hh hγ hLpos hφconv hφcont hφ0 hφproper hDF
      hstepF hIPGDF hlim (by simpa [G, neg_smul] using hinterior) hball with ⟨K, _, hdist, _, _⟩
    exact ⟨K, hdist⟩
  · intro hnorm
    have hball : Metric.ball 0 r ⊆ subd 0 := by
      simpa [hDF.subd_eq] using hDF.ball_subset
    have hinterior : -G xlim ∈ interior (subd 0) := by
      apply mem_interior_iff_mem_nhds.mpr
      apply Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) hball
      simpa [Metric.mem_ball, dist_zero_right, G] using hnorm
    rcases ipgdf_geometric_and_finite F φ subd proxφ G lam⁻¹ h γ r x xlim
      hgradF hLip hFin hh hγ hLpos hφconv hφcont hφ0 hφproper hDF
      hstepF hIPGDF hlim hinterior hball with ⟨_, _, _, _, hstop⟩
    exact (hstop (by simpa [G] using hnorm)).1

end Attouch2019
