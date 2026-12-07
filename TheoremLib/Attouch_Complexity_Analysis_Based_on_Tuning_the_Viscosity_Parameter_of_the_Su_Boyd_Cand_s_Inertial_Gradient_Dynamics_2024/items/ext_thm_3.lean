import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_def_2

namespace AttouchComplexity

private theorem convex_gradient_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (fgrad : H → H) (fstar : ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hgradient : ∀ x v, fderiv ℝ f x v = inner ℝ (fgrad x) v)
    {x xstar : H} (hxstar : f xstar = fstar) :
    f x - fstar ≤ inner ℝ (fgrad x) (x - xstar) := by
  let g : ℝ → ℝ := fun t => f (x + t • (xstar - x))
  have hconv_g : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun p hp q hq a b ha hb hab => ?_⟩
    dsimp [g]
    have hident : x + ((a * p + b * q) • (xstar - x)) =
        a • (x + p • (xstar - x)) + b • (x + q • (xstar - x)) := by
      calc
        x + ((a * p + b * q) • (xstar - x)) =
            (a + b) • x + ((a * p + b * q) • (xstar - x)) := by simp [hab]
        _ = (a • x + b • x) + ((a * p) • (xstar - x) + (b * q) • (xstar - x)) := by
          simp [add_smul, mul_smul]
        _ = a • (x + p • (xstar - x)) + b • (x + q • (xstar - x)) := by module
    rw [hident]
    exact hconvex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hderiv : HasDerivAt g (inner ℝ (fgrad x) (xstar - x)) 0 := by
    have hline : HasLineDerivAt ℝ f (inner ℝ (fgrad x) (xstar - x)) x (xstar - x) := by
      simpa [hgradient] using
        hdiff.differentiableAt.hasFDerivAt.hasLineDerivAt (xstar - x)
    simpa [g, HasLineDerivAt] using hline
  have hslope : inner ℝ (fgrad x) (xstar - x) ≤ g 1 - g 0 := by
    have h := ConvexOn.le_slope_of_hasDerivAt hconv_g (Set.mem_univ 0) (Set.mem_univ 1)
      (by norm_num : (0 : ℝ) < 1) hderiv
    simpa [slope, div_one] using h
  have hvals : g 1 = f xstar ∧ g 0 = f x := by simp [g]
  rw [hvals.1, hvals.2, hxstar] at hslope
  rw [← neg_sub, inner_neg_right] at hslope
  linarith

/-- The objective-value estimate along a convex gradient-flow trajectory. -/
theorem gradient_flow_value_estimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : AVDProblem H) (S : Set H)
    (x0 : H) (y vy : ℝ → H) (hS : S.Nonempty)
    (hmin : ∀ z, z ∈ S ↔ P.f z = sInf (Set.range P.f))
    (hbounded : BddBelow (Set.range P.f))
    (hconvex : ConvexOn ℝ Set.univ P.f)
    (hflow : IsSteepestDescentTrajectory P x0 y vy) :
    ∀ s, 0 < s → P.f (y s) - sInf (Set.range P.f) ≤
      Metric.infDist x0 S ^ 2 / (2 * s) := by
  rcases hflow with ⟨hgrad, hy0, hyderiv, hode⟩
  let m : ℝ := sInf (Set.range P.f)
  have hS_eq : S = P.f ⁻¹' {m} := by
    ext z
    simpa [m, Set.mem_preimage, Set.mem_singleton_iff] using (hmin z)
  have hSclosed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_singleton.preimage hgrad.1.continuous
  have hSconvex : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    apply (hmin _).mpr
    have hle := hconvex.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    rw [(hmin u).mp hu, (hmin v).mp hv] at hle
    have habm : a • m + b • m = m := by
      simp only [smul_eq_mul]
      calc
        a * m + b * m = (a + b) * m := by ring
        _ = m := by rw [hab]; ring
    rw [habm] at hle
    have hge : m ≤ P.f (a • u + b • v) := by
      apply csInf_le hbounded
      exact ⟨a • u + b • v, rfl⟩
    exact le_antisymm hle hge
  rcases exists_norm_eq_iInf_of_complete_convex hS hSclosed.isComplete hSconvex x0 with
    ⟨xstar, hxstarS, hxstar_min⟩
  have hxstar_dist : Metric.infDist x0 S = ‖x0 - xstar‖ := by
    simpa only [Metric.infDist_eq_iInf, dist_eq_norm] using hxstar_min.symm
  have hxstar_val : P.f xstar = m := by
    simpa [m] using (hmin xstar).mp hxstarS
  let gap : ℝ → ℝ := fun r => P.f (y r) - m
  let energy : ℝ → ℝ := fun r =>
    r * gap r + (1 / 2 : ℝ) * ‖y r - xstar‖ ^ 2
  have hgap_deriv (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt gap (inner ℝ (P.grad (y s)) (vy s)) s := by
    have hcomp := hgrad.1.differentiableAt.hasFDerivAt.comp_hasDerivAt s (hyderiv s hs)
    simpa [gap, Function.comp_def, hgrad.2] using hcomp.sub_const m
  have henergy_deriv (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt energy
        (gap s + s * inner ℝ (P.grad (y s)) (vy s) +
          inner ℝ (y s - xstar) (vy s)) s := by
    have hprod := (hasDerivAt_id s).mul (hgap_deriv s hs)
    have hprod' : HasDerivAt (fun r => r * gap r)
        (gap s + s * inner ℝ (P.grad (y s)) (vy s)) s := by
      simpa [id] using hprod
    have hsq := ((hyderiv s hs).sub_const xstar).norm_sq.const_mul (1 / 2 : ℝ)
    dsimp [energy]
    convert hprod'.add hsq using 1 ; ring
  have henergy_anti : AntitoneOn energy (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro s hs
      exact (henergy_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (henergy_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : 0 ≤ s := interior_subset hs
      have hsupport := convex_gradient_support P.f P.grad m hconvex hgrad.1 hgrad.2 hxstar_val
        (x := y s)
      have hvy : vy s = -P.grad (y s) := eq_neg_of_add_eq_zero_left (hode s hs')
      have hinter : inner ℝ (y s - xstar) (-P.grad (y s)) =
          -inner ℝ (P.grad (y s)) (y s - xstar) := by
        rw [inner_neg_right, real_inner_comm]
      rw [(henergy_deriv s hs').deriv, hvy, inner_neg_right, real_inner_self_eq_norm_sq]
      rw [hinter]
      dsimp [gap] at hsupport ⊢
      nlinarith [sq_nonneg ‖P.grad (y s)‖]
  intro s hspos
  have henergy_le := henergy_anti (by simp) (show s ∈ Set.Ici 0 by exact hspos.le) hspos.le
  have hdist_nonneg : 0 ≤ ‖y s - xstar‖ ^ 2 := sq_nonneg _
  have hbound' : s * gap s ≤ ‖x0 - xstar‖ ^ 2 / 2 := by
    dsimp [energy] at henergy_le
    dsimp [gap]
    rw [hy0] at henergy_le
    nlinarith
  rw [hxstar_dist]
  apply (le_div_iff₀ (by positivity : 0 < 2 * s)).mpr
  dsimp [gap] at hbound'
  nlinarith

end AttouchComplexity
