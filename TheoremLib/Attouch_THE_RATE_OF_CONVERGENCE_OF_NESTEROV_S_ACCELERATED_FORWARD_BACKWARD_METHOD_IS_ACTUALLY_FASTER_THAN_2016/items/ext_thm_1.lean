import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_2

namespace AttouchRate

private theorem phi_convex_first_order {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (phi : H → ℝ) (gradPhi : H → H)
    (hphi : ConvexOn ℝ Set.univ phi)
    (hgrad : ∀ u, HasFDerivAt phi (innerSL ℝ (gradPhi u)) u) (a b : H) :
    phi b ≥ phi a + inner ℝ (gradPhi a) (b - a) := by
  let f : ℝ → ℝ := fun t => phi (a + t • (b - a))
  have hfconv : ConvexOn ℝ Set.univ f := by
    simpa only [f, AffineMap.coe_lineMap, Set.preimage_univ, Function.comp_apply,
      AffineMap.lineMap_apply_module', vsub_eq_sub, vadd_eq_add, add_comm] using
      hphi.comp_affineMap (AffineMap.lineMap a b)
  have hfderiv : HasDerivAt f (inner ℝ (gradPhi a) (b - a)) 0 := by
    have hline : HasFDerivAt (fun t : ℝ => a + t • (b - a))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (b - a)) 0 := by
      fun_prop
    have ha : HasFDerivAt phi (innerSL ℝ (gradPhi a))
        (a + (0 : ℝ) • (b - a)) := by
      convert hgrad a using 1 <;> simp
    convert (ha.comp 0 hline).hasDerivAt using 1 <;> simp
  have hslope := hfconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hfderiv
  simp [f, slope] at hslope
  linarith

private theorem phi_descent_of_lipschitz_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (phi : H → ℝ) (gradPhi : H → H) (L : ℝ)
    (hgrad : ∀ u, HasFDerivAt phi (innerSL ℝ (gradPhi u)) u)
    (hlip : ∀ u v, ‖gradPhi u - gradPhi v‖ ≤ L * ‖u - v‖) (a b : H) :
    phi b ≤ phi a + inner ℝ (gradPhi a) (b - a) + (L / 2) * ‖b - a‖ ^ 2 := by
  let d : H := b - a
  let f : ℝ → ℝ := fun t => phi (a + t • d)
  let q : ℝ → ℝ := fun t => f t - t * inner ℝ (gradPhi a) d - (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hfderiv (t : ℝ) : HasDerivAt f (inner ℝ (gradPhi (a + t • d)) d) t := by
    have hline : HasFDerivAt (fun t : ℝ => a + t • d)
        ((1 : ℝ →L[ℝ] ℝ).smulRight d) t := by
      fun_prop
    convert ((hgrad (a + t • d)).comp t hline).hasDerivAt using 1 <;> simp
  have hqderiv (t : ℝ) : HasDerivAt q
      (inner ℝ (gradPhi (a + t • d)) d - inner ℝ (gradPhi a) d - L * t * ‖d‖ ^ 2) t := by
    change HasDerivAt (fun r => f r - r * inner ℝ (gradPhi a) d -
      (L / 2) * r ^ 2 * ‖d‖ ^ 2) _ t
    convert ((hfderiv t).sub ((hasDerivAt_id t).mul_const (inner ℝ (gradPhi a) d))).sub
      (((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖d‖ ^ 2)) using 1
    · ext r
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      ring
    · simp [id]
      ring
  have hqbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv q t ≤ 0 := by
    intro t ht
    rw [(hqderiv t).deriv]
    have ht0 : 0 ≤ t := ht.1
    have hnorm : 0 ≤ ‖d‖ := norm_nonneg _
    have hl := hlip (a + t • d) a
    have hdist : ‖(a + t • d) - a‖ = t * ‖d‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [hdist] at hl
    calc
      inner ℝ (gradPhi (a + t • d)) d - inner ℝ (gradPhi a) d - L * t * ‖d‖ ^ 2
          ≤ ‖gradPhi (a + t • d) - gradPhi a‖ * ‖d‖ - L * t * ‖d‖ ^ 2 := by
            rw [← inner_sub_left]
            gcongr
            exact real_inner_le_norm _ _
      _ ≤ 0 := by nlinarith
  have hq := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun t _ => (hqderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hqderiv t).differentiableAt.differentiableWithinAt)
    (fun t ht => hqbound t (interior_subset ht)) 0 (by simp) 1 (by simp) (by linarith)
  dsimp [q, f, d] at hq
  norm_num at hq
  linarith

/-- The forward--backward descent inequality. -/
theorem forward_backward_descent_inequality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (psi : H → EReal) (phi : H → ℝ) (gradPhi : H → H) (L s : ℝ)
    (hproper : ERealFunction.IsProper psi) (hlsc : LowerSemicontinuous psi)
    (hpsi : ∀ ⦃u v : H⦄ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
      psi (t • u + (1 - t) • v) ≤ (t : EReal) * psi u + (1 - t : EReal) * psi v)
    (hphi : ConvexOn ℝ Set.univ phi)
    (hgrad : ∀ u, HasFDerivAt phi (innerSL ℝ (gradPhi u)) u)
    (hL : 0 < L) (hs : 0 < s ∧ s ≤ L⁻¹)
    (hlip : ∀ u v, ‖gradPhi u - gradPhi v‖ ≤ L * ‖u - v‖) (x y : H) :
    let hprox := ProximalMapping.ofProper hs.1 hproper hlsc hpsi
    let G := (s⁻¹) • (y - hprox.prox (y - s • gradPhi y))
    psi (y - s • G) + (phi (y - s • G) : EReal) ≤
      psi x + (phi x : EReal) + (inner ℝ G (y - x) : EReal) - (s / 2 * ‖G‖ ^ 2 : ℝ) := by
  intro hprox
  rcases hs with ⟨hs_pos, hs_le⟩
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  let z := hprox.prox (y - s • gradPhi y)
  let G := s⁻¹ • (y - z)
  have hstep : y - s • G = z := by
    have : s • G = y - z := by
      rw [show G = s⁻¹ • (y - z) by rfl, ← mul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    rw [this]
    abel
  change psi (y - s • G) + (phi (y - s • G) : EReal) ≤ _
  rw [hstep]
  have hvec : s⁻¹ • ((y - s • gradPhi y) - z) = G - gradPhi y := by
    calc
      s⁻¹ • ((y - s • gradPhi y) - z) = s⁻¹ • ((y - z) - s • gradPhi y) := by congr 1 <;> abel
      _ = s⁻¹ • (y - z) - s⁻¹ • (s • gradPhi y) := smul_sub _ _ _
      _ = G - gradPhi y := by
        rw [show G = s⁻¹ • (y - z) by rfl, ← mul_smul, inv_mul_cancel₀ hs_ne, one_smul]
  have hsub := hprox.optimality (y - s • gradPhi y)
  rw [ERealFunction.mem_subdifferential_iff] at hsub
  have hproxineq : psi z ≤ psi x + (inner ℝ (G - gradPhi y) (z - x) : EReal) := by
    have hneg : inner ℝ (G - gradPhi y) (z - x) =
        -inner ℝ (G - gradPhi y) (x - z) := by
      rw [show z - x = -(x - z) by abel, inner_neg_right]
    rw [hneg, EReal.coe_neg, ← sub_eq_add_neg]
    apply (EReal.le_sub_iff_add_le (by simp) (by simp)).2
    rw [hvec] at hsub
    rw [real_inner_comm, add_comm]
    exact hsub x
  have hfirst0 := phi_convex_first_order phi gradPhi hphi hgrad y x
  have hfirst : phi y ≤ phi x + inner ℝ (gradPhi y) (y - x) := by
    rw [show x - y = -(y - x) by abel, inner_neg_right] at hfirst0
    linarith
  have hdesc := phi_descent_of_lipschitz_gradient phi gradPhi L hgrad hlip y z
  have hsmooth : phi z ≤ phi x + inner ℝ (gradPhi y) (z - x) +
      (L / 2) * ‖z - y‖ ^ 2 := by
    rw [show z - x = (z - y) + (y - x) by abel, inner_add_right]
    linarith
  have hsmoothE : (phi z : EReal) ≤
      (phi x + inner ℝ (gradPhi y) (z - x) + (L / 2) * ‖z - y‖ ^ 2 : ℝ) := by
    exact_mod_cast hsmooth
  have hinter : psi z + (phi z : EReal) ≤
      psi x + (phi x : EReal) + (inner ℝ G (z - x) : EReal) +
        ((L / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal) := by
    calc
      psi z + (phi z : EReal) ≤
          (psi x + (inner ℝ (G - gradPhi y) (z - x) : EReal)) + (phi z : EReal) := by
        simpa only [add_assoc, add_left_comm, add_comm] using add_le_add_right hproxineq (phi z : EReal)
      _ ≤ (psi x + (inner ℝ (G - gradPhi y) (z - x) : EReal)) +
          ((phi x + inner ℝ (gradPhi y) (z - x) + (L / 2) * ‖z - y‖ ^ 2 : ℝ) : EReal) :=
        by simpa only [add_assoc, add_left_comm, add_comm] using
          add_le_add_left hsmoothE (psi x + (inner ℝ (G - gradPhi y) (z - x) : EReal))
      _ = psi x + (phi x : EReal) + (inner ℝ G (z - x) : EReal) +
          ((L / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal) := by
        have hinner : inner ℝ (G - gradPhi y) (z - x) +
            inner ℝ (gradPhi y) (z - x) = inner ℝ G (z - x) := by
          rw [inner_sub_left]
          ring
        have hinnerE : (inner ℝ (G - gradPhi y) (z - x) : EReal) +
            (inner ℝ (gradPhi y) (z - x) : EReal) = (inner ℝ G (z - x) : EReal) := by
          exact_mod_cast hinner
        simp only [EReal.coe_add]
        rw [show (psi x + ↑(inner ℝ (G - gradPhi y) (z - x))) +
            (↑(phi x) + ↑(inner ℝ (gradPhi y) (z - x)) + ↑(L / 2 * ‖z - y‖ ^ 2 : ℝ)) =
            psi x + ↑(phi x) +
              (↑(inner ℝ (G - gradPhi y) (z - x)) + ↑(inner ℝ (gradPhi y) (z - x))) +
                ↑(L / 2 * ‖z - y‖ ^ 2 : ℝ) by abel]
        rw [hinnerE]
  have hLs : L * s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hs_le hL.le
    rw [mul_inv_cancel₀ (ne_of_gt hL)] at this
    nlinarith
  have hscalar : inner ℝ G (z - x) + L / 2 * ‖z - y‖ ^ 2 ≤
      inner ℝ G (y - x) - s / 2 * ‖G‖ ^ 2 := by
    have hs0 : 0 ≤ s := hs_pos.le
    have hn : 0 ≤ ‖G‖ ^ 2 := sq_nonneg _
    have hz : z = y - s • G := hstep.symm
    have hzy : z - y = -s • G := by rw [hz]; module
    rw [hz, show y - s • G - x = (y - x) - s • G by abel,
      inner_sub_right, inner_smul_right,
      show y - s • G - y = (-s) • G by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (neg_nonpos.mpr hs0),
      real_inner_self_eq_norm_sq]
    nlinarith
  have hscalarE :
      (inner ℝ G (z - x) + L / 2 * ‖z - y‖ ^ 2 : ℝ) ≤
        (inner ℝ G (y - x) - s / 2 * ‖G‖ ^ 2 : ℝ) := hscalar
  calc
    psi z + (phi z : EReal) ≤
        psi x + (phi x : EReal) + (inner ℝ G (z - x) : EReal) +
          ((L / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal) := hinter
    _ = psi x + (phi x : EReal) +
          (inner ℝ G (z - x) + L / 2 * ‖z - y‖ ^ 2 : ℝ) := by
      rw [EReal.coe_add]
      abel
    _ ≤ psi x + (phi x : EReal) +
          (inner ℝ G (y - x) - s / 2 * ‖G‖ ^ 2 : ℝ) := by
      gcongr
    _ = psi x + (phi x : EReal) + (inner ℝ G (y - x) : EReal) -
          (s / 2 * ‖G‖ ^ 2 : ℝ) := by
      rw [EReal.coe_sub, add_sub_assoc]

end AttouchRate
