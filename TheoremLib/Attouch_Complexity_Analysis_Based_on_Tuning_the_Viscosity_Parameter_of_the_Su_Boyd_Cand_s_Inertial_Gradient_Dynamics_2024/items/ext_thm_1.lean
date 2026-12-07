import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_1

namespace AttouchComplexity

/-- The Lyapunov energy used for the `t⁻²` AVD value estimate. -/
noncomputable def avdLyapunovEnergy {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (P : AVDProblem H) (α : ℝ) (xStar : H)
    (x v : ℝ → H) (t : ℝ) : ℝ :=
  t ^ 2 * (P.f (x t) - sInf (Set.range P.f)) +
    (1 / 2 : ℝ) * ‖(α - 1) • (x t - xStar) + t • v t‖ ^ 2

private theorem avd_convex_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ y : H, HasFDerivAt f (innerSL ℝ (grad y)) y) {y z : H} :
    f y - f z ≤ inner ℝ (grad y) (y - z) := by
  let g : ℝ → ℝ := fun s => f (y + s • (z - y))
  have hgconvex : ConvexOn ℝ Set.univ g := by
    let ell : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y z
    have h' : ConvexOn ℝ Set.univ (f ∘ ell) := by
      simpa [ell] using hconvex.comp_affineMap ell
    apply h'.congr
    intro s _
    simp [g, ell, AffineMap.lineMap_apply_module', add_comm]
  have hline : HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) 0 := by
    convert (hasDerivAt_id (𝕜 := ℝ) 0).smul_const (z - y) |>.const_add y using 1
    all_goals simp
  have hg : HasDerivAt g (inner ℝ (grad y) (z - y)) 0 := by
    have hy : HasFDerivAt f (innerSL ℝ (grad y)) (y + (0 : ℝ) • (z - y)) := by
      simpa using hgrad y
    simpa only [g, innerSL_apply_apply] using hy.comp_hasDerivAt 0 hline
  have hslope := hgconvex.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hg
  norm_num [slope, g] at hslope
  rw [show y - z = -(z - y) by module, inner_neg_right]
  linarith

private theorem avd_lyapunov_energy_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : AVDProblem H) (α t0 : ℝ) (xStar : H) (x v a : ℝ → H)
    (hgrad : ∀ y : H, HasFDerivAt P.f (innerSL ℝ (P.grad y)) y)
    (ht0pos : 0 < t0) (hx : ∀ t, t0 ≤ t → HasDerivAt x (v t) t)
    (hv : ∀ t, t0 ≤ t → HasDerivAt v (a t) t)
    (hode : ∀ t, t0 ≤ t → a t + (α / t) • v t + P.grad (x t) = 0)
    (t : ℝ) (ht : t0 ≤ t) :
    HasDerivAt (avdLyapunovEnergy P α xStar x v)
      (t * (2 * (P.f (x t) - sInf (Set.range P.f)) -
        (α - 1) * inner ℝ (P.grad (x t)) (x t - xStar))) t := by
  have htpos : 0 < t := lt_of_lt_of_le ht0pos ht
  have hu := (hx t ht).sub_const xStar
  have hgap : HasDerivAt (fun s => P.f (x s) - sInf (Set.range P.f))
      (inner ℝ (P.grad (x t)) (v t)) t := by
    simpa only [innerSL_apply_apply] using
      ((hgrad (x t)).comp_hasDerivAt t (hx t ht)).sub_const (sInf (Set.range P.f))
  have hw : HasDerivAt (fun s => (α - 1) • (x s - xStar) + s • v s)
      (α • v t + t • a t) t := by
    convert (hu.const_smul (α - 1)).add ((hasDerivAt_id t).smul (hv t ht)) using 1
    all_goals simp [id]
    all_goals module
  have hacc : t • a t = -α • v t - t • P.grad (x t) := by
    have hacc0 : a t = -(α / t) • v t - P.grad (x t) := by
      calc
        a t = -((α / t) • v t + P.grad (x t)) :=
          eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hode t ht)
        _ = -(α / t) • v t - P.grad (x t) := by module
    rw [hacc0, smul_sub, smul_smul]
    have hscalar : t * -(α / t) = -α := by field_simp [htpos.ne']
    rw [hscalar]
  have hw' : α • v t + t • a t = -t • P.grad (x t) := by rw [hacc]; module
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1
    all_goals ring
  have hA := hsq.mul hgap
  have hB := hw.norm_sq.const_mul (1 / 2 : ℝ)
  rw [hw'] at hB
  change HasDerivAt (fun s => s ^ 2 * (P.f (x s) - sInf (Set.range P.f)) +
    (1 / 2 : ℝ) * ‖(α - 1) • (x s - xStar) + s • v s‖ ^ 2) _ t
  convert hA.add hB using 1
  rw [show t ^ 2 = t * t by ring]
  simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  rw [real_inner_comm (v t) (P.grad (x t))]
  rw [← inner_sub_right]
  rw [real_inner_comm (x t - xStar) (P.grad (x t))]
  ring

/-- The AVD Lyapunov value estimate (36)--(38). -/
theorem avd_lyapunov_value_estimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (S : Set H)
    (α t0 : ℝ) (xStar : H) (x v a : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ P.f) (hmin : xStar ∈ S ∧
      (∀ z, z ∈ S ↔ P.f z = sInf (Set.range P.f)) ∧
      ∀ y, sInf (Set.range P.f) ≤ P.f y) (hα : 3 ≤ α)
    (hsol : IsAVDTrajectory P α t0 x v a) :
    (∀ t, t0 ≤ t → avdLyapunovEnergy P α xStar x v t ≤
      avdLyapunovEnergy P α xStar x v t0) ∧
    ∀ t, t0 ≤ t → P.f (x t) - sInf (Set.range P.f) ≤
      avdLyapunovEnergy P α xStar x v t0 / t ^ 2 := by
  rcases hsol with ⟨⟨hfdiff, hfderiv⟩, ht0pos, hx, hv, hode⟩
  have hgrad (y : H) : HasFDerivAt P.f (innerSL ℝ (P.grad y)) y := by
    apply (hfdiff y).hasFDerivAt.congr_fderiv
    ext w
    simpa [innerSL_apply_apply] using hfderiv y w
  have hxstar : P.f xStar = sInf (Set.range P.f) := (hmin.2.1 xStar).mp hmin.1
  have hderiv_nonpos : ∀ t, t0 ≤ t → deriv (avdLyapunovEnergy P α xStar x v) t ≤ 0 := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0pos ht
    have hgap : 0 ≤ P.f (x t) - sInf (Set.range P.f) := sub_nonneg.mpr (hmin.2.2 _)
    have hsupport := avd_convex_gap_le_inner_gradient P.f P.grad hconvex hgrad
      (y := x t) (z := xStar)
    rw [hxstar] at hsupport
    rw [(avd_lyapunov_energy_hasDerivAt P α t0 xStar x v a hgrad ht0pos hx hv hode t ht).deriv]
    have hinner : 0 ≤ inner ℝ (P.grad (x t)) (x t - xStar) := hgap.trans hsupport
    have hbracket : 2 * (P.f (x t) - sInf (Set.range P.f)) -
        (α - 1) * inner ℝ (P.grad (x t)) (x t - xStar) ≤ 0 := by
      calc
        2 * (P.f (x t) - sInf (Set.range P.f)) -
            (α - 1) * inner ℝ (P.grad (x t)) (x t - xStar) ≤
            2 * inner ℝ (P.grad (x t)) (x t - xStar) -
              (α - 1) * inner ℝ (P.grad (x t)) (x t - xStar) := by linarith
        _ = (3 - α) * inner ℝ (P.grad (x t)) (x t - xStar) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hinner
    exact mul_nonpos_of_nonneg_of_nonpos htpos.le hbracket
  have hanti : AntitoneOn (avdLyapunovEnergy P α xStar x v) (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0)
    · intro u hu
      exact (avd_lyapunov_energy_hasDerivAt P α t0 xStar x v a hgrad ht0pos hx hv hode u
        hu).continuousAt.continuousWithinAt
    · intro u hu
      have hut : t0 ≤ u := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hu)
      exact (avd_lyapunov_energy_hasDerivAt P α t0 xStar x v a hgrad ht0pos hx hv hode u
        hut).differentiableAt.differentiableWithinAt
    · intro u hu
      have hut : t0 ≤ u := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hu)
      simpa using hderiv_nonpos u hut
  constructor
  · intro t ht
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  · intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0pos ht
    have htsq : 0 < t ^ 2 := sq_pos_of_pos htpos
    have hterm : t ^ 2 * (P.f (x t) - sInf (Set.range P.f)) ≤
        avdLyapunovEnergy P α xStar x v t := by
      unfold avdLyapunovEnergy
      nlinarith [sq_nonneg ‖(α - 1) • (x t - xStar) + t • v t‖]
    apply (le_div_iff₀ htsq).2
    nlinarith [hterm, hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht]

end AttouchComplexity
