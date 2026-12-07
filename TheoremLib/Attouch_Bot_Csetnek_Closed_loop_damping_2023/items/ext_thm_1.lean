import Mathlib

open Filter MeasureTheory Set

private theorem hbf_minimum_sInf {H : Type*} (f : H → ℝ) {xStar : H}
    (hxStar : ∀ y, f xStar ≤ f y) : sInf (Set.range f) = f xStar := by
  apply le_antisymm
  · apply csInf_le
    · exact ⟨f xStar, by rintro _ ⟨y, rfl⟩; exact hxStar y⟩
    · exact ⟨xStar, rfl⟩
  · apply le_csInf
    · exact ⟨f xStar, ⟨xStar, rfl⟩⟩
    · rintro _ ⟨y, rfl⟩
      exact hxStar y

/-- A differentiable convex function lies above each of its gradient supports. -/
private theorem hbf_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (gradf : H → H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgradf : ∀ x u,
      HasDerivAt (fun s : ℝ ↦ f (x + s • u)) (inner ℝ (gradf x) u) 0)
    {z : H} (p : H) :
    f p - f z ≤ inner ℝ (gradf p) (p - z) := by
  let g : ℝ → ℝ := fun s => f (p + s • (z - p))
  have hgconv : ConvexOn ℝ Set.univ g := by
    convert hconvex.comp_affineMap (AffineMap.lineMap p z) using 1
    ext s
    simp [g, AffineMap.lineMap_apply, add_comm]
  have hgderiv : HasDerivAt g (inner ℝ (gradf p) (z - p)) 0 := by
    simpa only [g, zero_smul, add_zero] using hgradf p (z - p)
  have hslope := hgconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num) hgderiv
  have hline : inner ℝ (gradf p) (z - p) ≤ f z - f p := by
    have hline' : inner ℝ (gradf p) (z - p) ≤ f (p + (z - p)) - f p := by
      convert hslope using 1 <;> simp [g, slope]
    rw [show p + (z - p) = z by module] at hline'
    exact hline'
  rw [show p - z = -(z - p) by module, inner_neg_right]
  linarith

/-- A right-half-line derivative is an ordinary derivative away from the endpoint. -/
private theorem hbf_hasDerivAt_of_hasDerivWithinAt_Ici {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) (g' : E) (t : ℝ)
    (hg : HasDerivWithinAt g g' (Set.Ici 0) t) (ht : 0 < t) :
    HasDerivAt g g' t :=
  hg.hasDerivAt (Ici_mem_nhds ht)

/-- The HBF equation with the acceleration isolated. -/
private theorem hbf_acceleration_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x v a : ℝ → H) (gradf : H → H) (r t : ℝ)
    (hode : a t + r • v t + gradf (x t) = 0) :
    a t = -r • v t - gradf (x t) := by
  calc
    a t = (a t + r • v t + gradf (x t)) - r • v t - gradf (x t) := by module
    _ = -r • v t - gradf (x t) := by rw [hode, zero_sub, neg_smul]

/-- Chain rule for the potential along a differentiable HBF trajectory. -/
private theorem hbf_potential_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (x v : ℝ → H) (gradf : H → H) (t : ℝ)
    (hC1 : ContDiff ℝ 1 f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0)
    (hx : HasDerivAt x (v t) t) :
    HasDerivAt (fun s ↦ f (x s)) (inner ℝ (gradf (x t)) (v t)) t := by
  have hf' : HasFDerivAt f (fderiv ℝ f (x t)) (x t) :=
    (hC1.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun q : ℝ ↦ x t + q • v t) (v t) 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (c := x t)).add
      ((hasDerivAt_id (x := (0 : ℝ)).smul_const (v t)))) using 1 <;> simp
  have hdir : fderiv ℝ f (x t) (v t) = inner ℝ (gradf (x t)) (v t) := by
    have hfrechet_line : HasDerivAt (fun q : ℝ ↦ f (x t + q • v t))
        (fderiv ℝ f (x t) (v t)) 0 := by
      have hfzero : HasFDerivAt f (fderiv ℝ f (x t)) (x t + (0 : ℝ) • v t) := by
        simpa using hf'
      simpa using hfzero.comp_hasDerivAt 0 hline
    exact hfrechet_line.unique (hgradf (x t) (v t))
  simpa [Function.comp_def, hdir] using hf'.comp_hasDerivAt t hx

/-- The Lyapunov energy used for the basic HBF gap estimate. -/
private theorem hbf_standard_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H)
    (r : ℝ) (hr : 0 < r) (hC1 : ContDiff ℝ 1 f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ (f (x s) - f z) / r ^ 2 +
        (1 / 2 : ℝ) * ‖x s - z + (1 / r) • v s‖ ^ 2)
      (-inner ℝ (gradf (x t)) (x t - z) / r) t := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hx : HasDerivAt x (v t) t :=
    hbf_hasDerivAt_of_hasDerivWithinAt_Ici x (v t) t
      (hderiv t (le_of_lt ht)).1 ht
  have hv : HasDerivAt v (a t) t :=
    hbf_hasDerivAt_of_hasDerivWithinAt_Ici v (a t) t
      (hderiv t (le_of_lt ht)).2 ht
  have hf : HasDerivAt (fun s ↦ f (x s))
      (inner ℝ (gradf (x t)) (v t)) t :=
    hbf_potential_hasDerivAt f x v gradf t hC1 hgradf hx
  have ha : a t = -r • v t - gradf (x t) :=
    hbf_acceleration_eq x v a gradf r t (hode t (le_of_lt ht))
  have hu : HasDerivAt (fun s ↦ x s - z + (1 / r) • v s)
      (v t + (1 / r) • a t) t := by
    simpa using ((hx.sub_const z).add ((hv.const_smul (1 / r))))
  have hnorm := hu.norm_sq
  have hE := ((hf.sub_const (f z)).div_const (r ^ 2)).add
    (hnorm.const_mul (1 / 2 : ℝ))
  convert hE using 1
  rw [ha]
  have hvel : v t + (1 / r) • (-r • v t - gradf (x t)) =
      -(1 / r) • gradf (x t) := by
    calc
      v t + (1 / r) • (-r • v t - gradf (x t)) =
          v t - ((1 / r) * r) • v t - (1 / r) • gradf (x t) := by module
      _ = -(1 / r) • gradf (x t) := by
        rw [show (1 / r) * r = 1 by field_simp]
        module
  rw [hvel]
  simp_rw [inner_smul_right]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, real_inner_comm]
  field_simp [hrne]
  have hcancel (q : ℝ) : r * q * r⁻¹ = q := by
    calc
      r * q * r⁻¹ = (r * r⁻¹) * q := by ring
      _ = q := by rw [mul_inv_cancel₀ hrne, one_mul]
  have hstar : (starRingEnd ℝ) (1 / r) = r⁻¹ := by simp
  rw [hstar]
  ring_nf
  rw [hcancel]
  rw [inner_sub_right, real_inner_comm (gradf (x t)) (x t),
    real_inner_comm (gradf (x t)) z]
  ring

private theorem hbf_standard_energy_deriv_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H)
    (r : ℝ) (hr : 0 < r) (hC1 : ContDiff ℝ 1 f)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ (f (x s) - f z) / r ^ 2 +
        (1 / 2 : ℝ) * ‖x s - z + (1 / r) • v s‖ ^ 2)
      (-inner ℝ (gradf (x t)) (x t - z) / r) t ∧
      -inner ℝ (gradf (x t)) (x t - z) / r ≤ -(f (x t) - f z) / r := by
  refine ⟨hbf_standard_energy_deriv f x v a gradf r hr hC1 hgradf hode hderiv z ht, ?_⟩
  have hgap : f (x t) - f z ≤ inner ℝ (gradf (x t)) (x t - z) :=
    hbf_gap_le_inner_gradient f gradf hconvex hgradf (x t)
  have hdiv : (f (x t) - f z) / r ≤ inner ℝ (gradf (x t)) (x t - z) / r :=
    (div_le_div_iff_of_pos_right hr).2 hgap
  convert neg_le_neg hdiv using 1 <;> ring

private theorem hbf_standard_energy_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (x v : ℝ → H) (r : ℝ) (hr : 0 < r)
    (z : H) (hz : ∀ y, f z ≤ f y) (t : ℝ) :
    0 ≤ (f (x t) - f z) / r ^ 2 +
      (1 / 2 : ℝ) * ‖x t - z + (1 / r) • v t‖ ^ 2 := by
  have hgap : 0 ≤ f (x t) - f z := sub_nonneg.mpr (hz (x t))
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hfirst : 0 ≤ (f (x t) - f z) / r ^ 2 := div_nonneg hgap (le_of_lt hr2)
  have hsecond : 0 ≤ (1 / 2 : ℝ) * ‖x t - z + (1 / r) • v t‖ ^ 2 := by positivity
  exact add_nonneg hfirst hsecond

/-- The ordinary mechanical energy dissipates at rate `r * ‖v‖²`. -/
private theorem hbf_mechanical_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H)
    (r : ℝ) (hC1 : ContDiff ℝ 1 f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (f (x s) - f z) + (1 / 2 : ℝ) * ‖v s‖ ^ 2)
      (-r * ‖v t‖ ^ 2) t := by
  have hx : HasDerivAt x (v t) t :=
    hbf_hasDerivAt_of_hasDerivWithinAt_Ici x (v t) t
      (hderiv t (le_of_lt ht)).1 ht
  have hv : HasDerivAt v (a t) t :=
    hbf_hasDerivAt_of_hasDerivWithinAt_Ici v (a t) t
      (hderiv t (le_of_lt ht)).2 ht
  have hf : HasDerivAt (fun s ↦ f (x s))
      (inner ℝ (gradf (x t)) (v t)) t :=
    hbf_potential_hasDerivAt f x v gradf t hC1 hgradf hx
  have ha : a t = -r • v t - gradf (x t) :=
    hbf_acceleration_eq x v a gradf r t (hode t (le_of_lt ht))
  have hE := (hf.sub_const (f z)).add ((hv.norm_sq).const_mul (1 / 2 : ℝ))
  convert hE using 1
  rw [ha]
  rw [inner_sub_right, inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, real_inner_comm]
  ring

/-- The derivative of the displacement--velocity pairing along an HBF orbit. -/
private theorem hbf_distance_pairing_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x v a : ℝ → H) (gradf : H → H) (r : ℝ)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ inner ℝ (x s - z) (v s))
      (‖v t‖ ^ 2 - inner ℝ (x t - z) (gradf (x t)) -
        r * inner ℝ (x t - z) (v t)) t := by
  have hx : HasDerivAt x (v t) t :=
    hbf_hasDerivAt_of_hasDerivWithinAt_Ici x (v t) t
      (hderiv t (le_of_lt ht)).1 ht
  have hv : HasDerivAt v (a t) t :=
    hbf_hasDerivAt_of_hasDerivWithinAt_Ici v (a t) t
      (hderiv t (le_of_lt ht)).2 ht
  have ha : a t = -r • v t - gradf (x t) :=
    hbf_acceleration_eq x v a gradf r t (hode t (le_of_lt ht))
  have hp := (hx.sub_const z).inner ℝ hv
  convert hp using 1
  rw [ha]
  simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Convexity turns the displacement identity into the standard HBF inequality. -/
private theorem hbf_distance_pairing_deriv_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H)
    (r : ℝ) (hconvex : ConvexOn ℝ Set.univ f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ inner ℝ (x s - z) (v s))
      (‖v t‖ ^ 2 - inner ℝ (x t - z) (gradf (x t)) -
        r * inner ℝ (x t - z) (v t)) t ∧
      ‖v t‖ ^ 2 - inner ℝ (x t - z) (gradf (x t)) ≤
        ‖v t‖ ^ 2 - (f (x t) - f z) := by
  refine ⟨hbf_distance_pairing_deriv x v a gradf r hode hderiv z ht, ?_⟩
  have hgap := hbf_gap_le_inner_gradient f gradf hconvex hgradf (x t) (z := z)
  rw [real_inner_comm] at hgap
  linarith

/-- Endpoint-aware continuity of an HBF trajectory on every compact forward interval. -/
private theorem hbf_trajectory_continuousOn_Icc {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (x v a : ℝ → H)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (T : ℝ) (hT : 0 ≤ T) :
    ContinuousOn x (Set.Icc 0 T) ∧ ContinuousOn v (Set.Icc 0 T) := by
  constructor
  · intro t ht
    by_cases hzero : t = 0
    · subst t
      exact (hderiv 0 (by simp)).1.continuousWithinAt.mono (fun _ hs => hs.1)
    · exact (hbf_hasDerivAt_of_hasDerivWithinAt_Ici x (v t) t
        (hderiv t ht.1).1 (lt_of_le_of_ne ht.1 (Ne.symm hzero))).continuousAt.continuousWithinAt
  · intro t ht
    by_cases hzero : t = 0
    · subst t
      exact (hderiv 0 (by simp)).2.continuousWithinAt.mono (fun _ hs => hs.1)
    · exact (hbf_hasDerivAt_of_hasDerivWithinAt_Ici v (a t) t
        (hderiv t ht.1).2 (lt_of_le_of_ne ht.1 (Ne.symm hzero))).continuousAt.continuousWithinAt

/-- A bounded nonnegative continuous prefix integral is integrable on the half-line. -/
private theorem hbf_integrableOn_Ici_of_nonneg_prefix_bound (g : ℝ → ℝ) (B : ℝ)
    (hcont : ContinuousOn g (Set.Ici 0))
    (hnonneg : ∀ t ∈ Set.Ici 0, 0 ≤ g t)
    (hprefix : ∀ T : ℝ, 0 ≤ T → ∫ s in 0..T, g s ≤ B) :
    MeasureTheory.IntegrableOn g (Set.Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := Filter.atTop)
    B 0 (b := fun n : ℕ => (n : ℝ))
  · intro n
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)]
    exact (hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (Nat.cast_nonneg n)
  · exact tendsto_natCast_atTop_atTop
  · filter_upwards [] with n
    have hnorm : (∫ s : ℝ in 0..(n : ℝ), ‖g s‖) = ∫ s : ℝ in 0..(n : ℝ), g s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with s hs
      rw [Set.uIoc_of_le (Nat.cast_nonneg n)] at hs
      exact Real.norm_of_nonneg (hnonneg s hs.1.le)
    rw [hnorm]
    exact hprefix n (Nat.cast_nonneg n)

/-- The directional derivative representation identifies `gradf` with the
Riesz representative of the Fréchet derivative, hence it is continuous. -/
private theorem hbf_gradf_continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (gradf : H → H) (hC1 : ContDiff ℝ 1 f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0) :
    Continuous gradf := by
  have hgrad_eq (y : H) : gradf y =
      (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y) := by
    apply (InnerProductSpace.toDual ℝ H).injective
    ext u
    have hf' : HasFDerivAt f (fderiv ℝ f y) y :=
      (hC1.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun q : ℝ ↦ y + q • u) u 0 := by
      convert ((hasDerivAt_const (x := (0 : ℝ)) (c := y)).add
        ((hasDerivAt_id (x := (0 : ℝ)).smul_const u))) using 1 <;> simp
    have hfd : HasDerivAt (fun q : ℝ ↦ f (y + q • u)) (fderiv ℝ f y u) 0 := by
      have hfzero : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • u) := by
        simpa using hf'
      simpa using hfzero.comp_hasDerivAt 0 hline
    simpa [InnerProductSpace.toDual_apply] using (hgradf y u).unique hfd
  rw [show gradf = fun y ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y) by
    exact funext hgrad_eq]
  exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
    (hC1.continuous_fderiv (by norm_num))

/-- The basic Lyapunov estimate on a finite forward interval. -/
private theorem hbf_energy_gap_interval_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H)
    (r : ℝ) (hr : 0 < r) (hC1 : ContDiff ℝ 1 f)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) (hz : ∀ y, f z ≤ f y) (T : ℝ) (hT : 0 ≤ T) :
    ∫ s in 0..T, (f (x s) - f z) ≤
      r * ((f (x 0) - f z) / r ^ 2 +
        (1 / 2 : ℝ) * ‖x 0 - z + (1 / r) • v 0‖ ^ 2) := by
  let E : ℝ → ℝ := fun s ↦ (f (x s) - f z) / r ^ 2 +
    (1 / 2 : ℝ) * ‖x s - z + (1 / r) • v s‖ ^ 2
  let g : ℝ → ℝ := fun s ↦ -inner ℝ (gradf (x s)) (x s - z) / r
  have hcont_x : ContinuousOn x (Set.Icc 0 T) := by
    intro t ht
    by_cases hzero : t = 0
    · subst t
      exact (hderiv 0 (by simp)).1.continuousWithinAt.mono (fun _ h ↦ h.1)
    · exact (hbf_hasDerivAt_of_hasDerivWithinAt_Ici x (v t) t
        (hderiv t ht.1).1 (lt_of_le_of_ne ht.1 (Ne.symm hzero))).continuousAt.continuousWithinAt
  have hcont_v : ContinuousOn v (Set.Icc 0 T) := by
    intro t ht
    by_cases hzero : t = 0
    · subst t
      exact (hderiv 0 (by simp)).2.continuousWithinAt.mono (fun _ h ↦ h.1)
    · exact (hbf_hasDerivAt_of_hasDerivWithinAt_Ici v (a t) t
        (hderiv t ht.1).2 (lt_of_le_of_ne ht.1 (Ne.symm hzero))).continuousAt.continuousWithinAt
  have hcont_E : ContinuousOn E (Set.Icc 0 T) := by
    dsimp [E]
    apply ContinuousOn.add
    · exact ((hC1.continuous.comp_continuousOn hcont_x).sub continuousOn_const).div
        continuousOn_const (fun _ _ ↦ pow_ne_zero _ (ne_of_gt hr))
    · exact continuousOn_const.mul
        (((hcont_x.sub continuousOn_const).add
          (continuousOn_const.smul hcont_v)).norm.pow _)
  have hEzero : ContinuousWithinAt E (Set.Ici 0) 0 := by
    dsimp [E]
    apply ContinuousWithinAt.add
    · exact (((hC1.continuous.continuousAt.comp_continuousWithinAt
        (hderiv 0 (by simp)).1.continuousWithinAt).sub continuousWithinAt_const).div
        continuousWithinAt_const (pow_ne_zero _ (ne_of_gt hr)))
    · exact continuousWithinAt_const.mul
        ((((hderiv 0 (by simp)).1.continuousWithinAt.sub continuousWithinAt_const).add
          (continuousWithinAt_const.smul (hderiv 0 (by simp)).2.continuousWithinAt)).norm.pow _)
  have hgrad_eq (y : H) : gradf y =
      (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y) := by
    apply (InnerProductSpace.toDual ℝ H).injective
    ext u
    have hf' : HasFDerivAt f (fderiv ℝ f y) y :=
      (hC1.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun q : ℝ ↦ y + q • u) u 0 := by
      convert ((hasDerivAt_const (x := (0 : ℝ)) (c := y)).add
        ((hasDerivAt_id (x := (0 : ℝ)).smul_const u))) using 1 <;> simp
    have hfd : HasDerivAt (fun q : ℝ ↦ f (y + q • u)) (fderiv ℝ f y u) 0 := by
      have hfzero : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • u) := by
        simpa using hf'
      simpa using hfzero.comp_hasDerivAt 0 hline
    simpa [InnerProductSpace.toDual_apply] using (hgradf y u).unique hfd
  have hcont_grad : Continuous gradf := by
    rw [show gradf = fun y ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y) by
      exact funext hgrad_eq]
    exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (hC1.continuous_fderiv (by norm_num))
  have hcont_g : ContinuousOn g (Set.Icc 0 T) := by
    dsimp [g]
    exact ((hcont_grad.comp_continuousOn hcont_x).inner
      (hcont_x.sub continuousOn_const)).neg.div continuousOn_const
      (fun _ _ ↦ ne_of_gt hr)
  have hint_g : IntervalIntegrable g MeasureTheory.MeasureSpace.volume 0 T :=
    hcont_g.intervalIntegrable_of_Icc hT
  have hftc : ∫ s in 0..T, g s = E T - E 0 := by
    by_cases hzero : T = 0
    · subst T
      simp
    · apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := E) (f' := g)
        (a := 0) (b := T) (lt_of_le_of_ne hT (Ne.symm hzero))
      · intro t ht
        exact (hbf_standard_energy_deriv_le f x v a gradf r hr hC1 hconvex hgradf
          hode hderiv z ht.1).1
      · exact hint_g
      · exact hEzero.mono_left (nhdsWithin_mono 0
          (by
            rintro t ht
            change 0 ≤ t
            exact le_of_lt ht))
      · exact (hbf_standard_energy_deriv_le f x v a gradf r hr hC1 hconvex hgradf
          hode hderiv z (lt_of_le_of_ne hT (Ne.symm hzero))).1.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) T, g s ≤ -(f (x s) - f z) / r := by
    intro s hs
    dsimp [g]
    have hgap := hbf_gap_le_inner_gradient f gradf hconvex hgradf (x s) (z := z)
    convert neg_le_neg ((div_le_div_iff_of_pos_right hr).2 hgap) using 1 <;> ring
  have hint_gap : IntervalIntegrable (fun s ↦ f (x s) - f z)
      MeasureTheory.MeasureSpace.volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    exact (hC1.continuous.comp_continuousOn hcont_x).sub continuousOn_const
  have h_int : ∫ s in 0..T, g s ≤ ∫ s in 0..T, -(f (x s) - f z) / r :=
    intervalIntegral.integral_mono_on hT hint_g (hint_gap.neg.div_const r) hpoint
  have hrewrite : (∫ s in 0..T, -(f (x s) - f z) / r) =
      -(∫ s in 0..T, (f (x s) - f z)) / r := by
    rw [show (fun s ↦ -(f (x s) - f z) / r) =
      fun s ↦ -((f (x s) - f z) / r) by funext s; ring]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_div]
    ring
  have hET : 0 ≤ E T := by
    exact hbf_standard_energy_nonneg f x v r hr z hz T
  rw [hrewrite, hftc] at h_int
  have hscaled := mul_le_mul_of_nonneg_left h_int (le_of_lt hr)
  have hscaled' : r * (E T - E 0) ≤ -∫ s in 0..T, (f (x s) - f z) := by
    calc
      r * (E T - E 0) ≤ r * (-(∫ s in 0..T, (f (x s) - f z)) / r) := hscaled
      _ = -∫ s in 0..T, (f (x s) - f z) := by field_simp [ne_of_gt hr]
  have hbound : ∫ s in 0..T, (f (x s) - f z) ≤ r * E 0 := by
    nlinarith
  simpa [E] using hbound

/-- The endpoint-aware finite-interval dissipation identity for mechanical energy. -/
private theorem hbf_mechanical_energy_interval_identity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H → ℝ)
    (x v a : ℝ → H) (gradf : H → H) (r : ℝ) (hC1 : ContDiff ℝ 1 f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) {T : ℝ} (hT : 0 < T) :
    ∫ s in 0..T, -r * ‖v s‖ ^ 2 =
      ((f (x T) - f z) + (1 / 2 : ℝ) * ‖v T‖ ^ 2) -
        ((f (x 0) - f z) + (1 / 2 : ℝ) * ‖v 0‖ ^ 2) := by
  let M : ℝ → ℝ := fun s ↦ (f (x s) - f z) + (1 / 2 : ℝ) * ‖v s‖ ^ 2
  have hcont : ContinuousOn M (Set.Icc 0 T) := by
    dsimp [M]
    have htraj := hbf_trajectory_continuousOn_Icc x v a hderiv T hT.le
    exact (hC1.continuous.comp_continuousOn htraj.1).sub continuousOn_const |>.add
      (continuousOn_const.mul (htraj.2.norm.pow _))
  have hint : IntervalIntegrable (fun s ↦ -r * ‖v s‖ ^ 2)
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT.le
    have htraj := hbf_trajectory_continuousOn_Icc x v a hderiv T hT.le
    exact continuousOn_const.mul (htraj.2.norm.pow _)
  have hzero : ContinuousWithinAt M (Set.Ici 0) 0 := by
    dsimp [M]
    exact ((hC1.continuous.continuousAt.comp_continuousWithinAt
      (hderiv 0 (by simp)).1.continuousWithinAt).sub continuousWithinAt_const).add
      (continuousWithinAt_const.mul ((hderiv 0 (by simp)).2.continuousWithinAt.norm.pow _))
  have hftc : ∫ s in 0..T, -r * ‖v s‖ ^ 2 = M T - M 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := M)
      (a := 0) (b := T) hT
    · intro t ht
      simpa [M] using hbf_mechanical_energy_deriv f x v a gradf r hC1 hgradf hode hderiv z ht.1
    · exact hint
    · exact hzero.mono_left (nhdsWithin_mono 0 (by
        rintro t ht
        change 0 < t at ht
        exact le_of_lt ht))
    · have hMT := (hbf_mechanical_energy_deriv f x v a gradf r hC1 hgradf hode hderiv z hT)
      exact hMT.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [M] using hftc

/-- The endpoint-aware finite-interval identity for the displacement--velocity
pairing. -/
private theorem hbf_distance_pairing_interval_identity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H) (r : ℝ)
    (hC1 : ContDiff ℝ 1 f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) {T : ℝ} (hT : 0 < T) :
    ∫ s in 0..T, (‖v s‖ ^ 2 - inner ℝ (x s - z) (gradf (x s)) -
      r * inner ℝ (x s - z) (v s)) =
      inner ℝ (x T - z) (v T) - inner ℝ (x 0 - z) (v 0) := by
  let Q : ℝ → ℝ := fun s ↦ inner ℝ (x s - z) (v s)
  have htraj := hbf_trajectory_continuousOn_Icc x v a hderiv T hT.le
  have hgrad : Continuous gradf := hbf_gradf_continuous f gradf hC1 hgradf
  have hint : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2 -
      inner ℝ (x s - z) (gradf (x s)) - r * inner ℝ (x s - z) (v s))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT.le
    exact (htraj.2.norm.pow _).sub
      ((htraj.1.sub continuousOn_const).inner (hgrad.comp_continuousOn htraj.1)) |>.sub
      (continuousOn_const.mul ((htraj.1.sub continuousOn_const).inner htraj.2))
  have hzero : ContinuousWithinAt Q (Set.Ici 0) 0 := by
    dsimp [Q]
    exact ((hderiv 0 (by simp)).1.continuousWithinAt.sub continuousWithinAt_const).inner
      (hderiv 0 (by simp)).2.continuousWithinAt
  have hftc : ∫ s in 0..T, (‖v s‖ ^ 2 - inner ℝ (x s - z) (gradf (x s)) -
      r * inner ℝ (x s - z) (v s)) = Q T - Q 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := Q)
      (a := 0) (b := T) hT
    · intro t ht
      simpa [Q] using hbf_distance_pairing_deriv x v a gradf r hode hderiv z ht.1
    · exact hint
    · exact hzero.mono_left (nhdsWithin_mono 0 (by
        rintro t ht
        change 0 < t at ht
        exact le_of_lt ht))
    · exact (hbf_distance_pairing_deriv x v a gradf r hode hderiv z hT).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds
  simpa [Q] using hftc

/-- Finite-interval FTC identity for the squared distance to a fixed point. -/
private theorem hbf_distance_interval_identity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x v a : ℝ → H)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) {T : ℝ} (hT : 0 < T) :
    ∫ s in 0..T, inner ℝ (x s - z) (v s) =
      ‖x T - z‖ ^ 2 / 2 - ‖x 0 - z‖ ^ 2 / 2 := by
  let D : ℝ → ℝ := fun s ↦ ‖x s - z‖ ^ 2 / 2
  have hint : IntervalIntegrable (fun s ↦ inner ℝ (x s - z) (v s))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT.le
    exact (hbf_trajectory_continuousOn_Icc x v a hderiv T hT.le).1.sub continuousOn_const |>.inner
      (hbf_trajectory_continuousOn_Icc x v a hderiv T hT.le).2
  have hzero : ContinuousWithinAt D (Set.Ici 0) 0 := by
    dsimp [D]
    exact (((hderiv 0 (by simp)).1.continuousWithinAt.sub continuousWithinAt_const).norm.pow _).div
      continuousWithinAt_const (by norm_num)
  have hftc : ∫ s in 0..T, inner ℝ (x s - z) (v s) = D T - D 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := D)
      (a := 0) (b := T) hT
    · intro t ht
      have hx := hbf_hasDerivAt_of_hasDerivWithinAt_Ici x (v t) t
        (hderiv t (le_of_lt ht.1)).1 ht.1
      have hD := ((hx.sub_const z).norm_sq).div_const (2 : ℝ)
      convert hD using 1
      rw [real_inner_comm]
      ring
    · exact hint
    · exact hzero.mono_left (nhdsWithin_mono 0 (by
        rintro t ht
        change 0 < t at ht
        exact le_of_lt ht))
    · have hx := hbf_hasDerivAt_of_hasDerivWithinAt_Ici x (v T) T
        (hderiv T (le_of_lt hT)).1 hT
      exact (((hx.sub_const z).norm_sq).div_const (2 : ℝ)).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds
  simpa [D] using hftc

/-- Time-weighted mechanical-energy identity on a finite forward interval. -/
private theorem hbf_weighted_mechanical_interval_identity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H) (r : ℝ)
    (hC1 : ContDiff ℝ 1 f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) {T : ℝ} (hT : 0 < T) :
    ∫ s in 0..T, ((f (x s) - f z) + (1 / 2 : ℝ) * ‖v s‖ ^ 2 -
      r * s * ‖v s‖ ^ 2) =
      T * ((f (x T) - f z) + (1 / 2 : ℝ) * ‖v T‖ ^ 2) := by
  let M : ℝ → ℝ := fun s ↦ (f (x s) - f z) + (1 / 2 : ℝ) * ‖v s‖ ^ 2
  have htraj := hbf_trajectory_continuousOn_Icc x v a hderiv T hT.le
  have hint : IntervalIntegrable (fun s ↦ M s - r * s * ‖v s‖ ^ 2)
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT.le
    exact ((hC1.continuous.comp_continuousOn htraj.1).sub continuousOn_const |>.add
      (continuousOn_const.mul (htraj.2.norm.pow _))).sub
      ((continuousOn_const.mul continuousOn_id).mul (htraj.2.norm.pow _))
  have hzero : ContinuousWithinAt (fun s ↦ s * M s) (Set.Ici 0) 0 := by
    apply continuousWithinAt_id.mul
    exact ((hC1.continuous.continuousAt.comp_continuousWithinAt
      (hderiv 0 (by simp)).1.continuousWithinAt).sub continuousWithinAt_const).add
      (continuousWithinAt_const.mul ((hderiv 0 (by simp)).2.continuousWithinAt.norm.pow _))
  have hftc : ∫ s in 0..T, (M s - r * s * ‖v s‖ ^ 2) = T * M T - 0 * M 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := fun s ↦ s * M s)
      (a := 0) (b := T) hT
    · intro t ht
      have hM := hbf_mechanical_energy_deriv f x v a gradf r hC1 hgradf hode hderiv z ht.1
      convert ((hasDerivAt_id (x := t)).mul hM) using 1 <;>
        simp [M, Function.id_def] <;> ring
    · exact hint
    · exact hzero.mono_left (nhdsWithin_mono 0 (by
        rintro t ht
        change 0 < t at ht
        exact le_of_lt ht))
    · have hM := hbf_mechanical_energy_deriv f x v a gradf r hC1 hgradf hode hderiv z hT
      exact ((hasDerivAt_id (x := T)).mul hM).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [M] using hftc

/-- Time-weighted finite-interval identity for the displacement--velocity
pairing. -/
private theorem hbf_weighted_pairing_interval_identity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H) (r : ℝ)
    (hC1 : ContDiff ℝ 1 f)
    (hgradf : ∀ y u,
      HasDerivAt (fun s : ℝ ↦ f (y + s • u)) (inner ℝ (gradf y) u) 0)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (z : H) {T : ℝ} (hT : 0 < T) :
    ∫ s in 0..T, (inner ℝ (x s - z) (v s) + s *
      (‖v s‖ ^ 2 - inner ℝ (x s - z) (gradf (x s)) -
        r * inner ℝ (x s - z) (v s))) =
      T * inner ℝ (x T - z) (v T) := by
  let Q : ℝ → ℝ := fun s ↦ inner ℝ (x s - z) (v s)
  have htraj := hbf_trajectory_continuousOn_Icc x v a hderiv T hT.le
  have hgrad : Continuous gradf := hbf_gradf_continuous f gradf hC1 hgradf
  have hint : IntervalIntegrable (fun s ↦ Q s + s *
      (‖v s‖ ^ 2 - inner ℝ (x s - z) (gradf (x s)) - r * Q s))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT.le
    exact ((htraj.1.sub continuousOn_const).inner htraj.2).add
      (continuousOn_id.mul ((htraj.2.norm.pow _).sub
        ((htraj.1.sub continuousOn_const).inner (hgrad.comp_continuousOn htraj.1)) |>.sub
        (continuousOn_const.mul ((htraj.1.sub continuousOn_const).inner htraj.2))))
  have hzero : ContinuousWithinAt (fun s ↦ s * Q s) (Set.Ici 0) 0 := by
    exact continuousWithinAt_id.mul
      (((hderiv 0 (by simp)).1.continuousWithinAt.sub continuousWithinAt_const).inner
        (hderiv 0 (by simp)).2.continuousWithinAt)
  have hftc : ∫ s in 0..T, (Q s + s *
      (‖v s‖ ^ 2 - inner ℝ (x s - z) (gradf (x s)) - r * Q s)) =
      T * Q T - 0 * Q 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := fun s ↦ s * Q s)
      (a := 0) (b := T) hT
    · intro t ht
      have hQ := hbf_distance_pairing_deriv x v a gradf r hode hderiv z ht.1
      convert ((hasDerivAt_id (x := t)).mul hQ) using 1 <;> simp [Q] <;> ring
    · exact hint
    · exact hzero.mono_left (nhdsWithin_mono 0 (by
        rintro t ht
        change 0 < t at ht
        exact le_of_lt ht))
    · have hQ := hbf_distance_pairing_deriv x v a gradf r hode hderiv z hT
      exact ((hasDerivAt_id (x := T)).mul hQ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa [Q] using hftc

/-- The integral bounds and decay rates of Theorem 1 for the heavy-ball flow. -/
theorem hbf_integral_and_rate_estimates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H) (r : ℝ) (hr : 0 < r) (x0 x1 : H)
    (hC1 : ContDiff ℝ 1 f) (hconvex : ConvexOn ℝ Set.univ f) (hgradf : ∀ x u,
      HasDerivAt (fun s : ℝ ↦ f (x + s • u)) (inner ℝ (gradf x) u) 0) (hmin : ∃ z, ∀ y, f z ≤ f y)
    (hode : ∀ t ∈ Set.Ici 0, a t + r • v t + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici 0,
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (hinitial : x 0 = x0 ∧ v 0 = x1) :
    MeasureTheory.IntegrableOn (fun t ↦ f (x t) - sInf (Set.range f)) (Set.Ici 0) ∧
    MeasureTheory.IntegrableOn (fun t ↦ t * ‖v t‖ ^ 2) (Set.Ici 0) ∧
    (∀ t, 0 < t → f (x t) - sInf (Set.range f) ≤
      ((3 / (2 * r)) * (f x0 - sInf (Set.range f)) + r * Metric.infDist x0 {z | ∀ y, f z ≤ f y} ^ 2 + (5 / (4 * r)) * ‖x1‖ ^ 2) / t) ∧
    (∀ t, 0 < t → ‖v t‖ ≤ Real.sqrt (2 * ((3 / (2 * r)) * (f x0 - sInf (Set.range f)) + r * Metric.infDist x0 {z | ∀ y, f z ≤ f y} ^ 2 + (5 / (4 * r)) * ‖x1‖ ^ 2)) / Real.sqrt t) ∧
    (Filter.Tendsto (fun t ↦ t * (f (x t) - sInf (Set.range f))) Filter.atTop (nhds 0)) ∧
    Filter.Tendsto (fun t ↦ Real.sqrt t • v t) Filter.atTop (nhds 0) := by
  obtain ⟨z, hz⟩ := hmin
  let K : Set H := {q | ∀ y, f q ≤ f y}
  have hK : K = f ⁻¹' Iic (f z) := by
    ext q
    change (∀ y, f q ≤ f y) ↔ f q ≤ f z
    exact ⟨fun h ↦ h z, fun h y ↦ h.trans (hz y)⟩
  have hclosed : IsClosed K := by
    rw [hK]
    exact isClosed_Iic.preimage hC1.continuous
  have hKconv : Convex ℝ K := by
    intro u hu w hw α β hα hβ hab
    change ∀ y, f (α • u + β • w) ≤ f y
    intro y
    have h := hconvex.2 (mem_univ u) (mem_univ w) hα hβ hab
    exact h.trans (by
      simp only [smul_eq_mul] at *
      calc
        α * f u + β * f w ≤ α * f y + β * f y :=
          add_le_add (mul_le_mul_of_nonneg_left (hu y) hα)
            (mul_le_mul_of_nonneg_left (hw y) hβ)
        _ = f y := by rw [← add_mul, hab, one_mul])
  obtain ⟨xStar, hxStar, hnearest⟩ :=
    exists_norm_eq_iInf_of_complete_convex (show K.Nonempty from ⟨z, hz⟩)
      hclosed.isComplete hKconv x0
  change ∀ y, f xStar ≤ f y at hxStar
  have hdist : Metric.infDist x0 K = ‖x0 - xStar‖ := by
    simpa [Metric.infDist_eq_iInf, dist_eq_norm] using hnearest.symm
  have hsInf : sInf (Set.range f) = f xStar := hbf_minimum_sInf f hxStar
  rw [hsInf]
  have hgap_nonneg : ∀ t, 0 ≤ f (x t) - f xStar := fun t ↦ sub_nonneg.mpr (hxStar _)
  have henergy_interval : ∀ T : ℝ, 0 ≤ T →
      ∫ s in 0..T, (f (x s) - f xStar) ≤
        r * ((f (x 0) - f xStar) / r ^ 2 +
          (1 / 2 : ℝ) * ‖x 0 - xStar + (1 / r) • v 0‖ ^ 2) := by
    intro T hT
    exact hbf_energy_gap_interval_bound f x v a gradf r hr hC1 hconvex hgradf hode hderiv
      xStar hxStar T hT
  have hcont_x : ContinuousOn x (Set.Ici 0) := by
    intro t ht
    by_cases hzero : t = 0
    · subst t
      exact (hderiv 0 (by simp)).1.continuousWithinAt
    · exact (hbf_hasDerivAt_of_hasDerivWithinAt_Ici x (v t) t
        (hderiv t ht).1 (lt_of_le_of_ne ht (Ne.symm hzero))).continuousAt.continuousWithinAt
  have hgap_integrable : MeasureTheory.IntegrableOn (fun t ↦ f (x t) - f xStar)
      (Set.Ici 0) := by
    apply hbf_integrableOn_Ici_of_nonneg_prefix_bound
      (fun t ↦ f (x t) - f xStar)
      (r * ((f (x 0) - f xStar) / r ^ 2 +
        (1 / 2 : ℝ) * ‖x 0 - xStar + (1 / r) • v 0‖ ^ 2))
    · exact (hC1.continuous.comp_continuousOn hcont_x).sub continuousOn_const
    · intro t ht
      exact hgap_nonneg t
    · exact henergy_interval
  have hweighted_mechanical : ∀ T : ℝ, 0 < T →
      ∫ s in 0..T, ((f (x s) - f xStar) + (1 / 2 : ℝ) * ‖v s‖ ^ 2 -
        r * s * ‖v s‖ ^ 2) =
        T * ((f (x T) - f xStar) + (1 / 2 : ℝ) * ‖v T‖ ^ 2) := by
    intro T hT
    exact hbf_weighted_mechanical_interval_identity f x v a gradf r hC1 hgradf hode hderiv xStar hT
  let M : ℝ → ℝ := fun t ↦ (f (x t) - f xStar) + (1 / 2 : ℝ) * ‖v t‖ ^ 2
  let W : ℝ → ℝ := fun t ↦ t * ‖v t‖ ^ 2
  let C : ℝ := (3 / (2 * r)) * (f x0 - f xStar) + r * Metric.infDist x0 K ^ 2 +
    (5 / (4 * r)) * ‖x1‖ ^ 2
  have hMnon (t : ℝ) : 0 ≤ M t := add_nonneg (hgap_nonneg _) (by positivity)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hxStar _)))
      (by positivity)) (by positivity)
  have hvcont : ContinuousOn v (Ici 0) :=
    fun t ht ↦ (hderiv t ht).2.continuousWithinAt
  have hMcont : ContinuousOn M (Ici 0) :=
    ((hC1.continuous.comp_continuousOn hcont_x).sub continuousOn_const).add
      (continuousOn_const.mul (hvcont.norm.pow 2))
  have hWcont : ContinuousOn W (Ici 0) :=
    continuous_id.continuousOn.mul (hvcont.norm.pow 2)
  have hkin (T : ℝ) (hT : 0 < T) : (∫ s in 0..T, ‖v s‖ ^ 2) ≤ M 0 / r := by
    have h := hbf_mechanical_energy_interval_identity f x v a gradf r hC1 hgradf hode
      hderiv xStar hT
    change (∫ s in 0..T, -r * ‖v s‖ ^ 2) = M T - M 0 at h
    rw [intervalIntegral.integral_const_mul] at h
    apply (le_div_iff₀ hr).mpr
    linarith [hMnon T]
  have hboundM (T : ℝ) (hT : 0 ≤ T) : (∫ s in 0..T, M s) ≤ C := by
    rcases hT.eq_or_lt with rfl | hT
    · simpa using hC
    have hgap := henergy_interval T hT.le
    have hspeed := hkin T hT
    have hgI : IntervalIntegrable (fun s ↦ f (x s) - f xStar) volume 0 T :=
      (((hC1.continuous.comp_continuousOn hcont_x).sub continuousOn_const).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
    have hvI : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2) volume 0 T :=
      ((hvcont.norm.pow 2).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
    have htriangle :
        ‖x0 - xStar + (1 / r) • v 0‖ ^ 2 ≤
          2 * ‖x0 - xStar‖ ^ 2 + 2 * (‖v 0‖ / r) ^ 2 := by
      have hscale : ‖(1 / r) • v 0‖ = ‖v 0‖ / r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (1 : ℝ) / r),
          one_div, inv_mul_eq_div]
      calc
        _ ≤ (‖x0 - xStar‖ + ‖(1 / r) • v 0‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ ≤ _ := by
          rw [hscale]
          nlinarith only [sq_nonneg (‖x0 - xStar‖ - ‖v 0‖ / r)]
    rw [hinitial.1] at hgap
    have hgap' := hgap.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left htriangle (by norm_num : 0 ≤ (1 / 2 : ℝ))))
      hr.le)
    change (∫ s in 0..T, ((f (x s) - f xStar) + (1 / 2 : ℝ) * ‖v s‖ ^ 2)) ≤ C
    rw [intervalIntegral.integral_add hgI (hvI.const_mul _), intervalIntegral.integral_const_mul]
    apply (add_le_add hgap' (mul_le_mul_of_nonneg_left hspeed (by norm_num))).trans
    dsimp [C, M]
    rw [hdist, hinitial.1, hinitial.2]
    field_simp
    <;> ring_nf
    <;> exact le_rfl
  have hMI : IntegrableOn M (Ici 0) :=
    hbf_integrableOn_Ici_of_nonneg_prefix_bound M C hMcont (fun t _ ↦ hMnon t) hboundM
  have hweighted (T : ℝ) (hT : 0 < T) :
      T * M T + r * (∫ s in 0..T, W s) = ∫ s in 0..T, M s := by
    have h := hweighted_mechanical T hT
    have hMi : IntervalIntegrable M volume 0 T :=
      (hMcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
    have hWi : IntervalIntegrable W volume 0 T :=
      (hWcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
    have heq : (fun s ↦ (f (x s) - f xStar) + (1 / 2 : ℝ) * ‖v s‖ ^ 2 -
        r * s * ‖v s‖ ^ 2) = fun s ↦ M s - r * W s := by
      funext s
      simp [M, W, mul_assoc]
    rw [heq, intervalIntegral.integral_sub hMi (hWi.const_mul _),
      intervalIntegral.integral_const_mul] at h
    change (∫ s in 0..T, M s) - r * (∫ s in 0..T, W s) = T * M T at h
    linarith
  have hWnon (t : ℝ) (ht : t ∈ Ici 0) : 0 ≤ W t :=
    mul_nonneg (mem_Ici.mp ht) (sq_nonneg _)
  have hWI : IntegrableOn W (Ici 0) := by
    apply hbf_integrableOn_Ici_of_nonneg_prefix_bound W (C / r) hWcont hWnon
    intro T hT
    rcases hT.eq_or_lt with rfl | hT
    · simpa using div_nonneg hC hr.le
    apply (le_div_iff₀ hr).mpr
    linarith [hweighted T hT, hboundM T hT.le, mul_nonneg hT.le (hMnon T)]
  have hpoint (t : ℝ) (ht : 0 < t) : t * M t ≤ C := by
    have hpos := intervalIntegral.integral_nonneg (μ := volume) ht.le (fun s hs ↦ hWnon s hs.1)
    linarith [hweighted t ht, hboundM t ht.le, mul_nonneg hr.le hpos]
  have hManti : AntitoneOn M (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hMcont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hbf_mechanical_energy_deriv f x v a gradf r hC1 hgradf hode hderiv
        xStar (mem_Ioi.mp ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hbf_mechanical_energy_deriv f x v a gradf r hC1 hgradf hode hderiv
        xStar (mem_Ioi.mp ht)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (sq_nonneg _)
  have htail : Tendsto (fun t : ℝ ↦ ∫ s in Ici t, M s) atTop (nhds 0) := by
    have h := tendsto_setIntegral_of_antitone (f := M)
      (fun t : ℝ ↦ measurableSet_Ici) (fun _ _ h ↦ Ici_subset_Ici.mpr h) ⟨0, hMI⟩
    have hempty : (⋂ t : ℝ, Ici t) = (∅ : Set ℝ) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact (not_le_of_gt (lt_add_one t)) (mem_iInter.mp ht (t + 1))
    simpa [hempty] using h
  have hhalf : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop :=
    tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (2 * b)).mono fun t ht ↦ by linarith
  have hrateM : Tendsto (fun t : ℝ ↦ t * M t) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (htail.comp hhalf).const_mul (2 : ℝ))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg ht (hMnon _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have ht' : t / 2 ≤ t := by linarith
      have hi := hMI.mono_set (show Ioc (t / 2) t ⊆ Ici 0 from
        fun s hs ↦ mem_Ici.mpr (by linarith [hs.1]))
      have hm : (t - t / 2) * M t ≤ ∫ s in t / 2..t, M s := by
        have h := intervalIntegral.integral_mono_on (μ := volume) ht'
          intervalIntegrable_const ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht').mpr hi)
          (fun s hs ↦ hManti (mem_Ici.mpr (by linarith [hs.1])) (mem_Ici.mpr ht) hs.2)
        simpa using h
      have hle : (∫ s in t / 2..t, M s) ≤ ∫ s in Ici (t / 2), M s := by
        rw [intervalIntegral.integral_of_le ht']
        exact setIntegral_mono_set (hMI.mono_set (Ici_subset_Ici.mpr (by linarith)))
          (by filter_upwards with s; exact hMnon s)
          (Filter.Eventually.of_forall fun s hs ↦ mem_Ici.mpr hs.1.le)
      linarith
  have hgapM (t : ℝ) : f (x t) - f xStar ≤ M t :=
    le_add_of_nonneg_right (by positivity)
  have hvelM (t : ℝ) : ‖v t‖ ^ 2 ≤ 2 * M t := by
    dsimp [M]
    linarith [hgap_nonneg t]
  refine ⟨hgap_integrable, hWI, ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply (le_div_iff₀ ht).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (hgapM t) ht.le).trans (hpoint t ht)
  · intro t ht
    change ‖v t‖ ≤ Real.sqrt (2 * C) / Real.sqrt t
    apply (le_div_iff₀ (Real.sqrt_pos.2 ht)).mpr
    have hsq : (‖v t‖ * Real.sqrt t) ^ 2 ≤ (Real.sqrt (2 * C)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (hvelM t) ht.le, hpoint t ht]
    exact nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) (by simpa only [pow_two] using hsq)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrateM
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg ht (hgap_nonneg t)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_le_mul_of_nonneg_left (hgapM t) ht
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have htop : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * (t * M t))) atTop (nhds 0) := by
      have hz : Tendsto (fun t : ℝ ↦ 2 * (t * M t)) atTop (nhds 0) := by
        simpa only [mul_zero] using hrateM.const_mul 2
      simpa only [Function.comp_apply, Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hz
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
      simp only [← pow_two]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt ht, Real.sq_sqrt (mul_nonneg (by norm_num) (mul_nonneg ht (hMnon t)))]
      nlinarith [mul_le_mul_of_nonneg_left (hvelM t) ht]
