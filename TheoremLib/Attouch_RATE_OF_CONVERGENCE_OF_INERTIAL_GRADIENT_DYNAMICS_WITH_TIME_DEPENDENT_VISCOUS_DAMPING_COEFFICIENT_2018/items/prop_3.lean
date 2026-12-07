import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.thm_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_3
import Mathlib

/-- A nonnegative function with uniformly bounded compact initial integrals is
integrable on the corresponding half-line. -/
private theorem integrableOn_Ici_of_nonneg_compact_integral_bound {a : ℝ} {f : ℝ → ℝ}
    (hcont : ∀ T, a ≤ T → ContinuousOn f (Set.Icc a T))
    (hnonneg : ∀ t, a ≤ t → 0 ≤ f t) (C : ℝ)
    (hbound : ∀ T, a ≤ T → (∫ t in a..T, f t) ≤ C) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  let S : ℕ → Set ℝ := fun n => Set.Icc a (a + n)
  have hcover : MeasureTheory.AECover (MeasureTheory.volume.restrict (Set.Ici a))
      Filter.atTop S := by
    refine ⟨?_, fun n => (measurableSet_Icc : MeasurableSet (S n))⟩
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (t - a)
    refine Filter.eventually_atTop.2 ⟨n, fun m hm => ?_⟩
    constructor
    · exact ht
    · dsimp [S]
      have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
      linarith
  have hfi : ∀ n, MeasureTheory.IntegrableOn f (S n)
      (MeasureTheory.volume.restrict (Set.Ici a)) := by
    intro n
    have hna : a ≤ a + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hc : MeasureTheory.IntegrableOn f (Set.Icc a (a + n)) MeasureTheory.volume :=
      (hcont (a + n) hna).integrableOn_Icc
    apply hc.mono_measure
    exact MeasureTheory.Measure.restrict_le_self
  have hnn : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici a)), 0 ≤ f t := by
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici hnonneg
  have hb : ∀ᶠ n : ℕ in Filter.atTop, (∫ t in S n, f t ∂(MeasureTheory.volume.restrict (Set.Ici a))) ≤ C := by
    filter_upwards with n
    have hna : a ≤ a + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hS : MeasurableSet (S n) := by
      dsimp [S]
      exact measurableSet_Icc
    rw [MeasureTheory.Measure.restrict_restrict hS,
      Set.inter_eq_left.mpr Set.Icc_subset_Ici_self,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hna]
    exact hbound (a + n) hna
  exact hcover.integrable_of_integral_bounded_of_nonneg_ae C hfi hnn hb

/-- Chain rule for the potential along a classical trajectory.  The directional
derivative hypothesis is reconciled with the Fréchet derivative by testing the
latter on the affine line through the point. -/
private theorem hasDerivAt_gap_along_classical_solution {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace ℝ H]
    (Φ : H → ℝ) (gradΦ : H → H) (x : ℝ → H) (t : ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (hxat : HasDerivAt x (deriv x t) t)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Φ (y + s • h))
      (inner ℝ (gradΦ y) h) 0) (m : ℝ) :
    HasDerivAt (fun s => Φ (x s) - m)
      (inner ℝ (gradΦ (x t)) (deriv x t)) t := by
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (x t)) (x t) :=
    (hΦ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => x t + s • deriv x t) (deriv x t) 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (c := x t)).add
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const (deriv x t))) using 1 <;> simp
  have hdir : fderiv ℝ Φ (x t) (deriv x t) =
      inner ℝ (gradΦ (x t)) (deriv x t) := by
    have hleft : HasDerivAt (fun s : ℝ => Φ (x t + s • deriv x t))
        (fderiv ℝ Φ (x t) (deriv x t)) 0 := by
      have hΦzero : HasFDerivAt Φ (fderiv ℝ Φ (x t))
          (x t + (0 : ℝ) • deriv x t) := by simpa using hΦ'
      simpa using hΦzero.comp_hasDerivAt 0 hline
    exact hleft.unique (hgrad (x t) (deriv x t))
  have hpot : HasDerivAt (fun s => Φ (x s))
      (inner ℝ (gradΦ (x t)) (deriv x t)) t := by
    simpa [Function.comp_def, hdir] using hΦ'.comp_hasDerivAt t hxat
  exact hpot.sub_const m

/-- The canonical one-sided solution witnesses recover the ordinary ODE
strictly inside the time domain. No ordinary derivative at the endpoint is asserted. -/
private theorem classical_solution_interior_ode {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (x : ℝ → H)
    (hx : IsClassicalIGSSolution t₀ γ Φ gradΦ x) :
    ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
      ContDiffOn ℝ 2 γ (Set.Ici t₀) ∧
      (∀ t, t₀ ≤ t → 0 < γ t) ∧
      ∀ t, t₀ < t →
        deriv (deriv x) t + γ t • deriv x t + gradΦ (x t) = 0 := by
  rcases hx with ⟨hxC2, v, a, hγC2, hγpos, hxv, hva, _, hode⟩
  refine ⟨hxC2, hγC2, hγpos, ?_⟩
  have hvelocity : ∀ t, t₀ < t → deriv x t = v t := by
    intro t ht
    exact ((hxv t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv
  intro t ht
  have hlocal : deriv x =ᶠ[nhds t] v := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hvelocity s hs
  have hacceleration : deriv (deriv x) t = a t :=
    (((hva t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq hlocal).deriv
  rw [hacceleration, hvelocity t ht]
  exact hode t ht.le

/-- Proposition 3, with global antitonicity, a C¹ potential, and explicit
continuity of the ordinary velocity on the closed time domain. -/
theorem weighted_velocity_square_integrable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (t₀ r : ℝ) (Φ : H → ℝ) (γ : ℝ → ℝ) (x : ℝ → H) (gradΦ : H → H)
    (hmono : Antitone γ)
    (hcond : 0 < r ∧ r ≤ 1 / 3 ∧ ∃ T : ℝ, ∀ t, T ≤ t →
      2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t)
    (hr : r < 1 / 3) (hconv : ConvexOn ℝ Set.univ Φ) (hΦ : ContDiff ℝ 1 Φ)
    (hattain : ∃ z : H, ∀ y, Φ z ≤ Φ y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Φ (y + s • h)) (inner ℝ (gradΦ y) h) 0)
    (hx : IsClassicalIGSSolution t₀ γ Φ gradΦ x)
    (hderivx_cont : ContinuousOn (deriv x) (Set.Ici t₀)) :
    MeasureTheory.IntegrableOn (fun t => γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s) * ‖deriv x t‖ ^ 2)
      (Set.Ici t₀) := by
  rcases hcond with ⟨hr_pos, hr_le, Tγ, hdd⟩
  rcases classical_solution_interior_ode t₀ γ Φ gradΦ x hx with
    ⟨hxC2, hγC2, hγpos, hode⟩
  have hminimum : ∀ y : H, minimumValue Φ hattain ≤ Φ y := hattain.choose_spec
  have hγnonneg : ∀ t, t₀ ≤ t → 0 ≤ γ t := fun t ht => (hγpos t ht).le
  have hpotential_nonneg : ∀ t, 0 ≤ Φ (x t) - minimumValue Φ hattain := fun t => by
    linarith [hminimum (x t)]
  have hcoeff : 0 < 1 - 3 * r := by
    nlinarith
  have hderiv_nonpos : ∀ t, deriv γ t ≤ 0 := fun t =>
    hmono.deriv_nonpos
  have hweight_nonneg : ∀ t, t₀ ≤ t →
      0 ≤ γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s) * ‖deriv x t‖ ^ 2 := by
    intro t ht
    exact mul_nonneg (mul_nonneg (hγnonneg t ht) (le_of_lt (Real.exp_pos _)))
      (sq_nonneg ‖deriv x t‖)
  obtain ⟨A, hA⟩ := eventually_deriv_add_r_mul_sq_nonpos t₀ r Tγ hγpos hmono hγC2
    hr_pos hdd
  let t₁ : ℝ := max t₀ (max Tγ A) + 1
  have ht₁_t₀ : t₀ < t₁ := by
    dsimp [t₁]
    linarith [le_max_left t₀ (max Tγ A)]
  have ht₁_Tγ : Tγ ≤ t₁ := by
    dsimp [t₁]
    linarith [le_max_left Tγ A, le_max_right t₀ (max Tγ A)]
  have ht₁_A : A ≤ t₁ := by
    dsimp [t₁]
    linarith [le_max_right Tγ A, le_max_right t₀ (max Tγ A)]
  have htail_damping : ∀ t, t₁ ≤ t → deriv γ t + r * γ t ^ 2 ≤ 0 := by
    intro t ht
    exact hA t (ht₁_A.trans ht)
  have htail_second : ∀ t, t₁ ≤ t →
      2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t := by
    intro t ht
    exact hdd t (ht₁_Tγ.trans ht)
  have htail_gamma_nonneg : ∀ t, t₁ ≤ t → 0 ≤ γ t := by
    intro t ht
    exact hγnonneg t (le_of_lt (lt_of_lt_of_le ht₁_t₀ ht))
  have htail_xi_bracket : ∀ t, t₁ ≤ t →
      (4 * r - 1) * γ t ^ 2 + deriv γ t ≤ 0 := by
    intro t ht
    have hd := htail_damping t ht
    have hsquare : 0 ≤ γ t ^ 2 := sq_nonneg _
    have hcoef : -r ≤ 1 - 4 * r := by linarith [hr_le]
    have hmul := mul_le_mul_of_nonneg_right hcoef hsquare
    nlinarith
  let z : H := hattain.choose
  have hz : Φ z = sInf (Set.range Φ) := minimumValue_eq_sInf Φ hattain
  let I : ℝ → ℝ := fun t => ∫ s in t₀..t, γ s
  have hI_deriv : ∀ t, t₁ ≤ t → HasDerivAt I (γ t) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le ht₁_t₀ ht
    have hγint : IntervalIntegrable γ MeasureTheory.volume t₀ t := by
      exact (hγC2.continuousOn.mono (by
        intro s hs
        rw [Set.uIcc_of_le htt.le] at hs
        exact hs.1)).intervalIntegrable
    have hγcont : ContinuousAt γ t :=
      (hγC2.contDiffAt (Ici_mem_nhds htt)).continuousAt
    have hγmeas : StronglyMeasurableAtFilter γ (nhds t) MeasureTheory.volume :=
      (hγC2.continuousOn.mono (fun s (hs : s ∈ Set.Ioi t₀) =>
        show t₀ ≤ s from le_of_lt hs)).stronglyMeasurableAtFilter
        isOpen_Ioi t htt
    simpa [I] using intervalIntegral.integral_hasDerivAt_right hγint hγmeas hγcont
  let q : ℝ → ℝ := fun t => Real.exp (r * I t)
  have hq_deriv : ∀ t, t₁ ≤ t → HasDerivAt q (r * γ t * q t) t := by
    intro t ht
    have hinner : HasDerivAt (fun u => r * I u) (r * γ t) t :=
      (hI_deriv t ht).const_mul r
    have hq := (Real.hasDerivAt_exp (r * I t)).comp t hinner
    convert hq using 1 <;> simp [q] <;> ring
  let ell : ℝ → ℝ := fun t => 2 * r * γ t * q t
  have hell_deriv : ∀ t, t₁ ≤ t →
      HasDerivAt ell (2 * r * q t * (deriv γ t + r * γ t ^ 2)) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le ht₁_t₀ ht
    have hγat : HasDerivAt γ (deriv γ t) t :=
      ((hγC2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have h := ((hγat.mul (hq_deriv t ht)).const_mul (2 * r))
    convert h using 1 <;> dsimp [ell] <;> ring_nf
  let xi : ℝ → ℝ := fun t =>
    -2 * r * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t)
  let gap : ℝ → ℝ := fun t => Φ (x t) - minimumValue Φ hattain
  let y : ℝ → H := fun t => x t - z
  let v : ℝ → H := fun t => deriv x t
  have hgap_deriv : ∀ t, t₁ ≤ t →
      HasDerivAt gap (inner ℝ (gradΦ (x t)) (v t)) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le ht₁_t₀ ht
    have hxat : HasDerivAt x (deriv x t) t :=
      ((hxC2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    simpa [gap, v] using hasDerivAt_gap_along_classical_solution Φ gradΦ x t hΦ hxat hgrad
      (minimumValue Φ hattain)
  have hy_deriv : ∀ t, t₁ ≤ t → HasDerivAt y (v t) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le ht₁_t₀ ht
    have hxat : HasDerivAt x (deriv x t) t :=
      ((hxC2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    simpa [y, v] using hxat.sub_const z
  have hv_deriv : ∀ t, t₁ ≤ t → HasDerivAt v (deriv (deriv x) t) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le ht₁_t₀ ht
    have hvelreg : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
      apply (hxC2.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
      norm_num
    have hvat : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      ((hvelreg.contDiffAt (isOpen_Ioi.mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    simpa [v] using hvat
  have hxi_deriv : ∀ t, t₁ ≤ t → HasDerivAt xi
      (-2 * r * (2 * r * γ t * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t) +
        q t ^ 2 * (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t))) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le ht₁_t₀ ht
    have hγat : HasDerivAt γ (deriv γ t) t :=
      ((hγC2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hγreg' : ContDiffOn ℝ 1 (deriv γ) (Set.Ioi t₀) := by
      apply (hγC2.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
      norm_num
    have hγ'at : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
      ((hγreg'.contDiffAt (isOpen_Ioi.mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hq2 : HasDerivAt (fun u => q u ^ 2) (2 * r * γ t * q t ^ 2) t := by
      convert (hq_deriv t ht).pow 2 using 1 <;> simp [q] <;> ring
    have ha : HasDerivAt (fun u => (4 * r - 1) * γ u ^ 2 + deriv γ u)
        (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t) t := by
      convert ((hγat.pow 2).const_mul (4 * r - 1)).add hγ'at using 1 <;> ring
    convert ((hq2.mul ha).const_mul (-2 * r)) using 1 <;> simp [xi] <;> ring
  have hpotential_weight_deriv : ∀ t, t₁ ≤ t → HasDerivAt
      (fun u => q u ^ 2 * gap u)
      (2 * r * γ t * q t ^ 2 * gap t +
        q t ^ 2 * inner ℝ (gradΦ (x t)) (v t)) t := by
    intro t ht
    have hq2 : HasDerivAt (fun u => q u ^ 2) (2 * r * γ t * q t ^ 2) t := by
      convert (hq_deriv t ht).pow 2 using 1 <;> simp [q] <;> ring
    convert hq2.mul (hgap_deriv t ht) using 1 <;> ring
  let w : ℝ → H := fun t => ell t • y t + q t • v t
  have hw_deriv : ∀ t, t₁ ≤ t → HasDerivAt w
      ((2 * r * q t * (deriv γ t + r * γ t ^ 2)) • y t +
        ((3 * r - 1) * γ t * q t) • v t - q t • gradΦ (x t)) t := by
    intro t ht
    have hraw := (hell_deriv t ht).smul (hy_deriv t ht) |>.add
      ((hq_deriv t ht).smul (hv_deriv t ht))
    have hh := hode t (lt_of_lt_of_le ht₁_t₀ ht)
    rw [add_assoc] at hh
    have hacc : deriv (deriv x) t = - (γ t • deriv x t + gradΦ (x t)) :=
      eq_neg_of_add_eq_zero_left hh
    rw [hacc] at hraw
    convert hraw using 1 <;> simp [w, ell, y, v] <;> module
  let E : ℝ → ℝ := fun t => q t ^ 2 * gap t +
    (1 / 2 : ℝ) * ‖w t‖ ^ 2 + (xi t / 2) * ‖y t‖ ^ 2
  have hw_norm_deriv : ∀ t, t₁ ≤ t → HasDerivAt (fun u => (1 / 2 : ℝ) * ‖w u‖ ^ 2)
      (inner ℝ (w t) ((2 * r * q t * (deriv γ t + r * γ t ^ 2)) • y t +
        ((3 * r - 1) * γ t * q t) • v t - q t • gradΦ (x t))) t := by
    intro t ht
    have hinner := (hw_deriv t ht).inner ℝ (hw_deriv t ht)
    have hhalf := hinner.const_mul (1 / 2 : ℝ)
    have hfun : (fun u => (1 / 2 : ℝ) * inner ℝ (w u) (w u)) =
        (fun u => (1 / 2 : ℝ) * ‖w u‖ ^ 2) := by
      funext u
      rw [real_inner_self_eq_norm_sq]
    rw [hfun] at hhalf
    convert hhalf using 1
    rw [real_inner_comm]
    ring
  have hxi_y_norm_deriv : ∀ t, t₁ ≤ t → HasDerivAt
      (fun u => (xi u / 2) * ‖y u‖ ^ 2)
      (((-2 * r * (2 * r * γ t * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t) +
        q t ^ 2 * (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t))) / 2) * ‖y t‖ ^ 2 +
        xi t * inner ℝ (y t) (v t)) t := by
    intro t ht
    have hinner := (hy_deriv t ht).inner ℝ (hy_deriv t ht)
    have hnorm : HasDerivAt (fun u => ‖y u‖ ^ 2) (2 * inner ℝ (y t) (v t)) t := by
      have hfun : (fun u => inner ℝ (y u) (y u)) = (fun u => ‖y u‖ ^ 2) := by
        funext u
        exact real_inner_self_eq_norm_sq _
      rw [hfun] at hinner
      convert hinner using 1
      rw [real_inner_comm]
      ring
    have h := ((hxi_deriv t ht).div_const 2).mul hnorm
    convert h using 1 <;> simp [div_eq_mul_inv] <;> ring
  have hE_deriv : ∀ t, t₁ ≤ t → HasDerivAt E
      (2 * r * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (gradΦ (x t)) (v t) +
        inner ℝ (w t) ((2 * r * q t * (deriv γ t + r * γ t ^ 2)) • y t +
          ((3 * r - 1) * γ t * q t) • v t - q t • gradΦ (x t)) +
        ((-2 * r * (2 * r * γ t * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t) +
          q t ^ 2 * (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t))) / 2) * ‖y t‖ ^ 2 +
          xi t * inner ℝ (y t) (v t)) t := by
    intro t ht
    convert ((hpotential_weight_deriv t ht).add (hw_norm_deriv t ht)).add
      (hxi_y_norm_deriv t ht) using 1 <;> simp [E] <;> ring
  have hE_diss : ∀ t, t₁ ≤ t →
      deriv E t + (1 - 3 * r) * γ t * q t ^ 2 * ‖v t‖ ^ 2 ≤ 0 := by
    intro t ht
    have hD := (hE_deriv t ht).deriv
    have hnormalize :
        deriv E t + (1 - 3 * r) * γ t * q t ^ 2 * ‖v t‖ ^ 2 =
          2 * r * γ t * q t ^ 2 *
            (gap t - inner ℝ (gradΦ (x t)) (y t)) +
          (q t ^ 2 * r *
            (2 * r * (1 - 2 * r) * γ t ^ 3 +
              2 * (1 - 3 * r) * γ t * deriv γ t - deriv (deriv γ) t)) *
            ‖y t‖ ^ 2 := by
      rw [hD]
      simp only [w, ell, xi, inner_add_left, inner_add_right, inner_sub_right]
      simp [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm]
      ring
    have hgap_support : gap t - inner ℝ (gradΦ (x t)) (y t) ≤ 0 := by
      have hs := convex_potential_gap_le_inner Φ gradΦ hconv hgrad (x t) z
      rw [hz, ← minimumValue_eq_sInf Φ hattain] at hs
      simpa [gap, y] using sub_nonpos.mpr hs
    have hmult : 0 ≤ 2 * r * γ t * q t ^ 2 := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr_pos.le)
        (htail_gamma_nonneg t ht)) (sq_nonneg _)
    have hpotential_nonpos :
        2 * r * γ t * q t ^ 2 *
          (gap t - inner ℝ (gradΦ (x t)) (y t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hmult hgap_support
    have hinner_nonpos :
        2 * r * (1 - 2 * r) * γ t ^ 3 +
          2 * (1 - 3 * r) * γ t * deriv γ t - deriv (deriv γ) t ≤ 0 := by
      have hsec := htail_second t ht
      have hdamp := htail_damping t ht
      have hγ := htail_gamma_nonneg t ht
      have hfactor : 2 * (1 - 3 * r) * γ t *
          (deriv γ t + r * γ t ^ 2) ≤ 0 := by
        have : 0 ≤ 2 * (1 - 3 * r) * γ t := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos this hdamp
      calc
        2 * r * (1 - 2 * r) * γ t ^ 3 +
            2 * (1 - 3 * r) * γ t * deriv γ t - deriv (deriv γ) t
            ≤ 2 * (1 - 3 * r) * γ t *
              (deriv γ t + r * γ t ^ 2) := by nlinarith
        _ ≤ 0 := hfactor
    have hy_group_nonpos :
        (q t ^ 2 * r *
          (2 * r * (1 - 2 * r) * γ t ^ 3 +
            2 * (1 - 3 * r) * γ t * deriv γ t - deriv (deriv γ) t)) *
          ‖y t‖ ^ 2 ≤ 0 := by
      have hfac : q t ^ 2 * r *
          (2 * r * (1 - 2 * r) * γ t ^ 3 +
            2 * (1 - 3 * r) * γ t * deriv γ t - deriv (deriv γ) t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (sq_nonneg _) hr_pos.le) hinner_nonpos
      exact mul_nonpos_of_nonpos_of_nonneg hfac (sq_nonneg _)
    rw [hnormalize]
    exact add_nonpos hpotential_nonpos hy_group_nonpos
  have hE_nonneg : ∀ s, t₁ ≤ s → 0 ≤ E s := by
    intro s hs
    have hxi : 0 ≤ xi s := by
      have hp : 0 ≤ 2 * r * q s ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) hr_pos.le) (sq_nonneg _)
      have hb := htail_xi_bracket s hs
      dsimp [xi]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hp hb]
    dsimp [E]
    exact add_nonneg
      (add_nonneg (mul_nonneg (sq_nonneg _) (hpotential_nonneg s))
        (mul_nonneg (by norm_num) (sq_nonneg _)))
      (mul_nonneg (div_nonneg hxi (by norm_num)) (sq_nonneg _))
  let f : ℝ → ℝ := fun t => γ t * q t ^ 2 * ‖v t‖ ^ 2
  have hI_deriv_local : ∀ t, t₀ < t → HasDerivAt I (γ t) t := by
    intro t ht
    have hγint : IntervalIntegrable γ MeasureTheory.volume t₀ t := by
      exact (hγC2.continuousOn.mono (by
        intro s hs
        rw [Set.uIcc_of_le ht.le] at hs
        exact hs.1)).intervalIntegrable
    have hγcont : ContinuousAt γ t :=
      (hγC2.contDiffAt (Ici_mem_nhds ht)).continuousAt
    have hγmeas : StronglyMeasurableAtFilter γ (nhds t) MeasureTheory.volume :=
      (hγC2.continuousOn.mono (fun s (hs : s ∈ Set.Ioi t₀) =>
        show t₀ ≤ s from le_of_lt hs)).stronglyMeasurableAtFilter
        isOpen_Ioi t ht
    simpa [I] using intervalIntegral.integral_hasDerivAt_right hγint hγmeas hγcont
  have hq_deriv_local : ∀ t, t₀ < t → HasDerivAt q (r * γ t * q t) t := by
    intro t ht
    have hinner : HasDerivAt (fun u => r * I u) (r * γ t) t :=
      (hI_deriv_local t ht).const_mul r
    have hq := (Real.hasDerivAt_exp (r * I t)).comp t hinner
    convert hq using 1 <;> simp [q] <;> ring
  have hv_deriv_local : ∀ t, t₀ < t → HasDerivAt v (deriv (deriv x) t) t := by
    intro t ht
    have hvelreg : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
      apply (hxC2.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
      norm_num
    have hvat : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      ((hvelreg.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    simpa [v] using hvat
  have hf_contAt_local : ∀ t, t₀ < t → ContinuousAt f t := by
    intro t ht
    have hγat : ContinuousAt γ t := (hγC2.contDiffAt (Ici_mem_nhds ht)).continuousAt
    exact (hγat.mul ((hq_deriv_local t ht).continuousAt.pow 2)).mul
      (((hv_deriv_local t ht).continuousAt.norm).pow 2)
  have hf_contAt : ∀ t, t₁ ≤ t → ContinuousAt f t := by
    intro t ht
    have hγat : ContinuousAt γ t :=
      (hγC2.contDiffAt (Ici_mem_nhds (lt_of_lt_of_le ht₁_t₀ ht))).continuousAt
    have hqat := (hq_deriv t ht).continuousAt
    have hvat := (hv_deriv t ht).continuousAt
    exact (hγat.mul (hqat.pow 2)).mul ((hvat.norm).pow 2)
  have hf_cont : ContinuousOn f (Set.Ici t₁) := by
    intro t ht
    exact (hf_contAt t ht).continuousWithinAt
  let J : ℝ → ℝ := fun t => ∫ s in t₁..t, f s
  have hJ_deriv : ∀ t, t₁ ≤ t → HasDerivAt J (f t) t := by
    intro t ht
    have hint : IntervalIntegrable f MeasureTheory.volume t₁ t :=
      by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le ht]
        exact fun s hs => (hf_contAt s hs.1).continuousWithinAt
    have hmeas : StronglyMeasurableAtFilter f (nhds t) MeasureTheory.volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun s hs => hf_contAt_local s hs) t (lt_of_lt_of_le ht₁_t₀ ht)
    simpa [J] using intervalIntegral.integral_hasDerivAt_right hint hmeas (hf_contAt t ht)
  have hJ_cont : ContinuousOn J (Set.Ici t₁) := by
    intro t ht
    exact (hJ_deriv t ht).continuousAt.continuousWithinAt
  let F : ℝ → ℝ := fun t => E t + (1 - 3 * r) * J t
  have hF_deriv : ∀ t, t₁ ≤ t → HasDerivAt F
      (deriv E t + (1 - 3 * r) * f t) t := by
    intro t ht
    have hEd := (hE_deriv t ht).deriv
    dsimp [F]
    have hsum := (hE_deriv t ht).add ((hJ_deriv t ht).const_mul (1 - 3 * r))
    simpa only [hEd] using hsum
  have hF_cont : ContinuousOn F (Set.Ici t₁) := by
    exact (fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt)
  have hF_antitone : AntitoneOn F (Set.Ici t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (𝕜 := ℝ) t₁) hF_cont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hF_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hF_deriv t (le_of_lt ht)).deriv]
      convert hE_diss t (le_of_lt ht) using 1 <;> simp [f] <;> ring
  have htail_bound : ∀ T, t₁ ≤ T →
      (∫ s in t₁..T, f s) ≤ E t₁ / (1 - 3 * r) := by
    intro T hT
    have hmonoF := hF_antitone (show t₁ ∈ Set.Ici t₁ by simp)
      (show T ∈ Set.Ici t₁ by simpa using hT) hT
    have hJzero : J t₁ = 0 := by simp [J]
    have hET : 0 ≤ E T := hE_nonneg T hT
    have hcore : (1 - 3 * r) * J T ≤ E t₁ := by
      dsimp [F] at hmonoF
      rw [hJzero] at hmonoF
      nlinarith
    apply (le_div_iff₀ hcoeff).mpr
    simpa [J, mul_comm] using hcore
  have hf_nonneg : ∀ t, t₁ ≤ t → 0 ≤ f t := by
    intro t ht
    dsimp [f]
    exact mul_nonneg (mul_nonneg (htail_gamma_nonneg t ht) (sq_nonneg _)) (sq_nonneg _)
  have htail_integrable : MeasureTheory.IntegrableOn f (Set.Ici t₁) :=
    integrableOn_Ici_of_nonneg_compact_integral_bound
      (fun T _ => hf_cont.mono Set.Icc_subset_Ici_self) hf_nonneg
      (E t₁ / (1 - 3 * r)) htail_bound
  have hI_cont_initial : ContinuousOn I (Set.Icc t₀ t₁) := by
    dsimp [I]
    rw [← Set.uIcc_of_le ht₁_t₀.le]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [Set.uIcc_of_le ht₁_t₀.le]
    exact (hγC2.continuousOn.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hq_cont_initial : ContinuousOn q (Set.Icc t₀ t₁) := by
    exact Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hI_cont_initial)
  have hf_cont_initial : ContinuousOn f (Set.Icc t₀ t₁) := by
    dsimp [f, v]
    exact ((hγC2.continuousOn.mono Set.Icc_subset_Ici_self).mul
      (hq_cont_initial.pow 2)).mul
        (((hderivx_cont.mono Set.Icc_subset_Ici_self).norm).pow 2)
  have hinitial_integrable : MeasureTheory.IntegrableOn f (Set.Icc t₀ t₁) :=
    hf_cont_initial.integrableOn_Icc
  have hcover : Set.Ici t₀ = Set.Icc t₀ t₁ ∪ Set.Ici t₁ := by
    ext t
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro ht
      by_cases ht₁ : t ≤ t₁
      · exact Or.inl ⟨ht, ht₁⟩
      · exact Or.inr (le_of_not_ge ht₁)
    · intro ht
      rcases ht with h | h
      · exact h.1
      · exact ht₁_t₀.le.trans h
  have hf_integrable : MeasureTheory.IntegrableOn f (Set.Ici t₀) := by
    rw [hcover]
    exact hinitial_integrable.union htail_integrable
  have hq_sq : ∀ t, q t ^ 2 = Real.exp (2 * r * ∫ s in t₀..t, γ s) := by
    intro t
    rw [show q t = Real.exp (r * I t) by rfl, ← Real.exp_nat_mul]
    congr 1
    dsimp [I]
    ring
  simpa only [f, v, hq_sq] using hf_integrable
