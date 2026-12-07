import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_2
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.prop_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_6
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_8

open Attouch_Bot_Csetnek_Closed_loop_damping_2023

/-- The differentiated ADIGE-V equation gives the acceleration-energy estimate on a tail
where the damping Hessian is coercive. -/
private theorem eventual_energy_inequality_from_differentiated_adige
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hessφ hessf : H → H → H) (x v a : ℝ → H) (γ ρ C t1 : ℝ)
    (hlocal : ∀ u ξ : H, ‖u‖ ≤ ρ → γ * ‖ξ‖ ^ 2 ≤ inner ℝ (hessφ u ξ) ξ)
    (hsmall : ∀ t, t1 ≤ t → ‖v t‖ ≤ ρ)
    (haderiv : ∀ t, 0 ≤ t → HasDerivAt a (-hessφ (v t) (a t) - hessf (x t) (v t)) t)
    (hforce : ∀ t, 0 ≤ t → ‖hessf (x t) (v t)‖ ≤ C * ‖v t‖) :
    ∀ t, 0 ≤ t1 → t1 ≤ t →
      deriv (fun s => (1 / 2 : ℝ) * ‖a s‖ ^ 2) t + γ * ‖a t‖ ^ 2 ≤
        C * ‖v t‖ * ‖a t‖ := by
  intro t ht1 htt
  have ht : 0 ≤ t := le_trans ht1 htt
  have hd := (haderiv t ht).norm_sq.const_mul (1 / 2 : ℝ)
  have hd' : deriv (fun s => (1 / 2 : ℝ) * ‖a s‖ ^ 2) t =
      inner ℝ (a t) (-hessφ (v t) (a t) - hessf (x t) (v t)) := by
    rw [hd.deriv]
    ring
  rw [hd']
  have hloc := hlocal (v t) (a t) (hsmall t htt)
  have hinner : -inner ℝ (a t) (hessf (x t) (v t)) ≤ C * ‖v t‖ * ‖a t‖ := by
    calc
      -inner ℝ (a t) (hessf (x t) (v t)) ≤
          |inner ℝ (a t) (hessf (x t) (v t))| := neg_le_abs _
      _ ≤ ‖a t‖ * ‖hessf (x t) (v t)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖a t‖ * (C * ‖v t‖) :=
        mul_le_mul_of_nonneg_left (hforce t ht) (norm_nonneg _)
      _ = C * ‖v t‖ * ‖a t‖ := by ring
  rw [inner_sub_right, inner_neg_right]
  nlinarith [real_inner_comm (hessφ (v t) (a t)) (a t)]

private theorem exp_kernel_integral_le_one
    (gamma R t : ℝ) (hgamma : 0 < gamma) (hRt : R ≤ t) :
    Real.exp (-gamma * t) *
        (∫ u in R..t, Real.exp (gamma * u)) ≤ 1 / gamma := by
  have hderiv : deriv (fun u : ℝ => Real.exp (gamma * u) / gamma) =
      fun u => Real.exp (gamma * u) := by
    funext u
    have hu := (Real.hasDerivAt_exp (gamma * u)).comp u
      ((hasDerivAt_id u).const_mul gamma)
    convert (hu.div_const gamma).deriv using 1
    field_simp [ne_of_gt hgamma]
  have hint : ∫ u in R..t, Real.exp (gamma * u) =
      Real.exp (gamma * t) / gamma - Real.exp (gamma * R) / gamma := by
    rw [← hderiv]
    apply intervalIntegral.integral_deriv_eq_sub
    · intro u hu
      exact ((Real.hasDerivAt_exp (gamma * u)).comp u
        ((hasDerivAt_id u).const_mul gamma)).differentiableAt.div_const gamma
    · rw [hderiv]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable R t
  rw [hint]
  have hnonneg : 0 ≤ gamma * (t - R) := by nlinarith
  have hle : Real.exp (-gamma * (t - R)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 < Real.exp (gamma * t) := Real.exp_pos _
  field_simp [ne_of_gt hgamma]
  have hid : Real.exp (-gamma * t) *
      (Real.exp (gamma * t) - Real.exp (gamma * R)) =
      1 - Real.exp (-gamma * (t - R)) := by
    rw [mul_sub]
    have hzero : Real.exp (-gamma * t) * Real.exp (gamma * t) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1
      all_goals ring
    rw [hzero, ← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-(gamma * t)) *
        (Real.exp (gamma * t) - Real.exp (gamma * R)) =
        1 - Real.exp (-gamma * (t - R)) := by
          convert hid using 1
          all_goals ring
    _ ≤ 1 := by
      have : 0 ≤ Real.exp (-gamma * (t - R)) := (Real.exp_pos _).le
      linarith

/-- Decay of acceleration under locally strongly convex damping. -/
theorem adige_v_velocity_gradient_decay {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f φ : H → ℝ) (gradf gradφ : H → H) (hessφ hessf : H → H → H)
    (x v a : ℝ → H) (γ ρ r p : ℝ)
    (hsol : IsStrongGlobalADIGEVSolution φ f gradf x v a)
    (hφ : IsDampingPotential φ) (hf_bdd : BddBelow (Set.range f))
    (hdf : ∀ y, HasGradientAt f (gradf y) y)
    (hgradf_lipschitz : ∀ C : Set H, Bornology.IsBounded C →
      ∃ K : NNReal, LipschitzOnWith K gradf C)
    (hbounded : Bornology.IsBounded (Set.range x)) (_hC2f : ContDiff ℝ 2 f)
    (_hC2φ : ContDiff ℝ 2 φ) (hγ : 0 < γ) (hρ : 0 < ρ) (hr : 0 < r) (hp : 1 ≤ p)
    (_hgradφ : ∀ u q, HasDerivAt (fun s : ℝ ↦ φ (u + s • q)) (inner ℝ (gradφ u) q) 0)
    (_hhessφ : ∀ u ξ, hessφ u ξ = fderiv ℝ gradφ u ξ)
    (_hhessf : ∀ u ξ, hessf u ξ = fderiv ℝ gradf u ξ)
    (hlocal : ∀ u ξ : H, ‖u‖ ≤ ρ → γ * ‖ξ‖ ^ 2 ≤ inner ℝ (hessφ u ξ) ξ)
    (hglobal : ∀ u, r * ‖u‖ ^ p ≤ φ u)
    (hforce : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ‖hessf (x t) (v t)‖ ≤ C * ‖v t‖)
    (ha_deriv : ∀ t, 0 ≤ t →
      HasDerivAt a (-hessφ (v t) (a t) - hessf (x t) (v t)) t)
    (henergy_ac : ∀ t0 T : ℝ, 0 ≤ t0 → 0 < T →
      AbsolutelyContinuousOnInterval (fun s => (1 / 2 : ℝ) * ‖a (t0 + s)‖ ^ 2) 0 T) :
    Filter.Tendsto (fun t ↦ ‖a t‖) Filter.atTop (nhds 0) := by
  have hv0 : Filter.Tendsto (fun t ↦ ‖v t‖) Filter.atTop (nhds 0) :=
    (adige_v_energy_dissipation f φ gradf x v a hφ hf_bdd hdf hgradf_lipschitz
      ⟨hsol.1, hsol.2.1, hsol.2.2.2⟩).2.2.2.2
      (hbounded.subset (Set.image_subset_range _ _)) ⟨p, r, hp, hr, hglobal⟩
  rcases (Metric.tendsto_atTop.1 hv0) ρ hρ with ⟨T, hT⟩
  let t1 : ℝ := max T 0
  have ht1 : 0 ≤ t1 := le_max_right _ _
  have hsmall : ∀ t, t1 ≤ t → ‖v t‖ ≤ ρ := by
    intro t htt
    have hdist := hT t (le_trans (le_max_left T 0) htt)
    rw [Real.dist_eq] at hdist
    have : ‖v t‖ < ρ := by simpa using hdist
    exact this.le
  rcases hforce with ⟨C, hC, hforce⟩
  have henergy := eventual_energy_inequality_from_differentiated_adige
    hessφ hessf x v a γ ρ C t1 hlocal hsmall ha_deriv hforce
  let E : ℝ → ℝ := fun s => (1 / 2 : ℝ) * ‖a (t1 + s)‖ ^ 2
  let K : ℝ := C ^ 2 / (2 * γ)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hlinear : ∀ s : ℝ, 0 ≤ s →
      deriv E s ≤ (-γ) * E s + K * ‖v (t1 + s)‖ ^ 2 := by
    intro s hs
    have htail := henergy (t1 + s) ht1 (by linarith)
    have hyoung : C * ‖v (t1 + s)‖ * ‖a (t1 + s)‖ ≤
        (γ / 2) * ‖a (t1 + s)‖ ^ 2 + K * ‖v (t1 + s)‖ ^ 2 := by
      have hsq : 0 ≤ (γ * ‖a (t1 + s)‖ - C * ‖v (t1 + s)‖) ^ 2 / (2 * γ) :=
        div_nonneg (sq_nonneg _) (by positivity)
      dsimp [K]
      have hident :
          (γ / 2) * ‖a (t1 + s)‖ ^ 2 + C ^ 2 / (2 * γ) * ‖v (t1 + s)‖ ^ 2 -
              C * ‖v (t1 + s)‖ * ‖a (t1 + s)‖ =
            (γ * ‖a (t1 + s)‖ - C * ‖v (t1 + s)‖) ^ 2 / (2 * γ) := by
        field_simp [ne_of_gt hγ]
        ring
      linarith
    have hderiv : deriv E s = deriv (fun u => (1 / 2 : ℝ) * ‖a u‖ ^ 2) (t1 + s) := by
      have hF := ((ha_deriv (t1 + s) (by linarith)).norm_sq.const_mul (1 / 2 : ℝ))
      have hshift := hF.comp s ((hasDerivAt_id s).const_add t1)
      have hshift' := hshift.deriv
      simp only [mul_one] at hshift'
      calc
        deriv E s = 1 / 2 * (2 * inner ℝ (a (t1 + s))
            (-hessφ (v (t1 + s)) (a (t1 + s)) - hessf (x (t1 + s)) (v (t1 + s)))) := by
          simpa [E, Function.comp_def] using hshift'
        _ = deriv (fun u => (1 / 2 : ℝ) * ‖a u‖ ^ 2) (t1 + s) := hF.deriv.symm
    rw [hderiv]
    dsimp [E, K]
    nlinarith
  let g : ℝ → ℝ := fun s => ‖v (t1 + max s 0)‖ ^ 2
  have hE_nonneg : ∀ s, 0 ≤ E s := by
    intro s
    dsimp [E]
    positivity
  have hshift : Filter.Tendsto (fun s : ℝ => t1 + s) Filter.atTop Filter.atTop := by
    simpa [add_comm] using
      (Filter.tendsto_atTop_add_const_right Filter.atTop t1 Filter.tendsto_id)
  have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hraw : Filter.Tendsto (fun s : ℝ => ‖v (t1 + s)‖ ^ 2)
        Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using (hv0.comp hshift).pow 2
    refine Filter.Tendsto.congr' ?_ hraw
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
    simp [g, max_eq_left hs]
  have hKg_zero : Filter.Tendsto (fun s => K * g s) Filter.atTop (nhds 0) :=
    by simpa using hg_zero.const_mul K
  have hE_zero : Filter.Tendsto E Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro eps heps
    let delta : ℝ := γ * eps / 2
    have hdelta : 0 < delta := by
      dsimp [delta]
      positivity
    rcases (Metric.tendsto_atTop.1 hKg_zero) delta hdelta with ⟨R0, hR0⟩
    let R : ℝ := max R0 0
    have hR0' : 0 ≤ R := le_max_right _ _
    have htail : ∀ s : ℝ, R ≤ s → K * g s ≤ delta := by
      intro s hs
      have hdist := hR0 s (le_trans (le_max_left R0 0) hs)
      rw [Real.dist_eq] at hdist
      simp only [g] at hdist
      have hnon : 0 ≤ K * ‖v (t1 + max s 0)‖ ^ 2 :=
        mul_nonneg hK (sq_nonneg _)
      simp only [sub_zero] at hdist
      rw [abs_of_nonneg hnon] at hdist
      simpa [g] using hdist.le
    let ER : ℝ → ℝ := fun u => E (R + u)
    have hER_nonneg : ∀ u, 0 ≤ ER u := fun u => hE_nonneg _
    have hER_ac : ∀ T : ℝ, 0 < T -> AbsolutelyContinuousOnInterval ER 0 T := by
      intro T hT
      simpa [ER, E, add_assoc] using henergy_ac (t1 + R) T (by linarith [ht1, hR0']) hT
    have hER_ineq : ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
        deriv ER u ≤ (-γ) * ER u + delta := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with u hu
      change 0 < u at hu
      have hRu : R ≤ R + u := by linarith
      have hRu0 : 0 ≤ R + u := by linarith
      have hlin := hlinear (R + u) hRu0
      have hF := ((ha_deriv (t1 + (R + u))
        (by linarith [ht1, hR0', le_of_lt hu])).norm_sq.const_mul (1 / 2 : ℝ))
      have hFE : HasDerivAt E
          (1 / 2 * (2 * inner ℝ (a (t1 + (R + u)))
            (-hessφ (v (t1 + (R + u))) (a (t1 + (R + u))) -
              hessf (x (t1 + (R + u))) (v (t1 + (R + u)))))) (R + u) := by
        simpa [E, Function.comp_def, add_assoc] using
          hF.comp (R + u) ((hasDerivAt_id (R + u)).const_add t1)
      have htrans := hFE.comp u ((hasDerivAt_id u).const_add R)
      have hderiv : deriv ER u = deriv E (R + u) := by
        have htrans' : deriv ER u = 1 / 2 * (2 * inner ℝ (a (t1 + (R + u)))
            (-hessφ (v (t1 + (R + u))) (a (t1 + (R + u))) -
              hessf (x (t1 + (R + u))) (v (t1 + (R + u))))) := by
          simpa [ER, Function.comp_def] using htrans.deriv
        exact htrans'.trans hFE.deriv.symm
      rw [hderiv]
      have hlin' : deriv E (R + u) ≤ (-γ) * E (R + u) + K * g (R + u) := by
        simpa [g, max_eq_left hRu0] using hlin
      calc
        deriv E (R + u) ≤ (-γ) * E (R + u) + K * g (R + u) := hlin'
        _ ≤ (-γ) * ER u + delta := by
          simp only [ER]
          gcongr
          exact htail (R + u) hRu
    have hGR := Attouch_Bot_Csetnek_Closed_loop_damping_2023.gronwall_inequality
      ER (fun _ : ℝ => -γ) (fun _ : ℝ => delta) (fun u _ => hER_nonneg u) hER_ac
      (fun T _ => continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      (fun T _ => continuous_const.continuousOn.integrableOn_compact isCompact_Icc) hER_ineq
    have hexp : Filter.Tendsto (fun s : ℝ => Real.exp (-γ * s))
        Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.tendsto_id.const_mul_atTop hγ)
    rcases (Metric.tendsto_atTop.1 (hexp.const_mul (ER 0))) (eps / 2)
      (by positivity) with ⟨S, hS⟩
    refine ⟨R + max S 0, ?_⟩
    intro t ht
    let s : ℝ := t - R
    have hs : 0 ≤ s := by
      dsimp [s]
      linarith [le_max_right S 0]
    have hsS : S ≤ s := by
      dsimp [s]
      linarith [le_max_left S 0]
    have hA : (∫ r in Set.Icc 0 s, (fun _ : ℝ => -γ) r) = -γ * s := by
      calc
        (∫ r in Set.Icc 0 s, (fun _ : ℝ => -γ) r) =
            ∫ r in 0..s, (-γ : ℝ) := by
              rw [intervalIntegral.integral_of_le hs,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        _ = -γ * s := by
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
              ring
    have hinner : ∀ u, u ∈ Set.Icc (0 : ℝ) s →
        (∫ q in Set.Icc 0 u, (fun _ : ℝ => -γ) q) = -γ * u := by
      intro u hu
      calc
        (∫ q in Set.Icc 0 u, (fun _ : ℝ => -γ) q) =
            ∫ q in 0..u, (-γ : ℝ) := by
              rw [intervalIntegral.integral_of_le hu.1,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        _ = -γ * u := by
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
              ring
    have hP :
        (∫ u in Set.Icc 0 s,
          Real.exp (-(∫ q in Set.Icc 0 u, (fun _ : ℝ => -γ) q)) * delta) =
          delta * (∫ u in 0..s, Real.exp (γ * u)) := by
      calc
        (∫ u in Set.Icc 0 s,
          Real.exp (-(∫ q in Set.Icc 0 u, (fun _ : ℝ => -γ) q)) * delta) =
            ∫ u in Set.Icc 0 s, delta * Real.exp (γ * u) := by
              apply MeasureTheory.integral_congr_ae
              refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr ?_
              filter_upwards with u hu
              rw [hinner u hu]
              rw [neg_mul, neg_neg]
              ring
        _ = delta * (∫ u in Set.Icc 0 s, Real.exp (γ * u)) := by
              rw [MeasureTheory.integral_const_mul]
        _ = delta * (∫ u in 0..s, Real.exp (γ * u)) := by
              rw [intervalIntegral.integral_of_le hs,
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hGRs := hGR s hs
    rw [hA, hP] at hGRs
    have hER_bound : ER s ≤ Real.exp (-γ * s) * ER 0 +
        delta * (Real.exp (-γ * s) *
          (∫ u in 0..s, Real.exp (γ * u))) := by
      calc
        ER s ≤ Real.exp (-γ * s) *
            (ER 0 + delta * (∫ u in 0..s, Real.exp (γ * u))) := hGRs
        _ = Real.exp (-γ * s) * ER 0 + delta *
            (Real.exp (-γ * s) *
              (∫ u in 0..s, Real.exp (γ * u))) := by ring
    have hkernel := exp_kernel_integral_le_one γ 0 s hγ hs
    have hforcing : delta * (Real.exp (-γ * s) *
        (∫ u in 0..s, Real.exp (γ * u))) ≤ eps / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hkernel (le_of_lt hdelta)
      have hdelta_div : delta * (1 / γ) = eps / 2 := by
        dsimp [delta]
        field_simp [ne_of_gt hγ]
      calc
        delta * (Real.exp (-γ * s) *
            (∫ u in 0..s, Real.exp (γ * u))) ≤ delta * (1 / γ) := hmul
        _ = eps / 2 := hdelta_div
    have hsmall := hS s hsS
    rw [Real.dist_eq, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg (hER_nonneg 0) (Real.exp_pos _).le)] at hsmall
    have hERs_nonneg : 0 ≤ ER s := hER_nonneg s
    have hERs_lt : ER s < eps := by
      linarith
    have hEt : E t < eps := by
      simpa [ER, s] using hERs_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nonneg t)]
    exact hEt
  have hsq_zero : Filter.Tendsto (fun s => ‖a (t1 + s)‖ ^ 2)
      Filter.atTop (nhds 0) := by
    simpa [E] using hE_zero.const_mul (2 : ℝ)
  have hnorm_shift : Filter.Tendsto (fun s => ‖a (t1 + s)‖)
      Filter.atTop (nhds 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    refine Filter.Tendsto.congr (fun s => ?_) hsqrt
    simp only [Function.comp_apply]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hback : Filter.Tendsto (fun t : ℝ => t - t1) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      (Filter.tendsto_atTop_add_const_right Filter.atTop (-t1) Filter.tendsto_id)
  refine Filter.Tendsto.congr (fun t => ?_) (hnorm_shift.comp hback)
  simp only [Function.comp_apply]
  congr 2
  ring
