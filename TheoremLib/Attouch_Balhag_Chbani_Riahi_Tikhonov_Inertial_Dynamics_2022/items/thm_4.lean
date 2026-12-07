import Mathlib
import Foundation.Differentiation.LipschitzGradient
import Foundation.Differentiation.ODE
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.ext_thm_3

/-! `tendsto_at_right_of_norm_deriv_le` (derivative bounded on a right interval ⇒
limit exists at the right endpoint) is supplied canonically by
`Foundation.Differentiation.ODE`. -/
recall tendsto_at_right_of_norm_deriv_le

/-! `fderiv_continuous_of_bounded_lipschitz` (bounded derivative on bounded sets ⇒
continuous Fréchet derivative) is supplied canonically by
`Foundation.Differentiation.LipschitzGradient`. -/
recall fderiv_continuous_of_bounded_lipschitz

namespace AttouchBalhagChbaniRiahi2022

private theorem energy_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (ε : ℝ → ℝ) (delta t : ℝ) (x dx ddx : ℝ → H)
    (hf : Differentiable ℝ f) (hε : ContDiff ℝ 1 ε)
    (hx : HasDerivAt x (dx t) t) (hdx : HasDerivAt dx (ddx t) t)
    (hode : ddx t + (delta * Real.sqrt (ε t)) • dx t +
      (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x t)) + ε t • x t = 0) :
    HasDerivAt (fun s => ‖dx s‖ ^ 2 / 2 + f (x s) + ε s / 2 * ‖x s‖ ^ 2)
      (-delta * Real.sqrt (ε t) * ‖dx t‖ ^ 2 + deriv ε t * ‖x t‖ ^ 2 / 2) t := by
  have hk : HasDerivAt (fun s => ‖dx s‖ ^ 2 / 2)
      (inner ℝ (dx t) (ddx t)) t := by
    convert hdx.norm_sq.div_const 2 using 1 <;> ring
  have hf' : HasDerivAt (fun s => f (x s)) (fderiv ℝ f (x t) (dx t)) t :=
    by simpa only [Function.comp_apply] using
      (hf (x t)).hasFDerivAt.comp_hasDerivAt t hx
  have hε' : HasDerivAt (fun s => ε s / 2) (deriv ε t / 2) t := by
    convert ((hε.differentiable (by norm_num)) t).hasDerivAt.div_const 2 using 1
  have hr : HasDerivAt (fun s => ε s / 2 * ‖x s‖ ^ 2)
      (deriv ε t / 2 * ‖x t‖ ^ 2 + (ε t / 2) * (2 * inner ℝ (x t) (dx t))) t :=
    hε'.mul hx.norm_sq
  convert hk.add (hf'.add hr) using 1
  · ext s
    simp only [Pi.add_apply]
    ring

  · have hddx : ddx t = -((delta * Real.sqrt (ε t)) • dx t +
        (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x t)) + ε t • x t) :=
      eq_neg_of_add_eq_zero_left (by convert hode using 1 <;> abel)
    rw [hddx, inner_neg_right, inner_add_right, inner_add_right, inner_smul_right,
      real_inner_comm]
    have hgrad : inner ℝ (dx t)
        ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x t))) =
        fderiv ℝ f (x t) (dx t) := by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [hgrad]
    have hreg : inner ℝ (dx t) (ε t • x t) = ε t * inner ℝ (x t) (dx t) := by
      rw [real_inner_comm, inner_smul_left]
      simp
    rw [hreg, real_inner_self_eq_norm_sq]
    ring

/-- A nonnegative locally integrable function whose interval primitives are
uniformly bounded is integrable on the right ray. -/
private theorem integrableOn_Ici_of_nonneg_intervalIntegral_bounded_local
    {a : ℝ} {g : ℝ → ℝ} (hlocal : ∀ R > a, MeasureTheory.IntegrableOn g (Set.Ioc a R))
    (hnonneg : ∀ t > a, 0 ≤ g t) (B : ℝ)
    (hbound : ∀ R ≥ a, ∫ t in a..R, g t ≤ B) :
    MeasureTheory.IntegrableOn g (Set.Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded B a
    (b := fun t : ℝ => t) ?_ Filter.tendsto_id ?_
  · intro R
    rcases lt_or_ge a R with hR | hR
    · exact hlocal R hR
    · rw [Set.Ioc_eq_empty_of_le hR]
      exact MeasureTheory.integrableOn_empty
  · filter_upwards [Filter.eventually_ge_atTop a] with R hR
    have hnorm : (∫ t in a..R, ‖g t‖) = ∫ t in a..R, g t := by
      rw [intervalIntegral.integral_of_le hR]
      rw [intervalIntegral.integral_of_le hR]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      exact Real.norm_of_nonneg (hnonneg t ht.1)
    rw [hnorm]
    exact hbound R hR

private theorem norm_sub_le_of_hasDerivAt_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t M : ℝ} {u du : ℝ → E} (hst : s ≤ t)
    (hdu : ∀ r, s ≤ r → r ≤ t → HasDerivAt u (du r) r)
    (hbound : ∀ r, s ≤ r → r ≤ t → ‖du r‖ ≤ M) :
    ‖u t - u s‖ ≤ M * (t - s) := by
  have hcont : ContinuousOn u (Set.Icc s t) := by
    intro r hr
    exact (hdu r hr.1 hr.2).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ u (Set.Ioo s t) := by
    intro r hr
    exact (hdu r hr.1.le hr.2.le).differentiableAt.differentiableWithinAt
  have hderiv_bound : ∀ᵐ r : ℝ, r ∈ Set.Ioo s t → ‖deriv u r‖ ≤ M := by
    filter_upwards [] with r hr
    simpa [(hdu r hr.1.le hr.2.le).deriv] using hbound r hr.1.le hr.2.le
  calc
    ‖u t - u s‖ ≤ ∫ r in s..t, M :=
      norm_sub_le_integral_of_norm_deriv_le_of_le hst hcont hdiff hderiv_bound
        intervalIntegrable_const
    _ = M * (t - s) := by simp [mul_comm]

set_option maxHeartbeats 800000 in
/-- The global well-posedness and energy conclusion of Theorem 7. -/
theorem theorem7_global_solution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (ε : ℝ → ℝ) (t0 δ : ℝ) (x0 v0 : H)
    (hH0 : AssumptionH0 H f ε t0) (hδ : 0 < δ)
    : ∃ x dx ddx : ℝ → H,
      x t0 = x0 ∧ dx t0 = v0 ∧
      (∀ t, t0 ≤ t → HasDerivAt x (dx t) t ∧ HasDerivAt dx (ddx t) t ∧
        ddx t + (δ * Real.sqrt (ε t)) • dx t +
          (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x t)) + ε t • x t = 0) ∧
      (∃ W : ℝ → ℝ, W = (fun t => ‖dx t‖ ^ 2 / 2 + f (x t) + ε t / 2 * ‖x t‖ ^ 2) ∧
        AntitoneOn W (Set.Ici t0)) ∧
      MeasureTheory.IntegrableOn (fun t => Real.sqrt (ε t) * ‖dx t‖ ^ 2) (Set.Ici t0) ∧
      (∀ (x' dx' ddx' : ℝ → H), x' t0 = x0 → dx' t0 = v0 →
        (∀ t, t0 ≤ t → HasDerivAt x' (dx' t) t ∧ HasDerivAt dx' (ddx' t) t ∧
          ddx' t + (δ * Real.sqrt (ε t)) • dx' t +
            (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x' t)) + ε t • x' t = 0) →
        Set.EqOn x x' (Set.Ici t0) ∧ Set.EqOn dx dx' (Set.Ici t0)) := by
  let F : ℝ → H × H → H × H := fun t z =>
    (z.2, -((δ * Real.sqrt (ε t)) • z.2 +
      (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z.1) + ε t • z.1))
  have hεcont : Continuous ε := hH0.epsilon_C1.continuous
  have hfderivcont : Continuous (fderiv ℝ f) :=
    fderiv_continuous_of_bounded_lipschitz f hH0.gradient_lipschitz_on_bounded_sets
  have hgradcont : Continuous (fun u : H =>
      (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f u)) := by
    exact (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.continuous.comp hfderivcont
  have hFcont : Continuous (fun p : ℝ × (H × H) => F p.1 p.2) := by
    dsimp [F]
    fun_prop (disch := aesop)
  have hFlip : IsUniformLocallyLipschitzInState_nonautonomous F := by
    intro t p
    obtain ⟨L, hL, hgrad⟩ :=
      hH0.gradient_lipschitz_on_bounded_sets (‖p.1‖ + 1) (by positivity)
    let I : Set ℝ := ε ⁻¹' Metric.ball (ε t) 1
    let U : Set (H × H) := Metric.ball p 1
    let B : ℝ := |ε t| + 1
    let C : ℝ := 1 + |δ| * Real.sqrt B + L + B
    refine ⟨I, ?_, U, ?_, C, ?_, ?_⟩
    · exact hεcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
    · exact Metric.ball_mem_nhds _ zero_lt_one
    · dsimp [C]
      positivity
    · intro s hs y hy z hz
      have hsε : |ε s| ≤ B := by
        dsimp [I] at hs
        have hs' : dist (ε s) (ε t) < 1 := hs
        rw [Real.dist_eq] at hs'
        dsimp [B]
        calc
          |ε s| = |(ε s - ε t) + ε t| := by ring_nf
          _ ≤ |ε s - ε t| + |ε t| := abs_add_le _ _
          _ ≤ 1 + |ε t| := by gcongr
          _ = |ε t| + 1 := by ring
      have hys : ‖y.1‖ ≤ ‖p.1‖ + 1 := by
        dsimp [U] at hy
        have hy' : ‖y - p‖ < 1 := by simpa [dist_eq_norm] using hy
        calc
          ‖y.1‖ ≤ ‖y.1 - p.1‖ + ‖p.1‖ := norm_le_norm_sub_add _ _
          _ ≤ ‖y - p‖ + ‖p.1‖ := by
            gcongr
            simpa using norm_fst_le (y - p)
          _ ≤ 1 + ‖p.1‖ := by gcongr
          _ = ‖p.1‖ + 1 := by ring
      have hzs : ‖z.1‖ ≤ ‖p.1‖ + 1 := by
        dsimp [U] at hz
        have hz' : ‖z - p‖ < 1 := by simpa [dist_eq_norm] using hz
        calc
          ‖z.1‖ ≤ ‖z.1 - p.1‖ + ‖p.1‖ := norm_le_norm_sub_add _ _
          _ ≤ ‖z - p‖ + ‖p.1‖ := by
            gcongr
            simpa using norm_fst_le (z - p)
          _ ≤ 1 + ‖p.1‖ := by gcongr
          _ = ‖p.1‖ + 1 := by ring
      have hG : ‖(InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y.1) -
          (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z.1)‖ ≤ L * ‖y.1 - z.1‖ := by
        rw [← map_sub, (InnerProductSpace.toDual ℝ H).symm.norm_map]
        exact hgrad y.1 z.1 hys hzs
      have hsqrt : Real.sqrt (ε s) ≤ Real.sqrt B := by
        apply Real.sqrt_le_sqrt
        exact le_trans (le_abs_self _) hsε
      have hsecond : ‖-((δ * Real.sqrt (ε s)) • (y.2 - z.2) +
          ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y.1) -
            (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z.1)) +
          ε s • (y.1 - z.1))‖ ≤
          (|δ| * Real.sqrt B + L + B) * ‖y - z‖ := by
        have hyz1 : ‖y.1 - z.1‖ ≤ ‖y - z‖ := by
          simpa using norm_fst_le (y - z)
        have hyz2 : ‖y.2 - z.2‖ ≤ ‖y - z‖ := by
          simpa using norm_snd_le (y - z)
        have hdamp : ‖(δ * Real.sqrt (ε s)) • (y.2 - z.2)‖ ≤
            |δ| * Real.sqrt B * ‖y - z‖ := by
          rw [norm_smul]
          simp only [Real.norm_eq_abs]
          calc
            |δ * Real.sqrt (ε s)| * ‖y.2 - z.2‖ =
                |δ| * Real.sqrt (ε s) * ‖y.2 - z.2‖ := by
                  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            _ ≤ |δ| * Real.sqrt B * ‖y - z‖ := by gcongr
        have hgrad' : ‖(InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y.1) -
            (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z.1)‖ ≤ L * ‖y - z‖ :=
          hG.trans (mul_le_mul_of_nonneg_left hyz1 hL)
        have hreg : ‖ε s • (y.1 - z.1)‖ ≤ B * ‖y - z‖ := by
          rw [norm_smul]
          simp only [Real.norm_eq_abs]
          exact mul_le_mul hsε hyz1 (norm_nonneg _) (by positivity)
        calc
          _ ≤ ‖(δ * Real.sqrt (ε s)) • (y.2 - z.2)‖ +
              ‖(InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y.1) -
                (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z.1)‖ +
              ‖ε s • (y.1 - z.1)‖ := by
                rw [norm_neg]
                nlinarith [norm_add_le ((δ * Real.sqrt (ε s)) • (y.2 - z.2) +
                  ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y.1) -
                    (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z.1)))
                  (ε s • (y.1 - z.1)),
                  norm_add_le ((δ * Real.sqrt (ε s)) • (y.2 - z.2))
                  ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y.1) -
                    (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z.1))]
          _ ≤ |δ| * Real.sqrt B * ‖y - z‖ + L * ‖y - z‖ + B * ‖y - z‖ := by
                exact add_le_add (add_le_add hdamp hgrad') hreg
          _ = (|δ| * Real.sqrt B + L + B) * ‖y - z‖ := by ring
      have hFdiff : F s y - F s z =
          (y.2 - z.2, -((δ * Real.sqrt (ε s)) • (y.2 - z.2) +
            ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y.1) -
              (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z.1)) +
            ε s • (y.1 - z.1))) := by
        dsimp [F]
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub]
        rw [smul_sub, smul_sub]
        abel
      rw [hFdiff, Prod.norm_def]
      apply max_le
      · calc
          ‖y.2 - z.2‖ ≤ ‖y - z‖ := by simpa using norm_snd_le (y - z)
          _ ≤ C * ‖y - z‖ := by
            dsimp [C]
            have : 0 ≤ |δ| * Real.sqrt B + L + B := by positivity
            nlinarith [norm_nonneg (y - z)]
      · exact hsecond.trans (by
          change (|δ| * Real.sqrt B + L + B) * ‖y - z‖ ≤
            (1 + |δ| * Real.sqrt B + L + B) * ‖y - z‖
          have : 0 ≤ |δ| * Real.sqrt B + L + B := by positivity
          nlinarith [norm_nonneg (y - z)])
  obtain ⟨Tmax, z, hzmax, hzuniq, hzextend⟩ :=
    locallyLipschitz_ode_continuation_nonautonomous F t0 (x0, v0) hFcont hFlip
  let x : ℝ → H := fun t => (z t).1
  let dx : ℝ → H := fun t => (z t).2
  let ddx : ℝ → H := fun t => (F t (z t)).2
  have hphase (t : ℝ) (ht0 : t0 ≤ t) (htT : (t : WithTop ℝ) < Tmax) :
      HasDerivAt x (dx t) t ∧ HasDerivAt dx (ddx t) t ∧
        ddx t + (δ * Real.sqrt (ε t)) • dx t +
          (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x t)) + ε t • x t = 0 := by
    have hz := hzmax.2.2.1 t ht0 htT
    refine ⟨?_, ?_, ?_⟩
    · have hfst := (hasDerivAt_const t (ContinuousLinearMap.fst ℝ H H)).clm_apply hz
      simpa [x, dx, F] using hfst
    · have hsnd := (hasDerivAt_const t (ContinuousLinearMap.snd ℝ H H)).clm_apply hz
      simpa [dx, ddx] using hsnd
    · simp [x, dx, ddx, F]
      abel
  have henergy (t : ℝ) (ht0 : t0 ≤ t) (htT : (t : WithTop ℝ) < Tmax) :
      HasDerivAt (fun s => ‖dx s‖ ^ 2 / 2 + f (x s) + ε s / 2 * ‖x s‖ ^ 2)
        (-δ * Real.sqrt (ε t) * ‖dx t‖ ^ 2 + deriv ε t * ‖x t‖ ^ 2 / 2) t := by
    exact energy_hasDerivAt f ε δ t x dx ddx hH0.differentiable hH0.epsilon_C1
      (hphase t ht0 htT).1 (hphase t ht0 htT).2.1 (hphase t ht0 htT).2.2
  let W : ℝ → ℝ := fun t => ‖dx t‖ ^ 2 / 2 + f (x t) + ε t / 2 * ‖x t‖ ^ 2
  have hW_deriv_nonpos (t : ℝ) (ht0 : t0 ≤ t) (htT : (t : WithTop ℝ) < Tmax) :
      deriv W t ≤ 0 := by
    have hW := henergy t ht0 htT
    rw [show W = (fun s => ‖dx s‖ ^ 2 / 2 + f (x s) + ε s / 2 * ‖x s‖ ^ 2) by rfl,
      hW.deriv]
    have hε' : deriv ε t ≤ 0 :=
      deriv_nonpos_of_antitoneOn_Ici (hH0.epsilon_C1.differentiable (by norm_num) t)
        (fun y hy => hH0.epsilon_nonincreasing ht0 (ht0.trans hy) hy)
    have hdamp : -δ * Real.sqrt (ε t) * ‖dx t‖ ^ 2 ≤ 0 := by
      have : 0 ≤ δ * Real.sqrt (ε t) * ‖dx t‖ ^ 2 := by positivity
      linarith
    have hreg : deriv ε t * ‖x t‖ ^ 2 / 2 ≤ 0 := by
      have : 0 ≤ ‖x t‖ ^ 2 / 2 := by positivity
      nlinarith
    linarith
  have hWanti_finite (T : ℝ) (hTmax : Tmax = (T : WithTop ℝ)) :
      AntitoneOn W (Set.Ico t0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · intro t ht
      exact (henergy t ht.1 (by simpa [hTmax] using ht.2)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (henergy t ht.1.le (by simpa [hTmax] using ht.2)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact hW_deriv_nonpos t ht.1.le (by simpa [hTmax] using ht.2)
  have hTtop : Tmax = (⊤ : WithTop ℝ) := by
    by_contra hTtop
    obtain ⟨T, hTmax'⟩ := (WithTop.ne_top_iff_exists).mp hTtop
    have hTmax : Tmax = (T : WithTop ℝ) := hTmax'.symm
    rcases hH0.minimizers_nonempty with ⟨xstar, hxstar⟩
    let A : ℝ := W t0 - f xstar
    let V : ℝ := Real.sqrt (2 * A)
    have hA : 0 ≤ A := by
        have hmin : f xstar ≤ f (x t0) := hxstar (x t0)
        have hreg : 0 ≤ ε t0 / 2 * ‖x t0‖ ^ 2 := by
          exact mul_nonneg (div_nonneg (hH0.epsilon_positive t0 le_rfl).le (by norm_num)) (sq_nonneg _)
        dsimp [A, W]
        nlinarith [norm_nonneg (dx t0)]
    have hV : 0 ≤ V := Real.sqrt_nonneg _
    have hV2 : V ^ 2 = 2 * A := by
        dsimp [V]
        rw [Real.sq_sqrt]
        positivity
    have hdxbound : ∀ t, t0 ≤ t → t < T → ‖dx t‖ ≤ V := by
        intro t ht0 htT
        have hWt : W t ≤ W t0 :=
          hWanti_finite T hTmax ⟨le_rfl, lt_of_le_of_lt ht0 htT⟩ ⟨ht0, htT⟩ ht0
        have hmin : f xstar ≤ f (x t) := hxstar (x t)
        have hreg : 0 ≤ ε t / 2 * ‖x t‖ ^ 2 := by
          exact mul_nonneg (div_nonneg (hH0.epsilon_positive t ht0).le (by norm_num)) (sq_nonneg _)
        have hsq : ‖dx t‖ ^ 2 ≤ 2 * A := by
          dsimp [A, W] at *
          nlinarith [norm_nonneg (dx t)]
        nlinarith [norm_nonneg (dx t)]
    have hx0 : x t0 = x0 := by
        simpa [x] using congrArg Prod.fst hzmax.2.1
    let R : ℝ := ‖x0‖ + V * (T - t0)
    have hxbound : ∀ t, t0 ≤ t → t < T → ‖x t‖ ≤ R := by
        intro t ht0 htT
        have hdisp : ‖x t - x t0‖ ≤ V * (t - t0) :=
          norm_sub_le_of_hasDerivAt_bound ht0
            (fun r hrs hrt => (hphase r hrs (by
              simpa [hTmax] using (lt_of_le_of_lt hrt htT))).1)
            (fun r hrs hrt => hdxbound r hrs (lt_of_le_of_lt hrt htT))
        have htime : t - t0 ≤ T - t0 := by linarith
        calc
          ‖x t‖ ≤ ‖x t - x t0‖ + ‖x t0‖ := norm_le_norm_sub_add _ _
          _ ≤ V * (t - t0) + ‖x0‖ := by
            rw [hx0] at hdisp
            rw [hx0]
            exact add_le_add hdisp (le_refl _)
          _ ≤ V * (T - t0) + ‖x0‖ := by gcongr
          _ = R := by dsimp [R]; ring
    have ht0T : t0 < T := by
      simpa [hTmax] using hzmax.1
    have hR : 0 ≤ R := by
      dsimp [R]
      exact add_nonneg (norm_nonneg _) (mul_nonneg hV (by linarith))
    let r0 : ℝ := 1 + max R ‖xstar‖
    have hr0 : 0 < r0 := by dsimp [r0]; positivity
    obtain ⟨L, hL, hLip⟩ := hH0.gradient_lipschitz_on_bounded_sets r0 hr0
    let G : ℝ := L * (R + ‖xstar‖) + ‖fderiv ℝ f xstar‖
    have hG : 0 ≤ G := by
      dsimp [G]
      exact add_nonneg (mul_nonneg hL (add_nonneg hR (norm_nonneg _))) (norm_nonneg _)
    have hgradbound : ∀ t, t0 ≤ t → t < T → ‖fderiv ℝ f (x t)‖ ≤ G := by
      intro t ht0 htT
      have hxt : ‖x t‖ ≤ r0 := by
        calc
          ‖x t‖ ≤ R := hxbound t ht0 htT
          _ ≤ max R ‖xstar‖ := le_max_left _ _
          _ ≤ r0 := by dsimp [r0]; linarith
      have hxstar : ‖xstar‖ ≤ r0 := by
        calc
          ‖xstar‖ ≤ max R ‖xstar‖ := le_max_right _ _
          _ ≤ r0 := by dsimp [r0]; linarith
      have hdiff := hLip (x t) xstar hxt hxstar
      have hsub : ‖x t - xstar‖ ≤ R + ‖xstar‖ := by
        calc
          ‖x t - xstar‖ ≤ ‖x t‖ + ‖xstar‖ := norm_sub_le _ _
          _ ≤ R + ‖xstar‖ := add_le_add (hxbound t ht0 htT) (le_refl _)
      calc
        ‖fderiv ℝ f (x t)‖ ≤ ‖fderiv ℝ f (x t) - fderiv ℝ f xstar‖ + ‖fderiv ℝ f xstar‖ :=
          norm_le_norm_sub_add _ _
        _ ≤ L * ‖x t - xstar‖ + ‖fderiv ℝ f xstar‖ := add_le_add hdiff (le_refl _)
        _ ≤ G := by dsimp [G]; gcongr
    let Aacc : ℝ := |δ| * Real.sqrt (ε t0) * V + G + ε t0 * R
    have hAacc : 0 ≤ Aacc := by
      dsimp [Aacc]
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hV) hG)
        (mul_nonneg (hH0.epsilon_positive t0 le_rfl).le hR)
    have hddxbound : ∀ t, t0 ≤ t → t < T → ‖ddx t‖ ≤ Aacc := by
      intro t ht0 htT
      have heps : ε t ≤ ε t0 := hH0.epsilon_nonincreasing (show t0 ≤ t0 from le_rfl) ht0 ht0
      have hsqrt : Real.sqrt (ε t) ≤ Real.sqrt (ε t0) :=
        Real.sqrt_le_sqrt heps
      have hode := (hphase t ht0 (by simpa [hTmax] using htT)).2.2
      have hddx : ddx t = -((δ * Real.sqrt (ε t)) • dx t +
          (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x t)) + ε t • x t) :=
        eq_neg_of_add_eq_zero_left (by convert hode using 1 <;> abel)
      rw [hddx, norm_neg]
      calc
        ‖(δ * Real.sqrt (ε t)) • dx t +
            (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x t)) + ε t • x t‖ ≤
            ‖(δ * Real.sqrt (ε t)) • dx t‖ +
              ‖(InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x t))‖ + ‖ε t • x t‖ := by
              calc
                _ ≤ ‖(δ * Real.sqrt (ε t)) • dx t +
                    (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x t))‖ + ‖ε t • x t‖ :=
                  norm_add_le _ _
                _ ≤ _ := add_le_add (norm_add_le _ _) (le_refl _)
        _ ≤ |δ| * Real.sqrt (ε t0) * V + G + ε t0 * R := by
          rw [norm_smul, (InnerProductSpace.toDual ℝ H).symm.norm_map, norm_smul]
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have heps0 : 0 ≤ ε t := (hH0.epsilon_positive t ht0).le
          rw [abs_of_nonneg heps0]
          have hdamp : |δ| * Real.sqrt (ε t) * ‖dx t‖ ≤
              |δ| * Real.sqrt (ε t0) * V := by
            gcongr
            exact hdxbound t ht0 htT
          have hreg : ε t * ‖x t‖ ≤ ε t0 * R := by
            exact mul_le_mul heps (hxbound t ht0 htT) (norm_nonneg _)
              (hH0.epsilon_positive t0 le_rfl).le
          exact add_le_add (add_le_add hdamp (hgradbound t ht0 htT)) hreg
    let K : ℝ := max V Aacc
    have hK : 0 ≤ K := le_trans hV (le_max_left _ _)
    have hFbound : ∀ t, t0 ≤ t → t < T → ‖F t (z t)‖ ≤ K := by
      intro t ht0 htT
      change ‖(dx t, ddx t)‖ ≤ K
      rw [Prod.norm_def]
      exact max_le (le_trans (hdxbound t ht0 htT) (le_max_left _ _))
        (le_trans (hddxbound t ht0 htT) (le_max_right _ _))
    obtain ⟨l, hlim⟩ := tendsto_at_right_of_norm_deriv_le ht0T hK
      (fun t ht0 htT => hzmax.2.2.1 t ht0 (by simpa [hTmax] using htT))
      (fun t ht0 htT => hFbound t ht0 htT)
    have hdomain : Set.Ico t0 T = {t : ℝ | t0 ≤ t ∧ (t : WithTop ℝ) < Tmax} := by
      ext t
      simp [hTmax]
    obtain ⟨S, hTS, w, hwode, hwz⟩ := hzextend T hTmax l (hdomain ▸ hlim)
    have hsub : {t : ℝ | t0 ≤ t ∧ (t : WithTop ℝ) < Tmax} ⊆ Set.Ico t0 S := by
      intro t ht
      constructor
      · exact ht.1
      · have htT : t < T := by simpa [hTmax] using ht.2
        exact lt_trans htT hTS
    have hmax := hzmax.2.2.2 (Set.Ico t0 S) w Set.ordConnected_Ico
      (by exact ⟨le_rfl, lt_trans ht0T hTS⟩)
      (by intro t ht; exact hwode t ht.1 ht.2)
      hsub
      (by intro t ht0 htT; exact (hwz t ht0 (by simpa [hTmax] using htT)).symm)
    have hTin : T ∈ Set.Ico t0 S ∩ Set.Ici t0 :=
      ⟨⟨ht0T.le, hTS⟩, ht0T.le⟩
    have hbad := hmax hTin
    exact (lt_irrefl T) (by simpa [hTmax] using hbad.2)
  have hphase_all (t : ℝ) (ht : t0 ≤ t) := hphase t ht (by simp [hTtop])
  have henergy_all (t : ℝ) (ht : t0 ≤ t) := henergy t ht (by simp [hTtop])
  have hx0 : x t0 = x0 := by
    simpa [x] using congrArg Prod.fst hzmax.2.1
  have hdx0 : dx t0 = v0 := by
    simpa [dx] using congrArg Prod.snd hzmax.2.1
  have hWanti : AntitoneOn W (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro t ht
      exact (henergy_all t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (henergy_all t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact hW_deriv_nonpos t ht.le (by simp [hTtop])
  have hg : MeasureTheory.IntegrableOn (fun t => Real.sqrt (ε t) * ‖dx t‖ ^ 2)
      (Set.Ici t0) := by
    let g : ℝ → ℝ := fun t => Real.sqrt (ε t) * ‖dx t‖ ^ 2
    have hgnonneg : ∀ t > t0, 0 ≤ g t := by
      intro t ht
      dsimp [g]
      positivity
    have hglocal : ∀ R > t0, MeasureTheory.IntegrableOn g (Set.Ioc t0 R) := by
      intro R hR
      have hdxcont : ContinuousOn dx (Set.Icc t0 R) :=
        HasDerivAt.continuousOn fun t ht => (hphase_all t ht.1).2.1
      have hgcont : ContinuousOn g (Set.Icc t0 R) := by
        dsimp [g]
        fun_prop
      exact (hgcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rcases hH0.minimizers_nonempty with ⟨xstar, hxstar⟩
    have hprimitive_bound : ∀ R ≥ t0, ∫ t in t0..R, g t ≤ (W t0 - f xstar) / δ := by
      intro R hR
      rcases eq_or_lt_of_le hR with rfl | hRlt
      · rw [intervalIntegral.integral_same]
        apply div_nonneg
        · have hmin : f xstar ≤ f (x t0) := hxstar (x t0)
          have hkin : 0 ≤ ‖dx t0‖ ^ 2 / 2 := by positivity
          have hreg : 0 ≤ ε t0 / 2 * ‖x t0‖ ^ 2 := by
            exact mul_nonneg (div_nonneg (hH0.epsilon_positive t0 le_rfl).le zero_le_two) (sq_nonneg _)
          dsimp [W]
          linarith
        · exact hδ.le
      have hgI : IntervalIntegrable g MeasureTheory.volume t0 R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2
          (hglocal R hRlt)
      have hdxcont : ContinuousOn dx (Set.Icc t0 R) :=
        HasDerivAt.continuousOn fun t ht => (hphase_all t ht.1).2.1
      have hxcont : ContinuousOn x (Set.Icc t0 R) :=
        HasDerivAt.continuousOn fun t ht => (hphase_all t ht.1).1
      have hepscont : ContinuousOn ε (Set.Icc t0 R) := hεcont.continuousOn
      have hepsderivcont : ContinuousOn (deriv ε) (Set.Icc t0 R) :=
        hH0.epsilon_C1.continuous_deriv_one.continuousOn
      have hderivcont : ContinuousOn (deriv W) (Set.Icc t0 R) := by
        have hright : ContinuousOn
            (fun t => -δ * Real.sqrt (ε t) * ‖dx t‖ ^ 2 +
              deriv ε t * ‖x t‖ ^ 2 / 2) (Set.Icc t0 R) := by
          fun_prop
        apply hright.congr
        intro t ht
        simpa only [W] using (henergy_all t ht.1).deriv
      have hderivI : IntervalIntegrable (deriv W) MeasureTheory.volume t0 R :=
        hderivcont.intervalIntegrable_of_Icc hR
      have hpoint : ∀ t ∈ Set.Icc t0 R, δ * g t ≤ -deriv W t := by
        intro t ht
        have heps' : deriv ε t ≤ 0 :=
          deriv_nonpos_of_antitoneOn_Ici (hH0.epsilon_C1.differentiable (by norm_num) t)
            (fun y hy => hH0.epsilon_nonincreasing ht.1 (ht.1.trans hy) hy)
        have hsqrt : 0 ≤ Real.sqrt (ε t) := Real.sqrt_nonneg _
        have hsqdx : 0 ≤ ‖dx t‖ ^ 2 := sq_nonneg _
        have hsqx : 0 ≤ ‖x t‖ ^ 2 / 2 := by positivity
        rw [(henergy_all t ht.1).deriv]
        dsimp [g]
        nlinarith
      have hmono := intervalIntegral.integral_mono_on hR
        (hgI.const_mul δ) hderivI.neg hpoint
      have hFTC : (∫ t in t0..R, deriv W t) = W R - W t0 := by
        apply intervalIntegral.integral_deriv_eq_sub
        · intro t ht
          rw [Set.uIcc_of_le hR] at ht
          exact (henergy_all t ht.1).differentiableAt
        · exact hderivI
      have hscaled : δ * (∫ t in t0..R, g t) ≤ W t0 - W R := by
        calc
          δ * (∫ t in t0..R, g t) ≤ ∫ t in t0..R, -deriv W t := by
            simpa only [intervalIntegral.integral_const_mul] using hmono
          _ = -(∫ t in t0..R, deriv W t) := intervalIntegral.integral_neg
          _ = W t0 - W R := by rw [hFTC]; ring
      have hmin : f xstar ≤ f (x R) := hxstar (x R)
      have hkin : 0 ≤ ‖dx R‖ ^ 2 / 2 := by positivity
      have hreg : 0 ≤ ε R / 2 * ‖x R‖ ^ 2 := by
        exact mul_nonneg (div_nonneg (hH0.epsilon_positive R hR).le zero_le_two) (sq_nonneg _)
      have hWlower : f xstar ≤ W R := by
        dsimp [W]
        linarith
      have hscaled' : δ * (∫ t in t0..R, g t) ≤ W t0 - f xstar := by
        linarith
      apply (le_div_iff₀ hδ).2
      simpa [mul_comm] using hscaled'
    exact integrableOn_Ici_of_nonneg_intervalIntegral_bounded_local hglocal hgnonneg
      ((W t0 - f xstar) / δ) hprimitive_bound
  refine ⟨x, dx, ddx, hx0, hdx0, ?_, ⟨W, rfl, hWanti⟩, hg, ?_⟩
  · intro t ht
    exact hphase_all t ht
  · intro x' dx' ddx' hx'0 hdx'0 h'
    let z' : ℝ → H × H := fun t => (x' t, dx' t)
    have hz' : ∀ t, t0 ≤ t → HasDerivAt z' (F t (z' t)) t := by
      intro t ht
      have ht' := h' t ht
      have hpair := ht'.1.prodMk ht'.2.1
      have hddx : ddx' t = -((δ * Real.sqrt (ε t)) • dx' t +
          (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f (x' t)) + ε t • x' t) :=
        eq_neg_of_add_eq_zero_left (by convert ht'.2.2 using 1 <;> abel)
      simpa [z', F, hddx] using hpair
    have hz'0 : z' t0 = (x0, v0) := by simp [z', hx'0, hdx'0]
    have hz'max : IsMaximalClassicalSolution_nonautonomous F t0 (x0, v0) (⊤ : WithTop ℝ) z' := by
      refine ⟨by simp, hz'0, ?_, ?_⟩
      · intro t ht _
        exact hz' t ht
      · intro I w hI ht0I hw hsub heq t ht
        exact ⟨ht.2, by simp⟩
    have heqz := (hzuniq (⊤ : WithTop ℝ) z' hz'max).2
    constructor
    · intro t ht
      have h := heqz t ht (by simp [hTtop])
      simpa [z', x] using congrArg Prod.fst h.symm
    · intro t ht
      have h := heqz t ht (by simp [hTtop])
      simpa [z', dx] using congrArg Prod.snd h.symm

end AttouchBalhagChbaniRiahi2022
