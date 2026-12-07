import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.lem_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_3
namespace BurkeVariableMetric

set_option maxHeartbeats 800000

private theorem summable_steps_of_linear_convergence {E : Type*} [NormedAddCommGroup E]
    (z : ℕ → E) (zbar : E)
    (hlin : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ k0, ∀ k ≥ k0,
      ‖z (k + 1) - zbar‖ ≤ q * ‖z k - zbar‖) :
    Summable (fun k => ‖z (k + 1) - z k‖) := by
  rcases hlin with ⟨q, hq0, hq1, k0, hrate⟩
  have hdist : ∀ n : ℕ, ‖z (k0 + n) - zbar‖ ≤ ‖z k0 - zbar‖ * q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc
        ‖z (k0 + n.succ) - zbar‖ = ‖z ((k0 + n) + 1) - zbar‖ := by
          congr 2
        _ ≤ q * ‖z (k0 + n) - zbar‖ := hrate _ (by omega)
        _ ≤ q * (‖z k0 - zbar‖ * q ^ n) := by gcongr
        _ = ‖z k0 - zbar‖ * (q ^ n * q) := by ring
  have htail : Summable (fun n : ℕ => ‖z (k0 + n + 1) - z (k0 + n)‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left
        ((1 + q) * ‖z k0 - zbar‖))
    calc
      ‖z (k0 + n + 1) - z (k0 + n)‖
          ≤ ‖z (k0 + n + 1) - zbar‖ + ‖z (k0 + n) - zbar‖ := by
            rw [show z (k0 + n + 1) - z (k0 + n) =
              (z (k0 + n + 1) - zbar) - (z (k0 + n) - zbar) by abel]
            exact norm_sub_le _ _
      _ ≤ q * ‖z (k0 + n) - zbar‖ + ‖z (k0 + n) - zbar‖ := by
            gcongr
            exact hrate _ (by omega)
      _ ≤ q * (‖z k0 - zbar‖ * q ^ n) + ‖z k0 - zbar‖ * q ^ n := by
            exact add_le_add (mul_le_mul_of_nonneg_left (hdist n) hq0.le) (hdist n)
      _ = ((1 + q) * ‖z k0 - zbar‖) * q ^ n := by ring
  rw [← summable_nat_add_iff k0]
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail

private theorem summable_of_eventually_nonneg_le {f g : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hg : Summable g)
    (hfg : ∀ᶠ n in Filter.atTop, f n ≤ g n) : Summable f := by
  rcases Filter.eventually_atTop.1 hfg with ⟨N, hN⟩
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun n => hf _) (fun n => ?_)
    ((summable_nat_add_iff N).mpr hg)
  exact hN _ (Nat.le_add_left _ _)

private theorem vmppa_quadratic_remainder_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (zbar : E)
    (J : E →L[ℝ] E) (lam0 c tau : ℝ)
    (hquad : ∀ w z, ‖w‖ ≤ tau → z ∈ alg.T.inverse w →
      ‖z - zbar - J w‖ ≤ c * ‖w‖ ^ 2)
    (hlam0 : 0 < lam0) {i : ℕ} (hlam : alg.lam i = lam0)
    (hsmall : ‖alg.D i (alg.z i)‖ ≤ lam0 * tau) :
    ‖alg.z i - zbar + alg.D i (alg.z i) - J (-(lam0⁻¹) • alg.D i (alg.z i))‖ ≤
      c * (lam0⁻¹ * ‖alg.D i (alg.z i)‖) ^ 2 := by
  let d : E := alg.D i (alg.z i)
  let u : E := -(lam0⁻¹) • d
  have hu_norm : ‖u‖ = lam0⁻¹ * ‖d‖ := by
    dsimp [u]
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le)]
  have hu_small : ‖u‖ ≤ tau := by
    rw [hu_norm]
    have h := mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr hlam0.le)
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam0), one_mul] at h
    exact h
  have hmem : alg.z i + d ∈ alg.T.inverse u := by
    rw [SetValuedOperator.mem_inverse_iff]
    simpa [u, d, hlam] using alg.proximal_displacement i (alg.z i)
  have h := hquad u (alg.z i + d) hu_small hmem
  rw [hu_norm] at h
  convert h using 1 <;> dsimp [d, u] <;> abel

/-- The linear map in the quadratic growth bound agrees with the derivative
specified in the local hypotheses. -/
private theorem vmppa_quadratic_growth_for_J {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (zbar : E) (J : E →L[ℝ] E)
    (hlocal : LocalConvergenceHypotheses E alg.T alg zbar J) :
    ∃ c tau : ℝ, 0 ≤ c ∧ 0 < tau ∧ ∀ w z, ‖w‖ ≤ tau → z ∈ alg.T.inverse w →
      ‖z - zbar - J w‖ ≤ c * ‖w‖ ^ 2 := by
  obtain ⟨⟨_, _, _, hnear⟩, zq, Q, c, tau, hc, htau, hzq, hquad⟩ :=
    hlocal.inverse_quadratic_growth
  have hcent : zq = zbar := by
    have hmem : zq ∈ alg.T.inverse 0 := by rw [hzq]; exact Set.mem_singleton _
    rw [hlocal.inverse_zero] at hmem
    exact Set.mem_singleton_iff.mp hmem
  subst zq
  obtain ⟨J', hJ', hJ⟩ := hlocal.inverse_derivative
  subst J'
  obtain ⟨r, hr, hnonempty⟩ := hnear 1 zero_lt_one
  have hQ : J = Q := by
    ext x
    by_cases hx : x = 0
    · simp [hx]
    by_contra hne
    have hxnorm := norm_pos_iff.mpr hx
    have hpos : 0 < ‖J x - Q x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let eps := ‖J x - Q x‖ / (4 * ‖x‖)
    have heps : 0 < eps := div_pos hpos (by positivity)
    obtain ⟨rho, hrho, hlin⟩ := hJ eps heps
    let a := min (min r tau) (min rho (eps / (c + 1)))
    have ha : 0 < a := lt_min (lt_min hr htau) (lt_min hrho (div_pos heps (by linarith)))
    have har : a ≤ r := (min_le_left _ _).trans (min_le_left _ _)
    have hat : a ≤ tau := (min_le_left _ _).trans (min_le_right _ _)
    have harho : a ≤ rho := (min_le_right _ _).trans (min_le_left _ _)
    have hac : c * a ≤ eps := by
      have he : a ≤ eps / (c + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have hm := (le_div_iff₀ (show 0 < c + 1 by linarith)).mp he
      nlinarith only [hm, ha]
    let t := a / ‖x‖
    have ht : 0 < t := div_pos ha hxnorm
    have htx : t * ‖x‖ = a := div_mul_cancel₀ _ hxnorm.ne'
    have hnorm : ‖t • x‖ = a := by rw [norm_smul, Real.norm_of_nonneg ht.le, htx]
    obtain ⟨z, hz⟩ := (hnonempty (t • x) 0
      (by simpa [hnorm] using ha) (by simpa [hnorm] using har)).1
    have hlin' := hlin (t • x) z (by simpa [hnorm] using ha) (by simpa [hnorm] using harho) hz
    have hquad' := hquad (t • x) z (by simpa [hnorm] using hat) hz
    rw [hnorm] at hlin'
    simp only [sub_zero, hnorm] at hquad'
    have hdiff : t * ‖J x - Q x‖ ≤ 2 * eps * a := by
      calc
        _ = ‖J (t • x) - Q (t • x)‖ := by
          rw [map_smul, map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
        _ = ‖(z - zbar - Q (t • x)) - (z - zbar - J (t • x))‖ := by congr 1; abel
        _ ≤ c * a ^ 2 + eps * a :=
          (norm_sub_le _ _).trans (add_le_add hquad' hlin')
        _ ≤ 2 * eps * a := by
          have hh := mul_le_mul_of_nonneg_right hac ha.le
          nlinarith only [hh]
    have hle : ‖J x - Q x‖ ≤ 2 * eps * ‖x‖ := by
      apply (mul_le_mul_iff_right₀ ht).mp
      calc
        t * ‖J x - Q x‖ ≤ 2 * eps * a := hdiff
        _ = t * (2 * eps * ‖x‖) := by rw [← htx]; ring
    have heq : 4 * eps * ‖x‖ = ‖J x - Q x‖ := by
      dsimp [eps]
      field_simp
    nlinarith only [hle, heq, hpos]
  rw [hQ]
  refine ⟨c, tau, hc, htau, fun w z hw hz => ?_⟩
  simpa only [sub_zero] using hquad w z (by simpa using hw) hz

private theorem vmppa_secant_residual_estimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E) (zbar : E) (J G : E →L[ℝ] E) (lam0 : ℝ)
    (hT : SetValuedOperator.IsMaximalMonotone alg.T)
    (hdelta_nonneg : ∀ k, 0 ≤ alg.approximation_error k)
    (hlocal : LocalConvergenceHypotheses E alg.T alg zbar J)
    (hlam : ∃ k0, 2 * ‖J‖ < lam0 ∧ ∀ k ≥ k0, alg.lam k = lam0)
    (hG : (ContinuousLinearMap.id ℝ E + lam0⁻¹ • J).comp G = ContinuousLinearMap.id ℝ E ∧
      G.comp (ContinuousLinearMap.id ℝ E + lam0⁻¹ • J) = ContinuousLinearMap.id ℝ E) :
    ∃ L5 L6 L7 : ℝ, 0 < L5 ∧ 0 < L6 ∧ 0 < L7 ∧ ∀ᶠ k in Filter.atTop,
      ‖(alg.w k - alg.w (k + 1)) - G (alg.z (k + 1) - alg.z k)‖ / ‖alg.z (k + 1) - alg.z k‖ ≤
        L5 * ‖alg.z (k + 1) - alg.z k‖ + L6 * alg.approximation_error k + L7 * alg.approximation_error (k + 1) ∧
      Summable (fun k => ‖(alg.w k - alg.w (k + 1)) - G (alg.z (k + 1) - alg.z k)‖ / ‖alg.z (k + 1) - alg.z k‖) := by
  rcases eventual_vmppa_estimates alg zbar J hT hdelta_nonneg hlocal with
    ⟨L0, L1, L2, L3, L4, hL0, hL1, hL2, hL3, hL4, hest⟩
  rcases hlam with ⟨klam, hlam0, hlam_tail⟩
  rcases vmppa_quadratic_growth_for_J alg zbar J hlocal with ⟨c, tau, hc, htau, hquad⟩
  have hsteps : Summable (fun k => ‖alg.z (k + 1) - alg.z k‖) :=
    summable_steps_of_linear_convergence alg.z zbar hlocal.linear_convergence
  have herrors : Summable alg.approximation_error := hlocal.local_criterion.2
  have hlam0_pos : 0 < lam0 := by
    nlinarith [norm_nonneg J]
  have hL0_nonneg : 0 ≤ L0 := hL0.le
  have hL3_nonneg : 0 ≤ L3 := hL3.le
  have hL4_nonneg : 0 ≤ L4 := hL4.le
  have hstep_tendsto : Filter.Tendsto
      (fun k => ‖alg.z (k + 1) - alg.z k‖) Filter.atTop (nhds 0) :=
    hsteps.tendsto_atTop_zero
  let C : ℝ := ‖G‖ * c * (lam0⁻¹)^2 * L3^2 * (1 + L4^2)
  let L5 : ℝ := 1 + C
  let L6 : ℝ := L0
  let L7 : ℝ := L0 * L4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hL5 : 0 < L5 := by dsimp [L5]; linarith
  have hL6 : 0 < L6 := hL0
  have hL7 : 0 < L7 := mul_pos hL0 hL4
  have hscaled_tendsto : Filter.Tendsto
      (fun k => L3 * ‖alg.z (k + 1) - alg.z k‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hstep_tendsto : Filter.Tendsto
      (fun k => L3 * ‖alg.z (k + 1) - alg.z k‖) Filter.atTop (nhds (L3 * 0)))
  have hsmall_event : ∀ᶠ k in Filter.atTop,
      L3 * ‖alg.z (k + 1) - alg.z k‖ ≤ lam0 * tau :=
    hscaled_tendsto.eventually (eventually_le_nhds (mul_pos hlam0_pos htau))
  have hbound : ∀ᶠ k in Filter.atTop,
      ‖(alg.w k - alg.w (k + 1)) - G (alg.z (k + 1) - alg.z k)‖ /
          ‖alg.z (k + 1) - alg.z k‖ ≤
        L5 * ‖alg.z (k + 1) - alg.z k‖ + L6 * alg.approximation_error k +
          L7 * alg.approximation_error (k + 1) := by
    filter_upwards [hest, (Filter.tendsto_add_atTop_nat 1).eventually hest,
      hsmall_event, (Filter.tendsto_add_atTop_nat 1).eventually hsmall_event,
      Filter.eventually_ge_atTop klam] with k hk hk1 hs0 hs1 hklam
    rcases hk with ⟨hw0, hwD0, hlow0, hupp0, hd0_step, hnext,
      he0, he0_step, hsep0⟩
    rcases hk1 with ⟨hw1, hwD1, hlow1, hupp1, hd1_step, hnext1,
      he1, he1_step, hsep1⟩
    have hlamk : alg.lam k = lam0 := hlam_tail k hklam
    have hlamk1 : alg.lam (k + 1) = lam0 := hlam_tail _ (by omega)
    have hD0small : ‖alg.D k (alg.z k)‖ ≤ lam0 * tau := hd0_step.trans hs0
    have hD1small : ‖alg.D (k + 1) (alg.z (k + 1))‖ ≤ lam0 * tau :=
      hd1_step.trans hs1
    have hR0 := vmppa_quadratic_remainder_bound alg zbar J lam0 c tau hquad hlam0_pos hlamk hD0small
    have hR1 := vmppa_quadratic_remainder_bound alg zbar J lam0 c tau hquad hlam0_pos hlamk1 hD1small
    let s : E := alg.z (k + 1) - alg.z k
    let d0 : E := alg.D k (alg.z k)
    let d1 : E := alg.D (k + 1) (alg.z (k + 1))
    let R : ℕ → E := fun i => alg.z i - zbar + alg.D i (alg.z i) - J (-(lam0⁻¹) • alg.D i (alg.z i))
    have hRdiff : R (k + 1) - R k = s +
        (ContinuousLinearMap.id ℝ E + lam0⁻¹ • J) (d1 - d0) := by
      dsimp [R, s, d0, d1]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smul_apply, map_sub, map_neg, map_smul]
      module
    have hGA : ∀ x : E, G ((ContinuousLinearMap.id ℝ E + lam0⁻¹ • J) x) = x := by
      intro x
      have := DFunLike.congr_fun hG.2 x
      simpa [ContinuousLinearMap.comp_apply] using this
    have himage : G (R (k + 1) - R k) = G s - d0 + d1 := by
      rw [hRdiff, map_add, hGA]
      dsimp [d0, d1]
      abel
    have hquadbound : ‖G s - d0 + d1‖ ≤ C * ‖s‖ ^ 2 := by
      rw [← himage]
      calc
        ‖G (R (k + 1) - R k)‖ ≤ ‖G‖ * ‖R (k + 1) - R k‖ := G.le_opNorm _
        _ ≤ ‖G‖ * (‖R (k + 1)‖ + ‖R k‖) := by gcongr; exact norm_sub_le _ _
        _ ≤ C * ‖s‖ ^ 2 := by
          have hd0 : ‖d0‖ ≤ L3 * ‖s‖ := by simpa [d0, s] using hd0_step
          have hn : ‖alg.z (k + 2) - alg.z (k + 1)‖ ≤ L4 * ‖s‖ := by simpa [s] using hnext
          have hd1 : ‖d1‖ ≤ L3 * (L4 * ‖s‖) := by
            calc ‖d1‖ ≤ L3 * ‖alg.z (k + 2) - alg.z (k + 1)‖ := by simpa [d1] using hd1_step
                 _ ≤ _ := by gcongr
          have hr0 : ‖R k‖ ≤ c * (lam0⁻¹ * (L3 * ‖s‖))^2 := by
            calc ‖R k‖ ≤ c * (lam0⁻¹ * ‖d0‖)^2 := by simpa [R, d0] using hR0
                 _ ≤ _ := by gcongr
          have hr1 : ‖R (k+1)‖ ≤ c * (lam0⁻¹ * (L3 * (L4 * ‖s‖)))^2 := by
            calc ‖R (k+1)‖ ≤ c * (lam0⁻¹ * ‖d1‖)^2 := by simpa [R, d1] using hR1
                 _ ≤ _ := by gcongr
          dsimp [C]
          nlinarith [norm_nonneg G, hc, sq_nonneg (lam0⁻¹ * (L3 * ‖s‖)),
            sq_nonneg (lam0⁻¹ * (L3 * (L4 * ‖s‖)))]
    have herr0 : ‖d0 - alg.w k‖ ≤ alg.approximation_error k * L0 * ‖s‖ := by
      rw [norm_sub_rev]
      exact he0.trans he0_step
    have herr1 : ‖d1 - alg.w (k+1)‖ ≤ alg.approximation_error (k+1) * L0 * L4 * ‖s‖ := by
      have hδ1 : 0 ≤ alg.approximation_error (k + 1) := hdelta_nonneg _
      have hcoef1 : 0 ≤ alg.approximation_error (k + 1) * L0 :=
        mul_nonneg hδ1 hL0.le
      rw [norm_sub_rev]
      calc
        ‖alg.w (k+1) - d1‖ ≤ alg.approximation_error (k+1) * ‖alg.w (k+1)‖ := by
          simpa [d1] using he1
        _ ≤ alg.approximation_error (k+1) * L0 *
            ‖alg.z (k+1+1) - alg.z (k+1)‖ := he1_step
        _ = (alg.approximation_error (k+1) * L0) *
            ‖alg.z (k+2) - alg.z (k+1)‖ := by ring_nf
        _ ≤ (alg.approximation_error (k+1) * L0) * (L4 * ‖s‖) :=
          mul_le_mul_of_nonneg_left (by simpa [s] using hnext) hcoef1
        _ = alg.approximation_error (k+1) * L0 * L4 * ‖s‖ := by ring
    have hnum : ‖(alg.w k - alg.w (k+1)) - G s‖ ≤
        (L5 * ‖s‖ + L6 * alg.approximation_error k + L7 * alg.approximation_error (k+1)) * ‖s‖ := by
      rw [norm_sub_rev]
      have heq : G s - (alg.w k - alg.w (k+1)) =
          (G s - d0 + d1) + ((d0 - alg.w k) - (d1 - alg.w (k+1))) := by abel
      rw [heq]
      calc
        ‖(G s - d0 + d1) + ((d0 - alg.w k) - (d1 - alg.w (k+1)))‖ ≤
            ‖G s - d0 + d1‖ + ‖(d0 - alg.w k) - (d1 - alg.w (k+1))‖ := norm_add_le _ _
        _ ≤ ‖G s - d0 + d1‖ + ‖d0 - alg.w k‖ + ‖d1 - alg.w (k+1)‖ := by
            simpa only [add_assoc] using
              add_le_add (le_refl ‖G s - d0 + d1‖)
                (norm_sub_le (d0 - alg.w k) (d1 - alg.w (k + 1)))
        _ ≤ C * ‖s‖ ^ 2 + alg.approximation_error k * L0 * ‖s‖ +
            alg.approximation_error (k + 1) * L0 * L4 * ‖s‖ :=
            add_le_add (add_le_add hquadbound herr0) herr1
        _ ≤ _ := by
            dsimp [L5, L6, L7]
            nlinarith [sq_nonneg ‖s‖]
    change ‖(alg.w k - alg.w (k + 1)) - G s‖ / ‖s‖ ≤
      L5 * ‖s‖ + L6 * alg.approximation_error k + L7 * alg.approximation_error (k + 1)
    by_cases hsz : ‖s‖ = 0
    · simpa only [hsz, div_zero, mul_zero, zero_add] using
        add_nonneg (mul_nonneg hL6.le (hdelta_nonneg k))
          (mul_nonneg hL7.le (hdelta_nonneg (k + 1)))
    · have hszpos : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg s) (Ne.symm hsz)
      exact (div_le_iff₀ hszpos).2 hnum
  have hmajor : Summable (fun k => L5 * ‖alg.z (k + 1) - alg.z k‖ +
      L6 * alg.approximation_error k + L7 * alg.approximation_error (k + 1)) := by
    have hs1 := hsteps.mul_left L5
    have hs2 := herrors.mul_left L6
    have hs3 := ((summable_nat_add_iff 1).mpr herrors).mul_left L7
    simpa [add_assoc, add_comm, add_left_comm] using hs1.add (hs2.add hs3)
  have hsum : Summable (fun k => ‖(alg.w k - alg.w (k + 1)) -
      G (alg.z (k + 1) - alg.z k)‖ / ‖alg.z (k + 1) - alg.z k‖) := by
    apply summable_of_eventually_nonneg_le (fun k => div_nonneg (norm_nonneg _) (norm_nonneg _)) hmajor
    simpa only using hbound
  refine ⟨L5, L6, L7, hL5, hL6, hL7, ?_⟩
  filter_upwards [hbound] with k hk
  exact ⟨hk, hsum⟩

/-- The normalized secant residual satisfies the eventual bound (11) and is
summable as in (12). A zero step contributes zero to the normalized residual. -/
theorem summable_secant_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E) (zbar : E) (J : E →L[ℝ] E)
    (hdelta_nonneg : ∀ k, 0 ≤ alg.approximation_error k)
    (hlocal : LocalConvergenceHypotheses E alg.T alg zbar J) :
    ∃ (lam0 : ℝ) (G : E →L[ℝ] E),
      (∃ k0, 2 * ‖J‖ < lam0 ∧ ∀ k ≥ k0, alg.lam k = lam0) ∧
      (ContinuousLinearMap.id ℝ E + lam0⁻¹ • J).comp G = ContinuousLinearMap.id ℝ E ∧
      G.comp (ContinuousLinearMap.id ℝ E + lam0⁻¹ • J) = ContinuousLinearMap.id ℝ E ∧
      ∃ L5 L6 L7 : ℝ, 0 < L5 ∧ 0 < L6 ∧ 0 < L7 ∧
        (∀ᶠ k in Filter.atTop,
          ‖(alg.w k - alg.w (k + 1)) - G (alg.z (k + 1) - alg.z k)‖ /
            ‖alg.z (k + 1) - alg.z k‖ ≤
          L5 * ‖alg.z (k + 1) - alg.z k‖ + L6 * alg.approximation_error k +
            L7 * alg.approximation_error (k + 1)) ∧
        Summable (fun k => ‖(alg.w k - alg.w (k + 1)) - G (alg.z (k + 1) - alg.z k)‖ /
          ‖alg.z (k + 1) - alg.z k‖) := by
  obtain ⟨k0, lam0, hlam, htail⟩ := hlocal.eventually_constant_lambda
  have hlpos : 0 < lam0 := (mul_nonneg (by norm_num) (norm_nonneg _)).trans_lt hlam
  have hnorm : ‖-(lam0⁻¹ • J)‖ < 1 := by
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlpos.le), ← div_eq_inv_mul]
    exact (div_lt_one hlpos).mpr (by linarith [norm_nonneg J])
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hnorm
  let G : E →L[ℝ] E := ↑(u⁻¹)
  have hu' : (u : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + lam0⁻¹ • J := by
    simpa [sub_neg_eq_add] using hu
  have hG : (ContinuousLinearMap.id ℝ E + lam0⁻¹ • J).comp G = ContinuousLinearMap.id ℝ E ∧
      G.comp (ContinuousLinearMap.id ℝ E + lam0⁻¹ • J) = ContinuousLinearMap.id ℝ E := by
    rw [← hu']
    exact ⟨u.val_inv, u.inv_val⟩
  have hlamtail : ∃ k0, 2 * ‖J‖ < lam0 ∧ ∀ k ≥ k0, alg.lam k = lam0 :=
    ⟨k0, hlam, htail⟩
  obtain ⟨L5, L6, L7, h5, h6, h7, h⟩ :=
    vmppa_secant_residual_estimate alg zbar J G lam0 alg.maximal_monotone
      hdelta_nonneg hlocal hlamtail hG
  obtain ⟨_, _, hsum⟩ := h.exists
  exact ⟨lam0, G, hlamtail, hG.1, hG.2, L5, L6, L7, h5, h6, h7,
    h.mono (fun _ hk => hk.1), hsum⟩
end BurkeVariableMetric
