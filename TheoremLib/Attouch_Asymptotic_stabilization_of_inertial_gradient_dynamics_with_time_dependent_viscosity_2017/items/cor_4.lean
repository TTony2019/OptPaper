import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_6
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1

private theorem power_profile_integral_inv {t₀ r t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (∫ s in t₀..t, r / s) = r * (Real.log t - Real.log t₀) := by
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hzero : (0 : ℝ) ∉ Set.uIcc t₀ t := by
    intro h
    rcases Set.mem_uIcc.mp h with h | h <;> linarith
  calc
    (∫ s in t₀..t, r / s) = r * ∫ s in t₀..t, s⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      congr with s
    _ = r * Real.log (t / t₀) := by rw [integral_inv hzero]
    _ = r * (Real.log t - Real.log t₀) := by rw [Real.log_div htpos.ne' ht₀.ne']

private theorem power_profile_integral_rpow {t₀ r θ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t) (hθ : θ ≠ 1) :
    (∫ s in t₀..t, r / s ^ θ) =
      (r / (1 - θ)) * (t ^ (1 - θ) - t₀ ^ (1 - θ)) := by
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hzero : (0 : ℝ) ∉ Set.uIcc t₀ t := by
    intro h
    rcases Set.mem_uIcc.mp h with h | h <;> linarith
  have hpow : ∫ s in t₀..t, s ^ (-θ) =
      (t ^ ((-θ) + 1) - t₀ ^ ((-θ) + 1)) / ((-θ) + 1) := by
    rw [integral_rpow (Or.inr ⟨by
      intro h
      apply hθ
      linarith, hzero⟩)]
  calc
    (∫ s in t₀..t, r / s ^ θ) = ∫ s in t₀..t, r * s ^ (-θ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hspos : 0 < s := by
        rcases Set.mem_uIcc.mp hs with hs | hs <;> linarith
      change r / s ^ θ = r * s ^ (-θ)
      rw [Real.rpow_neg hspos.le]
      simp [div_eq_mul_inv]
    _ = r * ∫ s in t₀..t, s ^ (-θ) := by
      rw [intervalIntegral.integral_const_mul]
    _ = r * ((t ^ ((-θ) + 1) - t₀ ^ ((-θ) + 1)) / ((-θ) + 1)) := by rw [hpow]
    _ = (r / (1 - θ)) * (t ^ (1 - θ) - t₀ ^ (1 - θ)) := by
      have hne : 1 - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
      rw [show -θ + 1 = 1 - θ by ring]
      field_simp [hne]

private theorem deriv_tail_power_profile {t₀ r p : ℝ} {γ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hprofile : ∀ s ≥ t₀, γ s = r / s ^ p) :
    ∀ t > t₀, deriv γ t = r * (-p * t ^ (-p - 1)) := by
  intro t ht
  have htpos : 0 < t := lt_trans ht₀ ht
  have heq : γ =ᶠ[nhds t] fun s => r / s ^ p :=
    (eventually_gt_nhds ht).mono fun s hs => hprofile s hs.le
  have heq' : (fun s : ℝ => r / s ^ p) =ᶠ[nhds t] fun s => r * s ^ (-p) :=
    (eventually_gt_nhds htpos).mono fun s hs => by
      change r / s ^ p = r * s ^ (-p)
      rw [Real.rpow_neg hs.le]
      simp [div_eq_mul_inv]
  calc
    deriv γ t = deriv (fun s => r / s ^ p) t := heq.deriv_eq
    _ = deriv (fun s => r * s ^ (-p)) t := heq'.deriv_eq
    _ = r * (-p * t ^ (-p - 1)) := by
      exact ((Real.hasDerivAt_rpow_const (Or.inl htpos.ne')).const_mul r).deriv

private theorem integrableOn_deriv_tail_power_profile {t₀ r p : ℝ} {γ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hp : 0 < p) (hprofile : ∀ s ≥ t₀, γ s = r / s ^ p) :
    MeasureTheory.IntegrableOn (deriv γ) (Set.Ici t₀) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply MeasureTheory.IntegrableOn.congr_fun
  · exact (integrableOn_Ioi_rpow_of_lt (by linarith : -p - 1 < -1) ht₀).const_mul (-r * p)
  · intro t ht
    rw [deriv_tail_power_profile ht₀ hprofile t ht]
    ring
  · exact measurableSet_Ioi

private theorem integrableOn_sq_tail_power_profile {t₀ r p : ℝ} {γ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hp : (1 / 2 : ℝ) < p) (hprofile : ∀ s ≥ t₀, γ s = r / s ^ p) :
    MeasureTheory.IntegrableOn (fun t => γ t ^ 2) (Set.Ici t₀) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply MeasureTheory.IntegrableOn.congr_fun
  · exact (integrableOn_Ioi_rpow_of_lt (by linarith : -2 * p < -1) ht₀).const_mul (r ^ 2)
  · intro t ht
    change r ^ 2 * t ^ (-2 * p) = γ t ^ 2
    rw [hprofile t ht.le]
    have htpos : 0 < t := lt_trans ht₀ ht
    rw [show r / t ^ p = r * t ^ (-p) by rw [Real.rpow_neg htpos.le]; simp [div_eq_mul_inv]]
    rw [mul_pow]
    rw [← Real.rpow_natCast (t ^ (-p)) 2]
    rw [← Real.rpow_mul htpos.le]
    ring_nf
  · exact measurableSet_Ioi

private theorem tendsto_deriv_div_tail_power_profile {t₀ r p : ℝ} {γ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hr : 0 < r) (hp : 0 < p)
    (hprofile : ∀ s ≥ t₀, γ s = r / s ^ p) :
    Filter.Tendsto (fun t => deriv γ t / γ t) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun t : ℝ => (-p) * t⁻¹) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => -p) Filter.atTop (nhds (-p))).mul tendsto_inv_atTop_zero)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop t₀] with t ht
  symm
  rw [deriv_tail_power_profile ht₀ hprofile t ht, hprofile t ht.le]
  have htpos : 0 < t := lt_trans ht₀ ht
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hpow : t ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos htpos _)
  field_simp
  rw [← Real.rpow_add htpos]
  rw [show -p - 1 + p = -1 by ring, Real.rpow_neg htpos.le]
  simp [Real.rpow_one, htpos.ne']

private theorem differentiableOn_tail_power_profile {t₀ r p : ℝ} {γ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hprofile : ∀ t ≥ t₀, γ t = r / t ^ p) :
    DifferentiableOn ℝ γ (Set.Ici t₀) := by
  intro t ht
  have hpos : 0 < t := ht₀.trans_le ht
  have hmodel : DifferentiableAt ℝ (fun s : ℝ => r / s ^ p) t :=
    (differentiableAt_const (c := r)).div (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).differentiableAt
      (Real.rpow_pos_of_pos hpos p).ne'
  exact hmodel.differentiableWithinAt.congr (fun s hs => hprofile s hs) (hprofile t ht)

/-- Corollary 3.13 specializes Theorem 3.12 to power-law damping. -/
theorem cor_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r θ : ℝ) (γ : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ) (xbar : H)
    (ht₀ : 0 < t₀) (hPhi : ContDiff ℝ 1 Phi) (hconvex : ConvexOn ℝ Set.univ Phi)
    (htraj : ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
      ∀ t ∈ Set.Ici t₀,
        let v := derivWithin x (Set.Ici t₀)
        derivWithin v (Set.Ici t₀) t + γ t • v t + gradient Phi (x t) = 0)
    (hstrong : ∃ η > 0, ∀ z : H, Phi z ≥ Phi xbar + η / 2 * ‖z - xbar‖ ^ 2) :
    let W := fun t => (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + Phi (x t) - Phi xbar
    ((∀ t ≥ t₀, γ t = r / t) → r > 0 →
      ∃ l ≥ 0, Filter.Tendsto (fun t => t ^ (2 * r / 3) * W t) Filter.atTop (nhds l)) ∧
    ((∀ t ≥ t₀, γ t = r / t ^ θ) → r > 0 → 1 / 2 < θ → θ < 1 →
      ∃ l ≥ 0, Filter.Tendsto (fun t => Real.exp (2 * r / (3 * (1 - θ)) * t ^ (1 - θ)) * W t) Filter.atTop (nhds l)) ∧
    ((∀ t ≥ t₀, γ t = r / t ^ θ) → r > 0 → 0 < θ → θ < 1 →
      ∀ m, 0 < m → m < 2 / 3 → ∃ t₁ ≥ t₀, ∃ C ≥ 0, ∀ t ≥ t₁,
        W t ≤ C * Real.exp (-m * r / (1 - θ) * t ^ (1 - θ))) := by
  intro W
  have gamma_nonneg : ∀ {p : ℝ}, 0 < r → 0 < p → (∀ t ≥ t₀, γ t = r / t ^ p) →
      ∀ t ≥ t₀, 0 ≤ γ t := by
    intro p hr hp hpof t ht
    rw [hpof t ht]
    exact div_nonneg hr.le (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ ht) _).le
  have gamma_to_zero : ∀ {p : ℝ}, 0 < p → (∀ t ≥ t₀, γ t = r / t ^ p) →
      Filter.Tendsto γ Filter.atTop (nhds 0) := by
    intro p hp hpof
    have hlim : Filter.Tendsto (fun t : ℝ => r * t ^ (-p)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => r) Filter.atTop (nhds r)).mul
        (tendsto_rpow_neg_atTop hp))
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    change r * t ^ (-p) = γ t
    rw [hpof t ht, Real.rpow_neg (lt_of_lt_of_le ht₀ ht).le]
    simp [div_eq_mul_inv]
  constructor
  · intro hprofile hr
    have hprofile1 : ∀ t ≥ t₀, γ t = r / t ^ (1 : ℝ) := by
      intro t ht
      simpa using hprofile t ht
    have hnonneg := gamma_nonneg (p := (1 : ℝ)) hr (by norm_num) hprofile1
    have hzero := gamma_to_zero (p := (1 : ℝ)) (by norm_num) hprofile1
    obtain ⟨L, hL, hLlim, _⟩ :=
      (thm_6 t₀ γ x Phi xbar hnonneg
        (differentiableOn_tail_power_profile ht₀ hprofile1) hzero hPhi hconvex htraj hstrong).2
        (integrableOn_deriv_tail_power_profile ht₀ (by norm_num) hprofile1)
        (integrableOn_sq_tail_power_profile ht₀ (by norm_num) hprofile1)
    let a : ℝ := 2 * r / 3
    refine ⟨Real.exp (a * Real.log t₀) * L,
      mul_nonneg (Real.exp_pos _).le hL, ?_⟩
    have hscaled : Filter.Tendsto
        (fun t => Real.exp (a * Real.log t₀) *
          (Real.exp ((2 / 3 : ℝ) * ∫ s in t₀..t, γ s) * W t)) Filter.atTop
        (nhds (Real.exp (a * Real.log t₀) * L)) := tendsto_const_nhds.mul hLlim
    change Filter.Tendsto (fun t => t ^ (2 * r / 3) * W t) Filter.atTop
      (nhds (Real.exp (a * Real.log t₀) * L))
    refine hscaled.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    have hint : (∫ s in t₀..t, γ s) = (∫ s in t₀..t, r / s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hprofile s (by
        rcases Set.mem_uIcc.mp hs with hs | hs
        · exact hs.1
        · linarith)
    rw [hint, power_profile_integral_inv ht₀ ht]
    have htpos : 0 < t := lt_of_lt_of_le ht₀ ht
    change Real.exp (a * Real.log t₀) *
        (Real.exp ((2 / 3 : ℝ) * (r * (Real.log t - Real.log t₀))) * W t) =
      t ^ (2 * r / 3) * W t
    have ha : (2 / 3 : ℝ) * (r * (Real.log t - Real.log t₀)) =
        a * Real.log t - a * Real.log t₀ := by dsimp [a]; ring
    rw [ha, Real.exp_sub]
    field_simp [Real.exp_ne_zero]
    have hpow : t ^ (2 * r / 3) = Real.exp (a * Real.log t) := by
      rw [Real.rpow_def_of_pos htpos]
      congr 1
      dsimp [a]
      ring
    rw [hpow]
    ring
  constructor
  · intro hprofile hr hhalf htheta
    have hnonneg := gamma_nonneg (p := θ) hr (by linarith) hprofile
    have hzero := gamma_to_zero (p := θ) (by linarith) hprofile
    obtain ⟨L, hL, hLlim, _⟩ :=
      (thm_6 t₀ γ x Phi xbar hnonneg
        (differentiableOn_tail_power_profile ht₀ hprofile) hzero hPhi hconvex htraj hstrong).2
        (integrableOn_deriv_tail_power_profile ht₀ (by linarith) hprofile)
        (integrableOn_sq_tail_power_profile ht₀ hhalf hprofile)
    let a : ℝ := 2 * r / (3 * (1 - θ))
    refine ⟨Real.exp (a * t₀ ^ (1 - θ)) * L,
      mul_nonneg (Real.exp_pos _).le hL, ?_⟩
    have hscaled : Filter.Tendsto
        (fun t => Real.exp (a * t₀ ^ (1 - θ)) *
          (Real.exp ((2 / 3 : ℝ) * ∫ s in t₀..t, γ s) * W t)) Filter.atTop
        (nhds (Real.exp (a * t₀ ^ (1 - θ)) * L)) :=
      tendsto_const_nhds.mul hLlim
    change Filter.Tendsto
      (fun t => Real.exp (2 * r / (3 * (1 - θ)) * t ^ (1 - θ)) * W t)
      Filter.atTop (nhds (Real.exp (a * t₀ ^ (1 - θ)) * L))
    refine hscaled.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    have hint : (∫ s in t₀..t, γ s) = (∫ s in t₀..t, r / s ^ θ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hprofile s (by
        rcases Set.mem_uIcc.mp hs with hs | hs
        · exact hs.1
        · linarith)
    rw [hint, power_profile_integral_rpow ht₀ ht (by linarith)]
    change Real.exp (a * t₀ ^ (1 - θ)) *
        (Real.exp ((2 / 3 : ℝ) * ((r / (1 - θ)) *
          (t ^ (1 - θ) - t₀ ^ (1 - θ)))) * W t) =
      Real.exp (2 * r / (3 * (1 - θ)) * t ^ (1 - θ)) * W t
    have ha : (2 / 3 : ℝ) * ((r / (1 - θ)) *
          (t ^ (1 - θ) - t₀ ^ (1 - θ))) =
        a * t ^ (1 - θ) - a * t₀ ^ (1 - θ) := by dsimp [a]; field_simp
    rw [ha, Real.exp_sub]
    field_simp [Real.exp_ne_zero]
    have heq : 2 * r / (3 * (1 - θ)) * t ^ (1 - θ) =
        a * t ^ (1 - θ) := by
      dsimp [a]
    rw [heq]
    have hne : 1 - θ ≠ 0 := by linarith
    have hexp : a * t ^ (1 - θ) =
        t ^ (1 - θ) * 2 * r / ((1 - θ) * 3) := by
      dsimp [a]
      field_simp [hne]
    rw [hexp]
    ring
  · intro hprofile hr htheta0 htheta1 m hm0 hm
    have hnonneg := gamma_nonneg (p := θ) hr htheta0 hprofile
    have hzero := gamma_to_zero (p := θ) htheta0 hprofile
    have hratio := tendsto_deriv_div_tail_power_profile ht₀ hr htheta0 hprofile
    have hratio' : ∀ ε > 0, ∀ᶠ t in Filter.atTop, |deriv γ t| ≤ ε * γ t := by
      intro ε hε
      have hb₁ : ∀ᶠ t in Filter.atTop, -ε < deriv γ t / γ t :=
        (tendsto_order.1 hratio).1 (-ε) (by linarith)
      have hb₂ : ∀ᶠ t in Filter.atTop, deriv γ t / γ t < ε :=
        (tendsto_order.1 hratio).2 ε hε
      filter_upwards [hb₁, hb₂, Filter.eventually_ge_atTop t₀] with t hb₁' hb₂' ht
      have hγt : 0 < γ t := by
        rw [hprofile t ht]
        exact div_pos hr (Real.rpow_pos_of_pos (lt_of_lt_of_le ht₀ ht) θ)
      have habs : |deriv γ t / γ t| < ε := abs_lt.mpr ⟨hb₁', hb₂'⟩
      rw [abs_div, abs_of_pos hγt] at habs
      exact le_of_lt ((div_lt_iff₀ hγt).1 habs)
    obtain ⟨t₁, ht₁, C, hC, hbound⟩ :=
      ((thm_6 t₀ γ x Phi xbar hnonneg
        (differentiableOn_tail_power_profile ht₀ hprofile) hzero hPhi hconvex htraj hstrong).1 hratio')
        m hm0 hm
    let b : ℝ := m * r / (1 - θ)
    refine ⟨t₁, ht₁, C * Real.exp (b * t₀ ^ (1 - θ)),
      mul_nonneg hC (Real.exp_pos _).le, ?_⟩
    intro t ht
    have ht₀t : t₀ ≤ t := le_trans ht₁ ht
    have hb := (hbound t ht).1
    have hint : (∫ s in t₀..t, γ s) = (∫ s in t₀..t, r / s ^ θ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hprofile s (by
        rcases Set.mem_uIcc.mp hs with hs | hs
        · exact hs.1
        · linarith)
    rw [hint, power_profile_integral_rpow ht₀ ht₀t (by linarith)] at hb
    calc
      W t ≤ C * Real.exp (-m * ((r / (1 - θ)) *
          (t ^ (1 - θ) - t₀ ^ (1 - θ)))) := hb
      _ = (C * Real.exp (b * t₀ ^ (1 - θ))) *
          Real.exp (-m * r / (1 - θ) * t ^ (1 - θ)) := by
        have he : -m * (r / (1 - θ) *
            (t ^ (1 - θ) - t₀ ^ (1 - θ))) =
            b * t₀ ^ (1 - θ) + (-m * r / (1 - θ) * t ^ (1 - θ)) := by
          dsimp [b]
          field_simp
          ring
        rw [he, Real.exp_add]
        ring
