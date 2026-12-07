import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_4
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_7
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2

open Filter MeasureTheory
open scoped Topology

private theorem cor_6_kernel_cont {a : ℝ} {γ p Γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Set.Ici a))
    (hp : ∀ t ≥ a, p t = Real.exp (∫ s in a..t, γ s))
    (h₀ : IntegrableOn (fun s => (p s)⁻¹) (Set.Ici a))
    (hΓ : ∀ t ≥ a, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ContinuousOn Γ (Set.Ici a) := by
  let f : ℝ → ℝ := fun t => (p t)⁻¹
  have hlocal (g : ℝ → ℝ) (hg : ∀ b > a, IntervalIntegrable g volume a b) :
      ContinuousOn (fun t => ∫ s in a..t, g s) (Set.Ici a) := by
    intro t ht
    let b := t + 1
    have hab : a < b := by dsimp [b]; exact lt_of_le_of_lt ht (by linarith)
    have hh := intervalIntegral.continuousOn_primitive_interval' (hg b hab) (Set.left_mem_uIcc : a ∈ Set.uIcc a b)
    rw [Set.uIcc_of_le hab.le] at hh
    apply (hh t ⟨ht, by dsimp [b]; linarith⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (show t < b by dsimp [b]; linarith))] with z hz₁ hz₂
    exact ⟨hz₁, hz₂.le⟩
  have hg := hlocal γ (fun b hb =>
    (hγ.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hb.le)
  have hpcont := (Real.continuous_exp.comp_continuousOn hg).congr hp
  have hf := hlocal f (fun b hb => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    exact h₀.mono_set (fun t ht => ht.1.le))
  have htail (t : ℝ) (ht : a ≤ t) :
      (∫ s, if t ≤ s then f s else 0) = (∫ s in Set.Ioi a, f s) - ∫ s in a..t, f s := by
    change (∫ s, (Set.Ici t).indicator f s) = _
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have h := intervalIntegral.integral_Ioi_sub_Ioi (h₀.mono_set Set.Ioi_subset_Ici_self) ht
    linarith
  have hcont : ContinuousOn (fun t => p t * ((∫ s in Set.Ioi a, f s) - ∫ s in a..t, f s)) (Set.Ici a) :=
    hpcont.mul (continuousOn_const.sub hf)
  exact hcont.congr (fun t ht => by rw [← htail t ht]; exact hΓ t ht)

private theorem cor_6_primitive_lower {a : ℝ} {Γ G dG : ℝ → ℝ} {C : ℝ}
    (hΓ : ContinuousOn Γ (Set.Ici a)) (hC : 0 < C)
    (hG : Tendsto G atTop atTop)
    (hderiv : ∀ᶠ t in atTop, HasDerivAt G (dG t) t ∧ dG t ≤ C * Γ t) :
    (∀ᶠ t in atTop, G t ≤ (2 * C) * (∫ s in a..t, Γ s)) ∧
      Tendsto (fun t => ∫ s in a..t, Γ s) atTop atTop := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp hderiv
  let T := max b (a + 1)
  have haT : a < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hTd (t : ℝ) (ht : T ≤ t) := hb t ((le_max_left b (a + 1)).trans ht)
  let K := G T - C * ∫ s in a..T, Γ s
  have hbound (t : ℝ) (ht : T ≤ t) : G t ≤ C * (∫ s in a..t, Γ s) + K := by
    let F := fun t => ∫ s in a..t, Γ s
    have hp (z : ℝ) (hz : T ≤ z) : HasDerivAt F (Γ z) z := by
      have hz' := haT.trans_le hz
      exact intervalIntegral.integral_hasDerivAt_right
        ((hΓ.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hz'.le)
        ⟨Set.Ici a, Ici_mem_nhds hz', hΓ.aestronglyMeasurable measurableSet_Ici⟩
        (hΓ.continuousAt (Ici_mem_nhds hz'))
    have hdiff (z : ℝ) (hz : T ≤ z) :
        HasDerivAt (fun s => C * F s - G s) (C * Γ z - dG z) z :=
      ((hp z hz).const_mul C).sub (hTd z hz).1
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun z hz => (hdiff z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hdiff z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => sub_nonneg.mpr (hTd z (interior_subset hz)).2)
    have hh := hmono (Set.mem_Ici.mpr (le_refl T)) (Set.mem_Ici.mpr ht) ht
    change C * F T - G T ≤ C * F t - G t at hh
    change G t ≤ C * F t + (G T - C * F T)
    linarith
  have h : ∀ᶠ t in atTop, G t ≤ (2 * C) * (∫ s in a..t, Γ s) := by
    filter_upwards [eventually_ge_atTop T, hG.eventually (eventually_ge_atTop (2 * K))] with t ht hlarge
    have hh := hbound t ht
    linarith
  refine ⟨h, tendsto_atTop.mpr ?_⟩
  intro M
  filter_upwards [h, hG.eventually (eventually_ge_atTop ((2 * C) * M))] with t ht hMt
  exact le_of_mul_le_mul_left (hMt.trans ht) (by positivity)

private theorem cor_6_normalized_rates {gap speed G F : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C)
    (hgap : Tendsto (fun t => gap t * F t) atTop (nhds 0))
    (hvel : Tendsto (fun t => speed t * Real.sqrt (F t)) atTop (nhds 0))
    (hb : ∀ᶠ t in atTop, 0 ≤ G t ∧ G t ≤ C * F t ∧ 0 ≤ gap t ∧ 0 ≤ speed t) :
    Tendsto (fun t => gap t * G t) atTop (nhds 0) ∧
      Tendsto (fun t => speed t * Real.sqrt (G t)) atTop (nhds 0) := by
  constructor
  · apply squeeze_zero' (g := fun t => C * (gap t * F t))
    · exact hb.mono (fun t ht => mul_nonneg ht.2.2.1 ht.1)
    · filter_upwards [hb] with t ht
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left ht.2.1 ht.2.2.1
    · simpa using hgap.const_mul C
  · apply squeeze_zero' (g := fun t => Real.sqrt C * (speed t * Real.sqrt (F t)))
    · exact hb.mono (fun t ht => mul_nonneg ht.2.2.2 (Real.sqrt_nonneg _))
    · filter_upwards [hb] with t ht
      have hs := Real.sqrt_le_sqrt ht.2.1
      rw [Real.sqrt_mul hC.le] at hs
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hs ht.2.2.2
    · simpa using hvel.const_mul (Real.sqrt C)

private theorem cor_6_tail_kernel_lower {Γ γ : ℝ → ℝ}
    (hpos : ∀ᶠ t in atTop, 0 < γ t)
    (hΓ : Tendsto (fun t => Γ t / (1 / γ t)) atTop (nhds 1)) :
    ∀ᶠ t in atTop, 1 / (2 * γ t) ≤ Γ t := by
  filter_upwards [hpos, hΓ.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with t ht hbound
  have hh := (lt_div_iff₀ (one_div_pos.mpr ht)).mp hbound
  calc
    1 / (2 * γ t) = 1 / 2 * (1 / γ t) := by ring
    _ ≤ Γ t := hh.le

private theorem cor_6_damping_data {t₀ : ℝ} {γ : ℝ → ℝ}
    (hγ : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < γ t)
    (hratio : Tendsto (fun t => deriv γ t / γ t ^ 2) atTop (nhds 0)) :
    (∃ t₁ ≥ t₀, ∀ t ≥ t₁, -(1 / 4 : ℝ) ≤ derivWithin γ (Set.Ici t₀) t / γ t ^ 2) ∧
    IntegrableOn (fun t => (Real.exp (∫ s in t₀..t, γ s))⁻¹) (Set.Ici t₀) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (hratio.eventually (eventually_gt_nhds (by norm_num : -(1 / 4 : ℝ) < 0)))
  let a := max b (t₀ + 1)
  have ha : t₀ < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hbd (t : ℝ) (ht : a ≤ t) : -(1 / 4 : ℝ) ≤ deriv γ t / γ t ^ 2 :=
    (hb t ((le_max_left b (t₀ + 1)).trans ht)).le
  refine ⟨⟨a, ha.le, fun t ht => ?_⟩, ?_⟩
  · simpa only [derivWithin_of_mem_nhds (Ici_mem_nhds (ha.trans_le ht))] using hbd t ht
  let p := fun t => Real.exp (∫ s in t₀..t, γ s)
  let Γ := fun t => p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0
  exact (prop_3 t₀ a (1 / 4) γ Γ p (by norm_num) ha.le
    (fun t ht => ⟨hpos t ht, Real.exp_pos _⟩) hγ (fun _ => rfl) (fun _ _ => rfl) hbd).2.2.2.2.2.1

/-- Corollary 4.4 for logarithmically rescaled inverse-time damping. -/
theorem cor_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ θ : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ)
    (hPhi : ContDiff ℝ 1 Phi) (hconvex : ConvexOn ℝ Set.univ Phi)
    (xbar : H) (hxbar : xbar ∈ Optimization.argminSet Phi)
    (hx : IsInertialGradientTrajectory t₀ γ Phi x)
    (ht₀ : 1 < t₀) (hθ : 0 < θ) (hγ : ∀ t ≥ t₀, γ t = (Real.log t) ^ θ / t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    let gap := fun t => Phi (x t) - Phi xbar
    let speed := fun t => ‖derivWithin x (Set.Ici t₀) t‖
    Tendsto (fun t => gap t * t ^ 2 / (Real.log t) ^ θ) atTop (nhds 0) ∧
    Tendsto (fun t => speed t * t / (Real.log t) ^ (θ / 2)) atTop (nhds 0) ∧
    Tendsto gap atTop (nhds 0) ∧ Tendsto speed atTop (nhds 0) ∧
    ∃ z ∈ Optimization.argminSet Phi,
      ∀ f : H →L[ℝ] ℝ, Tendsto (fun t => f (x t)) atTop (nhds (f z)) := by
  dsimp only
  let B := fun t : ℝ => (Real.log t) ^ θ
  let G := fun t : ℝ => t ^ 2 / B t
  have htime (t : ℝ) (ht : t₀ ≤ t) : 0 < t := zero_lt_one.trans (ht₀.trans_le ht)
  have hlog (t : ℝ) (ht : t₀ ≤ t) : 0 < Real.log t := Real.log_pos (ht₀.trans_le ht)
  have hB (t : ℝ) (ht : t₀ ≤ t) : 0 < B t := Real.rpow_pos_of_pos (hlog t ht) _
  have hBderiv (t : ℝ) (ht : t₀ ≤ t) :
      HasDerivAt B ((θ / Real.log t) * B t / t) t := by
    have hd := (Real.hasDerivAt_rpow_const (p := θ) (Or.inl (hlog t ht).ne')).scomp t
      (Real.hasDerivAt_log (htime t ht).ne')
    convert hd using 1
    dsimp [B]
    rw [Real.rpow_sub (hlog t ht), Real.rpow_one]
    ring
  have hpos (t : ℝ) (ht : t₀ ≤ t) : 0 < γ t := by
    rw [hγ t ht]
    exact div_pos (hB t ht) (htime t ht)
  have hderiv (t : ℝ) (ht : t₀ ≤ t) :
      HasDerivWithinAt γ (B t * (θ / Real.log t - 1) / t ^ 2) (Set.Ici t₀) t := by
    have hd := (hBderiv t ht).div (hasDerivAt_id t) (htime t ht).ne'
    have hwithin := hd.hasDerivWithinAt.congr (s := Set.Ici t₀) hγ (hγ t ht)
    convert hwithin using 1
    dsimp
    field_simp [(htime t ht).ne']
  have hdiff : DifferentiableOn ℝ γ (Set.Ici t₀) := fun t ht => (hderiv t ht).differentiableWithinAt
  have hBtop : Tendsto B atTop atTop := (tendsto_rpow_atTop hθ).comp Real.tendsto_log_atTop
  have hratio : Tendsto (fun t => deriv γ t / γ t ^ 2) atTop (nhds 0) := by
    have hquot : Tendsto (fun t => θ / Real.log t - 1) atTop (nhds (-1 : ℝ)) := by
      simpa using (Real.tendsto_log_atTop.const_div_atTop θ).sub
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1))
    refine (hquot.div_atTop hBtop).congr' ?_
    filter_upwards [eventually_gt_atTop t₀] with t ht
    rw [((hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv, hγ t ht.le]
    change (θ / Real.log t - 1) / B t =
      (B t * (θ / Real.log t - 1) / t ^ 2) / (B t / t) ^ 2
    field_simp [(htime t ht.le).ne', (hB t ht.le).ne']
  obtain ⟨hbound, h0exp⟩ := cor_6_damping_data hdiff hpos hratio
  let pExp := fun t => Real.exp (∫ s in t₀..t, γ s)
  let kernel := fun t => pExp t * ∫ s, if t ≤ s then (pExp s)⁻¹ else 0
  have hkernel (t : ℝ) (ht : t₀ ≤ t) : Γ t = kernel t := by
    rw [hΓ t ht, hp t ht]
    congr 1
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : t ≤ s
    · simp [hs, hp s (ht.trans hs), pExp]
    · simp [hs]
  have h0 : IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀) :=
    h0exp.congr_fun (fun t ht => congrArg Inv.inv (hp t ht).symm) measurableSet_Ici
  have hΓcont := cor_6_kernel_cont hdiff.continuousOn hp h0 hΓ
  have hasymp : Tendsto (fun t => Γ t / (1 / γ t)) atTop (nhds 1) := by
    have H := prop_4 t₀ γ pExp kernel 0 (by norm_num)
      (fun t ht => ⟨hpos t ht, Real.exp_pos _⟩) hdiff (fun _ => rfl)
      (fun _ _ => rfl) (by simpa using hratio)
    refine (show Tendsto (fun t => kernel t / (1 / γ t)) atTop (nhds 1) by
      simpa only [sub_zero, one_mul] using H).congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [hkernel t ht]
  have hlower := cor_6_tail_kernel_lower ((eventually_ge_atTop t₀).mono hpos) hasymp
  have hbase := (thm_7 t₀ (1 / 4) γ p Γ x Phi hPhi hconvex xbar hxbar hx
    (by norm_num) hdiff hpos hbound hp hΓ).2.2 (by norm_num)

  have hGtop : Tendsto G atTop atTop := by
    have hsmall := (isLittleO_log_rpow_rpow_atTop θ (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have he := hsmall.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [he, eventually_ge_atTop t₀] with t he ht
    have he' : B t / t < 1 := by simpa [B, Real.rpow_one] using he
    change t ≤ t ^ 2 / B t
    apply (le_div_iff₀ (hB t ht)).2
    have hb := (div_lt_iff₀ (htime t ht)).mp he'
    nlinarith [mul_le_mul_of_nonneg_left hb.le (htime t ht).le]
  have hGd : ∀ᶠ t in atTop, HasDerivAt G ((2 - θ / Real.log t) * (t / B t)) t ∧
      (2 - θ / Real.log t) * (t / B t) ≤ 4 * Γ t := by
    filter_upwards [hlower, eventually_ge_atTop t₀] with t hl ht
    constructor
    · have hd := ((hasDerivAt_id t).pow 2).div (hBderiv t ht) (hB t ht).ne'
      convert hd using 1
      simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat]
      field_simp [(htime t ht).ne', (hB t ht).ne']
      <;> ring
    · rw [hγ t ht] at hl
      change 1 / (2 * (B t / t)) ≤ Γ t at hl
      have heq : 1 / (2 * (B t / t)) = (t / B t) / 2 := by
        field_simp [(htime t ht).ne', (hB t ht).ne']
      rw [heq] at hl
      have hn := div_nonneg hθ.le (hlog t ht).le
      calc
        _ ≤ 2 * (t / B t) := mul_le_mul_of_nonneg_right (by linarith)
          (div_nonneg (htime t ht).le (hB t ht).le)
        _ ≤ 4 * Γ t := by linarith
  obtain ⟨hlb, hFtop⟩ := cor_6_primitive_lower hΓcont (by norm_num : (0 : ℝ) < 4) hGtop hGd
  obtain ⟨hgapF, hvelF, z, hz, hweak, _⟩ := hbase.2.2 hFtop
  obtain ⟨hgapG, hvelG⟩ := cor_6_normalized_rates (by norm_num : 0 < 2 * (4 : ℝ))
    hgapF hvelF (G := G) (by
      filter_upwards [hlb, eventually_ge_atTop t₀] with t hl ht
      exact ⟨div_nonneg (sq_nonneg t) (hB t ht).le, hl,
        sub_nonneg.mpr (hxbar (x t)), norm_nonneg _⟩)
  have hvelEq : ∀ᶠ t in atTop, Real.sqrt (G t) = t / (Real.log t) ^ (θ / 2) := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    dsimp [G, B]
    rw [Real.sqrt_div (sq_nonneg t), Real.sqrt_sq (htime t ht).le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (hlog t ht).le, mul_one_div]
  refine ⟨?_, ?_, ?_, ?_, z, hz, hweak⟩
  · simpa only [G, B, mul_div_assoc] using hgapG
  · refine hvelG.congr' ?_
    filter_upwards [hvelEq] with t ht
    rw [ht, mul_div_assoc]
  · apply squeeze_zero'
    · exact Eventually.of_forall fun t => sub_nonneg.mpr (hxbar (x t))
    · filter_upwards [hGtop.eventually (eventually_ge_atTop 1)] with t ht
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (hxbar (x t)))
    · exact hgapG
  · apply squeeze_zero'
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [hGtop.eventually (eventually_ge_atTop 1)] with t ht
      have hs : 1 ≤ Real.sqrt (G t) := by simpa using Real.sqrt_le_sqrt ht
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    · exact hvelG

