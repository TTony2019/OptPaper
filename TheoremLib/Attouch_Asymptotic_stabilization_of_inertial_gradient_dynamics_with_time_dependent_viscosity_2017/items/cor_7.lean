import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_4
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_7
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2

open Filter MeasureTheory
open scoped Topology

private theorem cor_7_kernel_cont {a : ℝ} {γ p Γ : ℝ → ℝ}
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

private theorem cor_7_primitive_lower {a : ℝ} {Γ G dG : ℝ → ℝ} {C : ℝ}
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

private theorem cor_7_normalized_rates {gap speed G F : ℝ → ℝ} {C : ℝ}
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

private theorem cor_7_tail_kernel_lower {Γ γ : ℝ → ℝ}
    (hpos : ∀ᶠ t in atTop, 0 < γ t)
    (hΓ : Tendsto (fun t => Γ t / (1 / γ t)) atTop (nhds 1)) :
    ∀ᶠ t in atTop, 1 / (2 * γ t) ≤ Γ t := by
  filter_upwards [hpos, hΓ.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with t ht hbound
  have hh := (lt_div_iff₀ (one_div_pos.mpr ht)).mp hbound
  calc
    1 / (2 * γ t) = 1 / 2 * (1 / γ t) := by ring
    _ ≤ Γ t := hh.le

private theorem cor_7_damping_data {t₀ : ℝ} {γ : ℝ → ℝ}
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

private theorem cor_7_integrable_of_eventual_dominance {a C : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (hg : IntegrableOn g (Set.Ici a))
    (hdom : ∀ᶠ t in atTop, 0 ≤ f t ∧ f t ≤ C * g t) : IntegrableOn f (Set.Ici a) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hdom
  let b := max a T
  have hab : a ≤ b := le_max_left _ _
  have hprefix : IntegrableOn f (Set.Icc a b) :=
    (hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have htail : IntegrableOn f (Set.Ici b) := by
    apply ((hg.mono_set (fun t ht => hab.trans ht)).const_mul C).mono'
      ((hf.mono (fun t ht => hab.trans ht)).aestronglyMeasurable measurableSet_Ici)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hd := hT t ((le_max_right a T).trans ht)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hd.1] using hd.2
  apply (hprefix.union htail).mono_set
  intro t ht
  exact if h : t ≤ b then Or.inl ⟨ht, h⟩ else Or.inr (le_of_not_ge h)

/-- Corollary 4.5 for power-law damping with exponent between −1 and 1. -/
theorem cor_7 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r θ : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ)
    (hPhi : ContDiff ℝ 1 Phi) (hconvex : ConvexOn ℝ Set.univ Phi)
    (xbar : H) (hxbar : xbar ∈ Optimization.argminSet Phi)
    (hx : IsInertialGradientTrajectory t₀ γ Phi x)
    (ht₀ : 0 < t₀) (hr : 0 < r) (hθ : -1 < θ ∧ θ < 1)
    (hγ : ∀ t ≥ t₀, γ t = r * t ^ θ)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    let gap := fun t => Phi (x t) - Phi xbar
    let speed := fun t => ‖derivWithin x (Set.Ici t₀) t‖
    IntegrableOn (fun t => t ^ (-θ) * gap t) (Set.Ici t₀) ∧
    IntegrableOn (fun t => t * speed t ^ 2) (Set.Ici t₀) ∧
    Tendsto (fun t => gap t / t ^ (θ - 1)) atTop (nhds 0) ∧
    Tendsto (fun t => speed t / t ^ ((θ - 1) / 2)) atTop (nhds 0) ∧
    ∃ z ∈ Optimization.argminSet Phi,
      (∀ f : H →L[ℝ] ℝ, Tendsto (fun t => f (x t)) atTop (nhds (f z))) ∧
      (((interior (Optimization.argminSet Phi)).Nonempty ∨ (∀ w, Phi (-w) = Phi w)) →
        Tendsto x atTop (nhds z)) := by
  dsimp only
  have hpos (t : ℝ) (ht : t₀ ≤ t) : 0 < γ t := by
    rw [hγ t ht]
    exact mul_pos hr (Real.rpow_pos_of_pos (ht₀.trans_le ht) _)
  have hderiv (t : ℝ) (ht : t₀ ≤ t) :
      HasDerivWithinAt γ (r * (θ * t ^ (θ - 1))) (Set.Ici t₀) t := by
    have hd := (Real.hasDerivAt_rpow_const (p := θ) (Or.inl (ht₀.trans_le ht).ne')).const_mul r
    exact hd.hasDerivWithinAt.congr (s := Set.Ici t₀) hγ (hγ t ht)
  have hdiff : DifferentiableOn ℝ γ (Set.Ici t₀) := fun t ht => (hderiv t ht).differentiableWithinAt
  have hratio : Tendsto (fun t => deriv γ t / γ t ^ 2) atTop (nhds 0) := by
    have htend := (tendsto_rpow_neg_atTop (show 0 < θ + 1 by linarith [hθ.1])).const_mul (θ / r)
    refine (show Tendsto (fun t : ℝ => θ / r * t ^ (-(θ + 1))) atTop (nhds 0) by simpa using htend).congr' ?_
    filter_upwards [eventually_gt_atTop t₀] with t ht
    have htp := ht₀.trans ht
    rw [((hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv, hγ t ht.le]
    have he : -(θ + 1) = (θ - 1) - (θ + θ) := by ring
    rw [he, Real.rpow_sub htp, Real.rpow_add htp]
    field_simp [hr.ne', (Real.rpow_pos_of_pos htp θ).ne']
  obtain ⟨hbound, h0exp⟩ := cor_7_damping_data hdiff hpos hratio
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
  have hΓcont := cor_7_kernel_cont hdiff.continuousOn hp h0 hΓ
  have hasymp : Tendsto (fun t => Γ t / (1 / γ t)) atTop (nhds 1) := by
    have H := prop_4 t₀ γ pExp kernel 0 (by norm_num)
      (fun t ht => ⟨hpos t ht, Real.exp_pos _⟩) hdiff (fun _ => rfl)
      (fun _ _ => rfl) (by simpa using hratio)
    refine (show Tendsto (fun t => kernel t / (1 / γ t)) atTop (nhds 1) by
      simpa only [sub_zero, one_mul] using H).congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [hkernel t ht]
  have hlower := cor_7_tail_kernel_lower ((eventually_ge_atTop t₀).mono hpos) hasymp
  have hbase := (thm_7 t₀ (1 / 4) γ p Γ x Phi hPhi hconvex xbar hxbar hx
    (by norm_num) hdiff hpos hbound hp hΓ).2.2 (by norm_num)

  let G := fun t : ℝ => t ^ (1 - θ)
  have hθ' : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hGtop : Tendsto G atTop atTop := tendsto_rpow_atTop hθ'
  have hGd : ∀ᶠ t in atTop, HasDerivAt G ((1 - θ) * t ^ (-θ)) t ∧
      (1 - θ) * t ^ (-θ) ≤ (2 * r * (1 - θ)) * Γ t := by
    filter_upwards [hlower, eventually_ge_atTop t₀] with t hlow ht
    have htp := ht₀.trans_le ht
    constructor
    · simpa only [show (1 - θ) - 1 = -θ by ring] using
        (Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl htp.ne'))
    · have hγG := (div_le_iff₀ (mul_pos (by norm_num) (hpos t ht))).mp hlow
      rw [hγ t ht] at hγG
      have hpower : t ^ (-θ) * t ^ θ = 1 := by
        rw [← Real.rpow_add htp, neg_add_cancel, Real.rpow_zero]
      have hpowLe : t ^ (-θ) ≤ 2 * r * Γ t := by
        apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos htp θ)
        rw [hpower]
        linarith
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hpowLe hθ'.le
  have hC : 0 < 2 * r * (1 - θ) := by positivity
  obtain ⟨hlb, hFtop⟩ := cor_7_primitive_lower hΓcont hC hGtop hGd
  obtain ⟨hgapF, hvelF, hconv⟩ := hbase.2.2 hFtop
  obtain ⟨hgapG, hvelG⟩ := cor_7_normalized_rates (show 0 < 2 * (2 * r * (1 - θ)) by positivity)
    hgapF hvelF (G := G) (by
      filter_upwards [hlb, eventually_ge_atTop t₀] with t hl ht
      exact ⟨Real.rpow_nonneg (ht₀.trans_le ht).le _, hl,
        sub_nonneg.mpr (hxbar (x t)), norm_nonneg _⟩)
  have hgc : ContinuousOn (fun t => Phi (x t) - Phi xbar) (Set.Ici t₀) :=
    (hPhi.continuous.comp_continuousOn hx.1.continuousOn).sub continuousOn_const
  have hvc := (hx.1.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)).norm
  refine ⟨?_, ?_, ?_, ?_, hconv⟩
  · apply cor_7_integrable_of_eventual_dominance (g := fun t => Γ t * (Phi (x t) - Phi xbar))
      (f := fun t => t ^ (-θ) * (Phi (x t) - Phi xbar)) (C := 2 * r) ?_ hbase.1 ?_
    · exact (continuousOn_id.rpow_const (fun t ht => Or.inl (ht₀.trans_le ht).ne')).mul hgc
    · filter_upwards [hlower, eventually_ge_atTop t₀] with t hlow ht
      have htp := ht₀.trans_le ht
      have hg := sub_nonneg.mpr (hxbar (x t))
      refine ⟨mul_nonneg (Real.rpow_nonneg htp.le _) hg, ?_⟩
      have hraw := (div_le_iff₀ (mul_pos (by norm_num) (hpos t ht))).mp hlow
      rw [hγ t ht] at hraw
      have hpow : t ^ (-θ) * t ^ θ = 1 := by
        rw [← Real.rpow_add htp, neg_add_cancel, Real.rpow_zero]
      have hle : t ^ (-θ) ≤ 2 * r * Γ t := by
        apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos htp θ)
        rw [hpow]
        linarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle hg
  · let C := 2 * (2 * r * (1 - θ))
    apply cor_7_integrable_of_eventual_dominance (C := C / r) ?_ hbase.2.1 ?_
    · exact continuousOn_id.mul (hvc.pow 2)
    · filter_upwards [hlb, eventually_ge_atTop t₀] with t hlow ht
      have htpos := ht₀.trans_le ht
      have hpow : t ^ θ * G t = t := by
        dsimp [G]
        rw [← Real.rpow_add htpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
      refine ⟨mul_nonneg htpos.le (sq_nonneg _), ?_⟩
      have hle := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg htpos.le θ)
      rw [hpow] at hle
      rw [hγ t ht]
      have heq : (C / r) * ((r * t ^ θ) * (∫ s in t₀..t, Γ s)) =
          t ^ θ * (C * ∫ s in t₀..t, Γ s) := by field_simp
      rw [← mul_assoc, heq]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · refine hgapG.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    dsimp [G]
    rw [show 1 - θ = -(θ - 1) by ring, Real.rpow_neg (ht₀.trans_le ht).le]
    simp only [div_eq_mul_inv]
  · refine hvelG.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    dsimp [G]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (ht₀.trans_le ht).le,
      show (1 - θ) * (1 / 2) = -((θ - 1) / 2) by ring,
      Real.rpow_neg (ht₀.trans_le ht).le]
    simp only [div_eq_mul_inv]

