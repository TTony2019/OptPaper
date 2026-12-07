import Mathlib
import Foundation.Hilbert.WeakConvergence
import Foundation.Convex.WeakClosed
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.thm_3
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.prop_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_lem_2
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_2

namespace AttouchChbaniRiahi2019

open Filter

/-! Local integrating-factor facts.  The corresponding facts in the proof of
Theorem 4.1 are private to that item, whereas the forced argument below needs
them with only half-line continuity. -/
private theorem gamma_pos_local (t0 : ℝ) (γ : ℝ → ℝ) (hH0 : H0 t0 γ)
    {t : ℝ} (ht : t0 ≤ t) : 0 < Gamma t0 γ t := by
  have hp : 0 < p t0 γ t := Real.exp_pos _
  have htail : 0 < ∫ s in Set.Ici t, (p t0 γ s)⁻¹ := by
    apply (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun s =>
        (inv_pos.mpr (show 0 < p t0 γ s from Real.exp_pos _)).le)
      (hH0.mono_set (by intro s hs; exact ht.trans hs))).2
    have hsupp : Function.support (fun s => (p t0 γ s)⁻¹) = Set.univ := by
      ext s
      simp [Function.mem_support, ne_eq, p]
    rw [hsupp]
    simp
  exact mul_pos hp htail

private theorem gamma_hasDerivWithinAt_local (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) {t : ℝ} (ht : t0 ≤ t) :
    HasDerivWithinAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) (Set.Ici t0) t := by
  have hp_ne : ∀ u, t0 ≤ u → p t0 γ u ≠ 0 := by
    intro u hu
    simp [p]
  have hp_deriv : ∀ u, t0 ≤ u →
      HasDerivWithinAt (p t0 γ) (γ u * p t0 γ u) (Set.Ici t0) u := by
    intro u hu
    have hInt : IntervalIntegrable γ MeasureTheory.volume t0 u :=
      (hγ.mono (by
        intro s hs
        have hs' : s ∈ Set.Icc t0 u := by simpa [Set.uIcc_of_le hu] using hs
        exact hs'.1)).intervalIntegrable
    have hprim : HasDerivWithinAt (fun w => ∫ s in t0..w, γ s) (γ u)
        (Set.Ici t0) u := by
      rcases hu.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right hInt
          (s := Set.Ici t0) (t := Set.Ioi t0)
        · exact ⟨Set.Ioi t0, self_mem_nhdsWithin,
            (hγ.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hγ.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
      · exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨Set.Ici t0, Ici_mem_nhds hlt, hγ.aestronglyMeasurable measurableSet_Ici⟩
          (hγ.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
    have hexp := (Real.hasDerivAt_exp (∫ s in t0..u, γ s)).comp_hasDerivWithinAt u hprim
    have hpexp : HasDerivWithinAt (fun w => Real.exp (∫ s in t0..w, γ s))
        (Real.exp (∫ s in t0..u, γ s) * γ u) (Set.Ici t0) u := by
      simpa only [Function.comp_apply] using hexp
    convert hpexp using 1
    all_goals simp [p]
    all_goals ring
  have hp_cont : ContinuousOn (p t0 γ) (Set.Ici t0) := fun u hu =>
    (hp_deriv u hu).continuousWithinAt
  let f : ℝ → ℝ := fun s => (p t0 γ s)⁻¹
  let T : ℝ → ℝ := fun u => ∫ s, if u ≤ s then f s else 0
  let F : ℝ → ℝ := fun u => ∫ s in Set.Ioi u, f s
  have hf_cont : ContinuousOn f (Set.Ici t0) := fun u hu =>
    (hp_cont u hu).inv₀ (hp_ne u hu)
  have hTF : ∀ u, T u = F u := by
    intro u
    change (∫ s, if u ≤ s then f s else 0) = ∫ s in Set.Ioi u, f s
    rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
      funext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hlocal : T =ᶠ[nhdsWithin t (Set.Ici t0)] fun u => F t - ∫ s in t..u, f s := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hTF u]
    have hft : MeasureTheory.IntegrableOn f (Set.Ioi t) :=
      hH0.mono_set (by intro x hx; exact le_trans ht (le_of_lt hx))
    have hfu : MeasureTheory.IntegrableOn f (Set.Ioi u) :=
      hH0.mono_set (by intro x hx; exact le_trans hu (le_of_lt (show u < x from hx)))
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' hft hfu
    dsimp [F] at hsub ⊢
    linarith
  have hprim : HasDerivWithinAt (fun u => F t - ∫ s in t..u, f s) (-(f t))
      (Set.Ici t0) t := by
    have hderiv : HasDerivWithinAt (fun u => ∫ s in t..u, f s) (f t)
        (Set.Ici t0) t := by
      rcases ht.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right (by simp)
          (s := Set.Ici t0) (t := Set.Ioi t0)
        · exact ⟨Set.Ioi t0, self_mem_nhdsWithin,
            (hf_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hf_cont.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
      · exact (intervalIntegral.integral_hasDerivAt_right (by simp)
          ⟨Set.Ici t0, Ici_mem_nhds hlt, hf_cont.aestronglyMeasurable measurableSet_Ici⟩
          (hf_cont.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
    exact hderiv.const_sub (F t)
  have hT : HasDerivWithinAt T (-(f t)) (Set.Ici t0) t := by
    apply hprim.congr_of_eventuallyEq hlocal
    simp [T, hTF]
  have hprod := (hp_deriv t ht).mul hT
  have hGamma_local : Gamma t0 γ =ᶠ[nhdsWithin t (Set.Ici t0)] fun u => p t0 γ u * T u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    change p t0 γ u * ∫ s in Set.Ici u, (p t0 γ s)⁻¹ = p t0 γ u * T u
    congr 1
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [T, F, f] using (hTF u).symm
  have hGamma_t : Gamma t0 γ t = p t0 γ t * T t := by
    change p t0 γ t * ∫ s in Set.Ici t, (p t0 γ s)⁻¹ = p t0 γ t * T t
    congr 1
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [T, F, f] using (hTF t).symm
  have hder := hprod.congr_of_eventuallyEq hGamma_local hGamma_t
  convert hder using 1
  dsimp [f]
  field_simp [hp_ne t ht]
  rw [hGamma_t]
  ring

private theorem gamma_hasDerivAt_local (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) {t : ℝ} (ht : t0 < t) :
    HasDerivAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) t :=
  (gamma_hasDerivWithinAt_local t0 γ hγ hH0 ht.le).hasDerivAt (Ici_mem_nhds ht)

private theorem forced_W_hasDerivAt_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (γ β : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v g : ℝ → H) {t : ℝ}
    (hβ : HasDerivAt β (deriv β t) t)
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t)
    (hgrad : HasGradientAt Φ (gradΦ (x t)) (x t)) :
    HasDerivAt (W β Φ m x v)
      (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m) + inner ℝ (g t) (v t)) t := by
  have hΦ : HasDerivAt (fun s => Φ (x s)) (inner ℝ (gradΦ (x t)) (v t)) t :=
    hgrad.hasFDerivAt.comp_hasDerivAt t hx
  unfold W
  convert (hv.norm_sq.const_mul (1 / 2 : ℝ)).add (hβ.mul (hΦ.sub_const m)) using 1
  all_goals simp [inner_sub_right, real_inner_smul_right,
    real_inner_comm]
  all_goals ring

/-- The compact-to-ray bridge used by the forced energy estimate.  This is
kept local because the analogous lemma in the 2018 development is private. -/
private theorem integrableOn_Ici_of_nonneg_compact_integral_bound_local
    {a : ℝ} {f : ℝ → ℝ}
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
    refine Filter.eventually_atTop.2 ⟨n, fun k hk => ?_⟩
    constructor
    · exact ht
    · dsimp [S]
      have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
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
  have hb : ∀ᶠ n : ℕ in Filter.atTop,
      (∫ t in S n, f t ∂(MeasureTheory.volume.restrict (Set.Ici a))) ≤ C := by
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

/-- A compact-AC version of the usual ``derivative bounded by an integrable
majorant'' convergence criterion.  In contrast with the version used in the
unforced theorem, the majorant need not be continuous. -/
private theorem tendsto_of_nonneg_of_ac_deriv_le_integrable_local
    (a : ℝ) (f q : ℝ → ℝ)
    (hAC : ∀ u v, a ≤ u → u ≤ v → AbsolutelyContinuousOnInterval f u v)
    (hle : ∀ᵐ t : ℝ, a < t → deriv f t ≤ q t)
    (hnonneg : ∀ t, a ≤ t → 0 ≤ f t)
    (hq_nonneg : ∀ t, a ≤ t → 0 ≤ q t)
    (hq : MeasureTheory.IntegrableOn q (Set.Ici a)) :
    ∃ L : ℝ, Tendsto f atTop (nhds L) := by
  let Q : ℝ → ℝ := fun t => ∫ u in a..t, q u
  let F : ℝ → ℝ := fun t => f t - Q t
  have hFanti : ∀ ⦃u v : ℝ⦄, a ≤ u → u ≤ v → F v ≤ F u := by
    intro u v hu huv
    have hq_uv : IntervalIntegrable q MeasureTheory.volume u v :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le huv).2
        (hq.mono_set (by intro s hs; exact hu.trans hs.1))
    have hdf_uv : IntervalIntegrable (deriv f) MeasureTheory.volume u v :=
      (hAC u v hu huv).intervalIntegrable_deriv
    have hpoint : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Icc u v)),
        deriv f s ≤ q s := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hne : ∀ᵐ s : ℝ, s ≠ a := MeasureTheory.Measure.ae_ne _ a
      filter_upwards [hne, hle] with s hs hsle hsuv
      exact hsle (lt_of_le_of_ne (hu.trans hsuv.1) (Ne.symm hs))
    have hint : (∫ s in u..v, deriv f s) ≤ ∫ s in u..v, q s :=
      intervalIntegral.integral_mono_ae_restrict huv hdf_uv hq_uv hpoint
    have hftc : (∫ s in u..v, deriv f s) = f v - f u := by
      simpa using (hAC u v hu huv).integral_deriv_eq_sub
    have hq_au : IntervalIntegrable q MeasureTheory.volume a u :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2
        (hq.mono_set Set.Icc_subset_Ici_self)
    have hq_av : IntervalIntegrable q MeasureTheory.volume a v :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hu.trans huv)).2
        (hq.mono_set Set.Icc_subset_Ici_self)
    have hQsub : (∫ s in u..v, q s) = Q v - Q u := by
      dsimp [Q]
      rw [← intervalIntegral.integral_interval_sub_left hq_av hq_au]
    dsimp [F]
    linarith
  let I : ℝ := ∫ u in Set.Ici a, q u
  have hQ_le : ∀ t, a ≤ t → Q t ≤ I := by
    intro t ht
    dsimp [Q, I]
    rw [intervalIntegral.integral_of_le ht]
    apply MeasureTheory.setIntegral_mono_set hq
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with u hu
      exact hq_nonneg u hu
    · exact Filter.Eventually.of_forall fun u (hu : u ∈ Set.Ioc a t) => hu.1.le
  have hFlower : ∀ t, a ≤ t → -I ≤ F t := by
    intro t ht
    dsimp [F]
    linarith [hnonneg t ht, hQ_le t ht]
  let G : ℝ → ℝ := fun t => F (max t a)
  have hGanti : Antitone G := by
    intro s t hst
    exact hFanti (le_max_right _ _) (max_le_max_right _ hst)
  have hGbelow : BddBelow (Set.range G) := by
    refine ⟨-I, ?_⟩
    rintro y ⟨t, rfl⟩
    exact hFlower _ (le_max_right _ _)
  have hGlim : Tendsto G atTop (nhds (⨅ t, G t)) :=
    tendsto_atTop_ciInf hGanti hGbelow
  have hGeq : G =ᶠ[atTop] F := by
    filter_upwards [eventually_ge_atTop a] with t ht
    simp [G, max_eq_left ht]
  have hFlim : Tendsto F atTop (nhds (⨅ t, G t)) := hGlim.congr' hGeq
  have hQlim : Tendsto Q atTop (nhds I) := by
    rw [show I = ∫ u in Set.Ioi a, q u by
      dsimp [I]
      exact MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [Q, I] using
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a
        (hq.mono_set Set.Ioi_subset_Ici_self) tendsto_id)
  refine ⟨(⨅ t, G t) + I, ?_⟩
  simpa [F] using hFlim.add hQlim

private theorem integrableOn_Ici_of_tail_lower_bound_local
    {a S c : ℝ} (f q : ℝ → ℝ) (haS : a ≤ S) (hc : 0 < c)
    (hf_prefix : ContinuousOn f (Set.Icc a S))
    (hf_tail : ContinuousOn f (Set.Ici S))
    (hf_nonneg : ∀ t, a ≤ t → 0 ≤ f t)
    (_hq_nonneg : ∀ t, S ≤ t → 0 ≤ q t)
    (hq_int : MeasureTheory.IntegrableOn q (Set.Ici S))
    (hle : ∀ t, S ≤ t → c * f t ≤ q t) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  have hprefix : MeasureTheory.IntegrableOn f (Set.Icc a S) :=
    hf_prefix.integrableOn_Icc
  have htail : MeasureTheory.IntegrableOn f (Set.Ici S) := by
    change MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Ici S))
    apply (hq_int.const_mul c⁻¹).mono'
    · exact hf_tail.aestronglyMeasurable measurableSet_Ici
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      have hf : 0 ≤ f t := hf_nonneg t (haS.trans ht)
      have hscaled : f t ≤ c⁻¹ * q t := by
        calc
          f t = c⁻¹ * (c * f t) := by field_simp [ne_of_gt hc]
          _ ≤ c⁻¹ * q t :=
            mul_le_mul_of_nonneg_left (hle t ht) (inv_nonneg.mpr hc.le)
      rw [Real.norm_eq_abs, abs_of_nonneg hf]
      exact hscaled
  have hset : Set.Icc a S ∪ Set.Ici S = Set.Ici a := by
    ext t
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    constructor
    · rintro (ht | ht) <;> linarith
    · intro ht
      by_cases h : t ≤ S
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (le_of_not_ge h)
  rw [← hset]
  exact hprefix.union htail

open MeasureTheory Set in
/-- A compact-interval estimate for the derivative of an anchor distance.
The continuous majorant is obtained by reversing the order of integration
through the derivative of the tail kernel. -/
private theorem anchor_majorant_integral
    {a : ℝ} (p J F u : ℝ → ℝ)
    (hp : ∀ t ≥ a, 0 < p t) (hJ : ∀ t ≥ a, 0 ≤ J t)
    (hpcont : ContinuousOn p (Ici a))
    (hJd : ∀ t > a, HasDerivAt J (-(p t)⁻¹) t)
    (hpuAC : ∀ T ≥ a, AbsolutelyContinuousOnInterval (fun t => p t * u t) a T)
    (hJAC : ∀ T ≥ a, AbsolutelyContinuousOnInterval J a T)
    (hpd : ∀ᵐ t : ℝ, a < t → deriv (fun s => p s * u s) t ≤ p t * F t)
    (hF : ∀ t ≥ a, 0 ≤ F t)
    (hF_loc : ∀ T ≥ a, IntervalIntegrable (fun t => p t * F t) volume a T)
    (hF_weighted : IntegrableOn (fun t => J t * (p t * F t)) (Ici a)) :
    ∃ A : ℝ → ℝ, ∃ C : ℝ,
      (∀ T ≥ a, ContinuousOn A (Icc a T)) ∧
      (∀ t ≥ a, 0 ≤ A t ∧ u t ≤ A t) ∧
      ∀ T ≥ a, (∫ t in a..T, A t) ≤ C := by
  let q : ℝ → ℝ := fun t => p t * F t
  let c : ℝ := max 0 (p a * u a)
  let M : ℝ → ℝ := fun t => c + ∫ s in a..t, q s
  let A : ℝ → ℝ := fun t => M t * (p t)⁻¹
  let C := J a * c + ∫ t in Ici a, J t * q t
  have hMnonneg (T : ℝ) (hT : a ≤ T) : 0 ≤ M T := by
    have hi : 0 ≤ ∫ s in a..T, q s := by
      apply intervalIntegral.integral_nonneg hT
      intro t ht
      exact mul_nonneg (hp t ht.1).le (hF t ht.1)
    exact add_nonneg (le_max_left _ _) hi
  have hM_majorizes (T : ℝ) (hT : a ≤ T) : p T * u T ≤ M T := by
    have hpoint : ∀ᵐ s ∂(volume.restrict (Icc a T)),
        deriv (fun t => p t * u t) s ≤ q s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [Measure.ae_ne volume a, hpd] with s hs hd hsI
      exact hd (lt_of_le_of_ne hsI.1 hs.symm)
    have hi := intervalIntegral.integral_mono_ae_restrict hT
      (hpuAC T hT).intervalIntegrable_deriv (hF_loc T hT) hpoint
    rw [(hpuAC T hT).integral_deriv_eq_sub] at hi
    dsimp [M, c]
    linarith [le_max_right 0 (p a * u a)]
  have hMAC (T : ℝ) (hT : a ≤ T) : AbsolutelyContinuousOnInterval M a T := by
    have hc : LipschitzOnWith 0 (fun _ : ℝ => c) (uIcc a T) := by
      intro x _ y _
      simp
    exact hc.absolutelyContinuousOnInterval.add
      ((hF_loc T hT).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hMcont (T : ℝ) (hT : a ≤ T) : ContinuousOn M (Icc a T) := by
    simpa [uIcc_of_le hT] using (hMAC T hT).continuousOn
  have hAcont (T : ℝ) (hT : a ≤ T) : ContinuousOn A (Icc a T) := by
    exact (hMcont T hT).mul ((hpcont.mono Icc_subset_Ici_self).inv₀
      fun t ht => (hp t ht.1).ne')
  refine ⟨A, C, hAcont, ?_, ?_⟩
  · intro t ht
    refine ⟨mul_nonneg (hMnonneg t ht) (inv_pos.mpr (hp t ht)).le, ?_⟩
    calc
      u t = (p t * u t) * (p t)⁻¹ := by field_simp [(hp t ht).ne']
      _ ≤ A t := mul_le_mul_of_nonneg_right (hM_majorizes t ht) (inv_pos.mpr (hp t ht)).le
  · intro T hT
    have hmulAC : AbsolutelyContinuousOnInterval (fun t => J t * M t) a T :=
      (hJAC T hT).mul (hMAC T hT)
    have hweighted : IntervalIntegrable (fun t => J t * q t) volume a T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
      (hF_weighted.mono_set Icc_subset_Ici_self)
    have hident : ∀ᵐ t : ℝ, t ∈ uIoc a T →
        A t = J t * q t - deriv (fun s => J s * M s) t := by
      filter_upwards [(hF_loc T hT).ae_hasDerivAt_integral, Measure.ae_ne volume a]
        with t ht hne htU
      have htI : t ∈ Icc a T := by
        rw [uIoc_of_le hT] at htU
        exact ⟨htU.1.le, htU.2⟩
      have hMd : HasDerivAt M (q t) t := by
        exact (ht (by simpa [uIcc_of_le hT] using htI) a left_mem_uIcc).const_add c
      have hd :
          deriv (fun s => J s * M s) t = -(p t)⁻¹ * M t + J t * q t := by
        exact ((hJd t (lt_of_le_of_ne htI.1 hne.symm)).mul hMd).deriv
      rw [hd]
      dsimp [A]
      ring
    have hEq : (∫ t in a..T, A t) =
        (∫ t in a..T, J t * q t) - (J T * M T - J a * c) := by
      calc
        (∫ t in a..T, A t) =
            ∫ t in a..T, J t * q t - deriv (fun s => J s * M s) t :=
          intervalIntegral.integral_congr_ae hident
        _ = _ := by
          rw [intervalIntegral.integral_sub hweighted hmulAC.intervalIntegrable_deriv,
            hmulAC.integral_deriv_eq_sub]
          simp [M]
    have hWeighted_bound :
        (∫ t in a..T, J t * q t) ≤ ∫ t in Ici a, J t * q t := by
      rw [intervalIntegral.integral_of_le hT]
      apply setIntegral_mono_set hF_weighted
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact mul_nonneg (hJ t ht) (mul_nonneg (hp t ht).le (hF t ht))
      · exact Eventually.of_forall fun _ ht => ht.1.le
    rw [hEq]
    dsimp [C]
    linarith [mul_nonneg (hJ T hT) (hMnonneg T hT)]

set_option maxHeartbeats 800000
private theorem ac_of_dist_le_local {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : ℝ → A} {g : ℝ → B} {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b, dist (f s) (f t) ≤ dist (g s) (g t)) :
    AbsolutelyContinuousOnInterval f a b := by
  classical
  unfold AbsolutelyContinuousOnInterval at *
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg
    fun _ _ => dist_nonneg) ?_ hg
  rw [Filter.eventually_inf_principal]
  filter_upwards with E hE
  exact Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2

private theorem ac_of_deriv_upper_local {F D : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) (hD : ∀ t ∈ Set.Ioo a b, HasDerivAt F (D t) t)
    (hL : ∀ t ∈ Set.Ioo a b, D t ≤ L) : AbsolutelyContinuousOnInterval F a b := by
  let J : ℝ → ℝ := fun t => L * t - F t
  have hJ : ContinuousOn J (Set.Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn.sub hF
  have hJ' : ∀ t ∈ Set.Ioo a b, HasDerivAt J (L - D t) t := by
    intro t ht
    simpa using ((hasDerivAt_id t).const_mul L).sub (hD t ht)
  have hint : IntervalIntegrable (fun t => L - D t) MeasureTheory.volume a b := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [Set.uIcc_of_le hab] using hJ
    · simpa only [min_eq_left hab, max_eq_right hab] using hJ'
    · simpa only [min_eq_left hab, max_eq_right hab] using
        (fun t ht => sub_nonneg.mpr (hL t ht) : ∀ t ∈ Set.Ioo a b, 0 ≤ L - D t)
  have hJ_eq : ∀ t ∈ Set.uIcc a b, (∫ s in a..t, (L - D s)) = J t - J a := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ?_ ?_ ?_
    · exact hJ.mono fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    · exact fun s hs => hJ' s ⟨hs.1, hs.2.trans_le ht.2⟩
    · exact hint.mono_set (by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hab]
        exact fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
  have hJac : AbsolutelyContinuousOnInterval J a b := by
    apply ac_of_dist_le_local (hint.absolutelyContinuousOnInterval_intervalIntegral
      (c := a) Set.left_mem_uIcc)
    intro s hs t ht
    rw [hJ_eq s hs, hJ_eq t ht, dist_sub_right]
  have hlin : AbsolutelyContinuousOnInterval (fun t : ℝ => L * t) a b :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ 1 (fun t : ℝ => L * t)).contDiffOn.absolutelyContinuousOnInterval
  apply ac_of_dist_le_local (hlin.sub hJac)
  intro s hs t ht
  dsimp [J]
  rw [show L * s - (L * s - F s) = F s by ring,
    show L * t - (L * t - F t) = F t by ring]

/-- Apply the energy and Opial estimates on a ray where the growth bound holds. -/
private theorem theorem_4_2_on_tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v g : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z)
    (hβcont : ContinuousOn β (Set.Ici t0)) (hγcont : ContinuousOn γ (Set.Ici t0))
    (hβ : ∀ t ≥ t0, 0 < β t) (hγ : ∀ t ≥ t0, 0 ≤ γ t) (hH0 : H0 t0 γ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hβdiff : ∀ t ≥ t0, HasDerivAt β (deriv β t) t)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvAC : ∀ a b, t0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval v a b)
    (hvdiff : ∀ᵐ t : ℝ, t0 < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t)
    (hgloc : ∀ R, MeasureTheory.IntegrableOn g (Set.Icc t0 R))
    (hbase : HGammaBeta t0 γ β)
    (hplus : ∃ t1 ≥ t0, ∃ ρ > 0, ∀ t ≥ t1, ∃ dβ : ℝ,
      HasDerivWithinAt β dβ (Set.Ici t0) t ∧
        Gamma t0 γ t * dβ + β t * (2 * γ t * Gamma t0 γ t - 3) ≤ -ρ * β t)
    (hg : Hg t0 γ g) :
    (Tendsto (fun t => Φ (x t) - m) atTop (nhds 0) →
      ∃ z, (∀ y, Φ z ≤ Φ y) ∧
        Tendsto (fun t => toWeakSpace ℝ H (x t)) atTop (nhds (toWeakSpace ℝ H z))) ∧
    (¬ MeasureTheory.IntegrableOn (fun t => (Gamma t0 γ t)⁻¹) (Set.Ici t0) →
      (fun t => Φ (x t) - m) =o[atTop] (fun t => (β t * Gamma t0 γ t ^ 2)⁻¹) ∧
      (fun t => ‖v t‖) =o[atTop] (fun t => (Gamma t0 γ t)⁻¹)) := by
  rcases hmin with ⟨z₀, hz₀min, hm⟩
  have hgap : ∀ t, 0 ≤ Φ (x t) - m := by
    intro t
    exact objective_gap_nonneg Φ m z₀ (x t) hz₀min hm
  have hv_cont : ContinuousOn v (Set.Ici t0) := by
    intro t ht
    have ht' : t ≤ t + 1 := by linarith
    have hac := (hvAC t0 (t + 1) le_rfl (ht.trans ht')).continuousOn
    rw [Set.uIcc_of_le (ht.trans ht')] at hac
    apply (hac t ⟨ht, ht'⟩).mono_of_mem_nhdsWithin
    exact Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
  have hx_at (t : ℝ) (ht : t0 < t) : HasDerivAt x (v t) t :=
    (hxdiff t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hxC1 : ContDiffOn ℝ 1 x (Set.Ici t0) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t0)).2
    refine ⟨fun t ht => (hxdiff t ht).differentiableWithinAt, ?_⟩
    apply hv_cont.congr
    exact fun t ht => (hxdiff t ht).derivWithin (uniqueDiffOn_Ici t0 t ht)
  have hΓc : ContinuousOn (Gamma t0 γ) (Set.Ici t0) := fun t ht =>
    (Gamma_hasDerivWithinAt t0 γ hγcont hH0 t ht).continuousWithinAt
  have hΓC1 : ContDiffOn ℝ 1 (Gamma t0 γ) (Set.Ici t0) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t0)).2
    refine ⟨fun t ht => (Gamma_hasDerivWithinAt t0 γ hγcont hH0 t ht).differentiableWithinAt, ?_⟩
    apply ((hγcont.mul hΓc).sub continuousOn_const).congr
    exact fun t ht => (Gamma_hasDerivWithinAt t0 γ hγcont hH0 t ht).derivWithin
      (uniqueDiffOn_Ici t0 t ht)
  have hgapC1 : ContDiffOn ℝ 1 (fun t => Φ (x t) - m) (Set.Ici t0) :=
    (hC1.comp_contDiffOn hxC1).sub contDiffOn_const
  have norm_square_ac {f : ℝ → H} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
      AbsolutelyContinuousOnInterval (fun t => ‖f t‖ ^ 2) a b := by
    have hn : AbsolutelyContinuousOnInterval (fun t => ‖f t‖) a b := by
      apply ac_of_dist_le_local hf
      intro s _ t _
      rw [Real.dist_eq, dist_eq_norm]
      exact abs_norm_sub_norm_le _ _
    simpa only [pow_two] using hn.mul hn
  have hAnchorAC (z : H) (a b : ℝ) (ha : t0 ≤ a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval (h x z) a b := by
    have hsub : Set.uIcc a b ⊆ Set.Ici t0 := by
      rw [Set.uIcc_of_le hab]
      exact fun _ ht => ha.trans ht.1
    exact (norm_square_ac ((hxC1.sub contDiffOn_const).mono hsub |>.absolutelyContinuousOnInterval)).const_mul _
  have hAnchorDerivAC (z : H) (a b : ℝ) (ha : t0 ≤ a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval (fun t => inner ℝ (v t) (x t - z)) a b := by
    have hsub : Set.uIcc a b ⊆ Set.Ici t0 := by
      rw [Set.uIcc_of_le hab]
      exact fun _ ht => ha.trans ht.1
    have hxz := ((hxC1.sub (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => z) (Set.Ici t0))).mono hsub).absolutelyContinuousOnInterval
    have hv := hvAC a b ha hab
    have hpol : (fun t => inner ℝ (v t) (x t - z)) =
        fun t => (1 / 4 : ℝ) * (‖v t + (x t - z)‖ ^ 2 - ‖v t - (x t - z)‖ ^ 2) := by
      funext t
      rw [norm_add_sq_real (v t) (x t - z), norm_sub_sq_real (v t) (x t - z)]
      ring
    rw [hpol]
    exact ((norm_square_ac (hv.add hxz)).sub (norm_square_ac (hv.sub hxz))).const_mul _
  have hKAC (a b : ℝ) (ha : t0 ≤ a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval (fun t => Gamma t0 γ t ^ 2 * W β Φ m x v t) a b := by
    let G := Gamma t0 γ
    let C : ℝ → ℝ := fun t => β t * G t ^ 2
    have hsub : Set.uIcc a b ⊆ Set.Ici t0 := by
      rw [Set.uIcc_of_le hab]
      exact fun _ ht => ha.trans ht.1
    have hBcont : ContinuousOn (fun t => β t * G t) (Set.Icc a b) :=
      (hβcont.mul hΓc).mono fun _ ht => ha.trans ht.1
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hBcont
    have hCd (t : ℝ) (ht : t0 < t) : HasDerivAt C
        (deriv β t * G t ^ 2 + β t * (2 * G t * (γ t * G t - 1))) t := by
      have hG := (Gamma_hasDerivWithinAt t0 γ hγcont hH0 t ht.le).hasDerivAt
        (Ici_mem_nhds ht)
      convert (hβdiff t ht.le).mul (hG.pow 2) using 1
      simp [G]
    have hCac : AbsolutelyContinuousOnInterval C a b := by
      apply ac_of_deriv_upper_local hab (((hβcont.mul (hΓc.pow 2))).mono
        (fun t ht => ha.trans ht.1)) (fun t ht => hCd t (ha.trans_lt ht.1))
      intro t ht
      have hG := (gamma_pos_local t0 γ hH0 (ha.trans ht.1.le)).le
      have hc := mul_le_mul_of_nonneg_left (hbase t (ha.trans ht.1.le)) hG
      have hu : deriv β t * G t ^ 2 + β t * (2 * G t * (γ t * G t - 1)) ≤ β t * G t := by
        change G t * (G t * deriv β t) ≤ G t * (β t * (3 - 2 * γ t * G t)) at hc
        nlinarith only [hc]
      exact hu.trans ((le_abs_self _).trans (hL t ⟨ht.1.le, ht.2.le⟩))
    have hgAc := (hΓC1.pow 2 |>.mono hsub).absolutelyContinuousOnInterval
    have hpot := hCac.mul (hgapC1.mono hsub).absolutelyContinuousOnInterval
    have hkin := (hgAc.mul (norm_square_ac (hvAC a b ha hab))).const_mul (1 / 2 : ℝ)
    convert hkin.add hpot using 1
    funext t
    simp only [W, C, G, Pi.add_apply, Pi.mul_apply]
    ring
  have hbeta_on : ∀ t ≥ t0, DifferentiableWithinAt ℝ β (Set.Ici t0) t :=
    fun t ht => (hβdiff t ht).differentiableAt.differentiableWithinAt
  have hbase_on : HGammaBetaOn t0 γ β := by
    intro t ht
    have hd := (hβdiff t ht).hasDerivWithinAt (s := Set.Ici t0)
    rw [hd.derivWithin (uniqueDiffOn_Ici t0 t ht)]
    exact hbase t ht
  have h41 := theorem_4_1 t0 γ β Φ gradΦ m x v g
    hconvex hC1 ⟨z₀, hz₀min, hm⟩ hβcont hγcont hβ hγ hH0 hgrad
    hxdiff hvAC hvdiff hgloc hg
  rcases h41.1 hbeta_on hbase_on with ⟨hx_bdd, hGv_bdd, _⟩
  have hP_int : MeasureTheory.IntegrableOn
      (fun t => β t * Gamma t0 γ t * (Φ (x t) - m)) (Set.Ici t0) :=
    h41.2 hplus
  have hW_deriv : ∀ t, t0 < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
      HasDerivAt (W β Φ m x v)
        (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m) + inner ℝ (g t) (v t)) t := by
    intro t ht hv
    exact forced_W_hasDerivAt_local γ β Φ gradΦ m x v g
      (hβdiff t ht.le) (hx_at t ht) hv (hgrad (x t))
  have hW_nonneg : ∀ t, t0 ≤ t → 0 ≤ W β Φ m x v t := by
    intro t ht
    unfold W
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (hβ t ht).le (hgap t))
  have hK_deriv : ∀ t, t0 < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
      HasDerivAt (fun s => Gamma t0 γ s ^ 2 * W β Φ m x v s)
        (2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) * W β Φ m x v t +
          Gamma t0 γ t ^ 2 *
            (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m) +
              inner ℝ (g t) (v t))) t := by
    intro t ht hv
    have hraw := ((gamma_hasDerivAt_local t0 γ hγcont hH0 ht).pow 2).mul
      (hW_deriv t ht hv)
    convert hraw using 1 <;> simp only [Pi.pow_apply] <;> ring
  have hK_FTC : ∀ a b, t0 ≤ a → a ≤ b →
      ∫ s in a..b, deriv (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) s =
        Gamma t0 γ b ^ 2 * W β Φ m x v b -
          Gamma t0 γ a ^ 2 * W β Φ m x v a := by
    intro a b ha hab
    simpa using (hKAC a b ha hab).integral_deriv_eq_sub
  have hK_identity : ∀ t, t0 < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
      deriv (fun s => Gamma t0 γ s ^ 2 * W β Φ m x v s) t +
          Gamma t0 γ t * ‖v t‖ ^ 2 =
        (Gamma t0 γ t ^ 2 * deriv β t +
          2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) * β t) *
            (Φ (x t) - m) +
          Gamma t0 γ t ^ 2 * inner ℝ (g t) (v t) := by
    intro t ht hv
    rw [(hK_deriv t ht hv).deriv]
    rw [show W β Φ m x v t = (1 / 2 : ℝ) * ‖v t‖ ^ 2 +
      β t * (Φ (x t) - m) by rfl]
    ring
  have hK_coef_le : ∀ t, t0 ≤ t →
      Gamma t0 γ t ^ 2 * deriv β t +
        2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) * β t ≤
          Gamma t0 γ t * β t := by
    intro t ht
    have hG : 0 ≤ Gamma t0 γ t := (gamma_pos_local t0 γ hH0 ht).le
    have hbase' := mul_le_mul_of_nonneg_left (hbase t ht) hG
    nlinarith
  obtain ⟨B, hB⟩ := Bornology.IsBounded.exists_norm_le hGv_bdd
  have hB_on_tail : ∀ t, t0 ≤ t → ‖Gamma t0 γ t • v t‖ ≤ B := by
    intro t ht
    exact hB _ ⟨t, ht, rfl⟩
  have hB_nonneg : 0 ≤ B := by
    exact (norm_nonneg _).trans (hB_on_tail t0 le_rfl)
  have hforcing_bound : ∀ t, t0 ≤ t →
      Gamma t0 γ t ^ 2 * inner ℝ (g t) (v t) ≤
        B * (Gamma t0 γ t * ‖g t‖) := by
    intro t ht
    have hG : 0 ≤ Gamma t0 γ t := (gamma_pos_local t0 γ hH0 ht).le
    calc
      Gamma t0 γ t ^ 2 * inner ℝ (g t) (v t) =
          Gamma t0 γ t * inner ℝ (g t) (Gamma t0 γ t • v t) := by
            simp [real_inner_smul_right]
            ring
      _ ≤ Gamma t0 γ t * (‖g t‖ * ‖Gamma t0 γ t • v t‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hG
      _ ≤ Gamma t0 γ t * (‖g t‖ * B) := by
          gcongr
          exact hB_on_tail t ht
      _ = B * (Gamma t0 γ t * ‖g t‖) := by ring
  have hK_deriv_le : ∀ᵐ t : ℝ, t0 < t →
      deriv (fun s => Gamma t0 γ s ^ 2 * W β Φ m x v s) t +
          Gamma t0 γ t * ‖v t‖ ^ 2 ≤
        β t * Gamma t0 γ t * (Φ (x t) - m) +
          B * (Gamma t0 γ t * ‖g t‖) := by
    filter_upwards [hvdiff] with t hv ht
    rw [hK_identity t ht (hv ht)]
    have hcoef := mul_le_mul_of_nonneg_right (hK_coef_le t ht.le) (hgap t)
    have hforce := hforcing_bound t ht.le
    nlinarith
  let K : ℝ → ℝ := fun t => Gamma t0 γ t ^ 2 * W β Φ m x v t
  let P : ℝ → ℝ := fun t => β t * Gamma t0 γ t * (Φ (x t) - m)
  let r : ℝ → ℝ := fun t => Gamma t0 γ t * ‖g t‖
  have hGamma_cont : ContinuousOn (Gamma t0 γ) (Set.Ici t0) := by
    intro t ht
    exact (gamma_hasDerivWithinAt_local t0 γ hγcont hH0 ht).continuousWithinAt
  have hf_cont : ContinuousOn (fun t => Gamma t0 γ t * ‖v t‖ ^ 2) (Set.Ici t0) :=
    hGamma_cont.mul (hv_cont.norm.pow 2)
  have hr_int : MeasureTheory.IntegrableOn r (Set.Ici t0) := by
    simpa [r] using hg.2
  have hP_int' : MeasureTheory.IntegrableOn P (Set.Ici t0) := by
    simpa [P] using hP_int
  have hf_nonneg : ∀ t, t0 ≤ t → 0 ≤ Gamma t0 γ t * ‖v t‖ ^ 2 := by
    intro t ht
    exact mul_nonneg (gamma_pos_local t0 γ hH0 ht).le (sq_nonneg _)
  have hK_nonneg : ∀ t, t0 ≤ t → 0 ≤ K t := by
    intro t ht
    dsimp [K]
    exact mul_nonneg (sq_nonneg _) (hW_nonneg t ht)
  have hP_nonneg : ∀ t, t0 ≤ t → 0 ≤ P t := by
    intro t ht
    dsimp [P]
    exact mul_nonneg (mul_nonneg (hβ t ht).le (gamma_pos_local t0 γ hH0 ht).le) (hgap t)
  have hr_nonneg : ∀ t, t0 ≤ t → 0 ≤ r t := by
    intro t ht
    dsimp [r]
    exact mul_nonneg (gamma_pos_local t0 γ hH0 ht).le (norm_nonneg _)
  have hkin_bound : ∀ R, t0 ≤ R →
      (∫ s in t0..R, Gamma t0 γ s * ‖v s‖ ^ 2) ≤
        K t0 + (∫ s in Set.Ici t0, P s) + B * (∫ s in Set.Ici t0, r s) := by
    intro R hR
    have hP_I : IntervalIntegrable P MeasureTheory.volume t0 R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR).2
        (hP_int'.mono_set Set.Icc_subset_Ici_self)
    have hr_I : IntervalIntegrable r MeasureTheory.volume t0 R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR).2
        (hr_int.mono_set Set.Icc_subset_Ici_self)
    have hleft_int : IntervalIntegrable
        (fun s => deriv K s + Gamma t0 γ s * ‖v s‖ ^ 2) MeasureTheory.volume t0 R := by
      apply (hKAC t0 R le_rfl hR).intervalIntegrable_deriv.add
      exact (hf_cont.mono (by
        intro s hs
        rw [Set.uIcc_of_le hR] at hs
        exact hs.1)).intervalIntegrable
    have hright_int : IntervalIntegrable (fun s => P s + B * r s)
        MeasureTheory.volume t0 R := by
      exact hP_I.add (hr_I.const_mul B)
    have hpoint : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Icc t0 R)),
        deriv K s + Gamma t0 γ s * ‖v s‖ ^ 2 ≤ P s + B * r s := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hne : ∀ᵐ s : ℝ, s ≠ t0 := MeasureTheory.Measure.ae_ne _ t0
      filter_upwards [hne, hK_deriv_le] with s hs hd hsIcc
      exact hd (lt_of_le_of_ne hsIcc.1 (Ne.symm hs))
    have hint := intervalIntegral.integral_mono_ae_restrict hR hleft_int hright_int hpoint
    have hleft_eq :
        (∫ s in t0..R, deriv K s + Gamma t0 γ s * ‖v s‖ ^ 2) =
          (K R - K t0) + ∫ s in t0..R, Gamma t0 γ s * ‖v s‖ ^ 2 := by
      rw [intervalIntegral.integral_add (hKAC t0 R le_rfl hR).intervalIntegrable_deriv
        ((hf_cont.mono (by
          intro s hs
          rw [Set.uIcc_of_le hR] at hs
          exact hs.1)).intervalIntegrable), hK_FTC t0 R le_rfl hR]
    have hright_eq :
        (∫ s in t0..R, P s + B * r s) =
          (∫ s in t0..R, P s) + B * (∫ s in t0..R, r s) := by
      rw [intervalIntegral.integral_add hP_I (hr_I.const_mul B),
        intervalIntegral.integral_const_mul]
    rw [hleft_eq, hright_eq] at hint
    have hP_bound : (∫ s in t0..R, P s) ≤ ∫ s in Set.Ici t0, P s := by
      rw [intervalIntegral.integral_of_le hR]
      exact MeasureTheory.setIntegral_mono_set hP_int'
        (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
          exact hP_nonneg s hs)
        (Filter.Eventually.of_forall fun s hs => hs.1.le)
    have hr_bound : (∫ s in t0..R, r s) ≤ ∫ s in Set.Ici t0, r s := by
      rw [intervalIntegral.integral_of_le hR]
      exact MeasureTheory.setIntegral_mono_set hr_int
        (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
          exact hr_nonneg s hs)
        (Filter.Eventually.of_forall fun s hs => hs.1.le)
    have hKR : 0 ≤ K R := hK_nonneg R hR
    nlinarith [mul_le_mul_of_nonneg_left hr_bound hB_nonneg]
  have hkin : MeasureTheory.IntegrableOn
      (fun t => Gamma t0 γ t * ‖v t‖ ^ 2) (Set.Ici t0) := by
    apply integrableOn_Ici_of_nonneg_compact_integral_bound_local
      (a := t0)
      (f := fun t => Gamma t0 γ t * ‖v t‖ ^ 2)
      (C := K t0 + (∫ s in Set.Ici t0, P s) + B * (∫ s in Set.Ici t0, r s))
    · intro T hT
      exact hf_cont.mono (by intro t ht; exact ht.1)
    · exact hf_nonneg
    · exact hkin_bound
  -- The forcing term in the anchor inequality has the required weighted
  -- integrability for every minimizer.  This is the input to the
  -- integrating-factor/Tonelli part of the paper's argument.
  obtain ⟨Cx, hCx⟩ := Bornology.IsBounded.exists_norm_le hx_bdd
  have hanchor_forcing_integrable : ∀ z : H,
      MeasureTheory.IntegrableOn
        (fun t => Gamma t0 γ t * (‖v t‖ ^ 2 + (Cx + ‖z‖) * ‖g t‖))
          (Set.Ici t0) := by
    intro z
    have hgscaled : MeasureTheory.IntegrableOn
        (fun t => (Cx + ‖z‖) * (Gamma t0 γ t * ‖g t‖)) (Set.Ici t0) :=
      hr_int.const_mul (Cx + ‖z‖)
    have hsum := hkin.add hgscaled
    refine MeasureTheory.IntegrableOn.congr_fun hsum ?_ measurableSet_Ici
    intro t ht
    simp only [Pi.add_apply]
    ring
  -- Equation (44) of the paper: the derivative of the anchor function
  -- satisfies a scalar damped differential inequality.  Keeping this as a
  -- separate fact makes the remaining integrating-factor argument independent
  -- of the Hilbert-space algebra.
  have hanchor_deriv : ∀ z : H, (∀ y, Φ z ≤ Φ y) → ∀ t, t0 < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
      deriv (fun s => inner ℝ (v s) (x s - z)) t +
          γ t * inner ℝ (v t) (x t - z) ≤
        ‖v t‖ ^ 2 + (Cx + ‖z‖) * ‖g t‖ := by
    intro z hzmin t ht hv
    have hu := hv.inner ℝ ((hx_at t ht).sub_const z)
    have hu' : deriv (fun s => inner ℝ (v s) (x s - z)) t =
        inner ℝ (g t - γ t • v t - β t • gradΦ (x t)) (x t - z) +
          inner ℝ (v t) (v t) := by
      simpa [add_comm] using hu.deriv
    have hsupport : Φ (x t) - m ≤ inner ℝ (gradΦ (x t)) (x t - z) := by
      let L : ℝ → H := AffineMap.lineMap (x t) z
      have hL : ConvexOn ℝ Set.univ (fun s : ℝ => Φ (L s)) := by
        simpa only [L, Function.comp_apply, Set.preimage_univ] using
          hconvex.comp_affineMap (AffineMap.lineMap (x t) z)
      have hline : HasDerivAt L (z - x t) 0 := by
        convert (hasDerivAt_const (x := (0 : ℝ)) (x t)).add
          ((hasDerivAt_id 0).smul_const (z - x t)) using 1
        · ext s
          simp [L, AffineMap.lineMap_apply_module']
          module
        · simp
      have hderiv : HasDerivAt (fun s : ℝ => Φ (L s))
          (inner ℝ (gradΦ (x t)) (z - x t)) 0 := by
        have hΦL : HasFDerivAt Φ (innerSL ℝ (gradΦ (x t))) (L 0) := by
          simpa [L, AffineMap.lineMap_apply_module'] using (hgrad (x t)).hasFDerivAt
        simpa [L, AffineMap.lineMap_apply_module'] using hΦL.comp_hasDerivAt 0 hline
      have hslope := hL.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
        (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hderiv
      simp [slope, L, AffineMap.lineMap_apply_module'] at hslope
      have hinter : inner ℝ (gradΦ (x t)) (z - x t) =
          -inner ℝ (gradΦ (x t)) (x t - z) := by
        rw [inner_sub_right, inner_sub_right]
        ring
      rw [hinter] at hslope
      have hmz : m = Φ z := by
        rw [hm]
        exact le_antisymm (hz₀min z) (hzmin z₀)
      linarith
    have hgrad_nonneg : 0 ≤ inner ℝ (gradΦ (x t)) (x t - z) :=
      hgap t |>.trans hsupport
    have hxnorm : ‖x t - z‖ ≤ Cx + ‖z‖ := by
      calc
        ‖x t - z‖ ≤ ‖x t‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ Cx + ‖z‖ := by
          nlinarith [hCx _ ⟨t, ht.le, rfl⟩]
    have hgterm : inner ℝ (g t) (x t - z) ≤ (Cx + ‖z‖) * ‖g t‖ := by
      calc
        inner ℝ (g t) (x t - z) ≤ ‖g t‖ * ‖x t - z‖ := real_inner_le_norm _ _
        _ ≤ ‖g t‖ * (Cx + ‖z‖) := mul_le_mul_of_nonneg_left hxnorm (norm_nonneg _)
        _ = (Cx + ‖z‖) * ‖g t‖ := by ring
    rw [hu']
    have hβgrad : 0 ≤ β t * inner ℝ (gradΦ (x t)) (x t - z) :=
      mul_nonneg (hβ t ht.le).le hgrad_nonneg
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith
  have hanchor_distance_deriv : ∀ z : H, ∀ t, t0 < t →
      HasDerivAt (h x z) (inner ℝ (v t) (x t - z)) t := by
    intro z t ht
    have hxz := (hx_at t ht).sub_const z
    unfold h
    convert hxz.norm_sq.const_mul (1 / 2 : ℝ) using 1 <;>
      simp only [mul_comm, mul_left_comm, real_inner_comm] <;> ring
  -- After multiplication by the usual integrating factor, the damping term
  -- in the anchor inequality disappears.  This is the differential input for
  -- the remaining Volterra/Tonelli estimate.
  have hp_deriv : ∀ t, t0 < t →
      HasDerivAt (p t0 γ) (γ t * p t0 γ t) t := by
    intro t ht
    have hγ_int : IntervalIntegrable γ MeasureTheory.volume t0 t :=
      (hγcont.mono (by
        intro s hs
        rw [Set.uIcc_of_le ht.le] at hs
        exact hs.1)).intervalIntegrable
    have hγ_at : ContinuousAt γ t :=
      (hγcont.continuousWithinAt ht.le).continuousAt (Ici_mem_nhds ht)
    have hγ_meas : StronglyMeasurableAtFilter γ (nhds t) MeasureTheory.volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun s hs =>
          (hγcont.continuousWithinAt hs.le).continuousAt (Ici_mem_nhds hs)) t ht
    have hprimitive : HasDerivAt (fun u => ∫ s in t0..u, γ s) (γ t) t :=
      intervalIntegral.integral_hasDerivAt_right hγ_int hγ_meas hγ_at
    convert (Real.hasDerivAt_exp (∫ s in t0..t, γ s)).comp t hprimitive using 1
    simp [p]
    ring
  have hanchor_velocity_deriv : ∀ z : H, ∀ t, t0 < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
      HasDerivAt (fun s => inner ℝ (v s) (x s - z))
        (inner ℝ (g t - γ t • v t - β t • gradΦ (x t)) (x t - z) +
          inner ℝ (v t) (v t)) t := by
    intro z t ht hv
    simpa [add_comm] using hv.inner ℝ ((hx_at t ht).sub_const z)
  have hanchor_integrating_factor : ∀ z : H, ∀ t, t0 < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
      HasDerivAt (fun s => p t0 γ s * inner ℝ (v s) (x s - z))
        (p t0 γ t *
          (deriv (fun s => inner ℝ (v s) (x s - z)) t +
            γ t * inner ℝ (v t) (x t - z))) t := by
    intro z t ht hv
    have hraw := (hp_deriv t ht).mul (hanchor_velocity_deriv z t ht hv)
    rw [(hanchor_velocity_deriv z t ht hv).deriv]
    convert hraw using 1 <;> ring
  have hanchor_integrating_factor_le : ∀ z : H, (∀ y, Φ z ≤ Φ y) →
      ∀ᵐ t : ℝ, t0 < t →
      deriv (fun s => p t0 γ s * inner ℝ (v s) (x s - z)) t ≤
        p t0 γ t * (‖v t‖ ^ 2 + (Cx + ‖z‖) * ‖g t‖) := by
    intro z hzmin
    filter_upwards [hvdiff] with t hv ht
    rw [(hanchor_integrating_factor z t ht (hv ht)).deriv]
    exact mul_le_mul_of_nonneg_left (hanchor_deriv z hzmin t ht (hv ht))
      (Real.exp_nonneg _)
  -- The kinetic-energy estimate also supplies an integrable majorant for the
  -- derivative of the weighted energy.  Hence that energy has a finite limit.
  have hKlim : ∃ L : ℝ, Tendsto K atTop (nhds L) := by
    let q : ℝ → ℝ := fun t => P t + B * r t
    have hq_int : MeasureTheory.IntegrableOn q (Set.Ici t0) := by
      exact hP_int'.add (hr_int.const_mul B)
    have hq_nonneg : ∀ t, t0 ≤ t → 0 ≤ q t := by
      intro t ht
      dsimp [q]
      exact add_nonneg (hP_nonneg t ht)
        (mul_nonneg hB_nonneg (hr_nonneg t ht))
    refine tendsto_of_nonneg_of_ac_deriv_le_integrable_local t0 K q hKAC ?_
      hK_nonneg hq_nonneg hq_int
    filter_upwards [hK_deriv_le] with t hd ht
    have hmain := hd ht
    have hnonneg := hf_nonneg t ht.le
    change deriv K t ≤ P t + B * r t
    change deriv K t + Gamma t0 γ t * ‖v t‖ ^ 2 ≤ P t + B * r t at hmain
    linarith only [hmain, hnonneg]
  have hconvex_support : ∀ a b : H,
      Φ a - Φ b ≤ inner ℝ (gradΦ a) (a - b) := by
    intro a b
    let L : ℝ → H := AffineMap.lineMap a b
    have hL : ConvexOn ℝ Set.univ (fun s : ℝ => Φ (L s)) := by
      simpa only [L, Function.comp_apply, Set.preimage_univ] using
        hconvex.comp_affineMap (AffineMap.lineMap a b)
    have hline : HasDerivAt L (b - a) 0 := by
      convert (hasDerivAt_const (x := (0 : ℝ)) a).add
        ((hasDerivAt_id 0).smul_const (b - a)) using 1
      · ext s
        simp [L, AffineMap.lineMap_apply_module']
        module
      · simp
    have hderiv : HasDerivAt (fun s : ℝ => Φ (L s))
        (inner ℝ (gradΦ a) (b - a)) 0 := by
      have hΦL : HasFDerivAt Φ (innerSL ℝ (gradΦ a)) (L 0) := by
        simpa [L, AffineMap.lineMap_apply_module'] using (hgrad a).hasFDerivAt
      simpa [L, AffineMap.lineMap_apply_module'] using hΦL.comp_hasDerivAt 0 hline
    have hslope := hL.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
      (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hderiv
    simp [slope, L, AffineMap.lineMap_apply_module'] at hslope
    have hinter : inner ℝ (gradΦ a) (b - a) =
        -inner ℝ (gradΦ a) (a - b) := by
      rw [inner_sub_right, inner_sub_right]
      ring
    rw [hinter] at hslope
    linarith
  have hcluster_min (hminimizing : Tendsto (fun t => Φ (x t) - m) atTop (nhds 0)) :
      ∀ z : H, AttouchNewton2014.IsWeakSequentialClusterPoint x z →
        (∀ y, Φ z ≤ Φ y) := by
    intro z hz
    rcases hz with ⟨u, hu, hweak⟩
    have hvalue : Tendsto (fun n => Φ (x (u n))) atTop (nhds m) := by
      convert (tendsto_const_nhds.add (hminimizing.comp hu) :
        Tendsto (fun n : ℕ => m + (Φ (x (u n)) - m)) atTop (nhds (m + 0))) using 1
      · ext n
        ring
      · rw [add_zero]
    have hinner : Tendsto (fun n => inner ℝ (gradΦ z) (x (u n) - z)) atTop (nhds 0) := by
      have hraw := hweak (gradΦ z)
      have hsub := hraw.sub_const (inner ℝ z (gradΦ z))
      convert hsub using 1
      · ext n
        rw [inner_sub_right, real_inner_comm (gradΦ z), real_inner_comm (gradΦ z)]
      · rw [sub_self]
    have hleft : Tendsto (fun n => Φ z + inner ℝ (gradΦ z) (x (u n) - z))
        atTop (nhds (Φ z)) := by
      simpa using tendsto_const_nhds.add hinner
    have hle : ∀ n, Φ z + inner ℝ (gradΦ z) (x (u n) - z) ≤ Φ (x (u n)) := by
      intro n
      have hs := hconvex_support z (x (u n))
      have hinter : inner ℝ (gradΦ z) (z - x (u n)) =
          -inner ℝ (gradΦ z) (x (u n) - z) := by
        rw [inner_sub_right, inner_sub_right]
        ring
      rw [hinter] at hs
      linarith
    have hmz : Φ z ≤ m := le_of_tendsto_of_tendsto hleft hvalue
      (Filter.Eventually.of_forall hle)
    intro y
    calc
      Φ z ≤ m := hmz
      _ = Φ z₀ := hm
      _ ≤ Φ y := hz₀min y
  constructor
  · intro hminimizing
    let S : Set H := {z | ∀ y, Φ z ≤ Φ y}
    have hS : S.Nonempty := ⟨z₀, hz₀min⟩
    have hcluster : ∀ z, AttouchNewton2014.IsWeakSequentialClusterPoint x z → z ∈ S := by
      intro z hz
      exact hcluster_min hminimizing z hz
    obtain ⟨z, hz, hweak⟩ := perturbed_inertial_trajectory_estimates S x hS (by
      intro z hz
      have hzmin : ∀ y, Φ z ≤ Φ y := hz
      let a : ℝ := t0 + 1
      let P₀ := p t0 γ
      let J : ℝ → ℝ := fun t => Gamma t0 γ t / P₀ t
      let F : ℝ → ℝ := fun t => ‖v t‖ ^ 2 + (Cx + ‖z‖) * ‖g t‖
      let u : ℝ → ℝ := fun t => inner ℝ (v t) (x t - z)
      have hta : t0 < a := by dsimp [a]; linarith
      have hp₀ (t : ℝ) : 0 < P₀ t := Real.exp_pos _
      have hPder (t : ℝ) (ht : a ≤ t) : HasDerivAt P₀ (γ t * P₀ t) t :=
        hp_deriv t (hta.trans_le ht)
      have hPcont : ContinuousOn P₀ (Set.Ici a) := fun t ht =>
        (hPder t ht).continuousAt.continuousWithinAt
      have hJder (t : ℝ) (ht : a ≤ t) : HasDerivAt J (-(P₀ t)⁻¹) t := by
        have hd := (gamma_hasDerivAt_local t0 γ hγcont hH0 (hta.trans_le ht)).div
          (hPder t ht) (hp₀ t).ne'
        convert hd using 1
        field_simp [(hp₀ t).ne']
        ring
      have hAC_of_cont_deriv {f df : ℝ → ℝ} (T : ℝ) (hT : a ≤ T)
          (hD : ∀ t ≥ a, HasDerivAt f (df t) t)
          (hc : ContinuousOn df (Set.Icc a T)) :
          AbsolutelyContinuousOnInterval f a T := by
        have hbounded := (isCompact_Icc.image_of_continuousOn hc).isBounded
        obtain ⟨D, hD'⟩ := Bornology.IsBounded.exists_norm_le hbounded
        have hLip : LipschitzOnWith ⟨max D 0, le_max_right _ _⟩ f (Set.Icc a T) := by
          apply (convex_Icc a T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
            (f' := df) (fun t ht => (hD t ht.1).hasDerivWithinAt)
          intro t ht
          exact_mod_cast (hD' (df t) ⟨t, ht, rfl⟩).trans (le_max_left D 0)
        rw [← Set.uIcc_of_le hT] at hLip
        exact hLip.absolutelyContinuousOnInterval
      have hP_AC (T : ℝ) (hT : a ≤ T) : AbsolutelyContinuousOnInterval P₀ a T :=
        hAC_of_cont_deriv T hT hPder
          ((hγcont.mono (fun _ ht => hta.le.trans ht.1)).mul
            (hPcont.mono Set.Icc_subset_Ici_self))
      have hJ_AC (T : ℝ) (hT : a ≤ T) : AbsolutelyContinuousOnInterval J a T :=
        hAC_of_cont_deriv T hT hJder
          (((hPcont.mono Set.Icc_subset_Ici_self).inv₀
            (fun t _ => (hp₀ t).ne')).neg)
      have hF_nonneg (t : ℝ) (ht : a ≤ t) : 0 ≤ F t := by
        have hxbound := hCx (x t) ⟨t, hta.le.trans ht, rfl⟩
        dsimp [F]
        exact add_nonneg (sq_nonneg _) (mul_nonneg
          (add_nonneg ((norm_nonneg _).trans hxbound) (norm_nonneg _)) (norm_nonneg _))
      have hF_loc (T : ℝ) (hT : a ≤ T) :
          IntervalIntegrable (fun t => P₀ t * F t) MeasureTheory.volume a T := by
        have hv_ac_cont : ContinuousOn v (Set.Icc a T) :=
          hv_cont.mono fun t ht => hta.le.trans ht.1
        have hgI : IntervalIntegrable (fun t => ‖g t‖) MeasureTheory.volume a T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
            ((hgloc T).mono_set
              (show Set.Icc a T ⊆ Set.Icc t0 T from fun _ ht => ⟨hta.le.trans ht.1, ht.2⟩)).norm
        rw [← Set.uIcc_of_le hT] at hv_ac_cont
        have hpI : ContinuousOn P₀ (Set.uIcc a T) := by
          rw [Set.uIcc_of_le hT]
          exact hPcont.mono Set.Icc_subset_Ici_self
        exact ((hv_ac_cont.norm.pow 2).intervalIntegrable.add
          (hgI.const_mul (Cx + ‖z‖))).continuousOn_mul hpI
      have hF_weighted : MeasureTheory.IntegrableOn
          (fun t => J t * (P₀ t * F t)) (Set.Ici a) := by
        refine MeasureTheory.IntegrableOn.congr_fun
          ((hanchor_forcing_integrable z).mono_set (fun _ ht => hta.le.trans ht))
          ?_ measurableSet_Ici
        intro t _
        change Gamma t0 γ t * F t = (Gamma t0 γ t / P₀ t) * (P₀ t * F t)
        field_simp [(hp₀ t).ne']
      obtain ⟨A, C, hAcont, hA, hA_bound⟩ :=
        anchor_majorant_integral P₀ J F u
          (fun t _ => hp₀ t)
          (fun t ht => div_nonneg (gamma_pos_local t0 γ hH0 (hta.le.trans ht)).le (hp₀ t).le)
          hPcont (fun t ht => hJder t ht.le)
          (fun T hT => (hP_AC T hT).mul (hAnchorDerivAC z a T hta.le hT))
          hJ_AC (by
            filter_upwards [hanchor_integrating_factor_le z hzmin] with t hd ht
            exact hd (hta.trans ht))
          hF_nonneg hF_loc hF_weighted
      have hA_int : MeasureTheory.IntegrableOn A (Set.Ici a) :=
        integrableOn_Ici_of_nonneg_compact_integral_bound_local
          hAcont (fun t ht => (hA t ht).1) C hA_bound
      obtain ⟨l, hl⟩ := tendsto_of_nonneg_of_ac_deriv_le_integrable_local
        a (h x z) A
        (fun T R hT hTR => hAnchorAC z T R (hta.le.trans hT) hTR)
        (Eventually.of_forall fun t ht => by
          rw [(hanchor_distance_deriv z t (hta.trans ht)).deriv]
          exact (hA t ht.le).2)
        (fun t _ => by unfold h; positivity)
        (fun t ht => (hA t ht).1) hA_int
      refine ⟨Real.sqrt (2 * l), ?_⟩
      have hlimit := (Real.continuous_sqrt.tendsto (2 * l)).comp (hl.const_mul 2)
      apply hlimit.congr'
      filter_upwards with t
      change Real.sqrt (2 * h x z t) = ‖x t - z‖
      rw [show 2 * h x z t = ‖x t - z‖ ^ 2 by unfold h; ring,
        Real.sqrt_sq (norm_nonneg _)]) hcluster
    exact ⟨z, hz,
      (weakConvergence_iff_forall_tendsto_inner_right x z).2 hweak⟩
  · intro hInv
    rcases hKlim with ⟨L, hKlim⟩
    have hGW_int : MeasureTheory.IntegrableOn
        (fun t => Gamma t0 γ t * W β Φ m x v t) (Set.Ici t0) := by
      have hsum := hkin.const_mul (1 / 2) |>.add hP_int'
      refine MeasureTheory.IntegrableOn.congr_fun hsum ?_ measurableSet_Ici
      intro t ht
      simp only [P, Pi.add_apply]
      unfold W
      ring
    have hGW_nonneg : ∀ t, t0 ≤ t → 0 ≤ Gamma t0 γ t * W β Φ m x v t := by
      intro t ht
      exact mul_nonneg (gamma_pos_local t0 γ hH0 ht).le (hW_nonneg t ht)
    have hL_nonneg : 0 ≤ L := by
      apply ge_of_tendsto hKlim
      filter_upwards [eventually_ge_atTop t0] with t ht
      exact hK_nonneg t ht
    have hLzero : L = 0 := by
      by_contra hLne
      have hLpos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hLne)
      have hnear : ∀ᶠ t in atTop, L / 2 < K t :=
        hKlim.eventually (lt_mem_nhds (by linarith))
      rcases Filter.eventually_atTop.mp hnear with ⟨S0, hS0⟩
      let S : ℝ := max t0 S0
      have hS : ∀ t, S ≤ t → L / 2 ≤ K t := by
        intro t ht
        exact (hS0 t ((le_max_right t0 S0).trans ht)).le
      have hinv_cont : ContinuousOn (fun t => (Gamma t0 γ t)⁻¹) (Set.Ici t0) := by
        intro t ht
        exact (hGamma_cont t ht).inv₀ (ne_of_gt (gamma_pos_local t0 γ hH0 ht))
      have hdom : ∀ t, S ≤ t → (L / 2) * (Gamma t0 γ t)⁻¹ ≤
          Gamma t0 γ t * W β Φ m x v t := by
        intro t ht
        have ht0 : t0 ≤ t := (le_max_left t0 S0).trans (show max t0 S0 ≤ t from ht)
        have hGpos : 0 < Gamma t0 γ t := gamma_pos_local t0 γ hH0 ht0
        have hmul := mul_le_mul_of_nonneg_right (hS t ht) (inv_nonneg.mpr hGpos.le)
        have hrewrite : K t * (Gamma t0 γ t)⁻¹ =
            Gamma t0 γ t * W β Φ m x v t := by
          dsimp [K]
          field_simp [ne_of_gt hGpos]
        simpa [hrewrite] using hmul
      have hInt : MeasureTheory.IntegrableOn (fun t => (Gamma t0 γ t)⁻¹)
          (Set.Ici t0) :=
        integrableOn_Ici_of_tail_lower_bound_local
          (fun t => (Gamma t0 γ t)⁻¹) (fun t => Gamma t0 γ t * W β Φ m x v t)
          (le_max_left t0 S0) (by linarith)
          (hinv_cont.mono (by intro t ht; exact ht.1))
          (hinv_cont.mono (Set.Ici_subset_Ici.mpr (le_max_left t0 S0)))
          (fun t ht => inv_nonneg.mpr (gamma_pos_local t0 γ hH0 ht).le)
          (fun t ht => hGW_nonneg t ((le_max_left t0 S0).trans ht))
          (hGW_int.mono_set (Set.Ici_subset_Ici.mpr (le_max_left t0 S0))) hdom
      exact hInv hInt
    have hKzero : Tendsto K atTop (nhds 0) := by simpa [hLzero] using hKlim
    have hgapprod : Tendsto (fun t => β t * Gamma t0 γ t ^ 2 * (Φ (x t) - m))
        atTop (nhds 0) := by
      apply squeeze_zero'
      · filter_upwards [eventually_ge_atTop t0] with t ht
        exact mul_nonneg (mul_nonneg (hβ t ht).le (sq_nonneg _)) (hgap t)
      · filter_upwards [eventually_ge_atTop t0] with t ht
        have hmain : 0 ≤ (1 / 2) * ‖v t‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        have hterm : β t * (Φ (x t) - m) ≤
            (1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m) := le_add_of_nonneg_left hmain
        have hmul := mul_le_mul_of_nonneg_left hterm (sq_nonneg (Gamma t0 γ t))
        convert hmul using 1 <;> dsimp [K] <;> ring
      · exact hKzero
    have hvelsq : Tendsto (fun t => (Gamma t0 γ t * ‖v t‖) ^ 2) atTop (nhds 0) := by
      have hbound : ∀ᶠ t in atTop, (Gamma t0 γ t * ‖v t‖) ^ 2 ≤ 2 * K t := by
        filter_upwards [eventually_ge_atTop t0] with t ht
        have hbg : 0 ≤ β t * (Φ (x t) - m) := mul_nonneg (hβ t ht).le (hgap t)
        change (Gamma t0 γ t * ‖v t‖) ^ 2 ≤
          2 * (Gamma t0 γ t ^ 2 * ((1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m)))
        nlinarith
      apply squeeze_zero'
      · exact Filter.Eventually.of_forall fun t => sq_nonneg _
      · exact hbound
      · simpa using hKzero.const_mul 2
    have hvelprod : Tendsto (fun t => Gamma t0 γ t * ‖v t‖) atTop (nhds 0) := by
      have hsqrt : Tendsto (fun t => Real.sqrt ((Gamma t0 γ t * ‖v t‖) ^ 2)) atTop (nhds 0) := by
        simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hvelsq)
      apply hsqrt.congr'
      filter_upwards [eventually_ge_atTop t0] with t ht
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
      exact mul_nonneg (gamma_pos_local t0 γ hH0 ht).le (norm_nonneg _)
    constructor
    · have hden_ne : ∀ᶠ t in atTop, (β t * Gamma t0 γ t ^ 2)⁻¹ = 0 → Φ (x t) - m = 0 := by
        filter_upwards [eventually_ge_atTop t0] with t ht hzero
        have hne : β t * Gamma t0 γ t ^ 2 ≠ 0 :=
          mul_ne_zero (ne_of_gt (hβ t ht)) (pow_ne_zero _ (ne_of_gt (gamma_pos_local t0 γ hH0 ht)))
        exact False.elim (hne (inv_eq_zero.mp hzero))
      refine (Asymptotics.isLittleO_iff_tendsto' hden_ne).2 ?_
      apply hgapprod.congr'
      filter_upwards [eventually_ge_atTop t0] with t ht
      field_simp [ne_of_gt (hβ t ht), ne_of_gt (gamma_pos_local t0 γ hH0 ht)]
    · have hden_ne : ∀ᶠ t in atTop, (Gamma t0 γ t)⁻¹ = 0 → ‖v t‖ = 0 := by
        filter_upwards [eventually_ge_atTop t0] with t ht hzero
        exact False.elim ((ne_of_gt (gamma_pos_local t0 γ hH0 ht)) (inv_eq_zero.mp hzero))
      refine (Asymptotics.isLittleO_iff_tendsto' hden_ne).2 ?_
      apply hvelprod.congr'
      filter_upwards [eventually_ge_atTop t0] with t ht
      field_simp [ne_of_gt (gamma_pos_local t0 γ hH0 ht)]

/-- The conditional weak convergence and little-oh rates of the perturbed system. -/
theorem theorem_4_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v g : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z)
    (hβcont : ContinuousOn β (Set.Ici t0)) (hγcont : ContinuousOn γ (Set.Ici t0))
    (hβ : ∀ t ≥ t0, 0 < β t) (hγ : ∀ t ≥ t0, 0 ≤ γ t) (hH0 : H0 t0 γ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvAC : ∀ a b, t0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval v a b)
    (hvdiff : ∀ᵐ t : ℝ, t0 < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t)
    (hgloc : ∀ R, MeasureTheory.IntegrableOn g (Set.Icc t0 R))
    (hplus : ∃ t1 ≥ t0, ∃ ρ > 0, ∀ t ≥ t1, ∃ dβ : ℝ,
      HasDerivWithinAt β dβ (Set.Ici t0) t ∧
        Gamma t0 γ t * dβ + β t * (2 * γ t * Gamma t0 γ t - 3) ≤ -ρ * β t)
    (hg : Hg t0 γ g) :
    (Tendsto (fun t => Φ (x t) - m) atTop (nhds 0) →
      ∃ z, (∀ y, Φ z ≤ Φ y) ∧
        Tendsto (fun t => toWeakSpace ℝ H (x t)) atTop (nhds (toWeakSpace ℝ H z))) ∧
    (¬ MeasureTheory.IntegrableOn (fun t => (Gamma t0 γ t)⁻¹) (Set.Ici t0) →
      (fun t => Φ (x t) - m) =o[atTop] (fun t => (β t * Gamma t0 γ t ^ 2)⁻¹) ∧
      (fun t => ‖v t‖) =o[atTop] (fun t => (Gamma t0 γ t)⁻¹)) := by
  obtain ⟨t1, ht1, ρ, hρ, hstrict⟩ := hplus
  let T : ℝ := t1 + 1
  have ht1T : t1 ≤ T := by dsimp [T]; linarith
  have ht0T : t0 < T := by dsimp [T]; linarith
  have hsub : Set.Ici T ⊆ Set.Ici t0 := Set.Ici_subset_Ici.mpr ht0T.le
  have hγint (a b : ℝ) (ha : t0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable γ MeasureTheory.volume a b :=
    (hγcont.mono (show Set.Icc a b ⊆ Set.Ici t0 from fun _ hs =>
      ha.trans hs.1)).intervalIntegrable_of_Icc hab
  have hγeq (t : ℝ) (ht : T ≤ t) : Gamma t0 γ t = Gamma T γ t :=
    Gamma_origin_independent t0 T γ t (ht0T.le.trans ht) ht
      (hγint t0 T le_rfl ht0T.le) (fun u hu => hγint T u ht0T.le (ht.trans hu))
  have hH0T : H0 T γ := by
    have h0 : MeasureTheory.IntegrableOn (fun t => p t0 γ T * (p t0 γ t)⁻¹) (Set.Ici T) :=
      (hH0.mono_set hsub).const_mul (p t0 γ T)
    refine h0.congr_fun ?_ measurableSet_Ici
    intro t ht
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hγint t0 T le_rfl ht0T.le) (hγint T t ht0T.le ht)
    have hp : p t0 γ t = p t0 γ T * p T γ t := by
      unfold p
      rw [← hadd, Real.exp_add]
    change p t0 γ T * (p t0 γ t)⁻¹ = (p T γ t)⁻¹
    have hp_ne : p t0 γ T ≠ 0 := Real.exp_ne_zero _
    rw [hp, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
  have hvACT (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval v a b := hvAC a b (hsub ha) hab
  have hvT : ∀ᵐ t : ℝ, T < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t :=
    hvdiff.mono fun _ hv ht => hv (ht0T.trans ht)
  have hdβ (t : ℝ) (ht : T ≤ t) : HasDerivAt β (deriv β t) t := by
    obtain ⟨d, hd, _⟩ := hstrict t (ht1T.trans ht)
    have ha := hd.hasDerivAt (Ici_mem_nhds (ht0T.trans_le ht))
    rwa [ha.deriv]
  have hstrictT (t : ℝ) (ht : T ≤ t) :
      Gamma T γ t * deriv β t + β t * (2 * γ t * Gamma T γ t - 3) ≤ -ρ * β t := by
    obtain ⟨d, hd, hineq⟩ := hstrict t (ht1T.trans ht)
    rw [← hγeq t ht, (hd.hasDerivAt (Ici_mem_nhds (ht0T.trans_le ht))).deriv]
    exact hineq
  have hbaseT : HGammaBeta T γ β := by
    intro t ht
    have hh := hstrictT t ht
    have hsign := mul_nonneg hρ.le (hβ t (hsub ht)).le
    nlinarith only [hh, hsign]
  have hplusT : ∃ s ≥ T, ∃ r > 0, ∀ t ≥ s, ∃ d : ℝ,
      HasDerivWithinAt β d (Set.Ici T) t ∧
        Gamma T γ t * d + β t * (2 * γ t * Gamma T γ t - 3) ≤ -r * β t :=
    ⟨T, le_rfl, ρ, hρ, fun t ht => ⟨deriv β t, (hdβ t ht).hasDerivWithinAt, hstrictT t ht⟩⟩
  have hgT : Hg T γ g := by
    refine ⟨hH0T, (hg.2.mono_set hsub).congr_fun ?_ measurableSet_Ici⟩
    intro t ht
    change Gamma t0 γ t * ‖g t‖ = Gamma T γ t * ‖g t‖
    rw [hγeq t ht]
  have htail := theorem_4_2_on_tail T γ β Φ gradΦ m x v g hconvex hC1 hmin
    (hβcont.mono hsub) (hγcont.mono hsub) (fun t ht => hβ t (hsub ht))
    (fun t ht => hγ t (hsub ht)) hH0T hgrad hdβ
    (fun t ht => (hxdiff t (hsub ht)).mono hsub) hvACT hvT
    (fun R => (hgloc R).mono_set (fun t ht => ⟨hsub ht.1, ht.2⟩))
    hbaseT hplusT hgT
  refine ⟨htail.1, ?_⟩
  intro hdiv
  have hdivT : ¬ MeasureTheory.IntegrableOn (fun t => (Gamma T γ t)⁻¹) (Set.Ici T) := by
    intro hf
    have hf' : MeasureTheory.IntegrableOn (fun t => (Gamma t0 γ t)⁻¹) (Set.Ici T) :=
      hf.congr_fun (fun t ht => by rw [hγeq t ht]) measurableSet_Ici
    have hc : ContinuousOn (fun t => (Gamma t0 γ t)⁻¹) (Set.Icc t0 T) := by
      intro t ht
      exact ((Gamma_hasDerivWithinAt t0 γ hγcont hH0 t ht.1).continuousWithinAt.mono
        Set.Icc_subset_Ici_self).inv₀ (gamma_pos_local t0 γ hH0 ht.1).ne'
    apply hdiv
    rw [← Set.Icc_union_Ici_eq_Ici ht0T.le]
    exact hc.integrableOn_Icc.union hf'
  have hgap : (fun t => (β t * Gamma T γ t ^ 2)⁻¹) =ᶠ[atTop]
      fun t => (β t * Gamma t0 γ t ^ 2)⁻¹ := by
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [hγeq t ht]
  have hvel : (fun t => (Gamma T γ t)⁻¹) =ᶠ[atTop] fun t => (Gamma t0 γ t)⁻¹ := by
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [hγeq t ht]
  exact ⟨(htail.2 hdivT).1.congr' EventuallyEq.rfl hgap,
    (htail.2 hdivT).2.congr' EventuallyEq.rfl hvel⟩

end AttouchChbaniRiahi2019
