import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_3
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_4
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_7
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_thm_2
import Foundation.Differentiation.ODE
import Foundation.Differentiation.MoreauGradient
import Foundation.Hilbert.WeakConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib

open scoped InnerProductSpace Interval NNReal Topology BoundedContinuousFunction
open ERealFunction Filter IsUnifLocDoublingMeasure MeasureTheory Set

namespace Attouch2019

/-- A strong solution of (A.1) on the forward time ray. At the initial time the
position derivative is one-sided. The acceleration and inclusion hold almost everywhere. -/
structure IsHeavyBallDryFrictionSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (subd : H → Set H) (grad : H → H) (γ : ℝ → ℝ) (t₀ : ℝ)
    (x v : ℝ → H) : Prop where
  position_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t
  velocity_ac : ∀ T > t₀, AbsolutelyContinuousOnInterval v t₀ T
  dynamics : ∀ᵐ t ∂volume.restrict (Ioi t₀), ∃ a,
    HasDerivAt v a t ∧ ∃ p ∈ subd (v t), a + γ t • v t + p + grad (x t) = 0


private theorem real_subgradient_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (v p : H) :
    p ∈ subdifferential φ v ↔ ∀ y, ⟪y - v, p⟫_ℝ + φ v ≤ φ y := by
  constructor
  · intro hp y
    have h := hp y
    change (⟪y - v, p⟫_ℝ : EReal) + (φ v : EReal) ≤ (φ y : EReal) at h
    exact_mod_cast h
  · intro h y
    change (⟪y - v, p⟫_ℝ : EReal) + (φ v : EReal) ≤ (φ y : EReal)
    exact_mod_cast h y

private theorem dry_friction_inner_lower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {v p q : H} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball q (2 * r) ⊆ subdifferential φ 0)
    (hp : p ∈ subdifferential φ v) :
    r * ‖v‖ ≤ ⟪v, p - q⟫_ℝ := by
  by_cases hv : v = 0
  · simp [hv]
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := (r / ‖v‖) • v
  have hu : ‖u‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hnorm), div_mul_cancel₀ _ hnorm.ne']
  have hmem : q + u ∈ subdifferential φ 0 := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hu]
    linarith)
  have hp0 := (real_subgradient_iff φ v p).mp hp 0
  have hqv := (real_subgradient_iff φ 0 (q + u)).mp hmem v
  simp only [zero_sub, inner_neg_left] at hp0
  simp only [sub_zero, inner_add_right] at hqv
  have hui : ⟪v, u⟫_ℝ = r * ‖v‖ := by
    change ⟪v, (r / ‖v‖) • v⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      div_mul_cancel₀ _ hnorm.ne']
  rw [hui] at hqv
  rw [inner_sub_right]
  linarith


private theorem ac_of_dist_bound {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {g : ℝ → Y} {a b C : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hC : 0 ≤ C)
    (h : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, dist (g s) (g t) ≤ C * dist (f s) (f t)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hf (ε / (C + 1)) (by positivity)
  refine ⟨δ, hδ, fun (n, I) hI hsum => ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, C * dist (f (I i).1) (f (I i).2) :=
      Finset.sum_le_sum fun i hi => h _ (hI.1 i hi).1 _ (hI.1 i hi).2
    _ ≤ C * (ε / (C + 1)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsmall _ hI hsum).le hC
    _ < (C + 1) * (ε / (C + 1)) := by gcongr; linarith
    _ = ε := by field_simp

private theorem ac_norm_of_ac {H : Type*} [NormedAddCommGroup H] {v : ℝ → H} {s t : ℝ}
    (hv : AbsolutelyContinuousOnInterval v s t) :
    AbsolutelyContinuousOnInterval (fun τ => ‖v τ‖) s t :=
  ac_of_dist_bound hv zero_le_one fun a _ b _ => by
    rw [one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_norm_sub_norm_le _ _

private theorem ac_on_subinterval {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {t₀ : ℝ}
    (hf : ∀ T > t₀, AbsolutelyContinuousOnInterval f t₀ T)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) : AbsolutelyContinuousOnInterval f s t := by
  have hT : t₀ < t + 1 := by linarith
  apply (hf (t + 1) hT).mono
  rw [uIcc_of_le hst, uIcc_of_le hT.le]
  exact Icc_subset_Icc hs (by linarith)

private theorem antitone_of_ae_nonpos {F : ℝ → ℝ} {a : ℝ}
    (hAC : ∀ T > a, AbsolutelyContinuousOnInterval F a T)
    (hF : ∀ᵐ t ∂volume.restrict (Ioi a), deriv F t ≤ 0) :
    AntitoneOn F (Ici a) := by
  intro s hs t ht hst
  have hsub : Icc s t ⊆ Ici a := fun _ hu => hs.trans hu.1
  rw [restrict_Ioi_eq_restrict_Ici] at hF
  exact ac_nonincreasing_of_ae_deriv_nonpos hst (ac_on_subinterval hAC hs hst)
    (ae_restrict_of_ae_restrict_of_subset hsub hF) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst

private theorem ac_of_continuous_derivative {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f v : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (v t) (Icc a b) t)
    (hv : ContinuousOn v (Icc a b)) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hLip := (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (C := K) hf
    (fun t ht => (hC t ht).trans (le_max_left _ _))
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
  rwa [uIcc_of_le hab]

private theorem velocity_continuousOn {H : Type*} [NormedAddCommGroup H]
    {v : ℝ → H} {t₀ : ℝ} (hv : ∀ T > t₀, AbsolutelyContinuousOnInterval v t₀ T) :
    ContinuousOn v (Ici t₀) := by
  intro t ht
  have hT : t₀ < t + 1 := by linarith [mem_Ici.mp ht]
  have h := (hv (t + 1) hT).continuousOn
  rw [uIcc_of_le hT.le] at h
  exact (h t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith))))

private def IsDryFrictionVelocity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (subd : H → Set H) (γ : ℝ → ℝ) (t₀ : ℝ)
    (g v : ℝ → H) : Prop :=
  (∀ T > t₀, AbsolutelyContinuousOnInterval v t₀ T) ∧
    ∀ᵐ t ∂volume.restrict (Ioi t₀), ∃ a,
      HasDerivAt v a t ∧ ∃ p ∈ subd (v t), a + γ t • v t + p = g t

private theorem dry_friction_global_lipschitz_ode {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (F : ℝ → H → H) (a : ℝ) (z₀ : H) (K : ℝ≥0)
    (hF : Continuous (fun p : ℝ × H => F p.1 p.2))
    (hLip : ∀ t, LipschitzWith K (F t)) :
    ∃ z : ℝ → H, z a = z₀ ∧ ∀ t ≥ a, HasDerivAt z (F t (z t)) t := by
  have hL (t : ℝ) (x y : H) : ‖F t x - F t y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using (hLip t).dist_le_mul x y
  have hlocal : IsUniformLocallyLipschitzInState_nonautonomous F := by
    intro t x
    exact ⟨univ, univ_mem, univ, univ_mem, K, K.coe_nonneg, fun s _ y _ z _ => hL s y z⟩
  obtain ⟨Tmax, z, hz, _, hext⟩ := locallyLipschitz_ode_continuation_nonautonomous F a z₀ hF hlocal
  have htop : Tmax = ⊤ := by
    induction Tmax using WithTop.recTopCoe with
    | top => rfl
    | coe T =>
      have haT : a < T := by simpa using hz.1
      have hder (t : ℝ) (hat : a ≤ t) (htT : t < T) : HasDerivAt z (F t (z t)) t :=
        hz.2.2.1 t hat (WithTop.coe_lt_coe.mpr htT)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hF.comp (continuous_id.prodMk continuous_const)).continuousOn :
          ContinuousOn (fun t : ℝ => F t 0) (Icc a T))
      have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, haT.le⟩)
      have hgrowth (t : ℝ) (hat : a ≤ t) (htT : t < T) :
          ‖F t (z t)‖ ≤ (K : ℝ) * ‖z t‖ + M := by
        calc
          ‖F t (z t)‖ ≤ ‖F t (z t) - F t 0‖ + ‖F t 0‖ := norm_le_norm_sub_add _ _
          _ ≤ _ := add_le_add (by simpa using hL t (z t) 0) (hM t ⟨hat, htT.le⟩)
      let C := gronwallBound ‖z₀‖ K M (T - a)
      have hbound (t : ℝ) (hat : a ≤ t) (htT : t < T) : ‖z t‖ ≤ C := by
        have hc : ContinuousOn z (Icc a t) :=
          fun s hs => (hder s hs.1 (hs.2.trans_lt htT)).continuousAt.continuousWithinAt
        have hd : ∀ s ∈ Ico a t, HasDerivWithinAt z (F s (z s)) (Ici s) s :=
          fun s hs => (hder s hs.1 (hs.2.trans htT)).hasDerivWithinAt
        have hh := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
          (le_of_eq (congrArg norm hz.2.1)) (fun s hs => hgrowth s hs.1 (hs.2.trans htT))
          t (right_mem_Icc.mpr hat)
        exact hh.trans (gronwallBound_mono (norm_nonneg _) hM₀ K.coe_nonneg (by linarith))
      have hC : 0 ≤ C := (norm_nonneg _).trans (hbound a le_rfl haT)
      obtain ⟨l, hl⟩ := tendsto_at_right_of_norm_deriv_le haT
        (add_nonneg (mul_nonneg K.coe_nonneg hC) hM₀) hder
        (fun t hat htT => (hgrowth t hat htT).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left (hbound t hat htT) K.coe_nonneg) M))
      have hleft : Tendsto z (nhdsWithin T {t : ℝ | a ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)})
          (nhds l) := by simpa [Ico] using hl
      obtain ⟨S, hTS, w, hw, hzw⟩ := hext T rfl l hleft
      have hsub := hz.2.2.2 (Ico a S) w ordConnected_Ico ⟨le_rfl, haT.trans hTS⟩
        (fun t ht => hw t ht.1 ht.2)
        (fun t ht => ⟨ht.1, (WithTop.coe_lt_coe.mp ht.2).trans hTS⟩)
        (fun t ht htT => (hzw t ht (WithTop.coe_lt_coe.mp htT)).symm)
      have hbad := (hsub (show T ∈ Ico a S ∩ Ici a from ⟨⟨haT.le, hTS⟩, haT.le⟩)).2
      exact (lt_irrefl _ hbad).elim
  exact ⟨z, hz.2.1, fun t ht => hz.2.2.1 t ht (htop ▸ WithTop.coe_lt_top t)⟩

/-- The integrating factor turns the regularized equation into a continuous ODE.
Its state Lipschitz constant is unchanged because the two scalar factors cancel. -/
private theorem dry_friction_regularized_velocity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → ℝ} {t₀ : ℝ} (hγ : ∀ T > t₀, IntegrableOn γ (Icc t₀ T))
    (g : ℝ → H) (hg : Continuous g) (v₀ : H)
    (A : H → H) {K : ℝ≥0} (hA : LipschitzWith K A) :
    ∃ v : ℝ → H, v t₀ = v₀ ∧ (∀ T > t₀, AbsolutelyContinuousOnInterval v t₀ T) ∧
      ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt v (g t - γ t • v t - A (v t)) t := by
  let γ₀ := (Ici t₀).indicator γ
  have hγ₀ (a b : ℝ) : IntervalIntegrable γ₀ volume a b := by
    rw [intervalIntegrable_iff', integrableOn_indicator_iff measurableSet_Ici]
    refine (hγ (max t₀ (max a b) + 1) (by linarith [le_max_left t₀ (max a b)])).mono_set ?_
    intro t ht
    exact ⟨ht.1, by linarith [show t ≤ max a b from ht.2.2, le_max_right t₀ (max a b)]⟩
  have hγloc : LocallyIntegrable γ₀ volume := by
    rw [locallyIntegrable_iff]
    intro S hS
    obtain ⟨a, ha⟩ := hS.bddBelow
    obtain ⟨b, hb⟩ := hS.bddAbove
    exact ((intervalIntegrable_iff' (f := γ₀) (μ := volume) (a := a) (b := b)).mp (hγ₀ a b)).mono_set
      (fun t ht => Icc_subset_uIcc ⟨ha ht, hb ht⟩)
  let Γ : ℝ → ℝ := fun t => ∫ s in t₀..t, γ₀ s
  have hΓ : Continuous Γ := intervalIntegral.continuous_primitive hγ₀ t₀
  let w : ℝ → ℝ := fun t => Real.exp (Γ t)
  let u : ℝ → ℝ := fun t => Real.exp (-Γ t)
  have hw : Continuous w := Real.continuous_exp.comp hΓ
  have hu : Continuous u := Real.continuous_exp.comp hΓ.neg
  have hwu (t : ℝ) : w t * u t = 1 := by simp [w, u, ← Real.exp_add]
  have huel (t : ℝ) : 0 < u t := Real.exp_pos _
  have hwel (t : ℝ) : 0 < w t := Real.exp_pos _
  let F : ℝ → H → H := fun t z => w t • (g t - A (u t • z))
  have hF : Continuous (fun p : ℝ × H => F p.1 p.2) :=
    (hw.comp continuous_fst).smul ((hg.comp continuous_fst).sub
      (hA.continuous.comp ((hu.comp continuous_fst).smul continuous_snd)))
  have hFL (t : ℝ) : LipschitzWith K (F t) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := (hA.dist_le_mul (u t • y) (u t • x))
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (huel t).le,
      norm_sub_rev y x] at h
    rw [dist_eq_norm, show F t x - F t y = w t • (A (u t • y) - A (u t • x)) by
      dsimp [F]
      rw [← smul_sub]
      congr 1
      abel, norm_smul, Real.norm_of_nonneg (hwel t).le, dist_eq_norm]
    calc
      _ ≤ w t * (K * (u t * ‖x - y‖)) := mul_le_mul_of_nonneg_left h (hwel t).le
      _ = _ := by rw [show w t * (↑K * (u t * ‖x - y‖)) =
        (w t * u t) * (↑K * ‖x - y‖) by ring, hwu t, one_mul]
  obtain ⟨z, hz₀, hz⟩ := dry_friction_global_lipschitz_ode F t₀ v₀ K hF hFL
  let v : ℝ → H := fun t => u t • z t
  refine ⟨v, by simp [v, u, Γ, hz₀], ?_, ?_⟩
  · intro T hT
    have hzAC : AbsolutelyContinuousOnInterval z t₀ T :=
      ac_of_continuous_derivative hT.le (fun s hs => (hz s hs.1).hasDerivWithinAt)
        (hF.comp_continuousOn (continuousOn_id.prodMk
          (fun s hs => (hz s hs.1).continuousAt.continuousWithinAt)))
    have hΓAC := (hγ₀ t₀ T).absolutelyContinuousOnInterval_intervalIntegral
      (show t₀ ∈ uIcc t₀ T from left_mem_uIcc)
    obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (f := fun t => -Γ t) hΓ.neg.continuousOn
    have hdom (s : ℝ) (hs : s ∈ uIcc t₀ T) : -Γ s ∈ Icc (-B) B := by
      have hh := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB s hs)
      exact hh
    have hExp : LipschitzOnWith (Real.toNNReal (Real.exp B)) Real.exp (Icc (-B) B) := by
      apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      · exact fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
      · intro x hx
        apply NNReal.coe_le_coe.mp
        rw [coe_nnnorm, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.coe_toNNReal _ (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr hx.2
    have huAC : AbsolutelyContinuousOnInterval u t₀ T :=
      ac_of_dist_bound (f := fun t => -Γ t) hΓAC.neg (Real.toNNReal (Real.exp B)).coe_nonneg
        fun s hs t ht => hExp.dist_le_mul _ (hdom s hs) _ (hdom t ht)
    exact huAC.smul hzAC
  · have hder : ∀ᵐ t ∂volume.restrict (Ioi t₀), ∀ c,
        HasDerivAt (fun b => ∫ s in c..b, γ₀ s) (γ₀ t) t :=
      ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hγloc)
    filter_upwards [hder, ae_restrict_mem measurableSet_Ioi] with t ht ht₀
    change t₀ < t at ht₀
    have hΓt : HasDerivAt Γ (γ t) t := by
      simpa only [γ₀, indicator_of_mem (show t ∈ Ici t₀ from ht₀.le)] using ht t₀
    have hv := hΓt.neg.exp.smul (hz t ht₀.le)
    change HasDerivAt v (u t • F t (z t) + (u t * -γ t) • z t) t at hv
    have hwu' : u t * w t = 1 := by rw [mul_comm, hwu]
    have heq : u t • F t (z t) + (u t * -γ t) • z t = g t - γ t • v t - A (v t) := by
      change u t • (w t • (g t - A (v t))) + (u t * -γ t) • z t = _
      rw [smul_smul, hwu', one_smul, mul_neg, neg_smul, mul_comm (u t) (γ t), ← smul_smul]
      dsimp [v]
      abel
    exact heq ▸ hv

private theorem dry_friction_subgradient_monotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {x y p q : H}
    (hp : p ∈ subdifferential φ x) (hq : q ∈ subdifferential φ y) :
    0 ≤ ⟪x - y, p - q⟫_ℝ := by
  have hp' := (real_subgradient_iff φ x p).mp hp y
  have hq' := (real_subgradient_iff φ y q).mp hq x
  rw [show y - x = -(x - y) by abel, inner_neg_left] at hp'
  rw [inner_sub_right]
  linarith

private theorem dry_friction_composition_ac {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {E : H → ℝ} {A : H → H} {K : ℝ≥0}
    (hgrad : ∀ x, HasGradientAt E (A x) x) (hL : LipschitzWith K A)
    {v : ℝ → H} {a b : ℝ} (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (E ∘ v) a b := by
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hv.continuousOn
  let C : ℝ≥0 := Real.toNNReal ((K : ℝ) * max R 0 + ‖A 0‖)
  have hdom (t : ℝ) (ht : t ∈ uIcc a b) : v t ∈ Metric.closedBall 0 (max R 0) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hR t ht).trans (le_max_left _ _)
  have hEL : LipschitzOnWith C E (Metric.closedBall 0 (max R 0)) := by
    apply (convex_closedBall (0 : H) (max R 0)).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (𝕜 := ℝ)
    · exact fun x _ => (hgrad x).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      apply NNReal.coe_le_coe.mp
      rw [coe_nnnorm, LinearIsometryEquiv.norm_map, show (C : ℝ) = ↑K * max R 0 + ‖A 0‖ by
        exact Real.coe_toNNReal _ (by positivity)]
      have hh : ‖A x - A 0‖ ≤ (K : ℝ) * ‖x‖ := by
        simpa only [dist_eq_norm, sub_zero] using hL.dist_le_mul x 0
      have hx' : ‖x‖ ≤ max R 0 := by simpa using hx
      exact (norm_le_norm_sub_add _ _).trans
        (add_le_add (hh.trans (mul_le_mul_of_nonneg_left hx' K.coe_nonneg)) le_rfl)
  exact ac_of_dist_bound hv C.coe_nonneg fun s hs t ht =>
    hEL.dist_le_mul _ (hdom s hs) _ (hdom t ht)

private theorem dry_friction_integral_bound {a b : ℝ} (hab : a ≤ b)
    {E d : ℝ → ℝ} (hE : AbsolutelyContinuousOnInterval E a b)
    (hd : IntervalIntegrable d volume a b)
    (hle : ∀ᵐ t ∂volume.restrict (Icc a b), deriv E t ≤ d t) :
    E b - E a ≤ ∫ t in a..b, d t := by
  have h := intervalIntegral.integral_mono_ae_restrict hab hE.intervalIntegrable_deriv hd hle
  rwa [hE.integral_deriv_eq_sub] at h

/-- The Moreau energy controls the squared norm of the regularized subgradient.
Nonnegative damping contributes a dissipative term even for a merely integrable coefficient. -/
private theorem dry_friction_moreau_dissipation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : H → ℝ} {A : H → H} {g v : ℝ → H} {γ : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0}
    (hab : a < b) (hγ : ∀ t ∈ Ici a, 0 ≤ γ t) (hg : Continuous g)
    (hgrad : ∀ x, HasGradientAt E (A x) x) (hL : LipschitzWith K A)
    (hnonneg : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (heq : ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt v (g t - γ t • v t - A (v t)) t) :
    (∫ t in a..b, ‖A (v t)‖ ^ 2) ≤
      2 * (E (v a) - E (v b)) + ∫ t in a..b, ‖g t‖ ^ 2 := by
  have hvC : ContinuousOn v (Icc a b) := by simpa only [uIcc_of_le hab.le] using hv.continuousOn
  have hAint := ((hL.continuous.comp_continuousOn hvC).norm.pow 2).intervalIntegrable_of_Icc
    (μ := volume) hab.le
  have hgint := (hg.norm.pow 2).intervalIntegrable (μ := volume) a b
  have hE := dry_friction_composition_ac hgrad hL hv
  have hEq := heq
  rw [restrict_Ioi_eq_restrict_Ici] at hEq
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv (E ∘ v) t ≤ (‖g t‖ ^ 2 - ‖A (v t)‖ ^ 2) / 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ ht => ht.1) hEq,
      ae_restrict_mem measurableSet_Icc] with t ht htab
    have hd := (hgrad (v t)).hasFDerivAt.comp_hasDerivAt t ht
    rw [hd.deriv, InnerProductSpace.toDual_apply_apply, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith only [real_inner_le_norm (A (v t)) (g t), sq_nonneg (‖A (v t)‖ - ‖g t‖),
      mul_nonneg (hγ t htab.1) (hnonneg (v t))]
  have hdiff := (hgint.sub hAint).div_const 2
  have h := dry_friction_integral_bound hab.le hE hdiff hderiv
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hgint hAint] at h
  change E (v b) - E (v a) ≤ ((∫ t in a..b, ‖g t‖ ^ 2) - ∫ t in a..b, ‖A (v t)‖ ^ 2) / 2 at h
  linarith

private theorem dry_friction_regularized_comparison {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {p q g v w : ℝ → H} {γ : ℝ → ℝ} {a b lam eta : ℝ}
    (hab : a < b) (hlam : 0 ≤ lam) (heta : 0 ≤ eta)
    (hγ : ∀ t ∈ Ici a, 0 ≤ γ t) (hinit : v a = w a)
    (hv : AbsolutelyContinuousOnInterval v a b) (hw : AbsolutelyContinuousOnInterval w a b)
    (hpC : ContinuousOn p (Icc a b)) (hqC : ContinuousOn q (Icc a b))
    (hp : ∀ t, p t ∈ subdifferential φ (v t - lam • p t))
    (hq : ∀ t, q t ∈ subdifferential φ (w t - eta • q t))
    (heqv : ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt v (g t - γ t • v t - p t) t)
    (heqw : ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt w (g t - γ t • w t - q t) t) :
    ‖v b - w b‖ ^ 2 ≤
      (lam + eta) * ((∫ t in a..b, ‖p t‖ ^ 2) + ∫ t in a..b, ‖q t‖ ^ 2) := by
  let E : ℝ → ℝ := fun t => ‖v t - w t‖ ^ 2 / 2
  have hn := ac_norm_of_ac (hv.fun_sub hw)
  have hE : AbsolutelyContinuousOnInterval E a b := by
    simpa [E, pow_two, div_eq_mul_inv, mul_comm] using (hn.fun_mul hn).const_mul (2⁻¹ : ℝ)
  have heq : ∀ᵐ t ∂volume.restrict (Ioi a),
      HasDerivAt v (g t - γ t • v t - p t) t ∧ HasDerivAt w (g t - γ t • w t - q t) t :=
    heqv.and heqw
  rw [restrict_Ioi_eq_restrict_Ici] at heq
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      deriv E t ≤ (lam + eta) / 2 * (‖p t‖ ^ 2 + ‖q t‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ ht => ht.1) heq,
      ae_restrict_mem measurableSet_Icc] with t ht htab
    have hd := (ht.1.sub ht.2).norm_sq.div_const 2
    have hvel : (g t - γ t • v t - p t) - (g t - γ t • w t - q t) =
        -(γ t • (v t - w t)) - (p t - q t) := by rw [smul_sub]; abel
    have hE' : HasDerivAt E ⟪v t - w t, -(γ t • (v t - w t)) - (p t - q t)⟫_ℝ t := by
      rw [← hvel]
      convert hd using 1
      simp only [Pi.sub_apply]
      ring
    rw [hE'.deriv, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hm := dry_friction_subgradient_monotone (hp t) (hq t)
    rw [show v t - lam • p t - (w t - eta • q t) = (v t - w t) - lam • p t + eta • q t by abel,
      inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_right (p t), inner_sub_right (q t), real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (q t) (p t)] at hm
    have hc : ⟪q t, p t⟫_ℝ ≤ (‖p t‖ ^ 2 + ‖q t‖ ^ 2) / 2 := by
      nlinarith only [real_inner_le_norm (q t) (p t), sq_nonneg (‖p t‖ - ‖q t‖)]
    have hmul := mul_le_mul_of_nonneg_left hc (add_nonneg hlam heta)
    nlinarith only [hm, hmul, mul_nonneg (hγ t htab.1) (sq_nonneg ‖v t - w t‖),
      mul_nonneg hlam (sq_nonneg ‖p t‖), mul_nonneg heta (sq_nonneg ‖q t‖)]
  have hpI := (hpC.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hqI := (hqC.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  have h := dry_friction_integral_bound hab.le hE ((hpI.add hqI).const_mul _) hderiv
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hpI hqI] at h
  dsimp [E] at h
  rw [hinit, sub_self, norm_zero] at h
  linarith

private theorem dry_friction_real_convex_gammaZero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : H → ℝ)
    (hcont : Continuous φ) (hconv : ConvexOn ℝ univ φ) :
    φ.toEReal ∈ Γ₀(H) := by
  rw [mem_gammaZero_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  · rw [Function.effectiveDomain_toEReal]
    exact univ_nonempty
  · rw [Function.effectiveDomain_toEReal]
  · intro x _ y _ c hc₀ hc₁
    have hreal : φ (c • x + (1 - c) • y) ≤ c * φ x + (1 - c) * φ y := by
      simpa [smul_eq_mul] using hconv.2 (mem_univ x) (mem_univ y)
        hc₀.le (sub_nonneg.mpr hc₁.le) (by ring)
    have hcast : ((φ (c • x + (1 - c) • y) : ℝ) : EReal) ≤
        ((c * φ x + (1 - c) * φ y : ℝ) : EReal) := by exact_mod_cast hreal
    simpa [Function.toEReal_apply, EReal.coe_mul, EReal.coe_add] using hcast

private theorem dry_friction_moreau_approximation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ}
    (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ) (hzero : 0 ∈ subdifferential φ 0)
    (param : PosReal) :
    ∃ (E : H → ℝ) (A : H → H) (K : ℝ≥0),
      (∀ x, HasGradientAt E (A x) x) ∧ LipschitzWith K A ∧
      (∀ x, A x ∈ subdifferential φ (x - (param : ℝ) • A x)) ∧
      (∀ x, φ 0 ≤ E x ∧ E x ≤ φ x) ∧ (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) := by
  let ψ := φ.toEReal
  have hψ : ψ ∈ Γ₀(H) := dry_friction_real_convex_gammaZero φ hcont hconv
  let J : H → H := Prox[param, ψ, hψ]
  let E : H → ℝ := fun x => (({}^[param] ψ) x).toReal
  let A : H → H := fun x => (param : ℝ)⁻¹ • (x - J x)
  have hgrad (x : H) : HasGradientAt E (A x) x :=
    moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero ψ param hψ x
  have hparam : 0 < (param : ℝ) := param.2
  have hmem (x : H) : A x ∈ subdifferential φ (J x) :=
    scaledProximityOperator_residual_mem hψ param x
  have hshift (x : H) : x - (param : ℝ) • A x = J x := by
    dsimp [A]
    rw [smul_smul, mul_inv_cancel₀ hparam.ne', one_smul]
    abel
  have hLip : LipschitzWith (Real.toNNReal ((param : ℝ)⁻¹)) A := by
    have h := lipschitzWith_inv_of_gradient_moreauEnvelope_toReal_of_mem_gammaZero ψ param hψ
    rw [gradient_moreauEnvelope_toReal_eq_inv_smul_sub_scaledProximityOperator_of_mem_gammaZero] at h
    exact h
  refine ⟨E, A, _, hgrad, hLip, fun x => by rw [hshift x]; exact hmem x, ?_, ?_⟩
  · intro x
    have he (y : H) : ({}^[param] ψ) y =
        ((φ (J y) + ‖y - J y‖ ^ 2 / (2 * (param : ℝ)) : ℝ) : EReal) := by
      rw [moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero ψ param hψ]
      change ((φ (J y) : ℝ) : EReal) +
        ((‖y - J y‖ ^ 2 / (2 * (param : ℝ)) : ℝ) : EReal) = _
      rw [EReal.coe_add]
    have hEval : E x = φ (J x) + ‖x - J x‖ ^ 2 / (2 * (param : ℝ)) := by
      simp only [E, he, EReal.toReal_coe]
    have hmin (y : H) : φ 0 ≤ φ y := by
      simpa using (real_subgradient_iff φ 0 0).mp hzero y
    refine ⟨(hmin (J x)).trans ?_, ?_⟩
    · rw [hEval]
      exact le_add_of_nonneg_right (by positivity)
    · have hupper : ({}^[param] ψ) x ≤ (φ x : EReal) := by
        rw [moreauEnvelope_apply]
        apply (iInf_le _ x).trans
        change ((φ x : ℝ) : EReal) + (((1 / (2 * (param : ℝ))) * ‖x - x‖ ^ 2 : ℝ) : EReal) ≤ _
        simp
      rw [he] at hupper
      rw [hEval]
      exact_mod_cast hupper
  · intro x
    have hm := dry_friction_subgradient_monotone (hmem x) hzero
    simp only [sub_zero] at hm
    rw [← hshift x, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hm
    rw [real_inner_comm]
    linarith [mul_nonneg hparam.le (sq_nonneg ‖A x‖)]

private theorem dry_friction_uniform_velocity_limit {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {p v : ℕ → ℝ → H} {g : ℝ → H} {γ : ℝ → ℝ} {a : ℝ} {v₀ : H}
    {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) (hlim : Tendsto lam atTop (nhds 0))
    (hγ : ∀ t ∈ Ici a, 0 ≤ γ t) (hinit : ∀ n, v n a = v₀)
    (hv : ∀ n T, a < T → AbsolutelyContinuousOnInterval (v n) a T)
    (hpC : ∀ n, ContinuousOn (p n) (Ici a))
    (hp : ∀ n t, p n t ∈ subdifferential φ (v n t - lam n • p n t))
    (heq : ∀ n, ∀ᵐ t ∂volume.restrict (Ioi a),
      HasDerivAt (v n) (g t - γ t • v n t - p n t) t)
    (hbound : ∀ T > a, ∃ C ≥ 0, ∀ n, (∫ t in a..T, ‖p n t‖ ^ 2) ≤ C) :
    ∃ u : ℝ → H, u a = v₀ ∧ ContinuousOn u (Ici a) ∧
      ∀ T > a, TendstoUniformlyOn v u atTop (Icc a T) := by
  classical
  have hC (T : ℝ) (hT : a < T) :
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc a T,
        dist (v m t) (v n t) < ε := by
    obtain ⟨C, hC₀, hC⟩ := hbound T hT
    intro ε hε
    have hsmall : 0 < ε ^ 2 / (4 * (C + 1)) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hsmall))
    refine ⟨N, fun m hm n hn t ht => ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht₀
    · simpa [hinit] using hε
    have hpt (k : ℕ) : (∫ s in a..t, ‖p k s‖ ^ 2) ≤ C := by
      have hI := ((hpC k).norm.pow 2).mono (show Icc a T ⊆ Ici a from fun _ hs => hs.1)
      exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ => sq_nonneg _) (hI.intervalIntegrable_of_Icc (μ := volume) hT.le)).trans (hC k)
    have hsq := dry_friction_regularized_comparison ht₀ (hlam m) (hlam n) hγ
      ((hinit m).trans (hinit n).symm) (hv m t ht₀) (hv n t ht₀)
      ((hpC m).mono (fun _ hs => hs.1)) ((hpC n).mono (fun _ hs => hs.1))
      (hp m) (hp n) (heq m) (heq n)
    have hm' := (lt_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp (hN m hm)
    have hn' := (lt_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp (hN n hn)
    have hb := hsq.trans (mul_le_mul_of_nonneg_left (add_le_add (hpt m) (hpt n))
      (add_nonneg (hlam m) (hlam n)))
    rw [dist_eq_norm]
    by_contra! hbad
    nlinarith only [hb, hm', hn', hlam m, hlam n, sq_le_sq₀ hε.le (norm_nonneg _) |>.mpr hbad]
  have hc (t : ℝ) (ht : a ≤ t) : CauchySeq (fun n => v n t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht' : a < t + 1 := by linarith
    obtain ⟨N, hN⟩ := hC (t + 1) ht' ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn t ⟨ht, by linarith⟩⟩
  choose u₀ hu₀ using fun t : Ici a => cauchySeq_tendsto_of_complete (hc t t.2)
  let u : ℝ → H := fun t => if ht : t ∈ Ici a then u₀ ⟨t, ht⟩ else v₀
  have hu (t : ℝ) (ht : a ≤ t) : Tendsto (fun n => v n t) atTop (nhds (u t)) := by
    simpa only [u, dif_pos (show t ∈ Ici a from ht)] using hu₀ ⟨t, ht⟩
  have huinit : u a = v₀ := tendsto_nhds_unique (hu a le_rfl)
    (by simpa only [hinit] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => v₀) atTop (nhds v₀)))
  have huni (T : ℝ) (hT : a < T) : TendstoUniformlyOn v u atTop (Icc a T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC T hT (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn t ht
    have htend := (tendsto_const_nhds (x := v n t)).dist (hu t ht.1)
    have hle : dist (v n t) (u t) ≤ ε / 2 := le_of_tendsto htend (by
      filter_upwards [eventually_ge_atTop N] with m hm
      exact (hN n hn m hm t ht).le)
    rw [dist_comm]
    exact hle.trans_lt (by linarith)
  refine ⟨u, huinit, ?_, huni⟩
  intro t ht
  have hT : a < t + 1 := by linarith [mem_Ici.mp ht]
  have hcont : ContinuousOn u (Icc a (t + 1)) :=
    (huni _ hT).continuousOn (Eventually.of_forall (fun n =>
      by simpa only [uIcc_of_le hT.le] using (hv n _ hT).continuousOn)).frequently
  exact (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith))))

private theorem dry_friction_forced_approximation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {γ : ℝ → ℝ} {a : ℝ}
    (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ)
    (hzero : 0 ∈ subdifferential φ 0)
    (hγ₀ : ∀ t ∈ Ici a, 0 ≤ γ t) (hγ : ∀ T > a, IntegrableOn γ (Icc a T))
    (g : ℝ → H) (hg : Continuous g) (v₀ : H) :
    ∃ (v p : ℕ → ℝ → H) (u : ℝ → H),
      u a = v₀ ∧ ContinuousOn u (Ici a) ∧
      (∀ n, v n a = v₀) ∧
      (∀ n T, a < T → AbsolutelyContinuousOnInterval (v n) a T) ∧
      (∀ n, ContinuousOn (p n) (Ici a)) ∧
      (∀ n t, p n t ∈ subdifferential φ (v n t - ((n : ℝ) + 1)⁻¹ • p n t)) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioi a),
        HasDerivAt (v n) (g t - γ t • v n t - p n t) t) ∧
      (∀ T > a, ∃ C ≥ 0, ∀ n, (∫ t in a..T, ‖p n t‖ ^ 2) ≤ C) ∧
      (∀ T > a, TendstoUniformlyOn v u atTop (Icc a T)) := by
  classical
  let param (n : ℕ) : PosReal := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  choose E A K hgrad hLip hmem hEs hsign using
    fun n : ℕ => dry_friction_moreau_approximation hconv hcont hzero (param n)
  choose v hv₀ hv heq using
    fun n : ℕ => dry_friction_regularized_velocity hγ g hg v₀ (A n) (hLip n)
  let p (n : ℕ) (t : ℝ) := A n (v n t)
  have hpC (n : ℕ) : ContinuousOn (p n) (Ici a) :=
    (hLip n).continuous.comp_continuousOn (velocity_continuousOn (hv n))
  have hp (n : ℕ) (t : ℝ) :
      p n t ∈ subdifferential φ (v n t - ((n : ℝ) + 1)⁻¹ • p n t) := hmem n (v n t)
  have hbound (T : ℝ) (hT : a < T) :
      ∃ C ≥ 0, ∀ n, (∫ t in a..T, ‖p n t‖ ^ 2) ≤ C := by
    let C := 2 * (φ v₀ - φ 0) + ∫ t in a..T, ‖g t‖ ^ 2
    have hC (n : ℕ) : (∫ t in a..T, ‖p n t‖ ^ 2) ≤ C := by
      have h := dry_friction_moreau_dissipation hT hγ₀ hg (hgrad n) (hLip n)
        (hsign n) (hv n T hT) (heq n)
      rw [hv₀ n] at h
      exact h.trans (by dsimp [C]; linarith [(hEs n v₀).2, (hEs n (v n T)).1])
    exact ⟨C, (intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)).trans (hC 0), hC⟩
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono (fun n : ℕ => by linarith [show (0 : ℝ) ≤ 1 by norm_num])
      (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨u, hu₀, huC, hu⟩ :=
    dry_friction_uniform_velocity_limit (fun n => by positivity) hlim hγ₀ hv₀ hv hpC hp heq hbound
  exact ⟨v, p, u, hu₀, huC, hv₀, hv, hpC, hp, heq, hbound, hu⟩

private theorem dry_friction_ae_primitive_deriv {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {f : ℝ → H}
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, ∀ c : ℝ, HasDerivAt (fun b => ∫ t in c..b, f t) (f x) x := by
  have hi (x y : ℝ) : IntervalIntegrable f volume x y :=
    intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hcc {a b : ℝ} : ∫ t in Icc a b, f t = ∫ t in Ioc a b, f t :=
    integral_Icc_eq_integral_Ioc
  filter_upwards [(vitaliFamily volume 1).ae_tendsto_average hf] with x hx
  intro c
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_left)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≤ x := (show y < x from hy).le
    have he : y - x = -(x - y) := by ring
    rw [slope, vsub_eq_sub, intervalIntegral.integral_interval_sub_left (hi c y) (hi c x),
      intervalIntegral.integral_of_ge hy', ← hcc, he, inv_neg, neg_smul, smul_neg, neg_neg]
    simp [average, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hy')]
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_right)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : x ≤ y := (show x < y from hy).le
    simp [slope, average, intervalIntegral.integral_interval_sub_left, hi,
      intervalIntegral.integral_of_le, hy', hcc]

private theorem dry_friction_ac_primitive {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : ℝ → H} {a b : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, f t) a b := by
  let G : ℝ → ℝ := fun x => ∫ t in a..x, ‖f t‖
  have hG := hf.norm.absolutelyContinuousOnInterval_intervalIntegral
    (show a ∈ uIcc a b from left_mem_uIcc)
  apply ac_of_dist_bound hG zero_le_one
  intro s hs t ht
  rw [uIcc_of_le hab] at hs ht
  have hsub (r : ℝ) (hr : r ∈ Icc a b) : IntervalIntegrable f volume a r :=
    hf.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)
  rw [one_mul, dist_comm, dist_eq_norm, intervalIntegral.integral_interval_sub_left (hsub t ht) (hsub s hs)]
  rw [dist_comm, dist_eq_norm]
  change ‖∫ r in s..t, f r‖ ≤ ‖(∫ r in a..t, ‖f r‖) - ∫ r in a..s, ‖f r‖‖
  rw [intervalIntegral.integral_interval_sub_left (hsub t ht).norm (hsub s hs).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

private theorem dry_friction_primitive_on_Icc {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Icc a b)) :
    ∃ F : ℝ → H, F a = 0 ∧
      (∀ t ∈ Icc a b, F t = ∫ s in a..t, f s) ∧ AbsolutelyContinuousOnInterval F a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (f t) t := by
  let f₀ := (Icc a b).indicator f
  have h₀ : Integrable f₀ volume := (integrable_indicator_iff measurableSet_Icc).2 hf
  let F : ℝ → H := fun t => ∫ s in a..t, f₀ s
  refine ⟨F, intervalIntegral.integral_same, ?_, dry_friction_ac_primitive hab h₀.intervalIntegrable, ?_⟩
  · intro t ht
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs => indicator_of_mem (show s ∈ Icc a b from ⟨hs.1, hs.2.trans ht.2⟩) _
  · filter_upwards [ae_restrict_of_ae (dry_friction_ae_primitive_deriv h₀.locallyIntegrable),
        ae_restrict_mem measurableSet_Icc] with t ht htab
    simpa only [f₀, indicator_of_mem htab] using ht a

private theorem dry_friction_eq_integral_of_ac {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {f v : ℝ → H} {a b : ℝ} (hab : a ≤ b) (hv : AbsolutelyContinuousOnInterval v a b)
    (hf : IntegrableOn f (Icc a b))
    (hder : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt v (f t) t) :
    ∀ t ∈ Icc a b, v t = v a + ∫ s in a..t, f s := by
  obtain ⟨F, hF₀, hF, hFAC, hFder⟩ := dry_friction_primitive_on_Icc hab hf
  have hz : ∀ᵐ t ∂volume, t ∈ uIcc a b → HasDerivAt (v - F) 0 t := by
    rw [uIcc_of_le hab, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hder, hFder] with t hv' hF'
    simpa only [sub_self] using hv'.sub hF'
  obtain ⟨C, hC⟩ := (hv.fun_sub hFAC).const_of_ae_hasDerivAt_zero hz
  have hCa := hC a left_mem_uIcc
  simp only [hF₀, sub_zero] at hCa
  intro t ht
  have hCt := hC t (Icc_subset_uIcc ht)
  simp only [← hCa, hF t ht] at hCt
  exact sub_eq_iff_eq_add.mp hCt

private theorem dry_friction_integrable_damping {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {γ : ℝ → ℝ} {u : ℝ → H} {a b : ℝ}
    (hγ : IntegrableOn γ (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun t => γ t • u t) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hmeas := hγ.aestronglyMeasurable.smul (hu.aestronglyMeasurable measurableSet_Icc)
  refine (hγ.norm.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with t ht
  have hh := mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg (γ t))
  rw [norm_smul]
  simpa only [mul_comm M] using hh

private theorem dry_friction_interval_memLp {H : Type*} [NormedAddCommGroup H]
    {u : ℝ → H} {a b : ℝ} (hu : ContinuousOn u (Icc a b)) :
    MemLp u 2 (volume.restrict (Icc a b)) :=
  (memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable measurableSet_Icc)).2
    (hu.norm.pow 2).integrableOn_Icc

private theorem dry_friction_interval_Lp_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p : ℝ → H} {a b : ℝ}
    (hp : MemLp p 2 (volume.restrict (Icc a b))) :
    ‖hp.toLp p‖ ^ 2 = ∫ t in Icc a b, ‖p t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

private theorem dry_friction_interval_Lp_tendsto {H : Type*} [NormedAddCommGroup H]
    {v : ℕ → ℝ → H} {u : ℝ → H} {a b : ℝ}
    (hvLp : ∀ n, MemLp (v n) 2 (volume.restrict (Icc a b)))
    (huLp : MemLp u 2 (volume.restrict (Icc a b)))
    (h : TendstoUniformlyOn v u atTop (Icc a b)) :
    Tendsto (fun n => (hvLp n).toLp (v n)) atTop (nhds (huLp.toLp u)) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let one : Lp ℝ 2 ν := (memLp_const (1 : ℝ)).toLp (fun _ => 1)
  rw [Metric.tendsto_nhds, Metric.tendstoUniformlyOn_iff] at *
  intro ε hε
  let δ := ε / (‖one‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [h δ hδ] with n hn
  rw [dist_eq_norm]
  have hbound : ‖(hvLp n).toLp (v n) - huLp.toLp u‖ ≤ δ * ‖one‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul (g := one)
    filter_upwards [Lp.coeFn_sub ((hvLp n).toLp (v n)) (huLp.toLp u),
      (hvLp n).coeFn_toLp, huLp.coeFn_toLp, (memLp_const (μ := ν) (p := 2) (1 : ℝ)).coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with t ht hv hu hone htab
    rw [ht]
    change ‖(hvLp n).toLp (v n) t - huLp.toLp u t‖ ≤ δ * ‖one t‖
    rw [hv, hu, show one t = 1 from hone, norm_one, mul_one]
    exact (by simpa only [dist_eq_norm, norm_sub_rev] using (hn t htab).le)
  exact hbound.trans_lt (by dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)

private theorem dry_friction_weak_strong_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p z : ℕ → H} {q w : H}
    (hp : Tendsto (fun n => toWeakSpace ℝ H (p n)) atTop (nhds (toWeakSpace ℝ H q)))
    (hz : Tendsto z atTop (nhds w)) :
    Tendsto (fun n => ⟪p n, z n⟫_ℝ) atTop (nhds ⟪q, w⟫_ℝ) := by
  have hcoord : Tendsto (fun n => ⟪p n, w⟫_ℝ) atTop (nhds ⟪q, w⟫_ℝ) := by
    simpa using ((weakSpace_continuous_inner_right w).tendsto (toWeakSpace ℝ H q)).comp hp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (bounded_range_of_tendsto_weakly hp)
  have hzero : Tendsto (fun n => ⟪p n, z n - w⟫_ℝ) atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun n => C * ‖z n - w‖)
    · intro n
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _ (mem_range_self n)) (norm_nonneg _))
    · simpa using (tendsto_const_nhds (x := C)).mul ((hz.sub (tendsto_const_nhds (x := w))).norm)
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using hzero.add hcoord

/-- Test monotonicity with the resolvent at the sum of the strong and weak limits.
The resulting inequality identifies the weak limit as a subgradient almost everywhere. -/
private theorem dry_friction_Lp_graph_limit {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ)
    (hzero : 0 ∈ subdifferential φ 0)
    {ν : Measure ℝ} {p z : ℕ → Lp H 2 ν} {q w : Lp H 2 ν}
    (hp : Tendsto (fun n => toWeakSpace ℝ (Lp H 2 ν) (p n)) atTop
      (nhds (toWeakSpace ℝ (Lp H 2 ν) q)))
    (hz : Tendsto z atTop (nhds w))
    (hmem : ∀ n, ∀ᵐ t ∂ν, p n t ∈ subdifferential φ (z n t)) :
    ∀ᵐ t ∂ν, q t ∈ subdifferential φ (w t) := by
  obtain ⟨_, A, K, _, hA, hGraph, _, _⟩ :=
    dry_friction_moreau_approximation hconv hcont hzero (1 : PosReal)
  let f : ℝ → H := fun t => w t + q t
  have hf : MemLp f 2 ν := (Lp.memLp w).add (Lp.memLp q)
  let r : ℝ → H := A ∘ f
  have hGraph' (x : H) : A x ∈ subdifferential φ (x - A x) := by simpa using hGraph x
  have hA₀ : A 0 = 0 := by
    have h := dry_friction_subgradient_monotone (hGraph' 0) hzero
    simp only [zero_sub, sub_zero, inner_neg_left, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A 0‖])
  have hr : MemLp r 2 ν := by
    refine hf.of_le_mul (c := (K : ℝ)) (hA.continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    simpa only [r, Function.comp_apply, dist_eq_norm, hA₀, sub_zero] using hA.dist_le_mul (f t) 0
  let y : ℝ → H := fun t => f t - r t
  have hy : MemLp y 2 ν := hf.sub hr
  let R : Lp H 2 ν := hr.toLp r
  let Y : Lp H 2 ν := hy.toLp y
  have hY : Y = w + q - R := by
    apply Lp.ext
    filter_upwards [hy.coeFn_toLp, hr.coeFn_toLp, Lp.coeFn_add w q,
      Lp.coeFn_sub (w + q) R] with t hy' hr' hadd hsub
    exact hy'.trans (by simpa only [Pi.add_apply, Pi.sub_apply, hadd, show R t = r t from hr'] using hsub.symm)
  have hineq (n : ℕ) : 0 ≤ ⟪p n - R, z n - Y⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hmem n, Lp.coeFn_sub (p n) R, Lp.coeFn_sub (z n) Y,
      hy.coeFn_toLp, hr.coeFn_toLp] with t ht hp' hz' hy' hr'
    change R t = r t at hr'
    change Y t = y t at hy'
    simp only [hp', hz', Pi.sub_apply, hy', hr']
    rw [real_inner_comm]
    exact dry_friction_subgradient_monotone ht (hGraph' (f t))
  have hlim : Tendsto (fun n => ⟪p n - R, z n - Y⟫_ℝ) atTop
      (nhds ⟪q - R, w - Y⟫_ℝ) := by
    simp only [inner_sub_left]
    exact (dry_friction_weak_strong_inner hp (hz.sub tendsto_const_nhds)).sub
      (tendsto_const_nhds.inner (hz.sub tendsto_const_nhds))
  have hle := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hineq
  rw [hY, show w - (w + q - R) = -(q - R) by abel, inner_neg_right,
    real_inner_self_eq_norm_sq] at hle
  have heq : q = R := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖q - R‖]))
  filter_upwards [hr.coeFn_toLp] with t ht
  change R t = r t at ht
  have hq : q t = r t := congrArg (fun u : Lp H 2 ν => u t) heq |>.trans ht
  have hy' : y t = w t := by dsimp [y, f]; rw [← hq, add_sub_cancel_right]
  rw [hq, ← hy']
  exact hGraph' (f t)

private theorem dry_friction_damping_integral_tendsto {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {v : ℕ → ℝ → H} {u : ℝ → H} {γ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hγ : IntegrableOn γ (Icc a b))
    (hv : ∀ n, ContinuousOn (v n) (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (h : TendstoUniformlyOn v u atTop (Icc a b)) :
    Tendsto (fun n => ∫ t in a..b, γ t • v n t) atTop
      (nhds (∫ t in a..b, γ t • u t)) := by
  have hγI := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hγ
  have hvI (n : ℕ) := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    (dry_friction_integrable_damping hγ (hv n))
  have huI := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
    (dry_friction_integrable_damping hγ hu)
  let M := ∫ t in a..b, ‖γ t‖
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  rw [Metric.tendsto_nhds, Metric.tendstoUniformlyOn_iff] at *
  intro ε hε
  let δ := ε / (M + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [h δ hδ] with n hn
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hvI n) huI]
  calc
    _ ≤ ∫ t in a..b, ‖γ t • v n t - γ t • u t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..b, δ * ‖γ t‖ := by
      apply intervalIntegral.integral_mono_on hab ((hvI n).sub huI).norm (hγI.norm.const_mul δ)
      intro t ht
      rw [← smul_sub, norm_smul, mul_comm δ]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (by simpa only [dist_eq_norm, norm_sub_rev] using (hn t ht).le)
    _ = δ * M := intervalIntegral.integral_const_mul _ _
    _ < ε := by dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

private theorem dry_friction_weak_interval_integrals {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b t : ℝ} {p : ℕ → Lp H 2 (volume.restrict (Icc a b))}
    {q : Lp H 2 (volume.restrict (Icc a b))} (ht : t ∈ Icc a b)
    (hp : Tendsto (fun n => toWeakSpace ℝ _ (p n)) atTop (nhds (toWeakSpace ℝ _ q)))
    (x : H) :
    Tendsto (fun n => ⟪x, ∫ s in a..t, p n s⟫_ℝ) atTop (nhds ⟪x, ∫ s in a..t, q s⟫_ℝ) := by
  let ν := volume.restrict (Icc a b)
  have hsub : Ioc a t ⊆ Icc a b := fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  have hμ : ν (Ioc a t) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub]
    exact (isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioc_subset_Icc_self)).ne
  let x₀ : Lp H 2 ν := indicatorConstLp 2 measurableSet_Ioc hμ x
  have hinner (f : Lp H 2 ν) : ⟪f, x₀⟫_ℝ = ⟪x, ∫ s in a..t, f s⟫_ℝ := by
    rw [real_inner_comm, show x₀ = indicatorConstLp 2 measurableSet_Ioc hμ x from rfl,
      L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ measurableSet_Ioc hμ,
      intervalIntegral.integral_of_le ht.1, Measure.restrict_restrict_of_subset hsub]
  simpa only [hinner, Function.comp_def] using
    ((weakSpace_continuous_inner_right x₀).tendsto (toWeakSpace ℝ _ q)).comp hp

/-- Weak convergence of the subgradients against interval indicators gives the
integral equation for the uniform velocity limit. -/
private theorem dry_friction_limit_on_Icc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ)
    (hzero : 0 ∈ subdifferential φ 0)
    {γ : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hγ : IntegrableOn γ (Icc a b))
    {v p : ℕ → ℝ → H} {u g : ℝ → H} {v₀ : H} (hg : Continuous g)
    (hv₀ : ∀ n, v n a = v₀)
    (hv : ∀ n, AbsolutelyContinuousOnInterval (v n) a b)
    (hpC : ∀ n, ContinuousOn (p n) (Icc a b)) (huC : ContinuousOn u (Icc a b))
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (nhds 0))
    (hp : ∀ n t, p n t ∈ subdifferential φ (v n t - lam n • p n t))
    (heq : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (v n) (g t - γ t • v n t - p n t) t)
    (C : ℝ) (hC : ∀ n, (∫ t in Icc a b, ‖p n t‖ ^ 2) ≤ C)
    (huni : TendstoUniformlyOn v u atTop (Icc a b)) :
    AbsolutelyContinuousOnInterval u a b ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ q ∈ subdifferential φ (u t),
        HasDerivAt u (g t - γ t • u t - q) t := by
  let ν := volume.restrict (Icc a b)
  haveI : IsFiniteMeasure ν :=
    ⟨by simp [ν]⟩
  have hvC (n : ℕ) : ContinuousOn (v n) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using (hv n).continuousOn
  let PV (n : ℕ) := dry_friction_interval_memLp (hvC n)
  let PP (n : ℕ) := dry_friction_interval_memLp (hpC n)
  let PU := dry_friction_interval_memLp huC
  let V (n : ℕ) : Lp H 2 ν := (PV n).toLp (v n)
  let P (n : ℕ) : Lp H 2 ν := (PP n).toLp (p n)
  let U : Lp H 2 ν := PU.toLp u
  have hVs : Tendsto V atTop (nhds U) := dry_friction_interval_Lp_tendsto PV PU huni
  have hPbound (n : ℕ) : ‖P n‖ ≤ Real.sqrt C := by
    apply Real.le_sqrt_of_sq_le
    rw [dry_friction_interval_Lp_norm_sq (PP n)]
    exact hC n
  have hPlim : Tendsto (fun n => lam n • P n) atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun n => ‖lam n‖ * Real.sqrt C)
    · intro n
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hPbound n) (norm_nonneg _)
    · simpa using hlam.norm.mul (tendsto_const_nhds (x := Real.sqrt C))
  let Z (n : ℕ) := V n - lam n • P n
  have hZ : Tendsto Z atTop (nhds U) := by simpa [Z] using hVs.sub hPlim
  have hPb : Bornology.IsBounded (range P) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨Real.sqrt C, by rintro _ ⟨n, rfl⟩; exact hPbound n⟩
  obtain ⟨Q, idx, hidx, hP⟩ := bounded_sequence_has_weakly_convergent_subsequence P hPb
  have hQ : ∀ᵐ t ∂ν, Q t ∈ subdifferential φ (u t) := by
    have hgraph := dry_friction_Lp_graph_limit hconv hcont hzero hP (hZ.comp hidx.tendsto_atTop)
      (by
        intro n
        let k := idx n
        filter_upwards [(PV k).coeFn_toLp, (PP k).coeFn_toLp,
          Lp.coeFn_sub (V k) (lam k • P k), Lp.coeFn_smul (lam k) (P k)] with t hv' hp' hz' hl'
        change P k t ∈ subdifferential φ (Z k t)
        change V k t = v k t at hv'
        change P k t = p k t at hp'
        change Z k t = V k t - (lam k • P k) t at hz'
        simp only [hz', hl', Pi.smul_apply, hv', hp']
        exact hp k t)
    filter_upwards [hgraph, PU.coeFn_toLp] with t ht hu'
    change U t = u t at hu'
    rwa [hu'] at ht
  have hQLp : IntegrableOn (fun t => Q t) (Icc a b) := (Lp.memLp Q).integrable (by norm_num)
  have hgI : IntegrableOn g (Icc a b) := hg.continuousOn.integrableOn_Icc
  have huf : IntegrableOn (fun t => g t - γ t • u t - Q t) (Icc a b) :=
    (hgI.sub (dry_friction_integrable_damping hγ huC)).sub hQLp
  have hu_eq (t : ℝ) (ht : t ∈ Icc a b) :
      u t = v₀ + ∫ s in a..t, g s - γ s • u s - Q s := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hI {d : ℝ → H} (hd : IntegrableOn d (Icc a b)) : IntervalIntegrable d volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hd.mono_set hsub)
    have hgp := hI hgI
    have hqI := hI hQLp
    have hdU := hI (dry_friction_integrable_damping hγ huC)
    have hdV (n : ℕ) := hI (dry_friction_integrable_damping hγ (hvC n))
    have hpI (n : ℕ) := hI ((hpC n).integrableOn_Icc (μ := volume))
    have hpe (n : ℕ) : (∫ s in a..t, p n s) = ∫ s in a..t, P n s := by
      have h := ae_restrict_of_ae_restrict_of_subset hsub (PP n).coeFn_toLp.symm
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h)
    have hrep (n : ℕ) : v n t =
        v₀ + ((∫ s in a..t, g s) - (∫ s in a..t, γ s • v n s)) - (∫ s in a..t, P n s) := by
      have hdf := (hgI.sub (dry_friction_integrable_damping hγ (hvC n))).sub
        ((hpC n).integrableOn_Icc (μ := volume))
      rw [dry_friction_eq_integral_of_ac hab.le (hv n) hdf (heq n) t ht, hv₀ n]
      change v₀ + (∫ s in a..t, g s - γ s • v n s - p n s) = _
      rw [intervalIntegral.integral_sub (hgp.sub (hdV n)) (hpI n),
        intervalIntegral.integral_sub hgp (hdV n), hpe n]
      abel
    have hdlim := dry_friction_damping_integral_tendsto ht.1 (hγ.mono_set hsub)
      (fun n => (hvC n).mono hsub) (huC.mono hsub) (huni.mono hsub)
    let W := v₀ + ((∫ s in a..t, g s) - (∫ s in a..t, γ s • u s))
    have hW : Tendsto (fun n => v₀ + ((∫ s in a..t, g s) - (∫ s in a..t, γ s • v (idx n) s)))
        atTop (nhds W) := tendsto_const_nhds.add (tendsto_const_nhds.sub (hdlim.comp hidx.tendsto_atTop))
    have hinner (x : H) : ⟪x, u t⟫_ℝ = ⟪x, W - (∫ s in a..t, Q s)⟫_ℝ := by
      have h1 := (tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) ((huni.tendsto_at ht).comp hidx.tendsto_atTop)
      have h2 := ((tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) hW).sub (dry_friction_weak_interval_integrals ht hP x)
      simp only [← inner_sub_right, ← hrep] at h2
      exact tendsto_nhds_unique h1 h2
    have he : u t = W - (∫ s in a..t, Q s) := by
      have hh := hinner (u t - (W - ∫ s in a..t, Q s))
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have hsq : ‖u t - (W - ∫ s in a..t, Q s)‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_right, hh, sub_self]
      nlinarith
    rw [he, intervalIntegral.integral_sub (hgp.sub hdU) hqI, intervalIntegral.integral_sub hgp hdU]
    dsimp [W]
    abel
  obtain ⟨F, _, hF, hFAC, hFder⟩ := dry_friction_primitive_on_Icc hab.le huf
  have huF : EqOn u (fun t => v₀ + F t) (Icc a b) := fun t ht => by simpa only [hF t ht] using hu_eq t ht
  constructor
  · apply ac_of_dist_bound hFAC zero_le_one
    intro s hs t ht
    rw [uIcc_of_le hab.le] at hs ht
    rw [huF hs, huF ht, one_mul]
    simpa only [dist_add_left] using (le_refl (dist (F s) (F t)))
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (hQ.and hFder),
      ae_restrict_mem measurableSet_Ioo] with t ht ht'
    refine ⟨Q t, ht.1, ?_⟩
    apply (ht.2.const_add v₀).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
    exact huF (Ioo_subset_Icc_self hs)

private theorem dry_friction_forced_velocity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {subd : H → Set H} {γ : ℝ → ℝ} {a : ℝ}
    (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ)
    (hγ₀ : ∀ t ∈ Ici a, 0 ≤ γ t) (hγ : ∀ T > a, IntegrableOn γ (Icc a T))
    (hsubd : ∀ v, subd v = subdifferential φ v) (hzero : 0 ∈ subd 0)
    (g : ℝ → H) (hg : Continuous g) (v₀ : H) :
    ∃ u : ℝ → H, u a = v₀ ∧ IsDryFrictionVelocity subd γ a g u := by
  have hzero' : 0 ∈ subdifferential φ 0 := hsubd 0 ▸ hzero
  obtain ⟨v, p, u, hu₀, huC, hv₀, hv, hpC, hp, heq, hbound, huni⟩ :=
    dry_friction_forced_approximation hconv hcont hzero' hγ₀ hγ g hg v₀
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono (fun n : ℕ => by linarith [show (0 : ℝ) ≤ 1 by norm_num])
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hI (T : ℝ) (hT : a < T) : AbsolutelyContinuousOnInterval u a T ∧
      ∀ᵐ t ∂volume.restrict (Ioo a T), ∃ q ∈ subdifferential φ (u t),
        HasDerivAt u (g t - γ t • u t - q) t := by
    obtain ⟨C, _, hC⟩ := hbound T hT
    have hC' (n : ℕ) : (∫ t in Icc a T, ‖p n t‖ ^ 2) ≤ C := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      exact hC n
    have heq' (n : ℕ) : ∀ᵐ t ∂volume.restrict (Icc a T),
        HasDerivAt (v n) (g t - γ t • v n t - p n t) t := by
      have h := heq n
      rw [restrict_Ioi_eq_restrict_Ici] at h
      exact ae_restrict_of_ae_restrict_of_subset (fun _ ht => ht.1) h
    exact dry_friction_limit_on_Icc hconv hcont hzero' hT (hγ T hT) hg hv₀
      (fun n => hv n T hT) (fun n => (hpC n).mono (fun _ ht => ht.1))
      (huC.mono (fun _ ht => ht.1)) hlim hp heq' C hC' (huni T hT)
  refine ⟨u, hu₀, fun T hT => (hI T hT).1, ?_⟩
  have hcover : (⋃ n : ℕ, Ioo a (a + (n : ℝ) + 1)) = Ioi a := by
    ext t
    simp only [mem_iUnion, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨_, h, _⟩
      exact h
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (t - a)
      exact ⟨n, ht, by linarith⟩
  rw [← hcover, ae_restrict_iUnion_iff]
  intro n
  have hT : a < a + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  filter_upwards [(hI _ hT).2] with t ht
  obtain ⟨q, hq, hu⟩ := ht
  refine ⟨_, hu, q, ?_, by abel⟩
  simpa only [hsubd] using hq

private theorem dry_friction_velocity_stability {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {subd : H → Set H} {γ : ℝ → ℝ} {t₀ : ℝ}
    (hγ : ∀ t ∈ Ici t₀, 0 ≤ γ t) (hsubd : ∀ x, subd x = subdifferential φ x)
    {g h v w : ℝ → H} (hg : Continuous g) (hh : Continuous h)
    (hv : IsDryFrictionVelocity subd γ t₀ g v) (hw : IsDryFrictionVelocity subd γ t₀ h w)
    (t : ℝ) (ht : t₀ ≤ t) :
    ‖v t - w t‖ ≤ ‖v t₀ - w t₀‖ + ∫ s in t₀..t, ‖g s - h s‖ := by
  let m : ℝ → ℝ := fun s => ‖g s - h s‖
  let b : ℝ → ℝ := fun s => ‖v s - w s‖
  let E : ℝ → ℝ := fun s => b s ^ 2 / 2
  have hI : Icc t₀ t ⊆ Ici t₀ := fun _ hs => hs.1
  have hm : ContinuousOn m (Icc t₀ t) := (hg.sub hh).norm.continuousOn
  have hb : ContinuousOn b (Icc t₀ t) :=
    (((velocity_continuousOn hv.1).sub (velocity_continuousOn hw.1)).norm).mono hI
  have hderiv : ∀ᵐ s ∂volume.restrict (Ici t₀), deriv E s ≤ m s * b s := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    filter_upwards [hv.2, hw.2, ae_restrict_mem measurableSet_Ioi] with s hs hs' htime
    obtain ⟨a, ha, p, hp, hap⟩ := hs
    obtain ⟨d, hd, q, hq, hdq⟩ := hs'
    have hs₀ : s ∈ Ici t₀ := le_of_lt (show t₀ < s from htime)
    have hE : HasDerivAt E ⟪v s - w s, a - d⟫_ℝ s := by
      convert (ha.sub hd).norm_sq.div_const 2 using 1
      simp only [Pi.sub_apply]
      ring
    rw [hE.deriv]
    have hpw := (real_subgradient_iff φ (v s) p).mp (hsubd (v s) ▸ hp) (w s)
    have hqv := (real_subgradient_iff φ (w s) q).mp (hsubd (w s) ▸ hq) (v s)
    have hmono : 0 ≤ ⟪v s - w s, p - q⟫_ℝ := by
      rw [show w s - v s = -(v s - w s) by abel, inner_neg_left] at hpw
      rw [inner_sub_right]
      linarith
    have ha' : a - d = g s - h s - γ s • (v s - w s) - (p - q) := by
      rw [smul_sub, ← hap, ← hdq]
      abel
    rw [ha', inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hforce := real_inner_le_norm (v s - w s) (g s - h s)
    dsimp [m, b]
    nlinarith only [hforce, hmono, mul_nonneg (hγ s hs₀) (sq_nonneg ‖v s - w s‖)]
  have hbound (s : ℝ) (hs : s ∈ Icc t₀ t) :
      b s ^ 2 / 2 ≤ b t₀ ^ 2 / 2 + ∫ u in t₀..s, m u * b u := by
    have hB := ac_norm_of_ac ((ac_on_subinterval hv.1 le_rfl hs.1).fun_sub
      (ac_on_subinterval hw.1 le_rfl hs.1))
    have hE : AbsolutelyContinuousOnInterval E t₀ s := by
      simpa [E, b, pow_two, div_eq_mul_inv, mul_comm] using
        (hB.fun_mul hB).const_mul (2⁻¹ : ℝ)
    have hint := ((hm.mul hb).mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
    have hineq := intervalIntegral.integral_mono_ae_restrict hs.1 hE.intervalIntegrable_deriv hint
      (ae_restrict_of_ae_restrict_of_subset (fun _ hu => hu.1) hderiv)
    rw [hE.integral_deriv_eq_sub] at hineq
    change E s - E t₀ ≤ (∫ u in t₀..s, m u * b u) at hineq
    change E s ≤ E t₀ + _
    linarith
  have hineq := integral_gronwall_sqrt_inequality t₀ t (b t₀) m b (norm_nonneg _) hm hb
    (fun s _ => norm_nonneg _) hbound t (right_mem_Icc.mpr ht)
  simpa only [m, b, abs_of_nonneg (norm_nonneg _)] using hineq

private theorem dry_friction_exists_of_forced_velocities {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {φ : H → ℝ} {subd : H → Set H} {grad : H → H} {γ : ℝ → ℝ} {t₀ : ℝ}
    {L : ℝ≥0} (hLip : LipschitzWith L grad) (hγ : ∀ t ∈ Ici t₀, 0 ≤ γ t)
    (hsubd : ∀ v, subd v = subdifferential φ v) (hzero : 0 ∈ subd 0)
    (x₀ v₀ : H)
    (hsolve : ∀ g : ℝ → H, Continuous g →
      ∃ v, v t₀ = v₀ ∧ IsDryFrictionVelocity subd γ t₀ g v) :
    ∃ x v : ℝ → H, x t₀ = x₀ ∧ v t₀ = v₀ ∧
      IsHeavyBallDryFrictionSolution subd grad γ t₀ x v := by
  classical
  -- Exponential weighting gives one contraction on the whole forward ray.
  let C : ℝ := 1 + L
  have hC : 0 < C := by positivity
  let expWeight : ℝ → ℝ := fun t => Real.exp (C * (t - t₀))
  have hExp : Continuous expWeight := by dsimp [expWeight]; fun_prop
  have hExpPos (t : ℝ) : 0 < expWeight t := Real.exp_pos _
  have hExpOne (t : ℝ) (ht : t₀ ≤ t) : 1 ≤ expWeight t :=
    Real.one_le_exp (mul_nonneg hC.le (sub_nonneg.mpr ht))
  have hIntegral (q : ℝ → ℝ) (hq : Continuous q) {D : ℝ} (hD : 0 ≤ D)
      (hbound : ∀ s ≥ t₀, q s ≤ D * expWeight s) (t : ℝ) (ht : t₀ ≤ t) :
      (∫ s in t₀..t, q s) ≤ D / C * expWeight t := by
    have hderiv (s : ℝ) : HasDerivAt (fun u => D / C * expWeight u) (D * expWeight s) s := by
      convert ((((hasDerivAt_id s).sub_const t₀).const_mul C).exp).const_mul (D / C) using 1
      dsimp [expWeight]
      field_simp
    calc
      _ ≤ ∫ s in t₀..t, D * expWeight s := by
        exact intervalIntegral.integral_mono_on ht (hq.intervalIntegrable _ _)
          ((continuous_const.mul hExp).intervalIntegrable _ _) (fun s hs => hbound s hs.1)
      _ = D / C * expWeight t - D / C * expWeight t₀ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
          ((continuous_const.mul hExp).intervalIntegrable _ _)
      _ ≤ _ := sub_le_self _ (mul_nonneg (div_nonneg hD hC.le) (hExpPos _).le)
  let decode (u : ℝ →ᵇ H) : ℝ → H := fun t => expWeight t • u t
  have hdecode (u : ℝ →ᵇ H) : Continuous (decode u) := hExp.smul u.continuous
  let xOf (u : ℝ →ᵇ H) : ℝ → H := fun t => x₀ + ∫ s in t₀..t, decode u s
  have hxDeriv (u : ℝ →ᵇ H) (t : ℝ) : HasDerivAt (xOf u) (decode u t) t := by
    have hu := hdecode u
    exact (intervalIntegral.integral_hasDerivAt_right
      (hu.intervalIntegrable t₀ t) hu.stronglyMeasurable.stronglyMeasurableAtFilter
      hu.continuousAt).const_add x₀
  let force (u : ℝ →ᵇ H) : ℝ → H := fun t => -grad (xOf u t)
  have hforce (u : ℝ →ᵇ H) : Continuous (force u) :=
    (hLip.continuous.comp (show Differentiable ℝ (xOf u) from fun t => (hxDeriv u t).differentiableAt).continuous).neg
  choose velocity hinit hvelocity using fun u => hsolve (force u) (hforce u)
  have hforceBound (u w : ℝ →ᵇ H) (t : ℝ) (ht : t₀ ≤ t) :
      ‖force u t - force w t‖ ≤ (L * ‖u - w‖ / C) * expWeight t := by
    have hpos : ‖xOf u t - xOf w t‖ ≤ ‖u - w‖ / C * expWeight t := by
      have hsub : xOf u t - xOf w t = ∫ s in t₀..t, decode u s - decode w s := by
        dsimp only [xOf]
        rw [intervalIntegral.integral_sub ((hdecode u).intervalIntegrable _ _)
          ((hdecode w).intervalIntegrable _ _), add_sub_add_left_eq_sub]
      rw [hsub]
      apply (intervalIntegral.norm_integral_le_integral_norm ht).trans
      apply hIntegral _ ((hdecode u).sub (hdecode w)).norm (norm_nonneg (u - w)) _ t ht
      intro s _
      change ‖expWeight s • u s - expWeight s • w s‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hExpPos s), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (BoundedContinuousFunction.norm_coe_le_norm (f := u - w) s) (hExpPos s).le
    calc
      _ = ‖grad (xOf w t) - grad (xOf u t)‖ := by rw [neg_sub_neg]
      _ ≤ L * ‖xOf u t - xOf w t‖ := by rw [norm_sub_rev]; exact hLip.norm_sub_le _ _
      _ ≤ _ := by
        calc
          _ ≤ L * (‖u - w‖ / C * expWeight t) :=
            mul_le_mul_of_nonneg_left hpos L.coe_nonneg
          _ = _ := by ring
  have hvelocityBound (u w : ℝ →ᵇ H) (t : ℝ) (ht : t₀ ≤ t) :
      ‖velocity u t - velocity w t‖ ≤ (‖u - w‖ / 2) * expWeight t := by
    have h := dry_friction_velocity_stability hγ hsubd (hforce u) (hforce w)
      (hvelocity u) (hvelocity w) t ht
    rw [hinit u, hinit w, sub_self, norm_zero, zero_add] at h
    refine h.trans ((hIntegral _ ((hforce u).sub (hforce w)).norm
      (by positivity : 0 ≤ (L : ℝ) * ‖u - w‖ / C) (hforceBound u w) t ht).trans ?_)
    apply mul_le_mul_of_nonneg_right _ (hExpPos t).le
    have hCL : (L : ℝ) ≤ C * C / 2 := by dsimp [C]; nlinarith [sq_nonneg (L : ℝ)]
    apply (div_le_iff₀ hC).2
    apply (div_le_iff₀ hC).2
    calc
      (L : ℝ) * ‖u - w‖ ≤ (C * C / 2) * ‖u - w‖ :=
        mul_le_mul_of_nonneg_right hCL (norm_nonneg _)
      _ = _ := by ring
  have hzeroVelocity : IsDryFrictionVelocity subd γ t₀ (fun _ => 0) (fun _ => 0) := by
    constructor
    · intro T hT
      have hc : ContDiff ℝ 1 (fun _ : ℝ => (0 : H)) := contDiff_const
      exact hc.contDiffOn.absolutelyContinuousOnInterval
    · exact ae_of_all _ fun t => ⟨0, hasDerivAt_const t 0, 0, hzero, by simp⟩
  have hforceZero (t : ℝ) : force 0 t = -grad x₀ := by simp [force, xOf, decode]
  have hreference (t : ℝ) (ht : t₀ ≤ t) :
      ‖velocity 0 t‖ ≤ ‖v₀‖ + (‖grad x₀‖ / C) * expWeight t := by
    have h := dry_friction_velocity_stability hγ hsubd (hforce 0) continuous_const
      (hvelocity 0) hzeroVelocity t ht
    simp only [sub_zero, hinit, hforceZero, norm_neg] at h
    exact h.trans (add_le_add_right (hIntegral _ continuous_const (norm_nonneg (grad x₀))
      (fun s hs => le_mul_of_one_le_right (norm_nonneg _) (hExpOne s hs)) t ht) _)
  let weight (u : ℝ →ᵇ H) (t : ℝ) :=
    (expWeight (max t t₀))⁻¹ • velocity u (max t t₀)
  have hweightContinuous (u : ℝ →ᵇ H) : Continuous (weight u) := by
    have hmax : Continuous (fun t : ℝ => max t t₀) := continuous_id.max continuous_const
    exact ((hExp.comp hmax).inv₀ (fun t => (hExpPos _).ne')).smul
      ((velocity_continuousOn (hvelocity u).1).comp_continuous hmax (fun t => le_max_right t t₀))
  have hweightBound (u w : ℝ →ᵇ H) (t : ℝ) :
      ‖weight u t - weight w t‖ ≤ ‖u - w‖ / 2 := by
    let s := max t t₀
    have hpos := hExpPos s
    change ‖(expWeight s)⁻¹ • velocity u s - (expWeight s)⁻¹ • velocity w s‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    calc
      _ ≤ (expWeight s)⁻¹ * (‖u - w‖ / 2 * expWeight s) :=
        mul_le_mul_of_nonneg_left (hvelocityBound u w s (le_max_right _ _))
          (inv_nonneg.mpr hpos.le)
      _ = _ := by field_simp
  have hweightNorm (u : ℝ →ᵇ H) (t : ℝ) :
      ‖weight u t‖ ≤ ‖u‖ / 2 + ‖v₀‖ + ‖grad x₀‖ / C := by
    have hcomp := hweightBound u 0 t
    rw [sub_zero] at hcomp
    let s := max t t₀
    have hpos := hExpPos s
    have href : ‖weight 0 t‖ ≤ ‖v₀‖ + ‖grad x₀‖ / C := by
      change ‖(expWeight s)⁻¹ • velocity 0 s‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      refine (mul_le_mul_of_nonneg_left (hreference s (le_max_right _ _))
        (inv_nonneg.mpr hpos.le)).trans ?_
      rw [mul_add]
      have hinv : (expWeight s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hExpOne s (le_max_right _ _))
      have hmul : (expWeight s)⁻¹ * (‖grad x₀‖ / C * expWeight s) = ‖grad x₀‖ / C := by field_simp
      rw [hmul]
      exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hinv) _
    linarith [norm_le_norm_sub_add (weight u t) (weight 0 t)]
  let update (u : ℝ →ᵇ H) : ℝ →ᵇ H :=
    BoundedContinuousFunction.ofNormedAddCommGroup (weight u) (hweightContinuous u) _ (hweightNorm u)
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) update := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖update u - update w‖ ≤ (1 / 2 : ℝ) * ‖u - w‖
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro t
    change ‖weight u t - weight w t‖ ≤ _
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hweightBound u w t
  let u := hcontract.fixedPoint update
  have hu : update u = u := hcontract.fixedPoint_isFixedPt
  have hdecode' (t : ℝ) (ht : t₀ ≤ t) : decode u t = velocity u t := by
    have h := congrArg (fun f : ℝ →ᵇ H => f t) hu
    change weight u t = u t at h
    change expWeight t • u t = velocity u t
    rw [← h]
    dsimp [weight]
    rw [max_eq_left ht, smul_smul, mul_inv_cancel₀ (hExpPos t).ne', one_smul]
  refine ⟨xOf u, velocity u, by simp [xOf], hinit u, ?_, (hvelocity u).1, ?_⟩
  · intro t ht
    rw [← hdecode' t ht]
    exact (hxDeriv u t).hasDerivWithinAt
  · filter_upwards [(hvelocity u).2] with t ht
    obtain ⟨a, ha, p, hp, heq⟩ := ht
    exact ⟨a, ha, p, hp, by rw [heq]; exact neg_add_cancel _⟩

private theorem dry_friction_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {subd : H → Set H} {grad : H → H} {γ : ℝ → ℝ} {t₀ : ℝ}
    {L : ℝ≥0} (hL : LipschitzWith L grad) (hγ : ∀ t ∈ Ici t₀, 0 ≤ γ t)
    (hsubd : ∀ v, subd v = subdifferential φ v)
    {x v y w : ℝ → H}
    (hx : IsHeavyBallDryFrictionSolution subd grad γ t₀ x v)
    (hy : IsHeavyBallDryFrictionSolution subd grad γ t₀ y w)
    (hx₀ : x t₀ = y t₀) (hv₀ : v t₀ = w t₀) :
    EqOn x y (Ici t₀) ∧ EqOn v w (Ici t₀) := by
  let C : ℝ := 1 + L
  let e : ℝ → ℝ := fun t => ‖x t - y t‖ ^ 2 + ‖v t - w t‖ ^ 2
  have heAC (T : ℝ) (hT : t₀ < T) : AbsolutelyContinuousOnInterval e t₀ T := by
    have hvw : ContinuousOn (fun t => v t - w t) (Icc t₀ T) := by
      have hv' := (hx.velocity_ac T hT).continuousOn
      have hw' := (hy.velocity_ac T hT).continuousOn
      rw [uIcc_of_le hT.le] at hv' hw'
      exact hv'.sub hw'
    have hpos := ac_of_continuous_derivative hT.le
      (fun t ht => ((hx.position_deriv t ht.1).sub (hy.position_deriv t ht.1)).mono
        (fun _ hu => hu.1)) hvw
    have hxnorm := ac_norm_of_ac hpos
    have hvnorm := ac_norm_of_ac ((hx.velocity_ac T hT).fun_sub (hy.velocity_ac T hT))
    simpa [e, pow_two] using (hxnorm.fun_mul hxnorm).fun_add (hvnorm.fun_mul hvnorm)
  have hmono : AntitoneOn (fun t => Real.exp (-C * t) * e t) (Ici t₀) := by
    apply antitone_of_ae_nonpos
    · intro T hT
      have hExp : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-C * t)) := by fun_prop
      exact hExp.contDiffOn.absolutelyContinuousOnInterval.fun_mul (heAC T hT)
    · filter_upwards [hx.dynamics, hy.dynamics, ae_restrict_mem measurableSet_Ioi] with t hxd hyd ht
      obtain ⟨a, ha, p, hp, hap⟩ := hxd
      obtain ⟨b, hb, q, hq, hbq⟩ := hyd
      have htime : t₀ < t := ht
      have htail : Ici t₀ ∈ 𝓝 t := Ici_mem_nhds htime
      have hD := ((hx.position_deriv t htime.le).sub (hy.position_deriv t htime.le)).hasDerivAt htail
      have heD :
          HasDerivAt e (2 * ⟪x t - y t, v t - w t⟫_ℝ +
            2 * ⟪v t - w t, a - b⟫_ℝ) t := hD.norm_sq.add (ha.sub hb).norm_sq
      have hpw := (real_subgradient_iff φ (v t) p).mp (hsubd (v t) ▸ hp) (w t)
      have hqv := (real_subgradient_iff φ (w t) q).mp (hsubd (w t) ▸ hq) (v t)
      have hf : 0 ≤ ⟪v t - w t, p - q⟫_ℝ := by
        rw [show w t - v t = -(v t - w t) by abel, inner_neg_left] at hpw
        rw [inner_sub_right]
        linarith
      have hacc : a - b =
          -(γ t • (v t - w t)) - (p - q) - (grad (x t) - grad (y t)) := by
        rw [smul_sub]
        calc
          _ = (a + γ t • v t + p + grad (x t)) -
              (b + γ t • w t + q + grad (y t)) +
              (-(γ t • v t - γ t • w t) - (p - q) - (grad (x t) - grad (y t))) := by abel
          _ = _ := by rw [hap, hbq, sub_self, zero_add]
      have hcross := real_inner_le_norm (x t - y t) (v t - w t)
      have hforce : -⟪v t - w t, grad (x t) - grad (y t)⟫_ℝ ≤
          L * (‖x t - y t‖ * ‖v t - w t‖) := by
        rw [← inner_neg_right]
        calc
          _ ≤ ‖v t - w t‖ * ‖-(grad (x t) - grad (y t))‖ := real_inner_le_norm _ _
          _ ≤ _ := by
            rw [norm_neg]
            calc
              _ ≤ ‖v t - w t‖ * (L * ‖x t - y t‖) :=
                mul_le_mul_of_nonneg_left (hL.norm_sub_le _ _) (norm_nonneg _)
              _ = _ := by ring
      have hkin :
          2 * ⟪x t - y t, v t - w t⟫_ℝ + 2 * ⟪v t - w t, a - b⟫_ℝ ≤ C * e t := by
        have hsplit : ⟪v t - w t, a - b⟫_ℝ =
            -(γ t * ‖v t - w t‖ ^ 2) - ⟪v t - w t, p - q⟫_ℝ -
              ⟪v t - w t, grad (x t) - grad (y t)⟫_ℝ := by
          rw [hacc]
          rw [inner_sub_right (v t - w t) (-(γ t • (v t - w t)) - (p - q)),
            inner_sub_right (v t - w t) (-(γ t • (v t - w t))), inner_neg_right,
            real_inner_smul_right, real_inner_self_eq_norm_sq]
        rw [hsplit]
        have hsq := mul_nonneg (show 0 ≤ C by positivity)
          (sq_nonneg (‖x t - y t‖ - ‖v t - w t‖))
        have hdamp := mul_nonneg (hγ t htime.le) (sq_nonneg ‖v t - w t‖)
        dsimp [C, e] at *
        linarith
      have hExp : HasDerivAt (fun s : ℝ => Real.exp (-C * s))
          (-C * Real.exp (-C * t)) t := by
        convert ((hasDerivAt_id t).const_mul (-C)).exp using 1
        simp [mul_comm]
      rw [(hExp.fun_mul heD).deriv]
      nlinarith only [mul_le_mul_of_nonneg_left hkin (Real.exp_pos (-C * t)).le]
  have he₀ : e t₀ = 0 := by simp [e, hx₀, hv₀]
  have hzero (t : ℝ) (ht : t ∈ Ici t₀) : e t = 0 := by
    have h := hmono (self_mem_Ici (a := t₀)) ht ht
    change Real.exp (-C * t) * e t ≤ Real.exp (-C * t₀) * e t₀ at h
    rw [he₀, mul_zero] at h
    have hle := nonpos_of_mul_nonpos_right h (Real.exp_pos _)
    exact le_antisymm hle (by dsimp [e]; positivity)
  constructor
  · intro t ht
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have h := hzero t ht
    dsimp [e] at h
    nlinarith [sq_nonneg ‖v t - w t‖, norm_nonneg (x t - y t)]
  · intro t ht
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have h := hzero t ht
    dsimp [e] at h
    nlinarith [sq_nonneg ‖x t - y t‖, norm_nonneg (v t - w t)]

private theorem not_ae_deriv_le_neg_on_tail {F : ℝ → ℝ} {a c m : ℝ}
    (hc : 0 < c) (hAC : ∀ T > a, AbsolutelyContinuousOnInterval F a T)
    (hlower : ∀ t ≥ a, m ≤ F t) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioi a), ∃ d ≤ -c, HasDerivAt F d t) := by
  intro hderiv
  have hant : AntitoneOn (fun t => F t + c * t) (Ici a) := by
    apply antitone_of_ae_nonpos
    · intro T hT
      have hlin : ContDiff ℝ 1 (fun t : ℝ => c * t) := by fun_prop
      exact (hAC T hT).fun_add hlin.contDiffOn.absolutelyContinuousOnInterval
    · filter_upwards [hderiv] with t ht
      obtain ⟨d, hd, hF⟩ := ht
      have hD : HasDerivAt (fun t => F t + c * t) (d + c) t := by
        simpa using hF.add ((hasDerivAt_id t).const_mul c)
      rw [hD.deriv]
      linarith
  obtain ⟨t, ht⟩ := exists_gt (max a ((F a + c * a - m) / c))
  have hat : a ≤ t := (le_max_left _ _).trans ht.le
  have hlarge := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt ht)
  have hmono : F t + c * t ≤ F a + c * a := hant (le_refl a) hat hat
  linarith [hlower t hat]

private theorem dry_friction_stabilization_of_strong_solution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f φ : H → ℝ} {subd : H → Set H} {grad : H → H} {γ : ℝ → ℝ} {t0 : ℝ}
    {trajectory velocity : ℝ → H}
    (hgrad : ∀ x, HasGradientAt f (grad x) x) {L : ℝ≥0} (hLip : LipschitzWith L grad)
    (hcont : Continuous φ)
    (hDF : ∃ r > 0, Metric.ball 0 r ⊆ subd 0)
    (hγnonneg : ∀ t ∈ Ici t0, 0 ≤ γ t)
    (hbelow : BddBelow (range f))
    (hsubd : ∀ v, subd v = subdifferential φ v)
    (hsol : IsHeavyBallDryFrictionSolution subd grad γ t0 trajectory velocity) :
    IntegrableOn (fun t => ‖velocity t‖) (Ici t0) ∧
      ∃ xlim, Tendsto trajectory atTop (nhds xlim) ∧
        ((∃ T M, ∀ t ≥ T, γ t ≤ M) →
          -grad xlim ∈ subd 0 ∧
            (-grad xlim ∉ frontier (subd 0) → ∃ t1 ≥ t0, ∀ t ≥ t1, trajectory t = xlim)) := by
  rcases hDF with ⟨r₀, hr₀, hrball⟩
  let r := r₀ / 2
  have hr : 0 < r := div_pos hr₀ (by norm_num)
  have hDF' : Metric.ball 0 (2 * r) ⊆ subdifferential φ 0 := by
    have heq : 2 * r = r₀ := by dsimp [r]; ring
    simpa only [hsubd 0, heq] using hrball
  have hdynamics : ∀ᵐ t ∂volume.restrict (Ioi t0), ∃ a,
      HasDerivAt velocity a t ∧ ∃ p ∈ subdifferential φ (velocity t),
        a + γ t • velocity t + p + grad (trajectory t) = 0 := by
    filter_upwards [hsol.dynamics] with t ht
    simpa only [hsubd] using ht
  have hf : Continuous f :=
    (show Differentiable ℝ f from fun x => (hgrad x).differentiableAt).continuous
  have hg : Continuous grad := hLip.continuous
  have hx : ContinuousOn trajectory (Ici t0) := fun t ht =>
    (hsol.position_deriv t ht).continuousWithinAt
  have hv := velocity_continuousOn hsol.velocity_ac
  let energy : ℝ → ℝ := fun t => ‖velocity t‖ ^ 2 / 2 + f (trajectory t)
  have henergyAC (T : ℝ) (hT : t0 < T) :
      AbsolutelyContinuousOnInterval energy t0 T := by
    have hn := ac_norm_of_ac (hsol.velocity_ac T hT)
    have hpot := ac_of_continuous_derivative hT.le
      (f := fun t => f (trajectory t)) (v := fun t => ⟪grad (trajectory t), velocity t⟫_ℝ)
      (fun t ht => by
        have h := (hgrad (trajectory t)).hasFDerivAt.comp_hasDerivWithinAt t
          ((hsol.position_deriv t ht.1).mono (show Icc t0 T ⊆ Ici t0 from fun _ hu => hu.1))
        simpa only [InnerProductSpace.toDual_apply_apply] using h)
      (((hg.comp_continuousOn hx).inner hv).mono (fun _ ht => ht.1))
    simpa [energy, pow_two, div_eq_mul_inv, mul_comm] using
      ((hn.fun_mul hn).const_mul (2⁻¹ : ℝ)).fun_add hpot
  have hdissipate : ∀ᵐ t ∂volume.restrict (Ioi t0), ∃ d ≤ -(r * ‖velocity t‖),
      HasDerivAt energy d t := by
    filter_upwards [hdynamics, ae_restrict_mem measurableSet_Ioi] with t ht htmem
    have htime : t0 < t := htmem
    obtain ⟨a, ha, p, hp, hdyn⟩ := ht
    have hpos := (hsol.position_deriv t htime.le).hasDerivAt (Ici_mem_nhds htime)
    have hpot := (hgrad (trajectory t)).hasFDerivAt.comp_hasDerivAt t hpos
    have hderiv : HasDerivAt energy ⟪velocity t, a + grad (trajectory t)⟫_ℝ t := by
      convert (ha.norm_sq.div_const 2).add hpot using 1
      rw [InnerProductSpace.toDual_apply_apply, inner_add_right,
        real_inner_comm (velocity t) (grad (trajectory t))]
      ring
    refine ⟨_, ?_, hderiv⟩
    have hfriction := dry_friction_inner_lower hr hDF' hp
    rw [sub_zero] at hfriction
    have ha' : a + grad (trajectory t) = -(γ t • velocity t) - p := by
      calc
        a + grad (trajectory t) = (a + γ t • velocity t + p + grad (trajectory t)) -
            (γ t • velocity t) - p := by abel
        _ = _ := by rw [hdyn, zero_sub]
    simp only [ha', inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith [mul_nonneg (hγnonneg t htime.le) (sq_nonneg ‖velocity t‖)]
  have henergy_ant : AntitoneOn energy (Ici t0) := by
    apply antitone_of_ae_nonpos henergyAC
    filter_upwards [hdissipate] with t ht
    obtain ⟨d, hd, hD⟩ := ht
    rw [hD.deriv]
    exact hd.trans (neg_nonpos.mpr (mul_nonneg hr.le (norm_nonneg _)))
  obtain ⟨m, hm⟩ := hbelow
  have henergy_lower (t : ℝ) : m ≤ energy t := by
    have h := hm (mem_range_self (trajectory t))
    dsimp [energy]
    linarith [sq_nonneg ‖velocity t‖]
  let tailEnergy : ℝ → ℝ := fun t => energy (max t t0)
  have htail_ant : Antitone tailEnergy := fun s t hst =>
    henergy_ant (le_max_right s t0) (le_max_right t t0) (max_le_max_right t0 hst)
  have htail_bdd : BddBelow (range tailEnergy) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact henergy_lower _
  let e := ⨅ t, tailEnergy t
  have henergy_limit : Tendsto energy atTop (nhds e) := by
    apply (tendsto_atTop_ciInf htail_ant htail_bdd).congr'
    filter_upwards [eventually_ge_atTop t0] with t ht
    simp [tailEnergy, max_eq_left ht]
  let speed : ℝ → ℝ := fun t => ‖velocity t‖
  have hlength : IntegrableOn speed (Ici t0) := by
    let J : ℕ → Set ℝ := fun n => Icc t0 (t0 + (n : ℝ))
    have hJ : Monotone J := fun i j hij => Icc_subset_Icc le_rfl (by gcongr)
    have hUnion : ⋃ n, J n = Ici t0 := by
      ext t
      simp only [mem_iUnion, J, mem_Icc, mem_Ici]
      constructor
      · rintro ⟨_, ht, _⟩
        exact ht
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_ge (t - t0)
        exact ⟨n, ht, by linarith⟩
    refine ⟨hv.norm.aestronglyMeasurable measurableSet_Ici, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => norm_nonneg (velocity t)),
      ← hUnion, setLIntegral_iUnion_of_directed _ hJ.directed_le]
    apply lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top (r := (energy t0 - m) / r))
    intro n
    let T := t0 + (n : ℝ)
    have hT : t0 ≤ T := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hE := ac_on_subinterval henergyAC (le_refl t0) hT
    have hspeedOn : ContinuousOn speed (Icc t0 T) := hv.norm.mono (fun _ ht => ht.1)
    have hspeedII : IntervalIntegrable speed volume t0 T :=
      hspeedOn.intervalIntegrable_of_Icc hT
    have hd : ∀ᵐ t ∂volume.restrict (Icc t0 T), deriv energy t ≤ -(r * speed t) := by
      have hD := hdissipate
      rw [restrict_Ioi_eq_restrict_Ici] at hD
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hu => hu.1) hD] with t ht
      obtain ⟨d, hd, hD'⟩ := ht
      rwa [hD'.deriv]
    have hi := intervalIntegral.integral_mono_ae_restrict hT hE.intervalIntegrable_deriv
      (hspeedII.const_mul r).neg hd
    change (∫ t in t0..T, deriv energy t) ≤ (∫ t in t0..T, -(r * speed t)) at hi
    rw [hE.integral_deriv_eq_sub, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hi
    have hbound : (∫ t in t0..T, speed t) ≤ (energy t0 - m) / r := by
      apply (le_div_iff₀ hr).mpr
      linarith [henergy_lower T]
    change (∫⁻ t in Icc t0 T, ENNReal.ofReal (speed t)) ≤ _
    have hsInt : IntegrableOn speed (Icc t0 T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hspeedII
    rw [← ofReal_integral_eq_lintegral_ofReal hsInt
      (ae_of_all _ fun t => norm_nonneg (velocity t)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    exact ENNReal.ofReal_le_ofReal hbound
  have hdist (s t : ℝ) (hs : t0 ≤ s) (hst : s ≤ t) :
      r * dist (trajectory t) (trajectory s) ≤ energy s - energy t := by
    let d := trajectory t - trajectory s
    by_cases hd : d = 0
    · rw [dist_eq_norm, show trajectory t - trajectory s = 0 from hd, norm_zero, mul_zero]
      exact sub_nonneg.mpr (henergy_ant hs (hs.trans hst) hst)
    have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let F : ℝ → ℝ := fun u => ‖d‖ * energy u + r * ⟪trajectory u, d⟫_ℝ
    have hFant : AntitoneOn F (Ici t0) := by
      apply antitone_of_ae_nonpos
      · intro T hT
        have hproj := ac_of_continuous_derivative hT.le
          (f := fun u => ⟪trajectory u, d⟫_ℝ) (v := fun u => ⟪velocity u, d⟫_ℝ)
          (fun u hu => by
            have hP := (hsol.position_deriv u hu.1).mono
              (show Icc t0 T ⊆ Ici t0 from fun _ h => h.1)
            simpa using hP.inner ℝ (hasDerivWithinAt_const u (Icc t0 T) d))
          ((hv.mono (show Icc t0 T ⊆ Ici t0 from fun _ h => h.1)).inner continuousOn_const)
        exact ((henergyAC T hT).const_mul ‖d‖).fun_add (hproj.const_mul r)
      · filter_upwards [hdissipate, ae_restrict_mem measurableSet_Ioi] with u hE hu
        obtain ⟨pwr, hpwr, hE'⟩ := hE
        have hu' : t0 < u := hu
        have hpos := (hsol.position_deriv u hu'.le).hasDerivAt (Ici_mem_nhds hu')
        have hinner : HasDerivAt (fun z => ⟪trajectory z, d⟫_ℝ) ⟪velocity u, d⟫_ℝ u := by
          simpa using hpos.inner ℝ (hasDerivAt_const u d)
        have hD : HasDerivAt F (‖d‖ * pwr + r * ⟪velocity u, d⟫_ℝ) u :=
          (hE'.const_mul ‖d‖).add (hinner.const_mul r)
        rw [hD.deriv]
        have h1 := mul_le_mul_of_nonneg_left hpwr hnorm.le
        have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (velocity u) d) hr.le
        nlinarith only [h1, h2]
    have hineq : F t ≤ F s := hFant hs (hs.trans hst) hst
    have hinner : ⟪trajectory t, d⟫_ℝ - ⟪trajectory s, d⟫_ℝ = ‖d‖ * ‖d‖ := by
      rw [← inner_sub_left]
      exact real_inner_self_eq_norm_mul_norm d
    rw [dist_eq_norm]
    change r * ‖d‖ ≤ energy s - energy t
    apply (mul_le_mul_iff_right₀ hnorm).mp
    dsimp only [F] at hineq
    nlinarith only [hineq, congrArg (fun v => r * v) hinner]
  -- The distance estimate makes the position Cauchy at infinity.
  have hcauchy : Cauchy (map trajectory atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp henergy_limit (r * ε / 2) (by positivity)
    let U := max T t0
    refine ⟨trajectory '' Ici U, ?_, ?_⟩
    · change trajectory ⁻¹' (trajectory '' Ici U) ∈ atTop
      exact mem_of_superset (eventually_ge_atTop U) fun t ht => ⟨t, ht, rfl⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hEs : dist (energy s) e < r * ε / 2 := hT s ((le_max_left _ _).trans hs)
    have hEt : dist (energy t) e < r * ε / 2 := hT t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, abs_lt] at hEs hEt
    apply (mul_lt_mul_iff_right₀ hr).mp
    rcases le_total s t with hst | hts
    · rw [dist_comm (trajectory s) (trajectory t)]
      linarith [hdist s t ((le_max_right _ _).trans hs) hst, hEs.2, hEt.1]
    · linarith [hdist t s ((le_max_right _ _).trans ht) hts, hEt.2, hEs.1]
  obtain ⟨xlim, hxlim⟩ := CompleteSpace.complete hcauchy
  change Tendsto trajectory atTop (nhds xlim) at hxlim
  -- The limiting energy gives a limiting speed, which dissipation forces to zero.
  have hflim : Tendsto (fun t => f (trajectory t)) atTop (nhds (f xlim)) :=
    hf.continuousAt.tendsto.comp hxlim
  have hsq : Tendsto (fun t => ‖velocity t‖ ^ 2) atTop (nhds (2 * (e - f xlim))) := by
    convert (tendsto_const_nhds (x := (2 : ℝ))).mul (henergy_limit.sub hflim) using 1
    ext t
    dsimp [energy]
    ring
  let k := √(2 * (e - f xlim))
  have hspeed : Tendsto (fun t => ‖velocity t‖) atTop (nhds k) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hk : k = 0 := by
    by_contra hk
    have hkpos : 0 < k := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hk)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hspeed.eventually_const_lt (show k / 2 < k by linarith))
    let a := max T t0
    have ha₀ : t0 ≤ a := le_max_right _ _
    apply not_ae_deriv_le_neg_on_tail (a := a) (c := r * (k / 2))
      (by positivity) (fun U hU => ac_on_subinterval henergyAC ha₀ hU.le)
      (fun t _ => henergy_lower t)
    have hD := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ha₀) hdissipate
    filter_upwards [hD, ae_restrict_mem measurableSet_Ioi] with t ht htime
    obtain ⟨d, hd, hderiv⟩ := ht
    have hat : a < t := htime
    have hsmall := hT t ((le_max_left T t0).trans hat.le)
    exact ⟨d, hd.trans (neg_le_neg (mul_le_mul_of_nonneg_left hsmall.le hr.le)), hderiv⟩
  rw [hk] at hspeed
  have hvlim : Tendsto velocity atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hspeed
  have hglim : Tendsto (fun t => grad (trajectory t)) atTop (nhds (grad xlim)) :=
    hg.continuousAt.tendsto.comp hxlim
  refine ⟨hlength, xlim, hxlim, fun hγbound => ?_⟩
  obtain ⟨Tγ, M, hM⟩ := hγbound
  have hdamping : Tendsto (fun t => γ t • velocity t) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [eventually_ge_atTop Tγ, eventually_ge_atTop t0] with t ht ht0
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγnonneg t ht0)] using
        mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg (velocity t))
    · simpa using (tendsto_const_nhds (x := M)).mul hspeed
  -- Test the subgradient inequality in any direction that would separate
  -- the limiting force from the subdifferential at zero.
  have heq : -grad xlim ∈ subdifferential φ 0 := by
    apply (real_subgradient_iff φ 0 (-grad xlim)).mpr
    intro y
    by_contra! hbad
    have hgap : φ y - φ 0 + ⟪y, grad xlim⟫_ℝ < 0 := by
      simp only [sub_zero, inner_neg_right] at hbad
      linarith
    let c := -(φ y - φ 0 + ⟪y, grad xlim⟫_ℝ) / 2
    have hc : 0 < c := by dsimp [c]; linarith
    let bound : ℝ → ℝ := fun t =>
      φ (velocity t + y) - φ (velocity t) + ⟪y, γ t • velocity t + grad (trajectory t)⟫_ℝ
    have hbound : Tendsto bound atTop (nhds (φ y - φ 0 + ⟪y, grad xlim⟫_ℝ)) := by
      have hy : Tendsto (fun t => velocity t + y) atTop (nhds y) := by
        simpa using hvlim.add (tendsto_const_nhds (x := y))
      have hforce : Tendsto (fun t => γ t • velocity t + grad (trajectory t))
          atTop (nhds (grad xlim)) := by simpa using hdamping.add hglim
      exact ((hcont.continuousAt.tendsto.comp hy).sub (hcont.continuousAt.tendsto.comp hvlim)).add
        ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hforce)
    let F : ℝ → ℝ := fun t => -⟪y, velocity t⟫_ℝ
    have hFAC (T : ℝ) (hT : t0 < T) : AbsolutelyContinuousOnInterval F t0 T := by
      apply ac_of_dist_bound (hsol.velocity_ac T hT) (norm_nonneg y)
      intro s _ t _
      rw [Real.dist_eq, dist_eq_norm]
      dsimp [F]
      rw [neg_sub_neg, abs_sub_comm, ← inner_sub_right]
      exact abs_real_inner_le_norm _ _
    have hFlim : Tendsto F atTop (nhds 0) := by
      have hinner : Tendsto (fun v : H => ⟪y, v⟫_ℝ) (nhds 0) (nhds ⟪y, (0 : H)⟫_ℝ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto
      simpa [F] using (hinner.comp hvlim).neg
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (hbound.eventually_lt_const (show φ y - φ 0 + ⟪y, grad xlim⟫_ℝ < -c by dsimp [c]; linarith))
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hFlim.eventually_const_lt (by norm_num : (-1 : ℝ) < 0))
    let U := max (max T S) t0
    have hUT : T ≤ U := (le_max_left T S).trans (le_max_left _ _)
    have hUS : S ≤ U := (le_max_right T S).trans (le_max_left _ _)
    have hU0 : t0 ≤ U := le_max_right _ _
    apply not_ae_deriv_le_neg_on_tail (a := U) hc
      (fun T hT => ac_on_subinterval hFAC hU0 hT.le)
      (fun t ht => (hS t (hUS.trans ht)).le)
    have hD := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hU0) hdynamics
    filter_upwards [hD, ae_restrict_mem measurableSet_Ioi] with t ht htime
    obtain ⟨a, ha, p, hp, hdyn⟩ := ht
    have hUt : U < t := htime
    have hp_y := (real_subgradient_iff φ (velocity t) p).mp hp (velocity t + y)
    rw [add_sub_cancel_left] at hp_y
    have hacc : -a = γ t • velocity t + grad (trajectory t) + p := by
      calc
        -a = -(a + γ t • velocity t + p + grad (trajectory t)) +
            (γ t • velocity t + grad (trajectory t) + p) := by abel
        _ = _ := by rw [hdyn, neg_zero, zero_add]
    have hFderiv : HasDerivAt F (-⟪y, a⟫_ℝ) t := by
      simpa [F] using ((hasDerivAt_const t y).inner ℝ (ha)).neg
    refine ⟨_, ?_, hFderiv⟩
    rw [← inner_neg_right, hacc, inner_add_right]
    have hcmp : ⟪y, γ t • velocity t + grad (trajectory t)⟫_ℝ + ⟪y, p⟫_ℝ ≤ bound t := by
      dsimp [bound]
      linarith
    exact hcmp.trans (hT t (hUT.trans hUt.le)).le
  have heq_subd : -grad xlim ∈ subd 0 := by simpa only [hsubd 0] using heq
  refine ⟨heq_subd, ?_⟩
  intro hfront
  have hinterior : -grad xlim ∈ interior (subd 0) := by
    by_contra h
    exact hfront ⟨subset_closure heq_subd, h⟩
  obtain ⟨ρ, hρ, hball⟩ := ((interior_and_minkowski_sum (subd 0) ∅ ∅).1 _).mp hinterior
  let a := ρ / 4
  have ha : 0 < a := by positivity
  have hneglim : Tendsto (fun t => -grad (trajectory t)) atTop (nhds (-grad xlim)) := hglim.neg
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hneglim (ρ / 2) (by positivity)
  let S := max T t0
  have hS0 : t0 ≤ S := le_max_right _ _
  have hlocal (t : ℝ) (ht : S ≤ t) :
      Metric.ball (-grad (trajectory t)) (2 * a) ⊆ subdifferential φ 0 := by
    intro q hq
    rw [← hsubd 0]
    apply hball
    change dist q (-grad xlim) < ρ
    have hq' : dist q (-grad (trajectory t)) < 2 * a := hq
    have ht' := hT t ((le_max_left T t0).trans ht)
    have htriangle := dist_triangle q (-grad (trajectory t)) (-grad xlim)
    dsimp [a] at hq'
    linarith
  have hstop : ∀ᵐ t ∂volume.restrict (Ioi S), ∃ b,
      HasDerivAt velocity b t ∧ 2 * ⟪velocity t, b⟫_ℝ ≤ -(2 * a * ‖velocity t‖) := by
    have hD := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hS0) hdynamics
    filter_upwards [hD, ae_restrict_mem measurableSet_Ioi] with t ht htime
    have htS : S < t := htime
    obtain ⟨b, hb, p, hp, hdyn⟩ := ht
    refine ⟨b, hb, ?_⟩
    have hfriction := dry_friction_inner_lower ha (hlocal t htS.le) hp
    have hacc : b = -(γ t • velocity t) - (p - -grad (trajectory t)) := by
      calc
        b = (b + γ t • velocity t + p + grad (trajectory t)) -
            (γ t • velocity t) - (p - -grad (trajectory t)) := by abel
        _ = _ := by rw [hdyn, zero_sub]
    simp only [inner_sub_right, inner_neg_right] at hfriction
    simp only [hacc, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith [mul_nonneg (hγnonneg t (hS0.trans htS.le)) (sq_nonneg ‖velocity t‖)]
  have hnAC (T : ℝ) (hT : S < T) : AbsolutelyContinuousOnInterval speed S T :=
    ac_norm_of_ac (ac_on_subinterval hsol.velocity_ac hS0 hT.le)
  have hzero : ∃ t ≥ S, velocity t = 0 := by
    by_contra! h
    apply not_ae_deriv_le_neg_on_tail (a := S) ha hnAC (fun t _ => norm_nonneg (velocity t))
    filter_upwards [hstop, ae_restrict_mem measurableSet_Ioi] with t ht htime
    obtain ⟨b, hb, hbound⟩ := ht
    have htS : S < t := htime
    have hn : 0 < ‖velocity t‖ := norm_pos_iff.mpr (h t htS.le)
    have hsq' := hb.norm_sq.sqrt (pow_ne_zero 2 hn.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at hsq'
    exact ⟨_, (div_le_iff₀ (by positivity)).mpr (by linarith), hsq'⟩
  obtain ⟨t1, ht1, hvt1⟩ := hzero
  have hsquare_ant : AntitoneOn (fun t => ‖velocity t‖ ^ 2) (Ici S) := by
    apply antitone_of_ae_nonpos
    · intro T hT
      simpa [speed, pow_two] using (hnAC T hT).fun_mul (hnAC T hT)
    · filter_upwards [hstop] with t ht
      obtain ⟨b, hb, hbound⟩ := ht
      rw [hb.norm_sq.deriv]
      exact hbound.trans (neg_nonpos.mpr (by positivity))
  have hstationary (t : ℝ) (ht : t1 ≤ t) : velocity t = 0 := by
    have h : ‖velocity t‖ ^ 2 ≤ ‖velocity t1‖ ^ 2 := hsquare_ant ht1 (ht1.trans ht) ht
    rw [hvt1, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact norm_eq_zero.mp (by nlinarith only [h])
  have hconstant (t : ℝ) (ht : t1 ≤ t) : trajectory t = trajectory t1 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := trajectory) (f' := velocity) (C := 0)
      (fun u hu => (hsol.position_deriv u (hS0.trans (ht1.trans hu))).mono
        (Ici_subset_Ici.mpr (hS0.trans ht1)))
      (fun u hu => by rw [hstationary u hu, norm_zero])
      (convex_Ici t1) self_mem_Ici (show t ∈ Ici t1 from ht)
    exact sub_eq_zero.mp (by simpa using h)
  have hlimit_eq : trajectory t1 = xlim := by
    have hconst : Tendsto trajectory atTop (nhds (trajectory t1)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop t1] with t ht
        exact (hconstant t ht).symm)
    exact tendsto_nhds_unique hconst hxlim
  exact ⟨t1, hS0.trans ht1, fun t ht => (hconstant t ht).trans hlimit_eq⟩

/-- Theorem A.1 on a real Hilbert space. A lower bound on the objective gives
finite length and convergence. Eventual boundedness of the damping gives the
equilibrium condition and finite stopping for an interior limiting force. -/
theorem heavy_ball_dry_friction_well_posed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f φ : H → ℝ) (subd : H → Set H) (grad : H → H) (γ : ℝ → ℝ) (t0 : ℝ)
    (hgrad : ∀ x, HasGradientAt f (grad x) x) (hL : ∃ L, LipschitzWith L grad)
    (hconv : ConvexOn ℝ univ φ) (hcont : Continuous φ)
    (hDF : ∃ r > 0, Metric.ball 0 r ⊆ subd 0)
    (hγnonneg : ∀ t ∈ Ici t0, 0 ≤ γ t)
    (hγ : ∀ T > t0, IntegrableOn γ (Icc t0 T))
    (hsubd : ∀ v, subd v = subdifferential φ v) :
    (∀ x0 v0 : H, ∃ x v : ℝ → H, x t0 = x0 ∧ v t0 = v0 ∧
      IsHeavyBallDryFrictionSolution subd grad γ t0 x v ∧
      ∀ y w : ℝ → H, y t0 = x0 → w t0 = v0 →
        IsHeavyBallDryFrictionSolution subd grad γ t0 y w →
        EqOn x y (Ici t0) ∧ EqOn v w (Ici t0)) ∧
    (BddBelow (range f) →
      ∀ x v : ℝ → H, IsHeavyBallDryFrictionSolution subd grad γ t0 x v →
        IntegrableOn (fun t => ‖v t‖) (Ici t0) ∧
        ∃ xlim, Tendsto x atTop (nhds xlim) ∧
          ((∃ T M, ∀ t ≥ T, γ t ≤ M) →
            -grad xlim ∈ subd 0 ∧
              (-grad xlim ∉ frontier (subd 0) →
                ∃ t1 ≥ max t0 0, ∀ t ≥ t1, x t = xlim))) := by
  obtain ⟨L, hLip⟩ := hL
  constructor
  · intro x0 v0
    obtain ⟨r, hr, hball⟩ := hDF
    have hzero : 0 ∈ subd 0 := hball (Metric.mem_ball_self hr)
    have hsolve (g : ℝ → H) (hg : Continuous g) :
        ∃ v : ℝ → H, v t0 = v0 ∧ IsDryFrictionVelocity subd γ t0 g v :=
      dry_friction_forced_velocity hconv hcont hγnonneg hγ hsubd hzero g hg v0
    obtain ⟨x, v, hx0, hv0, hsol⟩ :=
      dry_friction_exists_of_forced_velocities hLip hγnonneg hsubd hzero x0 v0 hsolve
    refine ⟨x, v, hx0, hv0, hsol, ?_⟩
    intro y w hy0 hw0 hsol'
    exact dry_friction_unique hLip hγnonneg hsubd hsol hsol'
      (hx0.trans hy0.symm) (hv0.trans hw0.symm)
  · intro hbelow x v hsol
    obtain ⟨hL1, xlim, hxlim, htail⟩ :=
      dry_friction_stabilization_of_strong_solution hgrad hLip hcont hDF hγnonneg
        hbelow hsubd hsol
    refine ⟨hL1, xlim, hxlim, fun hγbound => ?_⟩
    obtain ⟨heq, hstop⟩ := htail hγbound
    refine ⟨heq, fun hfront => ?_⟩
    obtain ⟨t1, ht1, hconst⟩ := hstop hfront
    exact ⟨max t1 0, max_le_max ht1 le_rfl, fun t ht => hconst t ((le_max_left _ _).trans ht)⟩

end Attouch2019