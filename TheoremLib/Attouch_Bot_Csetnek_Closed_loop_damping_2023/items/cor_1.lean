import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.prop_2

open MeasureTheory ERealFunction

private theorem tail_infDist_tendsto_zero_of_cluster {H : Type*} [MetricSpace H]
    (x : ℝ → H) (S : Set H) (hcompact : IsCompact (closure (x '' Set.Ici 0)))
    (hcluster : ∀ tn : ℕ → ℝ, Filter.Tendsto tn Filter.atTop Filter.atTop → ∀ xinf,
      Filter.Tendsto (fun n ↦ x (tn n)) Filter.atTop (nhds xinf) → xinf ∈ S) :
    Filter.Tendsto (fun t ↦ Metric.infDist (x t) S) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra h
  push Not at h
  choose q hqbound hbad using fun n : ℕ => h (n : ℝ)
  have hbad' (n : ℕ) : ε ≤ Metric.infDist (x (q n)) S := by
    apply le_of_not_gt
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hbad n
  have htop : Filter.Tendsto q Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun R => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge R
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    exact hN.trans ((by exact_mod_cast hn : (N : ℝ) ≤ (n : ℝ)).trans (hqbound n))
  obtain ⟨z, hz, φ, hφ, hconv⟩ := hcompact.tendsto_subseq fun n =>
    subset_closure ⟨q n, (Nat.cast_nonneg n).trans (hqbound n), rfl⟩
  have htime : Filter.Tendsto (fun n : ℕ => q (φ n)) Filter.atTop Filter.atTop :=
    htop.comp hφ.tendsto_atTop
  have hzS : z ∈ S := hcluster (fun n => q (φ n)) htime z (by
    simpa [Function.comp_def] using hconv)
  have hdist : Filter.Tendsto (fun n => Metric.infDist (x (q (φ n))) S) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Metric.infDist_zero_of_mem hzS] using
      ((Metric.continuous_infDist_pt S).tendsto z).comp hconv
  have hle : ε ≤ 0 := ge_of_tendsto hdist (Filter.Eventually.of_forall fun n => hbad' (φ n))
  linarith

private theorem subgradient_eq_gradient_at {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {q g w : H}
    (hg : HasGradientAt φ g q)
    (hw : w ∈ subdifferential (fun y => (φ y : EReal)) q) : w = g := by
  rw [mem_subdifferential_iff] at hw
  have hmin : IsLocalMin (fun y => φ y - inner ℝ w y) q := by
    apply (show IsMinOn (fun y => φ y - inner ℝ w y) Set.univ q from ?_).isLocalMin
      (by simp)
    intro y _
    have h := hw y
    change (inner ℝ (y - q) w : EReal) + (φ q : EReal) ≤ (φ y : EReal) at h
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm w (y - q), inner_sub_right] at h
    change φ q - inner ℝ w q ≤ φ y - inner ℝ w y
    linarith
  have hz := hmin.hasFDerivAt_eq_zero (hg.hasFDerivAt.sub (innerSL ℝ w).hasFDerivAt)
  have he : inner ℝ g (w - g) = inner ℝ w (w - g) :=
    sub_eq_zero.mp (congrArg (fun L : H →L[ℝ] ℝ => L (w - g)) hz)
  have hzero : inner ℝ (w - g) (w - g) = 0 := by rw [inner_sub_left, he, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Relatively compact ADIGE-V trajectories approach the critical set. -/
theorem cluster_points_are_critical {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f φ : H → ℝ) (x v a : ℝ → H) (γ ρ r p : ℝ)
    (hf : ContDiff ℝ 2 f) (hφdiff : ContDiff ℝ 2 φ)
    (hφ : IsDampingPotential φ) (hf_bdd : BddBelow (Set.range f))
    (hgrad_lip : ∀ C : Set H, Bornology.IsBounded C → ∃ K : NNReal,
      LipschitzOnWith K (gradient f) C)
    (hsol : IsStrongGlobalADIGEVSolution φ f (gradient f) x v a)
    (_hγ : 0 < γ) (_hρ : 0 < ρ) (hr : 0 < r) (hp : 1 ≤ p)
    (_hlocal : ∀ u ξ : H, ‖u‖ ≤ ρ →
      γ * ‖ξ‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient φ) u ξ) ξ)
    (hglobal : ∀ u, r * ‖u‖ ^ p ≤ φ u)
    (hcompact : IsCompact (closure (x '' Set.Ici 0))) :
    (∀ tn : ℕ → ℝ, Filter.Tendsto tn Filter.atTop Filter.atTop → ∀ xinf,
      Filter.Tendsto (fun n => x (tn n)) Filter.atTop (nhds xinf) → gradient f xinf = 0) ∧
    Filter.Tendsto (fun t => Metric.infDist (x t) {y | gradient f y = 0})
      Filter.atTop (nhds 0) := by
  have hdf (y : H) : HasGradientAt f (gradient f y) y :=
    (hf.differentiable (by norm_num) y).hasGradientAt
  have hdφ (y : H) : HasGradientAt φ (gradient φ y) y :=
    (hφdiff.differentiable (by norm_num) y).hasGradientAt
  have hgradient_cont (g : H → ℝ) (hg : ContDiff ℝ 2 g) : Continuous (gradient g) := by
    exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (hg.fderiv_right (m := 1) (by norm_num)).continuous
  have hb : Bornology.IsBounded (x '' Set.Ici 0) := hcompact.isBounded.subset subset_closure
  obtain ⟨hv, hx, _, ha, hlip, hLp, hinc⟩ := hsol
  have hv0 := (adige_v_energy_dissipation f φ (gradient f) x v a hφ hf_bdd hdf hgrad_lip
    ⟨hv, hx, ha, hlip, hLp, hinc⟩).2.2.2.2 hb ⟨p, r, hp, hr, hglobal⟩
  have hφ0 : gradient φ (0 : H) = 0 := by
    have hmin : IsLocalMin φ (0 : H) := by
      exact (isMinOn_univ_iff.mpr fun y => by simpa [hφ.2.2.2.1] using hφ.2.2.1 y).isLocalMin (by simp)
    have hg := hmin.hasFDerivAt_eq_zero (hdφ 0).hasFDerivAt
    apply (InnerProductSpace.toDual ℝ H).injective
    simpa using hg
  have hφlim : Filter.Tendsto (fun t => gradient φ (v t)) Filter.atTop (nhds 0) := by
    rw [← hφ0]
    exact ((hgradient_cont φ hφdiff).tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr hv0)
  have hbalance : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      a t = -gradient φ (v t) - gradient f (x t) := by
    filter_upwards [hinc] with t ht
    obtain ⟨w, hw, heq⟩ := ht
    rw [subgradient_eq_gradient_at (hdφ (v t)) hw] at heq
    have hb := eq_neg_of_add_eq_zero_left heq
    exact eq_sub_of_add_eq (show a t + gradient φ (v t) = -gradient f (x t) from hb) |>.trans (by abel)
  have hcluster (tn : ℕ → ℝ) (htn : Filter.Tendsto tn Filter.atTop Filter.atTop)
      (xinf : H) (hxinf : Filter.Tendsto (fun n => x (tn n)) Filter.atTop (nhds xinf)) :
      gradient f xinf = 0 := by
    by_contra hcrit
    let d := gradient f xinf
    let c : ℝ := ‖d‖
    have hc : 0 < c := norm_pos_iff.mpr hcrit
    have hgcont := (hgradient_cont f hf).continuousAt (x := xinf)
    obtain ⟨ε, hε, hεbound⟩ := Metric.continuousAt_iff.mp hgcont (c / 4) (by positivity)
    have hslow : ∀ᶠ t in Filter.atTop, ‖v t‖ < ε / 2 := hv0.eventually (gt_mem_nhds (by positivity))
    have hsmall : ∀ᶠ t in Filter.atTop, ‖gradient φ (v t)‖ < c / 4 := by
      have hl : Filter.Tendsto (fun t => ‖gradient φ (v t)‖) Filter.atTop (nhds 0) := by
        simpa only [norm_zero] using hφlim.norm
      exact hl.eventually (gt_mem_nhds (by positivity))
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hslow.and hsmall)
    let F : ℝ → ℝ := fun t => inner ℝ d (v t)
    have hF0 : Filter.Tendsto F Filter.atTop (nhds 0) := by
      simpa [F] using ((innerSL ℝ d).continuous.tendsto (0 : H)).comp
        (tendsto_zero_iff_norm_tendsto_zero.mpr hv0)
    have hFdiff : Filter.Tendsto (fun n => F (tn n + 1) - F (tn n)) Filter.atTop (nhds 0) := by
      have hshift : Filter.Tendsto (fun n => tn n + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop.2 fun b => (htn.eventually (Filter.eventually_ge_atTop b)).mono fun n hn => by linarith
      simpa only [sub_zero] using (hF0.comp hshift).sub (hF0.comp htn)
    have hupper : ∀ᶠ n in Filter.atTop, F (tn n + 1) - F (tn n) ≤ -(c ^ 2 / 2) := by
      filter_upwards [htn.eventually (Filter.eventually_ge_atTop (max T 1)),
        hxinf.eventually (Metric.ball_mem_nhds xinf (show 0 < ε / 2 by positivity))] with n hn hnear
      let s := tn n
      have hs : 0 < s := lt_of_lt_of_le zero_lt_one ((le_max_right T 1).trans hn)
      have hTs : T ≤ s := (le_max_left T 1).trans hn
      have hclose (t : ℝ) (ht : t ∈ Set.Icc s (s + 1)) : dist (x t) xinf < ε := by
        have hder (u : ℝ) (hu : u ∈ Set.Icc s (s + 1)) :
            HasDerivWithinAt x (v u) (Set.Icc s (s + 1)) u :=
          (hx u (hs.le.trans hu.1)).mono (fun _ hy => hs.le.trans hy.1)
        have hbound (u : ℝ) (hu : u ∈ Set.Icc s (s + 1)) : ‖v u‖ ≤ ε / 2 :=
          (hT u (hTs.trans hu.1)).1.le
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc _ _)
          (show s ∈ Set.Icc s (s + 1) from ⟨le_rfl, by linarith⟩) ht
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hm
        have hseg : dist (x t) (x s) ≤ ε / 2 := by
          rw [dist_eq_norm]
          exact hm.trans (by nlinarith [ht.2])
        exact (dist_triangle (x t) (x s) xinf).trans_lt (by
          have hn' : dist (x s) xinf < ε / 2 := hnear
          linarith)
      have hLip : ∃ K : NNReal, LipschitzOnWith K F (Set.uIcc s (s + 1)) := by
        obtain ⟨K, hK⟩ := hlip (s + 1) (by linarith)
        refine ⟨‖innerSL ℝ d‖₊ * K, (innerSL ℝ d).lipschitz.comp_lipschitzOnWith (hK.mono ?_)⟩
        rw [Set.uIcc_of_le (by linarith : s ≤ s + 1)]
        exact fun _ ht => ⟨hs.le.trans ht.1, ht.2⟩
      obtain ⟨K, hK⟩ := hLip
      have hAC := hK.absolutelyContinuousOnInterval
      have hsub : Set.Ioc s (s + 1) ⊆ Set.Ioi (0 : ℝ) := fun _ ht => hs.trans ht.1
      have hAE := ae_mono (Measure.restrict_mono hsub le_rfl) (ha.and hbalance)
      have hdle : deriv F ≤ᵐ[volume.restrict (Set.Ioc s (s + 1))] (fun _ => -(c ^ 2 / 2)) := by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc, hAE] with t ht hta
        have hdF : HasDerivAt F (inner ℝ d (a t)) t :=
          (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt t hta.1
        change deriv F t ≤ -(c ^ 2 / 2)
        rw [hdF.deriv, hta.2]
        have hp : ‖gradient φ (v t)‖ < c / 4 := (hT t (hTs.trans ht.1.le)).2
        have hf : ‖gradient f (x t) - d‖ < c / 4 := by
          simpa only [dist_eq_norm] using hεbound (hclose t ⟨ht.1.le, ht.2⟩)
        have hip := real_inner_le_norm (-d) (gradient φ (v t))
        rw [inner_neg_left, norm_neg] at hip
        have hif := real_inner_le_norm (-d) (gradient f (x t) - d)
        rw [inner_neg_left, norm_neg, inner_sub_right, real_inner_self_eq_norm_sq] at hif
        rw [inner_sub_right, inner_neg_right]
        dsimp [c] at hp hf ⊢
        nlinarith [mul_le_mul_of_nonneg_left hp.le hc.le, mul_le_mul_of_nonneg_left hf.le hc.le]
      have hst : s ≤ s + 1 := by linarith
      have hcmp := integral_mono_ae hAC.intervalIntegrable_deriv.1
        (intervalIntegrable_const (c := -(c ^ 2 / 2)) (μ := volume) (a := s) (b := s + 1)).1 hdle
      rw [← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_of_le hst,
        hAC.integral_deriv_eq_sub, intervalIntegral.integral_const] at hcmp
      simpa [s] using hcmp
    have hcontr := le_of_tendsto hFdiff hupper
    nlinarith [sq_pos_of_pos hc]
  refine ⟨hcluster, ?_⟩
  exact tail_infDist_tendsto_zero_of_cluster x {y | gradient f y = 0} hcompact hcluster
