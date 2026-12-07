import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.algo_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.lem_2
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_3

/-- The source KL condition, with the desingularizer evaluated at the energy gap. -/
private def HasShiftedKurdykaLojasiewiczProperty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : E → ℝ) (gradG : E → E) : Prop :=
  Differentiable ℝ G ∧ ∀ x, gradG x = 0 → ∃ U ∈ nhds x, ∃ η : ℝ, 0 < η ∧
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ConcaveOn ℝ (Set.Icc 0 η) θ ∧
      StrictMonoOn θ (Set.Icc 0 η) ∧ DifferentiableOn ℝ θ (Set.Ioo 0 η) ∧
      (∀ s ∈ Set.Ioo 0 η, 0 < deriv θ s) ∧ θ 0 = 0 ∧
      (∀ u q, HasDerivAt (fun s : ℝ ↦ G (u + s • q)) (inner ℝ (gradG u) q) 0) ∧
      ∀ u ∈ U, G x < G u → G u < G x + η →
        1 ≤ |deriv θ (G u - G x)| * ‖gradG u‖

/- The proximal minimizer satisfies the Euler equation obtained by restricting
   the objective to an arbitrary real line. -/
private lemma kl_pg_proximal_euler {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (gradφ proxφ : H → H) (h : ℝ)
    (hh : 0 < h)
    (hgradφ : ∀ u q, HasDerivAt (fun s : ℝ ↦ φ (u + s • q))
      (inner ℝ (gradφ u) q) 0)
    (hproxφ : ∀ q, IsMinOn (fun p => φ p + (2 * h)⁻¹ * ‖q - p‖ ^ 2)
      Set.univ (proxφ q)) (q : H) :
    gradφ (proxφ q) + h⁻¹ • (proxφ q - q) = 0 := by
  let p := proxφ q
  have hdirection (w : H) : inner ℝ (gradφ p + h⁻¹ • (p - q)) w = 0 := by
    let F : ℝ → ℝ := fun s => φ (p + s • w) + (2 * h)⁻¹ * ‖q - (p + s • w)‖ ^ 2
    have hmin : IsLocalMin F 0 := by
      show ∀ᶠ s in nhds 0, F 0 ≤ F s
      filter_upwards [] with s
      have hp := hproxφ q (Set.mem_univ (p + s • w))
      simpa [F, p] using hp
    have hline : HasDerivAt (fun s : ℝ ↦ p + s • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w |>.add_const p
    have hnorm : HasDerivAt (fun s : ℝ ↦ ‖q - (p + s • w)‖ ^ 2)
        (2 * inner ℝ (q - p) (-w)) 0 := by
      have hsub : HasDerivAt (fun s : ℝ ↦ q - (p + s • w)) (-w) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) q).sub hline
      simpa using hsub.norm_sq
    have hF : HasDerivAt F (inner ℝ (gradφ p + h⁻¹ • (p - q)) w) 0 := by
      have hφ := hgradφ p w
      have hquad := hnorm.const_mul ((2 * h)⁻¹)
      dsimp [F]
      convert hφ.add hquad using 1
      field_simp [hh.ne']
      simp only [inner_add_left, inner_smul_left, inner_sub_left, inner_neg_right,
        starRingEnd_apply, star_trivial]
      field_simp [hh.ne']
      ring
    exact hmin.hasDerivAt_eq_zero hF
  simpa [p] using hdirection (gradφ p + h⁻¹ • (p - q))

private lemma kl_pg_local_descent_general {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (gradf : H → H) (L R : ℝ)
    (hgradf : ∀ u q, HasDerivAt (fun s : ℝ ↦ f (u + s • q))
      (inner ℝ (gradf u) q) 0)
    (hgrad : ∀ y z, ‖y‖ ≤ R → ‖z‖ ≤ R → ‖gradf z - gradf y‖ ≤ L * ‖z - y‖)
    {y z : H} (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    f z ≤ f y + inner ℝ (gradf y) (z - y) + (L / 2) * ‖z - y‖ ^ 2 := by
  let line : ℝ → H := fun t => y + t • (z - y)
  let r : ℝ → ℝ := fun t =>
    f (line t) - f y - t * inner ℝ (gradf y) (z - y) -
      (L / 2) * t ^ 2 * ‖z - y‖ ^ 2
  have hr0 : r 0 = 0 := by simp [r, line]
  have hline_f (t : ℝ) : HasDerivAt (fun s : ℝ => f (line s))
      (inner ℝ (gradf (line t)) (z - y)) t := by
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have houter : HasDerivAt (fun s : ℝ => f (line t + s • (z - y)))
        (inner ℝ (gradf (line t)) (z - y)) (t - t) := by
      simpa only [sub_self] using hgradf (line t) (z - y)
    have hcomp := houter.comp_of_eq t hshift (by simp)
    have heq : (fun s : ℝ => f (line t + (s - t) • (z - y))) =
        (fun s : ℝ => f (line s)) := by
      funext s
      congr 1
      simp [line]
      module
    change HasDerivAt (fun s : ℝ => f (line t + (s - t) • (z - y)))
      (inner ℝ (gradf (line t)) (z - y) * 1) t at hcomp
    rw [heq] at hcomp
    simpa using hcomp
  have hr_deriv (t : ℝ) : HasDerivAt r
      (inner ℝ (gradf (line t) - gradf y) (z - y) - L * t * ‖z - y‖ ^ 2) t := by
    have h1 := hline_f t
    have h2 : HasDerivAt (fun _ : ℝ => f y) 0 t := hasDerivAt_const t (f y)
    have h3 : HasDerivAt (fun s : ℝ => s * inner ℝ (gradf y) (z - y))
        (inner ℝ (gradf y) (z - y)) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (gradf y) (z - y))
    have h4 : HasDerivAt (fun s : ℝ => (L / 2) * s ^ 2 * ‖z - y‖ ^ 2)
        (L * t * ‖z - y‖ ^ 2) t := by
      have hs : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert (hs.const_mul (L / 2)).mul_const (‖z - y‖ ^ 2) using 1 <;> ring
    simpa [r, sub_sub, inner_sub_left] using ((h1.sub h2).sub h3).sub h4
  have hr_diff (t : ℝ) : DifferentiableAt ℝ r t := (hr_deriv t).differentiableAt
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun t => (hr_diff t).continuousAt
  have hline_ball {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖line t‖ ≤ R := by
    have hline : line t = (1 - t) • y + t • z := by simp [line]; module
    rw [hline]
    calc
      ‖(1 - t) • y + t • z‖ ≤ ‖(1 - t) • y‖ + ‖t • z‖ := norm_add_le _ _
      _ = (1 - t) * ‖y‖ + t * ‖z‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1),
          abs_of_nonneg ht0]
      _ ≤ R := by nlinarith
  have hr_deriv_nonpos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
      inner ℝ (gradf (line t) - gradf y) (z - y) - L * t * ‖z - y‖ ^ 2 ≤ 0 := by
    have hlip := hgrad y (line t) hy (hline_ball ht0.le ht1.le)
    have hdist : line t - y = t • (z - y) := by simp [line]
    rw [hdist, norm_smul] at hlip
    simp only [Real.norm_eq_abs, abs_of_pos ht0] at hlip
    have hinner := real_inner_le_norm (gradf (line t) - gradf y) (z - y)
    nlinarith [norm_nonneg (z - y)]
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope r (by norm_num : (0 : ℝ) < 1)
    hr_cont.continuousOn (fun t _ => (hr_diff t).differentiableWithinAt)
  have hderiv_c : deriv r c =
      inner ℝ (gradf (line c) - gradf y) (z - y) - L * c * ‖z - y‖ ^ 2 :=
    (hr_deriv c).deriv
  have hderiv_nonpos : deriv r c ≤ 0 := by
    rw [hderiv_c]
    exact hr_deriv_nonpos hc.1 hc.2
  rw [show (1 : ℝ) - 0 = 1 by norm_num, div_one, hr0, sub_zero] at hc_eq
  have hr1 : r 1 ≤ 0 := by linarith
  dsimp [r, line] at hr1
  have hline1 : y + (z - y) = z := by module
  simp only [one_smul] at hr1
  rw [hline1] at hr1
  ring_nf at hr1 ⊢
  linarith

private lemma kl_pg_damping_support_general {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (gradφ : H → H) (hφ : IsDampingPotential φ)
    (hgradφ : ∀ u q, HasDerivAt (fun s : ℝ ↦ φ (u + s • q))
      (inner ℝ (gradφ u) q) 0) (q : H) : φ q ≤ inner ℝ (gradφ q) q := by
  rcases hφ with ⟨_, hconvex, _, hzero, _⟩
  let line : ℝ → H := fun s => q + s • (0 - q)
  have hline_convex : ConvexOn ℝ Set.univ (φ ∘ line) := by
    rw [show line = AffineMap.lineMap q 0 by
      funext s
      simp [line, AffineMap.lineMap_apply]
      module]
    simpa using hconvex.comp_affineMap (AffineMap.lineMap q 0)
  have hline_deriv : HasDerivAt (φ ∘ line) (inner ℝ (gradφ q) (0 - q)) 0 := by
    simpa [line, Function.comp_def] using hgradφ q (0 - q)
  have hslope := hline_convex.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hline_deriv
  have hslope' : inner ℝ (gradφ q) (0 - q) ≤ φ 0 - φ q := by
    simpa [slope, Function.comp_def, line] using hslope
  rw [hzero] at hslope'
  rw [inner_sub_right, inner_zero_right] at hslope'
  linarith

private theorem kl_pg_energy_descent_general {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f φ : H → ℝ) (W : ℕ → ℝ) (x u : ℕ → H) (gradf gradφ : H → H)
    (h L γ : ℝ) (hh : 0 < h) (R : ℝ) (hiterates_ball : ∀ n, ‖x n‖ ≤ R)
    (hgradf : ∀ u q, HasDerivAt (fun s : ℝ ↦ f (u + s • q)) (inner ℝ (gradf u) q) 0)
    (hgrad : ∀ y z, ‖y‖ ≤ R → ‖z‖ ≤ R → ‖gradf z - gradf y‖ ≤ L * ‖z - y‖)
    (hbelow : ∃ m, ∀ y, m ≤ f y) (hdamping : IsDampingPotential φ)
    (hφ_growth : ∀ q : H, γ * ‖q‖ ^ 2 ≤ φ q)
    (hgradφ : ∀ u q, HasDerivAt (fun s : ℝ ↦ φ (u + s • q)) (inner ℝ (gradφ u) q) 0)
    (hiterate : ∀ n, x (n + 2) - x (n + 1) = h • u (n + 1))
    (hupdate : ∀ n, u (n + 1) - u n + h • gradφ (u (n + 1)) + h • gradf (x (n + 1)) = 0)
    (hW : ∀ n, W n = f (x (n + 1)) + ‖u n‖ ^ 2 / 2) :
    (∀ n, W (n + 1) - W n + h * (γ - L * h / 2) * ‖u (n + 1)‖ ^ 2 ≤ 0) ∧
    (γ > L * h / 2 → Summable (fun n ↦ ‖u n‖ ^ 2) ∧ Filter.Tendsto u Filter.atTop (nhds 0)) := by
  have hdamp_lower (q : H) : γ * ‖q‖ ^ 2 ≤ inner ℝ (gradφ q) q :=
    (hφ_growth q).trans (kl_pg_damping_support_general φ gradφ hdamping hgradφ q)
  have henergy (n : ℕ) : W (n + 1) - W n + h * (γ - L * h / 2) * ‖u (n + 1)‖ ^ 2 ≤ 0 := by
    have hkin : ‖u (n + 1)‖ ^ 2 / 2 - ‖u n‖ ^ 2 / 2 ≤
        inner ℝ (u (n + 1) - u n) (u (n + 1)) := by
      have hsquare := norm_sub_sq_real (u (n + 1)) (u n)
      rw [real_inner_comm] at hsquare
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖u (n + 1) - u n‖]
    have hdes := kl_pg_local_descent_general f gradf L R hgradf hgrad
      (hiterates_ball (n + 1)) (hiterates_ball (n + 2))
    rw [hiterate n, inner_smul_right, norm_smul] at hdes
    simp only [Real.norm_eq_abs, abs_of_pos hh] at hdes
    have hnormsq : (h * ‖u (n + 1)‖) ^ 2 = h ^ 2 * ‖u (n + 1)‖ ^ 2 := by ring
    rw [hnormsq] at hdes
    have hup := congrArg (fun v => inner ℝ v (u (n + 1))) (hupdate n)
    dsimp at hup
    change inner ℝ (u (n + 1) - u n + h • gradφ (u (n + 1)) +
      h • gradf (x (n + 1))) (u (n + 1)) = inner ℝ 0 (u (n + 1)) at hup
    simp only [inner_zero_left] at hup
    rw [inner_add_left, inner_add_left, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, inner_smul_left] at hup
    simp only [starRingEnd_apply, star_trivial] at hup
    have hdamp := hdamp_lower (u (n + 1))
    have hdamp_h := mul_le_mul_of_nonneg_left hdamp hh.le
    have hkin' : ‖u (n + 1)‖ ^ 2 / 2 - ‖u n‖ ^ 2 / 2 ≤
        ‖u (n + 1)‖ ^ 2 - inner ℝ (u n) (u (n + 1)) := by
      calc
        _ ≤ inner ℝ (u (n + 1) - u n) (u (n + 1)) := hkin
        _ = _ := by rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hraw : f (x (n + 2)) - f (x (n + 1)) +
        (‖u (n + 1)‖ ^ 2 / 2 - ‖u n‖ ^ 2 / 2) +
        h * γ * ‖u (n + 1)‖ ^ 2 - L / 2 * (h ^ 2 * ‖u (n + 1)‖ ^ 2) ≤ 0 := by
      nlinarith [hkin', hdes, hup, hdamp_h]
    rw [hW (n + 1), hW n]
    have hidx : n + 1 + 1 = n + 2 := by omega
    rw [hidx]
    nlinarith [hraw]
  refine ⟨henergy, ?_⟩
  intro hstrict
  let c : ℝ := h * (γ - L * h / 2)
  have hc : 0 < c := by dsimp [c]; nlinarith
  obtain ⟨m, hm⟩ := hbelow
  have hstep (n : ℕ) : c * ‖u (n + 1)‖ ^ 2 ≤ W n - W (n + 1) := by
    dsimp [c]
    linarith [henergy n]
  have hWlower (n : ℕ) : m ≤ W n := by
    rw [hW n]
    nlinarith [hm (x (n + 1)), sq_nonneg ‖u n‖]
  have htelescope (k : ℕ) : c * (Finset.range k).sum (fun i => ‖u (i + 1)‖ ^ 2) ≤ W 0 - W k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep k
      nlinarith
  have hsum (k : ℕ) : c * (Finset.range k).sum (fun i => ‖u (i + 1)‖ ^ 2) ≤ W 0 - m := by
    exact (htelescope k).trans (sub_le_sub_left (hWlower k) _)
  have hsum_range : ∀ k : ℕ, (Finset.range k).sum (fun i => ‖u (i + 1)‖ ^ 2) ≤ (W 0 - m) / c := by
    intro k
    apply (le_div_iff₀ hc).mpr
    simpa [mul_comm] using hsum k
  have htail : Summable (fun i => ‖u (i + 1)‖ ^ 2) :=
    summable_of_sum_range_le (fun i => sq_nonneg _) hsum_range
  have hsumm : Summable (fun i => ‖u i‖ ^ 2) :=
    (summable_nat_add_iff (f := fun i => ‖u i‖ ^ 2) 1).mp htail
  refine ⟨hsumm, ?_⟩
  have hsq := hsumm.tendsto_atTop_zero
  have hnorm := (Real.continuous_sqrt.tendsto 0).comp hsq
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg] using hnorm

/- A bounded sequence in finite dimension eventually approaches its cluster set. -/
private lemma kl_tendsto_infDist_cluster {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : ℕ → E) (hv : Bornology.IsBounded (Set.range v)) :
    Filter.Tendsto (fun n => Metric.infDist (v n) {p | MapClusterPt p Filter.atTop v})
      Filter.atTop (nhds 0) := by
  classical
  let K : Set E := closure (Set.range v)
  let S : Set E := {p | MapClusterPt p Filter.atTop v}
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact K := by
    simpa [K] using hv.isCompact_closure
  have hvK (n : ℕ) : v n ∈ K := by
    exact subset_closure ⟨n, rfl⟩
  have hSnonempty : S.Nonempty := by
    obtain ⟨p, _, hp⟩ := hK.exists_mapClusterPt (u := v) (f := Filter.atTop)
      (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hvK))
    exact ⟨p, hp⟩
  have hSclosed : IsClosed S := by
    simpa [S, MapClusterPt] using
      (isClosed_setOf_clusterPt : IsClosed {p | ClusterPt p (Filter.map v Filter.atTop)})
  refine Metric.tendsto_atTop.2 ?_
  intro eps heps
  by_contra hnot
  have hfreqAbs : ∃ᶠ n in Filter.atTop, eps ≤ |Metric.infDist (v n) S| := by
    rw [Filter.frequently_atTop]
    simpa [S, Filter.not_eventually, not_lt, Real.dist_eq] using hnot
  have hfreq : ∃ᶠ n in Filter.atTop, eps ≤ Metric.infDist (v n) S := by
    exact hfreqAbs.mono fun n hn => by
      simpa [abs_of_nonneg (Metric.infDist_nonneg)] using hn
  let D : Set E := {q | q ∈ K ∧ eps ≤ Metric.infDist q S}
  have hDclosed : IsClosed D := by
    exact hK.isClosed.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt S))
  have hDcompact : IsCompact D := hK.of_isClosed_subset hDclosed (by
    intro q hq
    exact hq.1)
  have hfreqD : ∃ᶠ n in Filter.atTop, v n ∈ D := by
    exact hfreq.mono fun n hn => ⟨hvK n, hn⟩
  obtain ⟨p, hpD, hpcluster⟩ := hDcompact.exists_mapClusterPt_of_frequently hfreqD
  have hpS : p ∈ S := hpcluster
  have hpzero : Metric.infDist p S = 0 := Metric.infDist_zero_of_mem hpS
  linarith [hpD.2]

/-- A finite sum of compatible shifted KL desingularizers is again one. -/
private lemma kl_shifted_sum {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (ht : t.Nonempty) (eta : ℝ) (etaI : ι → ℝ) (thetaI : ι → ℝ → ℝ)
    (heta : 0 < eta) (heta_le : ∀ i ∈ t, eta ≤ etaI i)
    (hdata : ∀ i ∈ t, Continuous (thetaI i) ∧
      ConcaveOn ℝ (Set.Icc 0 (etaI i)) (thetaI i) ∧
      StrictMonoOn (thetaI i) (Set.Icc 0 (etaI i)) ∧
      DifferentiableOn ℝ (thetaI i) (Set.Ioo 0 (etaI i)) ∧
      (∀ s ∈ Set.Ioo 0 (etaI i), 0 < deriv (thetaI i) s) ∧ thetaI i 0 = 0) :
    Continuous (fun s => ∑ i ∈ t, thetaI i s) ∧
    ConcaveOn ℝ (Set.Icc 0 eta) (fun s => ∑ i ∈ t, thetaI i s) ∧
    StrictMonoOn (fun s => ∑ i ∈ t, thetaI i s) (Set.Icc 0 eta) ∧
    DifferentiableOn ℝ (fun s => ∑ i ∈ t, thetaI i s) (Set.Ioo 0 eta) ∧
    (∀ s ∈ Set.Ioo 0 eta, 0 < deriv (fun r => ∑ i ∈ t, thetaI i r) s) ∧
    (∑ i ∈ t, thetaI i 0) = 0 := by
  classical
  let Scc : Set ℝ := Set.Icc 0 eta
  let Soo : Set ℝ := Set.Ioo 0 eta
  have hScc_convex : Convex ℝ Scc := by
    simpa [Scc] using convex_Icc (0 : ℝ) eta
  have hconc : ConcaveOn ℝ Scc (fun s => ∑ i ∈ t, thetaI i s) := by
    have haux : ∀ u : Finset ι, (∀ i ∈ u, eta ≤ etaI i) →
        (∀ i ∈ u, Continuous (thetaI i) ∧
          ConcaveOn ℝ (Set.Icc 0 (etaI i)) (thetaI i) ∧
          StrictMonoOn (thetaI i) (Set.Icc 0 (etaI i)) ∧
          DifferentiableOn ℝ (thetaI i) (Set.Ioo 0 (etaI i)) ∧
          (∀ s ∈ Set.Ioo 0 (etaI i), 0 < deriv (thetaI i) s) ∧ thetaI i 0 = 0) →
        ConcaveOn ℝ Scc (fun s => ∑ i ∈ u, thetaI i s) := by
      intro u hu hd
      induction u using Finset.induction_on with
      | empty => simpa using (concaveOn_const (𝕜 := ℝ) (s := Scc) (0 : ℝ) hScc_convex)
      | insert a u ha ihu =>
        have hsub : ∀ i ∈ u, i ∈ insert a u := fun i hi => Finset.mem_insert_of_mem hi
        have ha' := hd a (by simp)
        have hca : ConcaveOn ℝ Scc (thetaI a) := ha'.2.1.subset
          (fun s hs => ⟨hs.1, le_trans hs.2 (hu a (by simp))⟩) hScc_convex
        have hcu := ihu (fun i hi => hu i (hsub i hi)) (fun i hi => hd i (hsub i hi))
        simpa [Finset.sum_insert ha] using hca.add hcu
    exact haux t heta_le hdata
  have hdiff : DifferentiableOn ℝ (fun s => ∑ i ∈ t, thetaI i s) Soo := by
    have haux : ∀ u : Finset ι, (∀ i ∈ u, eta ≤ etaI i) →
        (∀ i ∈ u, Continuous (thetaI i) ∧
          ConcaveOn ℝ (Set.Icc 0 (etaI i)) (thetaI i) ∧
          StrictMonoOn (thetaI i) (Set.Icc 0 (etaI i)) ∧
          DifferentiableOn ℝ (thetaI i) (Set.Ioo 0 (etaI i)) ∧
          (∀ s ∈ Set.Ioo 0 (etaI i), 0 < deriv (thetaI i) s) ∧ thetaI i 0 = 0) →
        DifferentiableOn ℝ (fun s => ∑ i ∈ u, thetaI i s) Soo := by
      intro u hu hd
      induction u using Finset.induction_on with
      | empty => simpa using (differentiableOn_const (c := (0 : ℝ)) :
          DifferentiableOn ℝ (fun _ : ℝ => (0 : ℝ)) Soo)
      | insert a u ha ihu =>
        have hsub : ∀ i ∈ u, i ∈ insert a u := fun i hi => Finset.mem_insert_of_mem hi
        have ha' := hd a (by simp)
        have hda : DifferentiableOn ℝ (thetaI a) Soo := ha'.2.2.2.1.mono
          (fun s hs => ⟨hs.1, lt_of_lt_of_le hs.2 (hu a (by simp))⟩)
        have hdu := ihu (fun i hi => hu i (hsub i hi)) (fun i hi => hd i (hsub i hi))
        simpa [Finset.sum_insert ha] using hda.add hdu
    exact haux t heta_le hdata
  have hmono : StrictMonoOn (fun s => ∑ i ∈ t, thetaI i s) Scc := by
    intro a ha b hb hab
    apply Finset.sum_lt_sum
    · intro i hi
      exact le_of_lt ((hdata i hi).2.2.1
        ⟨ha.1, le_trans ha.2 (heta_le i hi)⟩
        ⟨hb.1, le_trans hb.2 (heta_le i hi)⟩ hab)
    · rcases ht with ⟨i, hi⟩
      exact ⟨i, hi, (hdata i hi).2.2.1
        ⟨ha.1, le_trans ha.2 (heta_le i hi)⟩
        ⟨hb.1, le_trans hb.2 (heta_le i hi)⟩ hab⟩
  have hderiv : ∀ s ∈ Soo, 0 < deriv (fun r => ∑ i ∈ t, thetaI i r) s := by
    intro s hs
    have hsI (i) (hi : i ∈ t) : s ∈ Set.Ioo 0 (etaI i) :=
      ⟨hs.1, lt_of_lt_of_le hs.2 (heta_le i hi)⟩
    have hdiffAt (i) (hi : i ∈ t) : DifferentiableAt ℝ (thetaI i) s :=
      ((hdata i hi).2.2.2.1).differentiableAt (isOpen_Ioo.mem_nhds (hsI i hi))
    have hsum_eq : (fun r => ∑ i ∈ t, thetaI i r) = ∑ i ∈ t, thetaI i := by
      funext r; simp
    rw [hsum_eq, deriv_sum hdiffAt]
    exact Finset.sum_pos (fun i hi => (hdata i hi).2.2.2.2.1 s (hsI i hi)) ht
  refine ⟨?_, by simpa [Scc] using hconc, by simpa [Scc] using hmono,
    by simpa [Soo] using hdiff, by simpa [Soo] using hderiv, ?_⟩
  · exact continuous_finset_sum t fun i hi => (hdata i hi).1
  · exact Finset.sum_eq_zero fun i hi => (hdata i hi).2.2.2.2.2

/-- A finite subcover gives one desingularizer on a neighborhood of a compact level set. -/
private lemma kl_uniformized_shifted {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : E → ℝ) (gradG : E → E)
    (hKL : HasShiftedKurdykaLojasiewiczProperty G gradG)
    (S : Set E) (hS : IsCompact S) (hne : S.Nonempty) (e : ℝ)
    (hcrit : ∀ q ∈ S, gradG q = 0) (hlevel : ∀ q ∈ S, G q = e) :
    ∃ U : Set E, IsOpen U ∧ S ⊆ U ∧ ∃ η > 0, ∃ θ : ℝ → ℝ,
      Continuous θ ∧ ConcaveOn ℝ (Set.Icc 0 η) θ ∧ StrictMonoOn θ (Set.Icc 0 η) ∧
      DifferentiableOn ℝ θ (Set.Ioo 0 η) ∧ (∀ s ∈ Set.Ioo 0 η, 0 < deriv θ s) ∧
      θ 0 = 0 ∧ ∀ q ∈ U, e < G q → G q < e + η →
        1 ≤ deriv θ (G q - e) * ‖gradG q‖ := by
  classical
  have hlocal (q : S) := hKL.2 q (hcrit q q.2)
  choose V hV η hη θ hθ hconc hmono hdiff hderiv hzero _ hineq using hlocal
  have hball (q : S) := Metric.mem_nhds_iff.mp (hV q)
  choose r hr hrsub using hball
  obtain ⟨t, ht⟩ := hS.elim_nhds_subcover' (fun q hq => Metric.ball q (r ⟨q, hq⟩))
    (fun q hq => Metric.ball_mem_nhds q (hr ⟨q, hq⟩))
  let U : Set E := ⋃ i ∈ t, Metric.ball (i : E) (r i)
  have hcover : S ⊆ U := ht
  have htn : t.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    have hqu := hcover hq
    simp only [U, Set.mem_iUnion] at hqu
    obtain ⟨i, hi, _⟩ := hqu
    exact ⟨i, hi⟩
  let b : ℝ := t.inf' htn η
  have hb : 0 < b := (Finset.lt_inf'_iff htn).2 fun i _ => hη i
  have hble (i : S) (hi : i ∈ t) : b ≤ η i := Finset.inf'_le η hi
  obtain ⟨hc, hco, hm, hd, hp, hz⟩ := kl_shifted_sum t htn b η θ hb hble
    (fun i _ => ⟨hθ i, hconc i, hmono i, hdiff i, hderiv i, hzero i⟩)
  refine ⟨U, isOpen_iUnion (fun i => isOpen_iUnion fun _ => Metric.isOpen_ball), hcover,
    b, hb, _, hc, hco, hm, hd, hp, hz, ?_⟩
  intro q hq hlow hhigh
  simp only [U, Set.mem_iUnion] at hq
  obtain ⟨i, hi, hqi⟩ := hq
  let s := G q - e
  have hs (j : S) (hj : j ∈ t) : s ∈ Set.Ioo 0 (η j) := by
    exact ⟨sub_pos.mpr hlow, by dsimp [s]; linarith [hble j hj]⟩
  have hloc := hineq i q (hrsub i hqi)
  rw [hlevel i i.2] at hloc
  have hiineq := hloc hlow (by linarith [hble i hi])
  rw [abs_of_pos (hderiv i s (hs i hi))] at hiineq
  have hsum : deriv (fun r => ∑ j ∈ t, θ j r) s = ∑ j ∈ t, deriv (θ j) s := by
    rw [show (fun r => ∑ j ∈ t, θ j r) = ∑ j ∈ t, θ j from
      funext fun _ => (Finset.sum_apply _ _ _).symm]
    exact deriv_sum fun j hj => (hdiff j s (hs j hj)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo (hs j hj))
  change 1 ≤ deriv (fun r => ∑ j ∈ t, θ j r) s * ‖gradG q‖
  rw [hsum]
  exact hiineq.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j hj => (hderiv j s (hs j hj)).le) hi) (norm_nonneg _))

/-- In a finite-dimensional space, the cluster set of a bounded sequence is compact. -/
private lemma kl_cluster_compact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : ℕ → E) (hv : Bornology.IsBounded (Set.range v)) :
    IsCompact {p | MapClusterPt p Filter.atTop v} := by
  let K : Set E := closure (Set.range v)
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hKcompact : IsCompact K := by
    simpa [K] using hv.isCompact_closure
  have hclosed : IsClosed {p | MapClusterPt p Filter.atTop v} := by
    simpa [MapClusterPt] using
      (isClosed_setOf_clusterPt : IsClosed {p | ClusterPt p (Filter.map v Filter.atTop)})
  have hsubset : {p | MapClusterPt p Filter.atTop v} ⊆ K := by
    intro p hp
    exact IsClosed.mem_of_mapClusterPt isClosed_closure hp
      (Filter.Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩)
  exact hKcompact.of_isClosed_subset hclosed hsubset

/-- Convergence of bounded KL proximal-gradient iterates to a critical point. -/
theorem kl_proximal_gradient_converges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f φ : H → ℝ) (x : ℕ → H) (gradf gradφ : H → H) (h L γ ε δ R : ℝ)
    (hbounded : Bornology.IsBounded (Set.range x)) (hR : R = sSup (Set.range fun n ↦ ‖x n‖))
    (hfinite : FiniteDimensional ℝ H) (hC2 : ContDiff ℝ 2 f)
    (hgrad_lipschitz_bounded : ∀ C : Set H, Bornology.IsBounded C → ∃ K : NNReal, LipschitzOnWith K gradf C)
    (hgrad_lipschitz_R : ∀ y z, ‖y‖ ≤ R → ‖z‖ ≤ R → ‖gradf z - gradf y‖ ≤ L * ‖z - y‖)
    (hinf : ∃ m, ∀ z, m ≤ f z) (hγ : 0 < γ) (hε : 0 < ε) (hδ : 0 < δ) (hh : 0 < h) (hstep : h < 2 * γ / L)
    (hKL : HasShiftedKurdykaLojasiewiczProperty
      (fun z : WithLp 2 (H × H) ↦ f z.fst + ‖z.fst - z.snd‖ ^ 2 / (2 * h ^ 2))
      (fun z : WithLp 2 (H × H) ↦ WithLp.toLp 2
        (gradf z.fst + (h ^ 2)⁻¹ • (z.fst - z.snd),
         (h ^ 2)⁻¹ • (z.snd - z.fst))))
    (hdampingPotential : IsDampingPotential φ)
    (hgradf : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0)
    (hgradφ : ∀ z q, HasDerivAt (fun s : ℝ ↦ φ (z + s • q)) (inner ℝ (gradφ z) q) 0)
    (hdamping : ∀ u, γ * ‖u‖ ^ 2 ≤ φ u ∧ (‖u‖ ≤ ε → ‖gradφ u‖ ≤ δ * ‖u‖))
    (proxφ : H → H)
    (hproxφ : ∀ q, IsMinOn (fun p => φ p + (2 * h)⁻¹ * ‖q - p‖ ^ 2)
      Set.univ (proxφ q))
    (hupdate : ∀ n, x (n + 2) = x (n + 1) + h • proxφ ((h⁻¹) • (x (n + 1) - x n) - h • gradf (x (n + 1)))) :
    ∃ xLimit, Filter.Tendsto x Filter.atTop (nhds xLimit) ∧ gradf xLimit = 0 ∧
      Summable (fun n ↦ ‖x (n + 1) - x n‖) := by
  have hR_bdd : BddAbove (Set.range fun n ↦ ‖x n‖) := by
    obtain ⟨r, hr⟩ := hbounded.subset_closedBall 0
    refine (bddAbove_def).mpr ⟨r, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hr ⟨n, rfl⟩
  have hiterates_ball (n : ℕ) : ‖x n‖ ≤ R := by
    rw [hR]
    exact le_csSup hR_bdd ⟨n, rfl⟩
  have hLpos : 0 < L := by
    by_contra hnot
    have hLnonpos : L ≤ 0 := le_of_not_gt hnot
    by_cases hLzero : L = 0
    · rw [hLzero] at hstep
      norm_num at hstep
      linarith
    · have hLneg : L < 0 := lt_of_le_of_ne hLnonpos hLzero
      have hquotneg : 2 * γ / L < 0 := div_neg_of_pos_of_neg (by positivity) hLneg
      linarith
  have hdescent_coeff_pos : 0 < γ - L * h / 2 := by
    have hquot_pos : 0 < 2 * γ / L := div_pos (by positivity) hLpos
    have hstep' : h * L < 2 * γ := (lt_div_iff₀ hLpos).mp hstep
    nlinarith
  let u : ℕ → H := fun n => h⁻¹ • (x (n + 1) - x n)
  have hiterate (n : ℕ) : x (n + 2) - x (n + 1) = h • u (n + 1) := by
    dsimp [u]
    rw [hupdate n]
    simp [smul_smul, hh.ne']
  have huupdate (n : ℕ) :
      u (n + 1) - u n + h • gradφ (u (n + 1)) + h • gradf (x (n + 1)) = 0 := by
    let q : H := h⁻¹ • (x (n + 1) - x n) - h • gradf (x (n + 1))
    have heuler := kl_pg_proximal_euler φ gradφ proxφ h hh hgradφ hproxφ q
    have hup := hupdate n
    have hprox : proxφ q = u (n + 1) := by
      dsimp [q, u]
      rw [hup]
      simp [smul_smul, hh.ne']
    rw [hprox] at heuler
    have hscaled := congrArg (fun v => h • v) heuler
    change h • (gradφ (u (n + 1)) + h⁻¹ • (u (n + 1) - q)) = h • 0 at hscaled
    rw [smul_add, smul_smul] at hscaled
    simp [hh.ne'] at hscaled
    dsimp [q, u] at hscaled ⊢
    convert hscaled using 1 <;> module
  let W : ℕ → ℝ := fun n => f (x (n + 1)) + ‖u n‖ ^ 2 / 2
  have henergy := kl_pg_energy_descent_general f φ W x u gradf gradφ h L γ hh R
    hiterates_ball hgradf hgrad_lipschitz_R hinf hdampingPotential (fun q => (hdamping q).1)
    hgradφ hiterate huupdate (by intro n; rfl)
  have hsqsum : Summable (fun n => ‖u n‖ ^ 2) :=
    henergy.2 (by linarith [hdescent_coeff_pos]) |>.1
  have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) :=
    henergy.2 (by linarith [hdescent_coeff_pos]) |>.2
  have hvelocity_zero : Filter.Tendsto (fun n => x (n + 2) - x (n + 1)) Filter.atTop (nhds 0) := by
    have hshift := hu_zero.comp (Filter.tendsto_add_atTop_nat 1)
    have hv : Filter.Tendsto (fun n => h • u (n + 1)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using hshift.const_smul h
    simpa only [hiterate] using hv
  have hW_energy (n : ℕ) :
      W n = f (x (n + 1)) + ‖x (n + 1) - x n‖ ^ 2 / (2 * h ^ 2) := by
    dsimp [W, u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
    field_simp [hh.ne']
  have hdescent (n : ℕ) :
      W (n + 1) - W n + h * (γ - L * h / 2) * ‖u (n + 1)‖ ^ 2 ≤ 0 := henergy.1 n
  have hWanti : Antitone W := by
    apply antitone_nat_of_succ_le
    intro n
    have hn := hdescent n
    have hterm_nonneg : 0 ≤ h * (γ - L * h / 2) * ‖u (n + 1)‖ ^ 2 := by
      positivity
    linarith
  obtain ⟨m, hm⟩ := hinf
  have hWlower (n : ℕ) : m ≤ W n := by
    rw [hW_energy n]
    have hquad : 0 ≤ ‖x (n + 1) - x n‖ ^ 2 / (2 * h ^ 2) := by
      positivity
    linarith [hm (x (n + 1))]
  have hWbelow : BddBelow (Set.range W) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hWlower n
  have hWlim : Filter.Tendsto W Filter.atTop (nhds (sInf (Set.range W))) := by
    simpa only [iInf_subtype'] using tendsto_atTop_ciInf hWanti hWbelow
  letI : FiniteDimensional ℝ H := hfinite
  let P := WithLp 2 (H × H)
  let z : ℕ → P := fun n => WithLp.toLp 2 (x (n + 1), x n)
  let G : P → ℝ := fun q => f q.fst + ‖q.fst - q.snd‖ ^ 2 / (2 * h ^ 2)
  let gradG : P → P := fun q => WithLp.toLp 2
    (gradf q.fst + (h ^ 2)⁻¹ • (q.fst - q.snd), (h ^ 2)⁻¹ • (q.snd - q.fst))
  let e := sInf (Set.range W)
  have hzW (n : ℕ) : W n = G (z n) := hW_energy n
  have hGcont : Continuous G := hKL.1.continuous
  have hnext (n : ℕ) : x (n + 1) - x n = h • u n := by
    simp [u, smul_smul, hh.ne']
  have hinc0 : Filter.Tendsto (fun n => x (n + 1) - x n) Filter.atTop (nhds 0) := by
    simpa only [hnext, smul_zero] using hu_zero.const_smul h
  have hu1 : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (nhds 0) :=
    hu_zero.comp (Filter.tendsto_add_atTop_nat 1)
  have hsmall : ∀ᶠ n in Filter.atTop, ‖u (n + 1)‖ ≤ ε := by
    have ht : Filter.Tendsto (fun n => ‖u (n + 1)‖) Filter.atTop (nhds 0) := by
      simpa using hu1.norm
    exact (ht.eventually (gt_mem_nhds hε)).mono fun _ hn => hn.le
  have hφ0 : Filter.Tendsto (fun n => gradφ (u (n + 1))) Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Filter.Tendsto (fun n => δ * ‖u (n + 1)‖) Filter.atTop (nhds 0) := by
      simpa using hu1.norm.const_mul δ
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hsmall.mono fun n hn => (hdamping (u (n + 1))).2 hn) hlim
  have hforce (n : ℕ) :
      gradf (x (n + 1)) = h⁻¹ • (u n - u (n + 1)) - gradφ (u (n + 1)) := by
    have he := congrArg (fun v : H => h⁻¹ • v) (huupdate n)
    simp only [smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul, smul_zero] at he
    calc
      _ = gradf (x (n + 1)) -
          (h⁻¹ • u (n + 1) - h⁻¹ • u n + gradφ (u (n + 1)) + gradf (x (n + 1))) := by
        rw [he, sub_zero]
      _ = _ := by rw [smul_sub]; abel
  have hf0 : Filter.Tendsto (fun n => gradf (x (n + 1))) Filter.atTop (nhds 0) := by
    simpa only [hforce, sub_zero, smul_zero] using
      ((hu_zero.sub hu1).const_smul h⁻¹).sub hφ0
  have hfcont : Continuous gradf := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨K, hK⟩ := hgrad_lipschitz_bounded (Metric.closedBall y 1) Metric.isBounded_closedBall
    exact (hK.continuousOn y (Metric.mem_closedBall_self zero_le_one)).continuousAt
      (Metric.closedBall_mem_nhds y zero_lt_one)
  have hzbounded : Bornology.IsBounded (Set.range z) := by
    obtain ⟨B, hB⟩ := hbounded.exists_norm_le
    apply (Metric.isBounded_iff_subset_closedBall (0 : P)).2
    refine ⟨2 * max B 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have ha := (hB _ (Set.mem_range_self (n + 1))).trans (le_max_left B 0)
    have hb := (hB _ (Set.mem_range_self n)).trans (le_max_left B 0)
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (z n)
    change ‖z n‖ ^ 2 = ‖x (n + 1)‖ ^ 2 + ‖x n‖ ^ 2 at hsq
    nlinarith [norm_nonneg (z n), norm_nonneg (x (n + 1)), norm_nonneg (x n),
      le_max_right B 0, mul_nonneg (sub_nonneg.mpr ha)
        (add_nonneg (le_max_right B 0) (norm_nonneg (x (n + 1)))),
      mul_nonneg (sub_nonneg.mpr hb)
        (add_nonneg (le_max_right B 0) (norm_nonneg (x n)))]
  let S : Set P := {q | MapClusterPt q Filter.atTop z}
  have hS : IsCompact S := kl_cluster_compact z hzbounded
  letI : ProperSpace P := FiniteDimensional.proper ℝ P
  have hK : IsCompact (closure (Set.range z)) := hzbounded.isCompact_closure
  have hzK (n : ℕ) : z n ∈ closure (Set.range z) := subset_closure (Set.mem_range_self n)
  have hSne : S.Nonempty := by
    obtain ⟨q, _, hq⟩ := hK.exists_mapClusterPt (u := z) (f := Filter.atTop)
      (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hzK))
    exact ⟨q, hq⟩
  have hcluster (q : P) (hq : q ∈ S) : gradG q = 0 ∧ G q = e := by
    obtain ⟨ψ, hψ, hzψ⟩ := (show MapClusterPt q Filter.atTop z from hq).tendsto_subseq
    have hfst : Filter.Tendsto (fun n => x (ψ n + 1)) Filter.atTop (nhds q.fst) :=
      ((WithLp.continuous_fst 2 H H).tendsto q).comp hzψ
    have hsnd : Filter.Tendsto (fun n => x (ψ n)) Filter.atTop (nhds q.snd) :=
      ((WithLp.continuous_snd 2 H H).tendsto q).comp hzψ
    have hd : q.fst - q.snd = 0 := tendsto_nhds_unique (hfst.sub hsnd)
      (hinc0.comp hψ.tendsto_atTop)
    have hfq : gradf q.fst = 0 := tendsto_nhds_unique ((hfcont.tendsto q.fst).comp hfst)
      (hf0.comp hψ.tendsto_atTop)
    refine ⟨?_, tendsto_nhds_unique ((hGcont.tendsto q).comp hzψ) ?_⟩
    · have heq := sub_eq_zero.mp hd
      simp [gradG, ← heq, hfq]
      rfl
    · simpa only [Function.comp_def, ← hzW] using hWlim.comp hψ.tendsto_atTop
  obtain ⟨U, hU, hSU, η, hη, θ, _, hθconc, hθmono, hθdiff, hθpos, hθzero, hθ⟩ :=
    kl_uniformized_shifted G gradG hKL S hS hSne e
      (fun q hq => (hcluster q hq).1) (fun q hq => (hcluster q hq).2)
  have hUz : ∀ᶠ n in Filter.atTop, z n ∈ U := by
    by_contra hn
    have hbad : ∃ᶠ n in Filter.atTop, z n ∈ closure (Set.range z) ∩ Uᶜ := by
      exact (Filter.not_eventually.mp hn).mono fun n hn => ⟨hzK n, hn⟩
    obtain ⟨q, hq, hc⟩ := (hK.inter_right hU.isClosed_compl).exists_mapClusterPt_of_frequently hbad
    exact hq.2 (hSU hc)
  let a : ℕ → ℝ := fun n => ‖x (n + 1) - x n‖
  let C : ℝ := h * (γ - L * h / 2) * h⁻¹ ^ 2
  have hC : 0 < C := by positivity
  have ha (n : ℕ) : 0 ≤ a n := norm_nonneg _
  have hu_norm (n : ℕ) : ‖u n‖ = h⁻¹ * a n := by
    simp [u, a, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.le]
  have henergy_step (n : ℕ) : C * a (n + 1) ^ 2 ≤ W n - W (n + 1) := by
    have hs := hdescent n
    rw [hu_norm, mul_pow] at hs
    dsimp [C]
    linarith only [hs]
  let K : ℝ := h⁻¹ * h⁻¹ + δ * h⁻¹ + 2 * (h ^ 2)⁻¹
  have hKpos : 0 < K := by positivity
  have hKbound (n : ℕ) (hn : ‖u (n + 1)‖ ≤ ε) :
      ‖gradG (z n)‖ ≤ K * (a n + a (n + 1)) := by
    let d := x (n + 1) - x n
    let v := (h ^ 2)⁻¹ • d
    have hv : ‖v‖ = (h ^ 2)⁻¹ * a n := by
      simp [v, d, a, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    have hg : ‖gradf (x (n + 1))‖ ≤
        h⁻¹ * (‖u n‖ + ‖u (n + 1)‖) + δ * ‖u (n + 1)‖ := by
      rw [hforce]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ((hdamping _).2 hn))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hh.le)
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (gradG (z n))
    have hrev : (h ^ 2)⁻¹ • (x n - x (n + 1)) = -v := by
      dsimp [v, d]
      rw [← smul_neg, neg_sub]
    change ‖gradG (z n)‖ ^ 2 = ‖gradf (x (n + 1)) + v‖ ^ 2 +
      ‖(h ^ 2)⁻¹ • (x n - x (n + 1))‖ ^ 2 at hsq
    rw [hrev, norm_neg] at hsq
    have hpair : ‖gradG (z n)‖ ≤ ‖gradf (x (n + 1)) + v‖ + ‖v‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      nlinarith only [hsq, mul_nonneg (norm_nonneg (gradf (x (n + 1)) + v)) (norm_nonneg v)]
    have htri : ‖gradf (x (n + 1)) + v‖ + ‖v‖ ≤
        (‖gradf (x (n + 1))‖ + ‖v‖) + ‖v‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    refine hpair.trans (htri.trans ?_)
    rw [hv]
    rw [hu_norm, hu_norm] at hg
    dsimp [K]
    nlinarith [mul_nonneg (mul_nonneg hδ.le (inv_nonneg.mpr hh.le)) (ha n),
      mul_nonneg (inv_nonneg.mpr (sq_nonneg h)) (ha (n + 1))]
  let g : ℕ → ℝ := fun n => W n - e
  have hg0 (n : ℕ) : 0 ≤ g n := sub_nonneg.mpr (csInf_le hWbelow (Set.mem_range_self n))
  have hgmon : Antitone g := fun _ _ hnm => sub_le_sub_right (hWanti hnm) e
  have hglim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    simpa only [g, e, sub_self] using hWlim.sub (tendsto_const_nhds (x := e))
  have hsmallGap : ∀ᶠ n in Filter.atTop, g n < η := hglim.eventually (gt_mem_nhds hη)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hUz.and (hsmall.and hsmallGap))
  let b : ℕ → ℝ := fun n => θ (g n)
  have hb0 (n : ℕ) (hn : N ≤ n) : 0 ≤ b n := by
    have he := hθmono.monotoneOn ⟨le_rfl, hη.le⟩ ⟨hg0 n, (hN n hn).2.2.le⟩ (hg0 n)
    simpa [b, hθzero] using he
  have hrecur (n : ℕ) (hn : N ≤ n) :
      3 * a (n + 1) ≤ a n + 4 * (K / C) * (b n - b (n + 1)) := by
    obtain ⟨hnU, hnu, hng⟩ := hN n hn
    have hle : g (n + 1) ≤ g n := hgmon (Nat.le_succ n)
    have hgn : g n ∈ Set.Icc 0 η := ⟨hg0 n, hng.le⟩
    have hgn1 : g (n + 1) ∈ Set.Icc 0 η := ⟨hg0 _, hle.trans hng.le⟩
    have hbn : 0 ≤ b n - b (n + 1) := sub_nonneg.mpr (hθmono.monotoneOn hgn1 hgn hle)
    by_cases heq : g (n + 1) = g n
    · have hw : W n - W (n + 1) = 0 := by dsimp [g] at heq; linarith
      have haz : a (n + 1) = 0 := by
        have he := henergy_step n
        rw [hw] at he
        by_contra ha'
        exact (not_lt_of_ge he) (mul_pos hC (sq_pos_of_ne_zero ha'))
      rw [haz, mul_zero]
      exact add_nonneg (ha n) (mul_nonneg (by positivity) hbn)
    have hlt : g (n + 1) < g n := lt_of_le_of_ne hle heq
    have hgi : g n ∈ Set.Ioo 0 η := ⟨(hg0 _).trans_lt hlt, hng⟩
    have hp := hθpos _ hgi
    have hder := (hθdiff _ hgi).differentiableAt (isOpen_Ioo.mem_nhds hgi)
    have hsl := hθconc.le_slope_of_hasDerivAt hgn1 hgn hlt hder.hasDerivAt
    rw [slope_def_field] at hsl
    have hθstep : deriv θ (g n) * (W n - W (n + 1)) ≤ b n - b (n + 1) := by
      have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hsl
      have he : g n - g (n + 1) = W n - W (n + 1) := by simp [g]
      simpa only [he, b] using hmul
    have hKLstep : 1 ≤ deriv θ (g n) * ‖gradG (z n)‖ := by
      change 1 ≤ deriv θ (W n - e) * ‖gradG (z n)‖
      rw [hzW n]
      apply hθ _ hnU
      · rw [← hzW]
        exact sub_pos.mp hgi.1
      · rw [← hzW]
        linarith only [hng, show g n = W n - e by rfl]
    have hsq : C * a (n + 1) ^ 2 ≤ (b n - b (n + 1)) * (K * (a n + a (n + 1))) := calc
      _ = 1 * (C * a (n + 1) ^ 2) := (one_mul _).symm
      _ ≤ (deriv θ (g n) * ‖gradG (z n)‖) * (C * a (n + 1) ^ 2) :=
        mul_le_mul_of_nonneg_right hKLstep (by positivity)
      _ = (deriv θ (g n) * (C * a (n + 1) ^ 2)) * ‖gradG (z n)‖ := by ring
      _ ≤ (b n - b (n + 1)) * ‖gradG (z n)‖ :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (henergy_step n) hp.le).trans hθstep) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hKbound n hnu) hbn
    let D : ℝ := K / C * (b n - b (n + 1))
    have hD : 0 ≤ D := mul_nonneg (div_nonneg hKpos.le hC.le) hbn
    have hdiv : a (n + 1) ^ 2 ≤ D * (a n + a (n + 1)) := by
      calc
        a (n + 1) ^ 2 ≤ ((b n - b (n + 1)) * (K * (a n + a (n + 1)))) / C :=
          (le_div_iff₀ hC).mpr (by simpa only [mul_comm (a (n + 1) ^ 2) C] using hsq)
        _ = D * (a n + a (n + 1)) := by dsimp [D]; ring
    have ham : a (n + 1) ≤ (a n + a (n + 1)) / 4 + D := by
      apply (sq_le_sq₀ (ha _) (by linarith [ha n, ha (n + 1)])).mp
      nlinarith only [hdiv, sq_nonneg ((a n + a (n + 1)) / 4 - D)]
    have hr : 3 * a (n + 1) ≤ a n + 4 * D := by linarith only [ham]
    simpa only [D, mul_assoc] using hr
  have htel (m : ℕ) : 2 * ∑ i ∈ Finset.range m, a (N + (i + 1)) ≤
      a N - a (N + m) + (4 * (K / C)) * (b N - b (N + m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      have hr := hrecur (N + m) (Nat.le_add_right N m)
      linarith only [ih, hr]
  have hsum : Summable a := by
    apply (summable_nat_add_iff (f := a) (N + 1)).mp
    apply summable_of_sum_range_le (fun i => ha (i + (N + 1)))
      (c := (a N + 4 * (K / C) * b N) / 2)
    intro m
    have heq : (∑ i ∈ Finset.range m, a (N + (i + 1))) =
        ∑ i ∈ Finset.range m, a (i + (N + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      omega
    have h := htel m
    rw [heq] at h
    have hnon := mul_nonneg (show 0 ≤ 4 * (K / C) by positivity) (hb0 (N + m) (Nat.le_add_right N m))
    nlinarith only [h, hnon, ha (N + m)]
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist (by
    simpa only [a, dist_eq_norm, norm_sub_rev, Nat.succ_eq_add_one] using hsum)
  obtain ⟨xLimit, hxlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx1 := hxlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hcrit := tendsto_nhds_unique ((hfcont.tendsto xLimit).comp hx1) hf0
  exact ⟨xLimit, hxlim, hcrit, hsum⟩
