import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_3
import Foundation.Optimization.DescentStructures

private theorem quasiGradient_energy_descent_at {n : Type*}
    [NormedAddCommGroup n] [InnerProductSpace ℝ n]
    (F : n → n) (z zdot : ℝ → n) (E : n → ℝ) (α R : ℝ)
    (gradE : n → n) (hstructure : HasQuasiGradientStructure E gradE F (Metric.closedBall 0 R) α)
    (hE_diff : Differentiable ℝ E) (t : ℝ) (hbounded : ‖z t‖ ≤ R)
    (hflow : HasDerivAt z (zdot t) t ∧ zdot t + F (z t) = 0) :
    deriv (fun s ↦ E (z s)) t ≤ -α * ‖gradE (z t)‖ * ‖F (z t)‖ := by
  rcases hstructure with ⟨-, -, hdir, -, -, hangle, -⟩
  have hzball : z t ∈ Metric.closedBall 0 R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hbounded
  have hline : HasDerivAt (fun s : ℝ ↦ E (z t + s • zdot t))
      (fderiv ℝ E (z t) (zdot t)) 0 := by
    convert (hE_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 (z t)).add ((hasDerivAt_id 0).smul_const (zdot t)))) using 1;
      simp
  have hfderiv : fderiv ℝ E (z t) (zdot t) = inner ℝ (gradE (z t)) (zdot t) := by
    rw [← hline.deriv]
    exact (hdir (z t) (zdot t)).deriv
  have hcomp := hE_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t hflow.1
  have hE : deriv (fun s : ℝ ↦ E (z s)) t = inner ℝ (gradE (z t)) (zdot t) := by
    rw [show (fun s : ℝ ↦ E (z s)) = E ∘ z by rfl, hcomp.deriv, hfderiv]
  rw [hE]
  have hzdot : zdot t = -F (z t) := by
    exact eq_neg_of_add_eq_zero_left hflow.2
  rw [hzdot, inner_neg_right]
  convert neg_le_neg (hangle (z t) hzball) using 1; ring

/-- The quasi-gradient angle condition makes the energy decrease along a flow. -/
theorem quasiGradient_energy_descent {n : Type*} [NormedAddCommGroup n] [InnerProductSpace ℝ n]
    (F : n → n) (z zdot : ℝ → n) (E : n → ℝ) (α R : ℝ)
    (hbounded : ∀ t : ℝ, ‖z t‖ ≤ R)
    (hflow : ∀ t, HasDerivAt z (zdot t) t ∧ zdot t + F (z t) = 0)
    (gradE : n → n) (hstructure : HasQuasiGradientStructure E gradE F (Metric.closedBall 0 R) α)
    (hE_diff : Differentiable ℝ E) :
    ∀ t : ℝ, deriv (fun s ↦ E (z s)) t ≤ -α * ‖gradE (z t)‖ * ‖F (z t)‖ :=
  fun t ↦ quasiGradient_energy_descent_at F z zdot E α R gradE hstructure hE_diff t
    (hbounded t) (hflow t)

/-- A bounded finite-dimensional trajectory has energy bounded below whenever the energy is continuous. -/
theorem quasiGradient_energy_bddBelow {n : Type*} [NormedAddCommGroup n] [InnerProductSpace ℝ n]
    [FiniteDimensional ℝ n] (z : ℝ → n) (E : n → ℝ) (R : ℝ)
    (hbounded : ∀ t : ℝ, ‖z t‖ ≤ R) (hE : Continuous E) :
    BddBelow (Set.range fun t : ℝ ↦ E (z t)) := by
  have hcompact : IsCompact (Metric.closedBall (0 : n) R) := isCompact_closedBall 0 R
  obtain ⟨m, hm⟩ := hcompact.bddBelow_image hE.continuousOn
  refine ⟨m, ?_⟩
  intro y hy
  rcases hy with ⟨t, rfl⟩
  apply hm
  refine ⟨z t, ?_, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hbounded t

/-- Along a quasi-gradient flow, velocity is the negative vector field. -/
theorem quasiGradient_velocity {n : Type*} [NormedAddCommGroup n] [InnerProductSpace ℝ n]
    (F : n → n) (z zdot : ℝ → n)
    (hflow : ∀ t, HasDerivAt z (zdot t) t ∧ zdot t + F (z t) = 0) :
    ∀ t : ℝ, zdot t = -F (z t) ∧ ‖zdot t‖ = ‖F (z t)‖ := by
  intro t
  have hvelocity : zdot t = -F (z t) := eq_neg_of_add_eq_zero_left (hflow t).2
  exact ⟨hvelocity, by rw [hvelocity, norm_neg]⟩

/-- The energy of a bounded quasi-gradient flow has a finite limit at `+∞`. -/
theorem quasiGradient_energy_tendsto {n : Type*} [NormedAddCommGroup n]
    [InnerProductSpace ℝ n] [FiniteDimensional ℝ n]
    (F : n → n) (z zdot : ℝ → n) (E : n → ℝ) (α R : ℝ)
    (hbounded : ∀ t : ℝ, ‖z t‖ ≤ R)
    (hflow : ∀ t, HasDerivAt z (zdot t) t ∧ zdot t + F (z t) = 0)
    (gradE : n → n) (hstructure : HasQuasiGradientStructure E gradE F (Metric.closedBall 0 R) α)
    (hE_diff : Differentiable ℝ E) :
    ∃ ell : ℝ, Filter.Tendsto (fun t : ℝ ↦ E (z t)) Filter.atTop (nhds ell) := by
  have hdescent :=
    quasiGradient_energy_descent F z zdot E α R hbounded hflow gradE hstructure hE_diff
  have halpha : 0 < α := hstructure.2.2.2.2.1
  have hdescent_nonpos : ∀ t : ℝ, deriv (fun s ↦ E (z s)) t ≤ 0 := by
    intro t
    have hnonneg : 0 ≤ α * ‖gradE (z t)‖ * ‖F (z t)‖ := by positivity
    linarith [hdescent t]
  have hz_differentiable : Differentiable ℝ z := by
    intro t
    exact (hflow t).1.differentiableAt
  have henergy_differentiable : Differentiable ℝ (fun s ↦ E (z s)) :=
    hE_diff.comp hz_differentiable
  have henergy_antitone : Antitone (fun s ↦ E (z s)) :=
    antitone_of_deriv_nonpos henergy_differentiable hdescent_nonpos
  have henergy_bddBelow : BddBelow (Set.range fun t : ℝ ↦ E (z t)) :=
    quasiGradient_energy_bddBelow z E R hbounded hE_diff.continuous
  refine ⟨sInf (Set.range fun t : ℝ ↦ E (z t)), ?_⟩
  change Filter.Tendsto (fun t : ℝ ↦ E (z t)) Filter.atTop
    (nhds (⨅ t : ℝ, E (z t)))
  exact tendsto_atTop_ciInf henergy_antitone henergy_bddBelow

/-- The infimum energy limit is a lower bound for every point on the trajectory. -/
theorem quasiGradient_energy_limit_le {n : Type*} [NormedAddCommGroup n]
    (z : ℝ → n) (E : n → ℝ) (ell : ℝ)
    (hbounded : BddBelow (Set.range fun t : ℝ ↦ E (z t)))
    (hell : ell = sInf (Set.range fun t : ℝ ↦ E (z t))) :
    ∀ t : ℝ, ell ≤ E (z t) := by
  intro t
  rw [hell]
  exact csInf_le hbounded ⟨t, rfl⟩

/-- Subtracting the limiting energy turns energy convergence into convergence to zero. -/
theorem quasiGradient_energy_gap_tendsto {n : Type*} [NormedAddCommGroup n]
    (z : ℝ → n) (E : n → ℝ) (ell : ℝ)
    (hell : Filter.Tendsto (fun t : ℝ ↦ E (z t)) Filter.atTop (nhds ell)) :
    Filter.Tendsto (fun t : ℝ ↦ E (z t) - ell) Filter.atTop (nhds 0) := by
  convert hell.sub tendsto_const_nhds using 1; simp

/-- A convergent trajectory has energy equal to its previously computed energy limit. -/
theorem quasiGradient_limit_energy_eq {n : Type*} [NormedAddCommGroup n]
    [InnerProductSpace ℝ n] (z : ℝ → n) (E : n → ℝ) (zLimit : n) (ell : ℝ)
    (hE : Continuous E) (hz : Filter.Tendsto z Filter.atTop (nhds zLimit))
  (hell : Filter.Tendsto (fun t : ℝ ↦ E (z t)) Filter.atTop (nhds ell)) :
    E zLimit = ell := by
  apply tendsto_nhds_unique (hE.continuousAt.tendsto.comp hz) hell

/-- Once a trajectory converges to a rest point, its velocity converges to zero. -/
theorem quasiGradient_velocity_tendsto_zero {n : Type*} [NormedAddCommGroup n]
    [InnerProductSpace ℝ n] (F : n → n) (z zdot : ℝ → n) (zLimit : n)
    (hflow : ∀ t, HasDerivAt z (zdot t) t ∧ zdot t + F (z t) = 0)
    (hF : ContinuousAt F zLimit) (hzero : F zLimit = 0)
    (hz : Filter.Tendsto z Filter.atTop (nhds zLimit)) :
    Filter.Tendsto zdot Filter.atTop (nhds 0) := by
  have hvelocity : zdot = fun t ↦ -F (z t) := by
    funext t
    exact eq_neg_of_add_eq_zero_left (hflow t).2
  rw [hvelocity]
  simpa [hzero] using (continuousAt_neg.tendsto.comp (hF.tendsto.comp hz))

/-- The local Lipschitz clause of a quasi-gradient structure makes its field continuous. -/
theorem quasiGradient_field_continuous {n : Type*} [NormedAddCommGroup n]
    [InnerProductSpace ℝ n] (E : n → ℝ) (gradE F : n → n) (Γ : Set n) (α : ℝ)
    (hstructure : HasQuasiGradientStructure E gradE F Γ α) : Continuous F := by
  apply LocallyLipschitz.continuous
  intro x
  rcases hstructure.2.2.2.1 x with ⟨U, hU, K, hK⟩
  exact ⟨K, U, hU, hK⟩

/-- The velocity of a quasi-gradient flow is continuous. -/
theorem quasiGradient_velocity_continuous {n : Type*} [NormedAddCommGroup n]
    [InnerProductSpace ℝ n] (F : n → n) (z zdot : ℝ → n) (E : n → ℝ)
    (gradE : n → n) (Γ : Set n) (α : ℝ)
    (hflow : ∀ t, HasDerivAt z (zdot t) t ∧ zdot t + F (z t) = 0)
    (hstructure : HasQuasiGradientStructure E gradE F Γ α) : Continuous zdot := by
  have hzDiff : Differentiable ℝ z := by
    intro t
    exact (hflow t).1.differentiableAt
  have hz : Continuous z := hzDiff.continuous
  have hF : Continuous F := quasiGradient_field_continuous E gradE F Γ α hstructure
  have hvelocity : zdot = fun t ↦ -F (z t) := by
    funext t
    exact eq_neg_of_add_eq_zero_left (hflow t).2
  rw [hvelocity]
  exact (hF.comp hz).neg

private theorem quasiGradient_cluster_rest {n : Type*} [NormedAddCommGroup n]
    [InnerProductSpace ℝ n] [FiniteDimensional ℝ n]
    (F : n → n) (z zdot : ℝ → n) (E : n → ℝ) (gradE : n → n) (α R : ℝ)
    (hbounded : ∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ R)
    (hderiv : ∀ t, HasDerivAt z (zdot t) t)
    (hvelocity : ∀ t, 0 ≤ t → zdot t = -F (z t))
    (hstructure : HasQuasiGradientStructure E gradE F (Metric.closedBall 0 R) α)
    (hKL : HasKLProperty E gradE) {c : n} (hc : c ∈ Metric.closedBall 0 R)
    (hmin : ∀ t, 0 ≤ t → E c ≤ E (z t)) (σ : ℕ → ℕ)
    (hcluster : Filter.Tendsto (fun k ↦ z (σ k)) Filter.atTop (nhds c)) :
    F c = 0 := by
  by_contra hne
  have halpha := hstructure.2.2.2.2.1
  have hgrad : gradE c ≠ 0 := fun h ↦ hne ((hstructure.2.2.2.2.2.2 c hc).mp h)
  let L := fderiv ℝ E c
  let k := inner ℝ (gradE c) (F c)
  have hk : 0 < k :=
    (mul_pos (mul_pos halpha (norm_pos_iff.mpr hgrad)) (norm_pos_iff.mpr hne)).trans_le
      (hstructure.2.2.2.2.2.1 c hc)
  have hLc : L (-F c) = -k := by
    dsimp [L, k]
    rw [hKL.2.1, inner_neg_right]
  have hF := quasiGradient_field_continuous E gradE F _ α hstructure
  have hzball (t : ℝ) (ht : 0 ≤ t) : z t ∈ Metric.closedBall (0 : n) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hbounded t ht
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : n) R).bddAbove_image hF.norm.continuousOn
  let M := max 1 M₀
  have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
  have hspeed (t : ℝ) (ht : 0 ≤ t) : ‖zdot t‖ ≤ M := by
    rw [hvelocity t ht, norm_neg]
    exact (hM₀ ⟨z t, hzball t ht, rfl⟩).trans (le_max_right _ _)
  have hslope : ∀ᶠ y in nhds c, L (-F y) < -(k / 2) := by
    have hc' : L (-F c) < -(k / 2) := by rw [hLc]; linarith
    exact ((L.continuous.comp hF.neg).continuousAt (x := c)).tendsto.eventually
      (gt_mem_nhds hc')
  have herror := (hKL.1 c).hasFDerivAt.isLittleO.def
    (show 0 < k / (8 * (M + 1)) by positivity)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hslope.and herror)
  let d := ρ / (2 * (M + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hMd : (M + 1) * d = ρ / 2 := by
    dsimp [d]
    field_simp [show M + 1 ≠ 0 by positivity]
  have hnear : 0 < min d (k * d / (8 * (‖L‖ + 1))) :=
    lt_min hd (by positivity)
  obtain ⟨i, hi⟩ := ((Metric.tendsto_nhds.mp hcluster) _ hnear).exists
  let t : ℝ := σ i
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hti : ‖z t - c‖ < min d (k * d / (8 * (‖L‖ + 1))) := by
    simpa [t, dist_eq_norm] using hi
  have ht1 := hti.trans_le (min_le_left _ _)
  have ht2 := hti.trans_le (min_le_right _ _)
  have hlocal (r : ℝ) (hr : r ∈ Set.Icc t (t + d)) : z r ∈ Metric.ball c ρ := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ ↦ (hderiv u).hasDerivWithinAt) (fun u hu ↦ hspeed u (ht.trans hu.1)) r hr
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖z r - c‖ ≤ ‖z r - z t‖ + ‖z t - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < (M + 1) * d := by
        have hn := mul_le_mul_of_nonneg_left (show r - t ≤ d by linarith [hr.2]) hM.le
        linarith
      _ < ρ := by rw [hMd]; linarith
  let G : ℝ → ℝ := fun r ↦ L (z r - c) + (k / 2) * (r - t)
  have hG (r : ℝ) : HasDerivAt G (L (zdot r) + k / 2) r := by
    convert (L.hasFDerivAt.comp_hasDerivAt r ((hderiv r).sub_const c)).add
      (((hasDerivAt_id r).sub_const t).const_mul (k / 2)) using 1
    ring
  have hanti : AntitoneOn G (Set.Icc t (t + d)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun r ↦ (hG r).continuousAt).continuousOn
    · exact fun r _ ↦ (hG r).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hG r).deriv, hvelocity r (ht.trans hr'.1)]
      have hs := (hρsub (hlocal r hr')).1
      linarith
  have htd : t ≤ t + d := by linarith
  have hright : t + d ∈ Set.Icc t (t + d) := ⟨htd, le_rfl⟩
  have hlinear := hanti ⟨le_rfl, htd⟩ hright htd
  have hLsmall : L (z t - c) ≤ k * d / 8 := by
    have hnorm := L.le_opNorm (z t - c)
    have hprod : (‖L‖ + 1) * ‖z t - c‖ < k * d / 8 := by
      have h := (lt_div_iff₀ (show 0 < 8 * (‖L‖ + 1) by positivity)).mp ht2
      linarith
    rw [Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans (hnorm.trans (le_of_lt (by linarith [norm_nonneg (z t - c)])))
  have hdist : ‖z (t + d) - c‖ ≤ (M + 1) * d := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ ↦ (hderiv u).hasDerivWithinAt) (fun u hu ↦ hspeed u (ht.trans hu.1))
      (t + d) hright
    calc
      ‖z (t + d) - c‖ ≤ ‖z (t + d) - z t‖ + ‖z t - c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (M + 1) * d := by linarith
  have herr := (hρsub (hlocal (t + d) hright)).2
  have herrbound : ‖E (z (t + d)) - E c - L (z (t + d) - c)‖ ≤ k * d / 8 := by
    refine herr.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_)
    field_simp [show M + 1 ≠ 0 by positivity]
  dsimp [G] at hlinear
  have hf : E (z (t + d)) - E c - L (z (t + d) - c) ≤ k * d / 8 :=
    (abs_le.mp (by simpa only [Real.norm_eq_abs] using herrbound)).2
  linarith [hf, hmin (t + d) (ht.trans htd), mul_pos hk hd]

/-- A bounded forward quasi-gradient KL trajectory converges with finite length.
Only the restriction to nonnegative time must lie in the ball and solve the ODE.
The differentiable path and continuous velocity represent a C¹ extension. -/
theorem kl_quasi_gradient_convergence_forward {n : Type*}
    [NormedAddCommGroup n] [InnerProductSpace ℝ n]
    [FiniteDimensional ℝ n]
    (F : n → n) (z zdot : ℝ → n) (E : n → ℝ) (α R : ℝ)
    (_hR : R ≥ sSup (Set.range fun t : Set.Ici (0 : ℝ) ↦ ‖z t‖))
    (hbounded : ∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ R)
    (hderiv : ∀ t, HasDerivAt z (zdot t) t) (hzdot : Continuous zdot)
    (hflow : ∀ t, 0 ≤ t → zdot t + F (z t) = 0)
    (gradE : n → n) (hstructure : HasQuasiGradientStructure E gradE F (Metric.closedBall 0 R) α)
    (hKL : HasKLProperty E gradE) :
    ∃ zLimit, F zLimit = 0 ∧ Filter.Tendsto z Filter.atTop (nhds zLimit) ∧
      MeasureTheory.IntegrableOn (fun t ↦ ‖zdot t‖) (Set.Ici 0) ∧ Filter.Tendsto zdot Filter.atTop (nhds 0) ∧
      ∃ (η : ℝ) (U : Set n) (θ : ℝ → ℝ) (T : ℝ),
        0 < η ∧ U ∈ nhds zLimit ∧ 0 ≤ T ∧
        ContinuousOn θ (Set.Ico 0 η) ∧ ConcaveOn ℝ (Set.Ico 0 η) θ ∧
        MonotoneOn θ (Set.Ico 0 η) ∧ θ 0 = 0 ∧ ContDiffOn ℝ 1 θ (Set.Ioo 0 η) ∧
        (∀ y ∈ U, E zLimit < E y → E y < E zLimit + η →
          1 ≤ deriv θ (E y - E zLimit) * ‖gradE y‖) ∧
        ∀ t, T ≤ t → (E (z t) - E zLimit) ∈ Set.Ico 0 η ∧
          ‖z t - zLimit‖ ≤ α⁻¹ * θ (E (z t) - E zLimit) := by
  have hE_diff := hKL.1
  have hzDiff : Differentiable ℝ z := fun t ↦ (hderiv t).differentiableAt
  have hdescent (t : ℝ) (ht : 0 ≤ t) :=
    quasiGradient_energy_descent_at F z zdot E α R gradE hstructure hE_diff t
      (hbounded t ht) ⟨hderiv t, hflow t ht⟩
  have hvelocity (t : ℝ) (ht : 0 ≤ t) : zdot t = -F (z t) :=
    eq_neg_of_add_eq_zero_left (hflow t ht)
  have hanti : AntitoneOn (fun t ↦ E (z t)) (Set.Ici 0) := by
    have hd := hE_diff.comp hzDiff
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn
    · exact hd.differentiableOn.mono interior_subset
    · intro t ht
      have halpha := hstructure.2.2.2.2.1
      have hnonneg : 0 ≤ α * ‖gradE (z t)‖ * ‖F (z t)‖ := by positivity
      exact (hdescent t (interior_subset ht)).trans (by simpa only [neg_mul] using neg_nonpos.mpr hnonneg)
  have hclosedBall : IsCompact (Metric.closedBall (0 : n) R) :=
    isCompact_closedBall 0 R
  let P : ℝ → ℝ := fun t ↦ E (z (max t 0))
  have hP : Antitone P := fun a b h ↦
    hanti (show max a 0 ∈ Set.Ici 0 from le_max_right a 0)
      (show max b 0 ∈ Set.Ici 0 from le_max_right b 0) (max_le_max_right 0 h)
  have hPbounded : BddBelow (Set.range P) := by
    obtain ⟨m, hm⟩ := hclosedBall.bddBelow_image hE_diff.continuous.continuousOn
    refine ⟨m, ?_⟩
    intro y hy
    rcases hy with ⟨t, rfl⟩
    apply hm
    exact ⟨z (max t 0), by
      simpa [Metric.mem_closedBall, dist_zero_right] using hbounded (max t 0) (le_max_right t 0), rfl⟩
  let ell := sInf (Set.range P)
  have hell : Filter.Tendsto (fun t ↦ E (z t)) Filter.atTop (nhds ell) := by
    have hlim := tendsto_atTop_ciInf hP hPbounded
    exact hlim.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      show P t = E (z t) by simp [P, max_eq_left ht])
  have hmin (t : ℝ) (ht : 0 ≤ t) : ell ≤ E (z t) := by
    exact le_of_tendsto hell ((Filter.eventually_ge_atTop t).mono fun r hr ↦
      hanti ht (ht.trans hr) hr)
  have hzball (k : ℕ) : z k ∈ Metric.closedBall (0 : n) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hbounded k (Nat.cast_nonneg k)
  obtain ⟨zCluster, hzCluster, σ, hσ, hcluster⟩ := hclosedBall.tendsto_subseq hzball
  have htime : Filter.Tendsto (fun k ↦ (σ k : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.comp tendsto_natCast_atTop_atTop hσ.tendsto_atTop
  have hclusterEnergy : E zCluster = ell := by
    exact tendsto_nhds_unique ((hE_diff.continuous.continuousAt).tendsto.comp hcluster)
      (hell.comp htime)
  have hrest : F zCluster = 0 :=
    quasiGradient_cluster_rest F z zdot E gradE α R hbounded hderiv hvelocity hstructure hKL
      hzCluster (fun t ht ↦ by rw [hclusterEnergy]; exact hmin t ht) σ hcluster
  have hcritical := (hstructure.2.2.2.2.2.2 zCluster hzCluster).mpr hrest
  obtain ⟨η, hη, U, hU, θ, hθc, hθconc, hθmono, hθnonneg, hθzero,
    φ, hφθ, hφsmooth, hineq⟩ := hKL.2.2 zCluster hcritical
  have halpha := hstructure.2.2.2.2.1
  have hvelocity_limit (hzlim : Filter.Tendsto z Filter.atTop (nhds zCluster)) :
      Filter.Tendsto zdot Filter.atTop (nhds 0) := by
    have hF := quasiGradient_field_continuous E gradE F _ α hstructure
    have hlim := hF.neg.continuousAt.tendsto.comp hzlim
    simpa only [Pi.neg_apply, hrest, neg_zero] using
      hlim.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hvelocity t ht).symm)
  have hspeed := hzdot.norm
  have hφeq : Set.EqOn φ θ (Set.Ico 0 η) := fun r hr ↦ hφθ ⟨r, hr⟩
  have hφc : ContinuousOn φ (Set.Ico 0 η) := hθc.congr hφeq
  have hφconc : ConcaveOn ℝ (Set.Ico 0 η) φ := hθconc.congr hφeq.symm
  have hφmono : MonotoneOn φ (Set.Ico 0 η) := by
    intro r hr s hs hrs
    rw [hφeq hr, hφeq hs]
    exact hθmono hr hs hrs
  have hφzero : φ 0 = 0 := (hφeq ⟨le_rfl, hη⟩).trans hθzero
  have hφnonneg (s : ℝ) (hs : s ∈ Set.Ico 0 η) : 0 ≤ φ s := by
    rw [hφeq hs]
    exact hθnonneg s hs
  have hnormint (s t : ℝ) (hst : s ≤ t) :
      ‖z t - z s‖ ≤ ∫ r in s..t, ‖zdot r‖ := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (hzdot.intervalIntegrable s t)]
    exact intervalIntegral.norm_integral_le_integral_norm hst
  by_cases hplateau : ∃ t ≥ 0, E (z t) = ell
  · obtain ⟨s, hs₀, hs⟩ := hplateau
    let T := max 0 s + 1
    have hT : 0 ≤ T := by dsimp [T]; linarith [le_max_left 0 s]
    have hsT : s < T := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have heq (t : ℝ) (ht : s ≤ t) : E (z t) = ell :=
      (hanti hs₀ (hs₀.trans ht) ht |>.trans_eq hs).antisymm (hmin t (hs₀.trans ht))
    have hFzero (t : ℝ) (ht : T ≤ t) : F (z t) = 0 := by
      have hconst : (fun r ↦ E (z r)) =ᶠ[nhds t] fun _ ↦ ell :=
        Filter.mem_of_superset (Ioi_mem_nhds (hsT.trans_le ht)) (fun r hr ↦ heq r hr.le)
      have hder := ((hasDerivAt_const t ell).congr_of_eventuallyEq hconst).deriv
      by_contra hne
      have hzb : z t ∈ Metric.closedBall 0 R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hbounded t (hT.trans ht)
      have hgn : gradE (z t) ≠ 0 := fun hh ↦ hne ((hstructure.2.2.2.2.2.2 _ hzb).mp hh)
      have hpos := mul_pos (mul_pos halpha (norm_pos_iff.mpr hgn)) (norm_pos_iff.mpr hne)
      have hb := hdescent t (hT.trans ht)
      rw [hder, neg_mul, neg_mul] at hb
      linarith
    have hstop (t : ℝ) (ht : T ≤ t) : zdot t = 0 := by
      rw [hvelocity t (hT.trans ht), hFzero t ht, neg_zero]
    have hzstop (t : ℝ) (ht : T ≤ t) : z t = z T := by
      have hb := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun r _ ↦ (hderiv r).hasDerivWithinAt)
        (C := 0) (fun r hr ↦ by rw [hstop r hr.1, norm_zero]) t ⟨ht, le_rfl⟩
      rw [zero_mul, norm_le_zero_iff] at hb
      exact sub_eq_zero.mp hb
    have hzlim : Filter.Tendsto z Filter.atTop (nhds (z T)) :=
      tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop T).mono fun t ht ↦ (hzstop t ht).symm)
    have heqc : z T = zCluster := tendsto_nhds_unique (hzlim.comp htime) hcluster
    have hIntTail : MeasureTheory.IntegrableOn (fun t ↦ ‖zdot t‖) (Set.Ici T) := by
      have hzero : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici T) :=
        (MeasureTheory.integrable_zero _ _ _).integrableOn
      apply hzero.congr_fun _ measurableSet_Ici
      intro t ht
      change (0 : ℝ) = ‖zdot t‖
      rw [hstop t ht, norm_zero]
    have hInt := (hspeed.integrableOn_Icc (a := 0) (b := T)).union hIntTail
    rw [Set.Icc_union_Ici_eq_Ici hT] at hInt
    have hzlim' : Filter.Tendsto z Filter.atTop (nhds zCluster) := by
      simpa only [heqc] using hzlim
    refine ⟨zCluster, hrest, hzlim', hInt, hvelocity_limit hzlim',
      η, U, φ, T, hη, hU, hT, hφc, hφconc, hφmono, hφzero, hφsmooth, hineq, ?_⟩
    intro t ht
    have hzt : z t = zCluster := (hzstop t ht).trans heqc
    rw [hzt, sub_self, hφzero, mul_zero, sub_self, norm_zero]
    exact ⟨⟨le_rfl, hη⟩, le_rfl⟩
  · have hgap_pos (t : ℝ) (ht : 0 ≤ t) : 0 < E (z t) - ell :=
      sub_pos.mpr (lt_of_le_of_ne (hmin t ht) fun he ↦ hplateau ⟨t, ht, he.symm⟩)
    let g : ℝ → ℝ := fun t ↦ E (z t) - ell
    have hgdiff : Differentiable ℝ g := (hE_diff.comp hzDiff).sub_const ell
    have hglim : Filter.Tendsto g Filter.atTop (nhds 0) :=
      quasiGradient_energy_gap_tendsto z E ell hell
    have hηevent : ∀ᶠ t in Filter.atTop, g t < η := (tendsto_order.mp hglim).2 η hη
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp hηevent
    let T₀ := max 0 S
    have hT₀zero : 0 ≤ T₀ := le_max_left _ _
    have hT₀ (t : ℝ) (ht : T₀ ≤ t) := hS t ((le_max_right 0 S).trans ht)
    have hgmem (t : ℝ) (ht : T₀ ≤ t) : g t ∈ Set.Ico 0 η :=
      ⟨(hgap_pos t (hT₀zero.trans ht)).le, hT₀ t ht⟩
    have hpot : Filter.Tendsto (fun t ↦ φ (g t)) Filter.atTop (nhds 0) := by
      rw [← hφzero]
      exact (hφc 0 ⟨le_rfl, hη⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hglim,
          (Filter.eventually_ge_atTop T₀).mono hgmem⟩)
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hU
    let r := ρ / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hballU : Metric.closedBall zCluster r ⊆ U := by
      intro y hy
      exact hρU (Metric.mem_ball.mpr (hy.trans_lt (by dsimp [r]; linarith)))
    have hlength (s t : ℝ) (hs : T₀ ≤ s) (hst : s ≤ t)
        (hpath : ∀ u ∈ Set.Icc s t, z u ∈ Metric.closedBall zCluster r) :
        α * (∫ u in s..t, ‖zdot u‖) ≤ φ (g s) := by
      let J : ℝ → ℝ := fun u ↦ ∫ a in s..u, ‖zdot a‖
      have hJ (u : ℝ) : HasDerivAt J ‖zdot u‖ u :=
        intervalIntegral.integral_hasDerivAt_right (hspeed.intervalIntegrable s u)
          hspeed.aestronglyMeasurable.stronglyMeasurableAtFilter
          hspeed.continuousAt
      have hφg : ContinuousOn (fun u ↦ φ (g u)) (Set.Icc s t) :=
        hφc.comp hgdiff.continuous.continuousOn (fun u hu ↦ hgmem u (hs.trans hu.1))
      let Q : ℝ → ℝ := fun u ↦ φ (g u) + α * J u
      have hQc : ContinuousOn Q (Set.Icc s t) := hφg.add
        ((continuous_iff_continuousAt.mpr fun u ↦ (hJ u).continuousAt).continuousOn.const_mul α)
      have derivQ (u : ℝ) (hu : u ∈ Set.Icc s t) :
          HasDerivAt Q (deriv φ (g u) * deriv g u + α * ‖zdot u‖) u := by
        have hgI : g u ∈ Set.Ioo 0 η :=
          ⟨hgap_pos u (hT₀zero.trans (hs.trans hu.1)), hT₀ u (hs.trans hu.1)⟩
        have hφd := (hφsmooth.differentiableOn (by norm_num) (g u) hgI).differentiableAt
          (Ioo_mem_nhds hgI.1 hgI.2)
        exact (hφd.hasDerivAt.comp u (hgdiff u).hasDerivAt).add ((hJ u).const_mul α)
      have hQanti : AntitoneOn Q (Set.Icc s t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc s t) hQc
        · exact fun u hu ↦ (derivQ u (interior_subset hu)).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          have hu₀ := hT₀zero.trans (hs.trans hu'.1)
          rw [(derivQ u hu').deriv, hvelocity u hu₀, norm_neg]
          have hKL' := hineq (z u) (hballU (hpath u hu'))
            (by rw [hclusterEnergy]; exact sub_pos.mp (hgap_pos u hu₀))
            (by rw [hclusterEnergy]; have h := hT₀ u (hs.trans hu'.1); dsimp [g] at h; linarith)
          rw [hclusterEnergy] at hKL'
          change 1 ≤ deriv φ (g u) * ‖gradE (z u)‖ at hKL'
          have hφd : 0 ≤ deriv φ (g u) := by
            by_contra! hneg
            have hnonpos := mul_nonpos_of_nonpos_of_nonneg hneg.le (norm_nonneg (gradE (z u)))
            linarith
          have hgd : deriv g u ≤ -α * ‖gradE (z u)‖ * ‖F (z u)‖ := by
            have hd : HasDerivAt g (deriv (fun w ↦ E (z w)) u) u :=
              ((hE_diff.comp hzDiff u).hasDerivAt).sub_const ell
            rw [hd.deriv]
            exact hdescent u hu₀
          have hmul := mul_le_mul_of_nonneg_left hgd hφd
          have hk := mul_le_mul_of_nonneg_left hKL' (mul_nonneg halpha.le (norm_nonneg (F (z u))))
          linarith only [hmul, hk]
      have hh := hQanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
      dsimp [Q, J] at hh
      rw [intervalIntegral.integral_same, mul_zero, add_zero] at hh
      linarith [hφnonneg (g t) (hgmem t (hs.trans hst))]
    have hφsmall : ∀ᶠ t in Filter.atTop, φ (g t) < α * (r / 2) :=
      (tendsto_order.mp hpot).2 _ (by positivity)
    have htimes := (Filter.eventually_ge_atTop (max 0 T₀)).and hφsmall
    obtain ⟨i, hi, hsi, hsmall⟩ := (((Metric.tendsto_nhds.mp hcluster) (r / 2)
      (by positivity)).and (htime.eventually htimes)).exists
    let T : ℝ := σ i
    have hT₀' : T₀ ≤ T := (le_max_right 0 T₀).trans hsi
    have hT : 0 ≤ T := (le_max_left 0 T₀).trans hsi
    have hstart : dist (z T) zCluster < r / 2 := hi
    have hstay (t : ℝ) (ht : T ≤ t) : z t ∈ Metric.closedBall zCluster r := by
      by_contra hbad
      have hbad' : r ≤ dist (z t) zCluster := le_of_lt (lt_of_not_ge hbad)
      let D : ℝ → ℝ := fun u ↦ dist (z u) zCluster
      have hD : Continuous D := hzDiff.continuous.dist continuous_const
      have hhit : (Set.Icc T t ∩ {u | D u = r}).Nonempty := by
        obtain ⟨u, hu, hur⟩ := intermediate_value_Icc ht hD.continuousOn
          (show r ∈ Set.Icc (D T) (D t) from ⟨by dsimp [D]; linarith, hbad'⟩)
        exact ⟨u, hu, hur⟩
      obtain ⟨u, hu⟩ :=
        (isCompact_Icc.inter_right (isClosed_eq hD continuous_const)).exists_isLeast hhit
      have hupath (w : ℝ) (hw : w ∈ Set.Icc T u) : z w ∈ Metric.closedBall zCluster r := by
        by_contra hwbad
        have hwbad' : r ≤ D w := le_of_lt (lt_of_not_ge hwbad)
        obtain ⟨v, hv, hvr⟩ := intermediate_value_Icc hw.1 hD.continuousOn
          (show r ∈ Set.Icc (D T) (D w) from ⟨by dsimp [D]; linarith, hwbad'⟩)
        have huv := hu.2 ⟨⟨hv.1, hv.2.trans (hw.2.trans hu.1.1.2)⟩, hvr⟩
        have heq : w = u := (huv.trans hv.2).antisymm' hw.2
        have hDu : D u = r := hu.1.2
        exact hwbad (show D w ≤ r by rw [heq, hDu])
      have hlen := hlength T u hT₀' hu.1.1.1 hupath
      have hmove : dist (z u) (z T) < r / 2 := by
        rw [dist_eq_norm]
        apply (hnormint T u hu.1.1.1).trans_lt
        exact lt_of_mul_lt_mul_left (hlen.trans_lt hsmall) halpha.le
      have hDu : D u = r := hu.1.2
      have htri := dist_triangle (z u) (z T) zCluster
      change D u ≤ _ at htri
      linarith
    have htail (s t : ℝ) (hs : T ≤ s) (hst : s ≤ t) :
        α * ‖z t - z s‖ ≤ φ (g s) :=
      (mul_le_mul_of_nonneg_left (hnormint s t hst) halpha.le).trans
        (hlength s t (hT₀'.trans hs) hst (fun u hu ↦ hstay u (hs.trans hu.1)))
    have hrate (s : ℝ) (hs : T ≤ s) : ‖z s - zCluster‖ ≤ α⁻¹ * φ (g s) := by
      have hlim : Filter.Tendsto (fun n ↦ α * ‖z (σ n) - z s‖) Filter.atTop
          (nhds (α * ‖zCluster - z s‖)) :=
        tendsto_const_nhds.mul ((hcluster.sub tendsto_const_nhds).norm)
      have hb := le_of_tendsto hlim
        ((htime.eventually (Filter.eventually_ge_atTop s)).mono fun n hn ↦ htail s (σ n) hs hn)
      rw [norm_sub_rev]
      rw [inv_mul_eq_div, le_div_iff₀ halpha]
      simpa only [mul_comm] using hb
    have hzlim : Filter.Tendsto z Filter.atTop (nhds zCluster) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlim : Filter.Tendsto (fun t ↦ α⁻¹ * φ (g t)) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hpot (a := α⁻¹)
      filter_upwards [Filter.eventually_ge_atTop T, (tendsto_order.mp hlim).2 ε hε] with t ht hb
      simpa only [dist_eq_norm] using (hrate t ht).trans_lt hb
    have hIoi : MeasureTheory.IntegrableOn (fun t ↦ ‖zdot t‖) (Set.Ioi T) := by
      apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
        (α⁻¹ * φ (g T)) T
        (b := id) (l := Filter.atTop) (μ := MeasureTheory.volume)
      · exact fun t ↦ hspeed.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · exact Filter.tendsto_id
      · filter_upwards [Filter.eventually_ge_atTop T] with t ht
        simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        rw [inv_mul_eq_div, le_div_iff₀ halpha, mul_comm]
        exact hlength T t hT₀' ht (fun u hu ↦ hstay u hu.1)
    have hInt := (hspeed.integrableOn_Icc (a := 0) (b := T)).union hIoi
    have hcover : Set.Icc 0 T ∪ Set.Ioi T = Set.Ici (0 : ℝ) := by
      ext t
      simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · rintro (ht | ht)
        · exact ht.1
        · exact hT.trans ht.le
      · intro ht
        exact (le_or_gt t T).imp (And.intro ht) id
    rw [hcover] at hInt
    refine ⟨zCluster, hrest, hzlim, hInt, hvelocity_limit hzlim,
      η, U, φ, T, hη, hU, hT, hφc, hφconc, hφmono, hφzero, hφsmooth, hineq, ?_⟩
    intro t ht
    rw [hclusterEnergy]
    exact ⟨hgmem t (hT₀'.trans ht), hrate t ht⟩

/-- Compatibility form for an entire bounded flow, obtained by restriction to forward time. -/
theorem kl_quasi_gradient_convergence {n : Type*} [NormedAddCommGroup n] [InnerProductSpace ℝ n]
    [FiniteDimensional ℝ n]
    (F : n → n) (z zdot : ℝ → n) (E : n → ℝ) (α R : ℝ)
    (hR : R ≥ sSup (Set.range fun t : ℝ ↦ ‖z t‖)) (hbounded : ∀ t : ℝ, ‖z t‖ ≤ R)
    (hflow : ∀ t, HasDerivAt z (zdot t) t ∧ zdot t + F (z t) = 0)
    (gradE : n → n) (hstructure : HasQuasiGradientStructure E gradE F (Metric.closedBall 0 R) α)
    (hKL : HasKLProperty E gradE) :
    ∃ zLimit, F zLimit = 0 ∧ Filter.Tendsto z Filter.atTop (nhds zLimit) ∧
      MeasureTheory.IntegrableOn (fun t ↦ ‖zdot t‖) (Set.Ici 0) ∧ Filter.Tendsto zdot Filter.atTop (nhds 0) ∧
      ∃ (η : ℝ) (U : Set n) (θ : ℝ → ℝ) (T : ℝ),
        0 < η ∧ U ∈ nhds zLimit ∧ 0 ≤ T ∧
        ContinuousOn θ (Set.Ico 0 η) ∧ ConcaveOn ℝ (Set.Ico 0 η) θ ∧
        MonotoneOn θ (Set.Ico 0 η) ∧ θ 0 = 0 ∧ ContDiffOn ℝ 1 θ (Set.Ioo 0 η) ∧
        (∀ y ∈ U, E zLimit < E y → E y < E zLimit + η →
          1 ≤ deriv θ (E y - E zLimit) * ‖gradE y‖) ∧
        ∀ t, T ≤ t → (E (z t) - E zLimit) ∈ Set.Ico 0 η ∧
          ‖z t - zLimit‖ ≤ α⁻¹ * θ (E (z t) - E zLimit) :=
  kl_quasi_gradient_convergence_forward F z zdot E α R
    (csSup_le ⟨‖z 0‖, ⟨⟨0, Set.mem_Ici.mpr le_rfl⟩, rfl⟩⟩
      (by rintro _ ⟨t, rfl⟩; exact hbounded t))
    (fun t _ ↦ hbounded t) (fun t ↦ (hflow t).1)
    (quasiGradient_velocity_continuous F z zdot E gradE _ α hflow hstructure)
    (fun t _ ↦ (hflow t).2) gradE hstructure hKL
