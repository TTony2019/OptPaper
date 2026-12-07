import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.thm_1
import Mathlib

set_option maxHeartbeats 400000

open Filter Topology

private lemma local_convex_directional_supporting {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (Φ : H → ℝ) (gradΦ : H → H) (hconv : ConvexOn ℝ Set.univ Φ)
    (hgrad : ∀ y d, HasDerivAt (fun s : ℝ => Φ (y + s • d))
      (inner ℝ (gradΦ y) d) 0) (y d : H) :
    inner ℝ (gradΦ y) d ≤ Φ (y + d) - Φ y := by
  have hline : ConvexOn ℝ Set.univ (fun s : ℝ => Φ (y + s • d)) := by
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ a b ha hb hab
    have hcv := hconv.2 (show y + u • d ∈ Set.univ by simp)
      (show y + v • d ∈ Set.univ by simp) ha hb hab
    change Φ (y + (a * u + b * v) • d) ≤ a * Φ (y + u • d) + b * Φ (y + v • d)
    rw [show y + (a * u + b * v) • d = a • (y + u • d) + b • (y + v • d) by
      calc
        y + (a * u + b * v) • d = (a + b) • y + (a * u + b * v) • d := by rw [hab]; simp
        _ = a • (y + u • d) + b • (y + v • d) := by module]
    simpa using hcv
  have hslope := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one (hgrad y d)
  simpa [slope] using hslope

private lemma local_convex_potential_gap_le_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → ℝ) (gradΦ : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ)
    (hgrad : ∀ y d, HasDerivAt (fun s : ℝ => Φ (y + s • d))
      (inner ℝ (gradΦ y) d) 0) (y z : H) :
    Φ y - Φ z ≤ inner ℝ (gradΦ y) (y - z) := by
  have hs := local_convex_directional_supporting Φ gradΦ hconv hgrad y (z - y)
  have hsum : y + (z - y) = z := by abel
  rw [hsum] at hs
  rw [← neg_le_neg_iff]
  simpa [inner_sub_right, inner_sub_left] using hs

private theorem local_damping_tendsTo_zero_of_eventual_second_deriv {γ : ℝ → ℝ} (t₀ r T : ℝ)
    (hpos : ∀ t, t₀ ≤ t → 0 < γ t) (hmono : Antitone γ)
    (hreg : ContDiffOn ℝ 2 γ (Set.Ici t₀)) (hr : 0 < r)
    (hdd : ∀ t, T ≤ t → 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) :
    Tendsto γ Filter.atTop (nhds 0) := by
  have hpos_all : ∀ t, 0 ≤ γ t := by
    intro t
    by_cases ht : t₀ ≤ t
    · exact (hpos t ht).le
    · have hle : t ≤ t₀ := le_of_not_ge ht
      exact (hpos t₀ le_rfl).le.trans (hmono hle)
  let L : ℝ := ⨅ t : ℝ, γ t
  have hbounded : BddBelow (Set.range γ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hpos_all t
  have hlim : Tendsto γ Filter.atTop (nhds L) := by
    simpa [L] using (tendsto_atTop_ciInf hmono hbounded)
  have hLnonneg : 0 ≤ L := by
    dsimp [L]
    exact le_ciInf hpos_all
  have hLzero : L = 0 := by
    by_contra hne
    have hLpos : 0 < L := lt_of_le_of_ne hLnonneg (Ne.symm hne)
    obtain ⟨Tlim, hTlim⟩ := (Metric.tendsto_atTop.1 hlim) (L / 2) (by linarith)
    have hhalf : ∀ t, Tlim ≤ t → L / 2 ≤ γ t := by
      intro t ht
      have hd : dist (γ t) L < L / 2 := hTlim t ht
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    let A : ℝ := max T (max t₀ Tlim) + 1
    have hAcond : T ≤ A := by
      dsimp [A]
      linarith [le_max_left T (max t₀ Tlim)]
    have hAlim : Tlim ≤ A := by
      dsimp [A]
      exact le_trans (le_trans (le_max_right t₀ Tlim) (le_max_right T (max t₀ Tlim)))
        (le_add_of_nonneg_right zero_le_one)
    have hAreg : t₀ < A := by
      dsimp [A]
      linarith [le_max_left t₀ Tlim, le_max_right T (max t₀ Tlim)]
    let c : ℝ := 2 * r ^ 2 * (L / 2) ^ 3
    have hcpos : 0 < c := by
      dsimp [c]
      positivity
    have hcdd : ∀ t, A ≤ t → c ≤ deriv (deriv γ) t := by
      intro t ht
      have hγ : L / 2 ≤ γ t := hhalf t (hAlim.trans ht)
      have hcube : (L / 2) ^ 3 ≤ γ t ^ 3 :=
        pow_le_pow_left₀ (by linarith) hγ _
      have hcoef : 0 ≤ 2 * r ^ 2 := by positivity
      exact (mul_le_mul_of_nonneg_left hcube hcoef).trans (hdd t (hAcond.trans ht))
    have hderivreg : ContDiffOn ℝ 1 (deriv γ) (Set.Ioi t₀) := by
      apply (hreg.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
      norm_num
    have hqmono : MonotoneOn (fun x : ℝ => deriv γ x - c * x) (Set.Ici A) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici A)
      · apply ContinuousOn.sub
        · exact hderivreg.continuousOn.mono (fun x hx => by
            change A ≤ x at hx
            exact lt_of_lt_of_le hAreg hx)
        · exact continuousOn_const.mul continuousOn_id
      · intro x hx
        have hxreg : t₀ < x := by
          rw [interior_Ici, Set.mem_Ioi] at hx
          linarith [hAreg, hx]
        have hdx : DifferentiableAt ℝ (deriv γ) x :=
          (hderivreg.differentiableOn one_ne_zero x hxreg).differentiableAt
            (isOpen_Ioi.mem_nhds hxreg)
        exact (hdx.sub (differentiableAt_id.const_mul c)).differentiableWithinAt
      · intro x hx
        have hxA : A ≤ x := by
          rw [interior_Ici, Set.mem_Ioi] at hx
          linarith
        have hxreg : t₀ < x := lt_of_lt_of_le hAreg hxA
        have hdx : DifferentiableAt ℝ (deriv γ) x :=
          (hderivreg.differentiableOn one_ne_zero x hxreg).differentiableAt
            (isOpen_Ioi.mem_nhds hxreg)
        have hderivq : deriv (fun y : ℝ => deriv γ y - c * y) x = deriv (deriv γ) x - c := by
          have hcx : DifferentiableAt ℝ (fun y : ℝ => c * y) x := by fun_prop
          calc
            deriv (fun y : ℝ => deriv γ y - c * y) x =
                deriv (deriv γ) x - deriv (fun y : ℝ => c * y) x := by
                  simpa only using (deriv_sub hdx hcx)
            _ = deriv (deriv γ) x - c := by
              have hcderiv : deriv (fun y : ℝ => c * y) x = c := by
                simpa using (hasDerivAt_id x).const_mul c |>.deriv
              rw [hcderiv]
        rw [hderivq]
        exact sub_nonneg.mpr (hcdd x hxA)
    let u : ℝ := A + (|deriv γ A| / c + 1)
    have huA : A ≤ u := by
      dsimp [u]
      have : 0 ≤ |deriv γ A| / c + 1 := by positivity
      linarith
    have hqu := hqmono (show A ∈ Set.Ici A by simp) (show u ∈ Set.Ici A by exact huA) huA
    have hderivpos : 0 < deriv γ u := by
      have hmul : c * (u - A) = |deriv γ A| + c := by
        dsimp [u]
        field_simp [ne_of_gt hcpos]
        ring
      have hcalc : 0 < deriv γ A + c * (u - A) := by
        rw [hmul]
        have habs : 0 ≤ deriv γ A + |deriv γ A| := by
          linarith [neg_le_abs (deriv γ A)]
        linarith
      change deriv γ A - c * A ≤ deriv γ u - c * u at hqu
      linarith
    exact (not_lt_of_ge (hmono.deriv_nonpos : deriv γ u ≤ 0)) hderivpos
  simpa [hLzero] using hlim

private theorem local_eventually_deriv_add_r_mul_sq_nonpos {γ : ℝ → ℝ} (t₀ r T : ℝ)
    (hpos : ∀ t, t₀ ≤ t → 0 < γ t) (hmono : Antitone γ)
    (hreg : ContDiffOn ℝ 2 γ (Set.Ici t₀)) (hr : 0 < r)
    (hdd : ∀ t, T ≤ t -> 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) :
    ∃ A, ∀ t, A ≤ t → deriv γ t + r * γ t ^ 2 ≤ 0 := by
  have hγlim : Tendsto γ Filter.atTop (nhds 0) :=
    local_damping_tendsTo_zero_of_eventual_second_deriv t₀ r T hpos hmono hreg hr hdd
  have hγnonneg : ∀ t, t₀ ≤ t → 0 ≤ γ t := fun t ht => (hpos t ht).le
  have hγ''nonneg : ∀ t, max T t₀ ≤ t → 0 ≤ deriv (deriv γ) t := by
    intro t ht
    have hleft : 0 ≤ 2 * r ^ 2 * γ t ^ 3 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r))
        (pow_nonneg (hγnonneg t (le_trans (le_max_right T t₀) ht)) _)
    exact hleft.trans (hdd t (le_trans (le_max_left T t₀) ht))
  have hγderiv_nonpos : ∀ t, deriv γ t ≤ 0 := fun t => hmono.deriv_nonpos
  let A : ℝ := max T t₀ + 1
  have hAT : T ≤ A := by
    dsimp [A]
    linarith [le_max_left T t₀]
  have hAt₀ : t₀ < A := by
    dsimp [A]
    linarith [le_max_right T t₀]
  let F : ℝ → ℝ := fun u => r ^ 2 * γ u ^ 4 - (deriv γ u) ^ 2
  have hderivreg : ContDiffOn ℝ 1 (deriv γ) (Set.Ioi t₀) := by
    apply (hreg.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
    norm_num
  have hFmono : MonotoneOn F (Set.Ici A) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici A)
    · apply ContinuousOn.sub
      · exact continuousOn_const.mul
          ((hreg.continuousOn.mono (show Set.Ici A ⊆ Set.Ici t₀ by
            intro u hu
            change A ≤ u at hu
            have hbase : max T t₀ ≤ A := by
              dsimp [A]
              linarith
            exact le_trans (le_max_right T t₀) (hbase.trans hu))).pow 4)
      · exact (hderivreg.continuousOn.mono fun u hu => by
          exact lt_of_lt_of_le hAt₀ hu).pow 2
    · intro u hu
      have huA : A < u := by simpa only [interior_Ici, Set.mem_Ioi] using hu
      have hut : t₀ < u := lt_trans hAt₀ huA
      have hγat : DifferentiableAt ℝ γ u :=
        (hreg.contDiffAt (Ici_mem_nhds hut)).differentiableAt (by norm_num)
      have hdat : DifferentiableAt ℝ (deriv γ) u :=
        (hderivreg.differentiableOn one_ne_zero u hut).differentiableAt
          (isOpen_Ioi.mem_nhds hut)
      exact ((hγat.pow 4).const_mul _ |>.sub (hdat.pow 2)).differentiableWithinAt
    · intro u hu
      have huA : A ≤ u := Set.mem_Ici.mp (interior_subset hu)
      have hut : t₀ < u := lt_of_lt_of_le hAt₀ huA
      have hγat : HasDerivAt γ (deriv γ u) u :=
        ((hreg.contDiffAt (Ici_mem_nhds hut)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
      have hdat : HasDerivAt (deriv γ) (deriv (deriv γ) u) u :=
        ((hderivreg.contDiffAt (isOpen_Ioi.mem_nhds hut)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
      have hFderiv : deriv F u =
          4 * r ^ 2 * γ u ^ 3 * deriv γ u - 2 * deriv γ u * deriv (deriv γ) u := by
        have hh := ((hγat.pow 4).const_mul (r ^ 2)).sub (hdat.pow 2)
        convert hh.deriv using 1 <;> simp [F] <;> ring
      rw [hFderiv]
      have hdd' := hdd u (hAT.trans huA)
      have hdneg := hγderiv_nonpos u
      nlinarith
  have hFlim : Tendsto (fun u : ℝ => r ^ 2 * γ u ^ 4) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul (hγlim.pow 4))
  refine ⟨A, ?_⟩
  intro t ht
  have htpos : 0 ≤ r * γ t ^ 2 := mul_nonneg hr.le (sq_nonneg _)
  have htderiv : deriv γ t ≤ 0 := hγderiv_nonpos t
  have hFsq : F t ≤ 0 := by
    by_contra hnot
    have hFpos : 0 < F t := lt_of_not_ge hnot
    obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.1 hFlim) (F t) hFpos
    let U' : ℝ := max t U
    have htU : t ≤ U' := le_max_left _ _
    have hUU : U ≤ U' := le_max_right _ _
    have hFU : F t ≤ F U' := hFmono (by exact ht) (by
      dsimp [A] at ht ⊢
      exact le_trans ht htU) htU
    have hFU' : F U' ≤ r ^ 2 * γ U' ^ 4 := by
      dsimp [F]
      nlinarith [sq_nonneg (deriv γ U')]
    have hclose := hU U' hUU
    rw [Real.dist_eq, sub_zero] at hclose
    have hsmall : r ^ 2 * γ U' ^ 4 < F t := by
      rw [abs_lt] at hclose
      linarith
    exact (not_lt_of_ge (hFU.trans hFU')) hsmall
  have hsq : (r * γ t ^ 2) ^ 2 ≤ (-deriv γ t) ^ 2 := by
    dsimp [F] at hFsq
    nlinarith
  have hneg : 0 ≤ -deriv γ t := by linarith
  nlinarith

/-- The scalar consequence of `(H_{γ,r})` needed for the Lyapunov weights. -/
private theorem eventual_h4 (t₀ r Tγ : ℝ) (γ : ℝ → ℝ)
    (hmono : Antitone γ) (hr : 0 < r)
    (hγC2 : ContDiffOn ℝ 2 γ (Set.Ici t₀))
    (hγpos : ∀ t, t₀ ≤ t → 0 < γ t)
    (hdd : ∀ t, Tγ ≤ t → 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) :
    ∃ T, max t₀ Tγ ≤ T ∧ ∀ t, T ≤ t → deriv γ t + r * γ t ^ 2 ≤ 0 := by
  obtain ⟨A, hA⟩ :=
    local_eventually_deriv_add_r_mul_sq_nonpos t₀ r Tγ hγpos hmono hγC2 hr hdd
  refine ⟨max (max t₀ Tγ) A, le_max_left _ _, ?_⟩
  intro t ht
  exact hA t (le_trans (le_max_right _ _) ht)

/-- A `C²` curve on a closed ray has a differentiable velocity at every
interior point of that ray. -/
private theorem deriv_deriv_of_contDiffOn_Ici {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) {a t : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ici a)) (ht : a < t) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t := by
  have hreg : ContDiffOn ℝ 1 (deriv f) (Set.Ioi a) := by
    apply (hf.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
    norm_num
  exact ((hreg.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by norm_num)).differentiableAt_one.hasDerivAt

/-- A nonnegative function with bounded compact initial integrals is integrable
on the corresponding half-line. -/
private theorem integrableOn_Ici_of_nonneg_compact_integral_bound {a : ℝ} {f : ℝ → ℝ}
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

/-- Proposition 4: weighted potential energy is integrable. -/
theorem weighted_potential_gap_integrable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (t₀ r : ℝ) (Φ : H → ℝ) (γ : ℝ → ℝ) (x : ℝ → H) (gradΦ : H → H)
    (hmono : Antitone γ)
    (hcond : 0 < r ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t)
    (hr : r < 1 / 3) (hconv : ConvexOn ℝ Set.univ Φ) (hΦ : ContDiff ℝ 1 Φ)
    (hattain : ∃ z : H, ∀ y : H, Φ z ≤ Φ y)
    (hminimum : ∀ y : H, minimumValue Φ hattain ≤ Φ y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Φ (y + s • h)) (inner ℝ (gradΦ y) h) 0)
    (hx : IsClassicalIGSSolution t₀ γ Φ gradΦ x) :
    MeasureTheory.IntegrableOn (fun t => γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s) *
      (Φ (x t) - minimumValue Φ hattain)) (Set.Ici t₀) := by
  let z : H := hattain.choose
  have hz : ∀ y : H, Φ z ≤ Φ y := hattain.choose_spec
  rcases hcond with ⟨hr_pos, Tγ, hdd⟩
  obtain ⟨hxC2, hγC2, hγpos, hode⟩ := classicalIGSSolution_tail t₀ γ Φ gradΦ x hx
  let m : ℝ := minimumValue Φ hattain
  have hzm : Φ z = m := by
    simp [z, m, minimumValue]
  have hpotential_nonneg : ∀ t : ℝ, 0 ≤ Φ (x t) - m := by
    intro t
    dsimp [m]
    linarith [hminimum (x t)]
  have hγnonneg : ∀ t, t₀ ≤ t → 0 ≤ γ t := fun t ht => (hγpos t ht).le
  have hderiv_nonpos : ∀ t, deriv γ t ≤ 0 := fun t =>
    hmono.deriv_nonpos
  have hcoeff : 0 < 1 - 3 * r := by
    nlinarith
  have hweighted_nonneg : ∀ t, t₀ ≤ t →
      0 ≤ γ t * Real.exp (2 * r * ∫ s in t₀..t, γ s) * (Φ (x t) - m) := by
    intro t ht
    exact mul_nonneg (mul_nonneg (hγnonneg t ht) (Real.exp_pos _).le)
      (hpotential_nonneg t)
  obtain ⟨T, hT, hH4⟩ := eventual_h4 t₀ r Tγ γ hmono hr_pos hγC2 hγpos hdd
  let I : ℝ → ℝ := fun t => ∫ s in t₀..t, γ s
  have hI_deriv : ∀ t, t₀ < t → HasDerivAt I (γ t) t := by
    intro t ht
    have hγint : IntervalIntegrable γ MeasureTheory.volume t₀ t := by
      exact (hγC2.continuousOn.mono (by
        intro s hs
        rw [Set.uIcc_of_le ht.le] at hs
        exact hs.1)).intervalIntegrable
    have hγcont : ContinuousAt γ t :=
      (hγC2.contDiffAt (Ici_mem_nhds ht)).continuousAt
    have hγmeas : StronglyMeasurableAtFilter γ (nhds t) MeasureTheory.volume :=
      (hγC2.continuousOn.mono (fun s (hs : s ∈ Set.Ioi t₀) =>
        show t₀ ≤ s from le_of_lt hs)).stronglyMeasurableAtFilter
        isOpen_Ioi t ht
    simpa [I] using intervalIntegral.integral_hasDerivAt_right hγint hγmeas hγcont
  let q : ℝ → ℝ := fun t => Real.exp (r * I t)
  have hq_deriv : ∀ t, t₀ < t → HasDerivAt q (r * γ t * q t) t := by
    intro t ht
    have hinner : HasDerivAt (fun u => r * I u) (r * γ t) t :=
      (hI_deriv t ht).const_mul r
    have hq := (Real.hasDerivAt_exp (r * I t)).comp t hinner
    convert hq using 1 <;> simp [q] <;> ring
  let Q : ℝ → ℝ := fun t => q t ^ 2
  have hQ_deriv : ∀ t, t₀ < t → HasDerivAt Q (2 * r * γ t * Q t) t := by
    intro t ht
    have hQ := (hq_deriv t ht).pow 2
    convert hQ using 1 <;> simp [Q] <;> ring
  let lam : ℝ → ℝ := fun t => (1 - r) * γ t * q t
  have hlam_deriv : ∀ t, t₀ < t →
      HasDerivAt lam ((1 - r) * q t * (deriv γ t + r * γ t ^ 2)) t := by
    intro t ht
    have hγat : HasDerivAt γ (deriv γ t) t :=
      ((hγC2.contDiffAt (Ici_mem_nhds ht)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hlam := ((hγat.mul (hq_deriv t ht)).const_mul (1 - r))
    convert hlam using 1 <;> dsimp [lam] <;> ring_nf
  have hx_deriv : ∀ t, t₀ < t → HasDerivAt x (deriv x t) t := by
    intro t ht
    exact ((hxC2.contDiffAt (Ici_mem_nhds ht)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
  have hv_deriv : ∀ t, t₀ < t →
      HasDerivAt (deriv x) (deriv (deriv x) t) t := by
    intro t ht
    exact deriv_deriv_of_contDiffOn_Ici x hxC2 ht
  have hpotential_deriv : ∀ t, t₀ < t →
      HasDerivAt (fun s => Φ (x s))
        (inner ℝ (gradΦ (x t)) (deriv x t)) t := by
    intro t ht
    have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (x t)) (x t) :=
      (hΦ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => x t + s • deriv x t) (deriv x t) 0 := by
      convert ((hasDerivAt_const (x := (0 : ℝ)) (c := x t)).add
        ((hasDerivAt_id (x := (0 : ℝ))).smul_const (deriv x t))) using 1 <;> simp
    have hdir : fderiv ℝ Φ (x t) (deriv x t) =
        inner ℝ (gradΦ (x t)) (deriv x t) := by
      have hleft : HasDerivAt (fun s : ℝ => Φ (x t + s • deriv x t))
          (fderiv ℝ Φ (x t) (deriv x t)) 0 := by
        have hΦzero : HasFDerivAt Φ (fderiv ℝ Φ (x t))
            (x t + (0 : ℝ) • deriv x t) := by simpa using hΦ'
        simpa using hΦzero.comp_hasDerivAt 0 hline
      exact hleft.unique (hgrad (x t) (deriv x t))
    simpa [Function.comp_def, hdir] using hΦ'.comp_hasDerivAt t (hx_deriv t ht)
  let a : ℝ := T + 1
  have ht₀a : t₀ < a := by
    dsimp [a]
    linarith [le_trans (le_max_left t₀ Tγ) hT]
  have hTa : T ≤ a := by
    dsimp [a]
    linarith
  have htail_damping : ∀ t, a ≤ t → deriv γ t + r * γ t ^ 2 ≤ 0 := by
    intro t ht
    exact hH4 t (hTa.trans ht)
  have htail_second : ∀ t, a ≤ t →
      2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t := by
    intro t ht
    exact hdd t ((le_trans (le_max_right t₀ Tγ) hT).trans (hTa.trans ht))
  let u : ℝ → H := fun t => x t - z
  let v : ℝ → H := fun t => deriv x t
  let gap : ℝ → ℝ := fun t => Φ (x t) - m
  let xi : ℝ → ℝ := fun t => -(1-r) * Q t * (deriv γ t + r * γ t ^ 2)
  let w : ℝ → H := fun t => lam t • u t + q t • v t
  let E : ℝ → ℝ := fun t => Q t * gap t + (1 / 2 : ℝ) * ‖w t‖ ^ 2 +
    (xi t / 2) * ‖u t‖ ^ 2
  have hu_deriv : ∀ t, a ≤ t → HasDerivAt u (v t) t := by
    intro t ht
    simpa [u, v] using (hx_deriv t (ht₀a.trans_le ht)).sub_const z
  have hv'_deriv : ∀ t, a ≤ t →
      HasDerivAt v (deriv (deriv x) t) t := by
    intro t ht
    simpa [v] using hv_deriv t (ht₀a.trans_le ht)
  have hgap_deriv : ∀ t, a ≤ t →
      HasDerivAt gap (inner ℝ (gradΦ (x t)) (v t)) t := by
    intro t ht
    simpa [gap, v] using (hpotential_deriv t (ht₀a.trans_le ht)).sub_const m
  have hxi_deriv : ∀ t, a ≤ t → HasDerivAt xi
      (-(1-r) * Q t *
        (deriv (deriv γ) t + 4*r*γ t*deriv γ t + 2*r^2*γ t^3)) t := by
    intro t ht
    have htt : t₀ < t := ht₀a.trans_le ht
    have hγat : HasDerivAt γ (deriv γ t) t :=
      ((hγC2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hγ'at : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
      deriv_deriv_of_contDiffOn_Ici γ hγC2 htt
    have hbracket : HasDerivAt (fun s => deriv γ s + r * γ s ^ 2)
        (deriv (deriv γ) t + 2*r*γ t*deriv γ t) t := by
      convert hγ'at.add ((hγat.pow 2).const_mul r) using 1 <;> ring
    have hraw := ((hQ_deriv t htt).mul hbracket).const_mul (-(1-r))
    convert hraw using 1 <;> simp [xi] <;> ring_nf
  have hxi_nonneg : ∀ t, a ≤ t → 0 ≤ xi t := by
    intro t ht
    have hpos : 0 < Q t := by dsimp [Q, q]; positivity
    have h1 : 0 ≤ 1-r := by linarith
    have hd := htail_damping t ht
    have hcoef : -(1-r) * Q t ≤ 0 := by nlinarith
    exact mul_nonneg_of_nonpos_of_nonpos hcoef hd
  have hlast : ∀ t, a ≤ t →
      2 * lam t * ((1-r) * q t * (deriv γ t + r * γ t ^ 2)) +
        (-(1-r) * Q t *
          (deriv (deriv γ) t + 4*r*γ t*deriv γ t + 2*r^2*γ t^3)) ≤ 0 := by
    intro t ht
    have hγ0 : 0 ≤ γ t := hγnonneg t (ht₀a.le.trans ht)
    have hQ0 : 0 ≤ Q t := by dsimp [Q]; exact sq_nonneg _
    have h1 : 0 ≤ 1-r := by linarith
    have hd := htail_damping t ht
    have hdd' := htail_second t ht
    have hc : 2 * (3*r-1) * γ t ≤ 0 := by nlinarith
    have hmul := mul_le_mul_of_nonpos_left hd hc
    have hB : 0 ≤ deriv (deriv γ) t + 2*(3*r-1)*γ t*deriv γ t +
        2*r*(2*r-1)*γ t^3 := by
      nlinarith [mul_self_nonneg (γ t)]
    have heq :
        2 * lam t * ((1-r) * q t * (deriv γ t + r * γ t ^ 2)) +
          (-(1-r) * Q t *
            (deriv (deriv γ) t + 4*r*γ t*deriv γ t + 2*r^2*γ t^3)) =
        -(1-r) * Q t *
          (deriv (deriv γ) t + 2*(3*r-1)*γ t*deriv γ t +
            2*r*(2*r-1)*γ t^3) := by
      simp [lam, Q]
      ring
    rw [heq]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hB
  have hQg_deriv : ∀ t, a ≤ t → HasDerivAt (fun s => Q s * gap s)
      (2*r*γ t*Q t*gap t + Q t * inner ℝ (gradΦ (x t)) (v t)) t := by
    intro t ht
    convert (hQ_deriv t (ht₀a.trans_le ht)).mul (hgap_deriv t ht) using 1 <;> ring
  have hw_deriv : ∀ t, a ≤ t → HasDerivAt w
      (((1-r)*q t*(deriv γ t+r*γ t^2)) • u t + lam t • v t +
        (r*γ t*q t) • v t + q t • deriv (deriv x) t) t := by
    intro t ht
    have hraw := (hlam_deriv t (ht₀a.trans_le ht)).smul (hu_deriv t ht) |>.add
      ((hq_deriv t (ht₀a.trans_le ht)).smul (hv'_deriv t ht))
    convert hraw using 1 <;> dsimp [w] <;> module
  have hw_norm_deriv : ∀ t, a ≤ t → HasDerivAt (fun s => (1/2:ℝ) * ‖w s‖^2)
      (inner ℝ (w t) (((1-r)*q t*(deriv γ t+r*γ t^2)) • u t + lam t • v t +
        (r*γ t*q t) • v t + q t • deriv (deriv x) t)) t := by
    intro t ht
    have hinner := (hw_deriv t ht).inner ℝ (hw_deriv t ht)
    have hhalf := hinner.const_mul (1/2 : ℝ)
    have hfun : (fun s => (1/2:ℝ) * inner ℝ (w s) (w s)) =
        (fun s => (1/2:ℝ) * ‖w s‖^2) := by
      funext s
      rw [real_inner_self_eq_norm_sq]
    rw [hfun] at hhalf
    convert hhalf using 1
    rw [real_inner_comm]
    ring
  have hxi_u_norm_deriv : ∀ t, a ≤ t → HasDerivAt
      (fun s => (xi s / 2) * ‖u s‖^2)
      (((-(1-r) * Q t *
          (deriv (deriv γ) t + 4*r*γ t*deriv γ t + 2*r^2*γ t^3)) / 2) * ‖u t‖^2 +
        xi t * inner ℝ (u t) (v t)) t := by
    intro t ht
    have hinner := (hu_deriv t ht).inner ℝ (hu_deriv t ht)
    have hnorm : HasDerivAt (fun s => ‖u s‖^2) (2 * inner ℝ (u t) (v t)) t := by
      have hfun : (fun s => inner ℝ (u s) (u s)) = (fun s => ‖u s‖^2) := by
        funext s
        exact real_inner_self_eq_norm_sq _
      rw [hfun] at hinner
      convert hinner using 1
      rw [real_inner_comm]
      ring
    have hraw := ((hxi_deriv t ht).div_const 2).mul hnorm
    convert hraw using 1 <;> simp [div_eq_mul_inv] <;> ring
  have hE_deriv : ∀ t, a ≤ t → HasDerivAt E
      (2*r*γ t*Q t*gap t + Q t * inner ℝ (gradΦ (x t)) (v t) +
        inner ℝ (w t) (((1-r)*q t*(deriv γ t+r*γ t^2)) • u t + lam t • v t +
          (r*γ t*q t) • v t + q t • deriv (deriv x) t) +
        ((-(1-r) * Q t *
          (deriv (deriv γ) t + 4*r*γ t*deriv γ t + 2*r^2*γ t^3)) / 2) * ‖u t‖^2 +
        xi t * inner ℝ (u t) (v t)) t := by
    intro t ht
    convert ((hQg_deriv t ht).add (hw_norm_deriv t ht)).add (hxi_u_norm_deriv t ht) using 1 <;>
      simp [E] <;> ring
  have hdissipation : ∀ t, a ≤ t →
      deriv E t + (1-3*r)*γ t*Q t*gap t ≤ 0 := by
    intro t ht
    let lp : ℝ := (1-r)*q t*(deriv γ t+r*γ t^2)
    let kv : ℝ := lam t + r*γ t*q t - γ t*q t
    let xp : ℝ := -(1-r) * Q t *
      (deriv (deriv γ) t + 4*r*γ t*deriv γ t + 2*r^2*γ t^3)
    have hacc : deriv (deriv x) t = -(γ t • v t + gradΦ (x t)) := by
      apply eq_neg_of_add_eq_zero_left
      convert hode t (ht₀a.trans_le ht) using 1 <;> simp [v] <;> module
    have hsupp : gap t ≤ inner ℝ (gradΦ (x t)) (u t) := by
      have h := local_convex_potential_gap_le_inner Φ gradΦ hconv hgrad (x t) z
      simpa [gap, u, hzm] using h
    have hellq : 0 ≤ lam t * q t := by
      have hg : 0 ≤ γ t := hγnonneg t (ht₀a.le.trans ht)
      have hq : 0 ≤ q t := (Real.exp_pos _).le
      have h1 : 0 ≤ 1 - r := by linarith
      dsimp [lam]
      exact mul_nonneg (mul_nonneg (mul_nonneg h1 hg) hq) hq
    have hsupport : -lam t*q t*inner ℝ (gradΦ (x t)) (u t) ≤
        -lam t*q t*gap t := by
      have hneg : -(lam t * q t) ≤ 0 := neg_nonpos.mpr hellq
      have h := mul_le_mul_of_nonpos_left hsupp hneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    have hgapcoef : 2*r*γ t*Q t - lam t*q t =
        (3*r-1)*γ t*Q t := by
      simp [lam, Q]
      ring
    have hmixed : lam t * kv + q t * lp + xi t = 0 := by
      simp [xi, lam, Q, lp, kv]
      ring
    have hkin : q t * kv ≤ 0 := by
      have hq2 : 0 ≤ q t ^ 2 := sq_nonneg _
      have hthree : 3*r - 1 ≤ 0 := by linarith
      have hγ0 : 0 ≤ γ t := hγnonneg t (ht₀a.le.trans ht)
      have : (3*r-1)*γ t*q t^2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hthree hγ0) hq2
      dsimp [kv]
      nlinarith
    have hquad : lam t * lp + xp/2 ≤ 0 := by
      have hlast' := hlast t ht
      change 2 * lam t * lp + xp ≤ 0 at hlast'
      linarith
    have hexpand :
        2*r*γ t*Q t*gap t + Q t * inner ℝ (gradΦ (x t)) (v t) +
          inner ℝ (w t) (lp • u t + kv • v t - q t • gradΦ (x t)) +
          (xp/2)*‖u t‖^2 + xi t * inner ℝ (u t) (v t) =
        2*r*γ t*Q t*gap t - lam t*q t*inner ℝ (gradΦ (x t)) (u t) +
          (lam t*kv + q t*lp + xi t) * inner ℝ (u t) (v t) +
          q t*kv*‖v t‖^2 + (lam t*lp+xp/2)*‖u t‖^2 := by
      simp only [w, inner_add_left, inner_add_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (v t) (u t)]
      rw [real_inner_comm (u t) (gradΦ (x t))]
      rw [real_inner_comm (v t) (gradΦ (x t))]
      rw [real_inner_self_eq_norm_sq (u t), real_inner_self_eq_norm_sq (v t)]
      simp only [Q]
      ring
    have hw_arg : (((1-r)*q t*(deriv γ t+r*γ t^2)) • u t + lam t • v t +
        (r*γ t*q t) • v t + q t • deriv (deriv x) t) =
        lp • u t + kv • v t - q t • gradΦ (x t) := by
      rw [hacc]
      simp [lp, kv]
      module
    have hE_eq : deriv E t =
        2*r*γ t*Q t*gap t + Q t * inner ℝ (gradΦ (x t)) (v t) +
          inner ℝ (w t) (lp • u t + kv • v t - q t • gradΦ (x t)) +
          (xp/2)*‖u t‖^2 + xi t * inner ℝ (u t) (v t) := by
      rw [(hE_deriv t ht).deriv]
      rw [hw_arg]
    rw [hE_eq]
    rw [hexpand, hmixed]
    have hv2 : 0 ≤ ‖v t‖^2 := sq_nonneg _
    have hu2 : 0 ≤ ‖u t‖^2 := sq_nonneg _
    have hkinv : q t * kv * ‖v t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hkin hv2
    have hquadu : (lam t * lp + xp / 2) * ‖u t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hquad hu2
    have hE_le : deriv E t ≤
        (2*r*γ t*Q t - lam t*q t) * gap t := by
      nlinarith [hsupport, hkinv, hquadu]
    rw [hgapcoef] at hE_le
    have hcancel :
        (3*r-1)*γ t*Q t*gap t + (1-3*r)*γ t*Q t*gap t = 0 := by
      ring
    calc
      2*r*γ t*Q t*gap t - lam t*q t*inner ℝ (gradΦ (x t)) (u t) +
          0 * inner ℝ (u t) (v t) + q t*kv*‖v t‖^2 +
          (lam t*lp+xp/2)*‖u t‖^2 + (1-3*r)*γ t*Q t*gap t
          ≤ (2*r*γ t*Q t - lam t*q t) * gap t + (1-3*r)*γ t*Q t*gap t := by
            nlinarith [hsupport, hkinv, hquadu]
      _ = 0 := by
        rw [hgapcoef]
        exact hcancel
  have hE_nonneg : ∀ t, a ≤ t → 0 ≤ E t := by
    intro t ht
    dsimp [E]
    apply add_nonneg
    · apply add_nonneg
      · exact mul_nonneg (sq_nonneg _) (by simpa [gap] using hpotential_nonneg t)
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
    · exact mul_nonneg (div_nonneg (hxi_nonneg t ht) (by norm_num)) (sq_nonneg _)
  let f : ℝ → ℝ := fun t => γ t * Q t * gap t
  have hf_contAt_local : ∀ t, t₀ < t → ContinuousAt f t := by
    intro t ht
    have hγat : ContinuousAt γ t :=
      (hγC2.contDiffAt (Ici_mem_nhds ht)).continuousAt
    have hQat : ContinuousAt Q t := (hQ_deriv t ht).continuousAt
    have hgat : ContinuousAt gap t := by
      simpa [gap] using (hpotential_deriv t ht).continuousAt.sub continuousAt_const
    exact (hγat.mul hQat).mul hgat
  have hf_contAt : ∀ t, a ≤ t → ContinuousAt f t := by
    intro t ht
    exact hf_contAt_local t (ht₀a.trans_le ht)
  have hf_cont : ContinuousOn f (Set.Ici a) := by
    intro t ht
    exact (hf_contAt t ht).continuousWithinAt
  let J : ℝ → ℝ := fun t => ∫ s in a..t, f s
  have hJ_deriv : ∀ t, a ≤ t → HasDerivAt J (f t) t := by
    intro t ht
    have hint : IntervalIntegrable f MeasureTheory.volume a t := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht]
      exact fun s hs => (hf_contAt s hs.1).continuousWithinAt
    have hmeas : StronglyMeasurableAtFilter f (nhds t) MeasureTheory.volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun s hs => hf_contAt_local s hs) t (ht₀a.trans_le ht)
    simpa [J] using intervalIntegral.integral_hasDerivAt_right hint hmeas (hf_contAt t ht)
  let F : ℝ → ℝ := fun t => E t + (1 - 3*r) * J t
  have hF_deriv : ∀ t, a ≤ t → HasDerivAt F
      (deriv E t + (1-3*r)*f t) t := by
    intro t ht
    have hEd := (hE_deriv t ht).deriv
    dsimp [F]
    have hsum := (hE_deriv t ht).add ((hJ_deriv t ht).const_mul (1-3*r))
    simpa only [hEd] using hsum
  have hF_cont : ContinuousOn F (Set.Ici a) := by
    exact fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt
  have hF_antitone : AntitoneOn F (Set.Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (𝕜 := ℝ) a) hF_cont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hF_deriv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hF_deriv t (le_of_lt ht)).deriv]
      convert hdissipation t (le_of_lt ht) using 1 <;> simp [f] <;> ring
  have htail_bound : ∀ T, a ≤ T →
      (∫ s in a..T, f s) ≤ E a / (1-3*r) := by
    intro T hT
    have hmonoF := hF_antitone (show a ∈ Set.Ici a by simp)
      (show T ∈ Set.Ici a by simpa using hT) hT
    have hJzero : J a = 0 := by simp [J]
    have hET : 0 ≤ E T := hE_nonneg T hT
    have hcore : (1-3*r)*J T ≤ E a := by
      dsimp [F] at hmonoF
      rw [hJzero] at hmonoF
      nlinarith
    apply (le_div_iff₀ hcoeff).mpr
    simpa [J, mul_comm] using hcore
  have hf_nonneg : ∀ t, a ≤ t → 0 ≤ f t := by
    intro t ht
    dsimp [f]
    exact mul_nonneg (mul_nonneg (hγnonneg t (ht₀a.le.trans ht))
      (by dsimp [Q]; exact sq_nonneg _)) (by simpa [gap] using hpotential_nonneg t)
  have htail_integrable : MeasureTheory.IntegrableOn f (Set.Ici a) :=
    integrableOn_Ici_of_nonneg_compact_integral_bound
      (fun T _ => hf_cont.mono Set.Icc_subset_Ici_self) hf_nonneg
      (E a / (1-3*r)) htail_bound
  have hI_cont_initial : ContinuousOn I (Set.Icc t₀ a) := by
    dsimp [I]
    rw [← Set.uIcc_of_le ht₀a.le]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [Set.uIcc_of_le ht₀a.le]
    exact (hγC2.continuousOn.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hq_cont_initial : ContinuousOn q (Set.Icc t₀ a) := by
    exact Real.continuous_exp.continuousOn.comp (hI_cont_initial.const_mul r)
      (fun _ _ => Set.mem_univ _)
  have hQ_cont_initial : ContinuousOn Q (Set.Icc t₀ a) := by
    simpa [Q] using hq_cont_initial.pow 2
  have hgap_cont_initial : ContinuousOn gap (Set.Icc t₀ a) := by
    dsimp [gap]
    exact (hΦ.continuous.continuousOn.comp
      (hxC2.continuousOn.mono Set.Icc_subset_Ici_self) (fun _ _ => Set.mem_univ _)).sub continuousOn_const
  have hf_cont_initial : ContinuousOn f (Set.Icc t₀ a) := by
    dsimp [f]
    exact ((hγC2.continuousOn.mono Set.Icc_subset_Ici_self).mul hQ_cont_initial).mul
      hgap_cont_initial
  have hinitial_integrable : MeasureTheory.IntegrableOn f (Set.Icc t₀ a) :=
    hf_cont_initial.integrableOn_Icc
  have hcover : Set.Ici t₀ = Set.Icc t₀ a ∪ Set.Ici a := by
    ext t
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
    constructor
    · intro ht
      by_cases ha : t ≤ a
      · exact Or.inl ⟨ht, ha⟩
      · exact Or.inr (le_of_not_ge ha)
    · intro ht
      rcases ht with h | h
      · exact h.1
      · exact ht₀a.le.trans h
  have hf_integrable : MeasureTheory.IntegrableOn f (Set.Ici t₀) := by
    rw [hcover]
    exact hinitial_integrable.union htail_integrable
  have hq_sq : ∀ t, q t ^ 2 = Real.exp (2*r*∫ s in t₀..t, γ s) := by
    intro t
    rw [show q t = Real.exp (r*I t) by rfl, ← Real.exp_nat_mul]
    congr 1
    dsimp [I]
    ring
  simpa only [f, gap, hq_sq, Q, m] using hf_integrable
