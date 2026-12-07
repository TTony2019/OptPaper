import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.lem_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_4
import Foundation.Hilbert.Basic
import Mathlib.Tactic

recall cauchy_schwarz_and_eq_iff_linearly_dependent_pair

set_option maxHeartbeats 400000

open Filter Topology

/- The last step of the perturbed-energy argument is purely algebraic.  Keeping
   it separate means that the finite-horizon estimate can be stated in its
   natural weighted form. -/
private theorem perturbed_bigO_of_weighted_bound
    (t₀ r T K : ℝ) (γ gap : ℝ → ℝ)
    (hgap : ∀ t, 0 ≤ gap t)
    (hweighted : ∀ t, T ≤ t →
      Real.exp (r * ∫ s in t₀..t, γ s) ^ 2 * gap t ≤ K) :
    IsBigOAtTop gap (fun t => Real.exp (-2 * r * ∫ s in t₀..t, γ s)) := by
  let T' : ℝ := max T 1
  let C : ℝ := max K 1
  have hT' : 0 < T' := by
    dsimp [T']
    linarith [le_max_right T 1]
  have hC : 0 < C := by
    dsimp [C]
    linarith [le_max_right K 1]
  unfold IsBigOAtTop
  refine ⟨⟨T', hT', fun t ht => Real.exp_pos _⟩, C, T', hC, hT', ?_⟩
  intro t ht
  let a : ℝ := r * ∫ s in t₀..t, γ s
  have ha : Real.exp a ^ 2 * Real.exp (-2 * a) = 1 := by
    rw [show Real.exp a ^ 2 = Real.exp (a + a) by rw [Real.exp_add]; ring]
    rw [show -2 * a = -(a + a) by ring, ← Real.exp_add]
    simp
  have hwt : Real.exp a ^ 2 * gap t ≤ K := by
    simpa [a] using hweighted t (le_trans (le_max_left T 1) ht)
  have hbound : gap t ≤ K * Real.exp (-2 * a) := by
    calc
      gap t = (Real.exp a ^ 2 * gap t) * Real.exp (-2 * a) := by
        calc
          gap t = 1 * gap t := by ring
          _ = (Real.exp a ^ 2 * Real.exp (-2 * a)) * gap t := by rw [ha]
          _ = (Real.exp a ^ 2 * gap t) * Real.exp (-2 * a) := by ring
      _ ≤ K * Real.exp (-2 * a) :=
        mul_le_mul_of_nonneg_right hwt (Real.exp_nonneg _)
  rw [abs_of_nonneg (hgap t)]
  calc
    gap t ≤ K * Real.exp (-2 * a) := hbound
    _ ≤ C * Real.exp (-2 * a) :=
      mul_le_mul_of_nonneg_right (le_max_left K 1) (Real.exp_nonneg _)
    _ = C * Real.exp (-2 * r * ∫ s in t₀..t, γ s) := by
      rw [show -2 * a = -2 * r * ∫ s in t₀..t, γ s by dsimp [a]; ring]

private lemma perturbed_convex_gap_le_inner {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℝ H] (Φ : H → ℝ) (gradΦ : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ)
    (hgrad : ∀ y d, HasDerivAt (fun s : ℝ => Φ (y + s • d))
      (inner ℝ (gradΦ y) d) 0) (y z : H) :
    Φ y - Φ z ≤ inner ℝ (gradΦ y) (y - z) := by
  have hline : ConvexOn ℝ Set.univ (fun s : ℝ => Φ (y + s • (z - y))) := by
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ a b ha hb hab
    have hcv := hconv.2 (show y + u • (z - y) ∈ Set.univ by simp)
      (show y + v • (z - y) ∈ Set.univ by simp) ha hb hab
    change Φ (y + (a * u + b * v) • (z - y)) ≤
      a * Φ (y + u • (z - y)) + b * Φ (y + v • (z - y))
    rw [show y + (a * u + b * v) • (z - y) =
        a • (y + u • (z - y)) + b • (y + v • (z - y)) by
      calc
        y + (a * u + b * v) • (z - y) =
            (a + b) • y + (a * u + b * v) • (z - y) := by rw [hab]; simp
        _ = a • (y + u • (z - y)) + b • (y + v • (z - y)) := by module]
    simpa using hcv
  have hs := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one (hgrad y (z - y))
  have hsum : y + (z - y) = z := by abel
  have hs' : inner ℝ (gradΦ y) (z - y) ≤ Φ z - Φ y := by
    simpa [slope, hsum] using hs
  rw [← neg_le_neg_iff]
  simpa [inner_sub_right, inner_sub_left] using hs'

/- The forcing term is estimated in precisely the form used by the integral
   Gronwall argument. -/
private theorem perturbed_forcing_inner_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℝ H]
    (t₀ r s : ℝ) (γ : ℝ → ℝ) (u g : ℝ → H) :
    inner ℝ (u s) (Real.exp (r * ∫ q in t₀..s, γ q) • g s) ≤
      ‖u s‖ * (Real.exp (r * ∫ q in t₀..s, γ q) * ‖g s‖) := by
  calc
    inner ℝ (u s) (Real.exp (r * ∫ q in t₀..s, γ q) • g s) ≤
        ‖u s‖ * ‖Real.exp (r * ∫ q in t₀..s, γ q) • g s‖ :=
      real_inner_le_norm _ _
    _ = ‖u s‖ * (Real.exp (r * ∫ q in t₀..s, γ q) * ‖g s‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem perturbed_weighted_forcing_nonneg {H : Type*}
    [NormedAddCommGroup H] (t₀ r s : ℝ) (γ : ℝ → ℝ) (g : ℝ → H) :
    0 ≤ Real.exp (r * ∫ q in t₀..s, γ q) * ‖g s‖ := by
  exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)

/- The only new differential term in the perturbed Lyapunov computation is
   the forcing pairing.  This small lemma records the split in a form which
   can be combined directly with the unperturbed coefficient calculation. -/
private theorem perturbed_half_norm_sq_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [InnerProductSpace ℝ H] (u du force : ℝ → H) (t : ℝ)
    (hu : HasDerivAt u (du t + force t) t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * ‖u s‖ ^ 2)
      (inner ℝ (u t) (du t) + inner ℝ (u t) (force t)) t := by
  have hinner := hu.inner ℝ hu
  have hnorm : HasDerivAt (fun s => (1 / 2 : ℝ) * ‖u s‖ ^ 2)
      (inner ℝ (u t) (du t + force t)) t := by
    have hfun : (fun s => (1 / 2 : ℝ) * inner ℝ (u s) (u s)) =
        (fun s => (1 / 2 : ℝ) * ‖u s‖ ^ 2) := by
      funext s
      rw [real_inner_self_eq_norm_sq]
    have hh := hinner.const_mul (1 / 2 : ℝ)
    rw [hfun] at hh
    convert hh using 1
    rw [real_inner_comm]
    ring
  convert hnorm using 1
  rw [inner_add_right]

/- The scalar tail argument is kept local so this perturbed theorem does not
   depend on the unavailable unperturbed theorem module. -/
private theorem perturbed_damping_tendsTo_zero {γ : ℝ → ℝ} (t₀ r T : ℝ)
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

private theorem perturbed_eventual_damping {γ : ℝ → ℝ} (t₀ r T : ℝ)
    (hpos : ∀ t, t₀ ≤ t → 0 < γ t) (hmono : Antitone γ)
    (hreg : ContDiffOn ℝ 2 γ (Set.Ici t₀)) (hr : 0 < r)
    (hdd : ∀ t, T ≤ t → 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) :
    ∃ A, ∀ t, A ≤ t → deriv γ t + r * γ t ^ 2 ≤ 0 := by
  have hγlim : Tendsto γ Filter.atTop (nhds 0) :=
    perturbed_damping_tendsTo_zero t₀ r T hpos hmono hreg hr hdd
  have hγnonneg : ∀ t, t₀ ≤ t → 0 ≤ γ t := fun t ht => (hpos t ht).le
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

/- The measure-theoretic part of the forced-energy argument.  Keeping this
   scalar lemma separate means the Hilbert-space calculation only has to prove
   the pointwise derivative inequality for its core energy. -/
private theorem perturbed_core_interval_estimate
    (B T : ℝ) (Core f : ℝ → ℝ) (hBT : B ≤ T)
    (hf : IntervalIntegrable f MeasureTheory.volume B T)
    (hcore : AbsolutelyContinuousOnInterval Core B T)
    (hderiv : ∀ᵐ s : ℝ, s ∈ Set.uIcc B T →
      HasDerivAt Core (deriv Core s) s ∧ deriv Core s ≤ f s) :
    ∀ t, t ∈ Set.Icc B T → Core t ≤ Core B + ∫ s in B..t, f s := by
  let J : ℝ → ℝ := fun t => ∫ s in B..t, f s
  let F : ℝ → ℝ := fun t => Core t - J t
  have hJ : AbsolutelyContinuousOnInterval J B T := by
    simpa [J, Set.uIcc_of_le hBT] using
      hf.absolutelyContinuousOnInterval_intervalIntegral (by simp [hBT])
  have hF : AbsolutelyContinuousOnInterval F B T := by
    simpa [F] using hcore.sub hJ
  have hFderiv : ∀ᵐ s : ℝ, s ∈ Set.uIcc B T → deriv F s ≤ 0 := by
    filter_upwards [hderiv, hf.ae_hasDerivAt_integral] with s hs hJ' hsI
    have hJat := hJ' hsI B (by simpa [Set.uIcc_of_le hBT])
    have hCoreat := hs hsI
    have hFat := hCoreat.1.sub hJat
    change deriv (Core - fun x => ∫ t in B..x, f t) s ≤ 0
    rw [hFat.deriv]
    linarith [hCoreat.2]
  intro t ht
  have hmono : (∫ s in B..t, deriv F s) ≤ 0 := by
    have hFint := (hF.mono (by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      simpa [Set.uIcc_of_le hBT] using ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_deriv
    calc
      (∫ s in B..t, deriv F s) ≤ ∫ _s in B..t, (0 : ℝ) := by
        apply intervalIntegral.integral_mono_ae_restrict ht.1
        · exact hFint
        · simp
        change ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc B t), deriv F s ≤ 0
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hFderiv] with s hs hst
        apply hs
        simpa [Set.uIcc_of_le hBT] using ⟨hst.1, hst.2.trans ht.2⟩
      _ = 0 := intervalIntegral.integral_zero
  have hftc : (∫ s in B..t, deriv F s) = F t - F B := by
    exact (hF.mono (by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      simpa [Set.uIcc_of_le hBT] using ⟨hs.1, hs.2.trans ht.2⟩)).integral_deriv_eq_sub
  rw [hftc] at hmono
  dsimp [F, J] at hmono ⊢
  rw [intervalIntegral.integral_same] at hmono
  linarith

private theorem perturbed_tail_integral_bounded
    (t₀ B : ℝ) (m : ℝ → ℝ)
    (hBt₀ : t₀ ≤ B)
    (hm : MeasureTheory.IntegrableOn m (Set.Ici t₀))
    (hm_nonneg : ∀ s, 0 ≤ m s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, B ≤ t → ∫ s in B..t, m s ≤ M := by
  let M : ℝ := ∫ s in Set.Ici t₀, m s
  have hM : 0 ≤ M := by
    dsimp [M]
    exact MeasureTheory.integral_nonneg hm_nonneg
  refine ⟨M, hM, ?_⟩
  intro t hBt
  have hsub : Set.Ioc B t ⊆ Set.Ici t₀ := by
    rintro s ⟨hBs, _⟩
    exact hBt₀.trans hBs.le
  have hmono : (∫ s in Set.Ioc B t, m s) ≤ ∫ s in Set.Ici t₀, m s := by
    apply MeasureTheory.setIntegral_mono_set hm
    · exact Filter.Eventually.of_forall (fun s => hm_nonneg s)
    · exact Filter.Eventually.of_forall hsub
  rw [intervalIntegral.integral_of_le hBt]
  simpa [M] using hmono

/-- The witnessed derivatives of a classical perturbed solution recover the
ordinary-derivative equation strictly after the initial time. -/
private lemma perturbed_classical_tail {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (g : ℝ → H) (Φ : H → ℝ)
    (gradΦ : H → H) (x : ℝ → H)
    (hx : IsClassicalPerturbedIGSSolution t₀ γ g Φ gradΦ x) :
    ∀ t, t₀ < t →
      deriv (deriv x) t + γ t • deriv x t + gradΦ (x t) = g t := by
  rcases hx with ⟨_, v, a, _, _, hxv, hva, _, hode⟩
  have hvelocity : ∀ s, t₀ < s → deriv x s = v s := by
    intro s hs
    exact ((hxv s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv
  intro t ht
  have hlocal : deriv x =ᶠ[𝓝 t] v := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hvelocity s hs
  have hacceleration : deriv (deriv x) t = a t := by
    rw [hlocal.deriv_eq]
    exact ((hva t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv
  rw [hacceleration, hvelocity t ht]
  exact hode t ht.le

/-- Theorem 5.1, restricted to C¹ potentials and globally antitone extensions
of the damping. The fixed exponent r satisfies the eventual damping inequality. -/
theorem perturbed_inertial_gradient_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r : ℝ) (Φ : H → ℝ) (x : ℝ → H) (γ : ℝ → ℝ) (g : ℝ → H) (gradΦ : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ) (hΦ : ContDiff ℝ 1 Φ)
    (hmin : ∃ z : H, ∀ y : H, Φ z ≤ Φ y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Φ (y + s • h)) (inner ℝ (gradΦ y) h) 0)
    (hmono : Antitone γ)
    (hcond : 0 < r ∧ r ≤ 1 / 3 ∧ ∃ T : ℝ, ∀ t, T ≤ t →
      2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t)
    (hg : MeasureTheory.IntegrableOn (fun t => Real.exp (r * ∫ s in t₀..t, γ s) * ‖g t‖) (Set.Ici t₀))
    (hx : IsClassicalPerturbedIGSSolution t₀ γ g Φ gradΦ x) :
    IsBigOAtTop (fun t => Φ (x t) - minimumValue Φ hmin)
      (fun t => Real.exp (-2 * r * ∫ s in t₀..t, γ s)) := by
  let hmin' := hmin
  let z : H := hmin'.choose
  rcases hcond with ⟨hr, hr3, t₁, hdd⟩
  have hode := perturbed_classical_tail t₀ γ g Φ gradΦ x hx
  rcases hx with ⟨hxC2, v₀, a₀, hγC2, hγpos, _⟩
  have hgap : ∀ t, 0 ≤ Φ (x t) - minimumValue Φ hmin' := fun t =>
    sub_nonneg.mpr (hmin'.choose_spec (x t))
  have hγderiv_nonpos : ∀ t, deriv γ t ≤ 0 := fun t =>
    hmono.deriv_nonpos
  have hsupport : ∀ t, Φ (x t) - minimumValue Φ hmin' ≤
      inner ℝ (gradΦ (x t)) (x t - z) := fun t => by
    have hzmin : minimumValue Φ hmin' = Φ z := by
      rfl
    rw [hzmin]
    exact perturbed_convex_gap_le_inner Φ gradΦ hconv hgrad (x t) z
  /- The finite-horizon forced energy estimate supplies the weighted bound
     consumed by `perturbed_bigO_of_weighted_bound`. -/
  obtain ⟨T, K, hweighted⟩ : ∃ T K : ℝ, ∀ t, T ≤ t →
      Real.exp (r * ∫ s in t₀..t, γ s) ^ 2 *
        (Φ (x t) - minimumValue Φ hmin') ≤ K := by
    /- This is estimate (25), followed by the integral Gronwall bound for the
       mixed variable.  The pointwise forcing estimates above have exactly the
       integrand required by `integral_gronwall_norm_bound`. -/
    obtain ⟨A, hA⟩ := perturbed_eventual_damping t₀ r t₁ hγpos hmono
      hγC2 hr hdd
    let B : ℝ := max (max A t₁) t₀ + 1
    have hBt₀ : t₀ < B := by
      dsimp [B]
      linarith [le_max_right A t₁, le_max_right (max A t₁) t₀]
    have hBA : A ≤ B := by
      dsimp [B]
      linarith [le_max_left A t₁, le_max_left (max A t₁) t₀]
    have hBt₁ : t₁ ≤ B := by
      dsimp [B]
      linarith [le_max_right A t₁, le_max_left (max A t₁) t₀]
    have htail_damping : ∀ t, B ≤ t → deriv γ t + r * γ t ^ 2 ≤ 0 := by
      intro t ht
      exact hA t (hBA.trans ht)
    have htail_second : ∀ t, B ≤ t →
        2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t := by
      intro t ht
      exact hdd t (hBt₁.trans ht)
    have htail_gamma_pos : ∀ t, B ≤ t → 0 < γ t := by
      intro t ht
      exact hγpos t (hBt₀.le.trans ht)
    have htail_xi_bracket : ∀ t, B ≤ t →
        (4 * r - 1) * γ t ^ 2 + deriv γ t ≤ 0 := by
      intro t ht
      have hd := htail_damping t ht
      have hsquare : 0 ≤ γ t ^ 2 := sq_nonneg _
      have hcoef : -r ≤ 1 - 4 * r := by linarith [hr3]
      have hmul := mul_le_mul_of_nonneg_right hcoef hsquare
      nlinarith
    /- Work on the open tail.  These are deliberately kept as `HasDerivAt`
       facts: they are also the regularity input for the finite-interval FTC
       below. -/
    let I : ℝ → ℝ := fun t => ∫ s in t₀..t, γ s
    have hI_deriv : ∀ t, B ≤ t → HasDerivAt I (γ t) t := by
      intro t ht
      have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
      have hγint : IntervalIntegrable γ MeasureTheory.volume t₀ t := by
        exact (hγC2.continuousOn.mono (by
          intro s hs
          rw [Set.uIcc_of_le htt.le] at hs
          exact hs.1)).intervalIntegrable
      have hγcont : ContinuousAt γ t :=
        (hγC2.contDiffAt (Ici_mem_nhds htt)).continuousAt
      have hγmeas : StronglyMeasurableAtFilter γ (nhds t) MeasureTheory.volume :=
        (hγC2.continuousOn.mono (fun s (hs : s ∈ Set.Ioi t₀) =>
          show t₀ ≤ s from le_of_lt hs)).stronglyMeasurableAtFilter
          isOpen_Ioi t htt
      simpa [I] using intervalIntegral.integral_hasDerivAt_right hγint hγmeas hγcont
    let q : ℝ → ℝ := fun t => Real.exp (r * I t)
    have hq_deriv : ∀ t, B ≤ t → HasDerivAt q (r * γ t * q t) t := by
      intro t ht
      have hinner : HasDerivAt (fun u => r * I u) (r * γ t) t :=
        (hI_deriv t ht).const_mul r
      have hq := (Real.hasDerivAt_exp (r * I t)).comp t hinner
      convert hq using 1 <;> simp [q] <;> ring
    let ell : ℝ → ℝ := fun t => 2 * r * γ t * q t
    have hell_deriv : ∀ t, B ≤ t →
        HasDerivAt ell (2 * r * q t * (deriv γ t + r * γ t ^ 2)) t := by
      intro t ht
      have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
      have hγat : HasDerivAt γ (deriv γ t) t :=
        ((hγC2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
      have h := ((hγat.mul (hq_deriv t ht)).const_mul (2 * r))
      convert h using 1 <;> dsimp [ell] <;> ring_nf
    let xi : ℝ → ℝ := fun t =>
      -2 * r * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t)
    let gap : ℝ → ℝ := fun t => Φ (x t) - minimumValue Φ hmin'
    let y : ℝ → H := fun t => x t - z
    let v : ℝ → H := fun t => deriv x t
    let w : ℝ → H := fun t => ell t • y t + q t • v t
    let Core : ℝ → ℝ := fun t => q t ^ 2 * gap t +
      (1 / 2 : ℝ) * ‖w t‖ ^ 2 + (xi t / 2) * ‖y t‖ ^ 2
    have hxi_nonneg : ∀ t, B ≤ t → 0 ≤ xi t := by
      intro t ht
      have hq : 0 < q t := Real.exp_pos _
      have hcoef : -2 * r * q t ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (q t), hr]
      exact mul_nonneg_of_nonpos_of_nonpos hcoef (htail_xi_bracket t ht)
    have hgap_deriv : ∀ t, B ≤ t →
        HasDerivAt gap (inner ℝ (gradΦ (x t)) (v t)) t := by
      intro t ht
      have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
      have hxat : HasDerivAt x (deriv x t) t :=
        ((hxC2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
      have hΦdiff : DifferentiableAt ℝ Φ (x t) :=
        hΦ.contDiffAt.differentiableAt (by norm_num)
      have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (x t)) (x t) := hΦdiff.hasFDerivAt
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
      have hpot : HasDerivAt (fun s => Φ (x s))
          (inner ℝ (gradΦ (x t)) (deriv x t)) t := by
        simpa [Function.comp_def, hdir] using hΦ'.comp_hasDerivAt t hxat
      simpa [gap, v] using hpot.sub_const (minimumValue Φ hmin')
    have hy_deriv : ∀ t, B ≤ t → HasDerivAt y (v t) t := by
      intro t ht
      have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
      have hxat : HasDerivAt x (deriv x t) t :=
        ((hxC2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
      simpa [y, v] using hxat.sub_const z
    have hv_deriv : ∀ t, B ≤ t → HasDerivAt v (deriv (deriv x) t) t := by
      intro t ht
      have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
      have hvelreg : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
        apply (hxC2.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
        norm_num
      have hvat : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
        ((hvelreg.contDiffAt (isOpen_Ioi.mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
      simpa [v] using hvat
    have hxi_deriv : ∀ t, B ≤ t → HasDerivAt xi
        (-2 * r * (2 * r * γ t * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t) +
          q t ^ 2 * (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t))) t := by
      intro t ht
      have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
      have hγat : HasDerivAt γ (deriv γ t) t :=
        ((hγC2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
      have hγreg' : ContDiffOn ℝ 1 (deriv γ) (Set.Ioi t₀) := by
        apply (hγC2.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
        norm_num
      have hγ'at : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
        ((hγreg'.contDiffAt (isOpen_Ioi.mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
      have hq2 : HasDerivAt (fun u => q u ^ 2) (2 * r * γ t * q t ^ 2) t := by
        convert (hq_deriv t ht).pow 2 using 1 <;> simp [q] <;> ring
      have ha : HasDerivAt (fun u => (4 * r - 1) * γ u ^ 2 + deriv γ u)
          (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t) t := by
        convert ((hγat.pow 2).const_mul (4 * r - 1)).add hγ'at using 1 <;> ring
      convert ((hq2.mul ha).const_mul (-2 * r)) using 1 <;> simp [xi] <;> ring
    have hpotential_weight_deriv : ∀ t, B ≤ t → HasDerivAt
        (fun u => q u ^ 2 * gap u)
        (2 * r * γ t * q t ^ 2 * gap t +
          q t ^ 2 * inner ℝ (gradΦ (x t)) (v t)) t := by
      intro t ht
      have hq2 : HasDerivAt (fun u => q u ^ 2) (2 * r * γ t * q t ^ 2) t := by
        convert (hq_deriv t ht).pow 2 using 1 <;> simp [q] <;> ring
      convert hq2.mul (hgap_deriv t ht) using 1 <;> ring
    /- The velocity equation is the only place where the perturbed proof
       differs from the unforced calculation. -/
    have hw_deriv : ∀ t, B ≤ t → HasDerivAt w
        ((2 * r * q t * (deriv γ t + r * γ t ^ 2)) • y t +
          ((3 * r - 1) * γ t * q t) • v t - q t • gradΦ (x t) + q t • g t) t := by
      intro t ht
      have hraw := (hell_deriv t ht).smul (hy_deriv t ht) |>.add
        ((hq_deriv t ht).smul (hv_deriv t ht))
      have hh := hode t (lt_of_lt_of_le hBt₀ ht)
      have hacc : deriv (deriv x) t = -(γ t • deriv x t + gradΦ (x t)) + g t := by
        have hh' : deriv (deriv x) t +
            (γ t • deriv x t + gradΦ (x t)) = g t := by
          simpa only [add_assoc] using hh
        calc
          deriv (deriv x) t = g t - (γ t • deriv x t + gradΦ (x t)) :=
            (eq_sub_iff_add_eq).2 hh'
          _ = -(γ t • deriv x t + gradΦ (x t)) + g t := by module
      rw [hacc] at hraw
      convert hraw using 1 <;> simp [w, ell, y, v] <;> module
    have hw_norm_deriv : ∀ t, B ≤ t → HasDerivAt (fun u => (1 / 2 : ℝ) * ‖w u‖ ^ 2)
        (inner ℝ (w t) ((2 * r * q t * (deriv γ t + r * γ t ^ 2)) • y t +
          ((3 * r - 1) * γ t * q t) • v t - q t • gradΦ (x t)) +
          inner ℝ (w t) (q t • g t)) t := by
      intro t ht
      apply perturbed_half_norm_sq_hasDerivAt w
        (fun s => (2 * r * q s * (deriv γ s + r * γ s ^ 2)) • y s +
          ((3 * r - 1) * γ s * q s) • v s - q s • gradΦ (x s))
        (fun s => q s • g s) t
      simpa [add_assoc] using hw_deriv t ht
    have hxi_y_norm_deriv : ∀ t, B ≤ t → HasDerivAt
        (fun u => (xi u / 2) * ‖y u‖ ^ 2)
        (((-2 * r * (2 * r * γ t * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t) +
          q t ^ 2 * (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t))) / 2) *
          ‖y t‖ ^ 2 + xi t * inner ℝ (y t) (v t)) t := by
      intro t ht
      have hinner := (hy_deriv t ht).inner ℝ (hy_deriv t ht)
      have hnorm : HasDerivAt (fun u => ‖y u‖ ^ 2) (2 * inner ℝ (y t) (v t)) t := by
        have hfun : (fun u => inner ℝ (y u) (y u)) = (fun u => ‖y u‖ ^ 2) := by
          funext u
          exact real_inner_self_eq_norm_sq _
        rw [hfun] at hinner
        convert hinner using 1
        rw [real_inner_comm]
        ring
      have h := ((hxi_deriv t ht).div_const 2).mul hnorm
      convert h using 1 <;> simp [div_eq_mul_inv] <;> ring
    have hCore_deriv : ∀ t, B ≤ t → HasDerivAt Core
        (2 * r * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (gradΦ (x t)) (v t) +
          inner ℝ (w t) ((2 * r * q t * (deriv γ t + r * γ t ^ 2)) • y t +
            ((3 * r - 1) * γ t * q t) • v t - q t • gradΦ (x t)) +
          ((-2 * r * (2 * r * γ t * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t) +
            q t ^ 2 * (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t))) / 2) *
            ‖y t‖ ^ 2 + xi t * inner ℝ (y t) (v t) +
          inner ℝ (w t) (q t • g t)) t := by
      intro t ht
      convert ((hpotential_weight_deriv t ht).add (hw_norm_deriv t ht)).add
        (hxi_y_norm_deriv t ht) using 1 <;> simp [Core] <;> ring
    have hresidual_nonpos : ∀ t, B ≤ t →
        2 * r * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (gradΦ (x t)) (v t) +
          inner ℝ (w t) ((2 * r * q t * (deriv γ t + r * γ t ^ 2)) • y t +
            ((3 * r - 1) * γ t * q t) • v t - q t • gradΦ (x t)) +
          ((-2 * r * (2 * r * γ t * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t) +
            q t ^ 2 * (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t))) / 2) *
            ‖y t‖ ^ 2 + xi t * inner ℝ (y t) (v t) ≤ 0 := by
      intro t ht
      let lp : ℝ := 2 * r * q t * (deriv γ t + r * γ t ^ 2)
      let kv : ℝ := (3 * r - 1) * γ t * q t
      let xp : ℝ := -2 * r * (2 * r * γ t * q t ^ 2 *
        ((4 * r - 1) * γ t ^ 2 + deriv γ t) +
        q t ^ 2 * (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t))
      have hqpos : 0 < q t := Real.exp_pos _
      have hγpos' : 0 < γ t := htail_gamma_pos t ht
      have hellq : 0 ≤ ell t * q t := by dsimp [ell]; positivity
      have hs := hsupport t
      have hsupport' : -ell t * q t * inner ℝ (gradΦ (x t)) (y t) ≤
          -ell t * q t * gap t := by
        have h := mul_le_mul_of_nonpos_left hs (by linarith [hellq] : -ell t * q t ≤ 0)
        simpa [mul_assoc, mul_left_comm, mul_comm, real_inner_comm] using h
      have hgapcoef : 2 * r * γ t * q t ^ 2 - ell t * q t = 0 := by dsimp [ell]; ring
      have hmixed : ell t * kv + q t * lp + xi t = 0 := by dsimp [ell, xi, kv, lp]; ring
      have hkin : q t * kv ≤ 0 := by
        have hq2 : 0 ≤ q t ^ 2 := sq_nonneg _
        have hthree : 3 * r - 1 ≤ 0 := by linarith [hr3]
        have h : (3 * r - 1) * γ t * q t ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hthree hγpos'.le) hq2
        dsimp [kv]
        nlinarith
      have hbracket : 0 ≤ deriv (deriv γ) t - 2 * r ^ 2 * γ t ^ 3 +
          2 * (3 * r - 1) * γ t * (deriv γ t + r * γ t ^ 2) := by
        have hfirst := htail_second t ht
        have hsecond : 0 ≤ 2 * (3 * r - 1) * γ t *
            (deriv γ t + r * γ t ^ 2) := by
          have hcoef : 2 * (3 * r - 1) * γ t ≤ 0 := by
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith [hr3])) hγpos'.le
          exact mul_nonneg_of_nonpos_of_nonpos hcoef (htail_damping t ht)
        nlinarith
      have hquad : ell t * lp + xp / 2 ≤ 0 := by
        have hfac : 0 ≤ r * q t ^ 2 := mul_nonneg hr.le (sq_nonneg _)
        have hident : ell t * lp + xp / 2 =
            -r * q t ^ 2 * (deriv (deriv γ) t - 2 * r ^ 2 * γ t ^ 3 +
              2 * (3 * r - 1) * γ t * (deriv γ t + r * γ t ^ 2)) := by
          dsimp [ell, xi, lp, xp]
          ring
        rw [hident]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hbracket
      have hexpand :
          2 * r * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (gradΦ (x t)) (v t) +
            inner ℝ (w t) (lp • y t + kv • v t - q t • gradΦ (x t)) + xp / 2 * ‖y t‖ ^ 2 +
              xi t * inner ℝ (y t) (v t) =
            2 * r * γ t * q t ^ 2 * gap t - ell t * q t * inner ℝ (gradΦ (x t)) (y t) +
              (ell t * kv + q t * lp + xi t) * inner ℝ (y t) (v t) + q t * kv * ‖v t‖ ^ 2 +
                (ell t * lp + xp / 2) * ‖y t‖ ^ 2 := by
        have h_elly_lp : inner ℝ (ell t • y t) (lp • y t) =
            ell t * lp * ‖y t‖ ^ 2 := by
          rw [real_inner_smul_left, real_inner_smul_right]
          rw [real_inner_self_eq_norm_sq]
          ring
        have h_qv_lp : inner ℝ (q t • v t) (lp • y t) =
            q t * lp * inner ℝ (v t) (y t) := by
          rw [real_inner_smul_left, real_inner_smul_right]
          ring
        have h_elly_kv : inner ℝ (ell t • y t) (kv • v t) =
            ell t * kv * inner ℝ (y t) (v t) := by
          rw [real_inner_smul_left, real_inner_smul_right]
          ring
        have h_qv_kv : inner ℝ (q t • v t) (kv • v t) =
            q t * kv * ‖v t‖ ^ 2 := by
          rw [real_inner_smul_left, real_inner_smul_right]
          rw [real_inner_self_eq_norm_sq]
          ring
        have h_elly_grad : inner ℝ (ell t • y t) (q t • gradΦ (x t)) =
            ell t * q t * inner ℝ (gradΦ (x t)) (y t) := by
          rw [real_inner_smul_left, real_inner_smul_right]
          rw [real_inner_comm (y t) (gradΦ (x t))]
          ring
        have h_qv_grad : inner ℝ (q t • v t) (q t • gradΦ (x t)) =
            q t ^ 2 * inner ℝ (gradΦ (x t)) (v t) := by
          rw [real_inner_smul_left, real_inner_smul_right]
          rw [real_inner_comm (v t) (gradΦ (x t))]
          ring
        simp only [w, inner_add_left, inner_add_right, inner_sub_right]
        rw [h_elly_lp, h_qv_lp, h_elly_kv, h_qv_kv, h_elly_grad, h_qv_grad]
        rw [real_inner_comm (v t) (y t)]
        ring
      change 2 * r * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (gradΦ (x t)) (v t) +
          inner ℝ (w t) (lp • y t + kv • v t - q t • gradΦ (x t)) + xp / 2 * ‖y t‖ ^ 2 +
            xi t * inner ℝ (y t) (v t) ≤ 0
      rw [hexpand, hmixed]
      have hv2 : 0 ≤ ‖v t‖ ^ 2 := sq_nonneg _
      have hy2 : 0 ≤ ‖y t‖ ^ 2 := sq_nonneg _
      have hgap : 2 * r * γ t * q t ^ 2 * gap t - ell t * q t * gap t = 0 := by
        have h := congrArg (fun a : ℝ => a * gap t) hgapcoef
        simpa [sub_mul] using h
      have hsupport2 : -ell t * q t * inner ℝ (gradΦ (x t)) (y t) +
          ell t * q t * gap t ≤ 0 := by
        linarith [hsupport']
      have hkv : q t * kv * ‖v t‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hkin hv2
      have hquad2 : (ell t * lp + xp / 2) * ‖y t‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hquad hy2
      nlinarith only [hgap, hsupport2, hkv, hquad2]
    /- The local energy has the forced differential inequality. -/
    let m : ℝ → ℝ := fun s => q s * ‖g s‖
    have hm_nonneg : ∀ s, 0 ≤ m s := by
      intro s
      simpa [m, q] using perturbed_weighted_forcing_nonneg t₀ r s γ g
    have hm_interval : ∀ T, B ≤ T →
        IntervalIntegrable m MeasureTheory.volume B T := by
      intro T hBT
      apply (hg.mono_set ?_).intervalIntegrable
      rw [Set.uIcc_of_le hBT]
      intro s hs
      exact hBt₀.le.trans hs.1
    have hI_deriv_tail : ∀ t, t ∈ Set.Ioi t₀ → HasDerivAt I (γ t) t := by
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
    have hI_C1 : ContDiffOn ℝ 1 I (Set.Ioi t₀) := by
      change ContDiffOn ℝ (0 + 1) I (Set.Ioi t₀)
      rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        exact (hI_deriv_tail t ht).differentiableAt.differentiableWithinAt
      · simp
      · rw [contDiffOn_zero]
        exact (hγC2.continuousOn.mono Set.Ioi_subset_Ici_self).congr
          (fun t ht => (hI_deriv_tail t ht).deriv)
    have hq_C1 : ContDiffOn ℝ 1 q (Set.Ioi t₀) := by
      have hexp : ContDiff ℝ 1 (fun u : ℝ => Real.exp (r * u)) := by fun_prop
      simpa [q] using hexp.comp_contDiffOn hI_C1
    have hx_C1 : ContDiffOn ℝ 1 x (Set.Ioi t₀) :=
      (hxC2.mono Set.Ioi_subset_Ici_self).of_le (by norm_num)
    have hγ_C1 : ContDiffOn ℝ 1 γ (Set.Ioi t₀) :=
      (hγC2.mono Set.Ioi_subset_Ici_self).of_le (by norm_num)
    have hv_C1 : ContDiffOn ℝ 1 v (Set.Ioi t₀) := by
      simpa [v] using (hxC2.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hγ'_C1 : ContDiffOn ℝ 1 (deriv γ) (Set.Ioi t₀) := by
      exact (hγC2.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hy_C1 : ContDiffOn ℝ 1 y (Set.Ioi t₀) := by
      simpa [y] using hx_C1.sub contDiffOn_const
    have hell_C1 : ContDiffOn ℝ 1 ell (Set.Ioi t₀) := by
      simpa [ell, mul_assoc] using (hγ_C1.mul hq_C1).const_smul (2 * r)
    have hxi_C1 : ContDiffOn ℝ 1 xi (Set.Ioi t₀) := by
      simpa [xi, mul_assoc, mul_comm, mul_left_comm] using ((hq_C1.pow 2).mul
        (((hγ_C1.pow 2).const_smul (4 * r - 1)).add hγ'_C1)).const_smul (-2 * r)
    have hw_C1 : ContDiffOn ℝ 1 w (Set.Ioi t₀) := by
      simpa [w] using (hell_C1.smul hy_C1).add (hq_C1.smul hv_C1)
    have hgap_C1 : ContDiffOn ℝ 1 gap (Set.Ioi t₀) := by
      simpa [gap] using (hΦ.comp_contDiffOn hx_C1).sub contDiffOn_const
    have hCore_C1 : ContDiffOn ℝ 1 Core (Set.Ioi t₀) := by
      simpa [Core] using ((hq_C1.pow 2).mul hgap_C1).add
        ((hw_C1.norm_sq (𝕜 := ℝ)).const_smul (1 / 2 : ℝ)) |>.add
        ((hxi_C1.div_const 2).mul (hy_C1.norm_sq (𝕜 := ℝ)))
    have hCore_interval : ∀ T, B ≤ T →
        AbsolutelyContinuousOnInterval Core B T := by
      intro T hBT
      apply ContDiffOn.absolutelyContinuousOnInterval
      rw [Set.uIcc_of_le hBT]
      exact hCore_C1.mono (by
        intro s hs
        exact lt_of_lt_of_le hBt₀ hs.1)
    have hw_cont : ∀ T, B ≤ T → ContinuousOn (fun s => ‖w s‖) (Set.Icc B T) := by
      intro T hBT
      exact (hw_C1.continuousOn.mono (by
        intro s hs
        exact lt_of_lt_of_le hBt₀ hs.1)).norm
    have hcore_est : ∀ T, B ≤ T → ∀ t, t ∈ Set.Icc B T →
        Core t ≤ Core B + ∫ s in B..t, ‖w s‖ * m s := by
      intro T hBT t ht
      have hderiv : ∀ s, s ∈ Set.uIcc B T →
          HasDerivAt Core (deriv Core s) s ∧ deriv Core s ≤ ‖w s‖ * m s := by
        intro s hs
        rw [Set.uIcc_of_le hBT] at hs
        have hD := hCore_deriv s hs.1
        have hres := hresidual_nonpos s hs.1
        have hforce := perturbed_forcing_inner_le t₀ r s γ w g
        refine ⟨?_, ?_⟩
        · simpa only [hD.deriv] using hD
        · rw [hD.deriv]
          calc
            _ ≤ 0 + inner ℝ (w s) (q s • g s) := add_le_add hres le_rfl
            _ ≤ ‖w s‖ * m s := by simpa [m, q] using hforce
      exact perturbed_core_interval_estimate B T Core (fun s => ‖w s‖ * m s) hBT
        ((hm_interval T hBT).continuousOn_mul
          ((hw_cont T hBT).mono (by rw [Set.uIcc_of_le hBT])))
        (hCore_interval T hBT) (Filter.Eventually.of_forall hderiv) t ht
    have hCore_nonneg : ∀ t, B ≤ t → 0 ≤ Core t := by
      intro t ht
      dsimp [Core]
      have hq2 : 0 ≤ q t ^ 2 := sq_nonneg _
      have hfirst : 0 ≤ q t ^ 2 * gap t := mul_nonneg hq2 (hgap t)
      have hxi_half : 0 ≤ xi t / 2 := div_nonneg (hxi_nonneg t ht) (by norm_num)
      have hlast : 0 ≤ (xi t / 2) * ‖y t‖ ^ 2 :=
        mul_nonneg hxi_half (sq_nonneg _)
      have hmid : 0 ≤ (1 / 2 : ℝ) * ‖w t‖ ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      linarith
    let c : ℝ := Real.sqrt (2 * Core B + 1)
    have hc : 0 < c := by
      dsimp [c]
      exact Real.sqrt_pos.2 (by linarith [hCore_nonneg B le_rfl])
    have hc_sq : c ^ 2 = 2 * Core B + 1 := by
      dsimp [c]
      rw [Real.sq_sqrt (by linarith [hCore_nonneg B le_rfl])]
    have hc_half : (1 / 2 : ℝ) * c ^ 2 = Core B + 1 / 2 := by
      rw [hc_sq]
      ring
    have hw_bound : ∀ t, B ≤ t → ‖w t‖ ≤ c + ∫ s in B..t, m s := by
      intro t ht
      have hlow : (1 / 2 : ℝ) * ‖w t‖ ^ 2 ≤ Core t := by
        dsimp [Core]
        have hfirst : 0 ≤ q t ^ 2 * gap t := mul_nonneg (sq_nonneg _) (hgap t)
        have hxi_half : 0 ≤ xi t / 2 := div_nonneg (hxi_nonneg t ht) (by norm_num)
        have hlast : 0 ≤ (xi t / 2) * ‖y t‖ ^ 2 :=
          mul_nonneg hxi_half (sq_nonneg _)
        linarith
      have hineq : ∀ u, u ∈ Set.Icc B t →
          (1 / 2 : ℝ) * ‖w u‖ ^ 2 ≤
            (1 / 2 : ℝ) * c ^ 2 + ∫ s in B..u, m s * ‖w s‖ := by
        intro u hu
        have hlowu : (1 / 2 : ℝ) * ‖w u‖ ^ 2 ≤ Core u := by
          dsimp [Core]
          have hfirst : 0 ≤ q u ^ 2 * gap u := mul_nonneg (sq_nonneg _) (hgap u)
          have hxi_half : 0 ≤ xi u / 2 :=
            div_nonneg (hxi_nonneg u hu.1) (by norm_num)
          have hlast : 0 ≤ (xi u / 2) * ‖y u‖ ^ 2 :=
            mul_nonneg hxi_half (sq_nonneg _)
          linarith
        have hest := hcore_est t ht u hu
        calc
          _ ≤ Core u := hlowu
          _ ≤ Core B + ∫ s in B..u, ‖w s‖ * m s := hest
          _ ≤ (Core B + 1 / 2) + ∫ s in B..u, ‖w s‖ * m s := by linarith
          _ = (1 / 2 : ℝ) * c ^ 2 + ∫ s in B..u, m s * ‖w s‖ := by
            rw [hc_half]
            simp_rw [mul_comm (‖w _‖)]
      have hgw := integral_gronwall_norm_bound B t c m (fun s => ‖w s‖)
        (hm_interval t ht) hc (fun s _ => hm_nonneg s) (hw_cont t ht) hineq t ⟨ht, le_rfl⟩
      simpa [abs_of_nonneg (norm_nonneg _)] using hgw
    obtain ⟨M, hM, hMbound⟩ := perturbed_tail_integral_bounded t₀ B m hBt₀.le
      (by simpa [m, q] using hg) hm_nonneg
    refine ⟨B, Core B + (c + M) * M, ?_⟩
    intro t ht
    have hlow : q t ^ 2 * gap t ≤ Core t := by
      dsimp [Core]
      have hmid : 0 ≤ (1 / 2 : ℝ) * ‖w t‖ ^ 2 := by positivity
      have hxi_half : 0 ≤ xi t / 2 := div_nonneg (hxi_nonneg t ht) (by norm_num)
      have hlast : 0 ≤ (xi t / 2) * ‖y t‖ ^ 2 :=
        mul_nonneg hxi_half (sq_nonneg _)
      linarith
    have hW : 0 ≤ c + M := by linarith
    have hprod : IntervalIntegrable (fun s => ‖w s‖ * m s) MeasureTheory.volume B t :=
      (hm_interval t ht).continuousOn_mul ((hw_cont t ht).mono (by rw [Set.uIcc_of_le ht]))
    have hprod_le : (∫ s in B..t, ‖w s‖ * m s) ≤
        ∫ s in B..t, (c + M) * m s := by
      apply intervalIntegral.integral_mono_ae_restrict ht
      · exact hprod
      · exact (hm_interval t ht).const_mul (c + M)
      · change ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc B t),
          ‖w s‖ * m s ≤ (c + M) * m s
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        exact Filter.Eventually.of_forall (fun s hs =>
          mul_le_mul_of_nonneg_right ((hw_bound s hs.1).trans
            (add_le_add_right (hMbound s hs.1) c)) (hm_nonneg s))
    have hest := hcore_est t ht t ⟨ht, le_rfl⟩
    calc
      q t ^ 2 * gap t ≤ Core t := hlow
      _ ≤ Core B + ∫ s in B..t, ‖w s‖ * m s := hest
      _ ≤ Core B + ∫ s in B..t, (c + M) * m s := add_le_add_right hprod_le (Core B)
      _ = Core B + (c + M) * ∫ s in B..t, m s := by rw [intervalIntegral.integral_const_mul]
      _ ≤ Core B + (c + M) * M := by
        gcongr
        exact hMbound t ht
  simpa [hmin'] using
    (perturbed_bigO_of_weighted_bound t₀ r T K γ
      (fun t => Φ (x t) - minimumValue Φ hmin') hgap hweighted)
