import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_3
import Mathlib

set_option maxHeartbeats 400000

open Filter Topology

/-- A chosen global minimum gives nonnegativity of every potential gap. -/
lemma potential_gap_nonneg {H : Type*} (Φ : H → ℝ)
    (hmin : ∃ z, ∀ y, Φ z ≤ Φ y)
    (hminimum : ∀ y, minimumValue Φ hmin ≤ Φ y) (y : H) :
    0 ≤ Φ y - minimumValue Φ hmin := by
  linarith [hminimum y]

/-- An antitone damping coefficient has nonpositive derivative. -/
lemma deriv_nonpos_of_antitone {γ : ℝ → ℝ} (hγmono : Antitone γ) (t : ℝ) :
    deriv γ t ≤ 0 :=
  hγmono.deriv_nonpos

/-- The directional derivative of a convex potential is a supporting functional. -/
lemma convex_directional_supporting {H : Type*} [NormedAddCommGroup H]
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

/-- Convexity bounds the potential gap by the gradient pairing with a minimizer. -/
lemma convex_potential_gap_le_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → ℝ) (gradΦ : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ)
    (hgrad : ∀ y d, HasDerivAt (fun s : ℝ => Φ (y + s • d))
      (inner ℝ (gradΦ y) d) 0) (y z : H) :
    Φ y - Φ z ≤ inner ℝ (gradΦ y) (y - z) := by
  have hs := convex_directional_supporting Φ gradΦ hconv hgrad y (z - y)
  have hsum : y + (z - y) = z := by abel
  rw [hsum] at hs
  rw [← neg_le_neg_iff]
  simpa [inner_sub_right, inner_sub_left] using hs

/-- An eventually convex positive antitone damping coefficient tends to zero. -/
theorem damping_tendsTo_zero_of_eventual_second_deriv {γ : ℝ → ℝ} (t₀ r T : ℝ)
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

/-- The differential consequence of `(H_{γ,r})` used in the Lyapunov argument.
The proof reduces the square estimate to a monotonicity calculation for
`r^2 * γ^4 - (γ')^2`; the preceding lemma supplies the first limiting term. -/
theorem eventually_deriv_add_r_mul_sq_nonpos {γ : ℝ → ℝ} (t₀ r T : ℝ)
    (hpos : ∀ t, t₀ ≤ t → 0 < γ t) (hmono : Antitone γ)
    (hreg : ContDiffOn ℝ 2 γ (Set.Ici t₀)) (hr : 0 < r)
    (hdd : ∀ t, T ≤ t -> 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) :
    ∃ A, ∀ t, A ≤ t → deriv γ t + r * γ t ^ 2 ≤ 0 := by
  have hγlim : Tendsto γ Filter.atTop (nhds 0) :=
    damping_tendsTo_zero_of_eventual_second_deriv t₀ r T hpos hmono hreg hr hdd
  have hγnonneg : ∀ t, t₀ ≤ t → 0 ≤ γ t := fun t ht => (hpos t ht).le
  have hγ''nonneg : ∀ t, max T t₀ ≤ t → 0 ≤ deriv (deriv γ) t := by
    intro t ht
    have hleft : 0 ≤ 2 * r ^ 2 * γ t ^ 3 := by
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r))
        (pow_nonneg (hγnonneg t (le_trans (le_max_right T t₀) ht)) _)
    exact hleft.trans (hdd t (le_trans (le_max_left T t₀) ht))
  have hγderiv_nonpos : ∀ t, deriv γ t ≤ 0 := fun t => hmono.deriv_nonpos
  -- On a strict tail, differentiating
  -- `F t = r^2 * γ t ^ 4 - (deriv γ t)^2` gives `0 ≤ deriv F t`.
  -- Passing this monotonicity estimate to infinity, using `hγlim` and the
  -- corresponding limit of `deriv γ`, selects the nonpositive square root.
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

private lemma inner_energy_scalarization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Y V G : H)
    (L Q LP KV XP XI : ℝ) :
    Q ^ 2 * inner ℝ G V +
        inner ℝ (L • Y + Q • V) (LP • Y + KV • V - Q • G) +
          XP / 2 * ‖Y‖ ^ 2 + XI * inner ℝ Y V =
      -L * Q * inner ℝ G Y + (L * KV + Q * LP + XI) * inner ℝ Y V +
        Q * KV * ‖V‖ ^ 2 + (L * LP + XP / 2) * ‖Y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq Y, ← real_inner_self_eq_norm_sq V]
  simp only [inner_add_left, inner_add_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm G V, real_inner_comm V Y, real_inner_comm Y G]
  ring

/-- On the open time tail, the witnessed within-domain derivatives in a
classical solution recover the ordinary-derivative equation. -/
lemma classicalIGSSolution_tail {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (x : ℝ → H)
    (hx : IsClassicalIGSSolution t₀ γ Φ gradΦ x) :
    ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
      ContDiffOn ℝ 2 γ (Set.Ici t₀) ∧
      (∀ t, t₀ ≤ t → 0 < γ t) ∧
      ∀ t, t₀ < t → deriv (deriv x) t + γ t • deriv x t + gradΦ (x t) = 0 := by
  rcases hx with ⟨hxreg, v, a, hγreg, hγpos, hxv, hva, _, hode⟩
  refine ⟨hxreg, hγreg, hγpos, ?_⟩
  have hvel : ∀ t, t₀ < t → deriv x t = v t := by
    intro t ht
    exact ((hxv t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv
  intro t ht
  have hlocal : deriv x =ᶠ[𝓝 t] v := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hvel s hs
  have hacc : deriv (deriv x) t = a t :=
    (((hva t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq hlocal).deriv
  rw [hacc, hvel t ht]
  exact hode t ht.le

/-- Theorem 2.1, restricted to globally antitone extensions of the damping
coefficient and, for the velocity estimate, globally bounded extensions of x.
The fixed exponent r satisfies the displayed eventual damping inequality. -/
theorem inertial_gradient_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (t₀ r : ℝ) (Φ : H → ℝ) (x : ℝ → H) (γ : ℝ → ℝ) (gradΦ : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ) (hΦ : Differentiable ℝ Φ)
    (hattain : ∃ z, ∀ y, Φ z ≤ Φ y)
    (hminimum : ∀ y, minimumValue Φ hattain ≤ Φ y)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Φ (y + s • h)) (inner ℝ (gradΦ y) h) 0)
    (hγmono : Antitone γ) (hr : 0 < r) (hr3 : r ≤ 1 / 3)
    (hcond : ∃ T : ℝ, ∀ t, T ≤ t → 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t)
    (hx : IsClassicalIGSSolution t₀ γ Φ gradΦ x) :
    IsBigOAtTop (fun t => Φ (x t) - minimumValue Φ hattain)
      (fun t => Real.exp (-2 * r * ∫ s in t₀..t, γ s)) ∧
    ((∃ R, ∀ t, ‖x t‖ ≤ R) →
      IsBigOAtTop (fun t => ‖deriv x t‖)
        (fun t => Real.exp (-r * ∫ s in t₀..t, γ s))) := by
  let hmin := hattain
  rcases hattain with ⟨z, hz⟩
  rcases hcond with ⟨T₀, hdd⟩
  obtain ⟨hxreg, hγreg, hγpos, hode⟩ := classicalIGSSolution_tail t₀ γ Φ gradΦ x hx
  have hgap_nonneg : ∀ t, 0 ≤ Φ (x t) - minimumValue Φ hmin := fun t =>
    potential_gap_nonneg Φ hmin (by simpa [hmin] using hminimum) (x t)
  have hγderiv_nonpos : ∀ t, deriv γ t ≤ 0 := fun t =>
    deriv_nonpos_of_antitone hγmono t
  have hsupport : ∀ t, Φ (x t) - minimumValue Φ hmin ≤
      inner ℝ (gradΦ (x t)) (x t - z) := fun t => by
    rw [minimumValue_eq_sInf Φ hmin, (minimizer_isLeast_range Φ z hz).csInf_eq]
    exact convex_potential_gap_le_inner Φ gradΦ hconv hgrad (x t) z
  obtain ⟨A, hH4⟩ := eventually_deriv_add_r_mul_sq_nonpos t₀ r T₀ hγpos hγmono hγreg hr hdd
  let B : ℝ := max A (max T₀ t₀) + 1
  have hBt₀ : t₀ < B := by
    dsimp [B]
    linarith [le_max_right T₀ t₀, le_max_right A (max T₀ t₀)]
  have hBA : A ≤ B := by
    dsimp [B]
    linarith [le_max_left A (max T₀ t₀)]
  have hBT : T₀ ≤ B := by
    dsimp [B]
    linarith [le_max_left T₀ t₀, le_max_right A (max T₀ t₀)]
  have hH4B : ∀ t, B ≤ t → deriv γ t + r * γ t ^ 2 ≤ 0 := fun t ht =>
    hH4 t (hBA.trans ht)
  let I : ℝ → ℝ := fun t => ∫ s in t₀..t, γ s
  have hI_deriv : ∀ t, B ≤ t → HasDerivAt I (γ t) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
    have hγint : IntervalIntegrable γ MeasureTheory.volume t₀ t := by
      exact (hγreg.continuousOn.mono (by
        intro s hs
        rw [Set.uIcc_of_le htt.le] at hs
        exact hs.1)).intervalIntegrable
    have hγcont : ContinuousAt γ t :=
      (hγreg.contDiffAt (Ici_mem_nhds htt)).continuousAt
    have hγmeas : StronglyMeasurableAtFilter γ (nhds t) MeasureTheory.volume :=
      (hγreg.continuousOn.mono (fun s (hs : s ∈ Set.Ioi t₀) =>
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
      ((hγreg.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have h := ((hγat.mul (hq_deriv t ht)).const_mul (2 * r))
    convert h using 1 <;> dsimp [ell] <;> ring_nf
  let xi : ℝ → ℝ := fun t =>
    -2 * r * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t)
  let gap : ℝ → ℝ := fun t => Φ (x t) - minimumValue Φ hmin
  let y : ℝ → H := fun t => x t - z
  let v : ℝ → H := fun t => deriv x t
  let E : ℝ → ℝ := fun t => q t ^ 2 * gap t +
    (1 / 2 : ℝ) * ‖ell t • y t + q t • v t‖ ^ 2 +
    (xi t / 2) * ‖y t‖ ^ 2
  have hxi_nonneg : ∀ t, B ≤ t → 0 ≤ xi t := by
    intro t ht
    have hγp : 0 < γ t := hγpos t (le_trans hBt₀.le ht)
    have hq : 0 < q t := by exact Real.exp_pos _
    have hineq : (4 * r - 1) * γ t ^ 2 + deriv γ t ≤ 0 := by
      have hh := hH4B t ht
      nlinarith [sq_pos_of_pos hγp, hr3]
    have hcoef : -2 * r * q t ^ 2 ≤ 0 := by
      nlinarith [sq_pos_of_pos hq]
    dsimp [xi]
    exact mul_nonneg_of_nonpos_of_nonpos hcoef hineq
  -- The elementary chain-rule facts are kept separate.  In particular, this
  -- avoids hiding the only use of the directional gradient hypothesis inside
  -- the later scalar normalization of the Lyapunov derivative.
  have hgap_deriv : ∀ t, B ≤ t →
      HasDerivAt gap (inner ℝ (gradΦ (x t)) (v t)) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
    have hxat : HasDerivAt x (deriv x t) t :=
      ((hxreg.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (x t)) (x t) :=
      (hΦ (x t)).hasFDerivAt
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
    simpa [gap, v] using hpot.sub_const (minimumValue Φ hmin)
  have hy_deriv : ∀ t, B ≤ t → HasDerivAt y (v t) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
    have hxat : HasDerivAt x (deriv x t) t :=
      ((hxreg.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    simpa [y, v] using hxat.sub_const z
  have hv_deriv : ∀ t, B ≤ t → HasDerivAt v (deriv (deriv x) t) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
    have hvelreg : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
      apply (hxreg.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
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
      ((hγreg.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hγreg' : ContDiffOn ℝ 1 (deriv γ) (Set.Ioi t₀) := by
      apply (hγreg.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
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
  let w : ℝ → H := fun t => ell t • y t + q t • v t
  have hw_deriv : ∀ t, B ≤ t → HasDerivAt w
      ((2 * r * q t * (deriv γ t + r * γ t ^ 2)) • y t +
        ((3 * r - 1) * γ t * q t) • v t - q t • gradΦ (x t)) t := by
    intro t ht
    have hraw := (hell_deriv t ht).smul (hy_deriv t ht) |>.add
      ((hq_deriv t ht).smul (hv_deriv t ht))
    have hh := hode t (lt_of_lt_of_le hBt₀ ht)
    rw [add_assoc] at hh
    have hacc : deriv (deriv x) t = - (γ t • deriv x t + gradΦ (x t)) :=
      eq_neg_of_add_eq_zero_left hh
    rw [hacc] at hraw
    convert hraw using 1 <;> simp [w, ell, y, v] <;> module
  have hw_norm_deriv : ∀ t, B ≤ t → HasDerivAt (fun u => (1 / 2 : ℝ) * ‖w u‖ ^ 2)
      (inner ℝ (w t) ((2 * r * q t * (deriv γ t + r * γ t ^ 2)) • y t +
        ((3 * r - 1) * γ t * q t) • v t - q t • gradΦ (x t))) t := by
    intro t ht
    have hinner := (hw_deriv t ht).inner ℝ (hw_deriv t ht)
    have hhalf := hinner.const_mul (1 / 2 : ℝ)
    have hfun : (fun u => (1 / 2 : ℝ) * inner ℝ (w u) (w u)) =
        (fun u => (1 / 2 : ℝ) * ‖w u‖ ^ 2) := by
      funext u
      rw [real_inner_self_eq_norm_sq]
    rw [hfun] at hhalf
    convert hhalf using 1
    rw [real_inner_comm]
    ring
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
  have hE_deriv : ∀ t, B ≤ t → HasDerivAt E
      (2 * r * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (gradΦ (x t)) (v t) +
        inner ℝ (w t) ((2 * r * q t * (deriv γ t + r * γ t ^ 2)) • y t +
          ((3 * r - 1) * γ t * q t) • v t - q t • gradΦ (x t)) +
        ((-2 * r * (2 * r * γ t * q t ^ 2 * ((4 * r - 1) * γ t ^ 2 + deriv γ t) +
          q t ^ 2 * (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t))) / 2) *
          ‖y t‖ ^ 2 + xi t * inner ℝ (y t) (v t)) t := by
    intro t ht
    convert ((hpotential_weight_deriv t ht).add (hw_norm_deriv t ht)).add
      (hxi_y_norm_deriv t ht) using 1 <;> simp [E] <;> ring
  have hE_deriv_nonpos : ∀ t, B ≤ t → deriv E t ≤ 0 := by
    intro t ht
    let lp : ℝ := 2 * r * q t * (deriv γ t + r * γ t ^ 2)
    let kv : ℝ := (3 * r - 1) * γ t * q t
    let xp : ℝ := -2 * r * (2 * r * γ t * q t ^ 2 *
      ((4 * r - 1) * γ t ^ 2 + deriv γ t) +
      q t ^ 2 * (2 * (4 * r - 1) * γ t * deriv γ t + deriv (deriv γ) t))
    have hqpos : 0 < q t := Real.exp_pos _
    have hγpos' : 0 < γ t := hγpos t (hBt₀.le.trans ht)
    have hellq : 0 ≤ ell t * q t := by
      dsimp [ell]
      positivity
    have hs := hsupport t
    have hsupport' : -ell t * q t * inner ℝ (gradΦ (x t)) (y t) ≤
        -ell t * q t * gap t := by
      have := mul_le_mul_of_nonpos_left hs (by linarith [hellq] : -ell t * q t ≤ 0)
      simpa [mul_assoc, mul_left_comm, mul_comm, real_inner_comm] using this
    have hgapcoef : 2 * r * γ t * q t ^ 2 - ell t * q t = 0 := by
      dsimp [ell]
      ring
    have hmixed : ell t * kv + q t * lp + xi t = 0 := by
      dsimp [ell, xi, kv, lp]
      ring
    have hkin : q t * kv ≤ 0 := by
      have hq2 : 0 ≤ q t ^ 2 := sq_nonneg _
      have hthree : 3 * r - 1 ≤ 0 := by linarith [hr3]
      have : (3 * r - 1) * γ t * q t ^ 2 ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hthree hγpos'.le) hq2
      dsimp [kv]
      nlinarith
    have hbracket : 0 ≤ deriv (deriv γ) t - 2 * r ^ 2 * γ t ^ 3 +
        2 * (3 * r - 1) * γ t * (deriv γ t + r * γ t ^ 2) := by
      have hfirst := hdd t (hBT.trans ht)
      have hfour := hH4B t ht
      have hsecond : 0 ≤ 2 * (3 * r - 1) * γ t *
          (deriv γ t + r * γ t ^ 2) := by
        have hcoef : 2 * (3 * r - 1) * γ t ≤ 0 := by
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith [hr3])) hγpos'.le
        exact mul_nonneg_of_nonpos_of_nonpos hcoef hfour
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
      have hscalar := inner_energy_scalarization (y t) (v t) (gradΦ (x t))
        (ell t) (q t) lp kv xp (xi t)
      calc
        2 * r * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (gradΦ (x t)) (v t) +
            inner ℝ (w t) (lp • y t + kv • v t - q t • gradΦ (x t)) +
              xp / 2 * ‖y t‖ ^ 2 + xi t * inner ℝ (y t) (v t) =
            2 * r * γ t * q t ^ 2 * gap t +
              (q t ^ 2 * inner ℝ (gradΦ (x t)) (v t) +
                inner ℝ (ell t • y t + q t • v t)
                  (lp • y t + kv • v t - q t • gradΦ (x t)) +
                xp / 2 * ‖y t‖ ^ 2 + xi t * inner ℝ (y t) (v t)) := by
              simp only [w]
              ring
        _ = 2 * r * γ t * q t ^ 2 * gap t +
              (-ell t * q t * inner ℝ (gradΦ (x t)) (y t) +
                (ell t * kv + q t * lp + xi t) * inner ℝ (y t) (v t) +
                q t * kv * ‖v t‖ ^ 2 + (ell t * lp + xp / 2) * ‖y t‖ ^ 2) := by
              rw [hscalar]
        _ = 2 * r * γ t * q t ^ 2 * gap t - ell t * q t *
              inner ℝ (gradΦ (x t)) (y t) +
              (ell t * kv + q t * lp + xi t) * inner ℝ (y t) (v t) +
                q t * kv * ‖v t‖ ^ 2 + (ell t * lp + xp / 2) * ‖y t‖ ^ 2 := by
              ring
    rw [show deriv E t =
        2 * r * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (gradΦ (x t)) (v t) +
          inner ℝ (w t) (lp • y t + kv • v t - q t • gradΦ (x t)) + xp / 2 * ‖y t‖ ^ 2 +
            xi t * inner ℝ (y t) (v t) by
      simpa [lp, kv, xp] using (hE_deriv t ht).deriv]
    rw [hexpand, hmixed]
    have hv2 : 0 ≤ ‖v t‖ ^ 2 := sq_nonneg _
    have hy2 : 0 ≤ ‖y t‖ ^ 2 := sq_nonneg _
    nlinarith
  have hE_nonneg : ∀ t, B ≤ t → 0 ≤ E t := by
    intro t ht
    dsimp [E]
    apply add_nonneg
    · apply add_nonneg
      · exact mul_nonneg (sq_nonneg _) (hgap_nonneg t)
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
    · exact mul_nonneg (div_nonneg (hxi_nonneg t ht) (by norm_num)) (sq_nonneg _)
  have hE_antitone : AntitoneOn E (Set.Ici B) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici B)
    · intro t ht
      exact (hE_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      exact hE_deriv_nonpos t (interior_subset ht)
  have hE_le_base : ∀ ⦃t : ℝ⦄, B ≤ t → E t ≤ E B := by
    intro t ht
    exact hE_antitone (a := B) (b := t)
      (show B ∈ Set.Ici B from Set.mem_Ici.mpr le_rfl)
      (show t ∈ Set.Ici B from Set.mem_Ici.mpr ht) ht
  have hweighted : ∀ t, B ≤ t → q t ^ 2 * gap t ≤ E B := by
    intro t ht
    have htail : E t ≤ E B := hE_le_base ht
    have hrest : 0 ≤ (1 / 2 : ℝ) * ‖w t‖ ^ 2 + (xi t / 2) * ‖y t‖ ^ 2 := by
      apply add_nonneg
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
      · exact mul_nonneg (div_nonneg (hxi_nonneg t ht) (by norm_num)) (sq_nonneg _)
    have hEt : E t = q t ^ 2 * gap t +
        ((1 / 2 : ℝ) * ‖w t‖ ^ 2 + (xi t / 2) * ‖y t‖ ^ 2) := by
      change q t ^ 2 * gap t + (1 / 2 : ℝ) * ‖w t‖ ^ 2 +
          (xi t / 2) * ‖y t‖ ^ 2 = _
      ring
    calc
      q t ^ 2 * gap t ≤ q t ^ 2 * gap t +
          ((1 / 2 : ℝ) * ‖w t‖ ^ 2 + (xi t / 2) * ‖y t‖ ^ 2) :=
        le_add_of_nonneg_right hrest
      _ = E t := hEt.symm
      _ ≤ E B := htail
  constructor
  · let T' : ℝ := max B 1
    let C : ℝ := max (E B) 1
    have hT' : 0 < T' := by
      dsimp [T']
      linarith [le_max_right B 1]
    have hC : 0 < C := by
      dsimp [C]
      linarith [le_max_right (E B) 1]
    unfold IsBigOAtTop
    refine ⟨⟨T', hT', fun t ht => Real.exp_pos _⟩, C, T', hC, hT', ?_⟩
    intro t ht
    let a : ℝ := r * ∫ s in t₀..t, γ s
    have ha : Real.exp a ^ 2 * Real.exp (-2 * a) = 1 := by
      rw [show Real.exp a ^ 2 = Real.exp (a + a) by rw [Real.exp_add]; ring]
      rw [show -2 * a = -(a + a) by ring, ← Real.exp_add]
      simp
    have hwt : Real.exp a ^ 2 * gap t ≤ E B := by
      simpa [a, q] using hweighted t (le_trans (le_max_left B 1) ht)
    have hbound : gap t ≤ E B * Real.exp (-2 * a) := by
      calc
        gap t = (Real.exp a ^ 2 * gap t) * Real.exp (-2 * a) := by
          calc
            gap t = 1 * gap t := by ring
            _ = (Real.exp a ^ 2 * Real.exp (-2 * a)) * gap t := by rw [ha]
            _ = (Real.exp a ^ 2 * gap t) * Real.exp (-2 * a) := by ring
        _ ≤ E B * Real.exp (-2 * a) :=
          mul_le_mul_of_nonneg_right hwt (Real.exp_nonneg _)
    rw [abs_of_nonneg (hgap_nonneg t)]
    calc
      gap t ≤ E B * Real.exp (-2 * a) := hbound
      _ ≤ C * Real.exp (-2 * a) :=
        mul_le_mul_of_nonneg_right (le_max_left (E B) 1) (Real.exp_nonneg _)
      _ = C * Real.exp (-2 * r * ∫ s in t₀..t, γ s) := by
        rw [show -2 * a = -2 * r * ∫ s in t₀..t, γ s by dsimp [a]; ring]
  · intro hbounded
    rcases hbounded with ⟨R, hR⟩
    have hRnonneg : 0 ≤ R := (norm_nonneg (x 0)).trans (hR 0)
    have hEB : 0 ≤ E B := hE_nonneg B le_rfl
    have hwsq : ∀ t, B ≤ t → (1 / 2 : ℝ) * ‖w t‖ ^ 2 ≤ E B := by
      intro t ht
      have htail : E t ≤ E B := hE_le_base ht
      have hpot : 0 ≤ q t ^ 2 * gap t :=
        mul_nonneg (sq_nonneg _) (hgap_nonneg t)
      have hxiTerm : 0 ≤ (xi t / 2) * ‖y t‖ ^ 2 :=
        mul_nonneg (div_nonneg (hxi_nonneg t ht) (by norm_num)) (sq_nonneg _)
      have hrest : 0 ≤ q t ^ 2 * gap t + (xi t / 2) * ‖y t‖ ^ 2 := by
        exact add_nonneg hpot hxiTerm
      calc
        (1 / 2 : ℝ) * ‖w t‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w t‖ ^ 2 +
            (q t ^ 2 * gap t + (xi t / 2) * ‖y t‖ ^ 2) :=
          le_add_of_nonneg_right hrest
        _ = E t := by
          change (1 / 2 : ℝ) * ‖w t‖ ^ 2 +
              (q t ^ 2 * gap t + (xi t / 2) * ‖y t‖ ^ 2) =
            q t ^ 2 * gap t + (1 / 2 : ℝ) * ‖w t‖ ^ 2 +
              (xi t / 2) * ‖y t‖ ^ 2
          ring
        _ ≤ E B := htail
    have hnormw : ∀ t, B ≤ t → ‖w t‖ ≤ Real.sqrt (2 * E B) := by
      intro t ht
      have hsq : ‖w t‖ ^ 2 ≤ 2 * E B := by
        nlinarith [hwsq t ht]
      exact Real.le_sqrt_of_sq_le hsq
    let gq : ℝ → ℝ := fun t => γ t * q t
    have hgq_antitone : AntitoneOn gq (Set.Ici B) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici B)
      · intro t ht
        have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
        have hγat : HasDerivAt γ (deriv γ t) t :=
          ((hγreg.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
        exact (hγat.mul (hq_deriv t ht)).continuousAt.continuousWithinAt
      · intro t ht
        have htB : B ≤ t := interior_subset ht
        have htt : t₀ < t := lt_of_lt_of_le hBt₀ htB
        have hγat : HasDerivAt γ (deriv γ t) t :=
          ((hγreg.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
        exact (hγat.mul (hq_deriv t htB)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htB : B ≤ t := interior_subset ht
        have htt : t₀ < t := lt_of_lt_of_le hBt₀ htB
        have hγat : HasDerivAt γ (deriv γ t) t :=
          ((hγreg.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
        rw [show deriv gq t = deriv γ t * q t + γ t * (r * γ t * q t) by
          simpa [gq] using (hγat.mul (hq_deriv t htB)).deriv]
        have hfour := hH4B t htB
        have hqnonneg : 0 ≤ q t := (Real.exp_pos _).le
        nlinarith
    have hdisp : ∀ t, ‖y t‖ ≤ R + ‖z‖ := by
      intro t
      calc
        ‖y t‖ = ‖x t - z‖ := rfl
        _ ≤ ‖x t‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ R + ‖z‖ := add_le_add (hR t) le_rfl
    let K : ℝ := Real.sqrt (2 * E B) + 2 * r * gq B * (R + ‖z‖)
    have hKnonneg : 0 ≤ K := by
      dsimp [K, gq]
      have hγB : 0 ≤ γ B := (hγpos B hBt₀.le).le
      have hqB : 0 ≤ q B := (Real.exp_pos _).le
      positivity
    have hqv : ∀ t, B ≤ t → q t * ‖v t‖ ≤ K := by
      intro t ht
      have hqpos' : 0 < q t := Real.exp_pos _
      have hgq : gq t ≤ gq B := hgq_antitone (by simp) (by exact ht) ht
      have hell : ell t * ‖y t‖ ≤ 2 * r * gq B * (R + ‖z‖) := by
        have hcoef : 0 ≤ 2 * r * gq t := by
          dsimp [gq]
          have hγnonneg : 0 ≤ γ t := (hγpos t (le_trans hBt₀.le ht)).le
          positivity
        have hright : 0 ≤ R + ‖z‖ := by positivity
        have h1 := mul_le_mul_of_nonneg_left (hdisp t) hcoef
        have h2 := mul_le_mul_of_nonneg_right hgq hright
        dsimp [ell, gq] at h1 ⊢
        nlinarith
      calc
        q t * ‖v t‖ = ‖q t • v t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hqpos']
        _ = ‖w t - ell t • y t‖ := by
          dsimp [w]
          congr 1
          abel
        _ ≤ ‖w t‖ + ‖ell t • y t‖ := norm_sub_le _ _
        _ = ‖w t‖ + ell t * ‖y t‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
          dsimp [ell]
          have hγnonneg : 0 ≤ γ t := (hγpos t (le_trans hBt₀.le ht)).le
          positivity
        _ ≤ Real.sqrt (2 * E B) + 2 * r * gq B * (R + ‖z‖) :=
          add_le_add (hnormw t ht) hell
        _ = K := rfl
    let T' : ℝ := max B 1
    let C : ℝ := K + 1
    have hT' : 0 < T' := by
      dsimp [T']
      linarith [le_max_right B 1]
    have hC : 0 < C := by
      dsimp [C]
      linarith
    unfold IsBigOAtTop
    refine ⟨⟨T', hT', fun t ht => Real.exp_pos _⟩, C, T', hC, hT', ?_⟩
    intro t ht
    let a : ℝ := r * ∫ s in t₀..t, γ s
    have hqpos' : 0 < q t := Real.exp_pos _
    have hqform : q t = Real.exp a := by rfl
    have hvel : ‖deriv x t‖ ≤ C * Real.exp (-a) := by
      have htail := hqv t (le_trans (le_max_left B 1) ht)
      have hinv : q t * Real.exp (-a) = 1 := by
        rw [hqform, ← Real.exp_add]
        simp [a]
      have hbase : ‖v t‖ ≤ K * Real.exp (-a) := by
        calc
          ‖v t‖ = (q t * ‖v t‖) * Real.exp (-a) := by
            rw [mul_assoc, ← mul_comm (Real.exp (-a)) (‖v t‖), ← mul_assoc, hinv, one_mul]
          _ ≤ K * Real.exp (-a) := mul_le_mul_of_nonneg_right htail (Real.exp_nonneg _)
      calc
        ‖deriv x t‖ = ‖v t‖ := rfl
        _ ≤ K * Real.exp (-a) := hbase
        _ ≤ C * Real.exp (-a) := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_nonneg _)
    simpa [a] using hvel
