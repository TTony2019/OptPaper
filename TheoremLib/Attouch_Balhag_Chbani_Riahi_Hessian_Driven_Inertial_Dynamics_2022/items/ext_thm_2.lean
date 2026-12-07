import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_2
namespace AttouchBalhagChbaniRiahi2022

open Filter Topology

private theorem scaled_minimum_gap {H : Type*} (c : ℝ) (hc : 0 < c) (f : H → ℝ) (z x : H)
    (hz : ∀ y, f z ≤ f y) :
    c * f x - Optimization.minimumValue (fun y => c * f y) = c * (f x - Optimization.minimumValue f) := by
  have hscaled : ∀ y, c * f z ≤ c * f y := fun y =>
    mul_le_mul_of_nonneg_left (hz y) hc.le
  rw [Optimization.minimumValue_eq_of_mem_argminSet (fun y => c * f y) hscaled,
    Optimization.minimumValue_eq_of_mem_argminSet f hz]
  ring

/-- Directional derivative of a positive scalar multiple of a potential. -/
private theorem scaled_gradient_directional_for52 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) (f : H → ℝ) (grad : H → H)
    (hgrad : ∀ y, HasGradientAt f (grad y) y) : ∀ y d,
    HasDerivAt (fun s : ℝ => c * f (y + s • d)) (inner ℝ (c • grad y) d) 0 := by
  intro y d
  have hline : HasDerivAt (fun s : ℝ => y + s • d) d 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (c := y)).add
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const d)) using 1 <;> simp
  have hf : HasFDerivAt f ((InnerProductSpace.toDual ℝ H) (grad y))
      (y + (0 : ℝ) • d) := by
    simpa using (hgrad y).hasFDerivAt
  have hu := hf.comp_hasDerivAt 0 hline
  have hu' : HasDerivAt (fun s : ℝ => f (y + s • d)) (inner ℝ (grad y) d) 0 := by
    exact hu
  simpa [real_inner_smul_left] using hu'.const_mul c

private theorem deriv_nonpos_on_open_tail_for52 {γ : ℝ → ℝ} {t₀ t : ℝ}
    (hmono : AntitoneOn γ (Set.Ici t₀)) (ht : t₀ < t) : deriv γ t ≤ 0 := by
  let g : ℝ → ℝ := fun u => γ (max u t₀)
  have hg : Antitone g := by
    intro u v huv
    exact hmono (Set.mem_Ici.mpr (le_max_right u t₀))
      (Set.mem_Ici.mpr (le_max_right v t₀)) (max_le_max_right t₀ huv)
  have he : γ =ᶠ[nhds t] g := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    simp [g, max_eq_left (Set.mem_Ioi.mp hu).le]
  rw [he.deriv_eq]
  exact hg.deriv_nonpos

private theorem damping_tendsTo_zero_for52 {γ : ℝ → ℝ} (t₀ r T : ℝ)
    (hγ_nonneg : ∀ t, t₀ ≤ t → 0 ≤ γ t) (hmono : AntitoneOn γ (Set.Ici t₀))
    (hreg : ContDiffOn ℝ 2 γ (Set.Ici t₀)) (hr : 0 < r)
    (hdd : ∀ t, T ≤ t → 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) :
    Tendsto γ Filter.atTop (nhds 0) := by
  let g : ℝ → ℝ := fun u => γ (max u t₀)
  have hg : Antitone g := by
    intro u v huv
    exact hmono (Set.mem_Ici.mpr (le_max_right u t₀))
      (Set.mem_Ici.mpr (le_max_right v t₀)) (max_le_max_right t₀ huv)
  have hpos_all : ∀ t, 0 ≤ g t := fun t => hγ_nonneg _ (le_max_right t t₀)
  let L : ℝ := ⨅ t : ℝ, g t
  have hbounded : BddBelow (Set.range g) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hpos_all t
  have hlim : Tendsto γ Filter.atTop (nhds L) := by
    apply (tendsto_atTop_ciInf hg hbounded).congr'
    filter_upwards [eventually_ge_atTop t₀] with u hu
    simp [g, max_eq_left hu]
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
    exact (not_lt_of_ge (deriv_nonpos_on_open_tail_for52 hmono (hAreg.trans_le huA))) hderivpos
  simpa [hLzero] using hlim

private theorem eventually_deriv_add_r_mul_sq_nonpos_for52 {γ : ℝ → ℝ} (t₀ r T : ℝ)
    (hγ_nonneg : ∀ t, t₀ ≤ t → 0 ≤ γ t) (hmono : AntitoneOn γ (Set.Ici t₀))
    (hreg : ContDiffOn ℝ 2 γ (Set.Ici t₀)) (hr : 0 < r)
    (hdd : ∀ t, T ≤ t → 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t) :
    ∃ A, ∀ t, A ≤ t → deriv γ t + r * γ t ^ 2 ≤ 0 := by
  have hγlim := damping_tendsTo_zero_for52 t₀ r T hγ_nonneg hmono hreg hr hdd
  have hγderiv_nonpos : ∀ t > t₀, deriv γ t ≤ 0 :=
    fun _ ht => deriv_nonpos_on_open_tail_for52 hmono ht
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
            exact (le_max_right T t₀).trans (le_trans (by dsimp [A]; linarith) hu))).pow 4)
      · exact (hderivreg.continuousOn.mono fun u hu =>
          lt_of_lt_of_le hAt₀ hu).pow 2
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
        convert hh.deriv using 1 <;> simp <;> ring
      rw [hFderiv]
      have hdd' := hdd u (hAT.trans huA)
      have hdneg := hγderiv_nonpos u hut
      nlinarith
  have hFlim : Tendsto (fun u : ℝ => r ^ 2 * γ u ^ 4) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul (hγlim.pow 4))
  refine ⟨A, ?_⟩
  intro t ht
  have htpos : 0 ≤ r * γ t ^ 2 := mul_nonneg hr.le (sq_nonneg _)
  have htderiv : deriv γ t ≤ 0 := hγderiv_nonpos t (hAt₀.trans_le ht)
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

private theorem convex_potential_gap_le_inner_for52 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → ℝ) (g : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ)
    (hdir : ∀ y d, HasDerivAt (fun s : ℝ => Φ (y + s • d))
      (inner ℝ (g y) d) 0) (y z : H) :
    Φ y - Φ z ≤ inner ℝ (g y) (y - z) := by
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
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one (hdir y (z - y))
  have hs' : inner ℝ (g y) (z - y) ≤ Φ z - Φ y := by
    simpa [slope] using hs
  rw [← neg_le_neg_iff]
  simpa [inner_sub_right, inner_sub_left] using hs'

private theorem inner_energy_scalarization_for52 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Y V G : H) (L Q LP KV XP XI : ℝ) :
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

/-- Derivative of the exponential integral weight used in the Lyapunov energy. -/
private theorem exp_integral_weight_hasDerivAt_for52
    (_t₀ r : ℝ) (γ : ℝ → ℝ) (I : ℝ → ℝ)
    {t : ℝ} (hI : HasDerivAt I (γ t) t) :
    HasDerivAt (fun u => Real.exp (r * I u))
      (r * γ t * Real.exp (r * I t)) t := by
  have hinner : HasDerivAt (fun u => r * I u) (r * γ t) t := hI.const_mul r
  have hexp := (Real.hasDerivAt_exp (r * I t)).comp t hinner
  convert hexp using 1 <;> ring

/-- Theorem 5.2: the exponential rate under the tail condition on `γ`. -/
theorem theorem_5_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ c₀ r : ℝ) (f : H → ℝ) (x : ℝ → H) (γ : ℝ → ℝ)
    (hc₀ : 0 < c₀) (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f)
    (hmin : (Optimization.argminSet f).Nonempty)
    (hγ : (∀ t ∈ Set.Ici t₀, 0 ≤ γ t) ∧ AntitoneOn γ (Set.Ici t₀) ∧
      ContDiffOn ℝ 2 γ (Set.Ici t₀))
    (hr : 0 < r) (htail : ∀ᶠ t in Filter.atTop, 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
      ∀ t ∈ Set.Ici t₀,
        derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
          γ t • derivWithin x (Set.Ici t₀) t + c₀ • gradient f (x t) = 0) :
    HasRate (fun t => f (x t) - Optimization.minimumValue f)
      (fun t => Real.exp (-2 * min r (1 / 3) * ∫ s in t₀..t, γ s)) := by
  rcases Filter.eventually_atTop.1 htail with ⟨Traw, hTraw⟩
  let T := max t₀ Traw
  have ht₀T : t₀ ≤ T := le_max_left _ _
  have htail_r : ∀ t, T ≤ t → 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t := by
    intro t ht
    exact hTraw t ((le_max_right _ _).trans ht)
  let r₀ : ℝ := min r (1 / 3)
  have hr₀ : 0 < r₀ := by
    dsimp [r₀]
    exact lt_min hr (by norm_num)
  have hr₀_le_third : r₀ ≤ 1 / 3 := min_le_right _ _
  have hr₀_le_r : r₀ ≤ r := min_le_left _ _
  have htail_r₀ : ∀ t, T ≤ t → 2 * r₀ ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t := by
    intro t ht
    have hγnonneg : 0 ≤ γ t := hγ.1 t (ht₀T.trans ht)
    have hsq : r₀ ^ 2 ≤ r ^ 2 := by
      nlinarith [sq_nonneg (r - r₀)]
    have hcube : 0 ≤ γ t ^ 3 := pow_nonneg hγnonneg _
    have hscale : r₀ ^ 2 * γ t ^ 3 ≤ r ^ 2 * γ t ^ 3 :=
      mul_le_mul_of_nonneg_right hsq hcube
    nlinarith [htail_r t ht]
  obtain ⟨A, hderiv_tail⟩ := eventually_deriv_add_r_mul_sq_nonpos_for52
    t₀ r₀ T hγ.1 hγ.2.1 hγ.2.2 hr₀ htail_r₀
  rcases hmin with ⟨z, hz⟩
  change ∀ y, f z ≤ f y at hz
  let Φ : H → ℝ := fun y => c₀ * f y
  let g : H → H := fun y => c₀ • gradient f y
  have hΦgap : ∀ t, Φ (x t) - Optimization.minimumValue Φ =
      c₀ * (f (x t) - Optimization.minimumValue f) := by
    intro t
    exact scaled_minimum_gap c₀ hc₀ f z (x t) hz
  have hgdir : ∀ y d, HasDerivAt (fun s : ℝ => Φ (y + s • d))
      (inner ℝ (g y) d) 0 := by
    intro y d
    exact scaled_gradient_directional_for52 c₀ f (gradient f)
      (fun u => (hf.2 u).hasGradientAt) y d
  have hΦconv : ConvexOn ℝ Set.univ Φ := ConvexOn.smul hc₀.le hf.1
  have hΦdiff : Differentiable ℝ Φ := hf.2.const_mul c₀
  have hscaled_ode : ∀ t > t₀,
      deriv (deriv x) t + γ t • deriv x t + g (x t) = 0 := by
    intro t ht
    have hs := Ici_mem_nhds ht
    have hv : derivWithin x (Set.Ici t₀) =ᶠ[nhds t] deriv x := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact derivWithin_of_mem_nhds (Ici_mem_nhds hu)
    have heq := hx.2 t ht.le
    rw [derivWithin_of_mem_nhds hs, hv.deriv_eq,
      derivWithin_of_mem_nhds hs] at heq
    exact heq
  have hscaled_min : ∀ y, Φ z ≤ Φ y := by
    intro y
    dsimp [Φ]
    exact mul_le_mul_of_nonneg_left (hz y) hc₀.le
  have hgap_nonneg : ∀ t, 0 ≤ Φ (x t) - Optimization.minimumValue Φ := by
    intro t
    rw [Optimization.minimumValue_eq_of_mem_argminSet Φ hscaled_min]
    exact sub_nonneg.mpr (hscaled_min (x t))
  have hsupport : ∀ t, Φ (x t) - Optimization.minimumValue Φ ≤
      inner ℝ (g (x t)) (x t - z) := by
    intro t
    rw [Optimization.minimumValue_eq_of_mem_argminSet Φ hscaled_min]
    exact convex_potential_gap_le_inner_for52 Φ g hΦconv hgdir (x t) z
  let B : ℝ := max A (max T t₀) + 1
  have hBt₀ : t₀ < B := by
    dsimp [B]
    linarith [le_max_right T t₀, le_max_right A (max T t₀)]
  have hBA : A ≤ B := by
    dsimp [B]
    linarith [le_max_left A (max T t₀)]
  have hBT : T ≤ B := by
    dsimp [B]
    linarith [le_max_left T t₀, le_max_right A (max T t₀)]
  have hderiv_tail_B : ∀ t, B ≤ t → deriv γ t + r₀ * γ t ^ 2 ≤ 0 := by
    intro t ht
    exact hderiv_tail t (hBA.trans ht)
  have hdd_tail_B : ∀ t, B ≤ t →
      2 * r₀ ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t := by
    intro t ht
    exact htail_r₀ t (hBT.trans ht)
  let I : ℝ → ℝ := fun t => ∫ s in t₀..t, γ s
  have hI_deriv : ∀ t, B ≤ t → HasDerivAt I (γ t) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
    have hγint : IntervalIntegrable γ MeasureTheory.volume t₀ t := by
      exact (hγ.2.2.continuousOn.mono (by
        intro s hs
        rw [Set.uIcc_of_le htt.le] at hs
        exact hs.1)).intervalIntegrable
    have hγcont : ContinuousAt γ t :=
      (hγ.2.2.contDiffAt (Ici_mem_nhds htt)).continuousAt
    have hγmeas : StronglyMeasurableAtFilter γ (nhds t) MeasureTheory.volume :=
      (hγ.2.2.continuousOn.mono (fun s (hs : s ∈ Set.Ioi t₀) =>
        show t₀ ≤ s from le_of_lt hs)).stronglyMeasurableAtFilter
          isOpen_Ioi t htt
    simpa [I] using intervalIntegral.integral_hasDerivAt_right hγint hγmeas hγcont
  let q : ℝ → ℝ := fun t => Real.exp (r₀ * I t)
  have hq_deriv : ∀ t, B ≤ t → HasDerivAt q (r₀ * γ t * q t) t := by
    intro t ht
    simpa [q] using exp_integral_weight_hasDerivAt_for52 t₀ r₀ γ I (hI_deriv t ht)
  -- The remaining weighted Lyapunov calculation uses the two local helpers
  -- above.  Its quadratic sign estimate also needs `htail_r₀` on this tail.
  let ell : ℝ → ℝ := fun t => 2 * r₀ * γ t * q t
  have hell_deriv : ∀ t, B ≤ t →
      HasDerivAt ell (2 * r₀ * q t * (deriv γ t + r₀ * γ t ^ 2)) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
    have hγat : HasDerivAt γ (deriv γ t) t :=
      ((hγ.2.2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have h := ((hγat.mul (hq_deriv t ht)).const_mul (2 * r₀))
    convert h using 1 <;> dsimp [ell] <;> ring_nf
  let xi : ℝ → ℝ := fun t =>
    -2 * r₀ * q t ^ 2 * ((4 * r₀ - 1) * γ t ^ 2 + deriv γ t)
  let gap : ℝ → ℝ := fun t => Φ (x t) - Optimization.minimumValue Φ
  let y : ℝ → H := fun t => x t - z
  let v : ℝ → H := fun t => deriv x t
  let w : ℝ → H := fun t => ell t • y t + q t • v t
  let E : ℝ → ℝ := fun t => q t ^ 2 * gap t +
    (1 / 2 : ℝ) * ‖w t‖ ^ 2 + (xi t / 2) * ‖y t‖ ^ 2
  have hxi_nonneg : ∀ t, B ≤ t → 0 ≤ xi t := by
    intro t ht
    have hq : 0 < q t := Real.exp_pos _
    have hineq : (4 * r₀ - 1) * γ t ^ 2 + deriv γ t ≤ 0 := by
      have hh := hderiv_tail_B t ht
      have hcoef : (3 * r₀ - 1) * γ t ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hr₀_le_third]) (sq_nonneg _)
      linarith
    have hcoef : -2 * r₀ * q t ^ 2 ≤ 0 := by
      nlinarith [sq_pos_of_pos hq]
    dsimp [xi]
    exact mul_nonneg_of_nonpos_of_nonpos hcoef hineq
  have hgap_deriv : ∀ t, B ≤ t →
      HasDerivAt gap (inner ℝ (g (x t)) (v t)) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
    have hxat : HasDerivAt x (deriv x t) t :=
      ((hx.1.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (x t)) (x t) := (hΦdiff (x t)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => x t + s • deriv x t) (deriv x t) 0 := by
      convert ((hasDerivAt_const (x := (0 : ℝ)) (c := x t)).add
        ((hasDerivAt_id (x := (0 : ℝ))).smul_const (deriv x t))) using 1 <;> simp
    have hdir : fderiv ℝ Φ (x t) (deriv x t) = inner ℝ (g (x t)) (deriv x t) := by
      have hleft : HasDerivAt (fun s : ℝ => Φ (x t + s • deriv x t))
          (fderiv ℝ Φ (x t) (deriv x t)) 0 := by
        have hΦzero : HasFDerivAt Φ (fderiv ℝ Φ (x t))
            (x t + (0 : ℝ) • deriv x t) := by simpa using hΦ'
        simpa using hΦzero.comp_hasDerivAt 0 hline
      exact hleft.unique (hgdir (x t) (deriv x t))
    have hpot : HasDerivAt (fun s => Φ (x s))
        (inner ℝ (g (x t)) (deriv x t)) t := by
      simpa [Function.comp_def, hdir] using hΦ'.comp_hasDerivAt t hxat
    simpa [gap, v] using hpot.sub_const (Optimization.minimumValue Φ)
  have hy_deriv : ∀ t, B ≤ t → HasDerivAt y (v t) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
    have hxat : HasDerivAt x (deriv x t) t :=
      ((hx.1.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    simpa [y, v] using hxat.sub_const z
  have hv_deriv : ∀ t, B ≤ t → HasDerivAt v (deriv (deriv x) t) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
    have hvelreg : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
      apply (hx.1.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
      norm_num
    have hvat : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      ((hvelreg.contDiffAt (isOpen_Ioi.mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    simpa [v] using hvat
  have hxi_deriv : ∀ t, B ≤ t → HasDerivAt xi
      (-2 * r₀ * (2 * r₀ * γ t * q t ^ 2 * ((4 * r₀ - 1) * γ t ^ 2 + deriv γ t) +
        q t ^ 2 * (2 * (4 * r₀ - 1) * γ t * deriv γ t + deriv (deriv γ) t))) t := by
    intro t ht
    have htt : t₀ < t := lt_of_lt_of_le hBt₀ ht
    have hγat : HasDerivAt γ (deriv γ t) t :=
      ((hγ.2.2.contDiffAt (Ici_mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hγreg' : ContDiffOn ℝ 1 (deriv γ) (Set.Ioi t₀) := by
      apply (hγ.2.2.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
      norm_num
    have hγ'at : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
      ((hγreg'.contDiffAt (isOpen_Ioi.mem_nhds htt)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hq2 : HasDerivAt (fun u => q u ^ 2) (2 * r₀ * γ t * q t ^ 2) t := by
      convert (hq_deriv t ht).pow 2 using 1 <;> simp [q] <;> ring
    have ha : HasDerivAt (fun u => (4 * r₀ - 1) * γ u ^ 2 + deriv γ u)
        (2 * (4 * r₀ - 1) * γ t * deriv γ t + deriv (deriv γ) t) t := by
      convert ((hγat.pow 2).const_mul (4 * r₀ - 1)).add hγ'at using 1 <;> ring
    convert ((hq2.mul ha).const_mul (-2 * r₀)) using 1 <;> simp [xi] <;> ring
  have hpotential_weight_deriv : ∀ t, B ≤ t → HasDerivAt
      (fun u => q u ^ 2 * gap u)
      (2 * r₀ * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (g (x t)) (v t)) t := by
    intro t ht
    have hq2 : HasDerivAt (fun u => q u ^ 2) (2 * r₀ * γ t * q t ^ 2) t := by
      convert (hq_deriv t ht).pow 2 using 1 <;> simp [q] <;> ring
    convert hq2.mul (hgap_deriv t ht) using 1
  have hw_deriv : ∀ t, B ≤ t → HasDerivAt w
      ((2 * r₀ * q t * (deriv γ t + r₀ * γ t ^ 2)) • y t +
        ((3 * r₀ - 1) * γ t * q t) • v t - q t • g (x t)) t := by
    intro t ht
    have hraw := (hell_deriv t ht).smul (hy_deriv t ht) |>.add
      ((hq_deriv t ht).smul (hv_deriv t ht))
    have hh := hscaled_ode t (lt_of_lt_of_le hBt₀ ht)
    rw [add_assoc] at hh
    have hacc : deriv (deriv x) t = -(γ t • deriv x t + g (x t)) :=
      eq_neg_of_add_eq_zero_left hh
    rw [hacc] at hraw
    convert hraw using 1 <;> simp [ell, y, v] <;> module
  have hw_norm_deriv : ∀ t, B ≤ t → HasDerivAt (fun u => (1 / 2 : ℝ) * ‖w u‖ ^ 2)
      (inner ℝ (w t) ((2 * r₀ * q t * (deriv γ t + r₀ * γ t ^ 2)) • y t +
        ((3 * r₀ - 1) * γ t * q t) • v t - q t • g (x t))) t := by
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
      (((-2 * r₀ * (2 * r₀ * γ t * q t ^ 2 * ((4 * r₀ - 1) * γ t ^ 2 + deriv γ t) +
        q t ^ 2 * (2 * (4 * r₀ - 1) * γ t * deriv γ t + deriv (deriv γ) t))) / 2) *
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
      (2 * r₀ * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (g (x t)) (v t) +
        inner ℝ (w t) ((2 * r₀ * q t * (deriv γ t + r₀ * γ t ^ 2)) • y t +
          ((3 * r₀ - 1) * γ t * q t) • v t - q t • g (x t)) +
        ((-2 * r₀ * (2 * r₀ * γ t * q t ^ 2 * ((4 * r₀ - 1) * γ t ^ 2 + deriv γ t) +
          q t ^ 2 * (2 * (4 * r₀ - 1) * γ t * deriv γ t + deriv (deriv γ) t))) / 2) *
          ‖y t‖ ^ 2 + xi t * inner ℝ (y t) (v t)) t := by
    intro t ht
    convert ((hpotential_weight_deriv t ht).add (hw_norm_deriv t ht)).add
      (hxi_y_norm_deriv t ht) using 1 <;> simp <;> ring
  have hE_deriv_nonpos : ∀ t, B ≤ t → deriv E t ≤ 0 := by
    intro t ht
    let lp : ℝ := 2 * r₀ * q t * (deriv γ t + r₀ * γ t ^ 2)
    let kv : ℝ := (3 * r₀ - 1) * γ t * q t
    let xp : ℝ := -2 * r₀ * (2 * r₀ * γ t * q t ^ 2 *
      ((4 * r₀ - 1) * γ t ^ 2 + deriv γ t) +
      q t ^ 2 * (2 * (4 * r₀ - 1) * γ t * deriv γ t + deriv (deriv γ) t))
    have hqpos : 0 < q t := Real.exp_pos _
    have hγnonneg : 0 ≤ γ t := hγ.1 t (hBt₀.le.trans ht)
    have hellq : 0 ≤ ell t * q t := by dsimp [ell]; positivity
    have hs := hsupport t
    have hsupport' : -ell t * q t * inner ℝ (g (x t)) (y t) ≤
        -ell t * q t * gap t := by
      have := mul_le_mul_of_nonpos_left hs (by linarith [hellq] : -ell t * q t ≤ 0)
      simpa [mul_assoc, mul_left_comm, mul_comm, real_inner_comm] using this
    have hgapcoef : 2 * r₀ * γ t * q t ^ 2 - ell t * q t = 0 := by
      dsimp [ell]
      ring
    have hmixed : ell t * kv + q t * lp + xi t = 0 := by
      dsimp [ell, xi, kv, lp]
      ring
    have hkin : q t * kv ≤ 0 := by
      have hq2 : 0 ≤ q t ^ 2 := sq_nonneg _
      have hthree : 3 * r₀ - 1 ≤ 0 := by linarith [hr₀_le_third]
      have : (3 * r₀ - 1) * γ t * q t ^ 2 ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hthree hγnonneg) hq2
      dsimp [kv]
      nlinarith
    have hbracket : 0 ≤ deriv (deriv γ) t - 2 * r₀ ^ 2 * γ t ^ 3 +
        2 * (3 * r₀ - 1) * γ t * (deriv γ t + r₀ * γ t ^ 2) := by
      have hfirst := hdd_tail_B t ht
      have hfour := hderiv_tail_B t ht
      have hsecond : 0 ≤ 2 * (3 * r₀ - 1) * γ t *
          (deriv γ t + r₀ * γ t ^ 2) := by
        have hcoef : 2 * (3 * r₀ - 1) * γ t ≤ 0 := by
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith [hr₀_le_third])) hγnonneg
        exact mul_nonneg_of_nonpos_of_nonpos hcoef hfour
      nlinarith
    have hquad : ell t * lp + xp / 2 ≤ 0 := by
      have hfac : 0 ≤ r₀ * q t ^ 2 := mul_nonneg hr₀.le (sq_nonneg _)
      have hident : ell t * lp + xp / 2 =
          -r₀ * q t ^ 2 * (deriv (deriv γ) t - 2 * r₀ ^ 2 * γ t ^ 3 +
            2 * (3 * r₀ - 1) * γ t * (deriv γ t + r₀ * γ t ^ 2)) := by
        dsimp [ell, xi, lp, xp]
        ring
      rw [hident]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hbracket
    have hexpand :
        2 * r₀ * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (g (x t)) (v t) +
          inner ℝ (w t) (lp • y t + kv • v t - q t • g (x t)) + xp / 2 * ‖y t‖ ^ 2 +
            xi t * inner ℝ (y t) (v t) =
          2 * r₀ * γ t * q t ^ 2 * gap t - ell t * q t * inner ℝ (g (x t)) (y t) +
            (ell t * kv + q t * lp + xi t) * inner ℝ (y t) (v t) + q t * kv * ‖v t‖ ^ 2 +
              (ell t * lp + xp / 2) * ‖y t‖ ^ 2 := by
      have hscalar := inner_energy_scalarization_for52 (y t) (v t) (g (x t))
        (ell t) (q t) lp kv xp (xi t)
      calc
        2 * r₀ * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (g (x t)) (v t) +
            inner ℝ (w t) (lp • y t + kv • v t - q t • g (x t)) +
              xp / 2 * ‖y t‖ ^ 2 + xi t * inner ℝ (y t) (v t) =
            2 * r₀ * γ t * q t ^ 2 * gap t +
              (q t ^ 2 * inner ℝ (g (x t)) (v t) +
                inner ℝ (ell t • y t + q t • v t)
                  (lp • y t + kv • v t - q t • g (x t)) +
                xp / 2 * ‖y t‖ ^ 2 + xi t * inner ℝ (y t) (v t)) := by
              simp only [w]
              ring
        _ = 2 * r₀ * γ t * q t ^ 2 * gap t +
              (-ell t * q t * inner ℝ (g (x t)) (y t) +
                (ell t * kv + q t * lp + xi t) * inner ℝ (y t) (v t) +
                q t * kv * ‖v t‖ ^ 2 + (ell t * lp + xp / 2) * ‖y t‖ ^ 2) := by rw [hscalar]
        _ = 2 * r₀ * γ t * q t ^ 2 * gap t - ell t * q t *
              inner ℝ (g (x t)) (y t) +
              (ell t * kv + q t * lp + xi t) * inner ℝ (y t) (v t) + q t * kv * ‖v t‖ ^ 2 +
                (ell t * lp + xp / 2) * ‖y t‖ ^ 2 := by ring
    rw [show deriv E t =
        2 * r₀ * γ t * q t ^ 2 * gap t + q t ^ 2 * inner ℝ (g (x t)) (v t) +
          inner ℝ (w t) (lp • y t + kv • v t - q t • g (x t)) + xp / 2 * ‖y t‖ ^ 2 +
            xi t * inner ℝ (y t) (v t) by simpa [lp, kv, xp] using (hE_deriv t ht).deriv]
    rw [hexpand, hmixed]
    have hv2 : 0 ≤ ‖v t‖ ^ 2 := sq_nonneg _
    have hy2 : 0 ≤ ‖y t‖ ^ 2 := sq_nonneg _
    have hfirstnonpos : 2 * r₀ * γ t * q t ^ 2 * gap t -
        ell t * q t * inner ℝ (g (x t)) (y t) ≤ 0 := by
      have hcoef : 2 * r₀ * γ t * q t ^ 2 = ell t * q t := by
        linarith [hgapcoef]
      rw [hcoef]
      have hsub : gap t - inner ℝ (g (x t)) (y t) ≤ 0 := sub_nonpos.mpr hs
      calc
        ell t * q t * gap t - ell t * q t * inner ℝ (g (x t)) (y t) =
            ell t * q t * (gap t - inner ℝ (g (x t)) (y t)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hellq hsub
    have hkin' : q t * kv * ‖v t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hkin hv2
    have hquad' : (ell t * lp + xp / 2) * ‖y t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hquad hy2
    linarith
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
  have hweighted : ∀ t, B ≤ t → q t ^ 2 * gap t ≤ E B := by
    intro t ht
    have htail : E t ≤ E B := hE_antitone (by simp) (by exact ht) ht
    have hrest : 0 ≤ (1 / 2 : ℝ) * ‖w t‖ ^ 2 + (xi t / 2) * ‖y t‖ ^ 2 := by
      apply add_nonneg
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
      · exact mul_nonneg (div_nonneg (hxi_nonneg t ht) (by norm_num)) (sq_nonneg _)
    calc
      q t ^ 2 * gap t ≤ q t ^ 2 * gap t +
          ((1 / 2 : ℝ) * ‖w t‖ ^ 2 + (xi t / 2) * ‖y t‖ ^ 2) := le_add_of_nonneg_right hrest
      _ = E t := by simp [E]; ring
      _ ≤ E B := htail
  unfold HasRate
  rw [Asymptotics.isBigO_iff]
  let C : ℝ := max (E B / c₀) 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right (E B / c₀) 1]
  refine ⟨C, Filter.eventually_atTop.2 ⟨B, ?_⟩⟩
  intro t ht
  let a : ℝ := r₀ * ∫ s in t₀..t, γ s
  have ha : Real.exp a ^ 2 * Real.exp (-2 * a) = 1 := by
    rw [show Real.exp a ^ 2 = Real.exp (a + a) by rw [Real.exp_add]; ring]
    rw [show -2 * a = -(a + a) by ring, ← Real.exp_add]
    simp
  have hwt : Real.exp a ^ 2 * gap t ≤ E B := by simpa [a, q] using hweighted t ht
  have hbound : gap t ≤ E B * Real.exp (-2 * a) := by
    calc
      gap t = (Real.exp a ^ 2 * gap t) * Real.exp (-2 * a) := by
        calc
          gap t = 1 * gap t := by ring
          _ = (Real.exp a ^ 2 * Real.exp (-2 * a)) * gap t := by rw [ha]
          _ = (Real.exp a ^ 2 * gap t) * Real.exp (-2 * a) := by ring
      _ ≤ E B * Real.exp (-2 * a) := mul_le_mul_of_nonneg_right hwt (Real.exp_nonneg _)
  have horig : 0 ≤ f (x t) - Optimization.minimumValue f := by
    apply (mul_nonneg_iff_of_pos_left hc₀).mp
    simpa only [gap, hΦgap] using hgap_nonneg t
  rw [Real.norm_eq_abs, abs_of_nonneg horig, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hscaled : c₀ * (f (x t) - Optimization.minimumValue f) ≤ E B * Real.exp (-2 * a) := by
    simpa only [gap, hΦgap] using hbound
  have hdiv : f (x t) - Optimization.minimumValue f ≤ (E B / c₀) * Real.exp (-2 * a) := by
    calc
      f (x t) - Optimization.minimumValue f = (c₀ * (f (x t) - Optimization.minimumValue f)) / c₀ := by
        field_simp [ne_of_gt hc₀]
      _ ≤ (E B * Real.exp (-2 * a)) / c₀ := div_le_div_of_nonneg_right hscaled hc₀.le
      _ = (E B / c₀) * Real.exp (-2 * a) := by ring
  calc
    f (x t) - Optimization.minimumValue f ≤ (E B / c₀) * Real.exp (-2 * a) := hdiv
    _ ≤ C * Real.exp (-2 * a) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    _ = C * Real.exp (-2 * min r (1 / 3) * ∫ s in t₀..t, γ s) := by
      dsimp [a, r₀]
      congr 2
      ring
end AttouchBalhagChbaniRiahi2022
