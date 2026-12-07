import Mathlib
import Foundation.Optimization.Argmin
import TheoremLib.Alvarez_A_second_order_gradient_like_dissipative_dynamical_system_with_Hessian_driven_damping_2002.items.ext_thm_1

/-- A point in `Optimization.argminSet Φ` realizes the infimum used by
`Optimization.minimumValue`. -/
theorem avd_minValue_eq_of_mem_Optimization.argminSet {H : Type*} (Φ : H → ℝ) {z : H}
    (hz : z ∈ Optimization.argminSet Φ) : Optimization.minimumValue Φ = Φ z := by
  change ∀ u : H, Φ z ≤ Φ u at hz
  unfold Optimization.minimumValue
  apply le_antisymm
  · apply csInf_le
    · refine ⟨Φ z, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact hz u
    · exact ⟨z, rfl⟩
  · apply le_csInf
    · show (Set.range Φ).Nonempty
      exact ⟨Φ z, ⟨z, rfl⟩⟩
    · rintro _ ⟨u, rfl⟩
      exact hz u

/-- The supporting inequality for a differentiable convex potential. -/
theorem avd_convex_fderiv_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → ℝ) (hconvex : ConvexOn ℝ Set.univ Φ)
    (hΦ : Differentiable ℝ Φ) (u z : H) :
    Φ u - Φ z ≤ (fderiv ℝ Φ u) (u - z) := by
  let g : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z u
  have hgconv : ConvexOn ℝ Set.univ (Φ ∘ g) := by
    simpa using hconvex.comp_affineMap g
  have hgd : DifferentiableAt ℝ (Φ ∘ g) 1 := by
    exact hΦ.differentiableAt.comp 1 g.differentiableAt
  have hslope := hgconv.slope_le_deriv (by simp) (by simp) zero_lt_one hgd
  have hg0 : g 0 = z := by simp [g, AffineMap.lineMap_apply]
  have hg1 : g 1 = u := by simp [g, AffineMap.lineMap_apply]
  have hderiv : deriv (Φ ∘ g) 1 = (fderiv ℝ Φ u) (u - z) := by
    have hcomp := hΦ.differentiableAt.hasFDerivAt.comp_hasDerivAt 1
      g.differentiableAt.hasDerivAt
    have hcomp' : HasDerivAt (Φ ∘ g) ((fderiv ℝ Φ u) (u - z)) 1 := by
      convert hcomp using 1 <;> simp [g, AffineMap.lineMap_apply]
    exact hcomp'.deriv
  rw [hderiv] at hslope
  simpa [slope, Function.comp_apply, hg0, hg1] using hslope

/-- At a global minimizer, the Fréchet derivative of the potential vanishes. -/
theorem avd_fderiv_eq_zero_of_mem_Optimization.argminSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → ℝ) {z : H}
    (hz : z ∈ Optimization.argminSet Φ) : fderiv ℝ Φ z = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  have hglobal : IsMinOn Φ Set.univ z := by
    change ∀ u : H, Φ z ≤ Φ u at hz
    simpa [IsMinOn] using hz
  exact hglobal.isLocalMin (by simp)

/-- The Riesz representatives of the derivatives inherit a bounded-ball Lipschitz estimate. -/
theorem avd_gradient_lipschitz_of_fderiv_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → ℝ) {R L : ℝ}
    (hL : ∀ x y : H, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ L * ‖x - y‖) (x y : H)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(fderiv ℝ Φ x).adjoint (1 : ℝ) - (fderiv ℝ Φ y).adjoint (1 : ℝ)‖ ≤
      L * ‖x - y‖ := by
  rw [← ContinuousLinearMap.sub_apply, ← ContinuousLinearMap.adjoint.map_sub]
  calc
    ‖(fderiv ℝ Φ x - fderiv ℝ Φ y).adjoint (1 : ℝ)‖ ≤
        ‖(fderiv ℝ Φ x - fderiv ℝ Φ y).adjoint‖ * ‖(1 : ℝ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ := by
      simpa using ContinuousLinearMap.adjoint.norm_map (fderiv ℝ Φ x - fderiv ℝ Φ y)
    _ ≤ L * ‖x - y‖ := hL x y hx hy

/-- The autonomous, time-clamped first-order field associated with AVD.  The
first component records translated time; clamping keeps the coefficient in
its prescribed domain while proving local existence around the initial time. -/
private noncomputable def avdClampedField {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → ℝ) (α t₀ : ℝ) (βExt : ℝ → ℝ)
    (p : ℝ × H × H) : ℝ × H × H :=
  (1, p.2.2,
    -(α / max t₀ (t₀ + p.1)) • p.2.2 -
      βExt (max t₀ (t₀ + p.1)) • (fderiv ℝ Φ p.2.1).adjoint (1 : ℝ))

private theorem avdClampedField_fst {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → ℝ) (α t₀ : ℝ) (βExt : ℝ → ℝ)
    (p : ℝ × H × H) : (avdClampedField Φ α t₀ βExt p).1 = 1 := rfl

private theorem avdClampedField_snd_fst {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → ℝ) (α t₀ : ℝ) (βExt : ℝ → ℝ)
    (p : ℝ × H × H) : (avdClampedField Φ α t₀ βExt p).2.1 = p.2.2 := rfl

private theorem avdClampedField_snd_snd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → ℝ) (α t₀ : ℝ) (βExt : ℝ → ℝ)
    (p : ℝ × H × H) :
    (avdClampedField Φ α t₀ βExt p).2.2 =
      -(α / max t₀ (t₀ + p.1)) • p.2.2 -
        βExt (max t₀ (t₀ + p.1)) • (fderiv ℝ Φ p.2.1).adjoint (1 : ℝ) := rfl

/-- The clamped time always remains in the domain of the coefficient. -/
private theorem avd_clamped_time_ge (t₀ s : ℝ) :
    t₀ ≤ max t₀ (t₀ + s) :=
  le_max_left _ _

/-- Clamping at the initial time is nonexpansive in the translated time. -/
private theorem avd_clamped_time_lipschitz (t₀ a b : ℝ) :
    |max t₀ (t₀ + a) - max t₀ (t₀ + b)| ≤ |a - b| := by
  calc
    |max t₀ (t₀ + a) - max t₀ (t₀ + b)| ≤ |(t₀ + a) - (t₀ + b)| :=
      by simpa [max_comm] using abs_max_sub_max_le_abs (t₀ + a) (t₀ + b) t₀
    _ = |a - b| := by ring_nf

/-- The reciprocal damping coefficient is uniformly bounded after clamping. -/
private theorem avd_clamped_reciprocal_bound (α t₀ s : ℝ) (ht₀ : 0 < t₀) :
    |α / max t₀ (t₀ + s)| ≤ |α| / t₀ := by
  have hge := avd_clamped_time_ge t₀ s
  have hpos : 0 < max t₀ (t₀ + s) := lt_of_lt_of_le ht₀ hge
  rw [abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_left (abs_nonneg α) ht₀ hge

/-- Scalar multiplication is locally Lipschitz jointly in the scalar and vector.
This packages the standard differentiability fact in precisely the neighbourhood
form consumed by the continuation theorem. -/
private theorem avd_smul_local_lipschitz {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (a₀ : ℝ) (x₀ : H) :
    ∃ U ∈ nhds (a₀, x₀), ∃ L : ℝ, 0 ≤ L ∧
      ∀ p ∈ U, ∀ q ∈ U, ‖p.1 • p.2 - q.1 • q.2‖ ≤ L * ‖p - q‖ := by
  have hsmul : ContDiffAt ℝ 1 (fun p : ℝ × H => p.1 • p.2) (a₀, x₀) :=
    contDiff_smul.contDiffAt
  obtain ⟨K, U, hU, hK⟩ := ContDiffAt.exists_lipschitzOnWith hsmul
  refine ⟨U, hU, (K : ℝ), K.coe_nonneg, ?_⟩
  intro p hp q hq
  simpa only [dist_eq_norm] using hK.dist_le_mul p hp q hq

/-- A `C¹` coefficient remains locally Lipschitz after translating time and
clamping it to the initial half-line. -/
private theorem avd_beta_clamped_local (βExt : ℝ → ℝ) (t₀ : ℝ)
    (hβ : ContDiffOn ℝ 1 βExt (Set.Ici t₀)) (s₀ : ℝ) :
    ∃ U ∈ nhds s₀, ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ U, ∀ r ∈ U,
      |βExt (max t₀ (t₀ + s)) - βExt (max t₀ (t₀ + r))| ≤ L * |s - r| := by
  let τ₀ : ℝ := max t₀ (t₀ + s₀)
  let B : ℝ := τ₀ + 1
  have hτ₀ : t₀ ≤ τ₀ := by
    exact avd_clamped_time_ge t₀ s₀
  have hτB : τ₀ < B := by
    dsimp [B]
    linarith
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith
    (hβ.mono (fun _ hx => hx.1)) one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨Metric.ball s₀ 1, Metric.mem_nhds_iff.2 ⟨1, zero_lt_one, by simp⟩,
    (K : ℝ), K.coe_nonneg, ?_⟩
  intro s hs r hr
  have hslt : |s - s₀| < 1 := by
    simpa [Real.dist_eq] using hs
  have hrlt : |r - s₀| < 1 := by
    simpa [Real.dist_eq] using hr
  have hsclamp : |max t₀ (t₀ + s) - τ₀| ≤ |s - s₀| := by
    simpa [τ₀] using avd_clamped_time_lipschitz t₀ s s₀
  have hrclamp : |max t₀ (t₀ + r) - τ₀| ≤ |r - s₀| := by
    simpa [τ₀] using avd_clamped_time_lipschitz t₀ r s₀
  have hsI : max t₀ (t₀ + s) ∈ Set.Icc t₀ B := by
    constructor
    · exact avd_clamped_time_ge t₀ s
    · have : max t₀ (t₀ + s) - τ₀ < 1 :=
        lt_of_le_of_lt (le_trans (le_abs_self _) hsclamp) hslt
      dsimp [B]
      linarith
  have hrI : max t₀ (t₀ + r) ∈ Set.Icc t₀ B := by
    constructor
    · exact avd_clamped_time_ge t₀ r
    · have : max t₀ (t₀ + r) - τ₀ < 1 :=
        lt_of_le_of_lt (le_trans (le_abs_self _) hrclamp) hrlt
      dsimp [B]
      linarith
  calc
    |βExt (max t₀ (t₀ + s)) - βExt (max t₀ (t₀ + r))|
        ≤ (K : ℝ) * |max t₀ (t₀ + s) - max t₀ (t₀ + r)| := by
          simpa only [Real.dist_eq] using hK.dist_le_mul _ hsI _ hrI
    _ ≤ (K : ℝ) * |s - r| :=
      mul_le_mul_of_nonneg_left (avd_clamped_time_lipschitz t₀ s r) K.coe_nonneg

/-- A bounded-ball Lipschitz estimate is, in particular, a local one. -/
private theorem avd_grad_local {H : Type*} [NormedAddCommGroup H]
    (G : H → H)
    (hG : ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : H,
      ‖x‖ ≤ R → ‖y‖ ≤ R → ‖G x - G y‖ ≤ L * ‖x - y‖) (x₀ : H) :
    ∃ U ∈ nhds x₀, ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ U, ∀ y ∈ U,
      ‖G x - G y‖ ≤ L * ‖x - y‖ := by
  let R : ℝ := ‖x₀‖ + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  obtain ⟨L, hL, hLip⟩ := hG R hR
  refine ⟨Metric.ball x₀ 1, Metric.mem_nhds_iff.2 ⟨1, zero_lt_one, by simp⟩,
    L, hL, ?_⟩
  intro x hx y hy
  apply hLip x y
  · calc
      ‖x‖ = ‖(x - x₀) + x₀‖ := by congr 1 <;> abel
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖x₀‖ := by
        gcongr
        have hx' := Metric.mem_ball.mp hx
        simpa only [dist_eq_norm] using hx'.le
      _ = R := by dsimp [R]; ring
  · calc
      ‖y‖ = ‖(y - x₀) + x₀‖ := by congr 1 <;> abel
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖x₀‖ := by
        gcongr
        have hy' := Metric.mem_ball.mp hy
        simpa only [dist_eq_norm] using hy'.le
      _ = R := by dsimp [R]; ring

/-- A globally `C¹` map is locally Lipschitz, in the neighbourhood form used
by the continuation theorem. -/
private theorem avd_contDiff_locally_lipschitz {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hf : ContDiff ℝ 1 f) : LocallyLipschitz f := by
  intro x
  exact hf.contDiffAt.exists_lipschitzOnWith

/-- Local Lipschitz estimates stated with real constants convert directly to
Mathlib's nonnegative-constant formulation. -/
private theorem avd_locally_lipschitz_of_local_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (h : ∀ x, ∃ U ∈ nhds x, ∃ L : ℝ, 0 ≤ L ∧
      ∀ y ∈ U, ∀ z ∈ U, ‖f y - f z‖ ≤ L * ‖y - z‖) :
    LocallyLipschitz f := by
  intro x
  rcases h x with ⟨U, hU, L, hL, hbound⟩
  refine ⟨L.toNNReal, U, hU, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  simpa only [dist_eq_norm_sub, Real.coe_toNNReal _ hL] using hbound y hy z hz

/-- The clamped AVD field is locally Lipschitz.  The proof is deliberately
structural: the two non-smooth scalar/gradient pieces use the explicit local
estimates above, while products, sums, and scalar multiplication are handled
by the `LocallyLipschitz` closure API. -/
private theorem avdClampedField_locally_lipschitz {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → ℝ) (α t₀ : ℝ) (βExt : ℝ → ℝ) (ht₀ : 0 < t₀)
    (hβ : ContDiffOn ℝ 1 βExt (Set.Ici t₀)) (G : H → H)
    (hG : ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : H,
      ‖x‖ ≤ R → ‖y‖ ≤ R → ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hGdef : ∀ x, G x = (fderiv ℝ Φ x).adjoint (1 : ℝ)) :
    LocallyLipschitz (avdClampedField Φ α t₀ βExt) := by
  let τ : ℝ → ℝ := fun s => max t₀ (t₀ + s)
  have hτ : LocallyLipschitz τ := by
    apply avd_locally_lipschitz_of_local_bound
    intro s
    refine ⟨Set.univ, Filter.univ_mem, 1, zero_le_one, ?_⟩
    intro r _ q _
    simpa [τ, Real.dist_eq] using avd_clamped_time_lipschitz t₀ r q
  have hβτ : LocallyLipschitz (fun s => βExt (τ s)) := by
    apply avd_locally_lipschitz_of_local_bound
    intro s
    simpa [τ] using avd_beta_clamped_local βExt t₀ hβ s
  have hdiv : ContDiffOn ℝ 1 (fun t : ℝ => α / t) (Set.Ici t₀) := by
    apply ContDiffOn.div contDiffOn_const contDiffOn_id
    intro t ht
    exact ne_of_gt (lt_of_lt_of_le ht₀ ht)
  have hrecτ : LocallyLipschitz (fun s => α / τ s) := by
    apply avd_locally_lipschitz_of_local_bound
    intro s
    simpa [τ] using avd_beta_clamped_local (fun t => α / t) t₀ hdiv s
  have hGlocal : LocallyLipschitz G := by
    apply avd_locally_lipschitz_of_local_bound
    intro x
    simpa using avd_grad_local G hG x
  have hfst : LocallyLipschitz (fun p : ℝ × H × H => p.1) :=
    avd_contDiff_locally_lipschitz _ contDiff_fst
  have hsndOuter : LocallyLipschitz (fun p : ℝ × H × H => p.2) :=
    avd_contDiff_locally_lipschitz (fun p : ℝ × (H × H) => p.2) contDiff_snd
  have hfstInner : LocallyLipschitz (fun q : H × H => q.1) :=
    avd_contDiff_locally_lipschitz (fun q : H × H => q.1) contDiff_fst
  have hsndInner : LocallyLipschitz (fun q : H × H => q.2) :=
    avd_contDiff_locally_lipschitz (fun q : H × H => q.2) contDiff_snd
  have hx : LocallyLipschitz (fun p : ℝ × H × H => p.2.1) := by
    simpa [Function.comp_def] using hfstInner.comp hsndOuter
  have hv : LocallyLipschitz (fun p : ℝ × H × H => p.2.2) := by
    simpa [Function.comp_def] using hsndInner.comp hsndOuter
  have hsmul : LocallyLipschitz (fun p : ℝ × H => p.1 • p.2) :=
    avd_contDiff_locally_lipschitz _ contDiff_smul
  have hadd : LocallyLipschitz (fun p : H × H => p.1 + p.2) :=
    avd_contDiff_locally_lipschitz _ (contDiff_fst.add contDiff_snd)
  have hneg : LocallyLipschitz (fun u : H => -u) :=
    avd_contDiff_locally_lipschitz _ contDiff_id.neg
  have hdamp : LocallyLipschitz (fun p : ℝ × H × H =>
      -(α / τ p.1) • p.2.2) := by
    simpa [Function.comp_def] using hneg.comp
      (hsmul.comp ((hrecτ.comp hfst).prodMk hv))
  have hforce : LocallyLipschitz (fun p : ℝ × H × H =>
      βExt (τ p.1) • G p.2.1) := by
    simpa [Function.comp_def] using hsmul.comp
      ((hβτ.comp hfst).prodMk (hGlocal.comp hx))
  have hacc : LocallyLipschitz (fun p : ℝ × H × H =>
      -(α / τ p.1) • p.2.2 - βExt (τ p.1) • G p.2.1) := by
    simpa [sub_eq_add_neg, Function.comp_def] using hadd.comp
      (hdamp.prodMk (hneg.comp hforce))
  change LocallyLipschitz (fun p : ℝ × H × H =>
    (1, p.2.2,
      -(α / max t₀ (t₀ + p.1)) • p.2.2 -
        βExt (max t₀ (t₀ + p.1)) • (fderiv ℝ Φ p.2.1).adjoint (1 : ℝ)))
  simpa [τ, hGdef] using
    (LocallyLipschitz.const (1 : ℝ)).prodMk (hv.prodMk hacc)

open scoped RealInnerProductSpace in
/-- The derivative inequality for the Lyapunov function in (A.3). -/
private theorem avd_energy_derivative {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → ℝ} {x v : ℝ → H}
    {β : ℝ → ℝ} {t α b' m : ℝ} {z : H}
    (ht : 0 < t) (hα : 3 ≤ α) (hb : 0 ≤ β t)
    (hβ : HasDerivAt β b' t) (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-(α / t) • v t -
      β t • (fderiv ℝ Φ (x t)).adjoint (1 : ℝ)) t)
    (hΦ : DifferentiableAt ℝ Φ (x t))
    (hsupport : Φ (x t) - m ≤ (fderiv ℝ Φ (x t)) (x t - z)) :
    ∃ d : ℝ, HasDerivAt
      (fun s => s ^ 2 * β s * (Φ (x s) - m) +
        ‖(α - 1) • (x s - z) + s • v s‖ ^ 2 / 2) d t ∧
      d ≤ ((2 * t * β t + t ^ 2 * b') - (α - 1) * (t * β t)) * (Φ (x t) - m) := by
  let G : H := (fderiv ℝ Φ (x t)).adjoint (1 : ℝ)
  let q : ℝ → H := fun s => (α - 1) • (x s - z) + s • v s
  have hq : HasDerivAt q (-(t * β t) • G) t := by
    have h := ((hx.sub_const z).const_smul (α - 1)).add ((hasDerivAt_id t).smul hv)
    convert h using 1
    change -(t * β t) • G =
      (α - 1) • v t + (t • (-(α / t) • v t - β t • G) + (1 : ℝ) • v t)
    match_scalars <;> field_simp [ht.ne'] <;> ring
  have hgap := (hΦ.hasFDerivAt.comp_hasDerivAt t hx).sub_const m
  have hweight : HasDerivAt (fun s => s ^ 2 * β s) (2 * t * β t + t ^ 2 * b') t := by
    convert ((hasDerivAt_id t).pow 2).mul hβ using 1 <;> simp
  have hinner (u : H) : ⟪u, G⟫ = (fderiv ℝ Φ (x t)) u := by
    rw [real_inner_comm]
    dsimp only [G]
    rw [ContinuousLinearMap.adjoint_inner_left]
    change (fderiv ℝ Φ (x t)) u * 1 = _
    exact mul_one _
  have hnorm : HasDerivAt (fun s => ‖q s‖ ^ 2 / 2)
      (-(t * β t) * ((α - 1) * (fderiv ℝ Φ (x t)) (x t - z) +
        t * (fderiv ℝ Φ (x t)) (v t))) t := by
    convert hq.norm_sq.div_const (2 : ℝ) using 1
    simp only [q, inner_smul_right, hinner, map_add, map_smul, smul_eq_mul]
    ring
  refine ⟨_, (hweight.mul hgap).add hnorm, ?_⟩
  have hc : 0 ≤ (α - 1) * (t * β t) := mul_nonneg (by linarith) (mul_nonneg ht.le hb)
  have h := mul_le_mul_of_nonneg_left hsupport hc
  dsimp
  nlinarith only [h]

open scoped RealInnerProductSpace in
/-- A bound on the momentum in (A.3) bounds both position and velocity. -/
private theorem avd_trajectory_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set ℝ} (hD : Convex ℝ D) {t₀ α Q : ℝ}
    (ht₀ : 0 < t₀) (ht₀D : t₀ ∈ D) (htD : D ⊆ Set.Ici t₀) (hα : 3 ≤ α)
    {x v : ℝ → H} {z : H}
    (hx : ∀ t ∈ D, HasDerivAt x (v t) t)
    (hq : ∀ t ∈ D, ‖(α - 1) • (x t - z) + t • v t‖ ≤ Q) :
    ∃ R V : ℝ, ∀ t ∈ D, ‖x t‖ ≤ R ∧ ‖v t‖ ≤ V := by
  let w : ℝ → ℝ := fun t => t * (‖x t - z‖ ^ 2 - Q ^ 2)
  have hw (t : ℝ) (ht : t ∈ D) :
      HasDerivAt w
        (‖x t - z‖ ^ 2 - Q ^ 2 + t * (2 * ⟪x t - z, v t⟫)) t := by
    simpa [w] using (hasDerivAt_id t).mul (((hx t ht).sub_const z).norm_sq.sub_const (Q ^ 2))
  have hwanti : AntitoneOn w D := by
    apply antitoneOn_of_deriv_nonpos hD
    · exact fun t ht => (hw t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hw t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hw t ht').deriv]
      have h := real_inner_le_norm (x t - z) ((α - 1) • (x t - z) + t • v t)
      have hprod := mul_le_mul_of_nonneg_left (hq t ht') (norm_nonneg (x t - z))
      have hpoly : 0 ≤ (α - 2) * ‖x t - z‖ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at h
      nlinarith only [le_trans h hprod, hpoly, sq_nonneg (‖x t - z‖ - Q)]
  let B : ℝ := Real.sqrt (Q ^ 2 + ‖x t₀ - z‖ ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = Q ^ 2 + ‖x t₀ - z‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine ⟨B + ‖z‖, (Q + (α - 1) * B) / t₀, ?_⟩
  intro t ht
  have htge : t₀ ≤ t := htD ht
  have htpos := ht₀.trans_le htge
  have hwle := hwanti ht₀D ht htge
  have htinit := mul_le_mul_of_nonneg_right htge (sq_nonneg ‖x t₀ - z‖)
  have hpos : ‖x t - z‖ ≤ B := by
    have hsq : ‖x t - z‖ ^ 2 ≤ B ^ 2 := by
      apply le_of_mul_le_mul_left _ htpos
      dsimp [w] at hwle
      rw [hBsq]
      nlinarith only [hwle, htinit, mul_nonneg ht₀.le (sq_nonneg Q)]
    nlinarith [norm_nonneg (x t - z), mul_nonneg hB (norm_nonneg (x t - z))]
  constructor
  · exact (norm_le_norm_sub_add _ z).trans (add_le_add_left hpos _)
  · apply (le_div_iff₀ ht₀).2
    calc
      ‖v t‖ * t₀ ≤ ‖v t‖ * t := mul_le_mul_of_nonneg_left htge (norm_nonneg _)
      _ = ‖t • v t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, mul_comm]
      _ ≤ Q + (α - 1) * B := by
        let u := (α - 1) • (x t - z)
        rw [show t • v t = (u + t • v t) - u by abel]
        apply (norm_sub_le _ _).trans
        rw [show ‖u‖ = (α - 1) * ‖x t - z‖ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]]
        exact add_le_add (hq t ht) (mul_le_mul_of_nonneg_left hpos (by linarith))

/-- A twice continuously differentiable AVD solution with its initial data on the half-line. -/
def IsAVDSolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → ℝ) (α t₀ : ℝ) (β : Set.Ici t₀ → ℝ) (x₀ v₀ : H)
    (x : Set.Ici t₀ → H) : Prop :=
  ∃ xExt : ℝ → H, ContDiffOn ℝ 2 xExt (Set.Ici t₀) ∧
    (∀ t, x t = xExt t) ∧ xExt t₀ = x₀ ∧
    HasDerivWithinAt xExt v₀ (Set.Ici t₀) t₀ ∧
    ∀ t (ht : t₀ ≤ t),
      HasDerivWithinAt (derivWithin xExt (Set.Ici t₀))
        (-(α / t) • derivWithin xExt (Set.Ici t₀) t - β ⟨t, ht⟩ •
          (fderiv ℝ Φ (xExt t)).adjoint (1 : ℝ))
        (Set.Ici t₀) t

/-- The global-existence and rate assertion of Theorem A.1. -/
theorem avd_global_solution_and_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → ℝ) (α t₀ : ℝ) (β : Set.Ici t₀ → ℝ) (x₀ v₀ : H)
    (hΦ : ContDiff ℝ 1 Φ)
    (hconvex : ConvexOn ℝ Set.univ Φ)
    (hgrad_lip : ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : H,
      ‖x‖ ≤ R → ‖y‖ ≤ R → ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ L * ‖x - y‖)
    (hmin : (Optimization.argminSet Φ).Nonempty) (hα : 3 ≤ α) (ht₀ : 0 < t₀)
    (hβ_reg : ∃ βExt : ℝ → ℝ, ContDiffOn ℝ 1 βExt (Set.Ici t₀) ∧
      (∀ t (ht : t₀ ≤ t), βExt t = β ⟨t, ht⟩) ∧
      ∀ t (ht : t₀ ≤ t), 0 < β ⟨t, ht⟩ ∧
        derivWithin βExt (Set.Ici t₀) t ≤ (α - 3) * β ⟨t, ht⟩ / t) :
    ∃ x : Set.Ici t₀ → H, IsAVDSolution Φ α t₀ β x₀ v₀ x ∧
      (∀ u, IsAVDSolution Φ α t₀ β x₀ v₀ u → u = x) ∧
      Bornology.IsBounded (Set.range x) ∧
      ∃ C > 0, ∃ T, ∀ t ≥ T, ∀ ht : t₀ ≤ t,
        |Φ (x ⟨t, ht⟩) - Optimization.minimumValue Φ| ≤ C / (t ^ 2 * β ⟨t, ht⟩) := by
  rcases hmin with ⟨z, hz⟩
  have hz_Optimization.argminSet : z ∈ Optimization.argminSet Φ := hz
  change ∀ u : H, Φ z ≤ Φ u at hz
  have hminValue : Optimization.minimumValue Φ = Φ z :=
    avd_minValue_eq_of_mem_Optimization.argminSet Φ hz
  have hnonneg : ∀ u : H, 0 ≤ Φ u - Optimization.minimumValue Φ := by
    intro u
    rw [hminValue]
    exact sub_nonneg.mpr (hz u)
  have hgradient_support : ∀ u : H, Φ u - Φ z ≤ (fderiv ℝ Φ u) (u - z) := by
    intro u
    apply avd_convex_fderiv_le Φ hconvex
    exact hΦ.differentiable (by norm_num)
  have hgradient_zero : (fderiv ℝ Φ z).adjoint (1 : ℝ) = 0 := by
    rw [avd_fderiv_eq_zero_of_mem_Optimization.argminSet Φ hz_Optimization.argminSet]
    simp
  have hgradient_lip : ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : H,
      ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖(fderiv ℝ Φ x).adjoint (1 : ℝ) - (fderiv ℝ Φ y).adjoint (1 : ℝ)‖ ≤
          L * ‖x - y‖ := by
    intro R hR
    obtain ⟨L, hL, hbound⟩ := hgrad_lip R hR
    exact ⟨L, hL, fun x y hx hy =>
      avd_gradient_lipschitz_of_fderiv_lipschitz Φ hbound x y hx hy⟩
  rcases hβ_reg with ⟨βExt, hβdiff, hβeq, hβposderiv⟩
  let G : H → H := fun u => (fderiv ℝ Φ u).adjoint (1 : ℝ)
  have hGdef : ∀ u, G u = (fderiv ℝ Φ u).adjoint (1 : ℝ) := fun _ => rfl
  have hG_lip : ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : H,
      ‖x‖ ≤ R → ‖y‖ ≤ R → ‖G x - G y‖ ≤ L * ‖x - y‖ := by
    simpa [G] using hgradient_lip
  have hFieldLL : LocallyLipschitz (avdClampedField Φ α t₀ βExt) :=
    avdClampedField_locally_lipschitz Φ α t₀ βExt ht₀ hβdiff G hG_lip hGdef
  have hFieldLocal : ∀ p, ∃ U ∈ nhds p, ∃ L : ℝ, 0 ≤ L ∧
      ∀ q ∈ U, ∀ r ∈ U,
        ‖avdClampedField Φ α t₀ βExt q - avdClampedField Φ α t₀ βExt r‖ ≤
          L * ‖q - r‖ := by
    intro p
    rcases hFieldLL p with ⟨K, U, hU, hK⟩
    refine ⟨U, hU, (K : ℝ), K.coe_nonneg, ?_⟩
    intro q hq r hr
    simpa only [dist_eq_norm_sub] using hK.dist_le_mul q hq r hr
  obtain ⟨Tmax, Y, hmax, hmax_unique, hendpoint⟩ :=
    Alvarez2002.cauchy_lipschitz_continuation
      (avdClampedField Φ α t₀ βExt) (0, x₀, v₀) hFieldLocal
  let D : Set ℝ := {t : ℝ | t₀ ≤ t ∧ ((t - t₀ : ℝ) : WithTop ℝ) < Tmax}
  have hD : Convex ℝ D := by
    rw [convex_iff_ordConnected]
    refine ⟨?_⟩
    intro a ha b hb t ht
    exact ⟨ha.1.trans ht.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr (sub_le_sub_right ht.2 _)) hb.2⟩
  have hD0 : t₀ ∈ D := ⟨le_rfl, by simpa using hmax.1⟩
  have hDsub : D ⊆ Set.Ici t₀ := fun _ ht => ht.1
  let x : ℝ → H := fun t => (Y (t - t₀)).2.1
  let v : ℝ → H := fun t => (Y (t - t₀)).2.2
  have hY (t : ℝ) (ht : t ∈ D) :
      HasDerivAt Y (avdClampedField Φ α t₀ βExt (Y (t - t₀))) (t - t₀) :=
    hmax.2.1.2.2 _ ⟨sub_nonneg.mpr ht.1, ht.2⟩
  have hYtime (t : ℝ) (ht : t ∈ D) : (Y (t - t₀)).1 = t - t₀ := by
    let f : ℝ → ℝ := fun s => (Y (s - t₀)).1 - (s - t₀)
    have hd (s : ℝ) (hs : s ∈ D) : HasDerivAt f 0 s := by
      have hy := (hY s hs).scomp s ((hasDerivAt_id s).sub_const t₀)
      have h := hy.hasFDerivAt.fst.hasDerivAt
      simpa [f, Function.comp_def, avdClampedField_fst] using
        h.sub ((hasDerivAt_id s).sub_const t₀)
    have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun s hs => (hd s hs).hasDerivWithinAt) (fun _ _ => by simp) hD hD0 ht
    have hf0 : f t₀ = 0 := by simp [f, hmax.2.1.2.1]
    rw [hf0, sub_zero, zero_mul, norm_le_zero_iff] at hbound
    exact sub_eq_zero.mp hbound
  have hx (t : ℝ) (ht : t ∈ D) : HasDerivAt x (v t) t := by
    have hy := (hY t ht).scomp t ((hasDerivAt_id t).sub_const t₀)
    have h := hy.hasFDerivAt.snd.fst.hasDerivAt
    simpa [x, v, Function.comp_def, avdClampedField_snd_fst] using h
  have hv (t : ℝ) (ht : t ∈ D) :
      HasDerivAt v (-(α / t) • v t - βExt t • G (x t)) t := by
    have hy := (hY t ht).scomp t ((hasDerivAt_id t).sub_const t₀)
    have h := hy.hasFDerivAt.snd.snd.hasDerivAt
    simpa [v, x, G, Function.comp_def, avdClampedField_snd_snd, hYtime t ht,
      show t₀ + (t - t₀) = t by ring, max_eq_right ht.1] using h
  let E : ℝ → ℝ := fun t => t ^ 2 * βExt t * (Φ (x t) - Φ z) +
    ‖(α - 1) • (x t - z) + t • v t‖ ^ 2 / 2
  have hEanti : AntitoneOn E D := by
    apply antitoneOn_of_deriv_nonpos hD
    · have hβc := hβdiff.continuousOn.mono hDsub
      have hxc : ContinuousOn x D := fun t ht => (hx t ht).continuousAt.continuousWithinAt
      have hvc : ContinuousOn v D := fun t ht => (hv t ht).continuousAt.continuousWithinAt
      exact ((continuousOn_id.pow 2).mul hβc |>.mul
        ((hΦ.continuous.comp_continuousOn hxc).sub continuousOn_const)).add
        ((((continuousOn_const.smul (hxc.sub continuousOn_const)).add
          (continuousOn_id.smul hvc)).norm.pow 2).div_const 2)
    · intro t ht
      have h := interior_mono hDsub ht
      rw [interior_Ici] at h
      have hdβ := ((hβdiff.differentiableOn (by norm_num)) t (interior_subset ht).1).differentiableAt
        (Ici_mem_nhds h)
      exact (((differentiableAt_id.pow 2).mul hdβ |>.mul
        (((hΦ.differentiable (by norm_num)).differentiableAt.comp t
          (hx t (interior_subset ht)).differentiableAt).sub_const _)).add
        (((((hx t (interior_subset ht)).sub_const z).const_smul (α - 1)).add
          ((hasDerivAt_id t).smul (hv t (interior_subset ht)))).norm_sq.div_const 2).differentiableAt
        ).differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have ht₀t : t₀ < t := by
        have h := interior_mono hDsub ht
        simpa [interior_Ici] using h
      have hdβ := ((hβdiff.differentiableOn (by norm_num)) t ht'.1).differentiableAt
        (Ici_mem_nhds ht₀t)
      have hb := hβposderiv t ht'.1
      have hbpos : 0 < βExt t := by rw [hβeq t ht'.1]; exact hb.1
      have htt := ht₀.trans ht₀t
      obtain ⟨d, hd, hdi⟩ := avd_energy_derivative htt hα hbpos.le hdβ.hasDerivAt
        (hx t ht') (hv t ht') ((hΦ.differentiable (by norm_num)).differentiableAt)
        (hgradient_support (x t))
      rw [show deriv E t = d from hd.deriv]
      apply hdi.trans (mul_nonpos_of_nonpos_of_nonneg ?_ (sub_nonneg.mpr (hz (x t))))
      have hβt : derivWithin βExt (Set.Ici t₀) t = deriv βExt t :=
        hdβ.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t₀ t ht'.1)
      have hh := (le_div_iff₀ htt).mp (by simpa only [hβt, hβeq t ht'.1] using hb.2 :
        deriv βExt t ≤ (α - 3) * βExt t / t)
      have hh' := mul_le_mul_of_nonneg_left hh htt.le
      nlinarith only [hh']
  have hEparts (t : ℝ) (ht : t ∈ D) :
      t ^ 2 * βExt t * (Φ (x t) - Φ z) ≤ E t ∧
      ‖(α - 1) • (x t - z) + t • v t‖ ^ 2 / 2 ≤ E t := by
    have hb : 0 < βExt t := (hβeq t ht.1).symm ▸ (hβposderiv t ht.1).1
    have hgap := sub_nonneg.mpr (hz (x t))
    dsimp [E]
    constructor <;> linarith [show 0 ≤ t ^ 2 * βExt t * (Φ (x t) - Φ z) by positivity,
      sq_nonneg ‖(α - 1) • (x t - z) + t • v t‖]
  let Q : ℝ := Real.sqrt (2 * E t₀)
  have hE0 : 0 ≤ E t₀ := (by positivity : 0 ≤
    ‖(α - 1) • (x t₀ - z) + t₀ • v t₀‖ ^ 2 / 2).trans (hEparts t₀ hD0).2
  have hQ (t : ℝ) (ht : t ∈ D) : ‖(α - 1) • (x t - z) + t • v t‖ ≤ Q := by
    have h := (hEparts t ht).2.trans (hEanti hD0 ht ht.1)
    have hQsq : Q ^ 2 = 2 * E t₀ := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (2 * E t₀),
      norm_nonneg ((α - 1) • (x t - z) + t • v t)]
  obtain ⟨R, V, hbounds⟩ :=
    avd_trajectory_bound hD ht₀ hD0 hDsub hα hx hQ
  have htop : Tmax = ⊤ := by
    by_contra hne
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hne
    have hTpos : 0 < T := by simpa [← hT] using hmax.1
    have hset : {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < Tmax} = Set.Ico 0 T := by
      ext s
      simp [← hT]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hβdiff.continuousOn.mono (show Set.Icc t₀ (t₀ + T) ⊆ Set.Ici t₀ from fun _ hs => hs.1))
    let R' := max R ‖z‖ + 1
    have hR' : 0 < R' := by
      have := (norm_nonneg z).trans (le_max_right R ‖z‖)
      dsimp [R']
      linarith
    obtain ⟨L, hL, hLip⟩ := hG_lip R' hR'
    let K : NNReal := ⟨max (max V (|α| / t₀ * V + |M| * (L * (R' + ‖z‖)))) 0,
      le_max_right _ _⟩
    have hFbound (s : ℝ) (hs : s ∈ Set.Ico 0 T) :
        ‖avdClampedField Φ α t₀ βExt (Y s)‖ ≤ max 1 (K : ℝ) := by
      let t := t₀ + s
      have hsub : t - t₀ = s := by dsimp [t]; ring
      have htI : t ∈ Set.Icc t₀ (t₀ + T) :=
        ⟨le_add_of_nonneg_right hs.1, add_le_add_right hs.2.le _⟩
      have htD : t ∈ D := ⟨htI.1, by rw [hsub, ← hT]; exact WithTop.coe_lt_coe.mpr hs.2⟩
      have hY1 : (Y s).1 = s := by simpa only [hsub] using hYtime t htD
      have hYx : (Y s).2.1 = x t := by simp [x, hsub]
      have hYv : (Y s).2.2 = v t := by simp [v, hsub]
      have hxR : ‖x t‖ ≤ R' := (hbounds t htD).1.trans
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
      have hzR : ‖z‖ ≤ R' := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
      have hg : ‖G (x t)‖ ≤ L * (R' + ‖z‖) := calc
        ‖G (x t)‖ = ‖G (x t) - G z‖ := by rw [hGdef z, hgradient_zero, sub_zero]
        _ ≤ L * ‖x t - z‖ := hLip _ _ hxR hzR
        _ ≤ L * (R' + ‖z‖) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left hxR _)) hL
      have hβM : ‖βExt t‖ ≤ |M| := (hM t htI).trans (le_abs_self _)
      have hvb := (hbounds t htD).2
      have hcoef : ‖-(α / t)‖ ≤ |α| / t₀ := by
        rw [norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos (ht₀.trans_le htI.1)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) ht₀ htI.1
      change ‖((1 : ℝ), (Y s).2.2,
        -(α / max t₀ (t₀ + (Y s).1)) • (Y s).2.2 -
          βExt (max t₀ (t₀ + (Y s).1)) • G ((Y s).2.1))‖ ≤ _
      rw [hY1, hYx, hYv, max_eq_right htI.1, Prod.norm_def, Prod.norm_def,
        norm_one, max_le_iff, max_le_iff]
      refine ⟨le_max_left _ _, (hvb.trans ?_).trans (le_max_right _ _), ?_⟩
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · apply (norm_sub_le _ _).trans
        rw [norm_smul, norm_smul]
        apply (add_le_add (mul_le_mul hcoef hvb (norm_nonneg _) (by positivity))
          (mul_le_mul hβM hg (norm_nonneg _) (abs_nonneg _))).trans
        exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    let K' : NNReal := max 1 K
    have hYL : LipschitzOnWith K' Y (Set.Ico 0 T) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs r hr
      simp only [dist_eq_norm]
      apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le ?_ hFbound (convex_Ico _ _) hr hs
      intro u hu
      exact (hmax.2.1.2.2 u (hset ▸ hu)).hasDerivWithinAt
    have hcl : T ∈ closure (Set.Ico (0 : ℝ) T) := by
      rw [closure_Ico hTpos.ne]
      exact ⟨hTpos.le, le_rfl⟩
    haveI : (nhdsWithin T (Set.Ico 0 T)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hcbase : Cauchy (nhdsWithin T (Set.Ico 0 T)) :=
      cauchy_nhds.mono' inferInstance nhdsWithin_le_nhds
    have hc := hcbase.map_of_le hYL.uniformContinuousOn
      (Filter.le_principal_iff.mpr self_mem_nhdsWithin)
    obtain ⟨l, hl⟩ := cauchy_map_iff_exists_tendsto.mp hc
    obtain ⟨S, hTS, Z, hZ, hYZ⟩ := hendpoint T hT.symm l (hset ▸ hl)
    have hsubS : {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < Tmax} ⊆
        {s : ℝ | 0 ≤ s ∧ s < S} := by
      rw [hset]
      exact fun s hs => ⟨hs.1, hs.2.trans hTS⟩
    have hmaxS := hmax.2.2 _ Z
      (show (Set.Ico 0 S).OrdConnected from (convex_Ico _ _).ordConnected)
      ⟨le_rfl, hTpos.trans hTS⟩ hZ hsubS
      (fun s hs hsT => (hYZ s hs ((show s ∈ Set.Ico 0 T by rw [← hset]; exact ⟨hs, hsT⟩).2)).symm)
    have hbad := hmaxS (show T ∈ {s : ℝ | 0 ≤ s ∧ s < S} ∩ Set.Ici 0 from
      ⟨⟨hTpos.le, hTS⟩, hTpos.le⟩)
    rw [hset] at hbad
    exact lt_irrefl T hbad.2
  have hglobal : D = Set.Ici t₀ := by
    ext t
    exact ⟨fun ht => ht.1, fun ht => ⟨ht, htop.symm ▸ WithTop.coe_lt_top _⟩⟩
  have hdiff := uniqueDiffOn_Ici t₀
  have hxw (t : ℝ) (ht : t ∈ Set.Ici t₀) :
      HasDerivWithinAt x (v t) (Set.Ici t₀) t := (hx t (hglobal ▸ ht)).hasDerivWithinAt
  have hvw (t : ℝ) (ht : t ∈ Set.Ici t₀) :
      HasDerivWithinAt v (-(α / t) • v t - βExt t • G (x t)) (Set.Ici t₀) t :=
    (hv t (hglobal ▸ ht)).hasDerivWithinAt
  have hdx : Set.EqOn (derivWithin x (Set.Ici t₀)) v (Set.Ici t₀) :=
    fun t ht => (hxw t ht).derivWithin (hdiff t ht)
  have hGcont : Continuous G :=
    (avd_locally_lipschitz_of_local_bound G (avd_grad_local G hG_lip)).continuous
  have hxc : ContinuousOn x (Set.Ici t₀) := fun t ht => (hxw t ht).continuousWithinAt
  have hvc : ContinuousOn v (Set.Ici t₀) := fun t ht => (hvw t ht).continuousWithinAt
  have hacccont : ContinuousOn (fun t : ℝ => -(α / t) • v t - βExt t • G (x t)) (Set.Ici t₀) :=
    ((continuousOn_const.div continuousOn_id (fun t ht => (ht₀.trans_le ht).ne')).neg.smul hvc).sub
      (hβdiff.continuousOn.smul (hGcont.comp_continuousOn hxc))
  have hvC1 : ContDiffOn ℝ 1 v (Set.Ici t₀) := by
    apply (contDiffOn_one_iff_derivWithin hdiff).2
    refine ⟨fun t ht => (hvw t ht).differentiableWithinAt, ?_⟩
    exact hacccont.congr (fun t ht => (hvw t ht).derivWithin (hdiff t ht))
  have hxC2 : ContDiffOn ℝ 2 x (Set.Ici t₀) := by
    change ContDiffOn ℝ (1 + 1) x (Set.Ici t₀)
    exact (contDiffOn_succ_iff_derivWithin hdiff).2
      ⟨fun t ht => (hxw t ht).differentiableWithinAt, by simp, hvC1.congr hdx⟩
  have hx0 : x t₀ = x₀ := by simp [x, hmax.2.1.2.1]
  have hv0 : v t₀ = v₀ := by simp [v, hmax.2.1.2.1]
  refine ⟨fun t => x t, ⟨x, hxC2, fun _ => rfl, hx0, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [hv0] using hxw t₀ (Set.mem_Ici.mpr le_rfl)
  · intro t ht
    rw [hdx ht, ← hβeq t ht]
    exact (hvw t ht).congr_of_mem (fun _ hs => hdx hs) ht
  · rintro u ⟨uExt, huC2, hueq, hu0, huw0, hode⟩
    let w := derivWithin uExt (Set.Ici t₀)
    have hw0 : w t₀ = v₀ := huw0.derivWithin (hdiff _ (Set.mem_Ici.mpr le_rfl))
    have hu (t : ℝ) (ht : t₀ ≤ t) : HasDerivWithinAt uExt (w t) (Set.Ici t₀) t :=
      ((huC2.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
    let W : ℝ → ℝ × H × H := fun s => (s, uExt (t₀ + s), w (t₀ + s))
    have hW0 : W 0 = (0, x₀, v₀) := by simp [W, hu0, hw0]
    have hW (s : ℝ) (hs : 0 ≤ s) :
        HasDerivWithinAt W (avdClampedField Φ α t₀ βExt (W s)) (Set.Ici 0) s := by
      have hts := le_add_of_nonneg_right (a := t₀) hs
      have hshift : HasDerivWithinAt (fun r : ℝ => t₀ + r) 1 (Set.Ici 0) s :=
        ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun r : ℝ => t₀ + r) (Set.Ici 0) (Set.Ici t₀) :=
        fun r hr => Set.mem_Ici.mpr (le_add_of_nonneg_right (Set.mem_Ici.mp hr))
      have h₁ := (hu (t₀ + s) hts).scomp s hshift hmaps
      have h₂ := (hode (t₀ + s) hts).scomp s hshift hmaps
      simpa [W, Function.comp_def, avdClampedField, max_eq_right hts, hβeq (t₀ + s) hts, w] using
        (hasDerivAt_id s).hasDerivWithinAt.prodMk (h₁.prodMk h₂)
    let F := avdClampedField Φ α t₀ βExt
    let Z : ℝ → ℝ × H × H := fun s => if 0 ≤ s then W s else W 0 + s • F (W 0)
    have hZW : ∀ s ∈ Set.Ici (0 : ℝ), Z s = W s := fun s hs => if_pos hs
    have hZleft : ∀ s ∈ Set.Iic (0 : ℝ), Z s = W 0 + s • F (W 0) := by
      intro s hs
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hs) with h | rfl
      · exact if_neg h.not_ge
      · simp [Z]
    have hZ (s : ℝ) (hs : 0 ≤ s) : HasDerivAt Z (F (Z s)) s := by
      rw [hZW s hs]
      have hright := (hW s hs).congr_of_mem hZW hs
      rcases lt_or_eq_of_le hs with h | rfl
      · exact hright.hasDerivAt (Ici_mem_nhds h)
      · have hleft : HasDerivWithinAt Z (F (W 0)) (Set.Iic 0) 0 := by
          have hh := (((hasDerivAt_id (0 : ℝ)).smul_const (F (W 0))).const_add (W 0))
          exact (by simpa using hh : HasDerivAt (fun s : ℝ => W 0 + s • F (W 0))
            (F (W 0)) 0).hasDerivWithinAt.congr_of_mem hZleft (Set.mem_Iic.mpr le_rfl)
        apply (hleft.union hright).hasDerivAt
        rw [Set.Iic_union_Ici]
        exact Filter.univ_mem
    have hZmax : Alvarez2002.IsMaximalClassicalSolution F (0, x₀, v₀) ⊤ Z := by
      refine ⟨by simp, ⟨by simp, (hZW 0 (Set.mem_Ici.mpr le_rfl)).trans hW0,
        fun s hs => hZ s hs.1⟩, ?_⟩
      intro I Z hI hI0 hsol hsub heq s hs
      exact ⟨hs.2, WithTop.coe_lt_top _⟩
    have hZY := (hmax_unique ⊤ Z hZmax).2
    funext t
    rw [hueq]
    have hs : 0 ≤ (t : ℝ) - t₀ := sub_nonneg.mpr t.property
    have h := hZY ((t : ℝ) - t₀) hs (htop.symm ▸ WithTop.coe_lt_top _)
    rw [hZW _ hs] at h
    simpa [W, x, show t₀ + ((t : ℝ) - t₀) = t by ring] using
      congrArg (fun q : ℝ × H × H => q.2.1) h
  · apply isBounded_iff_forall_norm_le.2
    refine ⟨R, ?_⟩
    rintro _ ⟨t, ht⟩
    rw [← ht]
    exact (hbounds t (by rw [hglobal]; exact t.property)).1
  · refine ⟨E t₀ + 1, by linarith, t₀, ?_⟩
    intro t _ ht
    have htD : t ∈ D := hglobal ▸ ht
    have hp : 0 < t ^ 2 * β ⟨t, ht⟩ := mul_pos (sq_pos_of_pos (ht₀.trans_le ht)) (hβposderiv t ht).1
    rw [abs_of_nonneg (hnonneg _), le_div_iff₀ hp, hminValue, mul_comm]
    have h := (hEparts t htD).1.trans (hEanti hD0 htD ht)
    rw [hβeq t ht] at h
    linarith
