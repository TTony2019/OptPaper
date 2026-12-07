import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_5
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_3

open MeasureTheory

private theorem quadratic_damping_data {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hself : ∀ u w, inner ℝ (A u) w = inner ℝ u (A w))
    (hpos : ∀ u ≠ 0, 0 < inner ℝ (A u) u) :
    let φ := fun u => inner ℝ (A u) u / 2
    IsDampingPotential φ ∧ (∀ u, HasGradientAt φ (A u) u) ∧
      (∀ u, A u ∈ ERealFunction.subdifferential (fun y ↦ (φ y : EReal)) u) ∧
      ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ φ u := by
  let E := EuclideanSpace ℝ (Fin N)
  let φ : E → ℝ := fun u => inner ℝ (A u) u / 2
  have hcont : Continuous φ := (A.continuous.inner continuous_id).div_const 2
  have hnonneg (u : E) : 0 ≤ φ u := by
    by_cases hu : u = 0
    · simp [φ, hu]
    · exact div_nonneg (hpos u hu).le (by norm_num)
  have hgrad (u : E) : HasGradientAt φ (A u) u := by
    have hd := (A.hasFDerivAt.inner ℝ (hasFDerivAt_id u)).mul_const (2 : ℝ)⁻¹
    apply hasGradientAt_iff_hasFDerivAt.mpr
    convert hd using 1
    ext w
    simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
      hself w u, real_inner_comm w (A u)]
    ring
  have hrem (u w : E) : φ w = φ u + inner ℝ (A u) (w - u) + φ (w - u) := by
    simp only [φ, map_sub, inner_sub_left, inner_sub_right]
    rw [hself w u, real_inner_comm w (A u)]
    ring
  have hsupp (u w : E) : φ u + inner ℝ (A u) (w - u) ≤ φ w := by
    linarith [hrem u w, hnonneg (w - u)]
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, ?_⟩
    intro u _ w _ a b ha hb hab
    let z := a • u + b • w
    have hvec : a • (u - z) + b • (w - z) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
    have hi := congrArg (inner ℝ (A z)) hvec
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at hi
    change φ z ≤ a * φ u + b * φ w
    nlinarith [mul_le_mul_of_nonneg_left (hsupp z u) ha,
      mul_le_mul_of_nonneg_left (hsupp z w) hb, congrArg (fun t => t * φ z) hab]
  have hsub (u : E) : A u ∈ ERealFunction.subdifferential (fun y ↦ (φ y : EReal)) u := by
    rw [ERealFunction.mem_subdifferential_iff]
    intro w
    change (inner ℝ (w - u) (A u) : EReal) + (φ u : EReal) ≤ (φ w : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm (A u) (w - u), add_comm]
    exact hsupp u w
  have hunique (u w : E) (hw : w ∈ ERealFunction.subdifferential
      (fun y ↦ (φ y : EReal)) u) : w = A u := by
    rw [ERealFunction.mem_subdifferential_iff] at hw
    have hmin : IsLocalMin (fun y => φ y - inner ℝ w y) u := by
      apply (show IsMinOn (fun y => φ y - inner ℝ w y) Set.univ u from ?_).isLocalMin
        (by simp)
      intro y _
      have h := hw y
      change (inner ℝ (y - u) w : EReal) + (φ u : EReal) ≤ (φ y : EReal) at h
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm w (y - u), inner_sub_right] at h
      change φ u - inner ℝ w u ≤ φ y - inner ℝ w y
      linarith
    have hz := hmin.hasFDerivAt_eq_zero ((hgrad u).hasFDerivAt.sub (innerSL ℝ w).hasFDerivAt)
    have hinner (q : E) : inner ℝ (A u) q = inner ℝ w q := by
      have h := congrArg (fun L : E →L[ℝ] ℝ => L q) hz
      exact sub_eq_zero.mp h
    have hh : inner ℝ (w - A u) (w - A u) = 0 := by
      rw [inner_sub_left, hinner, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)
  refine ⟨⟨hcont, hconv, hnonneg, by simp [φ], ?_⟩, hgrad, hsub, ?_⟩
  · intro R _
    refine ⟨‖A‖ * R, fun u hu => ⟨A u, hsub u, fun w hw => ?_, ?_⟩⟩
    · rw [hunique u w hw]
    · exact (A.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  let S : Set E := Metric.sphere 0 1
  have hscale (u : E) (hu : u ≠ 0) : ‖u‖⁻¹ • u ∈ S := by
    simp [S, Metric.mem_sphere, dist_zero_right, norm_smul, abs_inv,
      abs_of_nonneg (norm_nonneg u), norm_ne_zero_iff.mpr hu]
  by_cases hS : S.Nonempty
  · obtain ⟨z, hz, hzmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS hcont.continuousOn
    have hz0 : z ≠ 0 := by
      intro heq
      simpa [S, heq] using hz
    refine ⟨φ z, div_pos (hpos z hz0) (by norm_num), ?_⟩
    intro u
    by_cases hu : u = 0
    · simp [φ, hu]
    have hmin := hzmin (hscale u hu)
    have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    change φ z ≤ φ (‖u‖⁻¹ • u) at hmin
    have heq : φ (‖u‖⁻¹ • u) = φ u / ‖u‖ ^ 2 := by
      simp only [φ, map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp
    rw [heq] at hmin
    exact (le_div_iff₀ (sq_pos_of_ne_zero hnorm)).mp hmin
  · refine ⟨1, zero_lt_one, ?_⟩
    intro u
    have hu : u = 0 := by
      by_contra hu
      exact hS ⟨_, hscale u hu⟩
    simp [φ, hu]

/-- A positive definite self-adjoint damping operator gives the quadratic case of the KL theorem. -/
theorem linear_restoring_force_kl_convergence {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (x v a : ℝ → EuclideanSpace ℝ (Fin N))
    (hC2 : ContDiff ℝ 2 f) (hinf : BddBelow (Set.range f))
    (hgrad_lip : ∀ C : Set (EuclideanSpace ℝ (Fin N)), Bornology.IsBounded C →
      ∃ K : NNReal, LipschitzOnWith K (gradient f) C)
    (hself : ∀ u w, inner ℝ (A u) w = inner ℝ u (A w))
    (hA : ∀ u ≠ 0, 0 < inner ℝ (A u) u)
    (hbounded : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)))
    (hv : ContinuousOn v (Set.Ici 0))
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t)
    (ha : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), HasDerivAt v (a t) t)
    (hlip : ∀ T : ℝ, 0 < T → ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T))
    (hacc : ∀ T : ℝ, 0 < T → MemLp a ⊤ (volume.restrict (Set.Ioo 0 T)))
    (hODE : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      a t + A (v t) + gradient f (x t) = 0) :
    ∃ lamMax > 0, ∀ lam : ℝ, 0 < lam → lam < lamMax →
      let E := fun q : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) =>
        ‖q.snd‖ ^ 2 / 2 + f q.fst + lam * inner ℝ (gradient f q.fst) q.snd
      HasKLProperty E (gradient E) →
      ∃ xLimit, Filter.Tendsto x Filter.atTop (nhds xLimit) ∧ gradient f xLimit = 0 ∧
        IntegrableOn (fun t ↦ ‖v t‖) (Set.Ici 0) ∧ Filter.Tendsto v Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t ↦ f (x t)) Filter.atTop (nhds (f xLimit)) := by
  obtain ⟨hφ, hgrad, hsub, c, hc, hgrowth⟩ := quadratic_damping_data A hself hA
  let φ := fun u => inner ℝ (A u) u / 2
  have hdφ : Differentiable ℝ φ := fun u => (hgrad u).differentiableAt
  let δ := ‖A‖ + 1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlocal (u : EuclideanSpace ℝ (Fin N)) (_ : ‖u‖ ≤ (1 : ℝ)) :
      c * ‖u‖ ^ 2 ≤ φ u ∧ ‖gradient φ u‖ ≤ δ * ‖u‖ := by
    refine ⟨hgrowth u, ?_⟩
    rw [(hgrad u).gradient]
    exact (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith)
      (norm_nonneg u))
  have hglobal (u : EuclideanSpace ℝ (Fin N)) : c * ‖u‖ ^ (2 : ℝ) ≤ φ u := by
    simpa only [Real.rpow_two] using hgrowth u
  have hinc : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∃ w ∈ ERealFunction.subdifferential (fun u ↦ (φ u : EReal)) (v t),
        a t + w + gradient f (x t) = 0 :=
    hODE.mono fun t ht => ⟨A (v t), hsub (v t), ht⟩
  obtain ⟨_, lamMax, _, hlamMax, hconv⟩ :=
    nonlinear_damping_kl_convergence f φ x v a c δ 1 c 2 hC2 hgrad_lip hinf hc hδ
      zero_lt_one hc (by norm_num) hφ hdφ hlocal hglobal hbounded
      ⟨hv, hx, ha, hlip, hacc, hinc⟩
  refine ⟨lamMax, hlamMax, ?_⟩
  intro lam hlam hsmall
  dsimp only
  intro hKL
  obtain ⟨xLimit, hlim, hcrit, hint, hv0, _⟩ := hconv lam hlam hsmall hKL
  exact ⟨xLimit, hlim, hcrit, hint, hv0, (hC2.continuous.tendsto xLimit).comp hlim⟩
