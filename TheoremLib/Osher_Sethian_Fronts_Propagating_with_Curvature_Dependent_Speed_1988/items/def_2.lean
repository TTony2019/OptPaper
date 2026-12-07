import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local arrival time and Cartesian curvature

Authorized restricted variant: arrival charts are local in the curve parameter
as well as time. The Cartesian space-time map is assumed globally C², and its
speed along the inherited left normal is strictly negative on the interior
parameter interval at nonnegative times. These extra assumptions exclude
stationary and inward flows; they are not assertions from the source text.
The incompatible auxiliary `PlanarCurveMotionEquations` predicate is not used.

The proofs use the local inverse-function theorem and the inherited geometric
curvature law. Whole-paper statement acceptance is an external pipeline gate.
-/

namespace OsherSethian1988

/-- The Cartesian expression
`(f_xx f_y² - 2 f_xy f_x f_y + f_yy f_x²) / (f_x² + f_y²)^(3/2)`.
Here `f_xy` means the `y` derivative of the `x` derivative. For a `C²`
arrival time it agrees with the other order of mixed differentiation.
This definition alone does not identify the expression with geometric curvature.
-/
noncomputable def arrivalTimeCurvature (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let fx := deriv (fun x => f (x, p.2)) p.1
  let fy := deriv (fun y => f (p.1, y)) p.2
  let fxx := deriv (fun x => deriv (fun u => f (u, p.2)) x) p.1
  let fxy := deriv (fun y => deriv (fun x => f (x, y)) p.1) p.2
  let fyy := deriv (fun y => deriv (fun v => f (p.1, v)) y) p.2
  (fxx * fy ^ 2 - 2 * fxy * fx * fy + fyy * fx ^ 2) /
    Real.rpow (fx ^ 2 + fy ^ 2) (3 / 2 : ℝ)

/-- Cartesian coordinates of the inherited Euclidean position map.
The product norm is used only for calculus, never for Euclidean lengths. -/
def movingCurveCartesian (c : PlanarMovingCurveSetting) (z : ℝ × ℝ) : ℝ × ℝ :=
  (c.X z.1 z.2 0, c.X z.1 z.2 1)

/-- A C² arrival time near the initial point with parameter `s₀`.
Only the inverse-time relation is part of this structure. -/
structure LocalArrivalTime (c : PlanarMovingCurveSetting) (s₀ : ℝ) where
  parameterRadius : ℝ
  parameterRadius_pos : 0 < parameterRadius
  parameter_mem :
    Set.Ioo (s₀ - parameterRadius) (s₀ + parameterRadius) ⊆ Set.Ioo 0 c.period
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  domain : Set (ℝ × ℝ)
  domain_open : IsOpen domain
  f : ℝ × ℝ → ℝ
  smooth : ContDiffOn ℝ 2 f domain
  swept_mem :
    ∀ s t, s ∈ Set.Ioo (s₀ - parameterRadius) (s₀ + parameterRadius) →
      t ∈ Set.Ico 0 timeRadius → movingCurveCartesian c (s, t) ∈ domain
  inverse_time :
    ∀ s t, s ∈ Set.Ioo (s₀ - parameterRadius) (s₀ + parameterRadius) →
      t ∈ Set.Ico 0 timeRadius → f (movingCurveCartesian c (s, t)) = t

/-- Prerequisite `chart-derivative`: coordinate derivatives and an explicit
invertible space-time derivative, including its inverse formula. -/
lemma arrival_chart_derivative (c : PlanarMovingCurveSetting)
    (smooth : ContDiff ℝ 2 (movingCurveCartesian c))
    (outward : ∀ s t, s ∈ Set.Ioo 0 c.period → 0 ≤ t →
      c.speed (c.curvature s t) < 0)
    (s t : ℝ) (hs : s ∈ Set.Ioo 0 c.period) (ht : 0 ≤ t) :
    let v : ℝ × ℝ := (c.tangent s t 0, c.tangent s t 1)
    let n : ℝ × ℝ := (c.normal s t 0, c.normal s t 1)
    let q := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
    let F := c.speed (c.curvature s t)
    HasDerivAt (fun r => movingCurveCartesian c (r, t)) v s ∧
    HasDerivAt (fun u => movingCurveCartesian c (s, u)) (F • n) t ∧
    0 < q ∧ n = q⁻¹ • (-v.2, v.1) ∧
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      HasFDerivAt (movingCurveCartesian c) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (s, t) ∧
      (∀ z : ℝ × ℝ, L z = z.1 • v + z.2 • (F • n)) ∧
      (∀ z : ℝ × ℝ, L.symm z =
        ((z.1 * v.1 + z.2 * v.2) / q ^ 2, (z.1 * n.1 + z.2 * n.2) / F)) := by
  dsimp only
  let v : ℝ × ℝ := (c.tangent s t 0, c.tangent s t 1)
  let n : ℝ × ℝ := (c.normal s t 0, c.normal s t 1)
  let q := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  let F := c.speed (c.curvature s t)
  let e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  have hsc : s ∈ Set.Icc 0 c.period := ⟨hs.1.le, hs.2.le⟩
  have hnq : ‖c.tangent s t‖ = q := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, q, v]
  have hq : 0 < q := hnq ▸ norm_pos_iff.mpr (c.regular s t hsc ht)
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hqs : q ^ 2 = v.1 ^ 2 + v.2 ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hn : n = q⁻¹ • (-v.2, v.1) := by
    apply Prod.ext <;>
      simp [n, v, c.normal_is_left_unit s t hsc ht, hnq]
  have hF : F ≠ 0 := ne_of_lt (outward s t hs ht)
  have hv : HasDerivAt (fun r => movingCurveCartesian c (r, t)) v s := by
    have h := e.hasFDerivAt.comp_hasDerivWithinAt s (c.tangent_derivative s t hsc ht)
    exact (show HasDerivWithinAt (fun r => movingCurveCartesian c (r, t)) v
      (Set.Icc 0 c.period) s from h).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  let D := fderiv ℝ (movingCurveCartesian c) (s, t)
  have hD : HasFDerivAt (movingCurveCartesian c) D (s, t) :=
    (smooth.differentiable (by norm_num) (s, t)).hasFDerivAt
  have hDs : D (1, 0) = v := by
    have hline : HasDerivAt (fun r => movingCurveCartesian c (r, t)) (D (1, 0)) s :=
      by convert hD.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)) using 1
    exact hline.unique hv
  have hw : HasDerivAt (fun u => movingCurveCartesian c (s, u)) (F • n) t := by
    have h := e.hasFDerivAt.comp_hasDerivWithinAt t (c.velocity_derivative s t hsc ht)
    have h' : HasDerivWithinAt (fun u => movingCurveCartesian c (s, u)) (F • n)
        (Set.Ici 0) t := by
      simpa [e, F, n, movingCurveCartesian, c.evolves_by_curvature_speed s t hsc ht] using h
    have hfull := hD.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have heq : D (0, 1) = F • n := by
      exact (hfull.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)).symm.trans
        (h'.derivWithin (uniqueDiffOn_Ici 0 t ht))
    exact heq ▸ hfull
  have hDt : D (0, 1) = F • n :=
    (hD.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique hw
  have hDz (z : ℝ × ℝ) : D z = z.1 • v + z.2 • (F • n) := by
    have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, hDs, hDt]
  let B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((q ^ 2)⁻¹ • (v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (F⁻¹ • (n.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      n.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hB (z : ℝ × ℝ) : B z =
      ((z.1 * v.1 + z.2 * v.2) / q ^ 2, (z.1 * n.1 + z.2 * n.2) / F) := by
    ext <;> simp [B, div_eq_mul_inv] <;> ring
  have hBD : Function.LeftInverse B D := by
    intro z
    rw [hB, hDz, hn]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> field_simp [hq0, hF]
    · linear_combination -z.1 * q * hqs
    · linear_combination -z.2 * F * hqs
  have hDB : Function.RightInverse B D := by
    intro z
    rw [hDz, hB, hn]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> field_simp [hq0, hF]
    · linear_combination -z.1 * hqs
    · linear_combination -z.2 * hqs
  let L := ContinuousLinearEquiv.equivOfInverse D B hBD hDB
  exact ⟨hv, hw, hq, hn, L, hD, hDz, hB⟩

private lemma arrival_linear_expansion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : (ℝ × ℝ) →L[ℝ] E) (u : ℝ × ℝ) :
    D u = u.1 • D (1, 0) + u.2 • D (0, 1) := by
  have hu : u = u.1 • (1, 0) + u.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hu]
  simp only [map_add, map_smul]

private lemma arrival_partial_x {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : DifferentiableAt ℝ f p) :
    deriv (fun x => f (x, p.2)) p.1 = fderiv ℝ f p (1, 0) := by
  have hd : HasDerivAt (fun x => f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
    convert h.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) using 1
  exact hd.deriv

private lemma arrival_partial_y {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : DifferentiableAt ℝ f p) :
    deriv (fun y => f (p.1, y)) p.2 = fderiv ℝ f p (0, 1) := by
  have hd : HasDerivAt (fun y => f (p.1, y)) (fderiv ℝ f p (0, 1)) p.2 := by
    convert h.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) using 1
  exact hd.deriv

private lemma arrival_bilinear_expansion
    (H : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (symmetric : ∀ u w, H u w = H w u) (u : ℝ × ℝ) :
    H u u = H (1, 0) (1, 0) * u.1 ^ 2 +
      2 * H (0, 1) (1, 0) * u.1 * u.2 + H (0, 1) (0, 1) * u.2 ^ 2 := by
  rw [arrival_linear_expansion H u]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [arrival_linear_expansion (H (1, 0)) u, arrival_linear_expansion (H (0, 1)) u,
    symmetric (1, 0) (0, 1)]
  simp only [smul_eq_mul]
  ring

/-- Prerequisite `cartesian-hessian-bridge`: coordinate partials represent
the first derivative and the symmetric quadratic Hessian. Use
`ContDiffAt.isSymmSndFDerivAt` and `IsSymmSndFDerivAt.eq` for symmetry. -/
lemma arrival_cartesian_hessian_bridge (f : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (smooth : ContDiffOn ℝ 2 f U) (p : ℝ × ℝ) (hp : p ∈ U) :
    let fx := deriv (fun x => f (x, p.2)) p.1
    let fy := deriv (fun y => f (p.1, y)) p.2
    let fxx := deriv (fun x => deriv (fun u => f (u, p.2)) x) p.1
    let fxy := deriv (fun y => deriv (fun x => f (x, y)) p.1) p.2
    let fyy := deriv (fun y => deriv (fun v => f (p.1, v)) y) p.2
    let H := fderiv ℝ (fderiv ℝ f) p
    (∀ u : ℝ × ℝ, fderiv ℝ f p u = fx * u.1 + fy * u.2) ∧
    H (1, 0) (1, 0) = fxx ∧ H (0, 1) (1, 0) = fxy ∧
    H (0, 1) (0, 1) = fyy ∧
    (∀ u : ℝ × ℝ, H u u = fxx * u.1 ^ 2 + 2 * fxy * u.1 * u.2 + fyy * u.2 ^ 2) := by
  dsimp only
  have hf : ContDiffAt ℝ 2 f p := smooth.contDiffAt (hU.mem_nhds hp)
  have hd : DifferentiableAt ℝ f p := hf.differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hex : ∀ᶠ x in nhds p.1,
      deriv (fun u => f (u, p.2)) x = fderiv ℝ f (x, p.2) (1, 0) := by
    have hc : ContinuousAt (fun x : ℝ => (x, p.2)) p.1 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc (hf.eventually (by norm_num))] with x hx
    change ContDiffAt ℝ 2 f (x, p.2) at hx
    exact arrival_partial_x (hx.differentiableAt (by norm_num))
  have hey : ∀ᶠ y in nhds p.2,
      deriv (fun u => f (u, y)) p.1 = fderiv ℝ f (p.1, y) (1, 0) := by
    have hc : ContinuousAt (fun y : ℝ => (p.1, y)) p.2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc (hf.eventually (by norm_num))] with y hy
    change ContDiffAt ℝ 2 f (p.1, y) at hy
    exact arrival_partial_x (hy.differentiableAt (by norm_num))
  have heyy : ∀ᶠ y in nhds p.2,
      deriv (fun u => f (p.1, u)) y = fderiv ℝ f (p.1, y) (0, 1) := by
    have hc : ContinuousAt (fun y : ℝ => (p.1, y)) p.2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc (hf.eventually (by norm_num))] with y hy
    change ContDiffAt ℝ 2 f (p.1, y) at hy
    exact arrival_partial_y (hy.differentiableAt (by norm_num))
  have hDx : HasDerivAt (fun x => fderiv ℝ f (x, p.2))
      (fderiv ℝ (fderiv ℝ f) p (1, 0)) p.1 := by
    convert hD.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) using 1
  have hDy : HasDerivAt (fun y => fderiv ℝ f (p.1, y))
      (fderiv ℝ (fderiv ℝ f) p (0, 1)) p.2 := by
    convert hD.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) using 1
  have hxx : fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0) =
      deriv (fun x => deriv (fun u => f (u, p.2)) x) p.1 := by
    rw [Filter.EventuallyEq.deriv_eq hex]
    simpa using (hDx.clm_apply (hasDerivAt_const p.1 (1, 0))).deriv.symm
  have hxy : fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) =
      deriv (fun y => deriv (fun x => f (x, y)) p.1) p.2 := by
    rw [Filter.EventuallyEq.deriv_eq hey]
    simpa using (hDy.clm_apply (hasDerivAt_const p.2 (1, 0))).deriv.symm
  have hyy : fderiv ℝ (fderiv ℝ f) p (0, 1) (0, 1) =
      deriv (fun y => deriv (fun v => f (p.1, v)) y) p.2 := by
    rw [Filter.EventuallyEq.deriv_eq heyy]
    simpa using (hDy.clm_apply (hasDerivAt_const p.2 (0, 1))).deriv.symm
  refine ⟨?_, hxx, hxy, hyy, ?_⟩
  · intro u
    rw [arrival_partial_x hd, arrival_partial_y hd, arrival_linear_expansion]
    simp only [smul_eq_mul]
    ring
  · intro u
    rw [arrival_bilinear_expansion _ (hf.isSymmSndFDerivAt (by norm_num)).eq u,
      hxx, hxy, hyy]

/-- Prerequisite `inverse-differentiation`: first and second chain-rule
identities. At time zero the inverse identity is differentiated one-sidedly. -/
lemma arrival_inverse_differentiation (c : PlanarMovingCurveSetting)
    (smooth : ContDiff ℝ 2 (movingCurveCartesian c))
    (outward : ∀ s t, s ∈ Set.Ioo 0 c.period → 0 ≤ t →
      c.speed (c.curvature s t) < 0)
    (s₀ : ℝ) (a : LocalArrivalTime c s₀) (s t : ℝ)
    (hs : s ∈ Set.Ioo (s₀ - a.parameterRadius) (s₀ + a.parameterRadius))
    (ht : t ∈ Set.Ico 0 a.timeRadius) :
    let p := movingCurveCartesian c (s, t)
    let v : ℝ × ℝ := (c.tangent s t 0, c.tangent s t 1)
    let n : ℝ × ℝ := (c.normal s t 0, c.normal s t 1)
    let F := c.speed (c.curvature s t)
    let acc := deriv (fun r => deriv (fun u => movingCurveCartesian c (u, t)) r) s
    fderiv ℝ a.f p v = 0 ∧ fderiv ℝ a.f p (F • n) = 1 ∧
    (fderiv ℝ a.f p (1, 0), fderiv ℝ a.f p (0, 1)) = F⁻¹ • n ∧
    fderiv ℝ (fderiv ℝ a.f) p v v + fderiv ℝ a.f p acc = 0 := by
  dsimp only
  let p := movingCurveCartesian c (s, t)
  let v : ℝ × ℝ := (c.tangent s t 0, c.tangent s t 1)
  let n : ℝ × ℝ := (c.normal s t 0, c.normal s t 1)
  let F := c.speed (c.curvature s t)
  let x := fun r => movingCurveCartesian c (r, t)
  let D := fderiv ℝ a.f p
  have hf : ContDiffAt ℝ 2 a.f p :=
    a.smooth.contDiffAt (a.domain_open.mem_nhds (a.swept_mem s t hs ht))
  have hd : HasFDerivAt a.f D p := (hf.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨hv, hw, hq, hn, L, hL, hLv, hLi⟩ :=
    arrival_chart_derivative c smooth outward s t (a.parameter_mem hs) ht.1
  have heq : (fun r => a.f (x r)) =ᶠ[nhds s] (fun _ => t) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact a.inverse_time r t hr ht
  have hfirst : D v = 0 := by
    have hc : HasDerivAt (fun r => a.f (x r)) (D v) s := hd.comp_hasDerivAt s hv
    exact hc.unique ((hasDerivAt_const s t).congr_of_eventuallyEq heq)
  have hsecond : D (F • n) = 1 := by
    have hc : HasDerivAt (fun u => a.f (movingCurveCartesian c (s, u))) (D (F • n)) t :=
      hd.comp_hasDerivAt t hw
    have hi : HasDerivWithinAt (fun u => a.f (movingCurveCartesian c (s, u))) 1
        (Set.Ico 0 a.timeRadius) t :=
      (hasDerivAt_id t).hasDerivWithinAt.congr
        (fun u hu => a.inverse_time s u hs hu) (a.inverse_time s t hs ht)
    have hu := uniqueDiffOn_Ico 0 a.timeRadius t ht
    exact (hc.hasDerivWithinAt.derivWithin hu).symm.trans (hi.derivWithin hu)
  have hDz (z : ℝ × ℝ) : D z = (L.symm z).2 := by
    calc
      D z = D (L (L.symm z)) := by rw [L.apply_symm_apply]
      _ = (L.symm z).2 := by
        rw [hLv]
        change D ((L.symm z).1 • v + (L.symm z).2 • (F • n)) = (L.symm z).2
        rw [map_add, map_smul, map_smul, hfirst, hsecond]
        simp
  have hgrad : (D (1, 0), D (0, 1)) = F⁻¹ • n := by
    rw [hDz, hDz, hLi, hLi]
    ext <;> simp [div_eq_mul_inv, mul_comm, F, n]
  have hx : ContDiff ℝ 2 x := smooth.comp (contDiff_id.prodMk contDiff_const)
  have hacc : HasDerivAt (deriv x) (deriv (deriv x) s) s :=
    (hx.differentiable_deriv_two s).hasDerivAt
  have hDf : HasDerivAt (fun r => fderiv ℝ a.f (x r))
      (fderiv ℝ (fderiv ℝ a.f) p v) s :=
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt s hv
  have hchain := hDf.clm_apply hacc
  have hzero : (fun r => fderiv ℝ a.f (x r) (deriv x r)) =ᶠ[nhds s] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2, heq.deriv] with r hr hdr
    have hfr : DifferentiableAt ℝ a.f (x r) :=
      (a.smooth.contDiffAt (a.domain_open.mem_nhds (a.swept_mem r t hr ht))).differentiableAt
        (by norm_num)
    have hcr := hfr.hasFDerivAt.comp_hasDerivAt r ((hx.differentiable (by norm_num) r).hasDerivAt)
    exact hcr.deriv.symm.trans (by simpa using hdr)
  have hfinal := hchain.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hzero)
  rw [show deriv x s = v from hv.deriv] at hfinal
  exact ⟨hfirst, hsecond, hgrad, hfinal⟩

/-- Prerequisite `normal-acceleration`: the inherited unit-tangent curvature
law identifies the normal component of the second spatial derivative. -/
lemma arrival_normal_acceleration (c : PlanarMovingCurveSetting)
    (smooth : ContDiff ℝ 2 (movingCurveCartesian c))
    (s t : ℝ) (hs : s ∈ Set.Ioo 0 c.period) (ht : 0 ≤ t) :
    let v : ℝ × ℝ := (c.tangent s t 0, c.tangent s t 1)
    let n : ℝ × ℝ := (c.normal s t 0, c.normal s t 1)
    let acc := deriv (fun r => deriv (fun u => movingCurveCartesian c (u, t)) r) s
    n.1 * acc.1 + n.2 * acc.2 = c.curvature s t * (v.1 ^ 2 + v.2 ^ 2) := by
  dsimp only
  let v : ℝ × ℝ := (c.tangent s t 0, c.tangent s t 1)
  let n : ℝ × ℝ := (c.normal s t 0, c.normal s t 1)
  let q := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  let x := fun r => movingCurveCartesian c (r, t)
  let acc := deriv (deriv x) s
  let Q := fun r => Real.sqrt ((deriv x r).1 ^ 2 + (deriv x r).2 ^ 2)
  let e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)
  have hsc : s ∈ Set.Icc 0 c.period := ⟨hs.1.le, hs.2.le⟩
  have hnorm (r : ℝ) : ‖c.tangent r t‖ =
      Real.sqrt ((c.tangent r t 0) ^ 2 + (c.tangent r t 1) ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hnq : ‖c.tangent s t‖ = q := hnorm s
  have hq : 0 < q := hnq ▸ norm_pos_iff.mpr (c.regular s t hsc ht)
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hqs : q ^ 2 = v.1 ^ 2 + v.2 ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hn : n = q⁻¹ • (-v.2, v.1) := by
    apply Prod.ext <;> simp [n, v, c.normal_is_left_unit s t hsc ht, hnq]
  have hx : ContDiff ℝ 2 x := smooth.comp (contDiff_id.prodMk contDiff_const)
  have htangent (r : ℝ) (hr : r ∈ Set.Ioo 0 c.period) :
      deriv x r = (c.tangent r t 0, c.tangent r t 1) := by
    have h := e.hasFDerivAt.comp_hasDerivWithinAt r
      (c.tangent_derivative r t ⟨hr.1.le, hr.2.le⟩ ht)
    exact (show HasDerivWithinAt x (c.tangent r t 0, c.tangent r t 1)
      (Set.Icc 0 c.period) r from h).hasDerivAt (Icc_mem_nhds hr.1 hr.2) |>.deriv
  have hv : deriv x s = v := htangent s hs
  have hQs : Q s = q := by simp only [Q, hv]; rfl
  have ha : HasDerivAt (deriv x) acc s := (hx.differentiable_deriv_two s).hasDerivAt
  have hQ : DifferentiableAt ℝ Q s := by
    apply ((ha.differentiableAt.fst.pow 2).add (ha.differentiableAt.snd.pow 2)).sqrt
    change (deriv x s).1 ^ 2 + (deriv x s).2 ^ 2 ≠ 0
    rw [hv, ← hqs]
    exact pow_ne_zero 2 hq0
  have hQi : DifferentiableAt ℝ (fun r => (Q r)⁻¹) s := hQ.inv (hQs ▸ hq0)
  have hprod := hQi.hasDerivAt.smul ha
  have hunit : HasDerivAt (fun r => (Q r)⁻¹ • deriv x r)
      ((c.curvature s t * q) • n) s := by
    have h := e.hasFDerivAt.comp_hasDerivWithinAt s (c.curvature_derivative s t hsc ht)
    have h' : HasDerivAt (fun r => ‖c.tangent r t‖⁻¹ •
        (c.tangent r t 0, c.tangent r t 1)) ((c.curvature s t * q) • n) s := by
      simpa [e, n, hnq] using h.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    apply h'.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    simp only [Q, htangent r hr, hnorm r]
  have heq := hprod.unique hunit
  rw [hv, hQs] at heq
  have horth : n.1 * v.1 + n.2 * v.2 = 0 := by rw [hn]; simp; ring
  have hnn : n.1 ^ 2 + n.2 ^ 2 = 1 := by
    rw [hn]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [hq0]
    linear_combination -hqs
  have hdot := congrArg (fun z : ℝ × ℝ => n.1 * z.1 + n.2 * z.2) heq
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdot
  have hnormal : q⁻¹ * (n.1 * acc.1 + n.2 * acc.2) = c.curvature s t * q := by
    calc
      _ = q⁻¹ * (n.1 * acc.1 + n.2 * acc.2) +
          deriv (fun r => (Q r)⁻¹) s * (n.1 * v.1 + n.2 * v.2) := by rw [horth]; ring
      _ = (c.curvature s t * q) * (n.1 ^ 2 + n.2 ^ 2) := by linear_combination hdot
      _ = c.curvature s t * q := by rw [hnn, mul_one]
  change n.1 * acc.1 + n.2 * acc.2 = c.curvature s t * (v.1 ^ 2 + v.2 ^ 2)
  calc
    _ = q * (q⁻¹ * (n.1 * acc.1 + n.2 * acc.2)) := by field_simp
    _ = q * (c.curvature s t * q) := by rw [hnormal]
    _ = c.curvature s t * (v.1 ^ 2 + v.2 ^ 2) := by rw [← hqs]; ring

/-- Prerequisite `cartesian-algebra`: a Euclidean length and negative speed
fix the real-power denominator and the curvature sign. -/
lemma arrival_cartesian_algebra (v : ℝ × ℝ) (hv : v ≠ 0) (F K : ℝ) (hF : F < 0)
    (H : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (symmetric : ∀ u w, H u w = H w u)
    (hH : H v v = -K * (v.1 ^ 2 + v.2 ^ 2) / F) :
    let q := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
    let g : ℝ × ℝ := (q * F)⁻¹ • (-v.2, v.1)
    (H (1, 0) (1, 0) * g.2 ^ 2 - 2 * H (0, 1) (1, 0) * g.1 * g.2 +
        H (0, 1) (0, 1) * g.1 ^ 2) /
      Real.rpow (g.1 ^ 2 + g.2 ^ 2) (3 / 2 : ℝ) = K := by
  dsimp only
  let q := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  let g : ℝ × ℝ := (q * F)⁻¹ • (-v.2, v.1)
  have hsq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    have hnon : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Prod.ext h.1 h.2)
    rcases hnon with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg v.1, sq_nonneg v.2]
  have hq : 0 < q := Real.sqrt_pos_of_pos hsq
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hqs : q ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt hsq.le
  have hF0 : F ≠ 0 := ne_of_lt hF
  have hg : g.1 ^ 2 + g.2 ^ 2 = (-F⁻¹) ^ 2 := by
    simp only [g, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp [hq0, hF0]
    linear_combination -hqs
  have hden : Real.rpow (g.1 ^ 2 + g.2 ^ 2) (3 / 2 : ℝ) = (-F⁻¹) ^ 3 := by
    have ha : 0 ≤ -F⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hF.le)
    rw [hg, ← Real.rpow_two]
    change ((-F⁻¹) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) = (-F⁻¹) ^ (3 : ℕ)
    rw [← Real.rpow_mul ha]
    norm_num
  have hnum : H (1, 0) (1, 0) * g.2 ^ 2 - 2 * H (0, 1) (1, 0) * g.1 * g.2 +
      H (0, 1) (0, 1) * g.1 ^ 2 = -K / F ^ 3 := by
    calc
      _ = ((q * F)⁻¹) ^ 2 * H v v := by
        rw [arrival_bilinear_expansion H symmetric v]
        simp only [g, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      _ = -K / F ^ 3 := by
        rw [hH, ← hqs]
        field_simp
  change (H (1, 0) (1, 0) * g.2 ^ 2 - 2 * H (0, 1) (1, 0) * g.1 * g.2 +
      H (0, 1) (0, 1) * g.1 ^ 2) / Real.rpow (g.1 ^ 2 + g.2 ^ 2) (3 / 2 : ℝ) = K
  rw [hnum, hden]
  field_simp

/-- Local inverse existence for the restricted variant. Reuse
`ContDiffAt.toOpenPartialHomeomorph`, its source-membership theorem, and
`ContDiffAt.to_localInverse`; do not introduce item-local aliases. -/
theorem localArrivalTime_exists (c : PlanarMovingCurveSetting)
    (smooth : ContDiff ℝ 2 (movingCurveCartesian c))
    (outward : ∀ s t, s ∈ Set.Ioo 0 c.period → 0 ≤ t →
      c.speed (c.curvature s t) < 0)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Ioo 0 c.period) :
    Nonempty (LocalArrivalTime c s₀) := by
  classical
  obtain ⟨_, _, _, _, L, hL, _, _⟩ :=
    arrival_chart_derivative c smooth outward s₀ 0 hs₀ le_rfl
  have hf : ContDiffAt ℝ 2 (movingCurveCartesian c) (s₀, 0) := smooth.contDiffAt
  let e := hf.toOpenPartialHomeomorph (movingCurveCartesian c) hL (by norm_num)
  have hsource : (s₀, 0) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hL (by norm_num)
  have hi : ContDiffAt ℝ 2 (e.symm : (ℝ × ℝ) → ℝ × ℝ)
      (movingCurveCartesian c (s₀, 0)) := hf.to_localInverse hL (by norm_num)
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp (hi.eventually (by norm_num))
  let W := e.source ∩ (movingCurveCartesian c) ⁻¹' U
  have hW : IsOpen W := e.open_source.inter (hUopen.preimage smooth.continuous)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds ⟨hsource, hpU⟩)
  let r := min (δ / 2) (min s₀ (c.period - s₀) / 2)
  have hr : 0 < r := lt_min (by positivity)
    (div_pos (lt_min hs₀.1 (sub_pos.mpr hs₀.2)) (by norm_num))
  have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrs : r ≤ s₀ / 2 := le_trans (min_le_right _ _) (by gcongr; exact min_le_left _ _)
  have hrS : r ≤ (c.period - s₀) / 2 :=
    le_trans (min_le_right _ _) (by gcongr; exact min_le_right _ _)
  have hparameter : Set.Ioo (s₀ - r) (s₀ + r) ⊆ Set.Ioo 0 c.period := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2, hs₀.1, hs₀.2]
  have hrect (s t : ℝ) (hs : s ∈ Set.Ioo (s₀ - r) (s₀ + r))
      (ht : t ∈ Set.Ico 0 (δ / 2)) : (s, t) ∈ W := by
    apply hball
    change dist (s, t) (s₀, 0) < δ
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor
    · exact abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · simpa only [sub_zero, abs_of_nonneg ht.1] using (show t < δ by linarith [ht.2])
  refine ⟨{
    parameterRadius := r
    parameterRadius_pos := hr
    parameter_mem := hparameter
    timeRadius := δ / 2
    timeRadius_pos := by positivity
    domain := U
    domain_open := hUopen
    f := fun p => (e.symm p).2
    smooth := ?_
    swept_mem := fun s t hs ht => (hrect s t hs ht).2
    inverse_time := ?_ }⟩
  · intro p hp
    have hlocal : ContDiffAt ℝ 2 (e.symm : (ℝ × ℝ) → ℝ × ℝ) p := hUsub hp
    exact (contDiff_snd.contDiffAt.comp p hlocal).contDiffWithinAt
  · intro s t hs ht
    exact congrArg Prod.snd (e.left_inv (hrect s t hs ht).1)

/-- Curvature identification for every local arrival in the restricted
variant, with negative speed relative to the inherited left unit normal. -/
theorem curvature_eq_arrivalTimeCurvature (c : PlanarMovingCurveSetting)
    (smooth : ContDiff ℝ 2 (movingCurveCartesian c))
    (outward : ∀ s t, s ∈ Set.Ioo 0 c.period → 0 ≤ t →
      c.speed (c.curvature s t) < 0)
    (s₀ : ℝ) (a : LocalArrivalTime c s₀) (s t : ℝ)
    (hs : s ∈ Set.Ioo (s₀ - a.parameterRadius) (s₀ + a.parameterRadius))
    (ht : t ∈ Set.Ico 0 a.timeRadius) :
    c.curvature s t = arrivalTimeCurvature a.f (movingCurveCartesian c (s, t)) := by
  let p := movingCurveCartesian c (s, t)
  let v : ℝ × ℝ := (c.tangent s t 0, c.tangent s t 1)
  let n : ℝ × ℝ := (c.normal s t 0, c.normal s t 1)
  let q := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)
  let F := c.speed (c.curvature s t)
  let D := fderiv ℝ a.f p
  let H := fderiv ℝ (fderiv ℝ a.f) p
  let acc := deriv (fun r => deriv (fun u => movingCurveCartesian c (u, t)) r) s
  have hp : p ∈ a.domain := a.swept_mem s t hs ht
  have hf : ContDiffAt ℝ 2 a.f p := a.smooth.contDiffAt (a.domain_open.mem_nhds hp)
  have hd : DifferentiableAt ℝ a.f p := hf.differentiableAt (by norm_num)
  obtain ⟨_, _, hq, hn, _⟩ :=
    arrival_chart_derivative c smooth outward s t (a.parameter_mem hs) ht.1
  change 0 < q at hq
  change n = q⁻¹ • (-v.2, v.1) at hn
  obtain ⟨_, _, hgrad, hchain⟩ := arrival_inverse_differentiation c smooth outward s₀ a s t hs ht
  change (D (1, 0), D (0, 1)) = F⁻¹ • n at hgrad
  change H v v + D acc = 0 at hchain
  have hnormal := arrival_normal_acceleration c smooth s t (a.parameter_mem hs) ht.1
  change n.1 * acc.1 + n.2 * acc.2 = c.curvature s t * (v.1 ^ 2 + v.2 ^ 2) at hnormal
  have hDacc : D acc = (n.1 * acc.1 + n.2 * acc.2) / F := by
    have hg1 := congrArg Prod.fst hgrad
    have hg2 := congrArg Prod.snd hgrad
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hg1 hg2
    rw [arrival_linear_expansion D acc, hg1, hg2]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  have hH : H v v = -c.curvature s t * (v.1 ^ 2 + v.2 ^ 2) / F := by
    rw [hDacc, hnormal] at hchain
    calc
      _ = -(c.curvature s t * (v.1 ^ 2 + v.2 ^ 2) / F) := by linarith
      _ = _ := by ring
  have hv : v ≠ 0 := by
    intro h
    have : q = 0 := by simp [q, h]
    linarith
  have hcalc := arrival_cartesian_algebra v hv F (c.curvature s t)
    (outward s t (a.parameter_mem hs) ht.1) H
    (hf.isSymmSndFDerivAt (by norm_num)).eq hH
  have hpartials :
      (deriv (fun x => a.f (x, p.2)) p.1, deriv (fun y => a.f (p.1, y)) p.2) =
        (q * F)⁻¹ • (-v.2, v.1) := by
    rw [arrival_partial_x hd, arrival_partial_y hd]
    change (D (1, 0), D (0, 1)) = _
    rw [hgrad, hn]
    ext <;> simp [mul_inv_rev, mul_comm, mul_left_comm]
  obtain ⟨_, hxx, hxy, hyy, _⟩ :=
    arrival_cartesian_hessian_bridge a.f a.domain a.domain_open a.smooth p hp
  change (H (1, 0) (1, 0) * ((q * F)⁻¹ • (-v.2, v.1)).2 ^ 2 -
      2 * H (0, 1) (1, 0) * ((q * F)⁻¹ • (-v.2, v.1)).1 * ((q * F)⁻¹ • (-v.2, v.1)).2 +
      H (0, 1) (0, 1) * ((q * F)⁻¹ • (-v.2, v.1)).1 ^ 2) /
      Real.rpow (((q * F)⁻¹ • (-v.2, v.1)).1 ^ 2 + ((q * F)⁻¹ • (-v.2, v.1)).2 ^ 2)
        (3 / 2 : ℝ) = c.curvature s t at hcalc
  rw [← hpartials] at hcalc
  rw [hxx, hxy, hyy] at hcalc
  exact hcalc.symm

end OsherSethian1988
