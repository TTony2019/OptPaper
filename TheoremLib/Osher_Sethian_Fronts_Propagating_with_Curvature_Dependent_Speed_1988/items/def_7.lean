import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_5
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_6
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.ext_def_1

/-!
# Surface and higher-dimensional formulations

Authorized restricted variant, with proposed corrections recorded in the
round's statement-revision draft. Coordinates are ordered `x,y,z`; graphs
use time first. Curvature is the trace or determinant of `S = +DN` on the
tangent plane, with no averaging of the trace. The motion is jointly C²,
the normal is spatially C¹, and normal speed is strictly positive. Arrival
charts are local in parameters; upward-oriented points admit local graphs.

The helper statements below expose chart existence, differentiation, geometric
curvature identification, and the graph law as proof obligations. None is
assumed as part of the motion data. The printed Gaussian and initial-data
expressions remain historical definitions only. The operative Gaussian formula
uses `gᵀ adj(H) g / |g|⁴`, and initial data use signed distance. The
higher-dimensional equation is restricted to unaveraged mean curvature for
normal `-gradient phi / |gradient phi|`. No global solution existence or
entropy-selection theorem is asserted.
-/

noncomputable section

open scoped Topology

namespace OsherSethian1988

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- Corrected geometric choices, using `S = +DN`, without averaging the trace. -/
inductive SurfaceCurvatureChoice where
  | gaussian
  | mean

/-- Curvature of the tangent endomorphism in parameter coordinates. -/
def SurfaceCurvatureChoice.geometric (choice : SurfaceCurvatureChoice)
    (S : E₂ →L[ℝ] E₂) : ℝ :=
  match choice with
  | .gaussian => LinearMap.det S.toLinearMap
  | .mean => LinearMap.trace ℝ E₂ S.toLinearMap

/-- A classical regular patch, with geometric curvature `S = +DN` and
strictly positive normal speed. Joint smoothness extends across time zero.
These are additional hypotheses of the authorized restricted variant. -/
structure SurfaceNormalMotion
    (F : ℝ → ℝ)
    (initial : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) where
  parameterDomain : Set (EuclideanSpace ℝ (Fin 2))
  parameterDomain_open : IsOpen parameterDomain
  parameterDomain_nonempty : parameterDomain.Nonempty
  position : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3)
  normal : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3)
  curvature : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ
  curvatureChoice : SurfaceCurvatureChoice
  shapeOperator : E₂ → ℝ → E₂ →L[ℝ] E₂
  joint_smooth : ∀ s ∈ parameterDomain, ∀ t, 0 ≤ t →
    ContDiffAt ℝ 2 (fun z : E₂ × ℝ => position z.1 z.2) (s, t)
  normal_smooth : ∀ t, 0 ≤ t →
    ContDiffOn ℝ 1 (fun s => normal s t) parameterDomain
  spatial_smooth : ∀ t, 0 ≤ t →
    ContDiffOn ℝ 2 (fun s => position s t) parameterDomain
  regular : ∀ s ∈ parameterDomain, ∀ t, 0 ≤ t →
    Function.Injective (fderiv ℝ (fun q => position q t) s)
  normal_unit : ∀ s ∈ parameterDomain, ∀ t, 0 ≤ t → ‖normal s t‖ = 1
  normal_orthogonal : ∀ s ∈ parameterDomain, ∀ t, 0 ≤ t →
    ∀ v : EuclideanSpace ℝ (Fin 2),
      inner ℝ (normal s t) (fderiv ℝ (fun q => position q t) s v) = 0
  shape_operator : ∀ s ∈ parameterDomain, ∀ t, 0 ≤ t →
    fderiv ℝ (fun q => normal q t) s =
      (fderiv ℝ (fun q => position q t) s).comp (shapeOperator s t)
  curvature_geometric : ∀ s ∈ parameterDomain, ∀ t, 0 ≤ t →
    curvature s t = curvatureChoice.geometric (shapeOperator s t)
  speed_positive : ∀ s ∈ parameterDomain, ∀ t, 0 ≤ t → 0 < F (curvature s t)
  motion : ∀ s ∈ parameterDomain, ∀ t, 0 ≤ t →
    HasDerivWithinAt (position s) (F (curvature s t) • normal s t) (Set.Ici 0) t
  initial_position : ∀ s ∈ parameterDomain, position s 0 = initial s

/-- A chosen local inverse-time representation `f(position(s,t)) = t`. -/
structure SurfaceArrivalTime {F : ℝ → ℝ}
    {initial : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (surface : SurfaceNormalMotion F initial) where
  parameterDomain : Set E₂
  parameterDomain_open : IsOpen parameterDomain
  parameterDomain_nonempty : parameterDomain.Nonempty
  parameterDomain_subset : parameterDomain ⊆ surface.parameterDomain
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  domain : Set (EuclideanSpace ℝ (Fin 3))
  domain_open : IsOpen domain
  f : EuclideanSpace ℝ (Fin 3) → ℝ
  smooth : ContDiffOn ℝ 2 f domain
  swept_mem : ∀ s ∈ parameterDomain, ∀ t ∈ Set.Ico 0 timeRadius,
    surface.position s t ∈ domain
  inverse_time : ∀ s ∈ parameterDomain, ∀ t ∈ Set.Ico 0 timeRadius,
    f (surface.position s t) = t

/-- The literal determinant expression printed for Gaussian curvature.
`gradient (fun q => gradient f q j) p i` is `f_ji`; columns are `z,y,x`.
Its geometric identification is the source issue documented above. -/
def printedSurfaceGaussianCurvature
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let h : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => gradient (fun q => gradient f q j) p i
  Real.rpow ((gradient f p 0) ^ 2 + (gradient f p 1) ^ 2 +
      (gradient f p 2) ^ 2) (-3 / 2 : ℝ) *
    Matrix.det !![h 0 2, h 0 1, h 0 0;
                 h 1 2, h 1 1, h 1 0;
                 h 2 2, h 2 1, h 2 0]

/-- The printed implicit mean-curvature expression, with the normalization
in the paper (no factor `1/2`). Classical use requires `C²` and nonzero gradient. -/
def surfaceMeanCurvatureExpression
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let fx := gradient f p 0
  let fy := gradient f p 1
  let fz := gradient f p 2
  let h : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => gradient (fun q => gradient f q j) p i
  (h 0 0 * (fy ^ 2 + fz ^ 2) + h 1 1 * (fx ^ 2 + fz ^ 2) +
    h 2 2 * (fx ^ 2 + fy ^ 2) - 2 * h 1 0 * fx * fy -
    2 * h 2 0 * fx * fz - 2 * h 2 1 * fy * fz) /
      Real.rpow (fx ^ 2 + fy ^ 2 + fz ^ 2) (3 / 2 : ℝ)

/-- Corrected implicit Gaussian curvature `gᵀ adj(H) g / |g|⁴`.
The historical reversed-column determinant above is not used as curvature. -/
def surfaceGaussianCurvatureExpression (f : E₃ → ℝ) (p : E₃) : ℝ :=
  let g := gradient f p
  let H : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => gradient (fun q => gradient f q j) p i
  (∑ i : Fin 3, ∑ j : Fin 3, g i * Matrix.adjugate H i j * g j) / ‖g‖ ^ 4

/-- Unaveraged mean curvature for normal `gradient f / |gradient f|`.
It is used classically only at C² regular level points. -/
def implicitMeanCurvature {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let g := gradient f p
  let H := fderiv ℝ (gradient f) p
  (‖g‖ ^ 2 * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) H.toLinearMap -
    inner ℝ g (H g)) / ‖g‖ ^ 3

def SurfaceCurvatureChoice.expression (choice : SurfaceCurvatureChoice)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match choice with
  | .gaussian => surfaceGaussianCurvatureExpression f p
  | .mean => surfaceMeanCurvatureExpression f p

/-- The displayed surface arrival-time equation `F(K)^2 |gradient f|^2 = 1`,
with regularity witnesses for its classical interpretation. -/
structure SurfaceArrivalEquationAt (F : ℝ → ℝ) (choice : SurfaceCurvatureChoice)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiffAt ℝ 2 f p
  regular : gradient f p ≠ 0
  equation : (F (choice.expression f p)) ^ 2 *
    ((gradient f p 0) ^ 2 + (gradient f p 1) ^ 2 + (gradient f p 2) ^ 2) = 1

/-- The arrival equation system on the represented patch, linked to the
motion's geometric curvature by the selected corrected Cartesian formula. -/
structure SurfaceArrivalFormulation {F : ℝ → ℝ}
    {initial : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {surface : SurfaceNormalMotion F initial} (a : SurfaceArrivalTime surface)
    (choice : SurfaceCurvatureChoice) : Prop where
  curvature_eq : ∀ s ∈ a.parameterDomain, ∀ t ∈ Set.Ico 0 a.timeRadius,
    surface.curvature s t = choice.expression a.f (surface.position s t)
  arrival_equation : ∀ s ∈ a.parameterDomain, ∀ t ∈ Set.Ico 0 a.timeRadius,
    SurfaceArrivalEquationAt F choice a.f (surface.position s t)

/-- A chosen graph section `z = graph(t,x,y)` of a surface arrival-time level. -/
structure SurfaceArrivalGraph {F : ℝ → ℝ}
    {initial : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {surface : SurfaceNormalMotion F initial} (a : SurfaceArrivalTime surface) where
  domain : Set (EuclideanSpace ℝ (Fin 2) × ℝ)
  domain_open : IsOpen domain
  domain_nonempty : domain.Nonempty
  graph : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ
  smooth : ContDiffOn ℝ 2 (fun p => graph p.2 p.1) domain
  time_range : ∀ p ∈ domain, p.2 < a.timeRadius
  in_arrival_domain : ∀ p ∈ domain,
    !₂[p.1 0, p.1 1, graph p.2 p.1] ∈ a.domain
  on_surface : ∀ p ∈ domain, 0 ≤ p.2 → ∃ s ∈ a.parameterDomain,
    surface.position s p.2 = !₂[p.1 0, p.1 1, graph p.2 p.1]
  arrival_identity : ∀ p ∈ domain,
    a.f !₂[p.1 0, p.1 1, graph p.2 p.1] = p.2
  vertical_positive : ∀ p ∈ domain,
    0 < gradient a.f !₂[p.1 0, p.1 1, graph p.2 p.1] 2

/-- Scalar equation (2.12) at a classical graph point. The public patch
predicate below supplies its geometric curvature linkage. -/
structure SurfaceGraphEquationAt (F : ℝ → ℝ)
    (graph : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t K : ℝ) : Prop where
  spatial_smooth : ContDiffAt ℝ 2 (graph t) p
  time_differentiable : DifferentiableAt ℝ (fun tau => graph tau p) t
  equation : deriv (fun tau => graph tau p) t - F K *
    Real.sqrt (1 + (gradient (graph t) p 0) ^ 2 + (gradient (graph t) p 1) ^ 2) = 0

/-- Equation (2.12) on a chosen graph patch, using the curvature of the
represented moving surface at each point rather than an unrelated scalar. -/
def SurfaceGraphEquationOn {F : ℝ → ℝ}
    {initial : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {surface : SurfaceNormalMotion F initial} {a : SurfaceArrivalTime surface}
    (g : SurfaceArrivalGraph a) (choice : SurfaceCurvatureChoice) : Prop :=
  SurfaceArrivalFormulation a choice ∧
    ∀ p ∈ g.domain, 0 ≤ p.2 →
      SurfaceGraphEquationAt F g.graph p.1 p.2
        (choice.expression a.f !₂[p.1 0, p.1 1, g.graph p.2 p.1])

/-- A fixed space-time level containing a chosen surface's arrival-time graph. -/
def IsSurfaceArrivalTimeLevel {F : ℝ → ℝ}
    {initial : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {surface : SurfaceNormalMotion F initial} (a : SurfaceArrivalTime surface)
    (phi : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ p ∈ a.domain, phi p (a.f p) = C

/-- Revised classical equation (2.13) in ambient dimension `n ≥ 2`, using
unaveraged mean curvature for normal `-gradient phi / |gradient phi|`.
Singular, weak, and entropy solutions are outside this restricted variant. -/
structure HigherDimensionalLevelSetEquationAt {n : ℕ} (F : ℝ → ℝ)
    (phi : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (t : ℝ) : Prop where
  ambient_dimension : 2 ≤ n
  spatial_smooth : ContDiffAt ℝ 2 (fun q => phi q t) p
  spatial_regular : gradient (fun q => phi q t) p ≠ 0
  time_differentiable : DifferentiableAt ℝ (phi p) t
  equation : deriv (phi p) t - F (-implicitMeanCurvature (fun q => phi q t) p) *
    ‖gradient (fun q => phi q t) p‖ = 0

/-- The literal initial-data expression following (2.13), reusing the
dependency's Euclidean distance and positive part. -/
def printedHigherDimensionalInitialValue {n : ℕ}
    (region : Set (EuclideanSpace ℝ (Fin n))) (hne : region.Nonempty)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  positivePart (1 - distanceToSet p region hne) + distanceToSet p region hne

/-- Corrected signed-distance datum, positive relative to level one inside. -/
def higherDimensionalInitialValue {n : ℕ}
    (region : Set (EuclideanSpace ℝ (Fin n))) (hne : region.Nonempty)
    (hcne : regionᶜ.Nonempty) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + distanceToSet p regionᶜ hcne - distanceToSet p region hne

/-- Corrected initial condition for a nonempty proper open region. -/
def HasHigherDimensionalInitialData {n : ℕ}
    (region : Set (EuclideanSpace ℝ (Fin n))) (hne : region.Nonempty)
    (hcne : regionᶜ.Nonempty)
    (phi : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  IsOpen region ∧ ∀ p, phi p 0 = higherDimensionalInitialValue region hne hcne p

/-- The distinguished evolving front is the level `phi = 1`. -/
def higherDimensionalFront {n : ℕ}
    (phi : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {p | phi p t = 1}

/-! ## Item-local proof obligations

The chart identities, eikonal law, and geometric identifications below are
conclusions, not additional assumptions of `SurfaceNormalMotion`. Remaining
proof obligations are retained explicitly and recorded in the round feedback.
-/

/-- Prerequisite `swept-invertibility`. -/
lemma surfaceSwept_linearEquiv (A : E₂ →L[ℝ] E₃) (N : E₃) (c : ℝ)
    (hA : Function.Injective A) (hN : ‖N‖ = 1)
    (horth : ∀ v, inner ℝ N (A v) = 0) (hc : c ≠ 0) :
    ∃ L : (E₂ × ℝ) ≃L[ℝ] E₃, ∀ z, L z = A z.1 + (z.2 * c) • N := by
  let L : (E₂ × ℝ) →L[ℝ] E₃ :=
    A.comp (ContinuousLinearMap.fst ℝ E₂ ℝ) +
      (ContinuousLinearMap.snd ℝ E₂ ℝ).smulRight (c • N)
  have hL : ∀ z : E₂ × ℝ, L z = A z.1 + (z.2 * c) • N := by
    intro z
    simp [L, smul_smul]
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change L z = 0 at hz
    have hi := congrArg (fun w => inner ℝ N w) hz
    change inner ℝ N (L z) = inner ℝ N 0 at hi
    rw [hL] at hi
    have hz2 : z.2 = 0 := by
      simpa [inner_add_right, horth, inner_smul_right,
        real_inner_self_eq_norm_sq, hN, hc] using hi
    have hz1 : z.1 = 0 := hA (by simpa [hL, hz2] using hz)
    exact Prod.ext hz1 hz2
  have hdim : Module.finrank ℝ (E₂ × ℝ) = Module.finrank ℝ E₃ := by
    simp [Module.finrank_prod]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), hL⟩

private lemma surfaceSwept_derivative {F : ℝ → ℝ} {initial : E₂ → E₃}
    (surface : SurfaceNormalMotion F initial) (s : E₂)
    (hs : s ∈ surface.parameterDomain) (t : ℝ) (ht : 0 ≤ t) :
    ∃ L : (E₂ × ℝ) ≃L[ℝ] E₃,
      HasFDerivAt (fun z : E₂ × ℝ => surface.position z.1 z.2)
        (L : (E₂ × ℝ) →L[ℝ] E₃) (s, t) := by
  let P : E₂ × ℝ → E₃ := fun z => surface.position z.1 z.2
  let D := fderiv ℝ P (s, t)
  have hd : HasFDerivAt P D (s, t) :=
    ((surface.joint_smooth s hs t ht).differentiableAt (by norm_num)).hasFDerivAt
  have hx := ((surface.spatial_smooth t ht s hs).contDiffAt
    (surface.parameterDomain_open.mem_nhds hs)).differentiableAt (by norm_num)
  have hv : ∀ v : E₂, D (v, 0) = fderiv ℝ (fun q => surface.position q t) s v := by
    intro v
    have hpre : HasFDerivAt (fun q : E₂ => (q, t))
        ((ContinuousLinearMap.id ℝ E₂).prod 0) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
    have hh := hd.comp s hpre
    change HasFDerivAt (fun q => surface.position q t) _ s at hh
    have hh := hh.unique hx.hasFDerivAt
    exact congrArg (fun M : E₂ →L[ℝ] E₃ => M v) hh
  have htfull := hd.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have htval : D (0, 1) = F (surface.curvature s t) • surface.normal s t := by
    exact UniqueDiffWithinAt.eq_deriv (Set.Ici 0) ((uniqueDiffOn_Ici 0) t ht)
      htfull.hasDerivWithinAt (surface.motion s hs t ht)
  obtain ⟨L, hL⟩ := surfaceSwept_linearEquiv
    (fderiv ℝ (fun q => surface.position q t) s) (surface.normal s t)
    (F (surface.curvature s t)) (surface.regular s hs t ht)
    (surface.normal_unit s hs t ht) (surface.normal_orthogonal s hs t ht)
    (ne_of_gt (surface.speed_positive s hs t ht))
  refine ⟨L, ?_⟩
  have he : (L : (E₂ × ℝ) →L[ℝ] E₃) = D := by
    apply ContinuousLinearMap.ext
    intro z
    change L z = D z
    rw [hL]
    have hz : z = (z.1, 0) + z.2 • (0, 1) := by ext <;> simp
    conv_rhs => rw [hz, map_add, map_smul, hv, htval]
    simp [smul_smul]
  rw [he]
  exact hd

/-- Prerequisite `local-arrival-and-differentiation`: existence near a base
parameter, with no demand that one inverse cover the entire initial patch. -/
lemma surfaceArrivalTime_exists {F : ℝ → ℝ} {initial : E₂ → E₃}
    (surface : SurfaceNormalMotion F initial) (s₀ : E₂)
    (hs₀ : s₀ ∈ surface.parameterDomain) :
    ∃ a : SurfaceArrivalTime surface, s₀ ∈ a.parameterDomain := by
  classical
  let P : E₂ × ℝ → E₃ := fun z => surface.position z.1 z.2
  obtain ⟨L, hL⟩ := surfaceSwept_derivative surface s₀ hs₀ 0 le_rfl
  have hf : ContDiffAt ℝ 2 P (s₀, 0) := surface.joint_smooth s₀ hs₀ 0 le_rfl
  let e := hf.toOpenPartialHomeomorph P hL (by norm_num)
  have hsource : (s₀, 0) ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hL (by norm_num)
  have hi : ContDiffAt ℝ 2 (e.symm : E₃ → E₂ × ℝ) (P (s₀, 0)) :=
    hf.to_localInverse hL (by norm_num)
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp (hi.eventually (by norm_num))
  have hW : e.source ∩ P ⁻¹' U ∈ 𝓝 (s₀, 0) :=
    Filter.inter_mem (e.open_source.mem_nhds hsource)
      (hf.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hpU))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hW
  let B := Metric.ball s₀ (δ / 2) ∩ surface.parameterDomain
  have hsB : s₀ ∈ B := ⟨Metric.mem_ball_self (by positivity), hs₀⟩
  have hrect : ∀ s ∈ B, ∀ t ∈ Set.Ico 0 (δ / 2), (s, t) ∈ e.source ∩ P ⁻¹' U := by
    intro s hs t ht
    apply hball
    change dist (s, t) (s₀, 0) < δ
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ⟨lt_trans hs.1 (by linarith), lt_trans ht.2 (by linarith)⟩
  let a : SurfaceArrivalTime surface :=
    { parameterDomain := B
      parameterDomain_open := Metric.isOpen_ball.inter surface.parameterDomain_open
      parameterDomain_nonempty := ⟨s₀, hsB⟩
      parameterDomain_subset := Set.inter_subset_right
      timeRadius := δ / 2
      timeRadius_pos := by positivity
      domain := U
      domain_open := hUopen
      f := fun p => (e.symm p).2
      smooth := by
        intro p hp
        have hlocal : ContDiffAt ℝ 2 (e.symm : E₃ → E₂ × ℝ) p := hUsub hp
        exact (contDiff_snd.contDiffAt.comp p hlocal).contDiffWithinAt
      swept_mem := fun s hs t ht => (hrect s hs t ht).2
      inverse_time := fun s hs t ht => congrArg Prod.snd (e.left_inv (hrect s hs t ht).1) }
  exact ⟨a, hsB⟩

/-- Differentiate the inverse-time identity, including at time zero using
the jointly smooth extension and uniqueness of right derivatives. -/
lemma surfaceArrival_gradient {F : ℝ → ℝ} {initial : E₂ → E₃}
    {surface : SurfaceNormalMotion F initial} (a : SurfaceArrivalTime surface)
    (s : E₂) (hs : s ∈ a.parameterDomain) (t : ℝ) (ht : t ∈ Set.Ico 0 a.timeRadius) :
    gradient a.f (surface.position s t) =
      (F (surface.curvature s t))⁻¹ • surface.normal s t := by
  have hs' := a.parameterDomain_subset hs
  have hf := ((a.smooth _ (a.swept_mem s hs t ht)).contDiffAt
    (a.domain_open.mem_nhds (a.swept_mem s hs t ht))).differentiableAt (by norm_num)
  have hX := ((surface.spatial_smooth t ht.1 s hs').contDiffAt
    (surface.parameterDomain_open.mem_nhds hs')).differentiableAt (by norm_num)
  have heq : (fun q => a.f (surface.position q t)) =ᶠ[𝓝 s] (fun _ => t) := by
    filter_upwards [a.parameterDomain_open.mem_nhds hs] with q hq
    exact a.inverse_time q hq t ht
  have hz := (hf.hasFDerivAt.comp s hX.hasFDerivAt).unique
    ((hasFDerivAt_const t s).congr_of_eventuallyEq heq)
  have hzero : ∀ v, inner ℝ (gradient a.f (surface.position s t))
      (fderiv ℝ (fun q => surface.position q t) s v) = 0 := by
    intro v
    have hh := congrArg (fun L : E₂ →L[ℝ] ℝ => L v) hz
    simpa [← hf.hasGradientAt.fderiv_apply] using hh
  have heqt : (fun tau => a.f (surface.position s tau)) =ᶠ[𝓝[Set.Ici 0] t] id := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht.2)] with tau htau hlt
    exact a.inverse_time s hs tau ⟨htau, hlt⟩
  have htime := UniqueDiffWithinAt.eq_deriv (Set.Ici 0) ((uniqueDiffOn_Ici 0) t ht.1)
    (hf.hasFDerivAt.comp_hasDerivWithinAt t (surface.motion s hs' t ht.1))
    ((hasDerivAt_id t).hasDerivWithinAt.congr_of_eventuallyEq heqt
      (a.inverse_time s hs t ht))
  have hgn : F (surface.curvature s t) *
      inner ℝ (gradient a.f (surface.position s t)) (surface.normal s t) = 1 := by
    simpa [hf.hasGradientAt.fderiv_apply, inner_smul_right] using htime
  have hsp := surface.speed_positive s hs' t ht.1
  have hunit := surface.normal_unit s hs' t ht.1
  obtain ⟨L, hL⟩ := surfaceSwept_linearEquiv
    (fderiv ℝ (fun q => surface.position q t) s) (surface.normal s t)
    (F (surface.curvature s t)) (surface.regular s hs' t ht.1) hunit
    (surface.normal_orthogonal s hs' t ht.1) (ne_of_gt hsp)
  apply (InnerProductSpace.toDual ℝ E₃).injective
  ext w
  change inner ℝ (gradient a.f (surface.position s t)) w =
    inner ℝ ((F (surface.curvature s t))⁻¹ • surface.normal s t) w
  obtain ⟨z, rfl⟩ := L.surjective w
  rw [hL]
  simp only [inner_add_right, hzero, zero_add, inner_smul_right, inner_smul_left,
    surface.normal_orthogonal s hs' t ht.1, real_inner_self_eq_norm_sq, hunit]
  simp only [one_pow, mul_one, mul_zero, zero_add, conj_trivial]
  calc
    (z.2 * F (surface.curvature s t)) *
        inner ℝ (gradient a.f (surface.position s t)) (surface.normal s t) = z.2 := by
          rw [mul_assoc, hgn, mul_one]
    _ = z.2 * F (surface.curvature s t) * (F (surface.curvature s t))⁻¹ := by
      field_simp

/-- The arrival law follows from unit normal and strictly positive speed. -/
lemma surfaceArrival_eikonal {F : ℝ → ℝ} {initial : E₂ → E₃}
    {surface : SurfaceNormalMotion F initial} (a : SurfaceArrivalTime surface)
    (s : E₂) (hs : s ∈ a.parameterDomain) (t : ℝ) (ht : t ∈ Set.Ico 0 a.timeRadius) :
    gradient a.f (surface.position s t) ≠ 0 ∧
      (F (surface.curvature s t)) ^ 2 * ‖gradient a.f (surface.position s t)‖ ^ 2 = 1 := by
  have hsp := surface.speed_positive s (a.parameterDomain_subset hs) t ht.1
  have hunit := surface.normal_unit s (a.parameterDomain_subset hs) t ht.1
  rw [surfaceArrival_gradient a s hs t ht]
  have hn : surface.normal s t ≠ 0 := by
    intro h
    simpa [h] using hunit
  constructor
  · exact smul_ne_zero (inv_ne_zero (ne_of_gt hsp)) hn
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsp), hunit, mul_one]
    field_simp

/-- Prerequisite `normalized-gradient-derivative`: the derivative formula
and its tangent range, before taking any trace or determinant. -/
lemma regularLevel_normalizedGradient_derivative {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m))
    (hf : ContDiffAt ℝ 2 f p) (hg : gradient f p ≠ 0) :
    let g := gradient f p
    let H := fderiv ℝ (gradient f) p
    let T := fderiv ℝ (fun q => ‖gradient f q‖⁻¹ • gradient f q) p
    DifferentiableAt ℝ (fun q => ‖gradient f q‖⁻¹ • gradient f q) p ∧
      (∀ v, T v = ‖g‖⁻¹ • H v - (inner ℝ g (H v) / ‖g‖ ^ 3) • g) ∧
      (∀ v, inner ℝ g (T v) = 0) := by
  let g := gradient f p
  let H := fderiv ℝ (gradient f) p
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ (gradient f) p :=
    (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.differentiableAt.comp p hdf
  have hr : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hdN := hdg.norm ℝ hg
  have hnorm : ∀ v, fderiv ℝ (fun q => ‖gradient f q‖) p v =
      inner ℝ g (H v) / ‖g‖ := by
    intro v
    have hh := congrArg (fun D : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => D v)
      ((hdN.hasFDerivAt.pow 2).unique hdg.hasFDerivAt.norm_sq)
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply, smul_eq_mul] at hh
    apply (eq_div_iff hr).mpr
    dsimp [g, H] at *
    norm_num at hh
    nlinarith only [hh]
  have hd := ((hasDerivAt_inv hr).comp_hasFDerivAt p hdN.hasFDerivAt).smul hdg.hasFDerivAt
  change HasFDerivAt (fun q => ‖gradient f q‖⁻¹ • gradient f q) _ p at hd
  have hformula : ∀ v, fderiv ℝ (fun q => ‖gradient f q‖⁻¹ • gradient f q) p v =
      ‖g‖⁻¹ • H v - (inner ℝ g (H v) / ‖g‖ ^ 3) • g := by
    intro v
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [hnorm]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    dsimp [g, H]
    field_simp
    <;> ring
  refine ⟨hd.differentiableAt, hformula, ?_⟩
  intro v
  rw [hformula, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  <;> ring

/-- The coordinate Hessian in the Gaussian expression is the matrix of
`D(gradient f)` in the Euclidean basis; C² regularity supplies symmetry. -/
lemma regularLevel_hessian_matrix {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) (hf : ContDiffAt ℝ 2 f p) :
    let h : Matrix (Fin m) (Fin m) ℝ :=
      fun i j => gradient (fun q => gradient f q j) p i
    h = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (fderiv ℝ (gradient f) p).toLinearMap ∧
      ∀ i j, h i j = h j i := by
  classical
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let G := gradient f p
  let H := fderiv ℝ (gradient f) p
  let h : Matrix (Fin m) (Fin m) ℝ := fun i j => gradient (fun q => gradient f q j) p i
  have hreal (x y : ℝ) : inner ℝ x y = y * x := rfl
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ (gradient f) p :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap.differentiableAt.comp p hdf
  have hb : ∀ (v : (EuclideanSpace ℝ (Fin m))) (i : Fin m), inner ℝ v (b i) = v i := by
    intro v i
    rw [real_inner_comm]
    exact EuclideanSpace.basisFun_inner (Fin m) ℝ v i
  have hh : ∀ i j, h i j = H (b i) j := by
    intro i j
    have hd := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (gradient f p) j).comp p hdg.hasFDerivAt
    change HasFDerivAt (fun q => gradient f q j) _ p at hd
    have hg := hd.differentiableAt.hasGradientAt
    dsimp only [h]
    rw [← hb (gradient (fun q => gradient f q j) p) i]
    rw [← hg.fderiv_apply, hd.fderiv]
    rfl
  have hD : H = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ f) p) := by
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap.hasFDerivAt.comp p
      hdf.hasFDerivAt).fderiv
  have hdual (l : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (v : (EuclideanSpace ℝ (Fin m))) :
      inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm l) v = l v :=
    congrArg (fun M : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ => M v) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).apply_symm_apply l)
  have hsym : ∀ i j, h i j = h j i := by
    intro i j
    rw [hh i j, hh j i, ← hb (H (b i)) j, ← hb (H (b j)) i, hD]
    change inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      (fderiv ℝ (fderiv ℝ f) p (b i))) (b j) =
      inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      (fderiv ℝ (fderiv ℝ f) p (b j))) (b i)
    rw [hdual, hdual]
    exact hf.isSymmSndFDerivAt (by norm_num) (b i) (b j)
  constructor
  · ext i j
    simp only [LinearMap.toMatrix_apply]
    change h i j = H (b j) i
    exact (hsym i j).trans (hh j i)
  · exact hsym

/-- Prerequisite `tangent-block-invariants`: complete injective tangent
coordinates by the unit normal, without requiring an orthonormal chart. -/
lemma tangentCoordinates_linearEquiv {k : ℕ} (hk : 1 ≤ k)
    (n : EuclideanSpace ℝ (Fin (k + 1))) (hn : ‖n‖ = 1)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (hA : Function.Injective A) (htan : ∀ v, inner ℝ n (A v) = 0) :
    ∃ L : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ]
        EuclideanSpace ℝ (Fin (k + 1)),
      ∀ z, L z = A z.1 + z.2 • n := by
  let L : (EuclideanSpace ℝ (Fin k) × ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (k + 1)) :=
    A.comp (ContinuousLinearMap.fst ℝ _ ℝ) +
      (ContinuousLinearMap.snd ℝ _ ℝ).smulRight n
  have hL : ∀ z, L z = A z.1 + z.2 • n := by intro z; rfl
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change L z = 0 at hz
    have hi := congrArg (fun w => inner ℝ n w) hz
    have hz2 : z.2 = 0 := by
      simpa [hL, inner_add_right, htan, inner_smul_right,
        real_inner_self_eq_norm_sq, hn] using hi
    have hz1 : z.1 = 0 := hA (by simpa [hL, hz2] using hz)
    exact Prod.ext hz1 hz2
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by
    simp [Module.finrank_prod]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), hL⟩

/-- An ambient endomorphism with tangent range has the same trace as its
tangent restriction in arbitrary injective parameter coordinates. -/
lemma tangentCoordinates_trace {k : ℕ} (hk : 1 ≤ k)
    (n : EuclideanSpace ℝ (Fin (k + 1))) (hn : ‖n‖ = 1)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (T : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (S : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hA : Function.Injective A) (htan : ∀ v, inner ℝ n (A v) = 0)
    (hT : ∀ v, inner ℝ n (T v) = 0) (hS : ∀ v, T (A v) = A (S v)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (k + 1))) T.toLinearMap =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin k)) S.toLinearMap := by
  obtain ⟨L, hL⟩ := tangentCoordinates_linearEquiv hk n hn A hA htan
  let B := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) ℝ).comp
    L.symm.toContinuousLinearMap
  have hcoord : ∀ w, (L.symm w).2 = inner ℝ n w := by
    intro w
    conv_rhs => rw [← L.apply_symm_apply w, hL]
    simp [inner_add_right, htan, inner_smul_right, real_inner_self_eq_norm_sq, hn]
  have hBA : ∀ v, B (A v) = v := by
    intro v
    have hx : A v = L (v, 0) := by simp [hL]
    simp [B, hx]
  have he1 : A.comp (B.comp T) = T := by
    apply ContinuousLinearMap.ext
    intro v
    have hh := hL (L.symm (T v))
    rw [hcoord, hT] at hh
    simpa [B] using hh.symm
  have he2 : (B.comp T).comp A = S := by
    ext v
    simpa only [ContinuousLinearMap.comp_apply, hS, hBA]
  have he := LinearMap.trace_comp_comm' (B.comp T).toLinearMap A.toLinearMap
  change LinearMap.trace ℝ _ (A.comp (B.comp T)).toLinearMap =
    LinearMap.trace ℝ _ ((B.comp T).comp A).toLinearMap at he
  simpa only [he1, he2] using he

/-- Adding the normal projection to an ambient endomorphism with tangent
range recovers the tangent determinant. The off-diagonal block is allowed. -/
lemma tangentCoordinates_det (n : E₃) (hn : ‖n‖ = 1)
    (A : E₂ →L[ℝ] E₃) (T : E₃ →L[ℝ] E₃) (S : E₂ →L[ℝ] E₂)
    (hA : Function.Injective A) (htan : ∀ v, inner ℝ n (A v) = 0)
    (hT : ∀ v, inner ℝ n (T v) = 0) (hS : ∀ v, T (A v) = A (S v)) :
    LinearMap.det (T + (innerSL ℝ n).smulRight n).toLinearMap =
      LinearMap.det S.toLinearMap := by
  classical
  obtain ⟨L, hL⟩ := tangentCoordinates_linearEquiv (by norm_num : 1 ≤ 2) n hn A hA htan
  let B := (ContinuousLinearMap.fst ℝ E₂ ℝ).comp L.symm.toContinuousLinearMap
  have hcoord : ∀ w, (L.symm w).2 = inner ℝ n w := by
    intro w
    conv_rhs => rw [← L.apply_symm_apply w, hL]
    simp [inner_add_right, htan, inner_smul_right, real_inner_self_eq_norm_sq, hn]
  have hBA : ∀ v, B (A v) = v := by
    intro v
    have hx : A v = L (v, 0) := by simp [hL]
    simp [B, hx]
  have hAB : ∀ w, A (B w) + (inner ℝ n w) • n = w := by
    intro w
    have hh := hL (L.symm w)
    rw [hcoord, L.apply_symm_apply] at hh
    exact hh.symm
  have hAT : ∀ w, A (B (T w)) = T w := by
    intro w
    simpa only [hT, zero_smul, add_zero] using hAB (T w)
  let C := B.comp T - B
  have hAC : (ContinuousLinearMap.id ℝ E₃) + A.comp C =
      T + (innerSL ℝ n).smulRight n := by
    apply ContinuousLinearMap.ext
    intro v
    change v + A (B (T v) - B v) = T v + (inner ℝ n v) • n
    rw [map_sub, hAT]
    have hd : v - A (B v) = (inner ℝ n v) • n :=
      sub_eq_iff_eq_add.mpr ((hAB v).symm.trans (add_comm _ _))
    calc
      v + (T v - A (B v)) = T v + (v - A (B v)) := by abel
      _ = _ := congrArg (fun w => T v + w) hd
  have hCA : (ContinuousLinearMap.id ℝ E₂) + C.comp A = S := by
    apply ContinuousLinearMap.ext
    intro v
    change v + (B (T (A v)) - B (A v)) = S v
    rw [hS, hBA, hBA]
    abel
  let b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let b₃ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet := Matrix.det_one_add_mul_comm
    (LinearMap.toMatrix b₂ b₃ A.toLinearMap)
    (LinearMap.toMatrix b₃ b₂ C.toLinearMap)
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp] at hdet
  have hm₃ : (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      LinearMap.toMatrix b₃ b₃ (A.comp C).toLinearMap =
      LinearMap.toMatrix b₃ b₃ (T + (innerSL ℝ n).smulRight n).toLinearMap := by
    rw [← hAC]
    simp
  have hm₂ : (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      LinearMap.toMatrix b₂ b₂ (C.comp A).toLinearMap =
      LinearMap.toMatrix b₂ b₂ S.toLinearMap := by
    rw [← hCA]
    simp
  change Matrix.det (1 + LinearMap.toMatrix b₃ b₃ (A.comp C).toLinearMap) =
    Matrix.det (1 + LinearMap.toMatrix b₂ b₂ (C.comp A).toLinearMap) at hdet
  rw [hm₃, hm₂, LinearMap.det_toMatrix, LinearMap.det_toMatrix] at hdet
  exact hdet

set_option maxHeartbeats 1200000 in
/-- Prerequisite `ambient-determinant`: the finite polynomial identity
does not require the Hessian matrix to be invertible or symmetric. -/
lemma normalizedGradient_ambient_det (g : E₃) (hg : g ≠ 0)
    (H : Matrix (Fin 3) (Fin 3) ℝ) :
    let r := ‖g‖
    let T : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j => H i j / r - g i * (∑ l : Fin 3, g l * H l j) / r ^ 3
    let P : Matrix (Fin 3) (Fin 3) ℝ := fun i j => g i * g j / r ^ 2
    Matrix.det (T + P) =
      (∑ i : Fin 3, ∑ j : Fin 3, g i * Matrix.adjugate H i j * g j) / r ^ 4 := by
  have hr : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hnorm : ‖g‖ ^ 2 = g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, add_assoc]
  dsimp only
  rw [Matrix.det_fin_three, Matrix.adjugate_fin_three]
  simp only [Matrix.add_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  field_simp
  ring_nf
  simp only [show ‖g‖ ^ 9 = ‖g‖ * (‖g‖ ^ 2) ^ 4 by ring,
    show ‖g‖ ^ 8 = (‖g‖ ^ 2) ^ 4 by ring,
    show ‖g‖ ^ 7 = ‖g‖ * (‖g‖ ^ 2) ^ 3 by ring,
    show ‖g‖ ^ 6 = (‖g‖ ^ 2) ^ 3 by ring,
    show ‖g‖ ^ 5 = ‖g‖ * (‖g‖ ^ 2) ^ 2 by ring,
    show ‖g‖ ^ 4 = (‖g‖ ^ 2) ^ 2 by ring,
    show ‖g‖ ^ 3 = ‖g‖ * ‖g‖ ^ 2 by ring, hnorm]
  <;> ring

/-- Prerequisite `curvature-identification`, mean curvature in arbitrary
ambient dimension `k+1 ≥ 2`. `A` parametrizes the tangent hyperplane; the
intertwining equation identifies `S` with `+D(gradient f / |gradient f|)`.
No curvature formula is assumed. -/
lemma regularLevel_shape_trace {k : ℕ} (hk : 1 ≤ k)
    (f : EuclideanSpace ℝ (Fin (k + 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (k + 1)))
    (hf : ContDiffAt ℝ 2 f p) (hg : gradient f p ≠ 0)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (S : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hA : Function.Injective A) (htan : ∀ v, inner ℝ (gradient f p) (A v) = 0)
    (hS : ∀ v, fderiv ℝ (fun q => ‖gradient f q‖⁻¹ • gradient f q) p (A v) = A (S v)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin k)) S.toLinearMap =
      implicitMeanCurvature f p := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ (gradient f) p :=
    (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.differentiableAt.comp p hdf
  have hdn : DifferentiableAt ℝ (fun q => ‖gradient f q‖⁻¹ • gradient f q) p :=
    ((hdg.norm ℝ hg).inv (norm_ne_zero_iff.mpr hg)).smul hdg
  let g := gradient f p
  let H := fderiv ℝ (gradient f) p
  let T := fderiv ℝ (fun q => ‖gradient f q‖⁻¹ • gradient f q) p
  have hr : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  obtain ⟨_, hform, horth⟩ := regularLevel_normalizedGradient_derivative
    (by omega : 2 ≤ k + 1) f p hf hg
  have hn : ‖(‖g‖⁻¹ : ℝ) • g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg g))]
    exact inv_mul_cancel₀ hr
  have htan' : ∀ v, inner ℝ ((‖g‖⁻¹ : ℝ) • g) (A v) = 0 := by
    intro v
    simp only [inner_smul_left, show ∀ v, inner ℝ g (A v) = 0 from htan, mul_zero, conj_trivial]
  have horth' : ∀ v, inner ℝ ((‖g‖⁻¹ : ℝ) • g) (T v) = 0 := by
    intro v
    simp only [inner_smul_left, horth, mul_zero, conj_trivial, T, g]
  have htr := tangentCoordinates_trace hk _ hn A T S hA htan' horth' hS
  rw [← htr]
  have hT : T.toLinearMap = ‖g‖⁻¹ • H.toLinearMap -
      (‖g‖ ^ 3)⁻¹ • (((innerSL ℝ g).comp H).smulRight g).toLinearMap := by
    apply LinearMap.ext
    intro v
    change T v = _
    rw [show T v = _ from hform v]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply]
    rw [smul_smul, div_eq_mul_inv, mul_comm (inner ℝ g (H v))]
  have ht_rank : LinearMap.trace ℝ _
      (((innerSL ℝ g).comp H).smulRight g).toLinearMap = inner ℝ g (H g) := by
    change LinearMap.trace ℝ _
      (((innerSL ℝ g).comp H).toLinearMap.smulRight g) = _
    rw [LinearMap.trace_smulRight]
    rfl
  rw [hT, map_sub, map_smul, map_smul, ht_rank]
  change ‖g‖⁻¹ * LinearMap.trace ℝ _ H.toLinearMap -
    (‖g‖ ^ 3)⁻¹ * inner ℝ g (H g) =
    (‖g‖ ^ 2 * LinearMap.trace ℝ _ H.toLinearMap - inner ℝ g (H g)) / ‖g‖ ^ 3
  field_simp
  <;> ring

/-- The three-dimensional determinant identity, with the corrected
adjugate numerator and fourth-power denominator. -/
lemma regularLevel_shape_gaussian (f : E₃ → ℝ) (p : E₃)
    (hf : ContDiffAt ℝ 2 f p) (hg : gradient f p ≠ 0)
    (A : E₂ →L[ℝ] E₃) (S : E₂ →L[ℝ] E₂)
    (hA : Function.Injective A) (htan : ∀ v, inner ℝ (gradient f p) (A v) = 0)
    (hS : ∀ v, fderiv ℝ (fun q => ‖gradient f q‖⁻¹ • gradient f q) p (A v) = A (S v)) :
    LinearMap.det S.toLinearMap = surfaceGaussianCurvatureExpression f p := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ (gradient f) p :=
    (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.differentiableAt.comp p hdf
  have hdn : DifferentiableAt ℝ (fun q => ‖gradient f q‖⁻¹ • gradient f q) p :=
    ((hdg.norm ℝ hg).inv (norm_ne_zero_iff.mpr hg)).smul hdg
  classical
  let g := gradient f p
  let H := fderiv ℝ (gradient f) p
  let T := fderiv ℝ (fun q => ‖gradient f q‖⁻¹ • gradient f q) p
  let n := (‖g‖⁻¹ : ℝ) • g
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let h : Matrix (Fin 3) (Fin 3) ℝ := fun i j => gradient (fun q => gradient f q j) p i
  have hr : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  obtain ⟨_, hform, horth⟩ := regularLevel_normalizedGradient_derivative
    (by norm_num : 2 ≤ 3) f p hf hg
  have hn : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg g))]
    exact inv_mul_cancel₀ hr
  have htan' : ∀ v, inner ℝ n (A v) = 0 := by
    intro v
    simp only [n, inner_smul_left, show ∀ v, inner ℝ g (A v) = 0 from htan,
      mul_zero, conj_trivial]
  have horth' : ∀ v, inner ℝ n (T v) = 0 := by
    intro v
    simp only [n, inner_smul_left, horth, mul_zero, conj_trivial, T, g]
  have hdet := tangentCoordinates_det n hn A T S hA htan' horth' hS
  have hH : ∀ i j, H (b j) i = h i j := by
    intro i j
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j)
      (regularLevel_hessian_matrix f p hf).1
    simpa only [LinearMap.toMatrix_apply] using hh.symm
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    h i j / ‖g‖ - g i * (∑ l : Fin 3, g l * h l j) / ‖g‖ ^ 3
  let P : Matrix (Fin 3) (Fin 3) ℝ := fun i j => g i * g j / ‖g‖ ^ 2
  have hm : LinearMap.toMatrix b b (T + (innerSL ℝ n).smulRight n).toLinearMap = M + P := by
    ext i j
    simp only [LinearMap.toMatrix_apply]
    change ((T + (innerSL ℝ n).smulRight n) (b j)) i = (M + P) i j
    have ht := hform (b j)
    change T (b j) = ‖g‖⁻¹ • H (b j) -
      (inner ℝ g (H (b j)) / ‖g‖ ^ 3) • g at ht
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply, Matrix.add_apply]
    rw [ht]
    have hb : inner ℝ n (b j) = n j := by
      rw [real_inner_comm]
      exact EuclideanSpace.basisFun_inner (Fin 3) ℝ n j
    rw [hb]
    have hreal (x y : ℝ) : inner ℝ x y = y * x := rfl
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, hreal, hH]
    dsimp [M, P, n]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    field_simp
    <;> ring
  rw [← hdet, ← LinearMap.det_toMatrix b, hm]
  exact normalizedGradient_ambient_det g hg h

/-- The invariant trace expression agrees with the displayed Cartesian mean
formula when the mixed second derivatives are symmetric. -/
lemma implicitMeanCurvature_three (f : E₃ → ℝ) (p : E₃)
    (hf : ContDiffAt ℝ 2 f p) :
    implicitMeanCurvature f p = surfaceMeanCurvatureExpression f p := by
  classical
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let G := gradient f p
  let H := fderiv ℝ (gradient f) p
  let h : Matrix (Fin 3) (Fin 3) ℝ := fun i j => gradient (fun q => gradient f q j) p i
  have hreal (x y : ℝ) : inner ℝ x y = y * x := rfl
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ (gradient f) p :=
    (InnerProductSpace.toDual ℝ E₃).symm.toContinuousLinearMap.differentiableAt.comp p hdf
  have hb : ∀ (v : E₃) (i : Fin 3), inner ℝ v (b i) = v i := by
    intro v i
    rw [real_inner_comm]
    exact EuclideanSpace.basisFun_inner (Fin 3) ℝ v i
  have hh : ∀ i j, h i j = H (b i) j := by
    intro i j
    have hd := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (gradient f p) j).comp p hdg.hasFDerivAt
    change HasFDerivAt (fun q => gradient f q j) _ p at hd
    have hg := hd.differentiableAt.hasGradientAt
    dsimp only [h]
    rw [← hb (gradient (fun q => gradient f q j) p) i]
    rw [← hg.fderiv_apply, hd.fderiv]
    rfl
  have hD : H = (InnerProductSpace.toDual ℝ E₃).symm.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ f) p) := by
    exact ((InnerProductSpace.toDual ℝ E₃).symm.toContinuousLinearMap.hasFDerivAt.comp p
      hdf.hasFDerivAt).fderiv
  have hdual (l : E₃ →L[ℝ] ℝ) (v : E₃) :
      inner ℝ ((InnerProductSpace.toDual ℝ E₃).symm l) v = l v :=
    congrArg (fun M : E₃ →L[ℝ] ℝ => M v) ((InnerProductSpace.toDual ℝ E₃).apply_symm_apply l)
  have hsym : ∀ i j, h i j = h j i := by
    intro i j
    rw [hh i j, hh j i, ← hb (H (b i)) j, ← hb (H (b j)) i, hD]
    change inner ℝ ((InnerProductSpace.toDual ℝ E₃).symm
      (fderiv ℝ (fderiv ℝ f) p (b i))) (b j) =
      inner ℝ ((InnerProductSpace.toDual ℝ E₃).symm
      (fderiv ℝ (fderiv ℝ f) p (b j))) (b i)
    rw [hdual, hdual]
    exact hf.isSymmSndFDerivAt (by norm_num) (b i) (b j)
  have htrace : LinearMap.trace ℝ E₃ H.toLinearMap = ∑ i, h i i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    change (∑ i, H (b i) i) = ∑ i, h i i
    exact Finset.sum_congr rfl (fun i _ => (hh i i).symm)
  have hexp : ∀ v : E₃, ∀ j, H v j = ∑ i : Fin 3, v i * h i j := by
    intro v j
    have hv : v = ∑ i : Fin 3, v i • b i := (b.sum_repr v).symm
    conv_lhs => rw [hv, map_sum]
    simp [hh, smul_eq_mul]
  have hnorm : ‖G‖ ^ 2 = G 0 ^ 2 + G 1 ^ 2 + G 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, add_assoc]
  have hden : Real.rpow (G 0 ^ 2 + G 1 ^ 2 + G 2 ^ 2) (3 / 2 : ℝ) = ‖G‖ ^ 3 := by
    rw [← hnorm]
    calc
      _ = Real.rpow (Real.rpow ‖G‖ 2) (3 / 2 : ℝ) :=
        congrArg (fun x : ℝ => Real.rpow x (3 / 2 : ℝ)) (Real.rpow_two ‖G‖).symm
      _ = Real.rpow ‖G‖ (2 * (3 / 2 : ℝ)) := (Real.rpow_mul (norm_nonneg G) _ _).symm
      _ = ‖G‖ ^ 3 := by norm_num
  have hinner : inner ℝ G (H G) = ∑ j : Fin 3, ∑ i : Fin 3, G j * G i * h i j := by
    simp [PiLp.inner_apply, hreal, hexp, Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  change (‖G‖ ^ 2 * LinearMap.trace ℝ E₃ H.toLinearMap - inner ℝ G (H G)) / ‖G‖ ^ 3 =
    (h 0 0 * (G 1 ^ 2 + G 2 ^ 2) + h 1 1 * (G 0 ^ 2 + G 2 ^ 2) +
      h 2 2 * (G 0 ^ 2 + G 1 ^ 2) - 2 * h 1 0 * G 0 * G 1 -
      2 * h 2 0 * G 0 * G 2 - 2 * h 2 1 * G 1 * G 2) /
      Real.rpow (G 0 ^ 2 + G 1 ^ 2 + G 2 ^ 2) (3 / 2 : ℝ)
  rw [htrace, hinner, hnorm, hden]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, add_zero]
  rw [hsym 0 1, hsym 0 2, hsym 1 2]
  ring

/-- Reversing the regular level orientation reverses unaveraged mean curvature. -/
lemma implicitMeanCurvature_neg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (hf : ContDiffAt ℝ 2 f p)
    (hg : gradient f p ≠ 0) :
    implicitMeanCurvature (fun q => -f q) p = -implicitMeanCurvature f p := by
  have hgrad : gradient (fun q => -f q) = fun q => -gradient f q := by
    funext q
    simp [gradient, fderiv_fun_neg]
  simp [implicitMeanCurvature, hgrad, fderiv_fun_neg, map_neg, neg_div]
  ring

/-- Identify the moving patch's geometric curvature with the selected
corrected Cartesian construction for its arrival chart. -/
lemma surfaceArrival_curvature {F : ℝ → ℝ} {initial : E₂ → E₃}
    {surface : SurfaceNormalMotion F initial} (a : SurfaceArrivalTime surface)
    (s : E₂) (hs : s ∈ a.parameterDomain) (t : ℝ) (ht : t ∈ Set.Ico 0 a.timeRadius) :
    surface.curvature s t = surface.curvatureChoice.expression a.f (surface.position s t) := by
  let q := surface.position s t
  let A := fderiv ℝ (fun r => surface.position r t) s
  let S := surface.shapeOperator s t
  let n : E₃ → E₃ := fun p => ‖gradient a.f p‖⁻¹ • gradient a.f p
  have hs' := a.parameterDomain_subset hs
  have hf : ContDiffAt ℝ 2 a.f q :=
    (a.smooth _ (a.swept_mem s hs t ht)).contDiffAt
      (a.domain_open.mem_nhds (a.swept_mem s hs t ht))
  have hg : gradient a.f q ≠ 0 := (surfaceArrival_eikonal a s hs t ht).1
  have hdg : DifferentiableAt ℝ (gradient a.f) q := by
    have hh := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact (InnerProductSpace.toDual ℝ E₃).symm.toContinuousLinearMap.differentiableAt.comp q hh
  have hdn : DifferentiableAt ℝ n q := (hdg.norm ℝ hg).inv (norm_ne_zero_iff.mpr hg) |>.smul hdg
  have hnormal : ∀ r ∈ a.parameterDomain, n (surface.position r t) = surface.normal r t := by
    intro r hr
    have hc := surface.speed_positive r (a.parameterDomain_subset hr) t ht.1
    have hn := surface.normal_unit r (a.parameterDomain_subset hr) t ht.1
    dsimp [n]
    rw [surfaceArrival_gradient a r hr t ht, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc), hn, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ (ne_of_gt hc), one_smul]
  have hX := ((surface.spatial_smooth t ht.1 s hs').contDiffAt
    (surface.parameterDomain_open.mem_nhds hs')).differentiableAt (by norm_num)
  have hN := ((surface.normal_smooth t ht.1 s hs').contDiffAt
    (surface.parameterDomain_open.mem_nhds hs')).differentiableAt (by norm_num)
  have heq : (fun r => surface.normal r t) =ᶠ[𝓝 s] (fun r => n (surface.position r t)) := by
    filter_upwards [a.parameterDomain_open.mem_nhds hs] with r hr
    exact (hnormal r hr).symm
  have hder := ((hdn.hasFDerivAt.comp s hX.hasFDerivAt).congr_of_eventuallyEq heq).unique
    hN.hasFDerivAt
  have htan : ∀ v, inner ℝ (gradient a.f q) (A v) = 0 := by
    intro v
    rw [surfaceArrival_gradient a s hs t ht]
    simp [A, inner_smul_left, surface.normal_orthogonal s hs' t ht.1]
  have hS : ∀ v, fderiv ℝ n q (A v) = A (S v) := by
    intro v
    have hh := congrArg (fun D : E₂ →L[ℝ] E₃ => D v) hder
    simpa [A, S, surface.shape_operator s hs' t ht.1] using hh
  rw [surface.curvature_geometric s hs' t ht.1]
  cases hc : surface.curvatureChoice with
  | gaussian =>
    exact regularLevel_shape_gaussian a.f q hf hg A S (surface.regular s hs' t ht.1) htan hS
  | mean =>
    exact (regularLevel_shape_trace (by norm_num : 1 ≤ 2) a.f q hf hg A S
      (surface.regular s hs' t ht.1) htan hS).trans (implicitMeanCurvature_three a.f q hf)

/-- Package the derived arrival equation only on the represented patch. -/
lemma surfaceArrival_equation {F : ℝ → ℝ} {initial : E₂ → E₃}
    {surface : SurfaceNormalMotion F initial} (a : SurfaceArrivalTime surface)
    (s : E₂) (hs : s ∈ a.parameterDomain) (t : ℝ) (ht : t ∈ Set.Ico 0 a.timeRadius) :
    SurfaceArrivalEquationAt F surface.curvatureChoice a.f (surface.position s t) := by
  have hf := (a.smooth _ (a.swept_mem s hs t ht)).contDiffAt
    (a.domain_open.mem_nhds (a.swept_mem s hs t ht))
  obtain ⟨hg, he⟩ := surfaceArrival_eikonal a s hs t ht
  refine ⟨hf, hg, ?_⟩
  rw [← surfaceArrival_curvature a s hs t ht]
  convert he using 1
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, add_assoc]

/-- Prerequisite `projected-motion-inverse`: invert horizontal position
together with time, and shrink while preserving the time coordinate. This
inverse is separate from the inverse of the arrival-coordinate map. -/
lemma surfaceProjectedMotion_inverse {F : ℝ → ℝ} {initial : E₂ → E₃}
    {surface : SurfaceNormalMotion F initial} (a : SurfaceArrivalTime surface)
    (s₀ : E₂) (hs₀ : s₀ ∈ a.parameterDomain) (hup : 0 < surface.normal s₀ 0 2) :
    let R : E₂ × ℝ → E₂ × ℝ := fun z =>
      (!₂[surface.position z.1 z.2 0, surface.position z.1 z.2 1], z.2)
    ∃ e : OpenPartialHomeomorph (E₂ × ℝ) (E₂ × ℝ),
      (s₀, 0) ∈ e.source ∧
      (∀ z, e z = R z) ∧
      e.source ⊆ {z | z.1 ∈ a.parameterDomain ∧ z.2 < a.timeRadius} ∧
      ContDiffOn ℝ 2 e e.source ∧
      ContDiffOn ℝ 2 e.symm e.target ∧
      (∀ w ∈ e.target, (e.symm w).2 = w.2) ∧
      (∀ w ∈ e.target, (e.symm w).1 ∈ a.parameterDomain) := by
  let P : E₂ × ℝ → E₃ := fun z => surface.position z.1 z.2
  let π : E₃ →ₗ[ℝ] E₂ :=
    { toFun := fun q => !₂[q 0, q 1]
      map_add' := by intro x y; ext i; fin_cases i <;> rfl
      map_smul' := by intro c x; ext i; fin_cases i <;> rfl }
  let R : E₂ × ℝ → E₂ × ℝ := fun z => (π (P z), z.2)
  have hs' := a.parameterDomain_subset hs₀
  have hP : ContDiffAt ℝ 2 P (s₀, 0) := surface.joint_smooth s₀ hs' 0 le_rfl
  have hdP := (hP.differentiableAt (by norm_num)).hasFDerivAt
  let D : (E₂ × ℝ) →L[ℝ] E₂ × ℝ :=
    (π.toContinuousLinearMap.comp (fderiv ℝ P (s₀, 0))).prod
      (ContinuousLinearMap.snd ℝ E₂ ℝ)
  have hdR : HasFDerivAt R D (s₀, 0) :=
    (π.toContinuousLinearMap.hasFDerivAt.comp _ hdP).prodMk (hasFDerivAt_snd)
  let A := fderiv ℝ (fun r => surface.position r 0) s₀
  have hA : ∀ v : E₂, fderiv ℝ P (s₀, 0) (v, 0) = A v := by
    intro v
    have hpre : HasFDerivAt (fun r : E₂ => (r, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ E₂).prod 0) s₀ :=
      (hasFDerivAt_id s₀).prodMk (hasFDerivAt_const 0 s₀)
    have hh := (hdP.comp s₀ hpre).fderiv
    exact (congrArg (fun M : E₂ →L[ℝ] E₃ => M v) hh).symm
  have hinj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change D z = 0 at hz
    have ht : z.2 = 0 := congrArg (fun w : E₂ × ℝ => w.2) hz
    have hxy := congrArg (fun w : E₂ × ℝ => w.1) hz
    change π (fderiv ℝ P (s₀, 0) z) = 0 at hxy
    have hz' : z = (z.1, 0) := Prod.ext rfl ht
    rw [hz', hA] at hxy
    have hx : A z.1 0 = 0 := congrArg (fun v : E₂ => v 0) hxy
    have hy : A z.1 1 = 0 := congrArg (fun v : E₂ => v 1) hxy
    have horth := surface.normal_orthogonal s₀ hs' 0 le_rfl z.1
    change inner ℝ (surface.normal s₀ 0) (A z.1) = 0 at horth
    have hreal (x y : ℝ) : inner ℝ x y = y * x := rfl
    have hzcoord : A z.1 2 = 0 := by
      have hh : A z.1 2 * surface.normal s₀ 0 2 = 0 := by
        simpa [PiLp.inner_apply, Fin.sum_univ_succ, hreal, hx, hy] using horth
      exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt hup)
    have hAz : A z.1 = 0 := by ext i; fin_cases i <;> assumption
    have hs : z.1 = 0 := surface.regular s₀ hs' 0 le_rfl (by simpa using hAz)
    exact Prod.ext hs ht
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  let L := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  have hR : ContDiffAt ℝ 2 R (s₀, 0) :=
    (π.toContinuousLinearMap.contDiff.contDiffAt.comp _ hP).prodMk contDiffAt_snd
  let e₀ := hR.toOpenPartialHomeomorph R (f' := L) hdR (by norm_num)
  have hsource : (s₀, 0) ∈ e₀.source :=
    hR.mem_toOpenPartialHomeomorph_source (f' := L) hdR (by norm_num)
  have hi : ContDiffAt ℝ 2 (e₀.symm : E₂ × ℝ → E₂ × ℝ) (R (s₀, 0)) :=
    hR.to_localInverse (f' := L) hdR (by norm_num)
  obtain ⟨U, hU, hUopen, hpU⟩ := mem_nhds_iff.mp (hR.eventually (by norm_num))
  obtain ⟨V, hV, hVopen, hpV⟩ := mem_nhds_iff.mp (hi.eventually (by norm_num))
  let W := U ∩ R ⁻¹' V ∩
    (a.parameterDomain ×ˢ Set.Iio a.timeRadius)
  -- R need only be continuous near the base; first shrink inside that neighborhood.
  have hW : W ∈ 𝓝 (s₀, 0) :=
    Filter.inter_mem (Filter.inter_mem (hUopen.mem_nhds hpU)
      (hR.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hpV)))
      ((a.parameterDomain_open.prod isOpen_Iio).mem_nhds ⟨hs₀, a.timeRadius_pos⟩)
  obtain ⟨O, hOW, hOopen, hpO⟩ := mem_nhds_iff.mp hW
  let e := e₀.restrOpen O hOopen
  have he : ∀ z, e z = R z := by intro z; rfl
  have he_source : e.source ⊆ W := fun z hz => hOW hz.2
  refine ⟨e, ⟨hsource, hpO⟩, he, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (he_source hz).2
  · intro z hz
    have hlocal : ContDiffAt ℝ 2 R z := hU (he_source hz).1.1
    exact hlocal.contDiffWithinAt
  · intro w hw
    have hz := e.map_target hw
    have hv : w ∈ V := by
      have hh := (he_source hz).1.2
      change R (e.symm w) ∈ V at hh
      rw [← he, e.right_inv hw] at hh
      exact hh
    have hlocal : ContDiffAt ℝ 2 (e₀.symm : E₂ × ℝ → E₂ × ℝ) w := hV hv
    exact hlocal.contDiffWithinAt
  · intro w hw
    have hh := congrArg (fun z : E₂ × ℝ => z.2) (e.right_inv hw)
    simpa only [he] using hh
  · intro w hw
    exact (he_source (e.map_target hw)).2.1

/-- On nonnegative times the projected-motion inverse agrees with any
arrival-coordinate inverse whenever the represented point is in its source.
No arrival identity at negative times is asserted. -/
lemma surfaceProjectedMotion_inverse_agreement {F : ℝ → ℝ} {initial : E₂ → E₃}
    {surface : SurfaceNormalMotion F initial} (a : SurfaceArrivalTime surface)
    (e : OpenPartialHomeomorph (E₂ × ℝ) (E₂ × ℝ))
    (he : ∀ z, e z =
      (!₂[surface.position z.1 z.2 0, surface.position z.1 z.2 1], z.2))
    (eQ : OpenPartialHomeomorph E₃ (E₂ × ℝ))
    (heQ : ∀ q, eQ q = (!₂[q 0, q 1], a.f q))
    (w : E₂ × ℝ) (hw : w ∈ e.target)
    (hparam : (e.symm w).1 ∈ a.parameterDomain)
    (ht : w.2 ∈ Set.Ico 0 a.timeRadius)
    (hsource : surface.position (e.symm w).1 w.2 ∈ eQ.source) :
    eQ.symm w = surface.position (e.symm w).1 w.2 := by
  have hi := e.right_inv hw
  rw [he] at hi
  have htime := congrArg (fun z : E₂ × ℝ => z.2) hi
  change (e.symm w).2 = w.2 at htime
  have hhorizontal : !₂[surface.position (e.symm w).1 w.2 0,
      surface.position (e.symm w).1 w.2 1] = w.1 := by
    simpa only [htime] using congrArg Prod.fst hi
  have hQ : eQ (surface.position (e.symm w).1 w.2) = w := by
    rw [heQ, a.inverse_time _ hparam _ ht, hhorizontal]
  calc
    eQ.symm w = eQ.symm (eQ (surface.position (e.symm w).1 w.2)) :=
      congrArg eQ.symm hQ.symm
    _ = _ := eQ.left_inv hsource

/-- Prerequisite `graph-construction-and-law`, local graph existence at an
upward oriented initial point. The open graph extends across time zero. -/
lemma surfaceArrivalGraph_exists {F : ℝ → ℝ} {initial : E₂ → E₃}
    {surface : SurfaceNormalMotion F initial} (a : SurfaceArrivalTime surface)
    (s₀ : E₂) (hs₀ : s₀ ∈ a.parameterDomain) (hup : 0 < surface.normal s₀ 0 2) :
    ∃ g : SurfaceArrivalGraph a,
      (!₂[surface.position s₀ 0 0, surface.position s₀ 0 1], 0) ∈ g.domain ∧
      g.graph 0 !₂[surface.position s₀ 0 0, surface.position s₀ 0 1] =
        surface.position s₀ 0 2 := by
  let q₀ := surface.position s₀ 0
  have ht₀ : (0 : ℝ) ∈ Set.Ico 0 a.timeRadius := ⟨le_rfl, a.timeRadius_pos⟩
  have hf : ContDiffAt ℝ 2 a.f q₀ :=
    (a.smooth _ (a.swept_mem s₀ hs₀ 0 ht₀)).contDiffAt
      (a.domain_open.mem_nhds (a.swept_mem s₀ hs₀ 0 ht₀))
  have hdiff := hf.differentiableAt (by norm_num)
  have hc := surface.speed_positive s₀ (a.parameterDomain_subset hs₀) 0 le_rfl
  have hvertical : 0 < gradient a.f q₀ 2 := by
    rw [surfaceArrival_gradient a s₀ hs₀ 0 ht₀]
    exact mul_pos (inv_pos.mpr hc) hup
  let T : E₃ →ₗ[ℝ] E₂ :=
    { toFun := fun q => !₂[q 0, q 1]
      map_add' := by intro x y; ext i; fin_cases i <;> rfl
      map_smul' := by intro c x; ext i; fin_cases i <;> rfl }
  let Q : E₃ → E₂ × ℝ := fun q => (T q, a.f q)
  let D : E₃ →L[ℝ] E₂ × ℝ := T.toContinuousLinearMap.prod (fderiv ℝ a.f q₀)
  have hQ : HasFDerivAt Q D q₀ := T.toContinuousLinearMap.hasFDerivAt.prodMk hdiff.hasFDerivAt
  have hinj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change D v = 0 at hv
    have hv0 : v 0 = 0 := congrArg (fun z : E₂ × ℝ => z.1 0) hv
    have hv1 : v 1 = 0 := congrArg (fun z : E₂ × ℝ => z.1 1) hv
    have hv2 : v 2 = 0 := by
      have hh := congrArg (fun z : E₂ × ℝ => z.2) hv
      change fderiv ℝ a.f q₀ v = 0 at hh
      rw [hdiff.hasGradientAt.fderiv_apply] at hh
      have hreal (x y : ℝ) : inner ℝ x y = y * x := rfl
      have hprod : v 2 * gradient a.f q₀ 2 = 0 := by
        simpa [PiLp.inner_apply, Fin.sum_univ_succ, hreal, hv0, hv1] using hh
      exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hvertical)
    ext i
    fin_cases i <;> assumption
  have hdim : Module.finrank ℝ E₃ = Module.finrank ℝ (E₂ × ℝ) := by
    simp [Module.finrank_prod]
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let L := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)
  have hQsmooth : ContDiffAt ℝ 2 Q q₀ := T.toContinuousLinearMap.contDiff.contDiffAt.prodMk hf
  have hinverse : ContDiffAt ℝ 2 (hQsmooth.localInverse (f' := L) hQ (by norm_num)) (Q q₀) :=
    hQsmooth.to_localInverse (f' := L) hQ (by norm_num)
  let eQ := hQsmooth.toOpenPartialHomeomorph Q (f' := L) hQ (by norm_num)
  have hqsource : q₀ ∈ eQ.source :=
    hQsmooth.mem_toOpenPartialHomeomorph_source (f' := L) hQ (by norm_num)
  let w₀ : E₂ × ℝ := (!₂[surface.position s₀ 0 0, surface.position s₀ 0 1], 0)
  have hQbase : Q q₀ = w₀ := by
    change (T q₀, a.f q₀) = w₀
    rw [show a.f q₀ = 0 from a.inverse_time s₀ hs₀ 0 ht₀]
    rfl
  have hqtarget : w₀ ∈ eQ.target := by
    rw [← hQbase]
    exact eQ.map_source hqsource
  have hqinv : eQ.symm w₀ = q₀ := by
    rw [← hQbase]
    exact eQ.left_inv hqsource
  have hiQ : ContDiffAt ℝ 2 (eQ.symm : E₂ × ℝ → E₃) w₀ := by
    simpa only [hQbase] using hinverse
  obtain ⟨eR, hrsource, heR, hrsub, hrsmooth, hirsmooth, hrtime, hrparam⟩ :=
    surfaceProjectedMotion_inverse a s₀ hs₀ hup
  have hRbase : eR (s₀, 0) = w₀ := heR (s₀, 0)
  have hrtarget : w₀ ∈ eR.target := by
    rw [← hRbase]
    exact eR.map_source hrsource
  have hrinv : eR.symm w₀ = (s₀, 0) := by
    rw [← hRbase]
    exact eR.left_inv hrsource
  let P : E₂ × ℝ → E₃ := fun z => surface.position z.1 z.2
  have hP : ContinuousAt P (s₀, 0) :=
    (surface.joint_smooth s₀ (a.parameterDomain_subset hs₀) 0 le_rfl).continuousAt
  have hiR : ContinuousAt (eR.symm : E₂ × ℝ → E₂ × ℝ) w₀ :=
    ((hirsmooth w₀ hrtarget).contDiffAt (eR.open_target.mem_nhds hrtarget)).continuousAt
  have hPR : ContinuousAt (fun w => P (eR.symm w)) w₀ := by
    have hlocal : ContinuousAt P (eR.symm w₀) := by
      simpa only [hrinv] using hP
    exact hlocal.comp hiR
  have hgcont : ContinuousAt (fun q => gradient a.f q 2) q₀ := by
    have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdg : DifferentiableAt ℝ (gradient a.f) q₀ :=
      (InnerProductSpace.toDual ℝ E₃).symm.toContinuousLinearMap.differentiableAt.comp q₀ hdf
    exact (PiLp.continuous_apply 2 _ 2).continuousAt.comp hdg.continuousAt
  have hgood : {q | q ∈ a.domain ∧ 0 < gradient a.f q 2} ∈ 𝓝 q₀ :=
    Filter.inter_mem (a.domain_open.mem_nhds (a.swept_mem s₀ hs₀ 0 ht₀))
      (hgcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hvertical))
  have hqin : {w | eQ.symm w ∈ a.domain ∧
      0 < gradient a.f (eQ.symm w) 2} ∈ 𝓝 w₀ := by
    change eQ.symm ⁻¹' {q | q ∈ a.domain ∧ 0 < gradient a.f q 2} ∈ 𝓝 w₀
    apply hiQ.continuousAt.preimage_mem_nhds
    simpa only [hqinv] using hgood
  have hrin : {w | P (eR.symm w) ∈ eQ.source} ∈ 𝓝 w₀ := by
    apply hPR.preimage_mem_nhds
    simpa only [hrinv] using eQ.open_source.mem_nhds hqsource
  have htime : {w : E₂ × ℝ | w.2 < a.timeRadius} ∈ 𝓝 w₀ := by
    have htbase : w₀.2 < a.timeRadius := a.timeRadius_pos
    exact (continuous_snd : Continuous (Prod.snd : E₂ × ℝ → ℝ)).continuousAt.preimage_mem_nhds
      (isOpen_Iio.mem_nhds htbase)
  obtain ⟨V, hV, hVopen, hwV⟩ := mem_nhds_iff.mp (hiQ.eventually (by norm_num))
  have hW : V ∩ eQ.target ∩ eR.target ∩
      {w | eQ.symm w ∈ a.domain ∧ 0 < gradient a.f (eQ.symm w) 2} ∩
      {w | P (eR.symm w) ∈ eQ.source} ∩
      {w : E₂ × ℝ | w.2 < a.timeRadius} ∈ 𝓝 w₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem (hVopen.mem_nhds hwV)
        (eQ.open_target.mem_nhds hqtarget)) (eR.open_target.mem_nhds hrtarget))
      hqin) hrin) htime
  obtain ⟨O, hOW, hOopen, hwO⟩ := mem_nhds_iff.mp hW
  have hinvcoords : ∀ w ∈ O,
      !₂[w.1 0, w.1 1, eQ.symm w 2] = eQ.symm w := by
    intro w hw
    have hh := congrArg Prod.fst (eQ.right_inv (hOW hw).1.1.1.1.2)
    change T (eQ.symm w) = w.1 at hh
    have hx := congrArg (fun v : E₂ => v 0) hh
    have hy := congrArg (fun v : E₂ => v 1) hh
    ext i
    fin_cases i
    · exact hx.symm
    · exact hy.symm
    · rfl
  let graph : ℝ → E₂ → ℝ := fun t x => eQ.symm (x, t) 2
  let g : SurfaceArrivalGraph a :=
    { domain := O
      domain_open := hOopen
      domain_nonempty := ⟨w₀, hwO⟩
      graph := graph
      smooth := by
        intro w hw
        have hlocal : ContDiffAt ℝ 2 (eQ.symm : E₂ × ℝ → E₃) w :=
          hV (hOW hw).1.1.1.1.1
        exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp w
          hlocal).contDiffWithinAt
      time_range := fun w hw => (hOW hw).2
      in_arrival_domain := by
        intro w hw
        change !₂[w.1 0, w.1 1, eQ.symm w 2] ∈ a.domain
        rw [hinvcoords w hw]
        exact (hOW hw).1.1.2.1
      on_surface := by
        intro w hw ht
        have hwr := (hOW hw).1.1.1.2
        refine ⟨(eR.symm w).1, hrparam w hwr, ?_⟩
        change surface.position (eR.symm w).1 w.2 = !₂[w.1 0, w.1 1, eQ.symm w 2]
        rw [hinvcoords w hw]
        have hsource : surface.position (eR.symm w).1 w.2 ∈ eQ.source := by
          have hh := (hOW hw).1.2
          change surface.position (eR.symm w).1 (eR.symm w).2 ∈ eQ.source at hh
          simpa only [hrtime w hwr] using hh
        exact (surfaceProjectedMotion_inverse_agreement a eR heR eQ
          (fun q => rfl) w hwr (hrparam w hwr) ⟨ht, (hOW hw).2⟩ hsource).symm
      arrival_identity := by
        intro w hw
        change a.f !₂[w.1 0, w.1 1, eQ.symm w 2] = w.2
        rw [hinvcoords w hw]
        exact congrArg Prod.snd (eQ.right_inv (hOW hw).1.1.1.1.2)
      vertical_positive := by
        intro w hw
        change 0 < gradient a.f !₂[w.1 0, w.1 1, eQ.symm w 2] 2
        rw [hinvcoords w hw]
        exact (hOW hw).1.1.2.2 }
  refine ⟨g, hwO, ?_⟩
  change eQ.symm w₀ 2 = q₀ 2
  rw [hqinv]

/-- The undivided graph chain identities; the vertical derivative is
positive by the graph orientation field. -/
lemma surfaceArrivalGraph_differentiation {F : ℝ → ℝ} {initial : E₂ → E₃}
    {surface : SurfaceNormalMotion F initial} {a : SurfaceArrivalTime surface}
    (g : SurfaceArrivalGraph a) (p : E₂ × ℝ) (hp : p ∈ g.domain) :
    let q : E₃ := !₂[p.1 0, p.1 1, g.graph p.2 p.1]
    (∀ i : Fin 2, gradient a.f q (Fin.castSucc i) +
      gradient a.f q 2 * gradient (g.graph p.2) p.1 i = 0) ∧
    gradient a.f q 2 * deriv (fun tau => g.graph tau p.1) p.2 = 1 := by
  have hreal (x y : ℝ) : inner ℝ x y = y * x := rfl
  let H : E₂ × ℝ → ℝ := fun z => g.graph z.2 z.1
  have hH : DifferentiableAt ℝ H p :=
    ((g.smooth p hp).contDiffAt (g.domain_open.mem_nhds hp)).differentiableAt (by norm_num)
  let R : Fin 3 → (E₂ × ℝ) →L[ℝ] ℝ :=
    ![(PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).comp (ContinuousLinearMap.fst ℝ E₂ ℝ),
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).comp (ContinuousLinearMap.fst ℝ E₂ ℝ),
      fderiv ℝ H p]
  let V : E₂ × ℝ → (Fin 3 → ℝ) := fun z => ![z.1 0, z.1 1, H z]
  have hV : HasFDerivAt V (ContinuousLinearMap.pi R) p := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.1 0).comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    · exact (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.1 1).comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    · exact hH.hasFDerivAt
  let Q : E₂ × ℝ → E₃ := fun z => !₂[z.1 0, z.1 1, H z]
  have hQ := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (V p)).comp p hV
  have hf := ((a.smooth _ (g.in_arrival_domain p hp)).contDiffAt
    (a.domain_open.mem_nhds (g.in_arrival_domain p hp))).differentiableAt (by norm_num)
  have heq : (fun z => a.f (Q z)) =ᶠ[𝓝 p] Prod.snd := by
    filter_upwards [g.domain_open.mem_nhds hp] with z hz
    exact g.arrival_identity z hz
  have hchain := (hf.hasFDerivAt.comp p hQ).unique
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).congr_of_eventuallyEq heq)
  have hid : ∀ z : E₂ × ℝ,
      gradient a.f (Q p) 0 * z.1 0 + gradient a.f (Q p) 1 * z.1 1 +
        gradient a.f (Q p) 2 * fderiv ℝ H p z = z.2 := by
    intro z
    have hh := congrArg (fun D : (E₂ × ℝ) →L[ℝ] ℝ => D z) hchain
    simpa [hf.hasGradientAt.fderiv_apply, PiLp.inner_apply, Fin.sum_univ_succ,
      R, Q, V, H, hreal, mul_comm, add_assoc] using hh
  have hsp : ∀ v : E₂, fderiv ℝ H p (v, 0) =
      inner ℝ (gradient (g.graph p.2) p.1) v := by
    intro v
    have hpre : HasFDerivAt (fun x : E₂ => (x, p.2))
        ((ContinuousLinearMap.id ℝ E₂).prod 0) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hh := hH.hasFDerivAt.comp p.1 hpre
    change HasFDerivAt (g.graph p.2) _ p.1 at hh
    have hd := hh.fderiv
    have hh' := congrArg (fun D : E₂ →L[ℝ] ℝ => D v) hd
    simpa [← hh.differentiableAt.hasGradientAt.fderiv_apply] using hh'.symm
  have htm : fderiv ℝ H p (0, 1) = deriv (fun tau => g.graph tau p.1) p.2 := by
    exact (hH.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm
  constructor
  · intro i
    have hh := hid ((EuclideanSpace.basisFun (Fin 2) ℝ) i, 0)
    rw [hsp] at hh
    fin_cases i <;>
      simpa [Q, H, PiLp.inner_apply, Fin.sum_univ_succ, EuclideanSpace.basisFun_apply, hreal,
        mul_comm, add_assoc] using hh
  · have hh := hid (0, 1)
    simpa [Q, H, htm] using hh

/-- The positive-root graph law, with the same geometric curvature used by
the motion. Neither an eikonal identity nor this equation is a hypothesis. -/
lemma surfaceArrivalGraph_equation {F : ℝ → ℝ} {initial : E₂ → E₃}
    {surface : SurfaceNormalMotion F initial} {a : SurfaceArrivalTime surface}
    (g : SurfaceArrivalGraph a) (p : E₂ × ℝ) (hp : p ∈ g.domain) (ht : 0 ≤ p.2) :
    SurfaceGraphEquationAt F g.graph p.1 p.2
      (surface.curvatureChoice.expression a.f !₂[p.1 0, p.1 1, g.graph p.2 p.1]) := by
  let q : E₃ := !₂[p.1 0, p.1 1, g.graph p.2 p.1]
  have hgp : ContDiffAt ℝ 2 (fun z : E₂ × ℝ => g.graph z.2 z.1) p :=
    (g.smooth p hp).contDiffAt (g.domain_open.mem_nhds hp)
  have hspace : ContDiffAt ℝ 2 (g.graph p.2) p.1 := by
    have hpre : ContDiffAt ℝ 2 (fun x : E₂ => (x, p.2)) p.1 :=
      contDiffAt_id.prodMk contDiffAt_const
    have hh := hgp.comp p.1 hpre
    exact hh
  have htime : DifferentiableAt ℝ (fun tau => g.graph tau p.1) p.2 := by
    have hpre : ContDiffAt ℝ 2 (fun tau : ℝ => (p.1, tau)) p.2 :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hgp.comp p.2 hpre).differentiableAt (by norm_num)
  refine ⟨hspace, htime, ?_⟩
  obtain ⟨s, hs, hx⟩ := g.on_surface p hp ht
  have ht' : p.2 ∈ Set.Ico 0 a.timeRadius := ⟨ht, g.time_range p hp⟩
  have he := (surfaceArrival_equation a s hs p.2 ht').equation
  rw [hx] at he
  have hc := surface.speed_positive s (a.parameterDomain_subset hs) p.2 ht
  rw [surfaceArrival_curvature a s hs p.2 ht', hx] at hc
  obtain ⟨hspatial, htemporal⟩ := surfaceArrivalGraph_differentiation g p hp
  have hx0 := hspatial 0
  have hx1 := hspatial 1
  have hd := g.vertical_positive p hp
  let d := gradient a.f q 2
  let u := gradient (g.graph p.2) p.1 0
  let v := gradient (g.graph p.2) p.1 1
  let c := F (surface.curvatureChoice.expression a.f q)
  let dt := deriv (fun tau => g.graph tau p.1) p.2
  change 0 < d at hd
  change 0 < c at hc
  change d * dt = 1 at htemporal
  change gradient a.f q 0 + d * u = 0 at hx0
  change gradient a.f q 1 + d * v = 0 at hx1
  have hx0' : gradient a.f q 0 = -d * u := by linarith
  have hx1' : gradient a.f q 1 = -d * v := by linarith
  change c ^ 2 * ((gradient a.f q 0)^2 + (gradient a.f q 1)^2 + d^2) = 1 at he
  rw [hx0', hx1'] at he
  have he' : d ^ 2 * (c ^ 2 * (1 + u ^ 2 + v ^ 2)) = 1 := by nlinarith only [he]
  have hdt : d ^ 2 * dt ^ 2 = 1 := by
    calc
      d ^ 2 * dt ^ 2 = (d * dt) ^ 2 := by ring
      _ = 1 := by rw [htemporal]; norm_num
  have hsquare : c ^ 2 * (1 + u ^ 2 + v ^ 2) = dt ^ 2 :=
    (mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hd))) (he'.trans hdt.symm)
  have hdtpos : 0 < dt := (mul_pos_iff_of_pos_left hd).mp (by rw [htemporal]; norm_num)
  have hroot : (c * Real.sqrt (1 + u ^ 2 + v ^ 2)) ^ 2 = dt ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsquare
  have hnonneg : 0 ≤ c * Real.sqrt (1 + u ^ 2 + v ^ 2) := by positivity
  change dt - c * Real.sqrt (1 + u ^ 2 + v ^ 2) = 0
  nlinarith

/-- Prerequisite `corrected-initial-front`, Lipschitz bound. -/
lemma higherDimensionalInitialValue_lipschitz {n : ℕ}
    (region : Set (EuclideanSpace ℝ (Fin n))) (hne : region.Nonempty)
    (hcne : regionᶜ.Nonempty) :
    LipschitzWith 2 (higherDimensionalInitialValue region hne hcne) := by
  have h₀ : LipschitzWith 0 (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)) :=
    LipschitzWith.const 1
  have h₁ := h₀.add (Metric.lipschitz_infDist_pt (s := regionᶜ))
  have h₂ := Metric.lipschitz_infDist_pt (s := region)
  change LipschitzWith 2 (fun p => 1 + Metric.infDist p regionᶜ - Metric.infDist p region)
  convert h₁.sub h₂ using 1 <;> norm_num

/-- Interior sign of the corrected signed-distance datum. -/
lemma higherDimensionalInitialValue_inside {n : ℕ}
    (region : Set (EuclideanSpace ℝ (Fin n))) (hne : region.Nonempty)
    (hcne : regionᶜ.Nonempty) (hopen : IsOpen region)
    (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ region) :
    1 < higherDimensionalInitialValue region hne hcne p := by
  have hz := Metric.infDist_zero_of_mem hp
  have hpos : 0 < Metric.infDist p regionᶜ :=
    (hopen.isClosed_compl.notMem_iff_infDist_pos hcne).mp (by simpa using hp)
  simp only [higherDimensionalInitialValue, distanceToSet, hz, sub_zero]
  linarith

/-- Strict exterior sign, excluding the boundary. -/
lemma higherDimensionalInitialValue_outside {n : ℕ}
    (region : Set (EuclideanSpace ℝ (Fin n))) (hne : region.Nonempty)
    (hcne : regionᶜ.Nonempty) (p : EuclideanSpace ℝ (Fin n))
    (hp : p ∉ closure region) :
    higherDimensionalInitialValue region hne hcne p < 1 := by
  have hp' : p ∈ regionᶜ := fun h => hp (subset_closure h)
  have hz := Metric.infDist_zero_of_mem hp'
  have hpos := (Metric.infDist_pos_iff_notMem_closure hne).mp hp
  simp only [higherDimensionalInitialValue, distanceToSet, hz, add_zero]
  linarith

/-- The distinguished initial level is exactly the boundary. -/
lemma higherDimensionalInitialValue_level {n : ℕ}
    (region : Set (EuclideanSpace ℝ (Fin n))) (hne : region.Nonempty)
    (hcne : regionᶜ.Nonempty) (hopen : IsOpen region) :
    {p | higherDimensionalInitialValue region hne hcne p = 1} = frontier region := by
  ext p
  constructor
  · intro hp
    have hcl : p ∈ closure region := by
      by_contra hn
      have := higherDimensionalInitialValue_outside region hne hcne p hn
      change higherDimensionalInitialValue region hne hcne p = 1 at hp
      linarith
    have hnot : p ∉ region := by
      intro hi
      have := higherDimensionalInitialValue_inside region hne hcne hopen p hi
      change higherDimensionalInitialValue region hne hcne p = 1 at hp
      linarith
    rw [frontier, hopen.interior_eq]
    exact ⟨hcl, hnot⟩
  · intro hp
    have hcl : p ∈ closure region := frontier_subset_closure hp
    have hcomp : p ∈ regionᶜ := by
      simpa [frontier, hopen.interior_eq] using hp.2
    change higherDimensionalInitialValue region hne hcne p = 1
    simp [higherDimensionalInitialValue, distanceToSet,
      Metric.infDist_zero_of_mem_closure hcl, Metric.infDist_zero_of_mem hcomp]

end OsherSethian1988
