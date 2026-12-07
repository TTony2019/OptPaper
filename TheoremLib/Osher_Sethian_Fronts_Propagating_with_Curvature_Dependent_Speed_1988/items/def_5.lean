import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_2
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_4
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.ext_thm_1

/-!
# Local graph Hamilton--Jacobi equations

Graphs use time first, space second, as in `ext_thm_1`: `graph t x` is the
paper's `Upsilon(x,t)`. The open patch is a subset of `(time,space)`.
The equations below are predicates defining classical local solutions, not
assertions that every moving curve satisfies them. `HasDerivAt` witnesses
prevent totalized derivatives from accepting nondifferentiable functions.

There is a source contradiction between (2.8) and (2.9). For `u = Upsilon_x`,
the viscosity term in (2.8) simplifies to `eps * u_x / (1 + u^2)`.
Differentiating therefore gives `eps * partial_x (u_x / (1 + u^2))`, whereas
(2.9) prints `eps * partial_x (G(u)^2 * u_x)` with `G(u)^2 = 1 + u^2`.
Both printed equations are recorded separately; their claimed derivation is
not asserted or silently corrected. Differentiating a classical graph equation
also requires regularity beyond the second derivatives appearing in (2.8).

The incoming-shock and corner criteria are reused from `ext_thm_1` as
`CharacteristicsEnterShock` and
`GraphCornersSatisfyIncomingCharacteristicCriterion`. The viscosity-selection
claim belongs to the restricted traveling-profile theorem
`vanishingViscosityEntropyCriterion`. This file does not certify that imported claim
or identify it with the reciprocal-slope inequalities printed in `def_4`.

Finally, writing a level set locally as a graph requires a nonvertical chart;
the eikonal equation alone does not choose a sign for `f_y` or the speed.
The positive-root branch of (2.8) is recorded literally below. No existence of
such a chart, or derivation of that branch from the dependency's unresolved
normal/speed conventions, is asserted.
-/

noncomputable section

namespace OsherSethian1988

/-- A smooth local section of the moving curve represented as `y = graph t x`,
and lying on the arrival-time level set `a.f (x, graph t x) = t`.
This packages a chosen chart; it does not claim that one fixed coordinate
direction is a graph direction at every point of the curve. -/
structure LocalArrivalGraph (c : PlanarMovingCurveSetting) {s₀ : ℝ}
    (a : LocalArrivalTime c s₀) where
  domain : Set (ℝ × ℝ)
  domain_open : IsOpen domain
  domain_nonempty : domain.Nonempty
  graph : ℝ → ℝ → ℝ
  smooth : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => graph p.1 p.2) domain
  time_range : ∀ p ∈ domain, p.1 ∈ Set.Ico 0 a.timeRadius
  in_arrival_domain : ∀ p ∈ domain, (p.2, graph p.1 p.2) ∈ a.domain
  on_curve : ∀ p ∈ domain, !₂[p.2, graph p.1 p.2] ∈ c.γ p.1
  arrival_identity : ∀ p ∈ domain, a.f (p.2, graph p.1 p.2) = p.1

/-- The arrival-time eikonal equation used in the paragraph, restricted to a
chosen graph patch. The Cartesian curvature is the dependency's expression;
its geometric identification uses the extra hypotheses stated in `def_2`.
No sign of the square root is inferred from this squared equation. -/
structure LocalGraphEikonalEquation (c : PlanarMovingCurveSetting)
    {s₀ : ℝ} (a : LocalArrivalTime c s₀) (g : LocalArrivalGraph c a) : Prop where
  x_derivative : ∀ p ∈ g.domain,
    HasDerivAt (fun x => a.f (x, g.graph p.1 p.2))
      (deriv (fun x => a.f (x, g.graph p.1 p.2)) p.2) p.2
  y_derivative : ∀ p ∈ g.domain,
    HasDerivAt (fun y => a.f (p.2, y))
      (deriv (fun y => a.f (p.2, y)) (g.graph p.1 p.2)) (g.graph p.1 p.2)
  speed_nonzero : ∀ p ∈ g.domain,
    c.speed (arrivalTimeCurvature a.f (p.2, g.graph p.1 p.2)) ≠ 0
  equation : ∀ p ∈ g.domain,
    (deriv (fun x => a.f (x, g.graph p.1 p.2)) p.2) ^ 2 +
        (deriv (fun y => a.f (p.2, y)) (g.graph p.1 p.2)) ^ 2 =
      1 / (c.speed (arrivalTimeCurvature a.f (p.2, g.graph p.1 p.2))) ^ 2

/-- The Hamiltonian of the literal positive-root equation (2.8).
Here `p = Upsilon_x` and `q = Upsilon_xx`; the equation is
`Upsilon_t + viscousGraphHamiltonian eps p q = 0`. -/
def viscousGraphHamiltonian (eps p q : ℝ) : ℝ :=
  -(1 + eps * q / Real.rpow (1 + p ^ 2) (3 / 2 : ℝ)) * Real.sqrt (1 + p ^ 2)

/-- The general curvature-speed Hamiltonian in (2.10), using exactly the
printed graph curvature `-q / (1 + p^2)^(3/2)`. -/
def curvatureSpeedGraphHamiltonian (F : ℝ → ℝ) (p q : ℝ) : ℝ :=
  -F (-q / Real.rpow (1 + p ^ 2) (3 / 2 : ℝ)) * Real.sqrt (1 + p ^ 2)

/-- Classical local solutions of a graph equation `graph_t + H(graph_x,
graph_xx) = 0`. Taking `H = viscousGraphHamiltonian eps` gives (2.8) and
its displayed zero-residual rewrite. Taking
`H = curvatureSpeedGraphHamiltonian F` gives (2.10).
For a chosen local arrival graph, use `D = g.domain` and `graph = g.graph`. -/
structure SecondOrderGraphEquationOn (D : Set (ℝ × ℝ))
    (graph : ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ) : Prop where
  spatial_derivative : ∀ t x, (t, x) ∈ D →
    HasDerivAt (graph t) (deriv (graph t) x) x
  spatial_second_derivative : ∀ t x, (t, x) ∈ D →
    HasDerivAt (fun y => deriv (graph t) y)
      (deriv (fun y => deriv (graph t) y) x) x
  time_derivative : ∀ t x, (t, x) ∈ D →
    HasDerivAt (fun tau => graph tau x) (deriv (fun tau => graph tau x) t) t
  equation : ∀ t x, (t, x) ∈ D →
    deriv (fun tau => graph tau x) t +
      H (deriv (graph t) x) (deriv (fun y => deriv (graph t) y) x) = 0

/-- The two speed conditions stated after (2.10). Existence of `F'(0)` is
explicit, so the derivative is a genuine derivative, not a default value. -/
structure NondegenerateGraphSpeed (F : ℝ → ℝ) : Prop where
  value_nonzero : F 0 ≠ 0
  derivative_exists : HasDerivAt F (deriv F 0) 0
  derivative_nonzero : deriv F 0 ≠ 0

/-- Identify the norm of the Euclidean vector `(1,x)` with the graph integrand.
The finite-sum norm formula is `EuclideanSpace.norm_eq`. -/
lemma graphFluxVector_norm (x : ℝ) :
    ‖(!₂[(1 : ℝ), x] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (1 + x ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- The embedding `x ↦ (1,x)` preserves affine combinations of total weight one.
Together with `graphFluxVector_norm` and `convexOn_norm`, this supplies the
coordinate prerequisites for the flux concavity proof. -/
lemma graphFluxVector_affine (x y a b : ℝ) (hab : a + b = 1) :
    (!₂[(1 : ℝ), a * x + b * y] : EuclideanSpace ℝ (Fin 2)) =
      a • (!₂[(1 : ℝ), x] : EuclideanSpace ℝ (Fin 2)) +
        b • (!₂[(1 : ℝ), y] : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [hab]

/-- The concavity claim for the canonical flux `G(u) = -sqrt(1+u^2)`.
The flux itself is reused without a paper-local alias. -/
theorem concaveGraphFlux_concave : ConcaveOn ℝ Set.univ concaveGraphFlux := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := (convexOn_norm
    (convex_univ : Convex ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))).2
      (x := (!₂[(1 : ℝ), x] : EuclideanSpace ℝ (Fin 2))) (Set.mem_univ _)
      (y := (!₂[(1 : ℝ), y] : EuclideanSpace ℝ (Fin 2))) (Set.mem_univ _)
      ha hb hab
  rw [← graphFluxVector_affine x y a b hab,
    graphFluxVector_norm, graphFluxVector_norm, graphFluxVector_norm] at h
  simpa only [concaveGraphFlux, smul_eq_mul, mul_neg, neg_add] using neg_le_neg h

/-- The literal local slope equation (2.9), together with `u = graph_x`.
This local derivative-witness interface is needed because the imported
`IsViscousConcaveGraphSolution` quantifies globally and uses totalized
derivatives without witnesses. No implication from (2.8) is asserted.
At `eps = 0` diffusion derivatives are unnecessary. -/
structure PrintedLocalGraphSlopeEquation (D : Set (ℝ × ℝ))
    (graph u : ℝ → ℝ → ℝ) (eps : ℝ) : Prop where
  graph_slope : ∀ t x, (t, x) ∈ D → HasDerivAt (graph t) (u t x) x
  slope_spatial_derivative : eps ≠ 0 → ∀ t x, (t, x) ∈ D →
    HasDerivAt (u t) (deriv (u t) x) x
  flux_derivative : ∀ t x, (t, x) ∈ D →
    HasDerivAt (fun y => concaveGraphFlux (u t y))
      (deriv (fun y => concaveGraphFlux (u t y)) x) x
  diffusion_derivative : eps ≠ 0 → ∀ t x, (t, x) ∈ D →
    HasDerivAt (fun y => concaveGraphFlux (u t y) ^ 2 * deriv (u t) y)
      (deriv (fun y => concaveGraphFlux (u t y) ^ 2 * deriv (u t) y) x) x
  equation : ∀ t x, (t, x) ∈ D →
    HasDerivAt (fun tau => u tau x)
      (eps * deriv (fun y => concaveGraphFlux (u t y) ^ 2 * deriv (u t) y) x -
        deriv (fun y => concaveGraphFlux (u t y)) x) t

end OsherSethian1988
