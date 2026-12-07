import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_2

/-!
# Level-set Hamilton--Jacobi formulation

The initial front is the level `1`, with larger values in the burnt interior.
"Outside" excludes the boundary, so it is the complement of the closure.
Time is nonnegative, as in `PlanarMovingCurveSetting`.

The implicit arrival-time relation below is for one fixed level `C`. It does
not assert that the same arrival time has every possible level value. For the
physical front represented by `LocalArrivalTime`, that level is `1`.

Statement limitations: Lipschitz continuity alone does not give the classical
second derivatives or justify division by the time derivative. The derivative
identities therefore state their differentiability and nonzero-denominator
conditions explicitly. The formulation records (2.11) at regular classical
points; the supplied item gives no weak/viscosity interpretation at singular
points. No existence or merger theorem is asserted. Nor is (2.11) claimed to
follow from the dependency's motion laws: their documented normal-sign
discrepancy remains unresolved, and the referenced Eq. (2.2) is not supplied
as an arrival-time equation in the dependency interface.
-/

namespace OsherSethian1988

/-- Lipschitz space-time encoding of the initial burnt region at level `1`.
The three sign conditions distinguish interior, exterior, and boundary. -/
structure LevelSetInitialData (c : PlanarMovingCurveSetting)
    (phi : (ℝ × ℝ) → ℝ → ℝ) : Prop where
  lipschitz : ∃ L : NNReal,
    LipschitzOnWith L (fun z : (ℝ × ℝ) × ℝ => phi z.1 z.2)
      {z | 0 ≤ z.2}
  inside : ∀ p ∈ c.interior 0, 1 < phi (p 0, p 1) 0
  outside : ∀ p, p ∉ closure (c.interior 0) → phi (p 0, p 1) 0 < 1
  boundary : ∀ p ∈ frontier (c.interior 0), phi (p 0, p 1) 0 = 1

/-- The graph of this local arrival time lies in one fixed space-time level.
The constant is a parameter, not universally quantified inside the predicate. -/
def IsArrivalTimeLevel {c : PlanarMovingCurveSetting} {s₀ : ℝ}
    (a : LocalArrivalTime c s₀)
    (phi : (ℝ × ℝ) → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ p ∈ a.domain, phi p (a.f p) = C

/-- Prerequisite `undivided-implicit-identities`, x component. The graph
chain rule needs no nonvanishing time derivative before division. -/
lemma arrivalTimeLevel_undivided_x {c : PlanarMovingCurveSetting} {s₀ : ℝ}
    (a : LocalArrivalTime c s₀) (phi : (ℝ × ℝ) → ℝ → ℝ) (C : ℝ)
    (hlevel : IsArrivalTimeLevel a phi C) (p : ℝ × ℝ) (hp : p ∈ a.domain)
    (hphi : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × ℝ => phi z.1 z.2)
      (p, a.f p)) :
    deriv (fun x => phi (x, p.2) (a.f p)) p.1 +
      deriv (phi p) (a.f p) * deriv (fun x => a.f (x, p.2)) p.1 = 0 := by
  have hf : DifferentiableAt ℝ a.f p :=
    (a.smooth.contDiffAt (a.domain_open.mem_nhds hp)).differentiableAt (by norm_num)
  let D := fderiv ℝ (fun z : (ℝ × ℝ) × ℝ => phi z.1 z.2) (p, a.f p)
  let v := fderiv ℝ a.f p (1, 0)
  have hD : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => phi z.1 z.2) D
      (p, a.f p) := hphi.hasFDerivAt
  have hi : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hfx : HasDerivAt (fun x => a.f (x, p.2)) v p.1 :=
    hf.hasFDerivAt.comp_hasDerivAt p.1 hi
  have hx : HasDerivAt (fun x => phi (x, p.2) (a.f p)) (D ((1, 0), 0)) p.1 := by
    simpa only [Function.comp_def] using hD.comp_hasDerivAt p.1
      (hi.prodMk (hasDerivAt_const p.1 (a.f p)))
  have ht : HasDerivAt (phi p) (D ((0, 0), 1)) (a.f p) :=
    hD.comp_hasDerivAt (a.f p)
      ((hasDerivAt_const (a.f p) p).prodMk (hasDerivAt_id (a.f p)))
  have hg : HasDerivAt (fun x => phi (x, p.2) (a.f (x, p.2)))
      (D ((1, 0), v)) p.1 := by
    simpa only [Function.comp_def] using hD.comp_hasDerivAt p.1 (hi.prodMk hfx)
  have hz : HasDerivAt (fun x => phi (x, p.2) (a.f (x, p.2))) 0 p.1 :=
    (hasDerivAt_const p.1 C).congr_of_eventuallyEq (by
      filter_upwards [hi.continuousAt.preimage_mem_nhds (a.domain_open.mem_nhds hp)]
        with x hxmem
      exact hlevel (x, p.2) hxmem)
  have hsplit : D ((1, 0), v) = D ((1, 0), 0) + D ((0, 0), 1) * v := by
    calc
      _ = D (((1, 0), 0) + v • ((0, 0), 1)) := by congr 1; ext <;> simp
      _ = _ := by rw [map_add, map_smul]; simp only [smul_eq_mul]; ring
  rw [hx.deriv, ht.deriv, hfx.deriv]
  exact hsplit.symm.trans (hg.unique hz)

/-- Prerequisite `undivided-implicit-identities`, y component, before
division by the time derivative. -/
lemma arrivalTimeLevel_undivided_y {c : PlanarMovingCurveSetting} {s₀ : ℝ}
    (a : LocalArrivalTime c s₀) (phi : (ℝ × ℝ) → ℝ → ℝ) (C : ℝ)
    (hlevel : IsArrivalTimeLevel a phi C) (p : ℝ × ℝ) (hp : p ∈ a.domain)
    (hphi : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × ℝ => phi z.1 z.2)
      (p, a.f p)) :
    deriv (fun y => phi (p.1, y) (a.f p)) p.2 +
      deriv (phi p) (a.f p) * deriv (fun y => a.f (p.1, y)) p.2 = 0 := by
  have hf : DifferentiableAt ℝ a.f p :=
    (a.smooth.contDiffAt (a.domain_open.mem_nhds hp)).differentiableAt (by norm_num)
  let D := fderiv ℝ (fun z : (ℝ × ℝ) × ℝ => phi z.1 z.2) (p, a.f p)
  let v := fderiv ℝ a.f p (0, 1)
  have hD : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => phi z.1 z.2) D
      (p, a.f p) := hphi.hasFDerivAt
  have hi : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hfy : HasDerivAt (fun y => a.f (p.1, y)) v p.2 :=
    hf.hasFDerivAt.comp_hasDerivAt p.2 hi
  have hy : HasDerivAt (fun y => phi (p.1, y) (a.f p)) (D ((0, 1), 0)) p.2 := by
    simpa only [Function.comp_def] using hD.comp_hasDerivAt p.2
      (hi.prodMk (hasDerivAt_const p.2 (a.f p)))
  have ht : HasDerivAt (phi p) (D ((0, 0), 1)) (a.f p) :=
    hD.comp_hasDerivAt (a.f p)
      ((hasDerivAt_const (a.f p) p).prodMk (hasDerivAt_id (a.f p)))
  have hg : HasDerivAt (fun y => phi (p.1, y) (a.f (p.1, y)))
      (D ((0, 1), v)) p.2 := by
    simpa only [Function.comp_def] using hD.comp_hasDerivAt p.2 (hi.prodMk hfy)
  have hz : HasDerivAt (fun y => phi (p.1, y) (a.f (p.1, y))) 0 p.2 :=
    (hasDerivAt_const p.2 C).congr_of_eventuallyEq (by
      filter_upwards [hi.continuousAt.preimage_mem_nhds (a.domain_open.mem_nhds hp)]
        with y hymem
      exact hlevel (p.1, y) hymem)
  have hsplit : D ((0, 1), v) = D ((0, 1), 0) + D ((0, 0), 1) * v := by
    calc
      _ = D (((0, 1), 0) + v • ((0, 0), 1)) := by congr 1; ext <;> simp
      _ = _ := by rw [map_add, map_smul]; simp only [smul_eq_mul]; ring
  rw [hy.deriv, ht.deriv, hfy.deriv]
  exact hsplit.symm.trans (hg.unique hz)

/-- Implicit differentiation in `x`, at a point where division by `phi_t`
is meaningful. The arrival time's `C²` regularity comes from `a.smooth`. -/
theorem arrivalTimeLevel_deriv_x {c : PlanarMovingCurveSetting} {s₀ : ℝ}
    (a : LocalArrivalTime c s₀) (phi : (ℝ × ℝ) → ℝ → ℝ) (C : ℝ)
    (hlevel : IsArrivalTimeLevel a phi C) (p : ℝ × ℝ) (hp : p ∈ a.domain)
    (hphi : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × ℝ => phi z.1 z.2)
      (p, a.f p))
    (ht : deriv (phi p) (a.f p) ≠ 0) :
    deriv (fun x => a.f (x, p.2)) p.1 =
      -deriv (fun x => phi (x, p.2) (a.f p)) p.1 /
        deriv (phi p) (a.f p) := by
  apply (eq_div_iff ht).2
  have h := arrivalTimeLevel_undivided_x a phi C hlevel p hp hphi
  linarith

/-- Implicit differentiation in `y`, with the same regularity conditions. -/
theorem arrivalTimeLevel_deriv_y {c : PlanarMovingCurveSetting} {s₀ : ℝ}
    (a : LocalArrivalTime c s₀) (phi : (ℝ × ℝ) → ℝ → ℝ) (C : ℝ)
    (hlevel : IsArrivalTimeLevel a phi C) (p : ℝ × ℝ) (hp : p ∈ a.domain)
    (hphi : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × ℝ => phi z.1 z.2)
      (p, a.f p))
    (ht : deriv (phi p) (a.f p) ≠ 0) :
    deriv (fun y => a.f (p.1, y)) p.2 =
      -deriv (fun y => phi (p.1, y) (a.f p)) p.2 /
        deriv (phi p) (a.f p) := by
  apply (eq_div_iff ht).2
  have h := arrivalTimeLevel_undivided_y a phi C hlevel p hp hphi
  linarith

/-- Curvature for an encoding positive on the inside:
`-(phi_xx phi_y² - 2 phi_xy phi_x phi_y + phi_yy phi_x²) /
  (phi_x² + phi_y²)^(3/2)`.
This reuses the dependency's Cartesian expression with the required minus sign.
Its geometric interpretation is classical only where the gradient is nonzero. -/
noncomputable def levelSetCurvature (phi : (ℝ × ℝ) → ℝ → ℝ)
    (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  -arrivalTimeCurvature (fun q => phi q t) p

/-- The displayed outward-propagation equation (2.11), as a scalar equation.
`ClassicalLevelSetHamiltonJacobiAt` below records when its derivatives have
their classical meaning rather than merely their totalized Lean values. -/
def levelSetHamiltonJacobiEquationAt (c : PlanarMovingCurveSetting)
    (phi : (ℝ × ℝ) → ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) : Prop :=
  deriv (phi p) t - c.speed (levelSetCurvature phi p t) *
    Real.sqrt ((deriv (fun x => phi (x, p.2) t) p.1) ^ 2 +
      (deriv (fun y => phi (p.1, y) t) p.2) ^ 2) = 0

/-- Classical satisfaction of (2.11) at a regular point. These are local
regularity requirements, not a claim that every Lipschitz function is `C²`. -/
structure ClassicalLevelSetHamiltonJacobiAt (c : PlanarMovingCurveSetting)
    (phi : (ℝ × ℝ) → ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ) : Prop where
  spatial_smooth : ContDiffAt ℝ 2 (fun q => phi q t) p
  time_differentiable : DifferentiableAt ℝ (phi p) t
  spatial_regular :
    (deriv (fun x => phi (x, p.2) t) p.1) ^ 2 +
      (deriv (fun y => phi (p.1, y) t) p.2) ^ 2 ≠ 0
  equation : levelSetHamiltonJacobiEquationAt c phi p t

/-- The squared speed identity displayed before (2.11).
Here it is a consequence of the outward equation. Derivation from the arrival
time instead requires the missing Eq. (2.2) interface noted above. -/
theorem levelSetHamiltonJacobiEquationAt_squared (c : PlanarMovingCurveSetting)
    (phi : (ℝ × ℝ) → ℝ → ℝ) (p : ℝ × ℝ) (t : ℝ)
    (h : levelSetHamiltonJacobiEquationAt c phi p t) :
    (c.speed (levelSetCurvature phi p t)) ^ 2 *
      ((deriv (fun x => phi (x, p.2) t) p.1) ^ 2 +
        (deriv (fun y => phi (p.1, y) t) p.2) ^ 2) =
      (deriv (phi p) t) ^ 2 := by
  have hnonneg : 0 ≤ (deriv (fun x => phi (x, p.2) t) p.1) ^ 2 +
      (deriv (fun y => phi (p.1, y) t) p.2) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have heq := sub_eq_zero.mp h
  rw [heq, mul_pow, Real.sq_sqrt hnonneg]

end OsherSethian1988
