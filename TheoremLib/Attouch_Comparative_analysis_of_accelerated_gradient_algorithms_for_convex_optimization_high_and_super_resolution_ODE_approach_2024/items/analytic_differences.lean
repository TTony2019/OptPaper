import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.analytic_taylor


open Filter Asymptotics
open scoped Topology
namespace Comparative2024
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def centeredDifference (X : ℝ → H) (t h : ℝ) : H :=
  (h^2)⁻¹ • (X (t+h)-(2 : ℝ) • X t+X (t-h))
noncomputable def backwardDifference (X : ℝ → H) (t h : ℝ) : H :=
  h⁻¹ • (X t-X (t-h))

/-- The finite-difference expansions needed for super-resolution have genuine
Peano remainders at zero, on both sides of the step parameter. -/
theorem difference_expansions (X : ℝ → H) (t : ℝ) (hX : ContDiff ℝ 4 X) :
    ((fun h => centeredDifference X t h-(deriv (deriv X) t+
      (h^2/12) • iteratedDeriv 4 X t)) =o[𝓝[≠] (0 : ℝ)] (fun h => h^2)) ∧
    ((fun h => backwardDifference X t h-(deriv X t-(h/2) • deriv (deriv X) t+
      (h^2/6) • iteratedDeriv 3 X t)) =o[𝓝[≠] (0 : ℝ)] (fun h => h^2)) := by
  let v := deriv X t
  let a := deriv (deriv X) t
  let b := iteratedDeriv 3 X t
  let d := iteratedDeriv 4 X t
  let P : ℝ → H := fun h => X t+h • v+(h^2/2) • a+(h^3/6) • b+(h^4/24) • d
  let Q : ℝ → H := fun h => X t+h • v+(h^2/2) • a+(h^3/6) • b
  have ha : iteratedDeriv 2 X = deriv (deriv X) := by
    change iteratedDeriv (1+1) X = _
    rw [iteratedDeriv_succ,iteratedDeriv_one]
  have hQ (h : ℝ) : taylorWithinEval X 3 Set.univ t (t+h) = Q h := by
    rw [taylorWithinEval_succ X 2,taylorWithinEval_succ X 1,
      taylorWithinEval_succ X 0,taylor_within_zero_eval]
    norm_num [Q,v,a,b,Nat.factorial,iteratedDerivWithin_univ,iteratedDeriv_one,ha]
    module
  have hP (h : ℝ) : taylorWithinEval X 4 Set.univ t (t+h) = P h := by
    rw [taylorWithinEval_succ X 3,hQ]
    norm_num [P,Q,d,Nat.factorial,iteratedDerivWithin_univ]
    module
  have hp : Tendsto (fun h : ℝ => t+h) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ)
  have hm : Tendsto (fun h : ℝ => t+ -h) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const.add continuous_neg).tendsto (0 : ℝ)
  have hplus : (fun h => X (t+h)-P h) =o[𝓝 (0 : ℝ)] (fun h => h^4) := by
    refine ((taylor_isLittleO_univ (x₀ := t) hX).comp_tendsto hp).congr ?_ ?_
    · intro h; dsimp only [Function.comp_apply]; rw [hP]
    · intro h; simp
  have hminus : (fun h => X (t+ -h)-P (-h)) =o[𝓝 (0 : ℝ)] (fun h => h^4) := by
    refine ((taylor_isLittleO_univ (x₀ := t) hX).comp_tendsto hm).congr ?_ ?_
    · intro h; dsimp only [Function.comp_apply]; rw [hP]
    · intro h; dsimp only [Function.comp_apply]; ring
  have hthird : (fun h => X (t+ -h)-Q (-h)) =o[𝓝 (0 : ℝ)] (fun h => h^3) := by
    apply IsLittleO.of_neg_right
    refine ((taylor_isLittleO_univ (x₀ := t) (n := 3) (hX.of_le (by norm_num))).comp_tendsto hm).congr ?_ ?_
    · intro h; dsimp only [Function.comp_apply]; rw [hQ]
    · intro h; dsimp only [Function.comp_apply]; ring
  have hn : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hh
  constructor
  · have h := (isBigO_refl (fun h : ℝ => (h^2)⁻¹) (𝓝[≠] 0)).smul_isLittleO
      ((hplus.add hminus).mono nhdsWithin_le_nhds)
    apply h.congr'
    · filter_upwards [hn] with h hh
      have he : X (t+h)-P h+(X (t+ -h)-P (-h)) =
          X (t+h)-(2 : ℝ) • X t+X (t-h)-h^2 • a-(h^4/12) • d := by
        simp only [P,sub_eq_add_neg]
        module
      rw [he]
      dsimp [centeredDifference]
      have hcoef : (h^2)⁻¹*(h^4/12)=h^2/12 := by field_simp
      rw [smul_sub,smul_sub,smul_smul,smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 hh),one_smul,hcoef]
      dsimp [a,d]
      abel
    · filter_upwards [hn] with h hh
      change (h^2)⁻¹*h^4=h^2
      field_simp
  · have h := (isBigO_refl (fun h : ℝ => h⁻¹) (𝓝[≠] 0)).smul_isLittleO
      (hthird.neg_left.mono nhdsWithin_le_nhds)
    apply h.congr'
    · filter_upwards [hn] with h hh
      have he : -(X (t+ -h)-Q (-h)) =
          X t-X (t-h)-h • v+(h^2/2) • a-(h^3/6) • b := by
        simp only [Q,sub_eq_add_neg]
        module
      rw [he]
      dsimp [backwardDifference]
      have h2 : h⁻¹*(h^2/2)=h/2 := by field_simp
      have h3 : h⁻¹*(h^3/6)=h^2/6 := by field_simp
      rw [smul_sub,smul_add,smul_sub,smul_smul,smul_smul,smul_smul,
        inv_mul_cancel₀ hh,one_smul,h2,h3]
      module
    · filter_upwards [hn] with h hh
      change h⁻¹*h^3=h^2
      field_simp
end Comparative2024
