import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_lem_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_2

namespace BurkeQian

/-- The local update fixes the identity for exact identity secants, including
the zero secant and the branch without positive curvature. -/
private lemma bfgsUpdate_identity_secant {n : ℕ} (v : Fin n → ℝ) :
    bfgsUpdate (1 : Matrix (Fin n) (Fin n) ℝ) v v = 1 := by
  simp [bfgsUpdate, Matrix.one_mulVec]
  intro _
  ext i j
  simp [BurkeQian.outer]

/-- The identity-update invariant, proved using
`bfgsUpdate_identity_secant`, `alg.initial.2`, and `alg.update`. -/
private lemma bfgs_identity_trajectory {n : ℕ} (alg : BFGSUpdating (n := n))
    (hsecant : ∀ k, alg.d k = alg.s k) :
    ∀ k, alg.Hhat k = 1 := by
  intro k
  induction k with
  | zero => exact alg.initial.2
  | succ k ih =>
      rw [alg.update, ih, hsecant k]
      exact bfgsUpdate_identity_secant (alg.s k)

/-- Transfer the coordinate identity to an operator on Euclidean space.
`Matrix.one_mulVec` supplies the coordinate simplification. -/
private lemma bfgs_operator_eq_id_of_coordinates {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ (x : EuclideanSpace ℝ (Fin n)) i,
      A x i = Matrix.mulVec (1 : Matrix (Fin n) (Fin n) ℝ) (fun j => x j) i) :
    A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x i
  simpa only [Matrix.one_mulVec, ContinuousLinearMap.id_apply] using hA x i

/-- Restricted variant of the cited BFGS matrix estimates: exact identity
secants and zero derivative. All vector norms are Euclidean and operator norms
are induced by them. This algebraic special case does not establish the cited
theorem for nonzero derivatives or general secants. See the round-three
statement revision draft. No matrix estimate is assumed as a hypothesis. -/
theorem external_bfgs_matrix_estimate {n : ℕ} (alg : BFGSUpdating (n := n))
    (hsecant : ∀ k, alg.d k = alg.s k)
    (Hhat Hinv : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (J G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (lambda : ℝ) (hlambda : 0 < lambda) (hJ : J = 0)
    (s : ℕ → EuclideanSpace ℝ (Fin n))
    (hHinv : ∀ k, (Hinv k).comp (Hhat k) = ContinuousLinearMap.id ℝ _ ∧
      (Hhat k).comp (Hinv k) = ContinuousLinearMap.id ℝ _)
    (hBFGS : ∀ k (x : EuclideanSpace ℝ (Fin n)) i,
      Hhat k x i = Matrix.mulVec (alg.Hhat k) (fun j => x j) i)
    (hs : ∀ k i, s k i = alg.s k i)
    (hG : (ContinuousLinearMap.id ℝ _ + (lambda⁻¹) • J).comp G =
      ContinuousLinearMap.id ℝ _) :
    (∃ C : ℝ, ∀ k, ‖Hhat k‖ ≤ C) ∧ (∃ C : ℝ, ∀ k, ‖Hinv k‖ ≤ C) ∧
    Filter.Tendsto (fun k => ‖(Hinv k - G) (s k)‖ / ‖s k‖)
      Filter.atTop (nhds 0) := by
  have hmatrix := bfgs_identity_trajectory alg hsecant
  have hhat : ∀ k, Hhat k = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    intro k
    apply bfgs_operator_eq_id_of_coordinates
    intro x i
    simpa only [hmatrix k] using hBFGS k x i
  have hinv : ∀ k, Hinv k = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    intro k
    simpa only [hhat k, ContinuousLinearMap.comp_id] using (hHinv k).1
  have hg : G = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa only [hJ, smul_zero, add_zero, ContinuousLinearMap.id_comp] using hG
  refine ⟨⟨‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖, ?_⟩,
    ⟨‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖, ?_⟩, ?_⟩
  · intro k
    rw [hhat k]
  · intro k
    rw [hinv k]
  · simpa only [hinv, hg, sub_self, ContinuousLinearMap.zero_apply, norm_zero, zero_div]
      using (tendsto_const_nhds :
        Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))

end BurkeQian
