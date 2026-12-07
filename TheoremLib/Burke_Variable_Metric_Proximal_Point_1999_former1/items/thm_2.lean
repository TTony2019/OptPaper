import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_lem_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_thm_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_lem_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_lem_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_thm_4
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_3

namespace BurkeQian

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

local instance {m n : Type*} [Fintype m] [Fintype n] :
    NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup

/-- At a solution, a positive-parameter proximal residual vanishes under
inverse-graph monotonicity. -/
lemma broyden_residual_at_solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : SetValuedOperator E E)
    (zbar r : E) (c : ℝ) (hmono : T.inverse.IsMonotone)
    (hzbar : 0 ∈ T zbar) (hc : 0 < c)
    (hr : r ∈ proximalResidual T c zbar) : r = 0 := by
  rcases hr with ⟨p, v, hv, hz, hr⟩
  have hp : p - zbar = -(c • v) := by rw [hz]; abel
  have hinner : 0 ≤ -(c * ‖v‖ ^ 2) := by
    have hm := hmono p hv zbar hzbar
    simpa only [sub_zero, hp, inner_neg_left, inner_smul_left,
      real_inner_self_eq_norm_sq] using hm
  have hvzero : v = 0 := by
    by_contra hvzero
    have hpos : 0 < c * ‖v‖ ^ 2 :=
      mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hvzero))
    linarith
  simpa [hvzero] using hr.trans hp

/-- H4 excludes reaching the solution on its positive-margin tail.
The residual-at-solution prerequisite above is the intended first step. -/
lemma broyden_iterates_ne_solution_of_h4 {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (alg : BroydenUpdating T) (hmono : T.inverse.IsMonotone)
    (k1 : ℕ) (hk1 : 0 < k1)
    (hmargin : ∀ k ≥ k1, (1 / 6 : ℝ) ≤ alg.xi k * alg.gammaTilde k) :
    ∀ k ≥ k1, alg.run.z k ≠ alg.zbar := by
  intro k hk heq
  have hkpos : 0 < k := lt_of_lt_of_le hk1 hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  have hd : alg.run.d (j + 1) = 0 :=
    broyden_residual_at_solution T alg.zbar (alg.run.d (j + 1))
      (alg.run.c (j + 1)) hmono alg.isSolution
      (lt_of_lt_of_le zero_lt_one (alg.run.c_ge_one (j + 1)))
      (by simpa only [heq] using alg.run.isResidual (j + 1))
  have hg : acceptanceParameter (alg.run.d (j + 1))
      (alg.run.z (j + 1)) alg.zbar = 0 := by
    simp [acceptanceParameter, hd]
  have ht : alg.gammaTilde (j + 1) = 0 :=
    le_antisymm ((alg.estimate j).2.trans_eq hg) (alg.estimate j).1
  have hm := hmargin (j + 1) hk
  rw [ht, mul_zero] at hm
  norm_num at hm

/-- An eventually nonzero error sequence with quotient limit zero converges
to the stated point.  Total division makes the nonzero premise necessary. -/
lemma broyden_tendsto_of_superlinear_quotient {E : Type*} [NormedAddCommGroup E]
    (z : ℕ → E) (zbar : E)
    (hne : ∀ᶠ k : ℕ in Filter.atTop, z k ≠ zbar)
    (hratio : SuperlinearlyConvergesTo z zbar) :
    Filter.Tendsto z Filter.atTop (nhds zbar) := by
  have hsmall : ∀ᶠ k : ℕ in Filter.atTop,
      ‖z (k + 1) - zbar‖ / ‖z k - zbar‖ < (1 / 2 : ℝ) :=
    hratio.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hne.and hsmall)
  have hstep : ∀ k, ‖z (k + K + 1) - zbar‖ ≤
      (1 / 2 : ℝ) * ‖z (k + K) - zbar‖ := by
    intro k
    have hk := hK (k + K) (Nat.le_add_left K k)
    exact ((div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hk.1))).1 hk.2).le
  have hbound := external_geometric_iteration (fun k => z (k + K)) zbar
    (1 / 2 : ℝ) (by norm_num) (by simpa [Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hstep)
  apply (Filter.tendsto_add_atTop_iff_nat K).1
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hgeom := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul
      ‖z K - zbar‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hgeom) (fun k => norm_nonneg _) (by simpa using hbound)

/-- Scalar restricted variant of Theorem 4 on the canonical Euclidean run.
Inverse monotonicity, fixed-residual acceptance, globally constant parameters,
and specified two-sided inverses are explicit restrictions.  The formula in
part (i) concerns the tentative matrices, not eventual absence of resets.
Matrix bounds use the Frobenius norm.  See the round-2 revision draft. -/
theorem broyden_local_superlinear_convergence {n : ℕ} (hn : 0 < n)
    (hn_scalar : n = 1)
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (alg : BroydenUpdating T)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (lambda : ℝ)
    (Hinv : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hquadratic : HasSetValuedQuadraticGrowthAt T.inverse 0 alg.zbar J.toLinearMap)
    (hzero : T.zeros = {alg.zbar})
    (hmono : T.inverse.IsMonotone)
    (hH2 : ∀ k,
      ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - alg.run.H k)
        (alg.run.d k)‖ ≤ alg.gamma k * ‖alg.run.d k‖)
    (hH3 : ∀ k, alg.H k ≠ 1 →
      alg.run.delta k ≤ min 1 ‖alg.H k‖⁻¹ * (3 / 7 : ℝ) *
        (1 - alg.xi k) * alg.gammaTilde k)
    (hH4 : ∃ k1 : ℕ, 0 < k1 ∧ (∀ k, alg.run.c k = lambda) ∧ lambda > 6 * ‖J‖ ∧
      ∀ k ≥ k1, 1 / 6 ≤ alg.xi k * alg.gammaTilde k)
    (hlambda : lambda > 16 * ‖J‖)
    (hinverse : ∀ k, Hinv k * alg.H k = 1 ∧ alg.H k * Hinv k = 1) :
    (∃ k0 : ℕ, ∀ k ≥ k0,
      dotProduct (alg.s k) (alg.H k *ᵥ alg.d k) ≠ 0 ∧
      alg.Hhat (k + 1) = alg.H k +
        (dotProduct (alg.s k) (alg.H k *ᵥ alg.d k))⁻¹ •
          Matrix.vecMulVec (alg.s k - alg.H k *ᵥ alg.d k)
            (Matrix.transpose (alg.H k) *ᵥ alg.s k)) ∧
    (∃ C : ℝ, ∀ k, ‖alg.H k‖ ≤ C) ∧
    (∃ C : ℝ, ∀ k, ‖Hinv k‖ ≤ C) ∧
    Filter.Tendsto alg.run.z Filter.atTop (nhds alg.zbar) ∧
    SuperlinearlyConvergesTo alg.run.z alg.zbar := by
  have hmain := external_broyden_superlinear_convergence hn hn_scalar T alg
    J.toLinearMap lambda ‖J‖ Hinv hquadratic hzero hmono (norm_nonneg J) (by
      intro x
      exact J.le_opNorm x) hH2 hH3 hH4 hlambda hinverse
  rcases hmain with ⟨hdenom, hHbound, hinvbound, hsuper⟩
  refine ⟨?_, hHbound, hinvbound, ?_, hsuper⟩
  · -- Unfold the canonical update only on the nonzero-denominator tail.
    rcases hdenom with ⟨k0, hk0⟩
    refine ⟨k0, fun k hk => ⟨hk0 k hk, ?_⟩⟩
    rw [alg.update k]
    change broydenUpdate (alg.H k) (alg.d k) (alg.s k) = _
    rw [broydenUpdate, if_neg (hk0 k hk)]
    rfl
  · -- Apply the two convergence-bookkeeping prerequisites above to H4.
    obtain ⟨k1, hk1, _, _, hmargin⟩ := hH4
    apply broyden_tendsto_of_superlinear_quotient alg.run.z alg.zbar _ hsuper
    exact Filter.eventually_atTop.2 ⟨k1,
      broyden_iterates_ne_solution_of_h4 alg hmono k1 hk1 hmargin⟩

end

end BurkeQian
