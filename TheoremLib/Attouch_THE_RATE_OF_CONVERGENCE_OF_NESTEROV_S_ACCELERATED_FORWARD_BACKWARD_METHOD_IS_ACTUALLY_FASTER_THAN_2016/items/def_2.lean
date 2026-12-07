import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.algo_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_1

namespace AttouchRate

/-- The auxiliary sequence `z_k` from (9). -/
noncomputable def zSequence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : ℕ → H) (alpha : ℝ) (_halpha : 1 < alpha) (k : ℕ) : H :=
  (((k : ℝ) + alpha - 1) / (alpha - 1)) • y k - ((k : ℝ) / (alpha - 1)) • x k

/-- The second expression for `z_k` in (9), obtained from algorithm (2). -/
theorem zSequence_eq_iterate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : ℕ → H) (alpha : ℝ) (halpha : 1 < alpha) (k : ℕ)
    (_hk : 1 ≤ k)
    (hextrapolation : y k = x k + (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) •
      (x k - x (k - 1))) :
    zSequence x y alpha halpha k = x k + (((k : ℝ) - 1) / (alpha - 1)) •
      (x k - x (k - 1)) := by
  rw [zSequence, hextrapolation]
  have ha_pos : 0 < alpha - 1 := by linarith
  have ha_ne : alpha - 1 ≠ 0 := ne_of_gt ha_pos
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hd_pos : 0 < (k : ℝ) + alpha - 1 := by linarith
  have hd_ne : (k : ℝ) + alpha - 1 ≠ 0 := ne_of_gt hd_pos
  have hcoef_x :
      (((k : ℝ) + alpha - 1) / (alpha - 1)) -
        ((k : ℝ) / (alpha - 1)) = 1 := by
    field_simp [ha_ne]
    ring
  have hcoef_d :
      (((k : ℝ) + alpha - 1) / (alpha - 1)) *
        (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) =
        ((k : ℝ) - 1) / (alpha - 1) := by
    field_simp [ha_ne, hd_ne]
  simp only [smul_add, smul_sub, smul_smul]
  rw [hcoef_d]
  calc
    (((k : ℝ) + alpha - 1) / (alpha - 1)) • x k +
          ((((k : ℝ) - 1) / (alpha - 1)) • x k -
            (((k : ℝ) - 1) / (alpha - 1)) • x (k - 1)) -
        ((k : ℝ) / (alpha - 1)) • x k =
        ((((k : ℝ) + alpha - 1) / (alpha - 1)) • x k -
          ((k : ℝ) / (alpha - 1)) • x k) +
          ((((k : ℝ) - 1) / (alpha - 1)) • x k -
            (((k : ℝ) - 1) / (alpha - 1)) • x (k - 1)) := by abel
    _ = x k + ((((k : ℝ) - 1) / (alpha - 1)) • x k -
          (((k : ℝ) - 1) / (alpha - 1)) • x (k - 1)) := by
      rw [← sub_smul, hcoef_x, one_smul]

/-- Equation (9) specialized to the same run used in the energy. -/
theorem AcceleratedForwardBackward.zSequence_eq_iterate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {phi : H → ℝ} {psi : H → EReal} {s alpha : ℝ}
    (run : AcceleratedForwardBackward phi psi s alpha) (halpha : 3 ≤ alpha)
    (k : ℕ) (hk : 1 ≤ k) :
    zSequence run.x run.y alpha (by linarith) k =
      run.x k + (((k : ℝ) - 1) / (alpha - 1)) • (run.x k - run.x (k - 1)) :=
  AttouchRate.zSequence_eq_iterate run.x run.y alpha (by linarith) k hk
    (run.extrapolation k hk)

/-- The extended-real Lyapunov energy in (8) for one run of algorithm (2). -/
noncomputable def lyapunovEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hyp : HypothesisH H) {alpha : ℝ}
    (run : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha) (halpha : 3 ≤ alpha)
    (xstar : H) (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))
    (k : ℕ) (_hk : 1 ≤ k) : EReal :=
  let theta : H → EReal := fun u => hyp.psi u + (hyp.phi u : EReal)
  let z := zSequence run.x run.y alpha (by linarith) k
  let weight : ℝ := (2 * hyp.s / (alpha - 1)) * ((k : ℝ) + alpha - 2) ^ 2
  (weight : EReal) * (theta (run.x k) - minimumValue theta xstar hxstar) +
    (((alpha - 1) * ‖z - xstar‖ ^ 2 : ℝ) : EReal)

end AttouchRate
