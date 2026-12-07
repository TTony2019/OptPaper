import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_def_1

namespace BurkeQian

open scoped Matrix

private def broydenOuter {n : ℕ} (u v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => u i * v j

/-- The inverse Broyden update from Section 3.3. -/
noncomputable def broydenUpdate {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (d s : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if dotProduct s (H *ᵥ d) = 0 then
    1
  else
    H + (dotProduct s (H *ᵥ d))⁻¹ • broydenOuter (s - H *ᵥ d) (H.transpose *ᵥ s)

/-- Broyden updating on a proximal-point run, with Euclidean reset norms.
This specifies admissible update data and does not assert existence of a run. -/
structure BroydenUpdating {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) where
  run : VariableMetricProximalPoint T
  zbar : EuclideanSpace ℝ (Fin n)
  isSolution : 0 ∈ T zbar
  H : ℕ → Matrix (Fin n) (Fin n) ℝ
  Hhat : ℕ → Matrix (Fin n) (Fin n) ℝ
  metric_eq : ∀ k (v : EuclideanSpace ℝ (Fin n)),
    WithLp.toLp 2 (H k *ᵥ WithLp.ofLp v) = run.H k v
  xi : ℕ → ℝ
  gammaTilde : ℕ → ℝ
  initial : H 0 = 1 ∧ Hhat 0 = 1
  update : ∀ k, Hhat (k + 1) = broydenUpdate (H k)
    (WithLp.ofLp (run.w k - run.w (k + 1)))
    (WithLp.ofLp (run.z (k + 1) - run.z k))
  estimate : ∀ k, 0 ≤ gammaTilde (k + 1) ∧
    gammaTilde (k + 1) ≤ acceptanceParameter (run.d (k + 1)) (run.z (k + 1)) zbar
  xi_initial : 0 ≤ xi 0 ∧ xi 0 < 1
  xi_range : ∀ k, 0.95 ≤ xi (k + 1) ∧ xi (k + 1) < 1
  reset_rule : ∀ k, H (k + 1) =
    if ‖(WithLp.toLp 2 ((1 - Hhat (k + 1)) *ᵥ WithLp.ofLp (run.w (k + 1))) :
        EuclideanSpace ℝ (Fin n))‖ >
      xi (k + 1) * gammaTilde (k + 1) * ‖run.w (k + 1)‖ then 1 else Hhat (k + 1)

/-- The Broyden increment is fixed by the run, not an overridable field. -/
def BroydenUpdating.d {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (data : BroydenUpdating T) (k : ℕ) : Fin n → ℝ :=
  WithLp.ofLp (data.run.w k - data.run.w (k + 1))

/-- The iterate displacement used in the Broyden update. -/
def BroydenUpdating.s {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (data : BroydenUpdating T) (k : ℕ) : Fin n → ℝ :=
  WithLp.ofLp (data.run.z (k + 1) - data.run.z k)

/-- The acceptance parameter of the same run residual and solution. -/
noncomputable def BroydenUpdating.gamma {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (data : BroydenUpdating T) (k : ℕ) : ℝ :=
  acceptanceParameter (data.run.d k) (data.run.z k) data.zbar

end BurkeQian
