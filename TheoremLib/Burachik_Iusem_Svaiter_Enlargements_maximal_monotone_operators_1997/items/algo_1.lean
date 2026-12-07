import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_5
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_7
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_8
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_11
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1
import Foundation.SetValued.Monotone
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_4
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_5
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_7

open Set

/-- Data of the inexact Bregman proximal point iteration (23)--(25). -/
structure InexactBregmanProximalPointMethod (n : ℕ) where
  C : Set (EuclideanSpace ℝ (Fin n))
  C0 : Set (EuclideanSpace ℝ (Fin n))
  V : Set (EuclideanSpace ℝ (Fin n))
  T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  hatT : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  g : EuclideanSpace ℝ (Fin n) → WithTop ℝ
  D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ
  ε : ℕ → ℝ
  stepSize : ℕ → ℝ
  x : ℕ → EuclideanSpace ℝ (Fin n)
  operator_identity : T = operatorAdd hatT (normalCone V)
  hatT_domain_closed : IsClosed hatT.dom
  C_in_hatT_domain_interior : C ⊆ interior hatT.dom
  V_closed : IsClosed V
  V_convex : Convex ℝ V
  hatT_maximal_monotone : SetValuedOperator.IsMaximalMonotone hatT
  bregman : IsBregmanFunction C C0 g
  distance_eq : D = bregmanDistance g
  zone_nonempty : (C0 ∩ V).Nonempty
  solution_exists : (variationalInequalitySolutions T C).Nonempty
  coercivity : IsZoneCoerciveBregmanFunction C C0 g bregman ∨
    (IsBoundaryCoerciveBregmanFunction C C0 g bregman ∧ ∀ x ∈ C, gapFunction T C x < ⊤)
  stepSize_lower : ∃ lambdaHat : ℝ, 0 < lambdaHat ∧ ∀ k, lambdaHat ≤ stepSize k
  stepSize_upper : ∃ lambdaTilde : ℝ, ∀ k, stepSize k ≤ lambdaTilde
  initial : x 0 ∈ C0 ∩ V
  summable_error : Summable ε
  positive_error : ∀ k, 0 < ε k
  in_zone : ∀ k, x k ∈ C0
  proximal_step : ∀ k, 0 ∈ operatorAdd
    (operatorAdd (enlargement hatT (ε k) (positive_error k).le) (normalCone V))
    (operatorScale (stepSize k) (bregmanPartialSubdifferential bregman (x k) (in_zone k)))
    (x (k + 1))
