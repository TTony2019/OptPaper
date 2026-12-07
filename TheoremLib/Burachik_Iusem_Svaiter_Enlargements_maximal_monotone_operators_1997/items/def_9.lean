import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_4

/-- Quasi-Fejer convergence with respect to a Bregman distance (equation (21)). -/
def IsQuasiFejerBregman {n : ℕ} (C C0 Q : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (_hg : IsBregmanFunction C C0 g) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Q ⊆ C ∧ (∀ k, x k ∈ C0) ∧
  ∀ z ∈ Q, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
    ∀ k, bregmanDistance g z (x (k + 1)) ≤ bregmanDistance g z (x k) + ε k
