import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.algo_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2

open ERealFunction

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Φ : H → EReal} {α ρ μ : ℕ → ℝ}

private noncomputable def inertialObjectiveGap (A : StandingAssumptions H Φ α ρ μ)
    (x : H) (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  (moreauEnvelope Φ ⟨ripaLambda ρ μ k, A.lambda_pos k hk⟩ x).toReal -
    (sInf (Set.range Φ)).toReal

/-- The Lyapunov energy `𝓔_{x*,k}` from (1.8). -/
noncomputable def inertialEnergy (A : StandingAssumptions H Φ α ρ μ)
    (x : ℕ → H) (xstar : H) (_hmin : ∀ v, Φ xstar ≤ Φ v) (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  inertialT α k ^ 2 * inertialObjectiveGap A (x k) k hk +
    (2 * ripaS ρ μ k)⁻¹ * ‖xstar - x (k - 1) + inertialT α k • (x (k - 1) - x k)‖^2

/-- The auxiliary energy `E_k` from (1.9). -/
noncomputable def inertialE (A : StandingAssumptions H Φ α ρ μ)
    (x : ℕ → H) (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  inertialT α k ^ 2 * inertialObjectiveGap A (x k) k hk +
    inertialT α k ^ 2 / (2 * ripaS ρ μ k) * ‖x (k - 1) - x k‖^2

/-- The auxiliary energy `W_k` from (1.10). -/
noncomputable def inertialW (A : StandingAssumptions H Φ α ρ μ)
    (x : ℕ → H) (k : ℕ) (hk : 1 ≤ k) : ℝ :=
  inertialObjectiveGap A (x k) k hk + (2 * ripaS ρ μ k)⁻¹ * ‖x (k - 1) - x k‖^2

end Hilbert
