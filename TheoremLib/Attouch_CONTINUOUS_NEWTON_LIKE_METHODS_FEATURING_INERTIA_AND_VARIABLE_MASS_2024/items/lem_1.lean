import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.proof_support

namespace AttouchContinuousNewton

/-- Lemma 3.4 in the finite-dimensional vector setting of the paper. The
mechanical energy has its exact dissipation derivative and decreases on the
whole nonnegative ray, including its initial endpoint. -/
theorem lemma_3_4_energy_nonincreasing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ)
    (x hessVel : ℝ → E) (hA : Assumption1 f grad α ε) (hβ : 0 ≤ β)
    (hvm : VMDINAVD f grad ε α β x hessVel)
    (hx : ClassicalHalfLineTrajectory x)
    (hxx : ∀ t, 0 < t → HasDerivAt (deriv x) (deriv (deriv x) t) t) :
    (∀ t, 0 < t → HasDerivAt
      (fun t => ε t / 2 * ‖deriv x t‖ ^ 2 + f (x t))
      (deriv ε t / 2 * ‖deriv x t‖ ^ 2 - α t * ‖deriv x t‖ ^ 2 -
        β * inner ℝ (hessVel t) (deriv x t)) t) ∧
      AntitoneOn (fun t => ε t / 2 * ‖deriv x t‖ ^ 2 + f (x t)) (Set.Ici 0) := by
  refine ⟨?_, comparison_energy_antitone f grad α ε β x hessVel hA hβ hvm hx hxx⟩

  intro t ht
  have he := ((hA.epsilon_twice_continuously_differentiable.differentiableOn
    (by norm_num)).differentiableAt (Ici_mem_nhds ht)).hasDerivAt
  have hf := (hvm.1 (x t)).hasFDerivAt.comp_hasDerivAt t (hx.hasDeriv_x t ht.le)
  have hv' := (hxx t ht).norm_sq
  have hcalc := ((he.div_const 2).mul hv').add hf
  have heq := congrArg (fun z : E => inner ℝ z (deriv x t)) (hvm.2.1 ht.le)
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
    real_inner_self_eq_norm_sq] at heq
  rw [← real_inner_comm (deriv (deriv x) t) (deriv x t)] at heq
  convert hcalc using 1
  simp only [InnerProductSpace.toDual_apply_apply]
  nlinarith [heq]

end AttouchContinuousNewton
