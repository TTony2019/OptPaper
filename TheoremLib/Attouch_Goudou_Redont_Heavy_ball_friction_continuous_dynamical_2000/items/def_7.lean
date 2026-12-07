import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2

def IsRescaledHBFSystem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Phi : H → ℝ) (gradPhi : H → H)
    (_hgrad : ∀ x v : H,
      HasDerivAt (fun t : ℝ => Phi (x + t • v)) (inner ℝ (gradPhi x) v) 0)
    (eps : ℝ) (x v a : ℝ → H) : Prop :=
  0 < eps ∧ (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (a t) t) ∧
    ∀ t, eps • a t + v t + gradPhi (x t) = 0

def IsSteepestDescentSystem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Phi : H → ℝ) (gradPhi : H → H)
    (_hgrad : ∀ x v : H,
      HasDerivAt (fun t : ℝ => Phi (x + t • v)) (inner ℝ (gradPhi x) v) 0)
    (x v : ℝ → H) : Prop :=
  (∀ t, HasDerivAt x (v t) t) ∧ ∀ t, v t + gradPhi (x t) = 0

theorem isRescaledHBFSystem_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lambda_f m eps : ℝ} (hm : m ≠ 0) (hlambda : lambda_f / m = eps⁻¹)
    {Phi : H → ℝ} {gradPhi : H → H}
    (hgrad : ∀ x v : H,
      HasDerivAt (fun t : ℝ => Phi (x + t • v)) (inner ℝ (gradPhi x) v) 0)
    {x v a : ℝ → H} :
    IsRescaledHBFSystem Phi gradPhi hgrad eps x v a ↔
      0 < eps ∧ IsHBFSystem lambda_f m (lambda_f / m) hm Phi gradPhi hgrad x v a := by
  constructor
  · rintro ⟨heps, hx, hv, heq⟩
    refine ⟨heps, hx, hv, ?_⟩
    intro t
    rw [hlambda]
    simpa only [smul_add, smul_smul, inv_mul_cancel₀ heps.ne', one_smul, smul_zero] using
      congrArg (fun u : H => eps⁻¹ • u) (heq t)
  · rintro ⟨heps, hx, hv, heq⟩
    refine ⟨heps, hx, hv, ?_⟩
    intro t
    have heq' := heq t
    rw [hlambda] at heq'
    simpa only [smul_add, smul_smul, mul_inv_cancel₀ heps.ne', one_smul, smul_zero] using
      congrArg (fun u : H => eps • u) heq'
