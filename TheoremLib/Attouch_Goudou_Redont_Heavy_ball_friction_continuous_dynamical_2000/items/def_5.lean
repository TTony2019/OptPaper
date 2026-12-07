import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2

noncomputable def hbfEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Phi : H → ℝ) (g : ℝ) (x v : ℝ → H) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖v t‖ ^ 2 + g * Phi (x t)

theorem hbfEnergy_eq_of_isHBFSystem {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lambda_f m g : ℝ} {hm : m ≠ 0} {Phi : H → ℝ} {gradPhi : H → H}
    {hgrad : ∀ x v : H,
      HasDerivAt (fun t : ℝ => Phi (x + t • v)) (inner ℝ (gradPhi x) v) 0}
    {x v a : ℝ → H} (h : IsHBFSystem lambda_f m g hm Phi gradPhi hgrad x v a)
    (t : ℝ) :
    hbfEnergy Phi g x v t = (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + g * Phi (x t) := by
  simp only [hbfEnergy, (h.1 t).deriv]
