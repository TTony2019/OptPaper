import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1

/-! Equations (41) and (RIPA), represented by their update equations. -/
structure RIPA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (a : ℝ) (x y : ℕ → H) (alpha lambda : ℕ → ℝ) (s : ℝ) : Prop where
  s_pos : 0 < s
  parameter_pos : ∀ k : ℕ, k ≥ 1 → 0 < lambda k + s
  momentum_parameter : ∀ k : ℕ, k ≥ 1 → alpha k = 1 - a / k
  momentum : ∀ k : ℕ, k ≥ 1 → y k = x k + alpha k • (x k - x (k - 1))
  update : ∀ k : ℕ, ∀ hk : k ≥ 1,
    x (k + 1) = y k -
      s • A.yosidaRegularization hA (lambda k + s) (parameter_pos k hk) (y k)

/-- Given the common momentum equation, either update describes the same step. -/
theorem RIPA.update_iff_resolvent_weighted {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (lambda s : ℝ) (h : 0 < lambda + s) (y next : H) :
    (next = y - s • A.yosidaRegularization hA (lambda + s) h y) ↔
    (next = (lambda / (lambda + s)) • y +
      (s / (lambda + s)) • A.resolventMap hA (lambda + s) h y) := by
  have hcoeff : 1 - s / (lambda + s) = lambda / (lambda + s) := by
    field_simp [h.ne']
    ring
  rw [SetValuedOperator.yosidaRegularization, smul_smul, ← div_eq_mul_inv, smul_sub]
  have hy : y - (s / (lambda + s)) • y = (lambda / (lambda + s)) • y := by
    rw [← hcoeff, sub_smul, one_smul]
  have hstep : y - ((s / (lambda + s)) • y -
      (s / (lambda + s)) • A.resolventMap hA (lambda + s) h y) =
      (lambda / (lambda + s)) • y +
        (s / (lambda + s)) • A.resolventMap hA (lambda + s) h y := by
    rw [← hy]
    abel
  rw [hstep]

/-- The complete recurrence in its resolvent-weighted form. -/
theorem RIPA.iff_resolvent_weighted {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (a : ℝ) (x y : ℕ → H) (alpha lambda : ℕ → ℝ) (s : ℝ)
    (hpos : ∀ k : ℕ, k ≥ 1 → 0 < lambda k + s) :
    RIPA A hA a x y alpha lambda s ↔
      0 < s ∧
      (∀ k : ℕ, k ≥ 1 → alpha k = 1 - a / k) ∧
      (∀ k : ℕ, k ≥ 1 → y k = x k + alpha k • (x k - x (k - 1))) ∧
      (∀ k : ℕ, ∀ hk : k ≥ 1, x (k + 1) = (lambda k / (lambda k + s)) • y k +
        (s / (lambda k + s)) • A.resolventMap hA (lambda k + s) (hpos k hk) (y k)) := by
  constructor
  · intro hr
    exact ⟨hr.s_pos, hr.momentum_parameter, hr.momentum, fun k hk =>
      (RIPA.update_iff_resolvent_weighted A hA (lambda k) s (hpos k hk) (y k) (x (k + 1))).mp
        (hr.update k hk)⟩
  · rintro ⟨hs, ha, hy, hw⟩
    exact ⟨hs, hpos, ha, hy, fun k hk =>
      (RIPA.update_iff_resolvent_weighted A hA (lambda k) s (hpos k hk) (y k) (x (k + 1))).mpr
        (hw k hk)⟩
