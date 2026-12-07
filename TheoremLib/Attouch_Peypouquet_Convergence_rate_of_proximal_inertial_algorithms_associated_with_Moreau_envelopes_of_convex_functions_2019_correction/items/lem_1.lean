import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.algo_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_1

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem ripa_prox_finite {Φ : H → EReal} {ell : ℝ}
    (D : ExtendedMoreauData H Φ ell) (x : H) : Φ (D.prox x) ≠ ⊤ := by
  obtain ⟨u, hu⟩ := D.proper.2
  have hu' : Φ u ≠ ⊤ := ne_of_lt (by simpa [ERealFunction.mem_dom_iff] using hu)
  intro hp
  have h := D.prox_is_argmin x u
  rw [hp, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h
  exact EReal.add_ne_top hu' (EReal.coe_ne_top _) (top_unique h)

private theorem ripa_iterated_data {Φ : H → EReal} {ell s : ℝ}
    (L : ExtendedMoreauData H Φ ell) (hs : 0 < s) :
    Nonempty (ExtendedMoreauData H L.envelope s) := by
  have hvalue := (moreau_envelope_identities Φ ell L).2.2.1
  have hfinite (x : H) : (↑(L.envelope x).toReal : EReal) = L.envelope x := by
    rw [hvalue x]
    exact EReal.coe_toReal (EReal.add_ne_top (ripa_prox_finite L x) (EReal.coe_ne_top _))
      (EReal.add_ne_bot_iff.mpr ⟨L.proper.1 _, EReal.coe_ne_bot _⟩)
  have hproper : ERealFunction.IsProper L.envelope := by
    constructor
    · intro x
      rw [← hfinite x]
      exact EReal.coe_ne_bot _
    · have hzero : L.envelope 0 < ⊤ := by
        rw [← hfinite (0 : H)]
        exact EReal.coe_lt_top _
      exact ⟨0, by simpa [ERealFunction.mem_dom_iff] using hzero⟩
  have hcont : Continuous L.envelope := by
    obtain ⟨D, hD⟩ := ExtendedMoreauData.exists_on_hilbert
      L.proper L.lower_semicontinuous L.convex L.parameter_pos
    have henv : L.envelope = D.envelope := by
      funext x
      rw [L.envelope_eq, D.envelope_eq]
    have hd : Continuous (fun x => (L.envelope x).toReal) := by
      rw [henv]
      exact continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt
    exact (continuous_coe_real_ereal.comp hd).congr hfinite
  have hconv : IsERealConvex L.envelope := by
    intro x y a b ha hb hab
    let u := L.prox x
    let v := L.prox y
    let c : ℝ := (2 * ell)⁻¹
    have hc : 0 ≤ c := by dsimp [c]; positivity [L.parameter_pos]
    have hφu : (↑(Φ u).toReal : EReal) = Φ u :=
      EReal.coe_toReal (ripa_prox_finite L x) (L.proper.1 _)
    have hφv : (↑(Φ v).toReal : EReal) = Φ v :=
      EReal.coe_toReal (ripa_prox_finite L y) (L.proper.1 _)
    have hq : ‖(a • x + b • y) - (a • u + b • v)‖ ^ 2 ≤
        a * ‖x - u‖ ^ 2 + b * ‖y - v‖ ^ 2 := by
      have hsub : (a • x + b • y) - (a • u + b • v) =
          a • (x - u) + b • (y - v) := by module
      rw [hsub]
      have hnorm : ‖a • (x - u) + b • (y - v)‖ ≤
          a * ‖x - u‖ + b * ‖y - v‖ := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using
          norm_add_le (a • (x - u)) (b • (y - v))
      calc
        _ ≤ (a * ‖x - u‖ + b * ‖y - v‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
        _ ≤ _ := by
          have heq : a * ‖x - u‖ ^ 2 + b * ‖y - v‖ ^ 2 -
              (a * ‖x - u‖ + b * ‖y - v‖) ^ 2 =
              a * b * (‖x - u‖ - ‖y - v‖) ^ 2 := by
            rw [show b = 1 - a by linarith]
            ring
          linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x - u‖ - ‖y - v‖))]
    have hle (z w : H) : L.envelope z ≤ Φ w + ↑(c * ‖z - w‖ ^ 2) := by
      rw [L.envelope_eq]
      exact sInf_le (Set.mem_range_self w)
    calc
      _ ≤ Φ (a • u + b • v) + ↑(c * ‖(a • x + b • y) - (a • u + b • v)‖ ^ 2) :=
        hle _ _
      _ ≤ (↑a * Φ u + ↑b * Φ v) +
          ↑(c * (a * ‖x - u‖ ^ 2 + b * ‖y - v‖ ^ 2)) :=
        add_le_add (L.convex u v a b ha hb hab)
          (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hq hc))
      _ = _ := by
        rw [hvalue x, hvalue y]
        change _ = ↑a * (Φ u + ↑(c * ‖x - u‖ ^ 2)) +
          ↑b * (Φ v + ↑(c * ‖y - v‖ ^ 2))
        rw [← hφu, ← hφv]
        simp only [← EReal.coe_add, ← EReal.coe_mul]
        congr 1
        ring
  obtain ⟨D, _⟩ := ExtendedMoreauData.exists_on_hilbert hproper hcont.lowerSemicontinuous hconv hs
  exact ⟨D⟩

/-- The relaxed, proximal and gradient forms of the RIPA recurrence (Lemma 1.1). -/
theorem ripa_equivalent_forms (x y : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal)
    (M : ∀ k : ℕ, 0 < k → ExtendedMoreauData H Φ (μ k))
    (hρ : ∀ k, 0 < k → 0 < ρ k ∧ ρ k ≤ 1) :
    let inertial := ∀ k : ℕ, 0 < k → y k = x k + α k • (x k - x (k - 1))
    (RIPA x y α ρ μ Φ M ↔ inertial ∧
      ∀ (k : ℕ) (hk : 0 < k),
        (ρ k = 1 ∧ x (k + 1) = (M k hk).prox (y k)) ∨
        ∃ (L : ExtendedMoreauData H Φ (ripaLambda ρ μ k))
          (MS : ExtendedMoreauData H L.envelope (ripaS ρ μ k)),
          x (k + 1) = MS.prox (y k)) ∧
    (RIPA x y α ρ μ Φ M ↔ inertial ∧
      ∀ (k : ℕ) (hk : 0 < k),
        x (k + 1) = y k - ripaS ρ μ k • (M k hk).gradient (y k)) := by
  dsimp only
  have hprox (k : ℕ) (hk : 0 < k) :
      (x (k + 1) = (1 - ρ k) • y k + ρ k • (M k hk).prox (y k)) ↔
        (ρ k = 1 ∧ x (k + 1) = (M k hk).prox (y k)) ∨
        ∃ (L : ExtendedMoreauData H Φ (ripaLambda ρ μ k))
          (MS : ExtendedMoreauData H L.envelope (ripaS ρ μ k)),
          x (k + 1) = MS.prox (y k) := by
    by_cases heq : ρ k = 1
    · have hn (L : ExtendedMoreauData H Φ (ripaLambda ρ μ k)) : False := by
        simpa [ripaLambda, heq] using L.parameter_pos
      constructor
      · intro h
        exact Or.inl ⟨heq, by simpa [heq] using h⟩
      · rintro (⟨_, h⟩ | ⟨L, _, _⟩)
        · simpa [heq] using h
        · exact (hn L).elim
    · have hlt : ρ k < 1 := lt_of_le_of_ne (hρ k hk).2 heq
      have hell : 0 < ripaLambda ρ μ k :=
        mul_pos (sub_pos.mpr hlt) (M k hk).parameter_pos
      have hs : 0 < ripaS ρ μ k := mul_pos (hρ k hk).1 (M k hk).parameter_pos
      constructor
      · intro h
        obtain ⟨L, _⟩ := ExtendedMoreauData.exists_on_hilbert
          (M k hk).proper (M k hk).lower_semicontinuous (M k hk).convex hell
        obtain ⟨MS⟩ := ripa_iterated_data L hs
        exact Or.inr ⟨L, MS, (ripa_step_equivalences (M k hk) (ρ k) L MS _ _).1.mp h⟩
      · rintro (⟨h, _⟩ | ⟨L, MS, h⟩)
        · exact (heq h).elim
        · exact (ripa_step_equivalences (M k hk) (ρ k) L MS _ _).1.mpr h
  refine ⟨⟨fun h => ⟨h.y_eq, fun k hk => (hprox k hk).mp (h.x_eq k hk)⟩,
    fun h => ⟨h.1, fun k hk => (hprox k hk).mpr (h.2 k hk)⟩⟩, ?_⟩
  constructor
  · intro h
    refine ⟨h.y_eq, fun k hk => ?_⟩
    exact (h.x_eq k hk).trans (ripa_relaxed_eq_gradient (M k hk) (ρ k) (y k))
  · intro h
    refine ⟨h.1, fun k hk => ?_⟩
    exact (h.2 k hk).trans (ripa_relaxed_eq_gradient (M k hk) (ρ k) (y k)).symm

end
