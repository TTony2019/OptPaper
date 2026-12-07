import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.thm_3

namespace AttouchComplexity
open Filter

/-- Fermat's equation for the corrected uniform majorant, rather than the
printed equation that omits the derivative of a variable coefficient. -/
theorem optimal_viscosity_stationarity (Lf C1 C2 C3 t α : ℝ)
    (hα : 1 < α)
    (hmin : ∀ β, 1 ≤ β → tuningBound Lf C1 C2 C3 t α ≤ tuningBound Lf C1 C2 C3 t β) :
    tuningCritical Lf C1 C2 t α = 2 * C3 / t ^ 2 := by
  have hm : IsMinOn (tuningBound Lf C1 C2 C3 t) (Set.Ici 1) α := hmin
  have hd := (hm.isLocalMin (Ici_mem_nhds hα)).hasDerivAt_eq_zero
    (tuningBound_hasDerivAt Lf C1 C2 C3 t α (by linarith))
  linarith

/-- Corrected Remark 3: the unique interior minimizers of the uniform bound
strictly increase on their large-time domain and diverge to positive infinity.
Only minimizing the actual bound is assumed; stationarity is derived. -/
theorem optimal_viscosity_increases (αbar : ℝ → ℝ)
    (Lf C1 C2 C3 tbar : ℝ)
    (hLf : 0 < Lf) (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 < C3)
    (htbar : 0 < tbar)
    (hαbar : ∀ t, tbar ≤ t → 1 < αbar t ∧
      ∀ β, 1 ≤ β → tuningBound Lf C1 C2 C3 t (αbar t) ≤ tuningBound Lf C1 C2 C3 t β) :
    StrictMonoOn αbar (Set.Ici tbar) ∧ Tendsto αbar atTop atTop := by
  have hcrit : ∀ t, tbar ≤ t → tuningCritical Lf C1 C2 t (αbar t) = 2 * C3 / t ^ 2 :=
    fun t ht => optimal_viscosity_stationarity Lf C1 C2 C3 t (αbar t)
      (hαbar t ht).1 (hαbar t ht).2
  have htime : ∀ {s t α : ℝ}, s < t → 1 < α →
      tuningCritical Lf C1 C2 s α < tuningCritical Lf C1 C2 t α := by
    intro s t α hst hα
    have hden : 0 < (α + 1) ^ 2 := sq_pos_of_pos (by linarith)
    dsimp [tuningCritical]
    have hh := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst hC1) hden
    exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hh le_rfl) hLf
  have hmono : StrictMonoOn αbar (Set.Ici tbar) := by
    intro s hs t ht hst
    have hs' : tbar ≤ s := hs
    have ht' : tbar ≤ t := ht
    have hs0 : 0 < s := htbar.trans_le hs'
    have ht0 : 0 < t := htbar.trans_le ht'
    by_contra hn
    have hle : αbar t ≤ αbar s := le_of_not_gt hn
    have hanti := (tuningCritical_strictAnti Lf C1 C2 t hLf hC1 hC2 ht0).antitoneOn
      (show αbar t ∈ Set.Ici 1 from (hαbar t ht').1.le)
      (show αbar s ∈ Set.Ici 1 from (hαbar s hs').1.le) hle
    have hh := htime hst (hαbar s hs').1
    have hratio : 2 * C3 / t ^ 2 ≤ 2 * C3 / s ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs0) (by nlinarith)
    rw [hcrit s hs'] at hh
    rw [hcrit t ht'] at hanti
    linarith
  refine ⟨hmono, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let K := Lf * C1
  have hK : 0 < K := mul_pos hLf hC1
  let B' := max B 2
  have hB' : 1 < B' := by dsimp [B']; linarith [le_max_right B 2]
  have hBpow : 0 < (B' + 1) ^ 2 := sq_pos_of_pos (by linarith)
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (max (max tbar 1) (2 * C3 * (B' + 1) ^ 2 / K))
  have hNtbar : tbar ≤ (N : ℝ) := (le_max_left tbar 1).trans ((le_max_left _ _).trans hN.le)
  have hNone : (1 : ℝ) < N := (le_max_right tbar 1).trans_lt ((le_max_left _ _).trans_lt hN)
  have hNbound : 2 * C3 * (B' + 1) ^ 2 / K < N := (le_max_right _ _).trans_lt hN
  refine ⟨N, fun t ht => ?_⟩
  have htt : tbar ≤ t := hNtbar.trans ht
  have ht1 : 1 < t := hNone.trans_le ht
  have ht0 : 0 < t := by linarith
  by_contra hn
  have hαB : αbar t < B' := (lt_of_not_ge hn).trans_le (le_max_left _ _)
  have hα0 : 0 < αbar t + 1 := by linarith [(hαbar t htt).1]
  have hpow : (αbar t + 1) ^ 2 ≤ (B' + 1) ^ 2 := by nlinarith
  have hsecond : 0 ≤ C2 / (2 * (αbar t + 1) ^ (3 / 2 : ℝ)) := by positivity
  have hleading : K * t / (αbar t + 1) ^ 2 ≤ 2 * C3 / t ^ 2 := by
    rw [← hcrit t htt]
    dsimp [tuningCritical, K]
    have hh := mul_nonneg hLf.le hsecond
    ring_nf at hh ⊢
    linarith only [hh]
  have hdiv : K * t / (B' + 1) ^ 2 ≤ 2 * C3 / t ^ 2 :=
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hα0) hpow).trans hleading
  have hpoly : K * t ^ 3 ≤ 2 * C3 * (B' + 1) ^ 2 := by
    have hh := (div_le_div_iff₀ hBpow (sq_pos_of_pos ht0)).mp hdiv
    nlinarith only [hh]
  have hNt : (N : ℝ) ≤ t ^ 3 := by nlinarith [sq_nonneg (t - 1)]
  have hbig : 2 * C3 * (B' + 1) ^ 2 < K * (N : ℝ) :=
    by simpa only [mul_comm] using (div_lt_iff₀ hK).mp hNbound
  nlinarith

/-- A large-time optimizing path exists with the preceding monotonicity and
limit properties; the threshold is supplied constructively by Theorem 4. -/
theorem exists_increasing_optimal_viscosity (Lf C1 C2 C3 : ℝ)
    (hLf : 0 < Lf) (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 < C3) :
    ∃ (tbar : ℝ) (αbar : ℝ → ℝ), 0 < tbar ∧
      (∀ t, tbar ≤ t → 1 < αbar t ∧
        ∀ β, 1 ≤ β → tuningBound Lf C1 C2 C3 t (αbar t) ≤ tuningBound Lf C1 C2 C3 t β) ∧
      StrictMonoOn αbar (Set.Ici tbar) ∧ Tendsto αbar atTop atTop := by
  let tbar := max 1 (8 * C3 / (Lf * C1)) + 1
  have htbar : 0 < tbar := by dsimp [tbar]; linarith [le_max_left (1 : ℝ) (8 * C3 / (Lf * C1))]
  have hex : ∀ t : ℝ, ∃ α : ℝ, tbar ≤ t → 1 < α ∧
      ∀ β, 1 ≤ β → tuningBound Lf C1 C2 C3 t α ≤ tuningBound Lf C1 C2 C3 t β := by
    intro t
    by_cases ht : tbar ≤ t
    · obtain ⟨α, hα, hc, ha, hm, hmin, hu⟩ := optimal_viscosity_parameter Lf C1 C2 C3 t
        hLf hC1 hC2 hC3 (by dsimp [tbar] at ht; linarith [le_max_left (1 : ℝ) (8 * C3 / (Lf * C1))])
        (by dsimp [tbar] at ht; linarith [le_max_right (1 : ℝ) (8 * C3 / (Lf * C1))])
      exact ⟨α, fun _ => ⟨hα, hmin⟩⟩
    · exact ⟨1, fun htt => (ht htt).elim⟩
  choose αbar hαbar using hex
  have hprops := optimal_viscosity_increases αbar Lf C1 C2 C3 tbar hLf hC1 hC2 hC3 htbar hαbar
  exact ⟨tbar, αbar, htbar, hαbar, hprops⟩


/-- Exact stationarity for the sharper bound: the coefficient derivative is
retained explicitly and cannot be dropped from the optimizer equation. -/
theorem sharp_optimal_viscosity_stationarity
    (Lf Cfast Cslow C3 t α d : ℝ) (C2 : ℝ → ℝ)
    (hα : 1 < α) (hC2 : HasDerivAt C2 d α)
    (hmin : ∀ β, 1 ≤ β → sharpTuningBound Lf Cfast Cslow C3 t α C2 ≤
      sharpTuningBound Lf Cfast Cslow C3 t β C2) :
    2 * C3 / t ^ 2 - Lf *
      (3 * Cfast * t / (2 * (α + 1) ^ (5 / 2 : ℝ)) +
        Cslow * t / (α + 1) ^ 2 + C2 α / (2 * (α + 1) ^ (3 / 2 : ℝ))) +
      Lf * d / (α + 1) ^ (1 / 2 : ℝ) = 0 := by
  have hm : IsMinOn (fun β => sharpTuningBound Lf Cfast Cslow C3 t β C2) (Set.Ici 1) α := hmin
  exact (hm.isLocalMin (Ici_mem_nhds hα)).hasDerivAt_eq_zero
    (sharpTuningBound_hasDerivAt Lf Cfast Cslow C3 t α d C2 (by linarith) hC2)

end AttouchComplexity
