import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_3
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_4

namespace AttouchRate

private theorem reciprocal_shift_tendsto_atTop :
    Filter.Tendsto (fun alpha : ℝ => (alpha - 3)⁻¹)
      (nhdsWithin 3 (Set.Ioi 3)) Filter.atTop := by
  have hshift : Filter.Tendsto (fun alpha : ℝ => alpha - 3)
      (nhdsWithin 3 (Set.Ioi 3)) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hbase : Filter.Tendsto (fun alpha : ℝ => alpha - 3) (nhds 3) (nhds 0) := by
        simpa using
          (continuousAt_id.sub (continuousAt_const : ContinuousAt (fun _ : ℝ => (3 : ℝ)) 3)).tendsto
      exact hbase.mono_left inf_le_left
    · filter_upwards [self_mem_nhdsWithin] with alpha halpha
      exact sub_pos.mpr (show 3 < alpha from halpha)
  exact tendsto_inv_nhdsGT_zero.comp hshift

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (hyp : HypothesisH H) (x₁ xstar : H)
  (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))
  (runs : ∀ α : ℝ, 3 < α → AcceleratedForwardBackward hyp.phi hyp.psi hyp.s α)

local notation "Θ" => (fun u => hyp.psi u + (hyp.phi u : EReal))
local notation "C" => ((2 * hyp.s : ℝ) * (EReal.toReal (Θ x₁) - EReal.toReal (Θ xstar)) + ‖x₁ - xstar‖ ^ 2)

private noncomputable def factBound (scale : ℝ) (α : ℝ) : EReal :=
  if h : 3 < α then
    ((scale * (α - 1) / (α - 3) : ℝ) : EReal) *
      lyapunovEnergy hyp (runs α h) h.le xstar hxstar 1 le_rfl
  else 0

include hxstar in
/-- With the problem and first iterate fixed, classify the two upper bounds at α = 3. -/
theorem weighted_bounds_diverge_at_critical_parameter
    (hstart : ∀ α h, (runs α h).x 1 = x₁) :
    let limit : EReal := if Θ x₁ = ⊤ ∨ 0 < C then ⊤ else 0
    Filter.Tendsto (factBound hyp xstar hxstar runs (1 / (2 * hyp.s)))
      (nhdsWithin 3 (Set.Ioi 3)) (nhds limit) ∧
    Filter.Tendsto (factBound hyp xstar hxstar runs 2)
      (nhdsWithin 3 (Set.Ioi 3)) (nhds limit) ∧
    (x₁ = xstar → ∀ α : ℝ, 3 < α →
      factBound hyp xstar hxstar runs (1 / (2 * hyp.s)) α = 0 ∧
      factBound hyp xstar hxstar runs 2 α = 0) := by
  dsimp only
  have hbot (u : H) : Θ u ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hyp.psi_proper.1 u, EReal.coe_ne_bot _⟩
  have hmin : Θ xstar < ⊤ := by
    obtain ⟨u, hu⟩ := hyp.psi_proper.2
    exact (hxstar u).trans_lt (EReal.add_lt_top hu.ne (EReal.coe_ne_top _))
  have hmincoe := EReal.coe_toReal hmin.ne (hbot xstar)
  have hs := hyp.s_pos
  have henergy (α : ℝ) (h : 3 < α) :
      lyapunovEnergy hyp (runs α h) h.le xstar hxstar 1 le_rfl =
        if Θ x₁ = ⊤ then ⊤ else (((α - 1) * C : ℝ) : EReal) := by
    have hz := (runs α h).zSequence_eq_iterate h.le 1 le_rfl
    norm_num at hz
    change zSequence (runs α h).x (runs α h).y α _ 1 = (runs α h).x 1 at hz
    unfold lyapunovEnergy minimumValue
    simp only [hz, hstart α h, Nat.cast_one]
    have ha : 0 < α - 1 := by linarith
    by_cases hx : Θ x₁ = ⊤
    · rw [if_pos hx]
      dsimp only at hx hmincoe
      have hweight : 0 < (2 * hyp.s / (α - 1)) * (1 + α - 2)^2 :=
        mul_pos (div_pos (mul_pos (by norm_num) hs) ha)
          (sq_pos_of_pos (by linarith))
      rw [hx, ← hmincoe, EReal.top_sub_coe,
        EReal.coe_mul_top_of_pos hweight, EReal.top_add_coe]
    · rw [if_neg hx]
      have hxcoe := EReal.coe_toReal hx (hbot x₁)
      dsimp only at hxcoe hmincoe
      rw [← hxcoe, ← hmincoe,
        ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add]
      simp only [EReal.toReal_coe]
      congr 1
      field_simp [ha.ne']
      <;> ring
  have hstationaryBound (heq : x₁ = xstar) (α : ℝ) (hα : 3 < α) (scale : ℝ) :
      factBound hyp xstar hxstar runs scale α = 0 := by
    have hfinite : Θ x₁ ≠ ⊤ := by simpa only [heq] using hmin.ne
    have hzero : C = 0 := by simp [heq]
    rw [factBound, dif_pos hα, henergy α hα, if_neg hfinite, hzero]
    simp
  suffices h : ∀ scale : ℝ, 0 < scale →
      Filter.Tendsto (factBound hyp xstar hxstar runs scale)
        (nhdsWithin 3 (Set.Ioi 3)) (nhds (if Θ x₁ = ⊤ ∨ 0 < C then ⊤ else 0)) by
    exact ⟨h _ (by positivity), h _ (by norm_num), fun heq α hα =>
      ⟨hstationaryBound heq α hα _, hstationaryBound heq α hα _⟩⟩
  intro scale hscale
  by_cases hx : Θ x₁ = ⊤
  · rw [if_pos (Or.inl hx)]
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with α hα
    have h : 3 < α := hα
    have ha : 0 < α - 1 := by linarith
    rw [factBound, dif_pos h, henergy α h, if_pos hx,
      EReal.coe_mul_top_of_pos (div_pos (mul_pos hscale ha) (sub_pos.mpr h))]
  have hgap : 0 ≤ EReal.toReal (Θ x₁) - EReal.toReal (Θ xstar) := by
    apply sub_nonneg.mpr
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_toReal hx (hbot x₁), hmincoe]
    exact hxstar x₁
  by_cases hc : 0 < C
  · rw [if_pos (Or.inr hc)]
    have hbase : Filter.Tendsto (fun α : ℝ => scale * (α - 1)^2 * C)
        (nhdsWithin 3 (Set.Ioi 3)) (nhds (scale * (3 - 1)^2 * C)) :=
      (show Continuous (fun α : ℝ => scale * (α - 1)^2 * C) by fun_prop).continuousAt.tendsto.mono_left inf_le_left
    have htop := hbase.pos_mul_atTop (by positivity) reciprocal_shift_tendsto_atTop
    apply Filter.Tendsto.congr' _ (EReal.tendsto_coe_atTop.comp htop)
    filter_upwards [self_mem_nhdsWithin] with α hα
    have h : 3 < α := hα
    rw [factBound, dif_pos h, henergy α h, if_neg hx, ← EReal.coe_mul]
    exact congrArg (fun r : ℝ => (r : EReal))
      (show scale * (α - 1)^2 * C * (α - 3)⁻¹ =
          (scale * (α - 1) / (α - 3)) * ((α - 1) * C) by
        simp only [div_eq_mul_inv, pow_two]
        ac_rfl)
  · rw [if_neg (not_or.mpr ⟨hx, hc⟩)]
    have hz : C = 0 := le_antisymm (le_of_not_gt hc)
      (add_nonneg (mul_nonneg (by positivity) hgap) (sq_nonneg _))
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with α hα
    have h : 3 < α := hα
    rw [factBound, dif_pos h, henergy α h, if_neg hx, hz]
    simp

end

end AttouchRate
