import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_1

namespace AttouchRate

/-- The real arithmetic from the finite-energy branch of Fact 2. -/
private lemma finite_energy_term_bounds
    (s alpha gap normSq reference : ℝ) (k : ℕ)
    (hs : 0 < s) (halpha : 3 ≤ alpha) (hgap0 : 0 ≤ gap) (hnormSq : 0 ≤ normSq)
    (hEk_le : (2 * s / (alpha - 1)) * ((k : ℝ) + alpha - 2)^2 * gap +
      (alpha - 1) * normSq ≤ reference) :
    gap ≤ (alpha - 1) * reference / (2 * s * ((k : ℝ) + alpha - 2)^2) ∧
      normSq ≤ reference / (alpha - 1) := by
  have halpha1 : 0 < alpha - 1 := by
    linarith
  have halpha1ne : alpha - 1 ≠ 0 := ne_of_gt halpha1
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hqpos : 0 < (k : ℝ) + alpha - 2 := by
    linarith
  have hq2pos : 0 < ((k : ℝ) + alpha - 2)^2 := sq_pos_of_pos hqpos
  have hcoef0 : 0 < 2 * s / (alpha - 1) :=
    div_pos (mul_pos (by norm_num) hs) halpha1
  have hApos : 0 < (2 * s / (alpha - 1)) * ((k : ℝ) + alpha - 2)^2 :=
    mul_pos hcoef0 hq2pos
  have hfirst0 : 0 ≤ (2 * s / (alpha - 1)) * ((k : ℝ) + alpha - 2)^2 * gap :=
    mul_nonneg hApos.le hgap0
  have hsecond0 : 0 ≤ (alpha - 1) * normSq :=
    mul_nonneg halpha1.le hnormSq
  have hfirst_le : (2 * s / (alpha - 1)) * ((k : ℝ) + alpha - 2)^2 * gap ≤ reference := by
    linarith
  have hsecond_le : (alpha - 1) * normSq ≤ reference := by
    linarith
  have hden1pos : 0 < 2 * s * ((k : ℝ) + alpha - 2)^2 :=
    mul_pos (mul_pos (by norm_num) hs) hq2pos
  have hobj : gap ≤ (alpha - 1) * reference / (2 * s * ((k : ℝ) + alpha - 2)^2) := by
    apply (le_div_iff₀ hden1pos).2
    have hfirst_scaled := mul_le_mul_of_nonneg_left hfirst_le halpha1.le
    have hcoeff_eq :
        gap * (2 * s * ((k : ℝ) + alpha - 2)^2) =
          (alpha - 1) * ((2 * s / (alpha - 1)) * ((k : ℝ) + alpha - 2)^2 * gap) := by
      field_simp [halpha1ne]
    rw [hcoeff_eq]
    exact hfirst_scaled
  have hnorm : normSq ≤ reference / (alpha - 1) := by
    apply (le_div_iff₀ halpha1).2
    simpa [mul_comm] using hsecond_le
  exact ⟨hobj, hnorm⟩

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (hyp : HypothesisH H) {alpha : ℝ}
  (run : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha) (halpha : 3 ≤ alpha)
  (xstar : H) (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))

local notation "Θ" => (fun u => hyp.psi u + (hyp.phi u : EReal))
local notation "Z" => zSequence run.x run.y alpha (lt_of_lt_of_le (by norm_num) halpha)
local notation "E" => lyapunovEnergy hyp run halpha xstar hxstar

/-- Compare the energies from index one using Fact 1. -/
private lemma energy_le_reference (k : ℕ) (hk : 1 ≤ k) : E k hk ≤ E 1 le_rfl := by
  let energyFromOne : ℕ → EReal := fun n => E (n + 1) (by omega)
  have hstep := (energy_nonincreasing_and_converges hyp run halpha xstar hxstar).1
  have hanti : Antitone energyFromOne :=
    antitone_nat_of_succ_le (fun n => hstep (n + 1) (by omega))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa only [energyFromOne, Nat.add_comm 1 n] using
    (hanti (Nat.zero_le n) : energyFromOne n ≤ energyFromOne 0)

/-- The objective avoids bottom, and the minimum and finite-energy iterates avoid top. -/
private lemma fact2_objective_finiteness (k : ℕ) (hk : 1 ≤ k) :
    (∀ u : H, Θ u ≠ ⊥) ∧
      Θ xstar < ⊤ ∧
      (E k hk < ⊤ → Θ (run.x k) < ⊤) := by
  have hbot (u : H) : Θ u ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hyp.psi_proper.1 u, EReal.coe_ne_bot _⟩
  have hmin : Θ xstar < ⊤ := by
    obtain ⟨u, hu⟩ := hyp.psi_proper.2
    exact (hxstar u).trans_lt (EReal.add_lt_top hu.ne (EReal.coe_ne_top _))
  refine ⟨hbot, hmin, fun hfinite => lt_top_iff_ne_top.mpr ?_⟩
  intro htop
  have ha : 0 < alpha - 1 := by linarith
  have hs := hyp.s_pos
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hq : 0 < (k : ℝ) + alpha - 2 := by linarith
  have hw : 0 < (2 * hyp.s / (alpha - 1)) * ((k : ℝ) + alpha - 2)^2 := by
    positivity
  apply hfinite.ne
  change
    (((2 * hyp.s / (alpha - 1)) * ((k : ℝ) + alpha - 2)^2 : ℝ) : EReal) *
        (Θ (run.x k) - Θ xstar) + (((alpha - 1) * ‖Z k - xstar‖^2 : ℝ) : EReal) = ⊤
  rw [htop, ← EReal.coe_toReal hmin.ne (hbot xstar), EReal.top_sub_coe,
    EReal.coe_mul_top_of_pos hw, EReal.top_add_coe]

/-- Fact 2 with the reference energy at index one. -/
theorem energy_term_bounds (k : ℕ) (hk : 1 ≤ k) :
    Θ (run.x k) - minimumValue Θ xstar hxstar ≤
        (((alpha - 1) / (2 * hyp.s * ((k : ℝ) + alpha - 2)^2) : ℝ) : EReal) * E 1 le_rfl ∧
      ((‖Z k - xstar‖^2 : ℝ) : EReal) ≤
        (((alpha - 1)⁻¹ : ℝ) : EReal) * E 1 le_rfl := by
  have ha : 0 < alpha - 1 := by linarith
  have hs := hyp.s_pos
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hq : 0 < (k : ℝ) + alpha - 2 := by linarith
  have hden : 0 < 2 * hyp.s * ((k : ℝ) + alpha - 2)^2 := by positivity
  by_cases href : E 1 le_rfl = ⊤
  · rw [href, EReal.coe_mul_top_of_pos (div_pos ha hden),
      EReal.coe_mul_top_of_pos (inv_pos.mpr ha)]
    exact ⟨le_top, le_top⟩
  have hcompare := energy_le_reference hyp run halpha xstar hxstar k hk
  have hrefFinite : E 1 le_rfl < ⊤ := lt_top_iff_ne_top.mpr href
  obtain ⟨hbot, hmin, hkFinite⟩ := fact2_objective_finiteness hyp run halpha xstar hxstar k hk
  have hminCoe := EReal.coe_toReal hmin.ne (hbot xstar)
  have hgapCoe (j : ℕ) (hj : Θ (run.x j) < ⊤) :
      ((((Θ (run.x j)).toReal - (Θ xstar).toReal) : ℝ) : EReal) =
        Θ (run.x j) - Θ xstar := by
    rw [EReal.coe_sub, EReal.coe_toReal hj.ne (hbot _), hminCoe]
  have henergyCoe (j : ℕ) (hj : 1 ≤ j) (hfin : Θ (run.x j) < ⊤) :
      E j hj =
        (((2 * hyp.s / (alpha - 1)) * ((j : ℝ) + alpha - 2)^2 *
          ((Θ (run.x j)).toReal - (Θ xstar).toReal) + (alpha - 1) * ‖Z j - xstar‖^2 : ℝ) :
          EReal) := by
    simp only [lyapunovEnergy, minimumValue]
    rw [← hgapCoe j hfin, ← EReal.coe_mul, ← EReal.coe_add]
  have hobjFinite := hkFinite (hcompare.trans_lt hrefFinite)
  have hrefObjFinite :=
    (fact2_objective_finiteness hyp run halpha xstar hxstar 1 le_rfl).2.2 hrefFinite
  have hrefBot : E 1 le_rfl ≠ ⊥ := by
    rw [henergyCoe 1 le_rfl hrefObjFinite]
    exact EReal.coe_ne_bot _
  have hrefCoe := EReal.coe_toReal href hrefBot
  have hgap : 0 ≤ (Θ (run.x k)).toReal - (Θ xstar).toReal := by
    apply sub_nonneg.mpr
    apply EReal.coe_le_coe_iff.mp
    rw [hminCoe, EReal.coe_toReal hobjFinite.ne (hbot _)]
    exact hxstar (run.x k)
  rw [henergyCoe k hk hobjFinite, ← hrefCoe, EReal.coe_le_coe_iff] at hcompare
  obtain ⟨hobj, hnorm⟩ :=
    finite_energy_term_bounds hyp.s alpha _ _ _ k hs halpha hgap (sq_nonneg _) hcompare
  rw [minimumValue, ← hgapCoe k hobjFinite, ← hrefCoe, ← EReal.coe_mul, ← EReal.coe_mul,
    EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact ⟨by simpa only [div_eq_mul_inv, mul_right_comm] using hobj,
    by simpa only [div_eq_mul_inv, mul_comm] using hnorm⟩

end

end AttouchRate
