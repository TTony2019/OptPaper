import Foundation.Differentiation.ODE

/-! Complete scalar Gronwall form sufficient for the comparison argument at
lines 593–603 of the paper. This is a proved specialization for that application,
not a transcription of the full statement of Brézis's book. -/

recall integral_gronwall_inequality
recall integral_gronwall_sqrt_inequality

namespace AttouchComplexity

/-- The squared integral inequality used before the trajectory comparison bound.
The nonnegative remainder is allowed to increase with time. -/
theorem comparison_integral_gronwall (s0 T : ℝ) (u a b : ℝ → ℝ)
    (hu : ContinuousOn u (Set.Icc s0 T))
    (ha : ContinuousOn a (Set.Icc s0 T))
    (hb : ContinuousOn b (Set.Icc s0 T))
    (hpos : ∀ s ∈ Set.Icc s0 T, 0 ≤ u s ∧ 0 ≤ a s ∧ 0 ≤ b s)
    (hmono : MonotoneOn b (Set.Icc s0 T))
    (hineq : ∀ s ∈ Set.Icc s0 T,
      u s ^ 2 ≤ 2 * (∫ τ in s0..s, a τ * u τ) + b s ^ 2) :
    ∀ s ∈ Set.Icc s0 T, u s ≤ (∫ τ in s0..s, a τ) + b s := by
  intro s hs
  have hsub : Set.Icc s0 s ⊆ Set.Icc s0 T :=
    fun t ht => ⟨ht.1, ht.2.trans hs.2⟩
  have hc : 0 ≤ b s := (hpos s hs).2.2
  have hbound := integral_gronwall_sqrt_inequality s0 s (b s) a u hc
    (ha.mono hsub) (hu.mono hsub)
    (fun t ht => (hpos t (hsub ht)).2.1) (by
      intro t ht
      have hi := hineq t (hsub ht)
      have hbt : 0 ≤ b t := (hpos t (hsub ht)).2.2
      have hbs : b t ≤ b s := hmono (hsub ht) hs ht.2
      have hsq : b t ^ 2 ≤ b s ^ 2 := by nlinarith
      linarith)
  have hfinal := hbound s ⟨hs.1, le_rfl⟩
  rw [abs_of_nonneg (hpos s hs).1] at hfinal
  linarith

end AttouchComplexity
