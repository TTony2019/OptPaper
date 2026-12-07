import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_7
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_8

private theorem cannot_tendsto_zero_of_eventually_gt (γ : ℕ → ℝ) {c : ℝ}
    (hc : 0 < c) (hbound : ∀ᶠ k in Filter.atTop, c < γ k) :
    ¬ Filter.Tendsto γ Filter.atTop (nhds 0) := by
  intro htend
  have hc0 : c ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (hbound.mono fun _ hk => hk.le)
  exact hc.not_ge hc0

/-- Remark 5.2: with fixed positive h and L, each damping threshold in
    Theorems 5.1 and 5.2 excludes asymptotically vanishing damping. -/
theorem rem_3 (h L : ℝ) (γ : ℕ → ℝ) (hh : 0 < h) (hL : 0 < L) :
    (∀ᶠ k in Filter.atTop, max (2 * h * L) (L / 2) < γ k) ∨
      (∀ᶠ k in Filter.atTop, max (L / (2 * h)) (max (2 * L) (L * h)) < γ k) →
    ¬ Filter.Tendsto γ Filter.atTop (nhds 0) := by
  rintro (hC2 | hC3)
  · exact cannot_tendsto_zero_of_eventually_gt γ
      (lt_max_of_lt_right (by positivity : 0 < L / 2)) hC2
  · exact cannot_tendsto_zero_of_eventually_gt γ
      (lt_max_of_lt_left (by positivity : 0 < L / (2 * h))) hC3
