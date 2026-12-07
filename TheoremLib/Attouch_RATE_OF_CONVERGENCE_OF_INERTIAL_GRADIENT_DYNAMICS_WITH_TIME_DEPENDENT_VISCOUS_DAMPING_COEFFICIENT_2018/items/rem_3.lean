import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.thm_1
import Mathlib

open Filter Topology

private theorem damping_transfer_margins {r r' : ℝ} (hr' : 0 < r')
    (hrr : r' < r) :
    ∃ A B : ℝ, 1 < A ∧ 0 < B ∧ B < 1 ∧ r' ^ 2 * A ^ 3 ≤ B * r ^ 2 := by
  have hr : 0 < r := lt_trans hr' hrr
  let a : ℝ := Real.sqrt (r' / r)
  let A : ℝ := Real.sqrt (r / r')
  let B : ℝ := (1 + a) / 2
  have hq_pos : 0 < r' / r := div_pos hr' hr
  have hq_lt : r' / r < 1 := (div_lt_one hr).mpr hrr
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = r' / r := by
    dsimp [a]
    rw [Real.sq_sqrt (le_of_lt hq_pos)]
  have ha_lt : a < 1 := by
    nlinarith
  have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hA_sq : A ^ 2 = r / r' := by
    dsimp [A]
    rw [Real.sq_sqrt (le_of_lt (div_pos hr hr'))]
  have hprod_sq : (a * A) ^ 2 = 1 := by
    rw [mul_pow, ha_sq, hA_sq]
    field_simp
  have hprod : a * A = 1 := by
    have hprod_nonneg : 0 ≤ a * A := mul_nonneg ha_nonneg hA_nonneg
    nlinarith
  have hA_gt : 1 < A := by
    nlinarith
  have hB_pos : 0 < B := by
    dsimp [B]
    positivity
  have hB_lt : B < 1 := by
    dsimp [B]
    linarith
  have hmargin_eq : r' ^ 2 * A ^ 3 = r ^ 2 * a := by
    have hA_ne : A ≠ 0 := ne_of_gt (lt_trans zero_lt_one hA_gt)
    field_simp [pow_succ, hprod] at *
    ring_nf at *
    nlinarith
  have ha_le_B : a ≤ B := by
    dsimp [B]
    linarith
  refine ⟨A, B, hA_gt, hB_pos, hB_lt, ?_⟩
  rw [hmargin_eq]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left ha_le_B (sq_nonneg r)

/-- A restricted form of Remark 3: asymptotics of both the coefficient and its
second derivative transfer the fixed damping inequality to every smaller
positive coefficient. The admissible coefficient is explicit because
`SatisfiesDampingCondition` existentially quantifies it. -/
theorem damping_condition_transfer_of_derivative_asymptotics
    (γ γ' : ℝ → ℝ) (r r' : ℝ)
    (h : 0 < r ∧ r ≤ 1 / 3 ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t)
    (hregular : ∃ T, ContDiffOn ℝ 2 γ (Set.Ici T) ∧ ContDiffOn ℝ 2 γ' (Set.Ici T))
    (hpos : ∃ T, ∀ t, T ≤ t → 0 < γ t ∧ 0 < γ' t)
    (hγ : Tendsto (fun t => γ' t / γ t) Filter.atTop (nhds 1))
    (hγdd : Tendsto (fun t => deriv (deriv γ') t / deriv (deriv γ) t)
      Filter.atTop (nhds 1)) (hr' : 0 < r' ∧ r' < r) :
    0 < r' ∧ r' ≤ 1 / 3 ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      2 * r' ^ 2 * γ' t ^ 3 ≤ deriv (deriv γ') t := by
  rcases h with ⟨hr, hr_le, T₀, hsource⟩
  rcases damping_transfer_margins hr'.1 hr'.2 with ⟨A, B, hA, hB_pos, hB, hmargin⟩
  refine ⟨hr'.1, le_trans (le_of_lt hr'.2) hr_le, ?_⟩
  have hratioγ : ∀ᶠ t in atTop, γ' t / γ t ≤ A :=
    (hγ.eventually (eventually_lt_nhds hA)).mono fun _ ht => le_of_lt ht
  have hratioDD : ∀ᶠ t in atTop,
      B ≤ deriv (deriv γ') t / deriv (deriv γ) t :=
    (hγdd.eventually (eventually_gt_nhds hB)).mono fun _ ht => le_of_lt ht
  rcases Filter.eventually_atTop.1 hratioγ with ⟨Tγ, hratioγ⟩
  rcases Filter.eventually_atTop.1 hratioDD with ⟨Tdd, hratioDD⟩
  rcases hpos with ⟨Tpos, hpos⟩
  refine ⟨max T₀ (max Tpos (max Tγ Tdd)), ?_⟩
  intro t ht
  have ht₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have htrest : max Tpos (max Tγ Tdd) ≤ t := le_trans (le_max_right _ _) ht
  have htpos : Tpos ≤ t := le_trans (le_max_left _ _) htrest
  have htratios : max Tγ Tdd ≤ t := le_trans (le_max_right _ _) htrest
  have htγ : Tγ ≤ t := le_trans (le_max_left _ _) htratios
  have htdd : Tdd ≤ t := le_trans (le_max_right _ _) htratios
  have hγ_pos : 0 < γ t := (hpos t htpos).1
  have hγ'_pos : 0 < γ' t := (hpos t htpos).2
  have hsource_t : 2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t := hsource t ht₀
  have hratioγ_t : γ' t / γ t ≤ A := hratioγ t htγ
  have hratioDD_t : B ≤ deriv (deriv γ') t / deriv (deriv γ) t := hratioDD t htdd
  have hdd_pos : 0 < deriv (deriv γ) t := by
    have hlower : 0 < 2 * r ^ 2 * γ t ^ 3 := by positivity
    exact lt_of_lt_of_le hlower hsource_t
  have hγ_mul : γ' t ≤ A * γ t := (div_le_iff₀ hγ_pos).mp hratioγ_t
  have hdd_mul : B * deriv (deriv γ) t ≤ deriv (deriv γ') t :=
    (le_div_iff₀ hdd_pos).mp hratioDD_t
  calc
    2 * r' ^ 2 * γ' t ^ 3 ≤ 2 * r' ^ 2 * (A * γ t) ^ 3 := by
      have hcoef : 0 ≤ 2 * r' ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_of_lt hγ'_pos) hγ_mul 3) hcoef
    _ = (r' ^ 2 * A ^ 3) * (2 * γ t ^ 3) := by ring
    _ ≤ (B * r ^ 2) * (2 * γ t ^ 3) := by
      exact mul_le_mul_of_nonneg_right hmargin (by positivity)
    _ = B * (2 * r ^ 2 * γ t ^ 3) := by ring
    _ ≤ B * deriv (deriv γ) t := by
      exact mul_le_mul_of_nonneg_left hsource_t (le_of_lt hB_pos)
    _ ≤ deriv (deriv γ') t := hdd_mul
