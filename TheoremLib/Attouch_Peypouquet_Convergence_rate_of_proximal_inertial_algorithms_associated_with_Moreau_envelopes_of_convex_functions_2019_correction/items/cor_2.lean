import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.thm_6

private theorem schedule_square_summable_local (a r : ℝ) (hr : 1 / 2 < r) (α : ℕ → ℝ)
    (hα : ∀ k, 1 ≤ k → α k = 1 - a / (k : ℝ) ^ r) :
    Summable (fun k => (1 - α k) ^ 2) := by
  rw [← summable_nat_add_iff 1 (G := ℝ)]
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * r)) :=
    Real.summable_one_div_nat_rpow.mpr (by nlinarith)
  have hp' : Summable (fun n : ℕ => a ^ 2 * (1 / (n : ℝ) ^ (2 * r))) := hp.mul_left _
  have htail : Summable (fun n : ℕ => a ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ (2 * r))) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff 1 (G := ℝ)).mpr hp'
  apply htail.congr
  intro n
  rw [hα (n + 1) (by omega)]
  symm
  have hsub : 1 - (1 - a / ((n + 1 : ℕ) : ℝ) ^ r) = a / ((n + 1 : ℕ) : ℝ) ^ r := by ring
  rw [hsub, div_pow]
  let z : ℝ := ((n + 1 : ℕ) : ℝ)
  have hpow : (z ^ r) ^ 2 = z ^ (2 * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring
  change a ^ 2 / (z ^ r) ^ 2 = a ^ 2 * (1 / z ^ (2 * r))
  rw [hpow]
  ring

/-- A lower bound for the accumulated deficit of a power schedule. -/
theorem schedule_sum_lower_local (a r : ℝ) (_ha : 0 < a) (α : ℕ → ℝ)
    (hα0 : 0 ≤ 1 - α 0)
    (hsched : ∀ k, 1 ≤ k → α k = 1 - a / (k : ℝ) ^ r) (k : ℕ) :
    a * (∑ i ∈ Finset.range k, 1 / (((i + 1 : ℕ) : ℝ) ^ r)) ≤
      ∑ i ∈ Finset.range (k + 1), (1 - α i) := by
  induction k with
  | zero => simpa using hα0
  | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hk : 1 ≤ k + 1 := by omega
      rw [hsched (k + 1) hk]
      have hterm : 1 - (1 - a / ((k + 1 : ℕ) : ℝ) ^ r) =
          a / ((k + 1 : ℕ) : ℝ) ^ r := by ring
      rw [hterm]
      rw [mul_add, div_eq_mul_inv]
      convert add_le_add ih le_rfl using 1
      all_goals ring

private theorem harmonic_exponential_comparison_local (a : ℝ) (ha : 0 < a) (α : ℕ → ℝ)
    (hsched : ∀ᶠ k in Filter.atTop, α k = 1 - a / (k : ℝ)) :
    Asymptotics.IsBigO Filter.atTop
      (fun k => Real.exp (-(2 / 3 : ℝ) * ∑ i ∈ Finset.range (k + 1), (1 - α i)))
      (fun k => (k : ℝ) ^ (-2 * a / 3)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsched
  let S (k : ℕ) := ∑ i ∈ Finset.range (k + 1), (1 - α i)
  let B (k : ℕ) := a * ∑ i ∈ Finset.range k, 1 / (1 + (i : ℝ))
  let D := B N - S N
  have hsum (k : ℕ) (hk : N ≤ k) : B k = D + S k := by
    induction k, hk using Nat.le_induction with
    | base => dsimp [D]; ring
    | succ j hj ih =>
        change a * (∑ i ∈ Finset.range (j + 1), 1 / (1 + (i : ℝ))) =
          D + ∑ i ∈ Finset.range (j + 1 + 1), (1 - α i)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
        change B j + a * (1 / (1 + (j : ℝ))) = D + (S j + (1 - α (j + 1)))
        rw [ih, hN (j + 1) (by omega)]
        push_cast
        rw [add_comm (j : ℝ) 1]
        ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp ((2 / 3 : ℝ) * D), ?_⟩
  filter_upwards [Filter.eventually_atTop.2 ⟨max N 1, fun k hk => hk⟩] with k hk
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hanti : AntitoneOn (fun x : ℝ => 1 / x) (Set.Icc 1 (1 + (k : ℝ))) := by
    intro x hx y hy hxy
    exact one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one hx.1) hxy
  have hint := hanti.integral_le_sum
  have heval : (∫ x : ℝ in 1..1 + (k : ℝ), 1 / x) = Real.log (1 + (k : ℝ)) := by
    rw [integral_one_div_of_pos (by norm_num) (by positivity), div_one]
  rw [heval] at hint
  have hbound : a * Real.log (1 + (k : ℝ)) ≤ D + S k := by
    rw [← hsum k (le_of_max_le_left hk)]
    exact mul_le_mul_of_nonneg_left hint ha.le
  have hneg := mul_le_mul_of_nonpos_left hbound (by norm_num : -(2 / 3 : ℝ) ≤ 0)
  have hnorm : -(2 / 3 : ℝ) * (a * Real.log (1 + (k : ℝ))) =
      Real.log (1 + (k : ℝ)) * (-2 * a / 3) := by ring
  rw [hnorm, mul_add] at hneg
  calc
    Real.exp (-(2 / 3 : ℝ) * S k) ≤
        Real.exp ((2 / 3 : ℝ) * D + Real.log (1 + (k : ℝ)) * (-2 * a / 3)) := by
      exact Real.exp_le_exp.mpr (by linarith only [hneg])
    _ = Real.exp ((2 / 3 : ℝ) * D) * (1 + (k : ℝ)) ^ (-2 * a / 3) := by
      rw [Real.exp_add, Real.rpow_def_of_pos (by positivity)]
    _ ≤ Real.exp ((2 / 3 : ℝ) * D) * (k : ℝ) ^ (-2 * a / 3) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Real.rpow_le_rpow_of_nonpos
      · exact_mod_cast (le_of_max_le_right hk : 1 ≤ k)
      · linarith
      · nlinarith

/-- The integral comparison for the reciprocal power sum. -/
theorem power_sum_lower_local (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (((k : ℝ) ^ (1 - r) - 1) / (1 - r)) ≤
      ∑ i ∈ Finset.range k, 1 / (((i + 1 : ℕ) : ℝ) ^ r) := by
  let f : ℝ → ℝ := fun x => x ^ (-r)
  have hanti : AntitoneOn f (Set.Icc 1 (1 + (k : ℝ))) := by
    intro x hx y hy hxy
    change y ^ (-r) ≤ x ^ (-r)
    rw [Real.rpow_neg (le_of_lt (lt_of_lt_of_le zero_lt_one hy.1)),
      Real.rpow_neg (le_of_lt (lt_of_lt_of_le zero_lt_one hx.1))]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hy.1) _)
      (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx.1) _)).mpr
      (Real.rpow_le_rpow (le_of_lt (lt_of_lt_of_le zero_lt_one hx.1)) hxy (le_of_lt hr0))
  have hint := hanti.integral_le_sum
  have heval : (∫ x : ℝ in 1..1 + (k : ℝ), f x) =
      (((1 + (k : ℝ)) ^ (1-r) - 1) / (1-r)) := by
    dsimp [f]
    rw [integral_rpow (Or.inl (by linarith : -1 < -r))]
    norm_num
    ring_nf
  rw [heval] at hint
  have hcast : (k : ℝ) ≤ 1 + (k : ℝ) := by linarith
  have hpow : (k : ℝ) ^ (1-r) ≤ (1 + (k : ℝ)) ^ (1-r) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by linarith)
  have hden : 0 < 1-r := by linarith
  have hsum : (∑ i ∈ Finset.range k, f (1 + (i : ℝ))) =
      ∑ i ∈ Finset.range k, 1 / (((i + 1 : ℕ) : ℝ) ^ r) := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f]
    rw [Real.rpow_neg (by positivity)]
    push_cast
    ring
  have hfrac : ((k : ℝ) ^ (1-r) - 1) / (1-r) ≤
      ((1 + (k : ℝ)) ^ (1-r) - 1) / (1-r) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hden)
    linarith
  rw [hsum] at hint
  exact hfrac.trans hint

/-- Exponentiating the power-sum lower bound gives the required rate comparison. -/
theorem power_exponential_comparison_local (a r c : ℝ) (ha : 0 < a) (hr0 : 0 < r)
    (hr1 : r < 1) (hc : 0 < c) (α : ℕ → ℝ) (hα0 : 0 ≤ 1 - α 0)
    (hsched : ∀ k, 1 ≤ k → α k = 1 - a / (k : ℝ) ^ r) :
    Asymptotics.IsBigO Filter.atTop
      (fun k => Real.exp (-c * ∑ i ∈ Finset.range (k + 1), (1 - α i)))
      (fun k => Real.exp (-c * a / (1-r) * (k : ℝ)^(1-r))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp (c * a / (1-r)), ?_⟩
  filter_upwards [] with k
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsum := schedule_sum_lower_local a r ha α hα0 hsched k
  have hpower := power_sum_lower_local r hr0 hr1 k
  have hbound : a * (((k : ℝ) ^ (1-r) - 1) / (1-r)) ≤
      ∑ i ∈ Finset.range (k + 1), (1 - α i) :=
    (mul_le_mul_of_nonneg_left hpower (le_of_lt ha)).trans hsum
  have hneg := mul_le_mul_of_nonpos_left hbound (le_of_lt (neg_lt_zero.mpr hc))
  have hid : -c * (a * (((k : ℝ) ^ (1-r) - 1) / (1-r))) =
      c * a / (1-r) + (-c * a / (1-r) * (k : ℝ)^(1-r)) := by ring
  rw [← hid]
  simpa [mul_assoc] using hneg

private theorem power_schedule_increment_isLittleO_local (a r : ℝ) (ha : 0 < a) (hr0 : 0 < r)
    (α : ℕ → ℝ) (hsched : ∀ k, 1 ≤ k → α k = 1 - a / (k : ℝ) ^ r) :
    Asymptotics.IsLittleO Filter.atTop (fun k => α (k + 1) - α k) (fun k => 1 - α k) := by
  have hpos : ∀ᶠ k : ℕ in Filter.atTop, 0 < 1 - α k :=
    Filter.eventually_atTop.2 ⟨1, fun k hk => by
      rw [hsched k hk]
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      simpa using div_pos ha (Real.rpow_pos_of_pos hkpos r)⟩
  apply (Asymptotics.isLittleO_iff_tendsto' (hpos.mono fun k hk hzero =>
    (ne_of_gt hk hzero).elim)).mpr
  have hfrac : Filter.Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hpow : Filter.Tendsto (fun k : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ r)
      Filter.atTop (nhds 1) := by
    simpa using ((Real.continuousAt_rpow_const 1 r (Or.inr hr0.le)).tendsto.comp hfrac)
  have hquot : Filter.Tendsto (fun k : ℕ => 1 - ((k : ℝ) / ((k : ℝ) + 1)) ^ r)
      Filter.atTop (nhds 0) := by
    have hconst : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds
    simpa using hconst.sub hpow
  apply hquot.congr'
  filter_upwards [Filter.eventually_atTop.2 ⟨1, fun k hk => hk⟩] with k hk
  rw [hsched k hk, hsched (k + 1) (by omega)]
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hskpos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hkpow : (k : ℝ) ^ r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hkpos _)
  have hskpow : ((k + 1 : ℕ) : ℝ) ^ r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hskpos _)
  push_cast
  rw [Real.div_rpow hkpos.le (by positivity)]
  field_simp [ne_of_gt ha]
  ring

/-- Explicit strong-minimum decay rates for finite-valued objectives with bounded smoothing,
constant steps, and an eventual harmonic schedule in part (i). -/
theorem explicit_strong_minimum_rates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → ℝ) (x y : ℕ → H) (xstar : H) (W : ℕ → ℝ)
    (α ρ μ t : ℕ → ℝ) (M : ∀ k, MoreauData H Φ (μ k))
    (L : ∀ k, MoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k, MoreauData H (L k).envelope (ripaS ρ μ k))
    (hy : ∀ k : ℕ, 1 ≤ k → y k = x k + α k • (x k - x (k - 1)))
    (hx : ∀ k : ℕ, 1 ≤ k → x (k + 1) = (1 - ρ k) • y k + ρ k • (M k).prox (y k))
    (hαt : ∀ k, α k = (t k - 1) / t (k + 1))
    (hW : ∀ k, W k = (L k).envelope (x k) - sInf (Set.range Φ) +
      (2 * ripaS ρ μ k)⁻¹ * ‖x (k - 1) - x k‖ ^ 2)
    (hA : RealStandingAssumptions H Φ α ρ μ) (hstrong : HasStrongMinimum Φ xstar)
    (hαzero : α 0 ∈ Set.Icc 0 1)
    (hdelta_anti : Antitone (fun k => 1 - α k))
    (hdelta_to_zero : Filter.Tendsto (fun k => 1 - α k) Filter.atTop (nhds 0))
    (hdelta_nonsummable : ¬ Summable (fun k => 1 - α k))
    (hμ_bdd : BddAbove (Set.range μ))
    (hconst : ∀ k, ripaS ρ μ k = ripaS ρ μ 0)
    (a r : ℝ) (ha : 0 < a) :
    ((∀ᶠ k in Filter.atTop, α k = 1 - a / (k : ℝ)) →
      Asymptotics.IsBigO Filter.atTop W (fun k => (k : ℝ) ^ (-2 * a / 3))) ∧
    ((∀ k, 1 ≤ k → α k = 1 - a / (k : ℝ)^r) → 1 / 2 < r → r < 1 →
      Asymptotics.IsBigO Filter.atTop W
        (fun k => Real.exp (-2 * a / (3 * (1-r)) * (k : ℝ)^(1-r)))) ∧
    ((∀ k, 1 ≤ k → α k = 1 - a / (k : ℝ)^r) → 0 < r → r < 1 → ∀ m, 0 < m → m < 2/3 →
      Asymptotics.IsBigO Filter.atTop W
        (fun k => Real.exp (-m * a / (1-r) * (k : ℝ)^(1-r)))) := by
  have hαunit (k : ℕ) : α k ∈ Set.Icc 0 1 := by
    cases k with
    | zero => exact hαzero
    | succ k => exact hA.alpha_mem (k + 1) (by omega)
  have hrate := strong_minimum_ripa_rate Φ x y xstar W α ρ μ t M L MS L hA ⟨hy, hx⟩ hαt hW
    hstrong hαunit hA.k0 hdelta_anti hdelta_to_zero hdelta_nonsummable
    hμ_bdd hconst
  rcases hrate with ⟨hsmall_rate, hsquare_rate, _, _, _⟩
  constructor
  · intro hsched
    let α' (k : ℕ) := 1 - a / (k : ℝ)
    have hsquare' : Summable (fun k => (1 - α' k) ^ 2) :=
      schedule_square_summable_local a 1 (by norm_num) α' (by intro k _; simp [α'])
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsched
    have hsquare : Summable (fun k => (1 - α k) ^ 2) := by
      rw [← summable_nat_add_iff N]
      apply ((summable_nat_add_iff N).mpr hsquare').congr
      intro k
      rw [hN (k + N) (by omega)]
    have hbase := hsquare_rate hsquare
    exact hbase.trans (harmonic_exponential_comparison_local a ha α hsched)
  constructor
  · intro hsched hr_lower hr_upper
    have hsquare : Summable (fun k => (1 - α k) ^ 2) :=
      schedule_square_summable_local a r hr_lower α hsched
    have hbase := hsquare_rate hsquare
    refine hbase.trans ?_
    convert power_exponential_comparison_local a r (2 / 3) ha (by linarith) hr_upper
      (by norm_num) α (sub_nonneg.mpr hαzero.2) hsched using 1
    ext k
    congr 1
    have hne : 1 - r ≠ 0 := by linarith
    field_simp
  · intro hsched hr_lower hr_upper m hm0 hmupper
    have hinc := power_schedule_increment_isLittleO_local a r ha hr_lower α hsched
    have hbase := hsmall_rate hinc m hm0 hmupper
    exact hbase.trans (power_exponential_comparison_local a r m ha hr_lower hr_upper hm0 α
      (sub_nonneg.mpr hαzero.2) hsched)
