import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_4
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.thm_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_lem_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_1

private theorem summable_of_nonnegative_le_successive_difference_local
    (A b : ℕ -> ℝ) (hA : ∀ k, 0 ≤ A k) (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k, b k ≤ A k - A (k + 1)) : Summable b := by
  apply summable_of_sum_range_le hb
  intro n
  calc
    ∑ k ∈ Finset.range n, b k ≤ ∑ k ∈ Finset.range n, (A k - A (k + 1)) := by
      exact Finset.sum_le_sum fun k _ => hstep k
    _ = A 0 - A n := by rw [Finset.sum_range_sub']
    _ ≤ A 0 := sub_le_self _ (hA n)

private theorem summable_from_tail_energy_local (E a v : ℕ -> ℝ)
    (hE : ∀ k, 0 ≤ E k) (ha : ∀ k, 0 ≤ a k) (hv : ∀ k, 0 ≤ v k)
    (hsum : Summable a)
    (hstep : ∀ k, E (k + 1) - a k + v k ≤ E k) : Summable v := by
  let T : ℕ → ℝ := fun k => ∑' j, a (j + k)
  let B : ℕ → ℝ := fun k => E k + T k
  have htailSum (k : ℕ) : Summable (fun j : ℕ => a (j + k)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff k).mpr hsum
  have hT0 (k : ℕ) : 0 ≤ T k := by
    exact tsum_nonneg (fun j => ha (j + k))
  have htail (k : ℕ) : T k = a k + T (k + 1) := by
    calc
      T k = ∑' j, a (j + k) := rfl
      _ = ∑ j ∈ Finset.range 1, a (j + k) + ∑' j, a ((j + 1) + k) :=
        ((htailSum k).sum_add_tsum_nat_add 1).symm
      _ = a k + T (k + 1) := by
        simp [T, Nat.add_comm, Nat.add_left_comm]
  have hB0 (k : ℕ) : 0 ≤ B k := add_nonneg (hE k) (hT0 k)
  have hBstep (k : ℕ) : v k ≤ B k - B (k + 1) := by
    have hs := hstep k
    dsimp [B]
    rw [htail k]
    nlinarith
  exact summable_of_nonnegative_le_successive_difference_local B v hB0 hv hBstep

private theorem tendsto_zero_of_tendsto_sq_zero_local {a : ℕ -> ℝ}
    (h : Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hsqrt : Filter.Tendsto (fun k => Real.sqrt (a k ^ 2)) Filter.atTop (nhds 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp h)
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hsqrt

theorem ripa_little_o_rates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal) (xstar : H)
    (A : StandingAssumptions H Φ α ρ μ) (hmin : ∀ v, Φ xstar ≤ Φ v)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k))
    (L : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k (hk : 1 ≤ k), ExtendedMoreauData H (L k hk).envelope (ripaS ρ μ k))
    (hgen : RIPA x y α ρ μ Φ M) (hK : HasK1Plus (inertialT α)) :
    let t (n : ℕ) := inertialT α (n + 1)
    let s (n : ℕ) := ripaS ρ μ (n + 1)
    let S (n : ℕ) := ∑ i ∈ Finset.range (n + 1), t i
    let m := (sInf (Set.range Φ)).toReal
    let gap (n : ℕ) := ((L (n + 1) (by omega)).envelope (x (n + 1))).toReal - m
    let p (n : ℕ) := (L (n + 1) (by omega)).prox (x (n + 1))
    let E (n : ℕ) := inertialE A x (n + 1) (by omega)
    Filter.Tendsto (fun n => S n * gap n) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => Real.sqrt (S n / s n) * ‖x (n + 1) - x n‖)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => S n * ((Φ (p n)).toReal - m)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => Real.sqrt (S n / μ (n + 1)) * ‖x (n + 1) - p n‖)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto E Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => t n ^ 2 * ((Φ (p n)).toReal - m)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => t n / Real.sqrt (μ (n + 1)) * ‖x (n + 1) - p n‖)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => t n / Real.sqrt (s n) * ‖x (n + 1) - x n‖)
      Filter.atTop (nhds 0) := by
  intro t s S m gap p E
  let W (n : ℕ) := inertialW A x (n + 1) (by omega)
  let ell (n : ℕ) := ripaLambda ρ μ (n + 1)
  have hspos (n : ℕ) : 0 < s n := A.s_pos _ (by omega)
  have hμpos (n : ℕ) : 0 < μ (n + 1) := A.mu_pos _ (by omega)
  have hellpos (n : ℕ) : 0 < ell n := A.lambda_pos _ (by omega)
  have ht_ge_one (n : ℕ) : 1 ≤ t n := by
    change 1 ≤ 1 + _
    apply le_add_of_nonneg_right (tsum_nonneg fun l => ?_)
    split
    · exact Finset.prod_nonneg fun j hj =>
        (A.alpha_mem j ((Nat.succ_pos n).trans_le (Finset.mem_Icc.mp hj).1)).1
    · exact le_rfl
  have ht0 (n : ℕ) : 0 ≤ t n := zero_le_one.trans (ht_ge_one n)
  obtain ⟨c, hc0, hc1, hc⟩ := hK
  have hK1 : HasK1 (inertialT α) := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (hc (n + 1) hk).trans (mul_le_of_le_one_left (ht0 (n + 1)) hc1.le)
  have hKstep (n : ℕ) : t (n + 1) ^ 2 - t n ^ 2 ≤ t (n + 1) :=
    hK1 (n + 1) (by omega)
  have hmin_eq : sInf (Set.range Φ) = Φ xstar :=
    le_antisymm (sInf_le ⟨xstar, rfl⟩) (le_sInf (by rintro _ ⟨u, rfl⟩; exact hmin u))
  obtain ⟨u, hu⟩ := A.proper.2
  have hm_top : Φ xstar ≠ ⊤ :=
    ((hmin u).trans_lt ((ERealFunction.mem_dom_iff Φ u).mp hu)).ne
  have hprox_top (n : ℕ) : Φ (p n) ≠ ⊤ := by
    have hle := (L (n + 1) (by omega)).prox_is_argmin (x (n + 1)) xstar
    change Φ (p n) + _ ≤ _ at hle
    intro h
    rw [h, EReal.top_add_coe] at hle
    have htop := top_le_iff.mp hle
    rw [← EReal.coe_toReal hm_top (A.proper.1 xstar), ← EReal.coe_add] at htop
    exact EReal.coe_ne_top _ htop
  have hproxsplit (n : ℕ) : gap n = ((Φ (p n)).toReal - m) +
      (2 * ell n)⁻¹ * ‖x (n + 1) - p n‖ ^ 2 := by
    dsimp only [gap]
    rw [(moreau_envelope_identities Φ _ (L (n + 1) (by omega))).2.2.1 (x (n + 1))]
    change (Φ (p n) + ((2 * ell n)⁻¹ * ‖x (n + 1) - p n‖ ^ 2 : ℝ)).toReal - m = _
    rw [EReal.toReal_add (hprox_top n) (A.proper.1 _) (EReal.coe_ne_top _)
      (EReal.coe_ne_bot _), EReal.toReal_coe]
    ring
  have hproxgap0 (n : ℕ) : 0 ≤ (Φ (p n)).toReal - m := by
    change 0 ≤ _ - (sInf (Set.range Φ)).toReal
    rw [hmin_eq]
    exact sub_nonneg.mpr (EReal.toReal_le_toReal (hmin _) (A.proper.1 _) (hprox_top n))
  have hproxquad0 (n : ℕ) : 0 ≤ (2 * ell n)⁻¹ * ‖x (n + 1) - p n‖ ^ 2 := by
    have := hellpos n
    positivity
  have hgap0 (n : ℕ) : 0 ≤ gap n := by
    rw [hproxsplit n]
    exact add_nonneg (hproxgap0 n) (hproxquad0 n)
  have henv (n : ℕ) :
      (L (n + 1) (by omega)).envelope =
        ERealFunction.moreauEnvelope Φ ⟨ell n, hellpos n⟩ := by
    funext z
    rw [(L (n + 1) (by omega)).envelope_eq, ERealFunction.moreauEnvelope_apply, one_div]
    rfl
  let q (n : ℕ) := (2 * s n)⁻¹ * ‖x (n + 1) - x n‖ ^ 2
  have hq0 (n : ℕ) : 0 ≤ q n := by
    have := hspos n
    dsimp only [q]
    positivity
  have hW_eq (n : ℕ) : W n = gap n + q n := by
    change ((ERealFunction.moreauEnvelope Φ ⟨ell n, hellpos n⟩ (x (n + 1))).toReal - m) +
      (2 * s n)⁻¹ * ‖x ((n + 1) - 1) - x (n + 1)‖ ^ 2 = gap n + q n
    rw [← henv n, Nat.add_sub_cancel, norm_sub_rev (x n)]
  have henergy_eq (n : ℕ) : E n = t n ^ 2 * W n := by
    rw [hW_eq n]
    change t n ^ 2 *
      ((ERealFunction.moreauEnvelope Φ ⟨ell n, hellpos n⟩ (x (n + 1))).toReal - m) +
        t n ^ 2 / (2 * s n) * ‖x ((n + 1) - 1) - x (n + 1)‖ ^ 2 = _
    rw [← henv n, Nat.add_sub_cancel, norm_sub_rev (x n)]
    change t n ^ 2 * gap n + _ = _
    dsimp only [q]
    ring
  have hW0 (n : ℕ) : 0 ≤ W n := by
    rw [hW_eq n]
    exact add_nonneg (hgap0 n) (hq0 n)
  have hE0 (n : ℕ) : 0 ≤ E n := by
    rw [henergy_eq n]
    exact mul_nonneg (sq_nonneg _) (hW0 n)
  have hrates := ripa_rates_under_K1 x y α ρ μ Φ xstar A hmin M L MS hgen hK1
  rcases hrates with ⟨_, _, _, _, _, _, hsum_delta, _, _⟩
  let a (n : ℕ) := t (n + 1) * gap n
  have ha0 (n : ℕ) : 0 ≤ a n := mul_nonneg (ht0 _) (hgap0 _)
  have hsum_a : Summable a := by
    have hscaled := hsum_delta.mul_left (1 - c)⁻¹
    apply Summable.of_nonneg_of_le ha0 _ hscaled
    intro n
    have hd : (1 - c) * t (n + 1) ≤ inertialDelta (inertialT α) (n + 1) := by
      have h := hc (n + 1) (by omega)
      unfold inertialDelta
      change _ ≤ t n ^ 2 - t (n + 1) ^ 2 + t (n + 1)
      change t (n + 1) ^ 2 - t n ^ 2 ≤ c * t (n + 1) at h
      linarith
    change a n ≤ (1 - c)⁻¹ * (inertialDelta (inertialT α) (n + 1) * gap n)
    rw [inv_mul_eq_div]
    refine (le_div_iff₀ (sub_pos.mpr hc1)).mpr ?_
    calc
      a n * (1 - c) = ((1 - c) * t (n + 1)) * gap n := by dsimp only [a]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (hgap0 n)
  have hineq := ripa_energy_inequalities x y α ρ μ Φ xstar A hmin M L MS hgen
  have hWanti : Antitone W := by
    intro i j hij
    exact hineq.2.2.1 (i + 1) (j + 1) (by omega) (by omega)
  let v (n : ℕ) := t n / (2 * s n) * ‖x (n + 1) - x n‖ ^ 2
  have hv_eq (n : ℕ) : v n = t n * q n := by dsimp only [v, q]; ring
  have hv0 (n : ℕ) : 0 ≤ v n := by rw [hv_eq]; exact mul_nonneg (ht0 n) (hq0 n)
  have hstep (n : ℕ) : E (n + 1) - a n + v n ≤ E n := by
    simpa only [E, a, v, s, gap, t, m, Nat.add_sub_cancel] using
      hineq.2.2.2 hK1 (n + 1) (by omega)
  have hsum_v : Summable v :=
    summable_from_tail_energy_local E a v hE0 ha0 hv0 hsum_a hstep
  have ht_succ_le_two (n : ℕ) : t (n + 1) ≤ 2 * t n := by
    nlinarith [hKstep n, ht_ge_one n, ht_ge_one (n + 1)]
  have hsum_kin : Summable (fun n => t (n + 1) * q n) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (ht0 _) (hq0 n)) _
      (hsum_v.mul_left 2)
    intro n
    change t (n + 1) * q n ≤ 2 * v n
    rw [hv_eq, ← mul_assoc 2 (t n) (q n)]
    exact mul_le_mul_of_nonneg_right (ht_succ_le_two n) (hq0 n)
  have hsum_W : Summable (fun n => t (n + 1) * W n) := by
    simpa only [hW_eq, mul_add, a] using hsum_a.add hsum_kin
  have hdiv : ¬ Summable (fun n => t (n + 1)) := by
    intro h
    have he := h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨n, hn⟩ := he.exists
    exact (not_lt_of_ge (ht_ge_one (n + 1))) hn
  have hWzero : Filter.Tendsto W Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hsum_W.tendsto_atTop_zero hW0 ?_
    intro n
    exact le_mul_of_one_le_left (hW0 n) (ht_ge_one (n + 1))
  have hshift_rate := weighted_summability_rate (fun n => t (n + 1)) W
    (fun n => ht0 (n + 1)) hW0 hWanti hdiv hsum_W
  have hsum_shift (n : ℕ) :
      S (n + 1) = t 0 + t 1 + ∑ i ∈ Finset.Icc 1 n, t (i + 1) := by
    induction n with
    | zero => simp [S, Finset.sum_range_succ]
    | succ n ih =>
      have hS : S (n + 1 + 1) = S (n + 1) + t (n + 2) := by
        dsimp only [S]
        rw [Finset.sum_range_succ]
      rw [hS, ih, Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega)
        (fun i => t (i + 1))]
      exact add_assoc _ _ _
  have hprefix_tail : Filter.Tendsto (fun n => S (n + 1) * W n) Filter.atTop (nhds 0) := by
    have hfixed : Filter.Tendsto (fun n => (t 0 + t 1) * W n)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hWzero
    simpa only [hsum_shift, add_mul, add_zero] using hfixed.add hshift_rate
  have hS0 (n : ℕ) : 0 ≤ S n := Finset.sum_nonneg fun i _ => ht0 i
  have hSW : Filter.Tendsto (fun n => S n * W n) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprefix_tail
      (fun n => mul_nonneg (hS0 n) (hW0 n)) ?_
    intro n
    apply mul_le_mul_of_nonneg_right _ (hW0 n)
    change _ ≤ ∑ i ∈ Finset.range (n + 1 + 1), t i
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (ht0 _)
  have hgap_le_W (n : ℕ) : gap n ≤ W n := by
    rw [hW_eq n]
    exact le_add_of_nonneg_right (hq0 n)
  have hkin_le_W (n : ℕ) :
      (2 * s n)⁻¹ * ‖x (n + 1) - x n‖ ^ 2 ≤ W n := by
    rw [hW_eq n]
    exact le_add_of_nonneg_left (hgap0 n)
  have hproxgap_le_W (k : ℕ) : (Φ (p k)).toReal - m ≤ W k := by
    calc
      (Φ (p k)).toReal - m ≤ gap k := by
        rw [hproxsplit k]
        exact le_add_of_nonneg_right (hproxquad0 k)
      _ ≤ W k := hgap_le_W k
  have hproxquad_le_W (k : ℕ) :
      (2 * ell k)⁻¹ * ‖x (k + 1) - p k‖ ^ 2 ≤ W k := by
    calc
      (2 * ell k)⁻¹ * ‖x (k + 1) - p k‖ ^ 2 ≤ gap k := by
        rw [hproxsplit k]
        exact le_add_of_nonneg_left (hproxgap0 k)
      _ ≤ W k := hgap_le_W k
  have henvelope : Filter.Tendsto (fun k => S k * gap k) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSW
    · intro k
      exact mul_nonneg (hS0 k) (hgap0 k)
    · intro k
      exact mul_le_mul_of_nonneg_left (hgap_le_W k) (hS0 k)
  have hproxvalue : Filter.Tendsto (fun k => S k *
      ((Φ (p k)).toReal - m)) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSW
    · intro k
      exact mul_nonneg (hS0 k) (hproxgap0 k)
    · intro k
      exact mul_le_mul_of_nonneg_left (hproxgap_le_W k) (hS0 k)
  have hC0 : 0 ≤ t 0 ^ 2 - t 0 := by
    nlinarith [ht_ge_one 0]
  have htsq (k : ℕ) : t k ^ 2 ≤ (t 0 ^ 2 - t 0) + S k := by
    induction k with
    | zero =>
      simp [S]
    | succ k ih =>
      have hk := hKstep k
      have hsum : S (k + 1) = S k + t (k + 1) := by
        dsimp [S]
        rw [Finset.sum_range_succ]
      nlinarith
  have htsqW : Filter.Tendsto (fun k => t k ^ 2 * W k) Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun k =>
        (t 0 ^ 2 - t 0) * W k + S k * W k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hWzero).add hSW
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · intro k
      exact mul_nonneg (sq_nonneg _) (hW0 k)
    · intro k
      calc
        t k ^ 2 * W k ≤ ((t 0 ^ 2 - t 0) + S k) * W k :=
          mul_le_mul_of_nonneg_right (htsq k) (hW0 k)
        _ = (t 0 ^ 2 - t 0) * W k + S k * W k := by ring
  have henergy : Filter.Tendsto E Filter.atTop (nhds 0) := by
    apply htsqW.congr'
    filter_upwards [] with k
    exact (henergy_eq k).symm
  have hlambda_le_mu (k : ℕ) : ell k ≤ μ (k + 1) := by
    have hρ0 : 0 ≤ ρ (k + 1) := le_of_lt (A.rho_mem (k + 1) (by omega)).1
    have hμ0 : 0 ≤ μ (k + 1) := le_of_lt (hμpos k)
    change (1 - ρ (k + 1)) * μ (k + 1) ≤ μ (k + 1)
    nlinarith [mul_nonneg hρ0 hμ0]
  have hinv_mu_le_lambda (k : ℕ) :
      (2 * μ (k + 1))⁻¹ ≤ (2 * ell k)⁻¹ := by
    rw [show (2 * μ (k + 1))⁻¹ = 1 / (2 * μ (k + 1)) by ring,
      show (2 * ell k)⁻¹ = 1 / (2 * ell k) by ring]
    apply one_div_le_one_div_of_le
    · exact mul_pos (by norm_num) (hellpos k)
    · nlinarith [hlambda_le_mu k]
  have hupper : Filter.Tendsto (fun k => 2 * S k * W k) Filter.atTop (nhds 0) := by
    simpa [mul_assoc] using tendsto_const_nhds.mul hSW
  have hvelocity_cumulative : Filter.Tendsto (fun k =>
      Real.sqrt (S k / s k) * ‖x (k + 1) - x k‖) Filter.atTop (nhds 0) := by
    apply tendsto_zero_of_tendsto_sq_zero_local
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · intro k
      exact sq_nonneg _
    · intro k
      have hs_ne : s k ≠ 0 := ne_of_gt (hspos k)
      have hdiv0 : 0 ≤ S k / s k := div_nonneg (hS0 k) (le_of_lt (hspos k))
      calc
        (Real.sqrt (S k / s k) * ‖x (k + 1) - x k‖) ^ 2 =
            (S k / s k) * ‖x (k + 1) - x k‖ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hdiv0]
        _ = 2 * S k * ((2 * s k)⁻¹ * ‖x (k + 1) - x k‖ ^ 2) := by
              field_simp
        _ ≤ 2 * S k * W k := by
              exact mul_le_mul_of_nonneg_left (hkin_le_W k)
                (mul_nonneg (by norm_num) (hS0 k))
  have hprox_cumulative : Filter.Tendsto (fun k =>
      Real.sqrt (S k / μ (k + 1)) * ‖x (k + 1) - p k‖) Filter.atTop (nhds 0) := by
    apply tendsto_zero_of_tendsto_sq_zero_local
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · intro k
      exact sq_nonneg _
    · intro k
      have hμ_ne : μ (k + 1) ≠ 0 := ne_of_gt (hμpos k)
      have hdiv0 : 0 ≤ S k / μ (k + 1) := div_nonneg (hS0 k) (le_of_lt (hμpos k))
      calc
        (Real.sqrt (S k / μ (k + 1)) * ‖x (k + 1) - p k‖) ^ 2 =
            (S k / μ (k + 1)) * ‖x (k + 1) - p k‖ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hdiv0]
        _ = 2 * S k * ((2 * μ (k + 1))⁻¹ * ‖x (k + 1) - p k‖ ^ 2) := by
              field_simp
        _ ≤ 2 * S k * ((2 * ell k)⁻¹ * ‖x (k + 1) - p k‖ ^ 2) := by
              apply mul_le_mul_of_nonneg_left
              · exact mul_le_mul_of_nonneg_right (hinv_mu_le_lambda k) (sq_nonneg _)
              · exact mul_nonneg (by norm_num) (hS0 k)
        _ ≤ 2 * S k * W k := by
              exact mul_le_mul_of_nonneg_left (hproxquad_le_W k)
                (mul_nonneg (by norm_num) (hS0 k))
  have hproxvalue_terminal : Filter.Tendsto (fun k => t k ^ 2 *
      ((Φ (p k)).toReal - m)) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htsqW
    · intro k
      exact mul_nonneg (sq_nonneg _) (hproxgap0 k)
    · intro k
      exact mul_le_mul_of_nonneg_left (hproxgap_le_W k) (sq_nonneg _)
  have hupper_terminal : Filter.Tendsto (fun k => 2 * t k ^ 2 * W k)
      Filter.atTop (nhds 0) := by
    simpa [mul_assoc] using tendsto_const_nhds.mul htsqW
  have hprox_terminal : Filter.Tendsto (fun k =>
      t k / Real.sqrt (μ (k + 1)) * ‖x (k + 1) - p k‖) Filter.atTop (nhds 0) := by
    apply tendsto_zero_of_tendsto_sq_zero_local
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_terminal
    · intro k
      exact sq_nonneg _
    · intro k
      have hμ0 : 0 ≤ μ (k + 1) := le_of_lt (hμpos k)
      have hsqrt_ne : Real.sqrt (μ (k + 1)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hμpos k))
      calc
        (t k / Real.sqrt (μ (k + 1)) * ‖x (k + 1) - p k‖) ^ 2 =
            (t k ^ 2 / μ (k + 1)) * ‖x (k + 1) - p k‖ ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt hμ0]
        _ = 2 * t k ^ 2 * ((2 * μ (k + 1))⁻¹ * ‖x (k + 1) - p k‖ ^ 2) := by
              field_simp
        _ ≤ 2 * t k ^ 2 * ((2 * ell k)⁻¹ * ‖x (k + 1) - p k‖ ^ 2) := by
              apply mul_le_mul_of_nonneg_left
              · exact mul_le_mul_of_nonneg_right (hinv_mu_le_lambda k) (sq_nonneg _)
              · positivity
        _ ≤ 2 * t k ^ 2 * W k := by
              apply mul_le_mul_of_nonneg_left (hproxquad_le_W k)
              positivity
  have hvelocity_terminal : Filter.Tendsto (fun k =>
      t k / Real.sqrt (s k) * ‖x (k + 1) - x k‖) Filter.atTop (nhds 0) := by
    apply tendsto_zero_of_tendsto_sq_zero_local
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_terminal
    · intro k
      exact sq_nonneg _
    · intro k
      have hs0 : 0 ≤ s k := le_of_lt (hspos k)
      have hsqrt_ne : Real.sqrt (s k) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hspos k))
      calc
        (t k / Real.sqrt (s k) * ‖x (k + 1) - x k‖) ^ 2 =
            (t k ^ 2 / s k) * ‖x (k + 1) - x k‖ ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt hs0]
        _ = 2 * t k ^ 2 * ((2 * s k)⁻¹ * ‖x (k + 1) - x k‖ ^ 2) := by
              field_simp
        _ ≤ 2 * t k ^ 2 * W k := by
              apply mul_le_mul_of_nonneg_left (hkin_le_W k)
              positivity
  exact ⟨henvelope, hvelocity_cumulative, hproxvalue, hprox_cumulative,
    henergy, hproxvalue_terminal, hprox_terminal, hvelocity_terminal⟩
