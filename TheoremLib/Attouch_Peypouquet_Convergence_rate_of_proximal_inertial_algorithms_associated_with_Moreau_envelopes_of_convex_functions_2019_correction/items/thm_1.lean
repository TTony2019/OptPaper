import Mathlib
import Foundation.Convex.WeakClosed
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.algo_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.thm_3
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.thm_4

open Filter
open scoped Pointwise

private theorem tendsto_of_inertial_distance {D t e : ℕ → ℝ} {b : ℕ → ℝ}
    (hD : ∀ n, 0 ≤ D n) (ht : ∀ n, 1 ≤ t n) (hb : ∀ n, 0 ≤ b n)
    (htrec : ∀ n, t (n + 1) * b n = t n - 1)
    (he : ∀ n, 0 ≤ e n)
    (hrec : ∀ n, D (n + 2) - D (n + 1) ≤ b n * (D (n + 1) - D n) + e n)
    (hsum : Summable (fun n => t (n + 1) * e n)) :
    ∃ r : ℝ, Tendsto D atTop (nhds r) := by
  let p (n : ℕ) := max (D (n + 1) - D n) 0
  let f (n : ℕ) := t (n + 1) * e n
  have hp (n : ℕ) : 0 ≤ p n := le_max_right _ _
  have hf (n : ℕ) : 0 ≤ f n := mul_nonneg (by linarith [ht (n + 1)]) (he n)
  have hstep (n : ℕ) : t (n + 1) * p (n + 1) + p n ≤ t n * p n + f n := by
    have h : p (n + 1) ≤ b n * p n + e n := by
      apply max_le
      · exact (hrec n).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (hb n)) _)
      · exact add_nonneg (mul_nonneg (hb n) (hp n)) (he n)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ t (n + 1) by linarith [ht (n + 1)])
    rw [mul_add, ← mul_assoc, htrec] at h'
    dsimp only [f]
    linarith
  have htel (n : ℕ) :
      (∑ i ∈ Finset.range n, p i) + t n * p n ≤ t 0 * p 0 + ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hstep n]
  have hpSum : Summable p := by
    apply summable_of_sum_range_le hp (c := t 0 * p 0 + ∑' i, f i)
    intro n
    have hnonneg := mul_nonneg (show 0 ≤ t n by linarith [ht n]) (hp n)
    have hle := hsum.sum_le_tsum (Finset.range n) (fun i _ => hf i)
    linarith [htel n]
  let P (n : ℕ) := ∑ i ∈ Finset.range n, p i
  have hanti : Antitone (fun n => D n - P n) := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp only [P]
    rw [Finset.sum_range_succ]
    have h := le_max_left (D (n + 1) - D n) 0
    change D (n + 1) - D n ≤ p n at h
    linarith
  have hbelow : BddBelow (Set.range (fun n => D n - P n)) := by
    refine ⟨-(∑' i, p i), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hle := hpSum.sum_le_tsum (Finset.range n) (fun i _ => hp i)
    dsimp only [P]
    linarith [hD n]
  have hP : Tendsto P atTop (nhds (∑' i, p i)) := hpSum.hasSum.tendsto_sum_nat
  refine ⟨(⨅ n, D n - P n) + ∑' i, p i, ?_⟩
  simpa only [sub_add_cancel] using
    (tendsto_atTop_ciInf hanti hbelow).add hP

private theorem polynomial_tail {α : ℕ → ℝ} {a : ℝ} {K : ℕ}
    (ha : 3 < a) (hα : ∀ k, 1 ≤ k → 0 ≤ α k)
    (hschedule : ∀ k, 1 ≤ k → α k = 1 - a / ((k : ℝ) + K))
    (k : ℕ) (hk : 1 ≤ k) (hK : a ≤ (K : ℝ) + 1) :
    Summable (fun l : ℕ => if k ≤ l then ∏ j ∈ Finset.Icc k l, α j else 0) ∧
      inertialT α k = ((k : ℝ) + K - 1) / (a - 1) := by
  let D (n : ℕ) : ℝ := (k : ℝ) + K + n
  let u (n : ℕ) : ℝ := (D n - 1) / (a - 1)
  let v (n : ℕ) : ℝ := (D n - 1) * (D n - 2)
  let P (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, α (k + i)
  have hD (n : ℕ) : a ≤ D n := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    dsimp [D]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hDsucc (n : ℕ) : D (n + 1) = D n + 1 := by simp [D, Nat.cast_add, add_assoc]
  have hαeq (n : ℕ) : α (k + n) = 1 - a / D n := by
    rw [hschedule _ (by omega)]
    push_cast
    ring
  have hPsucc (n : ℕ) : P (n + 1) = P n * α (k + n) := Finset.prod_range_succ _ _
  have hP0 (n : ℕ) : 0 ≤ P n := Finset.prod_nonneg fun i _ => hα _ (by omega)
  have hu0 (n : ℕ) : 0 ≤ u n := by dsimp [u]; exact div_nonneg (by linarith [hD n]) (by linarith)
  have hstep (n : ℕ) : α (k + n) * u (n + 1) = u n - 1 := by
    rw [hαeq]
    dsimp only [u]
    rw [hDsucc]
    field_simp [show D n ≠ 0 by linarith [hD n], show a - 1 ≠ 0 by linarith]
    <;> ring
  have hvstep (n : ℕ) : α (k + n) * v (n + 1) ≤ v n := by
    rw [hαeq]
    dsimp only [v]
    rw [hDsucc]
    have hd : 0 < D n := by linarith [hD n]
    have hle : 1 - a / D n ≤ (D n - 2) / D n := by
      rw [sub_div, div_self hd.ne']
      gcongr
      linarith
    calc
      (1 - a / D n) * ((D n + 1 - 1) * (D n + 1 - 2)) ≤
          ((D n - 2) / D n) * ((D n + 1 - 1) * (D n + 1 - 2)) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg (by linarith [hD n]) (by linarith [hD n]))
      _ = (D n - 1) * (D n - 2) := by field_simp [hd.ne'] <;> ring
  have hvbound (n : ℕ) : P n * v n ≤ v 0 := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [hPsucc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hvstep n) (hP0 n)).trans ih
  have hRzero : Tendsto (fun n => P n * u n) atTop (nhds 0) := by
    have hden : Tendsto (fun n => (a - 1) * (D n - 2)) atTop atTop := by
      apply (tendsto_const_mul_atTop_of_pos (show 0 < a - 1 by linarith)).mpr
      have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      refine (tendsto_atTop_add_const_right atTop ((k : ℝ) + K - 2) hnat).congr' ?_
      exact Eventually.of_forall fun n => by dsimp [D]; ring
    have hupper : Tendsto (fun n => v 0 / ((a - 1) * (D n - 2))) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · intro n
      exact mul_nonneg (hP0 n) (hu0 n)
    · intro n
      apply (le_div_iff₀ (mul_pos (by linarith) (by linarith [hD n]))).mpr
      calc
        P n * u n * ((a - 1) * (D n - 2)) = P n * v n := by
          dsimp [u, v]
          field_simp [show a - 1 ≠ 0 by linarith]
        _ ≤ v 0 := hvbound n
  have htel (n : ℕ) : (∑ i ∈ Finset.range n, P (i + 1)) = u 0 - 1 - P n * (u n - 1) := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hs : P (n + 1) * u (n + 1) = P n * (u n - 1) := by
        rw [hPsucc, mul_assoc, hstep]
      linarith
  let F (l : ℕ) := if k ≤ l then ∏ j ∈ Finset.Icc k l, α j else 0
  have hshift (i : ℕ) : F (i + k) = P (i + 1) := by
    dsimp [F, P]
    rw [if_pos (by omega), ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    rw [show i + k + 1 - k = i + 1 by omega]
  have hF : Summable F := by
    apply (summable_nat_add_iff (f := F) k).mp
    simp only [hshift]
    apply summable_of_sum_range_le (fun i => hP0 (i + 1)) (c := u 0 - 1)
    intro n
    have hu1 : 1 ≤ u n := by
      dsimp only [u]
      exact (le_div_iff₀ (show 0 < a - 1 by linarith)).2 (by linarith [hD n])
    rw [htel]
    exact sub_le_self _ (mul_nonneg (hP0 n) (sub_nonneg.mpr hu1))
  have hsum : Tendsto (fun n => ∑ i ∈ Finset.range n, P (i + 1)) atTop (nhds (∑' l, F l)) := by
    have hzero : (∑ l ∈ Finset.range k, F l) = 0 :=
      Finset.sum_eq_zero fun l hl => if_neg (by simpa using Nat.not_le_of_lt (Finset.mem_range.mp hl))
    have htsum : (∑' i, F (i + k)) = ∑' l, F l := by
      rw [← zero_add (∑' i, F (i + k)), ← hzero, ← hF.sum_add_tsum_nat_add]
    have h := ((summable_nat_add_iff (f := F) k).mpr hF).hasSum.tendsto_sum_nat
    rw [← htsum]
    simpa only [hshift] using h
  have hlim : Tendsto (fun n => ∑ i ∈ Finset.range n, P (i + 1)) atTop (nhds (u 0 - 1)) := by
    have hc : Tendsto (fun _ : ℕ => u 0 - 1) atTop (nhds (u 0 - 1)) := tendsto_const_nhds
    have h := hc.sub (hRzero.comp (tendsto_add_atTop_nat 1))
    refine (show Tendsto (fun n => (u 0 - 1) - P (n + 1) * u (n + 1))
        atTop (nhds (u 0 - 1)) by simpa using h).congr' ?_
    exact Eventually.of_forall fun n => by
      change u 0 - 1 - P (n + 1) * u (n + 1) = ∑ i ∈ Finset.range n, P (i + 1)
      rw [htel]
      have hs : P (n + 1) * u (n + 1) = P n * (u n - 1) := by
        rw [hPsucc, mul_assoc, hstep]
      rw [hs]
  have h := tendsto_nhds_unique hsum hlim
  refine ⟨hF, ?_⟩
  change 1 + (∑' l, F l) = _
  rw [h]
  simp [u, D]

private theorem minimum_toReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {α ρ μ : ℕ → ℝ} {Φ : H → EReal}
    (A : StandingAssumptions H Φ α ρ μ) {w : H} (hw : ∀ v, Φ w ≤ Φ v) :
    (↑(sInf (Set.range Φ)).toReal : EReal) = Φ w := by
  obtain ⟨z, hz⟩ := A.proper.2
  have htop := ((hw z).trans_lt ((ERealFunction.mem_dom_iff Φ z).mp hz)).ne
  have hinf : sInf (Set.range Φ) = Φ w :=
    le_antisymm (sInf_le ⟨w, rfl⟩) (le_sInf (by rintro _ ⟨v, rfl⟩; exact hw v))
  rw [hinf]
  exact EReal.coe_toReal htop (A.proper.1 w)

private theorem polynomial_rates_and_bounded_step_convergence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal)
    (A : StandingAssumptions H Φ α ρ μ)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k))
    (L : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k (hk : 1 ≤ k), ExtendedMoreauData H (L k hk).envelope (ripaS ρ μ k))
    (hgen : RIPA x y α ρ μ Φ M)
    (a : ℝ) (ha : 3 < a) (K : ℕ) (hK : a ≤ (K : ℝ) + 1)
    (hschedule : ∀ k, 1 ≤ k → α k = 1 - a / ((k : ℝ) + K)) :
    let p (n : ℕ) := (L (n + 1) (by omega)).prox (x (n + 1))
    let m := (sInf (Set.range Φ)).toReal
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)^2 *
      (((L (n + 1) (by omega)).envelope (x (n + 1))).toReal - m)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)^2 * ((Φ (p n)).toReal - m)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / Real.sqrt (μ (n + 1)) *
      ‖x (n + 1) - p n‖) atTop (nhds 0) ∧
    (BddAbove (Set.range (fun n : ℕ => Real.sqrt (μ (n + 1)) / ((n : ℝ) + 1))) →
      BddAbove (Set.range (fun n : ℕ => ripaS ρ μ (n + 1))) →
      ∃ z : H, (∀ v, Φ z ≤ Φ v) ∧
        ∀ q : H →L[ℝ] ℝ, Tendsto (fun k => q (x k)) atTop (nhds (q z))) := by
  intro p m
  let t := inertialT α
  have ht (k : ℕ) (hk : 1 ≤ k) : t k = ((k : ℝ) + K - 1) / (a - 1) :=
    (polynomial_tail ha (fun j hj => (A.alpha_mem j hj).1) hschedule k hk hK).2
  have htpos (n : ℕ) : 0 < t (n + 1) := by
    rw [ht _ (by omega)]
    have hK0 : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hKpos : 0 < (K : ℝ) := by linarith
    push_cast
    exact div_pos (by linarith) (by linarith)
  have hplus : HasK1Plus t := by
    have ha1 : 0 < a - 1 := by linarith
    refine ⟨2 / (a - 1), div_pos (by norm_num) ha1,
      (div_lt_one ha1).2 (by linarith), ?_⟩
    intro k hk
    have hdiff : t (k + 1) - t k = 1 / (a - 1) := by
      rw [ht k hk, ht (k + 1) (by omega), ← sub_div]
      push_cast
      congr 1
      ring
    calc
      t (k + 1)^2 - t k^2 = (1 / (a - 1)) * (t (k + 1) + t k) := by
        rw [← hdiff]
        ring
      _ ≤ (1 / (a - 1)) * (2 * t (k + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith [div_pos (by norm_num : 0 < (1 : ℝ)) ha1])
          (by positivity)
      _ = 2 / (a - 1) * t (k + 1) := by ring
  obtain ⟨w, hw⟩ := A.has_minimizer
  rcases ripa_little_o_rates x y α ρ μ Φ w A hw M L MS hgen hplus with
    ⟨_, _, _, _, hE, hpval, hpres, _⟩
  let g (n : ℕ) := ((L (n + 1) (by omega)).envelope (x (n + 1))).toReal - m
  have hm : (↑m : EReal) = Φ w := minimum_toReal A hw
  have hg0 (n : ℕ) : 0 ≤ g n := by
    let k := n + 1
    have hk : 1 ≤ k := by omega
    let D := L k hk
    have hlow : Φ w ≤ D.envelope (x k) := by
      rw [D.envelope_eq]
      apply le_sInf
      rintro _ ⟨v, rfl⟩
      exact (hw v).trans (by
        have hpos : 0 < ripaLambda ρ μ k := D.parameter_pos
        have hcoef : 0 ≤ ((2 * ripaLambda ρ μ k)⁻¹ * ‖x k - v‖ ^ 2) := by positivity
        exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr hcoef))
    have hupp : D.envelope (x k) ≤ Φ w + ↑((2 * ripaLambda ρ μ k)⁻¹ * ‖x k - w‖ ^ 2) := by
      rw [D.envelope_eq]
      exact sInf_le ⟨w, rfl⟩
    have htop : D.envelope (x k) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [← hm, ← EReal.coe_add]; exact EReal.coe_ne_top _) hupp
    have hbot : D.envelope (x k) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (A.proper.1 w) hlow
    exact sub_nonneg.mpr (by
      change m ≤ (D.envelope (x k)).toReal
      rw [← EReal.coe_le_coe_iff, hm, EReal.coe_toReal htop hbot]
      exact hlow)
  have hgt : Tendsto (fun n : ℕ => t (n + 1)^2 * g n) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE
    · intro n
      exact mul_nonneg (sq_nonneg _) (hg0 n)
    · intro n
      have he : (L (n + 1) (by omega)).envelope =
          ERealFunction.moreauEnvelope Φ ⟨ripaLambda ρ μ (n + 1), A.lambda_pos _ (by omega)⟩ := by
        funext z
        rw [(L (n + 1) (by omega)).envelope_eq, ERealFunction.moreauEnvelope_apply, one_div]
        rfl
      change _ ≤ t (n + 1)^2 *
        ((ERealFunction.moreauEnvelope Φ ⟨ripaLambda ρ μ (n + 1), A.lambda_pos _ (by omega)⟩
          (x (n + 1))).toReal - m) +
        t (n + 1)^2 / (2 * ripaS ρ μ (n + 1)) * ‖x ((n + 1) - 1) - x (n + 1)‖^2
      rw [← he]
      have := A.s_pos (n + 1) (by omega)
      exact le_add_of_nonneg_right (by positivity)
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / t (n + 1)) atTop (nhds (a - 1)) := by
    have hdiv : Tendsto (fun n : ℕ => (n : ℝ) + K) atTop atTop :=
      tendsto_atTop_add_const_right atTop (K : ℝ) tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + K)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hdiv
    have h := (show Tendsto (fun _ : ℕ => a - 1) atTop (nhds (a - 1)) from
      tendsto_const_nhds).mul
      ((show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) from tendsto_const_nhds).add
        ((show Tendsto (fun _ : ℕ => 1 - (K : ℝ)) atTop (nhds _) from tendsto_const_nhds).mul hinv))
    simp only [mul_zero, add_zero, mul_one] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hpos : 0 < (n : ℝ) + K := by linarith [Nat.cast_nonneg (α := ℝ) n]
    change (a - 1) * (1 + (1 - (K : ℝ)) * ((n : ℝ) + K)⁻¹) =
      ((n : ℝ) + 1) / t (n + 1)
    rw [ht (n + 1) (by omega)]
    push_cast
    rw [show (n : ℝ) + 1 + K - 1 = (n : ℝ) + K by ring]
    field_simp [hpos.ne', show a - 1 ≠ 0 by linarith]
    <;> ring
  have hres_scaled : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / Real.sqrt (μ (n + 1)) *
      ‖x (n + 1) - p n‖) atTop (nhds 0) := by
    have h := hratio.mul hpres
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change ((n : ℝ) + 1) / t (n + 1) * (t (n + 1) / _ * _) = _
    have := A.mu_pos (n + 1) (by omega)
    field_simp [(htpos n).ne', (Real.sqrt_pos.2 this).ne'] <;> rfl
  refine ⟨?_, ?_, hres_scaled, ?_⟩
  · have h := (hratio.pow 2).mul hgt
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change (((n : ℝ) + 1) / t (n + 1))^2 * (t (n + 1)^2 * g n) = ((n : ℝ) + 1)^2 * g n
    field_simp [(htpos n).ne']
  · have h := (hratio.pow 2).mul hpval
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change (((n : ℝ) + 1) / t (n + 1))^2 * (t (n + 1)^2 * _) = _
    field_simp [(htpos n).ne'] <;> rfl
  · intro hμ hs
    have hsum (k : ℕ) : μ k = ripaLambda ρ μ k + ripaS ρ μ k := by
      simp only [ripaLambda, ripaS]
      ring
    let Q (k : ℕ) (hk : 1 ≤ k) : ExtendedMoreauData H Φ
        (ripaLambda ρ μ k + ripaS ρ μ k) := hsum k ▸ M k hk
    obtain ⟨C, hC⟩ := hμ
    have hell : BddAbove (Set.range (fun n : ℕ => ripaLambda ρ μ (n + 1) / t (n + 1)^2)) := by
      refine ⟨C^2 * (a - 1)^2, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hC' := hC (Set.mem_range_self n)
      have hμpos := A.mu_pos (n + 1) (by omega)
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hCt : 0 ≤ C := (div_nonneg (Real.sqrt_nonneg _) hn.le).trans hC'
      have hsqrt : Real.sqrt (μ (n + 1)) ≤ C * ((n : ℝ) + 1) :=
        (div_le_iff₀ hn).mp hC'
      have hKt : 1 ≤ (K : ℝ) := by linarith
      have ha1 : 0 < a - 1 := by linarith
      have hnt : (n : ℝ) + 1 ≤ (a - 1) * t (n + 1) := by
        rw [ht (n + 1) (by omega)]
        push_cast
        calc
          (n : ℝ) + 1 ≤ (n : ℝ) + K := by linarith
          _ = (a - 1) * (((n : ℝ) + 1 + K - 1) / (a - 1)) := by
            field_simp [ha1.ne']
            <;> ring
      have hmul := hsqrt.trans (mul_le_mul_of_nonneg_left hnt hCt)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmul 2
      rw [Real.sq_sqrt hμpos.le] at hsq
      have hlambda : ripaLambda ρ μ (n + 1) ≤ μ (n + 1) := by
        rw [hsum (n + 1)]
        exact le_add_of_nonneg_right (A.s_pos _ (by omega)).le
      apply (div_le_iff₀ (pow_pos (htpos n) 2)).mpr
      exact hlambda.trans (hsq.trans_eq (by ring))
    obtain ⟨z, hz, hx, _, _, _⟩ :=
      ripa_weak_convergence x y α ρ μ Φ A M L MS Q hgen hplus hell hs
    exact ⟨z, hz, hx⟩

private theorem hinge_scalar_prox {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ) (v : ℝ) :
    let z := v - min (max v 0) (τ * c)
    ‖z‖ ≤ ‖v‖ ∧ ∀ w : ℝ,
      τ * c * max z 0 + (v - z)^2 / 2 + (w - z)^2 / 2 ≤
        τ * c * max w 0 + (v - w)^2 / 2 := by
  let r := min (max v 0) (τ * c)
  let z := v - r
  have hcτ := mul_nonneg hτ.le hc
  have hz (w : ℝ) : r * (w - z) ≤ τ * c * (max w 0 - max z 0) := by
    rcases le_total v 0 with hv | hv
    · have hr : r = 0 := by simp [r, max_eq_right hv, min_eq_left hcτ]
      rw [show z = v by simp [z, hr], hr, zero_mul, max_eq_right hv, sub_zero]
      exact mul_nonneg hcτ (le_max_right _ _)
    rcases le_total v (τ * c) with hv' | hv'
    · have hr : r = v := by simp [r, max_eq_left hv, min_eq_left hv']
      rw [show z = 0 by simp [z, hr], hr, sub_zero, max_self, sub_zero]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hv).trans
        (mul_le_mul_of_nonneg_right hv' (le_max_right _ _))
    · have hr : r = τ * c := by simp [r, max_eq_left hv, min_eq_right hv']
      have hz₀ : 0 ≤ z := by rw [show z = v - τ * c by rw [show z = v - r from rfl, hr]]; linarith
      rw [hr, max_eq_left hz₀]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le_max_left _ _) _) hcτ
  refine ⟨?_, fun w => ?_⟩
  · change ‖z‖ ≤ ‖v‖
    rcases le_total v 0 with hv | hv
    · have hr : r = 0 := by simp [r, max_eq_right hv, min_eq_left hcτ]
      simp [z, hr]
    · have hr₀ : 0 ≤ r := le_min (le_max_right _ _) hcτ
      have hr₁ : r ≤ v := (min_le_left _ _).trans_eq (max_eq_left hv)
      have hz₀ : 0 ≤ z := sub_nonneg.mpr hr₁
      rw [Real.norm_of_nonneg hz₀, Real.norm_of_nonneg hv]
      exact sub_le_self _ hr₀
  · calc
      _ = τ * c * max z 0 + r * (w - z) + (v - w)^2 / 2 := by
        change τ * c * max z 0 + (v - z)^2 / 2 + (w - z)^2 / 2 = _
        dsimp only [z]
        ring
      _ ≤ _ := by linarith only [hz w]

private abbrev HingeSpace := lp (fun _ : ℕ => ℝ) 2

private noncomputable def hingeObjective (c v : HingeSpace) : ℝ := ∑' i, c i * max (v i) 0

private theorem hinge_prox_coordinate (c : HingeSpace) (hc : ∀ i, 0 ≤ c i)
    {τ : ℝ} (D : ExtendedMoreauData HingeSpace (fun v => ↑(hingeObjective c v)) τ)
    (v : HingeSpace) (i : ℕ) :
    D.prox v i = v i - min (max (v i) 0) (τ * c i) := by
  let z₀ (i : ℕ) := v i - min (max (v i) 0) (τ * c i)
  let z : HingeSpace :=
    ⟨z₀, (lp.memℓp v).mono' fun j => (hinge_scalar_prox (hc j) D.parameter_pos (v j)).1⟩
  have hterm (w : HingeSpace) : Summable (fun j => τ * c j * max (w j) 0) := by
    have hmax (j : ℕ) : ‖max (w j) 0‖ ≤ ‖w j‖ := by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (Real.le_norm_self _) (norm_nonneg _)
    have hh : (2 : ENNReal).toReal.HolderConjugate (2 : ENNReal).toReal := by
      rw [Real.holderConjugate_iff]
      norm_num
    apply Summable.of_norm_bounded ((lp.summable_mul hh c w).mul_left τ)
    intro j
    rw [norm_mul, norm_mul, Real.norm_of_nonneg D.parameter_pos.le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hmax j)
      (mul_nonneg D.parameter_pos.le (norm_nonneg (c j : ℝ)))
  have hsumSq (w : HingeSpace) : Summable (fun j => (w j)^2 / 2) := by
    have h := (lp.summable_inner (𝕜 := ℝ) w w).div_const 2
    simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using h
  have hnorm (w : HingeSpace) : ∑' j, (w j)^2 / 2 = ‖w‖^2 / 2 := by
    rw [tsum_div_const, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have htermSum (w : HingeSpace) : ∑' j, τ * c j * max (w j) 0 = τ * hingeObjective c w := by
    simp only [mul_assoc, tsum_mul_left, hingeObjective]
  let w := D.prox v
  have hcompare : τ * hingeObjective c z + ‖v - z‖^2 / 2 + ‖w - z‖^2 / 2 ≤
      τ * hingeObjective c w + ‖v - w‖^2 / 2 := by
    have hl := ((hterm z).add (hsumSq (v - z))).add (hsumSq (w - z))
    have hr := (hterm w).add (hsumSq (v - w))
    have hpoint (j : ℕ) : τ * c j * max (z j) 0 + ((v - z) j)^2 / 2 +
        ((w - z) j)^2 / 2 ≤ τ * c j * max (w j) 0 + ((v - w) j)^2 / 2 :=
      (hinge_scalar_prox (hc j) D.parameter_pos (v j)).2 (w j)
    have h := hl.tsum_le_tsum hpoint hr
    rw [Summable.tsum_add ((hterm z).add (hsumSq (v - z))) (hsumSq (w - z)),
      Summable.tsum_add (hterm z) (hsumSq (v - z)),
      Summable.tsum_add (hterm w) (hsumSq (v - w)),
      htermSum, htermSum, hnorm, hnorm, hnorm] at h
    exact h
  have hmin := D.prox_is_argmin v z
  change (↑(hingeObjective c w) : EReal) + _ ≤ _ at hmin
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  have hmin' := mul_le_mul_of_nonneg_left hmin D.parameter_pos.le
  have hcoef : τ * (2 * τ)⁻¹ = 1 / 2 := by
    field_simp [D.parameter_pos.ne']
  simp only [mul_add, ← mul_assoc, hcoef] at hmin'
  have hzero : ‖w - z‖ = 0 := by nlinarith only [hcompare, hmin']
  have heq : w = z := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact congrArg (fun a : HingeSpace => a i) heq

-- Scalar recurrence in one coordinate of the hinge counterexample.
set_option maxHeartbeats 500000 in
private theorem polynomial_hinge_overshoot {P Q N : ℕ}
    (hP : 0 < P) (hPQ : P ≤ Q) (hN : N = 8 * Q)
    (s u : ℕ → ℝ) (hu₀ : u 0 = 1) (hu₁ : u 1 = 1)
    (hs : ∀ k, 1 ≤ k → 0 ≤ s k)
    (hsEarly : ∀ k, 1 ≤ k → k < N → s k ≤ (P : ℝ)^2)
    (hsPlateau : ∀ j < P, s (N + j) = (N : ℝ)^2)
    (hstep : let δ : ℝ := 1 / (16 * (P : ℝ)^2)
      let b (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + 3)
      let d (k : ℕ) := u (k - 1) - u k
      ∀ k, 1 ≤ k →
        d (k + 1) = b k * d k +
          min (s k / (1 + s k) * max (u k - b k * d k) 0)
            (s k * δ / (N : ℝ)^2)) :
    Antitone u ∧ u (N + P + Q) ≤ 1 - (Q : ℝ) / (64 * (P : ℝ)) := by
  let δ : ℝ := 1 / (16 * (P : ℝ)^2)
  let ε : ℝ := 1 / (16 * (N : ℝ)^2)
  let b (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + 3)
  let d (k : ℕ) := u (k - 1) - u k
  let F (k : ℕ) := min (s k / (1 + s k) * max (u k - b k * d k) 0)
    (s k * δ / (N : ℝ)^2)
  change ∀ k, 1 ≤ k → d (k + 1) = b k * d k + F k at hstep
  have hp : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hq : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have hn : (N : ℝ) = 8 * (Q : ℝ) := by exact_mod_cast hN
  have hnp : 0 < (N : ℝ) := by linarith
  have hN₁ : 1 ≤ N := by omega
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hδε : (P : ℝ)^2 * δ = 1 / 16 := by
    dsimp [δ]
    field_simp [show (P : ℝ) ≠ 0 by linarith]
  have hεN : (N : ℝ)^2 * ε = 1 / 16 := by
    dsimp [ε]
    field_simp [hnp.ne']
  have hb₀ (k : ℕ) (hk : 1 ≤ k) : 0 ≤ b k := by
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (sub_nonneg.mpr hkr) (by positivity)
  have hb₁ (k : ℕ) : b k ≤ 1 := by
    dsimp [b]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hbTail (k : ℕ) (hk : N ≤ k) : 1 - 4 / (N : ℝ) ≤ b k := by
    have hkr : (N : ℝ) ≤ k := by exact_mod_cast hk
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hnp
      (show (N : ℝ) ≤ (k : ℝ) + 3 by linarith)
    have hbEq : b k = 1 - 4 / ((k : ℝ) + 3) := by
      dsimp [b]
      field_simp [show (k : ℝ) + 3 ≠ 0 by positivity] <;> ring
    rw [hbEq]
    linarith
  have hF₀ (k : ℕ) (hk : 1 ≤ k) : 0 ≤ F k := by
    dsimp [F]
    have := hs k hk
    exact le_min (by positivity) (by positivity)
  have hFupper (k : ℕ) : F k ≤ s k * δ / (N : ℝ)^2 := min_le_right _ _
  have hFearly (k : ℕ) (hk : 1 ≤ k) (hkN : k < N) : F k ≤ ε := by
    calc
      F k ≤ s k * δ / (N : ℝ)^2 := hFupper k
      _ ≤ (P : ℝ)^2 * δ / (N : ℝ)^2 := by gcongr; exact hsEarly k hk hkN
      _ = ε := by rw [hδε]; dsimp [ε]; ring
  have hd₁ : d 1 = 0 := by simp [d, hu₀, hu₁]
  have hd₀ (k : ℕ) : 0 ≤ d k := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      by_cases hk : 1 ≤ k
      · rw [hstep k hk]
        exact add_nonneg (mul_nonneg (hb₀ k hk) ih) (hF₀ k hk)
      · have : k + 1 = 1 := by omega
        rw [this, hd₁]
  have hu (k : ℕ) : u (k + 1) = u k - d (k + 1) := by simp [d]
  have hanti : Antitone u := antitone_nat_of_succ_le fun k => by
    rw [hu]
    exact sub_le_self _ (hd₀ _)
  have hbefore (j : ℕ) (hj : j + 1 ≤ N) :
      d (j + 1) ≤ (j : ℝ) * ε ∧ 1 - (j : ℝ)^2 * ε ≤ u (j + 1) := by
    induction j with
    | zero => simp [hd₁, hu₁]
    | succ j ih =>
      obtain ⟨hd, hval⟩ := ih (by omega)
      have hd' : d (j + 1 + 1) ≤ ((j : ℝ) + 1) * ε := by
        rw [hstep (j + 1) (by omega)]
        have hb := mul_le_of_le_one_left (hd₀ (j + 1)) (hb₁ (j + 1))
        linarith [hFearly (j + 1) (by omega) (by omega)]
      push_cast
      refine ⟨hd', ?_⟩
      rw [hu (j + 1)]
      nlinarith only [hval, hd', mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hε]
  have hdN : d N ≤ (N : ℝ) * ε := by
    have h := (hbefore (N - 1) (by omega)).1
    rw [Nat.sub_add_cancel hN₁] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) hε)
  have huN : 15 / 16 ≤ u N := by
    have h := (hbefore (N - 1) (by omega)).2
    rw [Nat.sub_add_cancel hN₁] at h
    have hsq : ((N - 1 : ℕ) : ℝ)^2 ≤ (N : ℝ)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le N 1) 2
    linarith [mul_le_mul_of_nonneg_right hsq hε]
  have hδSmall : δ ≤ 1 / 16 := by
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ (P : ℝ)^2 by nlinarith) hδ
    linarith
  have hplateau (j : ℕ) (hj : j ≤ P) :
      d (N + j) ≤ (N : ℝ) * ε + (j : ℝ) * δ ∧
      15 / 16 - (j : ℝ) * ((N : ℝ) * ε) - (j : ℝ)^2 * δ ≤ u (N + j) ∧
      (j : ℝ) * δ / 2 ≤ d (N + j) := by
    induction j with
    | zero => simpa using And.intro hdN (And.intro huN (hd₀ N))
    | succ j ih =>
      obtain ⟨hd, hval, hlower⟩ := ih (by omega)
      have hjp : (j : ℝ) ≤ P := by exact_mod_cast (show j ≤ P by omega)
      have hj₀ : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
      have hjn : (j : ℝ) ≤ N := by linarith
      have hprodN : (j : ℝ) * ((N : ℝ) * ε) ≤ 1 / 16 := by
        calc
          _ ≤ (N : ℝ) * ((N : ℝ) * ε) :=
            mul_le_mul_of_nonneg_right hjn (by positivity)
          _ = 1 / 16 := by rw [← mul_assoc, ← pow_two, hεN]
      have hjδ : (j : ℝ)^2 * δ ≤ 1 / 16 :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj₀ hjp 2) hδ).trans_eq hδε
      have hdSmall : d (N + j) ≤ 1 / 8 := by
        have hNε := mul_le_mul_of_nonneg_right
          (show (N : ℝ) ≤ (N : ℝ)^2 by nlinarith) hε
        have hPδ := mul_le_mul_of_nonneg_right
          (show (P : ℝ) ≤ (P : ℝ)^2 by nlinarith) hδ
        linarith [mul_le_mul_of_nonneg_right hjp hδ]
      have hY : 11 / 16 ≤ u (N + j) - b (N + j) * d (N + j) := by
        linarith [mul_le_of_le_one_left (hd₀ (N + j)) (hb₁ (N + j))]
      have hforce : F (N + j) = δ := by
        dsimp only [F]
        rw [hsPlateau j (by omega)]
        have hright : (N : ℝ)^2 * δ / (N : ℝ)^2 = δ := by field_simp [hnp.ne']
        rw [hright]
        apply min_eq_right
        have hr : 1 / 2 ≤ (N : ℝ)^2 / (1 + (N : ℝ)^2) := by
          apply (le_div_iff₀ (by positivity)).2
          nlinarith
        have hv : (11 : ℝ) / 16 ≤ max (u (N + j) - b (N + j) * d (N + j)) 0 :=
          hY.trans (le_max_left _ _)
        have hmul : (1 / 2 : ℝ) * (11 / 16) ≤
            (N : ℝ)^2 / (1 + (N : ℝ)^2) *
              max (u (N + j) - b (N + j) * d (N + j)) 0 := by gcongr
        linarith
      have hs' := hstep (N + j) (by omega)
      rw [hforce] at hs'
      have hd' : d (N + j + 1) ≤ (N : ℝ) * ε + ((j : ℝ) + 1) * δ := by
        have h := mul_le_of_le_one_left (hd₀ (N + j)) (hb₁ (N + j))
        linarith
      have hcoeff : 0 ≤ 1 - 4 / (N : ℝ) := by
        have : (4 : ℝ) / N ≤ 1 := (div_le_one hnp).2 (by linarith)
        linarith
      have hloss : (4 / (N : ℝ)) * (j : ℝ) ≤ 1 := by
        rw [div_mul_eq_mul_div]
        exact (div_le_one hnp).2 (by linarith)
      have hlower' : ((j : ℝ) + 1) * δ / 2 ≤ d (N + j + 1) := by
        have h := mul_le_mul hlower (hbTail (N + j) (by omega)) hcoeff (hd₀ _)
        have hloss' := mul_le_mul_of_nonneg_right hloss hδ
        nlinarith only [h, hs', hloss']
      push_cast
      rw [← Nat.add_assoc, hu (N + j)]
      refine ⟨hd', ?_, hlower'⟩
      nlinarith only [hval, hd', mul_nonneg hj₀ hδ]
  let J := N + P
  have hdJ : 1 / (32 * (P : ℝ)) ≤ d J := by
    have heq : (P : ℝ) * δ / 2 = 1 / (32 * (P : ℝ)) := by
      dsimp [δ]
      field_simp [show (P : ℝ) ≠ 0 by linarith] <;> ring
    rw [← heq]
    exact (hplateau P le_rfl).2.2
  let r : ℝ := 4 / (N : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrQ : (Q : ℝ) * r = 1 / 2 := by
    dsimp [r]
    field_simp [hnp.ne']
    linarith
  have hafter (j : ℕ) (hj : j ≤ Q) : (1 - (j : ℝ) * r) * d J ≤ d (J + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hα : 1 - r ≤ b (J + j) := hbTail _ (by dsimp [J]; omega)
      have hnonneg : 0 ≤ 1 - r := by
        have hQ : 1 ≤ (Q : ℝ) := hp.trans hq
        linarith [mul_le_mul_of_nonneg_right hQ hr]
      have hmul := mul_le_mul (ih (by omega)) hα hnonneg (hd₀ (J + j))
      have hstep' := hstep (J + j) (by dsimp [J]; omega)
      have hcross : 0 ≤ (j : ℝ) * r * r * d J :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) hr) (hd₀ J)
      rw [← Nat.add_assoc]
      push_cast
      nlinarith only [hmul, hstep', hcross, hF₀ (J + j) (by dsimp [J]; omega)]
  have hvelocity (j : ℕ) (hj : j ≤ Q) : 1 / (64 * (P : ℝ)) ≤ d (J + j) := by
    have hjr : (j : ℝ) * r ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hr).trans_eq hrQ
    have hhalf := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - (j : ℝ) * r by linarith)
      hdJ (by positivity) (by linarith : 0 ≤ 1 - (j : ℝ) * r)
    have heq : (1 / 2 : ℝ) * (1 / (32 * (P : ℝ))) = 1 / (64 * (P : ℝ)) := by ring
    rw [← heq]
    exact hhalf.trans (hafter j hj)
  have hdisplacement (j : ℕ) (hj : j ≤ Q) :
      u (J + j) ≤ 1 - (j : ℝ) / (64 * (P : ℝ)) := by
    induction j with
    | zero => simpa [hu₀] using hanti (Nat.zero_le J)
    | succ j ih =>
      have hv := hvelocity (j + 1) hj
      rw [← Nat.add_assoc, hu (J + j)]
      rw [← Nat.add_assoc] at hv
      push_cast
      rw [add_div]
      linarith only [hv, ih (by omega)]
  exact ⟨hanti, hdisplacement Q le_rfl⟩

private theorem hinge_ripa_overshoot {P Q N : ℕ}
    (hP : 0 < P) (hPQ : P ≤ Q) (hN : N = 8 * Q)
    (c : HingeSpace) (hc : ∀ i, 0 ≤ c i) (x y : ℕ → HingeSpace) (s : ℕ → ℝ)
    (hs : ∀ k, 1 ≤ k → 0 ≤ s k)
    (hsEarly : ∀ k, 1 ≤ k → k < N → s k ≤ (P : ℝ)^2)
    (hsPlateau : ∀ j < P, s (N + j) = (N : ℝ)^2)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData HingeSpace
      (fun v => ↑(hingeObjective c v)) (1 + s k))
    (hRipa : RIPA x y (fun k => ((k : ℝ) - 1) / ((k : ℝ) + 3))
      (fun k => s k / (1 + s k)) (fun k => 1 + s k) (fun v => ↑(hingeObjective c v)) M)
    (i : ℕ) (A : ℝ) (hA : 0 < A) (hx₀ : x 0 i = A) (hx₁ : x 1 i = A)
    (hci : c i = A * (1 / (16 * (P : ℝ)^2)) / (N : ℝ)^2) :
    Antitone (fun k => x k i) ∧ x (N + P + Q) i ≤ A * (1 - (Q : ℝ) / (64 * (P : ℝ))) := by
  let u (k : ℕ) := x k i / A
  let δ : ℝ := 1 / (16 * (P : ℝ)^2)
  let b (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + 3)
  let d (k : ℕ) := u (k - 1) - u k
  have hu (k : ℕ) : A * u k = x k i := by
    dsimp [u]
    field_simp [hA.ne']
  have hstep (k : ℕ) (hk : 1 ≤ k) :
      d (k + 1) = b k * d k +
        min (s k / (1 + s k) * max (u k - b k * d k) 0) (s k * δ / (N : ℝ)^2) := by
    let Y := u k - b k * d k
    let r := s k / (1 + s k)
    have hμ : 0 < 1 + s k := by linarith [hs k hk]
    have hr : 0 ≤ r := div_nonneg (hs k hk) hμ.le
    have hy := congrArg (fun v : HingeSpace => v i) (hRipa.y_eq k hk)
    change y k i = x k i + b k * (x k i - x (k - 1) i) at hy
    have hY : y k i = A * Y := by
      rw [hy, ← hu k, ← hu (k - 1)]
      dsimp only [Y, d]
      ring
    have hx := congrArg (fun v : HingeSpace => v i) (hRipa.x_eq k hk)
    change x (k + 1) i = (1 - r) * y k i + r * (M k hk).prox (y k) i at hx
    rw [hinge_prox_coordinate c hc (M k hk), hY] at hx
    have hforce : r * min (max (A * Y) 0) ((1 + s k) * c i) =
        A * min (r * max Y 0) (s k * δ / (N : ℝ)^2) := by
      change c i = A * δ / (N : ℝ)^2 at hci
      rw [hci, show (1 + s k) * (A * δ / (N : ℝ)^2) =
        A * ((1 + s k) * δ / (N : ℝ)^2) by ring]
      rw [show max (A * Y) 0 = A * max Y 0 by
        rw [mul_max_of_nonneg _ _ hA.le, mul_zero]]
      rw [← mul_min_of_nonneg _ _ hA.le, mul_left_comm r A, mul_min_of_nonneg _ _ hr]
      have hscale : r * ((1 + s k) * δ / (N : ℝ)^2) = s k * δ / (N : ℝ)^2 := by
        dsimp only [r]
        field_simp [hμ.ne'] <;> ring
      rw [hscale]
    let F := min (r * max Y 0) (s k * δ / (N : ℝ)^2)
    have hnext : x (k + 1) i = A * (Y - F) := by
      change r * min (max (A * Y) 0) ((1 + s k) * c i) = A * F at hforce
      linear_combination hx - hforce
    have hnext' : u (k + 1) = Y - F := by
      apply mul_left_cancel₀ hA.ne'
      exact (hu (k + 1)).trans hnext
    change u ((k + 1) - 1) - u (k + 1) = b k * d k + F
    rw [Nat.add_sub_cancel, hnext']
    dsimp only [Y]
    ring
  obtain ⟨hanti, hbound⟩ := polynomial_hinge_overshoot hP hPQ hN s u
    (by simp [u, hx₀, hA.ne']) (by simp [u, hx₁, hA.ne']) hs hsEarly hsPlateau hstep
  refine ⟨fun j k hjk => ?_, ?_⟩
  · change x k i ≤ x j i
    rw [← hu k, ← hu j]
    exact mul_le_mul_of_nonneg_left (hanti hjk) hA.le
  · rw [← hu (N + P + Q)]
    exact mul_le_mul_of_nonneg_left hbound hA.le

private def hingeTime : ℕ → ℕ
  | 0 => 1
  | i + 1 => 1024 * (2 ^ i)^2 * hingeTime i

private theorem hingeTime_pos (i : ℕ) : 0 < hingeTime i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [hingeTime]
    positivity

private theorem hingeTime_strictMono : StrictMono hingeTime := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [hingeTime]
  have h : 0 < hingeTime i := hingeTime_pos i
  have hpow : 0 < (2 : ℕ) ^ i := by positivity
  have hfactor : 1 < 1024 * ((2 : ℕ) ^ i)^2 := by nlinarith
  simpa using Nat.mul_lt_mul_of_pos_right hfactor h

private theorem index_le_hingeTime (i : ℕ) : i ≤ hingeTime i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hingeTime_strictMono (Nat.lt_succ_self i)))

private def hingePlateau (k : ℕ) : ℕ := Nat.findGreatest (fun i => hingeTime i ≤ k) k

private def hingeStep (k : ℕ) : ℝ := (hingeTime (hingePlateau k) : ℝ)^2

private theorem hingeStep_pos (k : ℕ) : 0 < hingeStep k := by
  unfold hingeStep
  exact pow_pos (by exact_mod_cast hingeTime_pos (hingePlateau k)) _

private theorem hingeStep_mono : Monotone hingeStep := by
  intro k l hkl
  have h : hingePlateau k ≤ hingePlateau l :=
    Nat.findGreatest_mono (fun _ hi => hi.trans hkl) hkl
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hingeTime_strictMono.monotone h) 2

private theorem hingeStep_le (k : ℕ) (hk : 1 ≤ k) : hingeStep k ≤ (k : ℝ)^2 := by
  have h : hingeTime (hingePlateau k) ≤ k :=
    Nat.findGreatest_spec (P := fun i => hingeTime i ≤ k) (Nat.zero_le k) (by simpa [hingeTime] using hk)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h) 2

private theorem hingeStep_eq {i k : ℕ} (h₁ : hingeTime i ≤ k)
    (h₂ : k < hingeTime (i + 1)) : hingeStep k = (hingeTime i : ℝ)^2 := by
  have hi : i ≤ hingePlateau k :=
    Nat.le_findGreatest ((index_le_hingeTime i).trans h₁) h₁
  have hk : 1 ≤ k := (hingeTime_pos i).trans_le h₁
  have hspec : hingeTime (hingePlateau k) ≤ k :=
    Nat.findGreatest_spec (P := fun j => hingeTime j ≤ k) (Nat.zero_le k) (by simpa [hingeTime] using hk)
  have hle : hingePlateau k ≤ i := by
    by_contra! h
    exact (not_le_of_gt h₂) ((hingeTime_strictMono.monotone (Nat.succ_le_of_lt h)).trans hspec)
  rw [hingeStep, le_antisymm hle hi]

private theorem hingeObjective_properties (c : HingeSpace) (hc : ∀ i, 0 ≤ c i)
    (hs : Summable (fun i => c i)) :
    let Φ : HingeSpace → EReal := fun v => ↑(hingeObjective c v)
    ERealFunction.IsProper Φ ∧ LowerSemicontinuous Φ ∧ IsERealConvex Φ ∧
      ∀ v, Φ 0 ≤ Φ v := by
  intro Φ
  have hterm (v : HingeSpace) : Summable (fun i => c i * max (v i) 0) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (hc i) (le_max_right _ _)) ?_ (hs.mul_right ‖v‖)
    intro i
    refine mul_le_mul_of_nonneg_left (max_le ?_ (norm_nonneg _)) (hc i)
    exact (Real.le_norm_self _).trans (lp.norm_apply_le_norm (by norm_num) v i)
  have hle (v w : HingeSpace) : hingeObjective c v ≤ hingeObjective c w + (∑' i, c i) * ‖v - w‖ := by
    have hpoint (i : ℕ) : max (v i) 0 ≤ max (w i) 0 + ‖v - w‖ := by
      apply max_le
      · have hnorm := (Real.le_norm_self ((v - w) i)).trans (lp.norm_apply_le_norm (by norm_num) (v - w) i)
        change v i - w i ≤ ‖v - w‖ at hnorm
        linarith [le_max_left (w i) (0 : ℝ)]
      · exact add_nonneg (le_max_right _ _) (norm_nonneg _)
    have h := (hterm v).tsum_le_tsum
      (fun i => mul_le_mul_of_nonneg_left (hpoint i) (hc i)) (by
        simp only [mul_add]
        exact (hterm w).add (hs.mul_right ‖v - w‖))
    simp only [mul_add, Summable.tsum_add (hterm w) (hs.mul_right ‖v - w‖),
      tsum_mul_right] at h
    exact h
  have hLip : LipschitzWith ⟨∑' i, c i, tsum_nonneg hc⟩ (hingeObjective c) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    change -((∑' i, c i) * ‖v - w‖) ≤ _ ∧ _ ≤ (∑' i, c i) * ‖v - w‖
    constructor
    · have h := hle w v
      rw [norm_sub_rev] at h
      linarith
    · linarith [hle v w]
  refine ⟨⟨fun v => EReal.coe_ne_bot _, ⟨0, (ERealFunction.mem_dom_iff Φ 0).2 (EReal.coe_lt_top _)⟩⟩,
    (continuous_coe_real_ereal.comp hLip.continuous).lowerSemicontinuous, ?_, ?_⟩
  · intro v w a b ha hb hab
    change (↑(hingeObjective c (a • v + b • w)) : EReal) ≤
      (a : EReal) * ↑(hingeObjective c v) + (b : EReal) * ↑(hingeObjective c w)
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hpoint (i : ℕ) : max ((a • v + b • w) i) 0 ≤ a * max (v i) 0 + b * max (w i) 0 := by
      change max (a * v i + b * w i) 0 ≤ _
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    have h := (hterm (a • v + b • w)).tsum_le_tsum (fun i =>
      show c i * max ((a • v + b • w) i) 0 ≤
          a * (c i * max (v i) 0) + b * (c i * max (w i) 0) from
        (mul_le_mul_of_nonneg_left (hpoint i) (hc i)).trans_eq (by ring))
      (((hterm v).mul_left a).add ((hterm w).mul_left b))
    rw [Summable.tsum_add ((hterm v).mul_left a) ((hterm w).mul_left b),
      tsum_mul_left, tsum_mul_left] at h
    exact h
  · intro v
    change (↑(hingeObjective c 0) : EReal) ≤ ↑(hingeObjective c v)
    rw [EReal.coe_le_coe_iff]
    have hz : hingeObjective c 0 = 0 := by
      change (∑' i, c i * max (0 : ℝ) 0) = 0
      simp
    rw [hz]
    exact tsum_nonneg fun i => mul_nonneg (hc i) (le_max_right _ _)

private theorem hingeEnvelope_properties (c : HingeSpace)
    {τ : ℝ} (D : ExtendedMoreauData HingeSpace (fun v => ↑(hingeObjective c v)) τ)
    (hgrad : ∀ x, HasGradientAt (fun y => (D.envelope y).toReal) (D.gradient x) x) :
    ERealFunction.IsProper D.envelope ∧ LowerSemicontinuous D.envelope ∧
      IsERealConvex D.envelope := by
  let cost (v w : HingeSpace) : ℝ := hingeObjective c w + (2 * τ)⁻¹ * ‖v - w‖^2
  have hcost (v : HingeSpace) : D.envelope v = (cost v (D.prox v) : EReal) := by
    rw [D.envelope_eq]
    apply le_antisymm
    · simpa only [cost, EReal.coe_add] using
        (sInf_le (a := (hingeObjective c (D.prox v) : EReal) + ↑((2 * τ)⁻¹ * ‖v - D.prox v‖^2))
          (Set.mem_range_self (D.prox v)))
    · apply le_sInf
      rintro _ ⟨w, rfl⟩
      simpa only [cost, EReal.coe_add] using D.prox_is_argmin v w
  have hcoe (v : HingeSpace) : (↑(D.envelope v).toReal : EReal) = D.envelope v := by
    rw [hcost, EReal.toReal_coe]
  have hcont : Continuous D.envelope := by
    simpa only [Function.comp_def, hcoe] using
      continuous_coe_real_ereal.comp (continuous_iff_continuousAt.mpr fun v => (hgrad v).continuousAt)
  refine ⟨⟨fun v => by rw [hcost]; exact EReal.coe_ne_bot _,
    ⟨0, (ERealFunction.mem_dom_iff _ _).2 (by rw [hcost]; exact EReal.coe_lt_top _)⟩⟩,
    hcont.lowerSemicontinuous, ?_⟩
  intro v w a b ha hb hab
  have hfirst : D.envelope (a • v + b • w) ≤
      (cost (a • v + b • w) (a • D.prox v + b • D.prox w) : EReal) := by
    rw [D.envelope_eq]
    dsimp only [cost]
    rw [EReal.coe_add]
    exact sInf_le (Set.mem_range_self (a • D.prox v + b • D.prox w))
  refine hfirst.trans ?_
  rw [hcost v, hcost w, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hφ := D.convex (D.prox v) (D.prox w) a b ha hb hab
  change (↑(hingeObjective c (a • D.prox v + b • D.prox w)) : EReal) ≤
    (a : EReal) * ↑(hingeObjective c (D.prox v)) + (b : EReal) * ↑(hingeObjective c (D.prox w)) at hφ
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hφ
  have hnorm : ‖(a • v + b • w) - (a • D.prox v + b • D.prox w)‖ ≤
      a * ‖v - D.prox v‖ + b * ‖w - D.prox w‖ := by
    rw [show (a • v + b • w) - (a • D.prox v + b • D.prox w) =
      a • (v - D.prox v) + b • (w - D.prox w) by module]
    simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
      norm_add_le (a • (v - D.prox v)) (b • (w - D.prox w))
  have hsq : (a * ‖v - D.prox v‖ + b * ‖w - D.prox w‖)^2 ≤
      a * ‖v - D.prox v‖^2 + b * ‖w - D.prox w‖^2 := by
    simpa only [smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) 2).2
      (show ‖v - D.prox v‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg _)
      (show ‖w - D.prox w‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg _) ha hb hab
  have hτ := D.parameter_pos
  have h := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq) (show 0 ≤ (2 * τ)⁻¹ by positivity)
  dsimp only [cost]
  linear_combination hφ + h

private noncomputable def hingeTrajectory
    (s : ℕ → ℝ) (c initial : HingeSpace)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData HingeSpace (fun v => ↑(hingeObjective c v)) (1 + s k)) :
    ℕ → HingeSpace
  | 0 => initial
  | 1 => initial
  | k + 2 =>
    let v := hingeTrajectory s c initial M (k + 1) +
      (((k : ℝ) + 1 - 1) / ((k : ℝ) + 1 + 3)) •
        (hingeTrajectory s c initial M (k + 1) - hingeTrajectory s c initial M k)
    (1 - s (k + 1) / (1 + s (k + 1))) • v +
      (s (k + 1) / (1 + s (k + 1))) • (M (k + 1) (by omega)).prox v

set_option maxHeartbeats 600000 in
/-- Bounded normalized proximal parameters do not guarantee weak convergence. -/
theorem ripa_polynomial_counterexample :
    let H := lp (fun _ : ℕ => ℝ) 2
    ∃ (x y : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal)
      (_ : StandingAssumptions H Φ α ρ μ)
      (M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k))
      (L : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k))
      (_ : ∀ k (hk : 1 ≤ k), ExtendedMoreauData H (L k hk).envelope (ripaS ρ μ k)),
      RIPA x y α ρ μ Φ M ∧
      (∀ k, 1 ≤ k → α k = 1 - (4 : ℝ) / ((k : ℝ) + 3)) ∧
      (∀ k, ripaLambda ρ μ k = 1) ∧
      BddAbove (Set.range (fun n : ℕ => Real.sqrt (μ (n + 1)) / ((n : ℝ) + 1))) ∧
      ¬ BddAbove (Set.range (fun k => ‖x k‖)) ∧
      ¬ ∃ z : H, ∀ f : H →L[ℝ] ℝ,
        Tendsto (fun k => f (x k)) atTop (nhds (f z)) := by
  let amplitudes (i : ℕ) : ℝ := (1 / 2)^i
  let coefficients (i : ℕ) : ℝ :=
    amplitudes i * (1 / (16 * (hingeTime i : ℝ)^2)) / (hingeTime (i + 1) : ℝ)^2
  have hamp (i : ℕ) : 0 < amplitudes i := by positivity [amplitudes]
  have hcoeff (i : ℕ) : 0 ≤ coefficients i ∧ coefficients i ≤ amplitudes i := by
    have hP : (1 : ℝ) ≤ (hingeTime i : ℝ) := by exact_mod_cast hingeTime_pos i
    have hN : (1 : ℝ) ≤ (hingeTime (i + 1) : ℝ) := by exact_mod_cast hingeTime_pos (i + 1)
    have hP2 : (1 : ℝ) ≤ (hingeTime i : ℝ)^2 := by nlinarith
    have hN2 : (1 : ℝ) ≤ (hingeTime (i + 1) : ℝ)^2 := by nlinarith
    have hδ : 1 / (16 * (hingeTime i : ℝ)^2) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    refine ⟨by dsimp only [coefficients]; positivity, ?_⟩
    dsimp only [coefficients]
    apply (div_le_iff₀ (by positivity)).2
    exact (mul_le_of_le_one_right (hamp i).le hδ).trans
      (le_mul_of_one_le_right (hamp i).le hN2)
  have hA_summable : Summable amplitudes :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hA_two : Memℓp amplitudes 2 := by
    apply memℓp_gen
    have hsum : Summable (fun i : ℕ => (1 / 4 : ℝ)^i) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hsum.congr fun i => ?_
    rw [show (2 : ENNReal).toReal = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [Real.norm_of_nonneg (hamp i).le]
    dsimp only [amplitudes]
    rw [← pow_mul, mul_comm i 2, pow_mul]
    norm_num
  let initial : HingeSpace := ⟨amplitudes, hA_two⟩
  let c : HingeSpace := ⟨coefficients, hA_two.mono' fun i => by
    rw [Real.norm_of_nonneg (hcoeff i).1, Real.norm_of_nonneg (hamp i).le]
    exact (hcoeff i).2⟩
  let Φ : HingeSpace → EReal := fun v => ↑(hingeObjective c v)
  obtain ⟨hproper, hlsc, hconv, hmin⟩ := hingeObjective_properties c
    (fun i => (hcoeff i).1) (Summable.of_nonneg_of_le (fun i => (hcoeff i).1)
      (fun i => (hcoeff i).2) hA_summable)
  let α (k : ℕ) : ℝ := ((k : ℝ) - 1) / ((k : ℝ) + 3)
  let μ (k : ℕ) : ℝ := 1 + hingeStep k
  let ρ (k : ℕ) : ℝ := hingeStep k / μ k
  have hμpos (k : ℕ) : 0 < μ k := by dsimp [μ]; linarith [hingeStep_pos k]
  have hs (k : ℕ) : ripaS ρ μ k = hingeStep k := by
    dsimp [ripaS, ρ]
    field_simp [(hμpos k).ne']
  have hlambda (k : ℕ) : ripaLambda ρ μ k = 1 := by
    dsimp [ripaLambda, ρ]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (hμpos k).ne']
    simp [μ]
  have hα (k : ℕ) (hk : 1 ≤ k) : 0 ≤ α k ∧ α k ≤ 1 := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hd : 0 < (k : ℝ) + 3 := by positivity
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hschedule (k : ℕ) (_ : 1 ≤ k) : α k = 1 - (4 : ℝ) / ((k : ℝ) + 3) := by
    dsimp [α]
    field_simp
    <;> ring
  have A : StandingAssumptions HingeSpace Φ α ρ μ := by
    refine ⟨hconv, hlsc, hproper, ⟨0, hmin⟩, hα, ?_, ?_, fun k _ => hμpos k, ?_, ?_, ?_, ?_⟩
    · intro k hk
      exact (polynomial_tail (a := 4) (K := 3) (by norm_num) (fun j hj => (hα j hj).1)
        (by simpa using hschedule) k hk (by norm_num)).1
    · intro k _
      exact ⟨div_pos (hingeStep_pos k) (hμpos k), (div_le_one (hμpos k)).2 (by dsimp [μ]; linarith)⟩
    · intro k _ l _ _
      change ripaLambda ρ μ k ≤ ripaLambda ρ μ l
      simp only [hlambda, le_refl]
    · intro k _ l _ h
      change ripaS ρ μ k ≤ ripaS ρ μ l
      simpa only [hs] using hingeStep_mono h
    · intro k _
      change 0 < ripaLambda ρ μ k
      rw [hlambda]
      norm_num
    · intro k _
      change 0 < ripaS ρ μ k
      rw [hs]
      exact hingeStep_pos k
  let M (k : ℕ) (_ : 1 ≤ k) : ExtendedMoreauData HingeSpace Φ (μ k) :=
    (ExtendedMoreauData.exists_on_hilbert hproper hlsc hconv (hμpos k)).choose
  obtain ⟨D, hgrad⟩ := ExtendedMoreauData.exists_on_hilbert hproper hlsc hconv
    (ell := 1) (by norm_num)
  obtain ⟨hDproper, hDlsc, hDconv⟩ := hingeEnvelope_properties c D hgrad
  let L (k : ℕ) (_ : 1 ≤ k) : ExtendedMoreauData HingeSpace Φ (ripaLambda ρ μ k) :=
    (hlambda k).symm ▸ D
  have hL (k : ℕ) (hk : 1 ≤ k) : (L k hk).envelope = D.envelope := by
    have hcast (t : ℝ) (e : (1 : ℝ) = t) :
        (e ▸ D : ExtendedMoreauData HingeSpace Φ t).envelope = D.envelope := by
      subst t
      rfl
    exact hcast _ (hlambda k).symm
  let MS (k : ℕ) (hk : 1 ≤ k) :
      ExtendedMoreauData HingeSpace (L k hk).envelope (ripaS ρ μ k) :=
    (hL k hk).symm ▸ (ExtendedMoreauData.exists_on_hilbert hDproper hDlsc hDconv
      (A.s_pos k hk)).choose
  let x := hingeTrajectory hingeStep c initial M
  let y (k : ℕ) := x k + α k • (x k - x (k - 1))
  have hRipa : RIPA x y α ρ μ Φ M := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [x, hingeTrajectory, y, α, ρ, μ, Nat.cast_succ, Nat.add_sub_cancel]
  refine ⟨x, y, α, ρ, μ, Φ, A, M, L, MS, hRipa, hschedule, hlambda, ?_, ?_⟩
  · refine ⟨2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hstep := hingeStep_le (n + 1) (by omega)
    push_cast at hstep
    apply (div_le_iff₀ hp).2
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    dsimp [μ]
    nlinarith
  have hlarge (i : ℕ) : (2 : ℝ)^i ≤ ‖x (hingeTime (i + 1) + hingeTime i +
        128 * (2 ^ i)^2 * hingeTime i)‖ := by
    let P := hingeTime i
    let Q := 128 * (2 ^ i)^2 * P
    let N := hingeTime (i + 1)
    have hP : 0 < P := hingeTime_pos i
    have hPN : P < N := hingeTime_strictMono (Nat.lt_succ_self i)
    have hpow : 0 < (2 : ℕ)^i := by positivity
    have hPQ : P ≤ Q := by
      dsimp [Q]
      have h : 1 ≤ 128 * ((2 : ℕ)^i)^2 := by nlinarith
      simpa using Nat.mul_le_mul_right P h
    have hN : N = 8 * Q := by dsimp [N, Q]; rw [hingeTime]; ring
    have hEarly (k : ℕ) (_ : 1 ≤ k) (hk : k < N) : hingeStep k ≤ (P : ℝ)^2 := by
      have hNstep : hingeStep (N - 1) = (P : ℝ)^2 :=
        hingeStep_eq (by change P ≤ N - 1; omega) (by change N - 1 < N; omega)
      have h := hingeStep_mono (show k ≤ N - 1 by omega)
      rwa [hNstep] at h
    have hPlateau (j : ℕ) (hj : j < P) : hingeStep (N + j) = (N : ℝ)^2 := by
      apply hingeStep_eq (i := i + 1) (by change N ≤ N + j; omega)
      rw [hingeTime]
      have hf : 1 < 1024 * ((2 : ℕ)^(i + 1))^2 := by
        have : 0 < (2 : ℕ)^(i + 1) := by positivity
        nlinarith
      have htwice := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hf)
      change N + j < 1024 * ((2 : ℕ)^(i + 1))^2 * N
      omega
    obtain ⟨_, hbound⟩ := hinge_ripa_overshoot hP hPQ hN c (fun j => (hcoeff j).1)
      x y hingeStep (fun k _ => (hingeStep_pos k).le) hEarly hPlateau M hRipa i
      (amplitudes i) (hamp i) rfl rfl rfl
    have hD : 1 ≤ (2 : ℝ)^i := one_le_pow₀ (by norm_num)
    have hA : amplitudes i * (2 : ℝ)^i = 1 := by
      dsimp only [amplitudes]
      rw [← mul_pow]
      norm_num
    have hsmall : x (N + P + Q) i ≤ -((2 : ℝ)^i) := by
      have hQ : (Q : ℝ) / (64 * (P : ℝ)) = 2 * ((2 : ℝ)^i)^2 := by
        dsimp only [Q]
        push_cast
        field_simp [show (P : ℝ) ≠ 0 by exact_mod_cast hP.ne']
        <;> ring
      rw [hQ] at hbound
      have ht : amplitudes i * (1 - 2 * ((2 : ℝ)^i)^2) ≤ -(2 : ℝ)^i := by
        calc
          _ ≤ amplitudes i * (-((2 : ℝ)^i)^2) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (hamp i).le
          _ = _ := by linear_combination -((2 : ℝ)^i) * hA
      exact hbound.trans ht
    have hx0 : x (N + P + Q) i ≤ 0 := hsmall.trans (neg_nonpos.mpr (by positivity))
    have hxnorm : (2 : ℝ)^i ≤ ‖x (N + P + Q) i‖ := by
      rw [Real.norm_eq_abs, abs_of_nonpos hx0]
      simpa using neg_le_neg hsmall
    exact hxnorm.trans (lp.norm_apply_le_norm (by norm_num) _ i)
  have hpow (i : ℕ) : (i : ℝ) + 1 ≤ (2 : ℝ)^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) i]
  have hunbounded : ¬ BddAbove (Set.range (fun k => ‖x k‖)) := by
    rintro ⟨C, hC⟩
    obtain ⟨i, hi⟩ := exists_nat_gt C
    have hgt : C < (2 : ℝ)^i := hi.trans_le ((le_add_of_nonneg_right zero_le_one).trans (hpow i))
    exact (not_lt_of_ge ((hlarge i).trans (hC (Set.mem_range_self _)))) hgt
  refine ⟨hunbounded, ?_⟩
  rintro ⟨z, hz⟩
  let g (k : ℕ) : HingeSpace →L[ℝ] ℝ := InnerProductSpace.toDual ℝ HingeSpace (x k)
  have hg (v : HingeSpace) : ∃ C, ∀ k, ‖g k v‖ ≤ C := by
    have h := Metric.isBounded_range_of_tendsto _ (hz (InnerProductSpace.toDual ℝ HingeSpace v))
    obtain ⟨C, hC⟩ := h.exists_norm_le
    refine ⟨C, fun k => ?_⟩
    simpa only [g, InnerProductSpace.toDual_apply_apply, real_inner_comm] using hC _ (Set.mem_range_self k)
  obtain ⟨C, hC⟩ := banach_steinhaus hg
  apply hunbounded
  refine ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  simpa only [g, LinearIsometryEquiv.norm_map] using hC k

/-- The polynomial inertial rates and weak convergence under an effective-step bound
or weighted square summability of the increments. -/
theorem ripa_polynomial_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal)
    (A : StandingAssumptions H Φ α ρ μ)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k))
    (L : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k (hk : 1 ≤ k), ExtendedMoreauData H (L k hk).envelope (ripaS ρ μ k))
    (hgen : RIPA x y α ρ μ Φ M)
    (a : ℝ) (ha : 3 < a) (K : ℕ) (hK : a ≤ (K : ℝ) + 1)
    (hschedule : ∀ k, 1 ≤ k → α k = 1 - a / ((k : ℝ) + K)) :
    let p (n : ℕ) := (L (n + 1) (by omega)).prox (x (n + 1))
    let m := (sInf (Set.range Φ)).toReal
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)^2 *
      (((L (n + 1) (by omega)).envelope (x (n + 1))).toReal - m)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)^2 * ((Φ (p n)).toReal - m)) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / Real.sqrt (μ (n + 1)) *
      ‖x (n + 1) - p n‖) atTop (nhds 0) ∧
    (BddAbove (Set.range (fun n : ℕ => Real.sqrt (μ (n + 1)) / ((n : ℝ) + 1))) →
      (BddAbove (Set.range (fun n : ℕ => ripaS ρ μ (n + 1))) ∨
        Summable (fun n : ℕ => inertialT α (n + 2) *
          (α (n + 1) * (1 + α (n + 1)) * ‖x (n + 1) - x n‖ ^ 2))) →
      ∃ z : H, (∀ v, Φ z ≤ Φ v) ∧
        ∀ q : H →L[ℝ] ℝ, Tendsto (fun k => q (x k)) atTop (nhds (q z))) := by
  intro p m
  obtain ⟨henv, hpval_scaled, hres_scaled, hbounded⟩ :=
    polynomial_rates_and_bounded_step_convergence x y α ρ μ Φ A M L MS hgen a ha K hK hschedule
  refine ⟨henv, hpval_scaled, hres_scaled, ?_⟩
  intro hμ hsteps
  rcases hsteps with hs | hsum
  · exact hbounded hμ hs
  ·
      obtain ⟨w, hw⟩ := A.has_minimizer
      have hm : (↑m : EReal) = Φ w := minimum_toReal A hw
      let t := inertialT α
      have ht (k : ℕ) (hk : 1 ≤ k) : t k = ((k : ℝ) + K - 1) / (a - 1) :=
        (polynomial_tail ha (fun j hj => (A.alpha_mem j hj).1) hschedule k hk hK).2
      let X (n : ℕ) := x (n + 1)
      let S : Set H := {z | ∀ v, Φ z ≤ Φ v}
      obtain ⟨C, hC⟩ := hμ
      have hres : Tendsto (fun n => ‖p n - X n‖) atTop (nhds 0) := by
        apply squeeze_zero (fun n => norm_nonneg _)
          (g := fun n : ℕ => C * (((n : ℝ) + 1) / Real.sqrt (μ (n + 1)) * ‖X n - p n‖))
        · intro n
          have hμpos := Real.sqrt_pos.2 (A.mu_pos (n + 1) (by omega))
          have hn : 0 < (n : ℝ) + 1 := by positivity
          rw [norm_sub_rev (p n)]
          calc
            ‖X n - p n‖ =
                (Real.sqrt (μ (n + 1)) / ((n : ℝ) + 1)) *
                  (((n : ℝ) + 1) / Real.sqrt (μ (n + 1)) * ‖X n - p n‖) := by
              field_simp [hμpos.ne', hn.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_right (hC (Set.mem_range_self n)) (by positivity)
        · simpa only [mul_zero] using tendsto_const_nhds.mul hres_scaled
      have hptop (n : ℕ) : Φ (p n) ≠ ⊤ := by
        have hle := (L (n + 1) (by omega)).prox_is_argmin (X n) w
        change Φ (p n) + _ ≤ _ at hle
        intro h
        rw [h, EReal.top_add_coe, ← hm, ← EReal.coe_add] at hle
        exact EReal.coe_ne_top _ (top_le_iff.mp hle)
      have hpvalue : Tendsto (fun n => (Φ (p n)).toReal - m) atTop (nhds 0) := by
        have hp0 (n : ℕ) : 0 ≤ (Φ (p n)).toReal - m := by
          apply sub_nonneg.mpr
          rw [← EReal.coe_le_coe_iff, hm, EReal.coe_toReal (hptop n) (A.proper.1 _)]
          exact hw _
        apply squeeze_zero hp0 ?_ hpval_scaled
        intro n
        have hn : 1 ≤ (n : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact le_mul_of_one_le_left (hp0 n) (by nlinarith)
      have hweak (u : ℕ → H) (z : H) :
          Tendsto (fun n => toWeakSpace ℝ H (u n)) atTop (nhds (toWeakSpace ℝ H z)) ↔
          ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (u n)) atTop (nhds (f z)) := by
        rw [weakConvergence_iff_forall_tendsto_inner_right]
        constructor
        · intro h f
          simpa only [← InnerProductSpace.toDual_symm_apply, real_inner_comm] using
            h ((InnerProductSpace.toDual ℝ H).symm f)
        · intro h v
          simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
            h (InnerProductSpace.toDual ℝ H v)
      have hcluster : ∀ z : H,
          IsSequentialClusterPt (fun n => toWeakSpace ℝ H (X n))
            (toWeakSpace ℝ H z) → z ∈ S := by
        rintro z ⟨φ, hφmono, hφweak⟩
        have hproxWeak : Tendsto (fun n => toWeakSpace ℝ H (p (φ n))) atTop
            (nhds (toWeakSpace ℝ H z)) := by
          apply (hweak (p ∘ φ) z).2
          intro f
          have hdiff : Tendsto (fun n => f (p (φ n) - X (φ n))) atTop (nhds 0) := by
            have hn : Tendsto (fun n => p (φ n) - X (φ n)) atTop (nhds 0) :=
              tendsto_zero_iff_norm_tendsto_zero.mpr (hres.comp hφmono.tendsto_atTop)
            simpa [Function.comp_def] using (f.continuous.tendsto 0).comp hn
          simpa [Function.comp_def, map_sub] using ((hweak (X ∘ φ) z).1 hφweak f).add hdiff
        have hsub (ε : ℝ) (hε : 0 < ε) : Φ z ≤ ↑(m + ε) := by
          let B : Set H := {v | Φ v ≤ ↑(m + ε)}
          have hclosed : IsClosed B := A.lower_semicontinuous.isClosed_preimage _
          have hconvex : Convex ℝ B := by
            intro v hv u hu c d hc hd hcd
            change Φ (c • v + d • u) ≤ ↑(m + ε)
            calc
              Φ (c • v + d • u) ≤ (c : EReal) * Φ v + (d : EReal) * Φ u :=
                A.convex v u c d hc hd hcd
              _ ≤ (c : EReal) * ↑(m + ε) + (d : EReal) * ↑(m + ε) :=
                add_le_add (mul_le_mul_of_nonneg_left hv (EReal.coe_nonneg.mpr hc))
                  (mul_le_mul_of_nonneg_left hu (EReal.coe_nonneg.mpr hd))
              _ = ↑(m + ε) := by
                rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
                congr 1
                rw [← add_mul, hcd, one_mul]
          have hmem : ∀ᶠ n in atTop, p (φ n) ∈ B := by
            filter_upwards [(hpvalue.comp hφmono.tendsto_atTop).eventually
              (eventually_lt_nhds hε)] with n hn
            change (Φ (p (φ n))).toReal - m < ε at hn
            change Φ (p (φ n)) ≤ ↑(m + ε)
            rw [← EReal.coe_toReal (hptop (φ n)) (A.proper.1 _), EReal.coe_le_coe_iff]
            linarith
          obtain ⟨N, hN⟩ := eventually_atTop.1 hmem
          exact mem_of_tendsto_weakly_of_isClosed_convex hclosed hconvex
            (fun n => hN (n + N) (Nat.le_add_left N n)) (hproxWeak.comp (tendsto_add_atTop_nat N))
        have hzTop : Φ z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hsub 1 zero_lt_one)
        have hzCoe := EReal.coe_toReal hzTop (A.proper.1 z)
        have hzMin : (Φ z).toReal ≤ m := by
          apply le_of_forall_pos_le_add
          intro ε hε
          exact EReal.coe_le_coe_iff.mp (hzCoe.trans_le (hsub ε hε))
        intro v
        rw [← hzCoe]
        exact (EReal.coe_le_coe_iff.mpr hzMin).trans (hm.le.trans (hw v))
      let T (n : ℕ) := t (n + 1)
      let b (n : ℕ) := α (n + 1)
      let e (n : ℕ) := b n * (1 + b n) * ‖x (n + 1) - x n‖ ^ 2
      have hb (n : ℕ) : 0 ≤ b n := (A.alpha_mem _ (by omega)).1
      have hT (n : ℕ) : 1 ≤ T n := by
        dsimp only [T]
        rw [ht _ (by omega)]
        apply (le_div_iff₀ (show 0 < a - 1 by linarith)).2
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hTrec (n : ℕ) : T (n + 1) * b n = T n - 1 := by
        dsimp only [T, b]
        rw [ht _ (by omega), ht _ (by omega), hschedule _ (by omega)]
        push_cast
        field_simp [show a - 1 ≠ 0 by linarith,
          show (n : ℝ) + 1 + K ≠ 0 by positivity]
        <;> ring
      have hdist : ∀ z ∈ S, ∃ r : ℝ, Tendsto (fun n => ‖X n - z‖) atTop (nhds r) := by
          intro z hz
          let D (n : ℕ) : ℝ := ‖x n - z‖ ^ 2
          have hprox (n : ℕ) (u : H) :
              ‖(M (n + 1) (by omega)).prox u - z‖ ≤ ‖u - z‖ := by
            let B := M (n + 1) (by omega)
            let F := ERealFunction.subdifferential Φ
            obtain ⟨hF, hB, _⟩ := B.prox_yosida
            change B.prox = SetValuedOperator.resolventMap F hF _ _ at hB
            have hmem : (0 : H) ∈ F z := by
              apply (ERealFunction.mem_subdifferential_iff Φ z 0).2
              intro v
              simpa using hz v
            have hfix : z ∈ ((μ (n + 1)) • F).resolvent z := by
              apply (SetValuedOperator.mem_resolvent_smul_iff F _ z z).2
              exact ⟨0, hmem, by simp⟩
            have hBz : B.prox z = z := by
              rw [hB]
              exact (SetValuedOperator.resolvent_unique_of_monotone hF.1 B.parameter_pos hfix
                (SetValuedOperator.resolventMap_mem F hF _ _ z)).symm
            have hnonexp := SetValuedOperator.resolvent_selection_nonexpansive_single
              F hF.1 B.parameter_pos (SetValuedOperator.resolventMap F hF _ B.parameter_pos)
              (SetValuedOperator.resolventMap_mem F hF _ B.parameter_pos) u z
            change ‖B.prox u - z‖ ≤ ‖u - z‖
            calc
              _ = ‖B.prox u - B.prox z‖ := by rw [hBz]
              _ ≤ _ := by rw [hB]; exact hnonexp
          have hrec (n : ℕ) : D (n + 2) - D (n + 1) ≤ b n * (D (n + 1) - D n) + e n := by
            have hρ := A.rho_mem (n + 1) (by omega)
            have hdist_le : ‖x (n + 2) - z‖ ≤ ‖y (n + 1) - z‖ := by
              rw [show n + 2 = (n + 1) + 1 by omega, hgen.x_eq (n + 1) (by omega)]
              let u := y (n + 1)
              let v := (M (n + 1) (by omega)).prox u
              let r := ρ (n + 1)
              change ‖(1 - r) • u + r • v - z‖ ≤ ‖u - z‖
              have hr0 : 0 ≤ r := hρ.1.le
              have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hρ.2
              rw [show (1 - r) • u + r • v - z = (1 - r) • (u - z) + r • (v - z) by module]
              calc
                _ ≤ ‖(1 - r) • (u - z)‖ + ‖r • (v - z)‖ := norm_add_le _ _
                _ ≤ (1 - r) * ‖u - z‖ + r * ‖u - z‖ := by
                  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, abs_of_nonneg hr1]
                  exact add_le_add_right (mul_le_mul_of_nonneg_left (hprox n u) hr0) _
                _ = _ := by ring
            let u := x (n + 1) - z
            let v := x (n + 1) - x n
            have hy : y (n + 1) - z = u + b n • v := by
              rw [hgen.y_eq (n + 1) (by omega), Nat.add_sub_cancel]
              dsimp only [u, v, b]
              abel
            have hx : x n - z = u - v := by dsimp only [u, v]; abel
            calc
              D (n + 2) - D (n + 1) ≤ ‖y (n + 1) - z‖ ^ 2 - D (n + 1) :=
                sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg _) hdist_le 2) _
              _ = b n * (D (n + 1) - D n) + e n := by
                change ‖y (n + 1) - z‖ ^ 2 - ‖u‖ ^ 2 =
                  b n * (‖u‖ ^ 2 - ‖x n - z‖ ^ 2) + b n * (1 + b n) * ‖v‖ ^ 2
                rw [hy, hx, norm_add_sq_real, norm_sub_sq_real u v, real_inner_smul_right,
                  norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb n)]
                ring
          obtain ⟨r, hr⟩ := tendsto_of_inertial_distance (fun n => sq_nonneg ‖x n - z‖)
            hT hb hTrec (fun n => by have := hb n; dsimp only [e]; positivity) hrec hsum
          refine ⟨Real.sqrt r, ((Real.continuous_sqrt.tendsto r).comp
            (hr.comp (tendsto_add_atTop_nat 1))).congr' (Eventually.of_forall fun n => ?_)⟩
          change Real.sqrt (‖X n - z‖ ^ 2) = ‖X n - z‖
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      obtain ⟨z, hz, hX⟩ := opial_sequence_converges S X ⟨w, hw⟩ hdist hcluster
      exact ⟨z, hz, fun f => (tendsto_add_atTop_iff_nat 1).mp ((hweak X z).mp hX f)⟩
