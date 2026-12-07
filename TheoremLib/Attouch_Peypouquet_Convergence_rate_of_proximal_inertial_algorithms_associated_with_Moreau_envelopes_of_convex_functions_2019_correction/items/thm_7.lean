import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.algo_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_6
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_1

/-- A real-valued Moreau envelope is attained at its supplied proximal point. -/
private theorem scaled_norm_sq_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : ℝ) (hs : 0 < s) (v : H) :
    s⁻¹ * ‖v‖ ^ 2 = ((Real.sqrt s)⁻¹ * ‖v‖) ^ 2 := by
  have hs0 : Real.sqrt s ≠ 0 := Real.sqrt_ne_zero'.mpr hs
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  field_simp [hs0]
  nlinarith [hsq]

/-- Zero-padding the doubled perturbation sequence preserves summability. -/
private theorem summable_of_nonnegative_le_successive_difference_plus
    (E a p : ℕ → ℝ) (hE0 : ∀ k, 0 ≤ E k) (ha0 : ∀ k, 0 ≤ a k)
    (hp : Summable p) (hp0 : ∀ k, 0 ≤ p k)
    (hle : ∀ k, a k ≤ E k - E (k + 1) + p k) : Summable a := by
  apply summable_of_sum_range_le ha0
  intro n
  calc
    ∑ k ∈ Finset.range n, a k ≤
        ∑ k ∈ Finset.range n, (E k - E (k + 1) + p k) := by
      exact Finset.sum_le_sum fun k _ => hle k
    _ = E 0 - E n + ∑ k ∈ Finset.range n, p k := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub']
    _ ≤ E 0 + ∑' k, p k := by
      have hpref : ∑ k ∈ Finset.range n, p k ≤ ∑' k, p k :=
        hp.sum_le_tsum _ (fun k _ => hp0 k)
      nlinarith [hE0 n]

/-- Firm nonexpansiveness of a real-valued Moreau proximal map. -/
private theorem tendsto_zero_of_summable_sq_local (u : ℕ → ℝ)
    (hu0 : ∀ k, 0 ≤ u k) (hu : Summable (fun k => (u k)^2)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun k => (u k)^2) Filter.atTop (nhds 0) :=
    hu.tendsto_atTop_zero
  have habs : (fun k => Real.sqrt ((u k)^2)) = u := by
    funext k
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (hu0 k)]
  rw [← habs]
  simpa using hsq.sqrt

/-- A nonnegative sequence bounded above by a sequence tending to zero tends to zero. -/
private theorem tendsto_zero_of_nonneg_le_local (u v : ℕ → ℝ)
    (hu0 : ∀ k, 0 ≤ u k) (huv : ∀ k, u k ≤ v k)
    (hv : Filter.Tendsto v Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
  · exact hu0
  · exact huv

private theorem perturbed_energy_tail_local (E b A R : ℕ → ℝ)
    (hE : ∀ k, 0 ≤ E k) (hb0 : ∀ k, 0 ≤ b k) (hb : Summable b)
    (hA : ∀ k, 0 ≤ A k) (hR : ∀ k, 0 ≤ R k)
    (hstep : ∀ k, E (k + 1) + A k + R k ≤ E k + Real.sqrt (2 * E (k + 1)) * b k) :
    (∃ L, Filter.Tendsto E Filter.atTop (nhds L)) ∧
    (∀ k, E k ≤ E 0 + (Real.sqrt (2 * E 0) + 2 * ∑' i, b i) * ∑' i, b i) ∧
    Summable A ∧ Summable R := by
  let u : ℕ → ℝ := fun k => Real.sqrt (2 * E k)
  have hu (k : ℕ) : 0 ≤ u k := Real.sqrt_nonneg _
  have husq (k : ℕ) : u k ^ 2 = 2 * E k :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (hE k))
  have hu_step (k : ℕ) : u (k + 1) ≤ u k + 2 * b k := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < u (k + 1) by linarith [hu k, hb0 k])
    have hmul := mul_nonneg (sub_nonneg.mpr (show u k ≤ u (k + 1) by
      linarith [hb0 k])) (hu k)
    have hstep' : E (k + 1) + A k + R k ≤ E k + u (k + 1) * b k := hstep k
    nlinarith only [hprod, hmul, husq k, husq (k + 1), hstep', hA k, hR k]
  have hu_le (k : ℕ) : u k ≤ u 0 + 2 * ∑ i ∈ Finset.range k, b i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [hu_step k, ih]
  let B := u 0 + 2 * ∑' i, b i
  have hB : 0 ≤ B := add_nonneg (hu 0) (mul_nonneg (by norm_num) (tsum_nonneg hb0))
  let p : ℕ → ℝ := fun k => B * b k
  have hp : Summable p := hb.mul_left B
  have hp0 (k : ℕ) : 0 ≤ p k := mul_nonneg hB (hb0 k)
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, p i ≤ B * ∑' i, b i := by
    dsimp [p]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb.sum_le_tsum _ (fun i _ => hb0 i)) hB
  have hstepB (k : ℕ) : E (k + 1) + A k + R k ≤ E k + p k := by
    have hbound : u (k + 1) ≤ B := (hu_le _).trans
      (by dsimp [B]; gcongr; exact hb.sum_le_tsum _ (fun i _ => hb0 i))
    exact (hstep k).trans (add_le_add_right (mul_le_mul_of_nonneg_right hbound (hb0 k)) _)
  let F : ℕ → ℝ := fun k => E k - ∑ i ∈ Finset.range k, p i
  have hF : Antitone F := by
    apply antitone_nat_of_succ_le
    intro k
    dsimp [F]
    rw [Finset.sum_range_succ]
    linarith only [hstepB k, hA k, hR k]
  have hbelow : BddBelow (Set.range F) := by
    refine ⟨-(B * ∑' i, b i), ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [F]
    linarith only [hsum k, hE k]
  refine ⟨⟨(⨅ k, F k) + ∑' i, p i, ?_⟩, ?_, ?_, ?_⟩
  · simpa [F] using (tendsto_atTop_ciInf hF hbelow).add hp.hasSum.tendsto_sum_nat
  · intro k
    have hle := hF (Nat.zero_le k)
    dsimp [F] at hle
    simp only [sub_zero] at hle
    change E k ≤ E 0 + B * ∑' i, b i
    linarith only [hle, hsum k]
  · exact summable_of_nonnegative_le_successive_difference_plus E A p hE hA hp hp0
      (fun k => by linarith only [hstepB k, hR k])
  · exact summable_of_nonnegative_le_successive_difference_plus E R p hE hR hp hp0
      (fun k => by linarith only [hstepB k, hA k])


set_option maxHeartbeats 600000 in
/-- The rates for the proximal update (1.46) started from two initial iterates. -/
theorem perturbed_ripa_rates_extended {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y g : ℕ → H) (α ρ μ : ℕ → ℝ)
    (Φ : H → EReal) (xstar : H) (hA : StandingAssumptions H Φ α ρ μ)
    (hmin : ∀ u, Φ xstar ≤ Φ u)
    (L : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k (hk : 1 ≤ k), ExtendedMoreauData H (L k hk).envelope (ripaS ρ μ k))
    (Q : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k))
    (hy : ∀ k : ℕ, 1 ≤ k → y k = x k +
      ((inertialT α k - 1) / inertialT α (k + 1)) • (x k - x (k - 1)))
    (hprox : ∀ k (hk : 1 ≤ k), x (k + 1) = (MS k hk).prox (y k + ripaS ρ μ k • g k))
    (hK : HasK1 (inertialT α))
    (hpert : Summable (fun n => Real.sqrt (ripaS ρ μ (n + 2)) *
      inertialT α (n + 2) * ‖g (n + 1)‖)) :
    let t (n : ℕ) := inertialT α (n + 1)
    let s (n : ℕ) := ripaS ρ μ (n + 1)
    let ell (n : ℕ) := ripaLambda ρ μ (n + 1)
    let m := (Φ xstar).toReal
    let gap (n : ℕ) := ((L (n + 1) (by omega)).envelope (x (n + 1))).toReal - m
    let p (n : ℕ) := (L (n + 1) (by omega)).prox (x (n + 1))
    let z (n : ℕ) := x (n + 1) + (t n - 1) • (x (n + 1) - x n)
    let E (n : ℕ) := t n ^ 2 * gap n + (2 * s n)⁻¹ * ‖z n - xstar‖ ^ 2
    let S := ∑' n, Real.sqrt (s (n + 1)) * t (n + 1) * ‖g (n + 1)‖
    let C := E 0 + (Real.sqrt (2 * E 0) + 2 * S) * S
    (∃ limit, Filter.Tendsto E Filter.atTop (nhds limit)) ∧
    (∀ n, gap n ≤ C / t n ^ 2) ∧
    (∀ n, (Φ (p n)).toReal - m ≤ C / t n ^ 2) ∧
    (∀ n, ‖p n - x (n + 1)‖ ≤ Real.sqrt (2 * ell n * C / t n ^ 2)) ∧
    (∀ n, ‖(L (n + 1) (by omega)).gradient (x (n + 1))‖ ≤
      Real.sqrt (2 * C / (ell n * t n ^ 2))) ∧
    Summable (fun n : ℕ => inertialDelta (inertialT α) (n + 1) * gap n) ∧
    Summable (fun n : ℕ => t (n + 1) ^ 2 * s n *
      ‖g (n + 1) - (Q (n + 1) (by omega)).gradient (y (n + 1) + s n • g (n + 1))‖ ^ 2) ∧
    Filter.Tendsto (fun n : ℕ => Real.sqrt (s n) * t (n + 1) *
      ‖(Q (n + 1) (by omega)).gradient (y (n + 1))‖) Filter.atTop (nhds 0) := by
  intro t s ell m gap p z E S C
  have hs (n : ℕ) : 0 < s n := hA.s_pos _ (by omega)
  have hell (n : ℕ) : 0 < ell n := hA.lambda_pos _ (by omega)
  have ht (n : ℕ) : 1 ≤ t n := by
    change 1 ≤ 1 + _
    apply le_add_of_nonneg_right (tsum_nonneg fun l => ?_)
    split
    · exact Finset.prod_nonneg fun j hj => (hA.alpha_mem j (by
        have := (Finset.mem_Icc.mp hj).1
        omega)).1
    · exact le_rfl
  obtain ⟨u, hu⟩ := hA.proper.2
  have hm_top : Φ xstar ≠ ⊤ :=
    ((hmin u).trans_lt ((ERealFunction.mem_dom_iff Φ u).mp hu)).ne
  have hp_top (n : ℕ) : Φ (p n) ≠ ⊤ := by
    have hle := (L (n + 1) (by omega)).prox_is_argmin (x (n + 1)) xstar
    change Φ (p n) + _ ≤ _ at hle
    intro h
    rw [h, EReal.top_add_coe] at hle
    have htop := top_le_iff.mp hle
    rw [← EReal.coe_toReal hm_top (hA.proper.1 xstar), ← EReal.coe_add] at htop
    exact EReal.coe_ne_top _ htop
  have hvalue (n : ℕ) :
      gap n = (Φ (p n)).toReal - m + (2 * ell n)⁻¹ * ‖x (n + 1) - p n‖ ^ 2 := by
    dsimp only [gap]
    rw [(moreau_envelope_identities Φ _ (L (n + 1) (by omega))).2.2.1,
      EReal.toReal_add (hp_top n) (hA.proper.1 _) (EReal.coe_ne_top _)
        (EReal.coe_ne_bot _), EReal.toReal_coe]
    change _ + (2 * ell n)⁻¹ * ‖x (n + 1) - p n‖ ^ 2 - m = _
    ring
  have hp0 (n : ℕ) : 0 ≤ (Φ (p n)).toReal - m :=
    sub_nonneg.mpr (EReal.toReal_le_toReal (hmin _) (hA.proper.1 _) (hp_top n))
  have hquad0 (n : ℕ) : 0 ≤ (2 * ell n)⁻¹ * ‖x (n + 1) - p n‖ ^ 2 := by
    have := hell n
    positivity
  have hgap (n : ℕ) : 0 ≤ gap n := by
    rw [hvalue]
    exact add_nonneg (hp0 n) (hquad0 n)
  have hpart (n : ℕ) : t n ^ 2 * gap n ≤ E n := by
    dsimp only [E]
    have := hs n
    exact le_add_of_nonneg_right (by positivity)
  have hE (n : ℕ) : 0 ≤ E n := (mul_nonneg (sq_nonneg _) (hgap n)).trans (hpart n)
  have hz (n : ℕ) : (Real.sqrt (s n))⁻¹ * ‖z n - xstar‖ ≤ Real.sqrt (2 * E n) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (hE n)), ← scaled_norm_sq_local _ (hs n)]
    have hnonneg := mul_nonneg (sq_nonneg (t n)) (hgap n)
    have hcoef : (s n)⁻¹ = 2 * (2 * s n)⁻¹ := by field_simp [(hs n).ne']
    rw [hcoef]
    dsimp only [E]
    nlinarith only [hnonneg]
  let b (n : ℕ) := Real.sqrt (s (n + 1)) * t (n + 1) * ‖g (n + 1)‖
  let A (n : ℕ) := inertialDelta (inertialT α) (n + 1) * gap n
  let R (n : ℕ) := t (n + 1) ^ 2 / (2 * s n) * ‖x (n + 2) - y (n + 1)‖ ^ 2
  have hb0 (n : ℕ) : 0 ≤ b n := by dsimp only [b]; have := ht (n + 1); positivity
  have hA0 (n : ℕ) : 0 ≤ A n := by
    apply mul_nonneg _ (hgap _)
    have := hK (n + 1) (by omega)
    unfold inertialDelta
    linarith
  have hR0 (n : ℕ) : 0 ≤ R n := by dsimp only [R]; have := hs n; positivity
  have hstep := (perturbed_ripa_energy_inequalities_extended x y g α ρ μ Φ xstar hA hmin
    L MS hy hprox).1
  have hstep' (n : ℕ) : E (n + 1) + A n + R n ≤
      E n + Real.sqrt (2 * E (n + 1)) * b n := by
    apply (hstep (n + 1) (by omega)).trans
    apply add_le_add_right
    have ht0 : 0 ≤ t (n + 1) := by linarith [ht (n + 1)]
    have hs0 : Real.sqrt (s (n + 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr (hs _)
    calc
      inner ℝ (z (n + 1) - xstar) (t (n + 1) • g (n + 1)) ≤
          ‖z (n + 1) - xstar‖ * ‖t (n + 1) • g (n + 1)‖ := real_inner_le_norm _ _
      _ = ((Real.sqrt (s (n + 1)))⁻¹ * ‖z (n + 1) - xstar‖) * b n := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        dsimp only [b]
        field_simp [hs0]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hz _) (hb0 _)
  obtain ⟨hlimit, hbound, hAsum, hRsum⟩ :=
    perturbed_energy_tail_local E b A R hE hb0 hpert hA0 hR0 hstep'
  have hrate (n : ℕ) : gap n ≤ C / t n ^ 2 := by
    have ht0 : 0 < t n := by linarith [ht n]
    apply (le_div_iff₀ (sq_pos_of_pos ht0)).2
    rw [mul_comm (gap n)]
    exact (hpart n).trans (hbound n)
  have hp_rate (n : ℕ) : (Φ (p n)).toReal - m ≤ C / t n ^ 2 := by
    linarith only [hquad0 n, hvalue n, hrate n]
  have hnorm_rate (n : ℕ) : ‖x (n + 1) - p n‖ ^ 2 ≤ 2 * ell n * C / t n ^ 2 := by
    have hp : 0 < 2 * ell n := mul_pos (by norm_num) (hell n)
    have hquad : (2 * ell n)⁻¹ * ‖x (n + 1) - p n‖ ^ 2 ≤ C / t n ^ 2 := by
      linarith only [hp0 n, hvalue n, hrate n]
    rw [inv_mul_eq_div] at hquad
    convert (div_le_iff₀ hp).1 hquad using 1 <;> ring
  let grad (n : ℕ) := (Q (n + 1) (by omega)).gradient
  let q (n : ℕ) := y (n + 1) + s n • g (n + 1)
  let r (n : ℕ) := g (n + 1) - grad n (q n)
  have hdisp (n : ℕ) : x (n + 2) - y (n + 1) = s n • r n := by
    have hn : 1 ≤ n + 1 := by omega
    have heq := ripa_step_equivalences (Q (n + 1) hn) (ρ (n + 1)) (L (n + 1) hn)
      (MS (n + 1) hn) (q n) (x (n + 2))
    have hx : x (n + 2) = q n - s n • grad n (q n) :=
      heq.2.mp (heq.1.mpr (hprox _ hn))
    rw [hx]
    dsimp only [r, q]
    rw [smul_sub]
    abel
  have hR_eq (n : ℕ) : 2 * R n = t (n + 1) ^ 2 * s n * ‖r n‖ ^ 2 := by
    dsimp only [R]
    rw [hdisp, norm_smul, Real.norm_eq_abs, abs_of_pos (hs _)]
    field_simp [(hs n).ne']
    <;> ring
  have hres : Summable (fun n => t (n + 1) ^ 2 * s n * ‖r n‖ ^ 2) := by
    simpa only [hR_eq] using hRsum.mul_left 2
  refine ⟨hlimit, hrate, hp_rate, ?_, ?_, hAsum, hres, ?_⟩
  · intro n
    rw [norm_sub_rev]
    exact Real.le_sqrt_of_sq_le (hnorm_rate n)
  · intro n
    rw [(L (n + 1) (by omega)).gradient_eq]
    change ‖(ell n)⁻¹ • (x (n + 1) - p n)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hell n))]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, inv_pow, inv_mul_eq_div]
    apply (div_le_iff₀ (sq_pos_of_pos (hell n))).2
    convert hnorm_rate n using 1
    field_simp [(hell n).ne']
    <;> ring
  · let u (n : ℕ) := Real.sqrt (s n) * t (n + 1) * ‖r n‖
    let v (n : ℕ) := Real.sqrt (s n) * t (n + 1) * ‖g (n + 1)‖
    have hu0 (n : ℕ) : 0 ≤ u n := by dsimp only [u]; have := ht (n + 1); positivity
    have hv0 (n : ℕ) : 0 ≤ v n := by dsimp only [v]; have := ht (n + 1); positivity
    have husq : Summable (fun n => u n ^ 2) := by
      convert hres using 1
      funext n
      dsimp only [u]
      rw [mul_pow, mul_pow, Real.sq_sqrt (hs _).le]
      ring
    have hvle (n : ℕ) : v n ≤ b n := by
      dsimp only [v, b]
      have := ht (n + 1)
      gcongr
      have hn : n + 1 ∈ Set.Ici (1 : ℕ) := show 1 ≤ n + 1 by omega
      have hn' : n + 2 ∈ Set.Ici (1 : ℕ) := show 1 ≤ n + 2 by omega
      exact hA.s_mono hn hn' (Nat.le_succ _)
    have hu := tendsto_zero_of_summable_sq_local u hu0 husq
    have hv := tendsto_zero_of_nonneg_le_local v b hv0 hvle hpert.tendsto_atTop_zero
    have huv : Filter.Tendsto (fun n => u n + 2 * v n) Filter.atTop (nhds 0) := by
      simpa using hu.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hv)
    refine tendsto_zero_of_nonneg_le_local _ _ (fun n => ?_) (fun n => ?_) huv
    · have := ht (n + 1)
      positivity
    · have hn : 1 ≤ n + 1 := by omega
      have hlip := (moreau_envelope_identities Φ _ (Q (n + 1) hn)).2.2.2.2 (y (n + 1)) (q n)
      change ‖grad n (y (n + 1)) - grad n (q n)‖ ≤
        (μ (n + 1))⁻¹ * ‖y (n + 1) - q n‖ at hlip
      have hparam : s n + ell n = μ (n + 1) := by
        dsimp [s, ell, ripaS, ripaLambda]
        ring
      have hcoef : (μ (n + 1))⁻¹ ≤ (s n)⁻¹ := by
        rw [← hparam]
        exact inv_anti₀ (hs n) (le_add_of_nonneg_right (hell n).le)
      have hdiff : y (n + 1) - q n = -(s n • g (n + 1)) := by dsimp only [q]; abel
      have hlip' := hlip.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (hs n),
        ← mul_assoc, inv_mul_cancel₀ (hs n).ne', one_mul] at hlip'
      have hident : grad n (q n) = g (n + 1) - r n := by dsimp only [r]; abel
      have hq : ‖grad n (q n)‖ ≤ ‖g (n + 1)‖ + ‖r n‖ := by
        rw [hident]
        exact norm_sub_le _ _
      have hgrad : ‖grad n (y (n + 1))‖ ≤ ‖r n‖ + 2 * ‖g (n + 1)‖ := by
        have htri : ‖grad n (y (n + 1))‖ ≤
            ‖grad n (y (n + 1)) - grad n (q n)‖ + ‖grad n (q n)‖ := by
          simpa only [dist_eq_norm, sub_zero] using
            dist_triangle (grad n (y (n + 1))) (grad n (q n)) (0 : H)
        linarith only [htri, hlip', hq]
      change Real.sqrt (s n) * t (n + 1) * ‖grad n (y (n + 1))‖ ≤ u n + 2 * v n
      have ht0 : 0 ≤ t (n + 1) := by linarith [ht (n + 1)]
      calc
        _ ≤ Real.sqrt (s n) * t (n + 1) * (‖r n‖ + 2 * ‖g (n + 1)‖) :=
          mul_le_mul_of_nonneg_left hgrad (mul_nonneg (Real.sqrt_nonneg _) ht0)
        _ = _ := by dsimp only [u, v]; ring
