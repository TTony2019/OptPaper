import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_4
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_1

open ERealFunction

private theorem summable_of_nonnegative_le_successive_difference
    (E a : ℕ → ℝ) (hE0 : ∀ k, 0 ≤ E k) (ha0 : ∀ k, 0 ≤ a k)
    (hle : ∀ k, a k ≤ E k - E (k + 1)) : Summable a := by
  apply summable_of_sum_range_le ha0
  intro n
  calc
    ∑ k ∈ Finset.range n, a k ≤ ∑ k ∈ Finset.range n, (E k - E (k + 1)) := by
      exact Finset.sum_le_sum fun k hk => hle k
    _ = E 0 - E n := by rw [Finset.sum_range_sub']
    _ ≤ E 0 := sub_le_self _ (hE0 n)

private theorem tendsto_zero_of_tendsto_sq_zero {a : ℕ → ℝ}
    (h : Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hsqrt : Filter.Tendsto (fun k => Real.sqrt (a k ^ 2)) Filter.atTop (nhds 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp h)
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hsqrt

/-- Rates, summability, and gradient decay for RIPA on the positive indices. -/
theorem ripa_rates_under_K1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal) (xstar : H)
    (A : StandingAssumptions H Φ α ρ μ) (hmin : ∀ v, Φ xstar ≤ Φ v)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k))
    (L : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k (hk : 1 ≤ k), ExtendedMoreauData H (L k hk).envelope (ripaS ρ μ k))
    (hgen : RIPA x y α ρ μ Φ M) (hK : HasK1 (inertialT α)) :
    let t := inertialT α
    let s := ripaS ρ μ
    let m := (sInf (Set.range Φ)).toReal
    let E (n : ℕ) := inertialEnergy A x xstar hmin (n + 1) (by omega)
    let gap (k : ℕ) (hk : 1 ≤ k) := ((L k hk).envelope (x k)).toReal - m
    Antitone E ∧ (∃ limit, Filter.Tendsto E Filter.atTop (nhds limit)) ∧
    (∀ k (hk : 1 ≤ k), gap k hk ≤ E 0 / t k ^ 2) ∧
    (∀ k (hk : 1 ≤ k), (Φ ((L k hk).prox (x k))).toReal - m ≤ E 0 / t k ^ 2) ∧
    (∀ k (hk : 1 ≤ k), ‖(L k hk).prox (x k) - x k‖ ≤
      Real.sqrt (2 * ripaLambda ρ μ k * E 0 / t k ^ 2)) ∧
    (∀ k (hk : 1 ≤ k), ‖(L k hk).gradient (x k)‖ ≤
      Real.sqrt (2 * E 0 / (ripaLambda ρ μ k * t k ^ 2))) ∧
    Summable (fun n : ℕ => inertialDelta t (n + 1) * gap (n + 1) (by omega)) ∧
    Summable (fun n : ℕ => s (n + 1) * t (n + 2) ^ 2 *
      ‖(M (n + 1) (by omega)).gradient (y (n + 1))‖ ^ 2) ∧
    Filter.Tendsto (fun n : ℕ => t (n + 2) *
      ‖(M (n + 1) (by omega)).gradient (y (n + 1))‖) Filter.atTop (nhds 0) := by
  intro t s m E gap
  have hmin_eq : sInf (Set.range Φ) = Φ xstar :=
    le_antisymm (sInf_le ⟨xstar, rfl⟩) (le_sInf (by rintro _ ⟨u, rfl⟩; exact hmin u))
  obtain ⟨u, hu⟩ := A.proper.2
  have hm_top : Φ xstar ≠ ⊤ :=
    ((hmin u).trans_lt ((ERealFunction.mem_dom_iff Φ u).mp hu)).ne
  have ht (k : ℕ) (hk : 1 ≤ k) : 1 ≤ t k := by
    change 1 ≤ 1 + _
    apply le_add_of_nonneg_right (tsum_nonneg fun l => ?_)
    split
    · exact Finset.prod_nonneg fun j hj => (A.alpha_mem j (hk.trans (Finset.mem_Icc.mp hj).1)).1
    · exact le_rfl
  have hprox_top (k : ℕ) (hk : 1 ≤ k) : Φ ((L k hk).prox (x k)) ≠ ⊤ := by
    have hle := (L k hk).prox_is_argmin (x k) xstar
    intro h
    rw [h, EReal.top_add_coe] at hle
    have htop := top_le_iff.mp hle
    rw [← EReal.coe_toReal hm_top (A.proper.1 xstar), ← EReal.coe_add] at htop
    exact EReal.coe_ne_top _ htop
  have hvalue (k : ℕ) (hk : 1 ≤ k) :
      gap k hk = (Φ ((L k hk).prox (x k))).toReal - m +
        (2 * ripaLambda ρ μ k)⁻¹ * ‖x k - (L k hk).prox (x k)‖ ^ 2 := by
    dsimp [gap]
    rw [(moreau_envelope_identities Φ _ (L k hk)).2.2.1 (x k),
      EReal.toReal_add (hprox_top k hk) (A.proper.1 _) (EReal.coe_ne_top _)
        (EReal.coe_ne_bot _), EReal.toReal_coe]
    ring
  have hp0 (k : ℕ) (hk : 1 ≤ k) : 0 ≤ (Φ ((L k hk).prox (x k))).toReal - m := by
    change 0 ≤ _ - (sInf (Set.range Φ)).toReal
    rw [hmin_eq]
    exact sub_nonneg.mpr (EReal.toReal_le_toReal (hmin _) (A.proper.1 _) (hprox_top k hk))
  have hquad0 (k : ℕ) (hk : 1 ≤ k) :
      0 ≤ (2 * ripaLambda ρ μ k)⁻¹ * ‖x k - (L k hk).prox (x k)‖ ^ 2 := by
    have := (L k hk).parameter_pos
    positivity
  have hgap (k : ℕ) (hk : 1 ≤ k) : 0 ≤ gap k hk := by
    rw [hvalue]
    exact add_nonneg (hp0 k hk) (hquad0 k hk)
  have hpart (k : ℕ) (hk : 1 ≤ k) : t k ^ 2 * gap k hk ≤ E (k - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have henv : (L (n + 1) hk).envelope (x (n + 1)) =
        moreauEnvelope Φ ⟨ripaLambda ρ μ (n + 1), A.lambda_pos (n + 1) hk⟩ (x (n + 1)) := by
      rw [(L (n + 1) hk).envelope_eq, moreauEnvelope_apply, one_div]
      rfl
    change t (n + 1) ^ 2 * gap (n + 1) hk ≤ inertialEnergy A x xstar hmin (n + 1) hk
    unfold inertialEnergy
    change t (n + 1) ^ 2 * gap (n + 1) hk ≤
      t (n + 1) ^ 2 *
        ((moreauEnvelope Φ ⟨ripaLambda ρ μ (n + 1), A.lambda_pos (n + 1) hk⟩ (x (n + 1))).toReal - m) + _
    rw [← henv]
    apply le_add_of_nonneg_right
    have hpos : 0 < ripaS ρ μ (n + 1) := A.s_pos _ hk
    positivity
  have hE (n : ℕ) : 0 ≤ E n := by
    have hk : 1 ≤ n + 1 := by omega
    simpa only [Nat.add_sub_cancel] using
      (mul_nonneg (sq_nonneg (t (n + 1))) (hgap (n + 1) hk)).trans (hpart (n + 1) hk)
  let a (n : ℕ) := inertialDelta t (n + 1) * gap (n + 1) (by omega)
  let d (n : ℕ) := t (n + 2) ^ 2 / (2 * s (n + 1)) * ‖x (n + 2) - y (n + 1)‖ ^ 2
  have ha (n : ℕ) : 0 ≤ a n := by
    apply mul_nonneg _ (hgap _ _)
    have := hK (n + 1) (by omega)
    unfold inertialDelta
    linarith
  have hd (n : ℕ) : 0 ≤ d n := by
    have hs : 0 < s (n + 1) := A.s_pos _ (by omega)
    dsimp [d]
    positivity
  have henergy (n : ℕ) : E (n + 1) + a n + d n ≤ E n :=
    (ripa_energy_inequalities x y α ρ μ Φ xstar A hmin M L MS hgen).1 (n + 1) (by omega)
  have hanti : Antitone E :=
    antitone_nat_of_succ_le fun n => by linarith only [henergy n, ha n, hd n]
  have hconv : Filter.Tendsto E Filter.atTop (nhds (⨅ n, E n)) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hE n⟩
  have hsumgap : Summable a :=
    summable_of_nonnegative_le_successive_difference E a hE ha
      (fun n => by linarith only [henergy n, hd n])
  have hsumdisp : Summable d :=
    summable_of_nonnegative_le_successive_difference E d hE hd
      (fun n => by linarith only [henergy n, ha n])
  let G (n : ℕ) := ‖(M (n + 1) (by omega)).gradient (y (n + 1))‖
  have hdisp (n : ℕ) : x (n + 2) - y (n + 1) =
      -(s (n + 1) • (M (n + 1) (by omega)).gradient (y (n + 1))) := by
    rw [hgen.x_eq (n + 1) (by omega), ripa_relaxed_eq_gradient]
    abel
  have hd_eq (n : ℕ) : 2 * d n = s (n + 1) * t (n + 2) ^ 2 * G n ^ 2 := by
    have hs : 0 < s (n + 1) := A.s_pos _ (by omega)
    dsimp only [d, G]
    rw [hdisp, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    field_simp [hs.ne']
    <;> ring
  have hsumgrad : Summable (fun n => s (n + 1) * t (n + 2) ^ 2 * G n ^ 2) := by
    simpa only [hd_eq] using hsumdisp.mul_left 2
  have hQzero : Filter.Tendsto (fun n => (t (n + 2) * G n) ^ 2) Filter.atTop (nhds 0) := by
    have hs0 : 0 < s 1 := A.s_pos 1 le_rfl
    have hbound (n : ℕ) : (t (n + 2) * G n) ^ 2 ≤
        (s (n + 1) * t (n + 2) ^ 2 * G n ^ 2) / s 1 := by
      have hn : 1 ≤ n + 1 := by omega
      have hmono : s 1 ≤ s (n + 1) :=
        A.s_mono (show 1 ∈ Set.Ici (1 : ℕ) from Nat.le_refl 1)
          (show n + 1 ∈ Set.Ici (1 : ℕ) from hn) hn
      apply (le_div_iff₀ hs0).mpr
      rw [mul_pow]
      calc
        _ = s 1 * (t (n + 2) ^ 2 * G n ^ 2) := by ring
        _ ≤ s (n + 1) * (t (n + 2) ^ 2 * G n ^ 2) :=
          mul_le_mul_of_nonneg_right hmono (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = _ := by ring
    have hdiv := hsumgrad.tendsto_atTop_zero.div_const (s 1)
    rw [zero_div] at hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun n => sq_nonneg _) hbound
  have hrate (k : ℕ) (hk : 1 ≤ k) : gap k hk ≤ E 0 / t k ^ 2 := by
    have ht0 : 0 < t k := lt_of_lt_of_le zero_lt_one (ht k hk)
    apply (le_div_iff₀ (sq_pos_of_pos ht0)).mpr
    simpa only [mul_comm] using (hpart k hk).trans (hanti (Nat.zero_le (k - 1)))
  have hres (k : ℕ) (hk : 1 ≤ k) :
      ‖x k - (L k hk).prox (x k)‖ ^ 2 ≤ 2 * ripaLambda ρ μ k * E 0 / t k ^ 2 := by
    have hp : 0 < 2 * ripaLambda ρ μ k := mul_pos (by norm_num) (L k hk).parameter_pos
    have hb : (2 * ripaLambda ρ μ k)⁻¹ * ‖x k - (L k hk).prox (x k)‖ ^ 2 ≤
        E 0 / t k ^ 2 := by
      linarith only [hvalue k hk, hp0 k hk, hrate k hk]
    rw [inv_mul_eq_div] at hb
    convert (div_le_iff₀ hp).1 hb using 1 <;> ring
  refine ⟨hanti, ⟨_, hconv⟩, hrate, ?_, ?_, ?_, hsumgap, hsumgrad,
    tendsto_zero_of_tendsto_sq_zero hQzero⟩
  · intro k hk
    linarith only [hvalue k hk, hrate k hk, hquad0 k hk]
  · intro k hk
    rw [norm_sub_rev]
    exact Real.le_sqrt_of_sq_le (hres k hk)
  · intro k hk
    have hl := (L k hk).parameter_pos
    rw [(L k hk).gradient_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, inv_pow, inv_mul_eq_div]
    apply (div_le_iff₀ (sq_pos_of_pos hl)).2
    convert hres k hk using 1
    field_simp [hl.ne']
    <;> ring
