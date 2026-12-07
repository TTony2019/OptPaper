import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_3

import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_1

open ERealFunction

private theorem inertial_t_positive_index_local (α : ℕ → ℝ)
    (hα : ∀ j, 1 ≤ j → 0 ≤ α j) (hK0 : HasK0 α) (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ inertialT α k ∧ 1 + α k * inertialT α (k + 1) = inertialT α k := by
  let a (j : ℕ) := if 1 ≤ j then α j else 0
  have ha (j : ℕ) : 0 ≤ a j := by
    by_cases hj : 1 ≤ j <;> simp [a, hj, hα]
  have hs (i : ℕ) (hi : 1 ≤ i) (l : ℕ) :
      (if i ≤ l then ∏ j ∈ Finset.Icc i l, a j else 0) =
        (if i ≤ l then ∏ j ∈ Finset.Icc i l, α j else 0) := by
    split_ifs
    · apply Finset.prod_congr rfl
      intro j hj
      exact if_pos (hi.trans (Finset.mem_Icc.mp hj).1)
    · rfl
  have hKa : HasK0 a := fun i hi => by simpa only [hs i hi] using hK0 i hi
  have ht (i : ℕ) (hi : 1 ≤ i) : inertialT a i = inertialT α i := by
    simp only [inertialT, hs i hi]
  constructor
  · rw [← ht k hk]
    exact le_add_of_nonneg_right (tsum_nonneg fun l => by
      split
      · exact Finset.prod_nonneg fun j _ => ha j
      · rfl)
  · simpa only [show a k = α k from if_pos hk, ht k hk, ht (k + 1) (by omega)] using
      (inertialT_recurrence a ha hKa k hk).1

/-- The three Lyapunov inequalities for the relaxed inertial proximal iteration. -/
theorem ripa_energy_inequalities {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal) (xstar : H)
    (A : StandingAssumptions H Φ α ρ μ) (hmin : ∀ v, Φ xstar ≤ Φ v)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k))
    (L : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k (hk : 1 ≤ k), ExtendedMoreauData H (L k hk).envelope (ripaS ρ μ k))
    (hgen : RIPA x y α ρ μ Φ M) :
    let t := inertialT α
    let s := ripaS ρ μ
    let gap (k : ℕ) (hk : 1 ≤ k) :=
      ((L k hk).envelope (x k)).toReal - (sInf (Set.range Φ)).toReal
    (∀ k, ∀ hk : 1 ≤ k,
      inertialEnergy A x xstar hmin (k + 1) (by omega) + inertialDelta t k * gap k hk +
        t (k + 1)^2 / (2 * s k) * ‖x (k + 1) - y k‖^2 ≤ inertialEnergy A x xstar hmin k hk) ∧
    (∀ k, ∀ hk : 1 ≤ k, inertialW A x (k + 1) (by omega) - inertialW A x k hk ≤
      -(1 - α k^2) / (2 * s k) * ‖x k - x (k - 1)‖^2) ∧
    (∀ i j (hi : 1 ≤ i) (hij : i ≤ j), inertialW A x j (hi.trans hij) ≤ inertialW A x i hi) ∧
    (HasK1 t → ∀ k, ∀ hk : 1 ≤ k,
      inertialE A x (k + 1) (by omega) - t (k + 1) * gap k hk +
        t k / (2 * s k) * ‖x k - x (k - 1)‖^2 ≤ inertialE A x k hk) := by
  intro t s gap
  let m : ℝ := (sInf (Set.range Φ)).toReal
  let F (k : ℕ) (hk : 1 ≤ k) (u : H) := ((L k hk).envelope u).toReal
  have hmin_eq : sInf (Set.range Φ) = Φ xstar :=
    le_antisymm (sInf_le ⟨xstar, rfl⟩) (le_sInf (by rintro _ ⟨u, rfl⟩; exact hmin u))
  have hm_bot : Φ xstar ≠ ⊥ := A.proper.1 xstar
  obtain ⟨u, hu⟩ := A.proper.2
  have hm_top : Φ xstar ≠ ⊤ :=
    ((hmin u).trans_lt ((mem_dom_iff Φ u).mp hu)).ne
  have henv_eq (k : ℕ) (hk : 1 ≤ k) :
      (L k hk).envelope = moreauEnvelope Φ ⟨ripaLambda ρ μ k, A.lambda_pos k hk⟩ := by
    funext z
    rw [(L k hk).envelope_eq, moreauEnvelope_apply, one_div]
    rfl
  have hminF (k : ℕ) (hk : 1 ≤ k) : F k hk xstar = m := by
    obtain ⟨hi, ha, _⟩ := moreau_envelope_identities Φ (ripaLambda ρ μ k) (L k hk)
    have hx : xstar ∈ {v | Φ v = sInf (Set.range Φ)} := hmin_eq.symm
    rw [← ha] at hx
    have hx' : (L k hk).envelope xstar = sInf (Set.range (L k hk).envelope) := hx
    exact congrArg EReal.toReal (hx'.trans hi)
  have hbelow (k : ℕ) (hk : 1 ≤ k) (z : H) : Φ xstar ≤ (L k hk).envelope z := by
    rw [← hmin_eq, ← (moreau_envelope_identities Φ _ (L k hk)).1]
    exact sInf_le ⟨z, rfl⟩
  have htop (k : ℕ) (hk : 1 ≤ k) (z : H) : (L k hk).envelope z ≠ ⊤ := by
    rw [(L k hk).envelope_eq]
    refine ne_top_of_le_ne_top ?_ (sInf_le (Set.mem_range_self xstar))
    rw [← EReal.coe_toReal hm_top hm_bot, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hF (k : ℕ) (hk : 1 ≤ k) (z : H) : (L k hk).envelope z = (F k hk z : EReal) :=
    (EReal.coe_toReal (htop k hk z) (ne_bot_of_le_ne_bot hm_bot (hbelow k hk z))).symm
  have hinv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
      (2 * b)⁻¹ ≤ (2 * a)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left hab (by norm_num))
  have hs_inv (k : ℕ) (hk : 1 ≤ k) : (2 * s (k + 1))⁻¹ ≤ (2 * s k)⁻¹ :=
    hinv (A.s_pos k hk) (A.s_pos (k + 1) (by omega))
      (A.s_mono hk (show k + 1 ∈ Set.Ici 1 from hk.trans (Nat.le_succ k)) (Nat.le_succ k))
  have hmono (k : ℕ) (hk : 1 ≤ k) (z : H) : F (k + 1) (by omega) z ≤ F k hk z := by
    have hn : 1 ≤ k + 1 := by omega
    apply EReal.toReal_le_toReal _ (ne_bot_of_le_ne_bot hm_bot (hbelow (k + 1) hn z)) (htop k hk z)
    rw [(L (k + 1) hn).envelope_eq, (L k hk).envelope_eq]
    apply le_sInf
    rintro _ ⟨v, rfl⟩
    have hcoeff : (2 * ripaLambda ρ μ (k + 1))⁻¹ ≤ (2 * ripaLambda ρ μ k)⁻¹ :=
      hinv (A.lambda_pos k hk) (A.lambda_pos (k + 1) hn) (A.lambda_mono hk hn (Nat.le_succ k))
    exact (sInf_le (Set.mem_range_self v)).trans (add_le_add (le_refl (Φ v))
      (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖z - v‖))))
  have ht (k : ℕ) (hk : 1 ≤ k) := inertial_t_positive_index_local α
    (fun j hj => (A.alpha_mem j hj).1) A.k0 k hk
  have hp (k : ℕ) (hk : 1 ≤ k) : x (k + 1) = (MS k hk).prox (y k) :=
    (ripa_step_equivalences (M k hk) (ρ k) (L k hk) (MS k hk) _ _).1.mp (hgen.x_eq k hk)
  have hnorm (k : ℕ) (hk : 1 ≤ k) : ‖x k - y k‖ ^ 2 = α k ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
    rw [hgen.y_eq k hk]
    have hv : x k - (x k + α k • (x k - x (k - 1))) = -α k • (x k - x (k - 1)) := by module
    rw [hv, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  have hstep (k : ℕ) (hk : 1 ≤ k) :
      F (k + 1) (by omega) (x (k + 1)) + (2 * s (k + 1))⁻¹ * ‖x k - x (k + 1)‖ ^ 2 ≤
      F k hk (x k) + (2 * s k)⁻¹ * (α k ^ 2 * ‖x k - x (k - 1)‖ ^ 2) := by
    have h := (proximal_three_point _ _ (MS k hk) (A.s_pos k hk) (y k) (x k)).1
    rw [← hp k hk, hF k hk (x (k + 1)), hF k hk (x k)] at h
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [hnorm k hk] at h
    have hs := A.s_pos k hk
    have hnon : 0 ≤ (2 * s k)⁻¹ * ‖y k - x (k + 1)‖ ^ 2 := by positivity
    have hvel := mul_le_mul_of_nonneg_right (hs_inv k hk) (sq_nonneg ‖x k - x (k + 1)‖)
    linarith only [h, hnon, hvel, hmono k hk (x (k + 1))]
  have gap_eq (k : ℕ) (hk : 1 ≤ k) :
      (moreauEnvelope Φ ⟨ripaLambda ρ μ k, A.lambda_pos k hk⟩ (x k)).toReal = F k hk (x k) := by
    rw [← henv_eq k hk]
  have hEnergy (k : ℕ) (hk : 1 ≤ k) : inertialEnergy A x xstar hmin k hk =
      t k ^ 2 * (F k hk (x k) - m) +
        (2 * s k)⁻¹ * ‖xstar - x (k - 1) + t k • (x (k - 1) - x k)‖ ^ 2 := by
    change t k ^ 2 * (_ - m) + _ = _
    rw [gap_eq k hk]
  have hE (k : ℕ) (hk : 1 ≤ k) : inertialE A x k hk =
      t k ^ 2 * (F k hk (x k) - m) + t k ^ 2 / (2 * s k) * ‖x (k - 1) - x k‖ ^ 2 := by
    change t k ^ 2 * (_ - m) + _ = _
    rw [gap_eq k hk]
  have hW (k : ℕ) (hk : 1 ≤ k) : inertialW A x k hk =
      F k hk (x k) - m + (2 * s k)⁻¹ * ‖x (k - 1) - x k‖ ^ 2 := by
    change _ - m + _ = _
    rw [gap_eq k hk]
  have hWdesc (k : ℕ) (hk : 1 ≤ k) :
      inertialW A x (k + 1) (by omega) - inertialW A x k hk ≤
        -(1 - α k^2) / (2 * s k) * ‖x k - x (k - 1)‖^2 := by
    rw [hW k hk, hW (k + 1) (by omega), Nat.add_sub_cancel, norm_sub_rev (x (k - 1)) (x k)]
    simp only [div_eq_mul_inv]
    linarith only [hstep k hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hn : 1 ≤ k + 1 := by omega
    have h := (proximal_three_point _ _ (MS k hk) (A.s_pos k hk) (y k) (x k)).2.2
      (x k) xstar (t (k + 1)) (ht (k + 1) hn).1
    rw [← hp k hk, hF k hk (x (k + 1)), hF k hk (x k), hF k hk xstar, hminF k hk] at h
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    have hv : xstar - x k + t (k + 1) • (x k - y k) =
        xstar - x (k - 1) + t k • (x (k - 1) - x k) := by
      rw [hgen.y_eq k hk]
      have hc : t (k + 1) * α k = t k - 1 := by linarith only [(ht k hk).2]
      simp only [smul_sub, smul_add, smul_smul]
      rw [hc]
      module
    rw [hv] at h
    have hvel := mul_le_mul_of_nonneg_right (hs_inv k hk)
      (sq_nonneg ‖xstar - x k + t (k + 1) • (x k - x (k + 1))‖)
    have hweight := mul_le_mul_of_nonneg_left (hmono k hk (x (k + 1))) (sq_nonneg (t (k + 1)))
    rw [hEnergy k hk, hEnergy (k + 1) hn, Nat.add_sub_cancel]
    unfold inertialDelta
    simp only [div_eq_mul_inv, norm_sub_rev (x (k + 1)) (y k)]
    change _ + _ * (F k hk (x k) - m) + _ ≤ _
    linarith only [h, hvel, hweight]
  · exact hWdesc
  · intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ k hik ih =>
      have hk : 1 ≤ k := hi.trans hik
      have hb := A.alpha_mem k hk
      have hs : 0 < s k := A.s_pos k hk
      have hnegative : -(1 - α k^2) / (2 * s k) * ‖x k - x (k - 1)‖^2 ≤ 0 := by
        have hsq := mul_le_mul hb.2 hb.2 hb.1 zero_le_one
        apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hsq]) (by positivity)
      exact (sub_nonpos.mp ((hWdesc k hk).trans hnegative)).trans ih
  · intro hK1 k hk
    have hn : 1 ≤ k + 1 := by omega
    have hgap : 0 ≤ F k hk (x k) - m := by
      rw [sub_nonneg, show m = (Φ xstar).toReal from congrArg EReal.toReal hmin_eq]
      exact EReal.toReal_le_toReal (hbelow k hk (x k)) hm_bot (htop k hk (x k))
    have hcoef : (t k - 1) ^ 2 ≤ t k ^ 2 - t k := by linarith only [(ht k hk).1]
    have hαsq : α k ^ 2 * t (k + 1) ^ 2 = (t k - 1) ^ 2 := by
      have hrec : α k * t (k + 1) = t k - 1 := by linarith only [(ht k hk).2]
      rw [← mul_pow, hrec]
    rw [← hαsq] at hcoef
    have hscaled := mul_le_mul_of_nonneg_left (hstep k hk) (sq_nonneg (t (k + 1)))
    have hKgap := mul_le_mul_of_nonneg_right
      (show t (k + 1) ^ 2 ≤ t k ^ 2 + t (k + 1) by linarith only [hK1 k hk]) hgap
    have hs := A.s_pos k hk
    have hvelcoef := mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ (2 * s k)⁻¹ * ‖x k - x (k - 1)‖ ^ 2 by positivity)
    rw [hE k hk, hE (k + 1) hn, Nat.add_sub_cancel, norm_sub_rev (x (k - 1)) (x k)]
    simp only [div_eq_mul_inv]
    change _ - _ * (F k hk (x k) - m) + _ ≤ _
    linarith only [hscaled, hKgap, hvelcoef]
