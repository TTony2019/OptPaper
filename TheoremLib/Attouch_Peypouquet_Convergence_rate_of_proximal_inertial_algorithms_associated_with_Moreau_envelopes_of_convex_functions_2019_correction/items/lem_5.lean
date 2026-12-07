import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.algo_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_3

import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_1

open ERealFunction

/-- The one-step distance identity and upper bound of Lemma 1.5. -/
theorem ripa_distance_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal) (xstar : H)
    (A : StandingAssumptions H Φ α ρ μ)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k))
    (L : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k (hk : 1 ≤ k), ExtendedMoreauData H (L k hk).envelope (ripaS ρ μ k))
    (h : RIPA x y α ρ μ Φ M) :
    ∀ k (hk : 1 ≤ k), let h := fun j => ‖x j - xstar‖^2 / 2
      let p := (MS k hk).prox (y k)
      (h (k+1) - h k - α k * (h k - h (k-1)) =
        (α k^2 + α k) / 2 * ‖x k - x (k-1)‖^2 +
        inner ℝ (p - y k) (y k - xstar) + ‖p - y k‖^2 / 2) ∧
      ((∀ v, Φ xstar ≤ Φ v) →
        h (k+1) - h k - α k * (h k - h (k-1)) ≤
          (α k^2 + α k) / 2 * ‖x k - x (k-1)‖^2 -
            ripaS ρ μ k *
              (((L k hk).envelope (x (k + 1))).toReal - (sInf (Set.range Φ)).toReal)) := by
  intro k hk
  dsimp
  let p := (MS k hk).prox (y k)
  have hp : x (k + 1) = p :=
    (ripa_step_equivalences (M k hk) (ρ k) (L k hk) (MS k hk) _ _).1.mp (h.x_eq k hk)
  have hpolar : 2 * inner ℝ (x k - xstar) (x k - x (k - 1)) =
      ‖x k - xstar‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2 - ‖x (k - 1) - xstar‖ ^ 2 := by
    have hsub := norm_sub_sq_real (x k - xstar) (x k - x (k - 1))
    have hvec : (x k - xstar) - (x k - x (k - 1)) = x (k - 1) - xstar := by module
    rw [hvec] at hsub
    linarith
  have hanchor : ‖y k - xstar‖ ^ 2 / 2 =
      ‖x k - xstar‖ ^ 2 / 2 + α k *
        (‖x k - xstar‖ ^ 2 / 2 - ‖x (k - 1) - xstar‖ ^ 2 / 2) +
        (α k ^ 2 + α k) / 2 * ‖x k - x (k - 1)‖ ^ 2 := by
    rw [h.y_eq k hk]
    have hvec : x k + α k • (x k - x (k - 1)) - xstar =
        (x k - xstar) + α k • (x k - x (k - 1)) := by module
    rw [hvec, norm_add_sq_real, real_inner_smul_right]
    simp only [norm_smul, Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
    have hinter : inner ℝ (x k - xstar) (x k - x (k - 1)) =
        (‖x k - xstar‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2 -
          ‖x (k - 1) - xstar‖ ^ 2) / 2 := by
      linarith [hpolar]
    rw [hinter]
    ring
  have hdiff : ‖p - xstar‖ ^ 2 / 2 - ‖y k - xstar‖ ^ 2 / 2 =
      inner ℝ (p - y k) (y k - xstar) +
        ‖p - y k‖ ^ 2 / 2 := by
    have hvec : p - xstar =
        (p - y k) + (y k - xstar) := by module
    rw [hvec, norm_add_sq_real]
    ring
  constructor
  · rw [hp]
    nlinarith [hanchor, hdiff]
  · intro hmin
    let V := (L k hk).envelope
    have hΦmin : sInf (Set.range Φ) = Φ xstar :=
      le_antisymm (sInf_le ⟨xstar, rfl⟩) (le_sInf (by rintro _ ⟨v, rfl⟩; exact hmin v))
    obtain ⟨v, hv⟩ := A.proper.2
    have hminTop : Φ xstar ≠ ⊤ :=
      ne_of_lt ((hmin v).trans_lt ((mem_dom_iff Φ v).mp hv))
    have hmoreau := moreau_envelope_identities Φ (ripaLambda ρ μ k) (L k hk)
    have henvMin : V xstar = Φ xstar := by
      have harg : xstar ∈ {z | Φ z = sInf (Set.range Φ)} := hΦmin.symm
      rw [← hmoreau.2.1] at harg
      exact (show V xstar = sInf (Set.range V) from harg).trans (hmoreau.1.trans hΦmin)
    change _ ≤ _ - ripaS ρ μ k * ((V (x (k + 1))).toReal - _)
    have hs : 0 < ripaS ρ μ k := A.s_pos k hk
    have hvi := (proximal_three_point V (ripaS ρ μ k) (MS k hk) hs (y k) xstar).2.1
    change V p + _ + _ ≤ V xstar at hvi
    rw [henvMin, add_assoc, ← EReal.coe_add] at hvi
    have hVbot : V p ≠ ⊥ := (MS k hk).proper.1 p
    have hVtop : V p ≠ ⊤ := by
      intro htop
      rw [htop] at hvi
      simp only [EReal.top_add_coe] at hvi
      exact hminTop (top_le_iff.mp hvi)
    have hreal := EReal.toReal_le_toReal hvi
      (EReal.add_ne_bot_iff.mpr ⟨hVbot, EReal.coe_ne_bot _⟩) hminTop
    rw [EReal.toReal_add hVtop hVbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe] at hreal
    have hnorm : ‖y k - p‖ ^ 2 = ‖p - y k‖ ^ 2 := by rw [norm_sub_rev]
    have hinter : inner ℝ (y k - p) (xstar - y k) = inner ℝ (p - y k) (y k - xstar) := by
      rw [show y k - p = -(p - y k) by module, show xstar - y k = -(y k - xstar) by module,
        inner_neg_left, inner_neg_right, neg_neg]
    rw [hnorm, hinter] at hreal
    have hscaled := mul_le_mul_of_nonneg_left hreal hs.le
    simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hscaled
    have hblock : inner ℝ (p - y k) (y k - xstar) + ‖p - y k‖ ^ 2 / 2 ≤
        -ripaS ρ μ k * ((V p).toReal - (Φ xstar).toReal) := by
      nlinarith [sq_nonneg ‖p - y k‖]
    rw [hp, hΦmin]
    nlinarith [hanchor, hdiff, hblock]
