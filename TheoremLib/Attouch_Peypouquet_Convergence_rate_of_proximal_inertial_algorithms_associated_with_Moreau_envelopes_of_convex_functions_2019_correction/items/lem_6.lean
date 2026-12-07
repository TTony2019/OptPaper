import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.algo_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_9
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_3
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1

/-- Expansion of a squared norm after a real scalar perturbation. -/
private theorem norm_sub_smul_sq_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) (r : ℝ) :
    ‖u - r • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * r * inner ℝ u v + r ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs]
  rw [mul_pow, sq_abs]
  ring

/-- The scaled squared norm used in the final Gronwall estimate. -/
private theorem scaled_norm_sq_eq_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : ℝ) (hs : 0 < s) (v : H) :
    s⁻¹ * ‖v‖ ^ 2 = ((Real.sqrt s)⁻¹ * ‖v‖) ^ 2 := by
  have hs0 : Real.sqrt s ≠ 0 := Real.sqrt_ne_zero'.mpr hs
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  field_simp [hs0]
  nlinarith [hsq]

/-- The inertial change of variables used to identify the perturbed cross term. -/
private theorem perturbed_ripa_inertial_identity_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (t : ℕ → ℝ) (k : ℕ)
    (hy : y k = x k + ((t k - 1) / t (k + 1)) • (x k - x (k - 1)))
    (ht : 0 < t (k + 1)) :
    x k + (t k - 1) • (x k - x (k - 1)) +
        t (k + 1) • (x (k + 1) - y k) =
      x (k + 1) + (t (k + 1) - 1) • (x (k + 1) - x k) := by
  rw [hy]
  have hne : t (k + 1) ≠ 0 := ne_of_gt ht
  have hsmul (v : H) : t (k + 1) • (((t k - 1) / t (k + 1)) • v) =
      (t k - 1) • v := by
    rw [smul_smul]
    congr 1
    field_simp
  simp only [smul_sub, smul_add, hsmul]
  module

/-- The energy argument with real envelope values on positive indices. -/
private theorem perturbed_ripa_energy_core {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y g : ℕ → H) (t s : ℕ → ℝ)
    (G : ℕ → H → EReal) (F : ℕ → H → ℝ) (m : ℝ) (xstar : H)
    (hG : ∀ k, 1 ≤ k → ∀ u, G k u = (F k u : EReal))
    (MS : ∀ k, 1 ≤ k → ExtendedMoreauData H (G k) (s k))
    (hy : ∀ k, 1 ≤ k → y k = x k + ((t k - 1) / t (k + 1)) • (x k - x (k - 1)))
    (hprox : ∀ k, ∀ hk : 1 ≤ k, x (k + 1) = (MS k hk).prox (y k + s k • g k))
    (hspos : ∀ k, 1 ≤ k → 0 < s k) (hsmono : MonotoneOn s (Set.Ici 1))
    (ht_one : ∀ k, 1 ≤ k → 1 ≤ t k)
    (henv_min : ∀ k, 1 ≤ k → F k xstar = m)
    (henv_lower : ∀ k, 1 ≤ k → ∀ u, m ≤ F k u)
    (henv_mono : ∀ k, 1 ≤ k → ∀ u, F (k + 1) u ≤ F k u) :
    let z (k : ℕ) := x k + (t k - 1) • (x k - x (k - 1))
    let energy (k : ℕ) := t k ^ 2 * (F k (x k) - m) + (2 * s k)⁻¹ * ‖z k - xstar‖ ^ 2
    let E (k : ℕ) := t k ^ 2 * (F k (x k) - m) +
      t k ^ 2 / (2 * s k) * ‖x (k - 1) - x k‖ ^ 2
    (∀ k, 1 ≤ k → energy (k + 1) + inertialDelta t k * (F k (x k) - m) +
      t (k + 1) ^ 2 / (2 * s k) * ‖x (k + 1) - y k‖ ^ 2 ≤
      energy k + inner ℝ (z (k + 1) - xstar) (t (k + 1) • g k)) ∧
    (∀ k, 1 ≤ k → t (k + 1) ^ 2 - t k ^ 2 ≤ t (k + 1) →
      E (k + 1) - t (k + 1) * (F k (x k) - m) +
        t k / (2 * s k) * ‖x k - x (k - 1)‖ ^ 2 ≤
        E k + inner ℝ (x (k + 1) - x k) (t (k + 1) ^ 2 • g k)) ∧
    (HasK1 t → Summable (fun k => Real.sqrt (s (k + 1)) * t (k + 1) * ‖g k‖) →
      BddAbove (Set.range (fun k : ℕ => (Real.sqrt (s k))⁻¹ * ‖z k - xstar‖))) := by
  intro z energy E
  have hinv (k : ℕ) (hk : 1 ≤ k) : (2 * s (k + 1))⁻¹ ≤ (2 * s k)⁻¹ := by
    have hs := hspos k hk
    have hsnext := hspos (k + 1) (by omega)
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact mul_le_mul_of_nonneg_left (hsmono hk (by omega : 1 ≤ k + 1) (Nat.le_succ k)) (by norm_num)
  have hweight (k : ℕ) (hk : 1 ≤ k) :
      t (k + 1) ^ 2 * (F (k + 1) (x (k + 1)) - m) ≤
        t (k + 1) ^ 2 * (F k (x (k + 1)) - m) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (henv_mono k hk _) m) (sq_nonneg _)
  have hfirst : ∀ k, 1 ≤ k → energy (k + 1) + inertialDelta t k * (F k (x k) - m) +
      t (k + 1) ^ 2 / (2 * s k) * ‖x (k + 1) - y k‖ ^ 2 ≤
      energy k + inner ℝ (z (k + 1) - xstar) (t (k + 1) • g k) := by
    intro k hk
    let sk : ℝ := s k
    let q : H := y k + sk • g k
    let p : H := x (k + 1)
    let τ : ℝ := t (k + 1)
    have hs : 0 < sk := by simpa [sk] using hspos k hk
    have hτ : 0 < τ := by
      exact lt_of_lt_of_le zero_lt_one (by simpa [τ] using ht_one (k + 1) (by omega))
    have hp : p = (MS k hk).prox q := by
      simpa [p, q, sk] using hprox k hk
    have hshift : τ • (y k - x k) = (t k - 1) • (x k - x (k - 1)) := by
      rw [hy k hk]
      have hne : τ ≠ 0 := ne_of_gt hτ
      dsimp [τ] at hne ⊢
      rw [smul_sub, smul_add, smul_smul]
      field_simp
      module
    have hinert := perturbed_ripa_inertial_identity_local x y t k (hy k hk) hτ
    have h3 := (proximal_three_point (G k) sk (MS k hk) hs q (x k)).2.2
      (x k) xstar τ (ht_one (k + 1) (by omega))
    rw [← hp, hG k hk p, hG k hk (x k), hG k hk xstar, henv_min k hk] at h3
    simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
    have hq : q - p = -(p - y k - sk • g k) := by
      dsimp [q]
      module
    have hright : xstar - x k + τ • (x k - q) =
        xstar - (x k + (t k - 1) • (x k - x (k - 1))) - τ • (sk • g k) := by
      dsimp [q]
      rw [← hshift]
      module
    rw [hq, norm_neg, hright] at h3
    have hleftsq : ‖p - y k - sk • g k‖ ^ 2 =
        ‖p - y k‖ ^ 2 - 2 * sk * inner ℝ (p - y k) (g k) + sk ^ 2 * ‖g k‖ ^ 2 := by
      simpa [sub_eq_add_neg] using norm_sub_smul_sq_local (p - y k) (g k) sk
    have hrightsq : ‖xstar - (x k + (t k - 1) • (x k - x (k - 1))) - τ • (sk • g k)‖ ^ 2 =
        ‖xstar - (x k + (t k - 1) • (x k - x (k - 1)))‖ ^ 2 -
          2 * (τ * sk) * inner ℝ (xstar - (x k + (t k - 1) • (x k - x (k - 1)))) (g k) +
          (τ * sk) ^ 2 * ‖g k‖ ^ 2 := by
      rw [show τ • (sk • g k) = (τ * sk) • g k by rw [smul_smul]]
      simpa [sub_eq_add_neg] using
        norm_sub_smul_sq_local (xstar - (x k + (t k - 1) • (x k - x (k - 1)))) (g k) (τ * sk)
    rw [hleftsq, hrightsq] at h3
    have hvec : z (k + 1) - xstar = τ • (p - y k) - (xstar - z k) := by
      change z k + τ • (p - y k) = z (k + 1) at hinert
      rw [← hinert]
      module
    have hcross : inner ℝ (z (k + 1) - xstar) (τ • g k) =
        τ ^ 2 * inner ℝ (p - y k) (g k) - τ * inner ℝ (xstar - z k) (g k) := by
      rw [hvec, real_inner_smul_right, inner_sub_left, real_inner_smul_left]
      ring
    have hnorm : xstar - x k + τ • (x k - p) = -(z (k + 1) - xstar) := by
      simp only [z, Nat.add_sub_cancel, p, τ]
      module
    rw [hnorm, norm_neg] at h3
    have hcancel : (2 * sk)⁻¹ * (2 * sk) = 1 :=
      inv_mul_cancel₀ (by positivity)
    have hnormalize :
        τ ^ 2 * (2 * sk)⁻¹ *
            (‖p - y k‖ ^ 2 - 2 * sk * inner ℝ (p - y k) (g k) + sk ^ 2 * ‖g k‖ ^ 2) -
          (2 * sk)⁻¹ *
            (‖xstar - z k‖ ^ 2 - 2 * (τ * sk) * inner ℝ (xstar - z k) (g k) +
              (τ * sk) ^ 2 * ‖g k‖ ^ 2) =
        τ ^ 2 / (2 * sk) * ‖p - y k‖ ^ 2 - (2 * sk)⁻¹ * ‖xstar - z k‖ ^ 2 -
          inner ℝ (z (k + 1) - xstar) (τ • g k) := by
      rw [hcross, div_eq_mul_inv]
      linear_combination
        (τ * inner ℝ (xstar - z k) (g k) - τ ^ 2 * inner ℝ (p - y k) (g k)) * hcancel
    have hcompare := mul_le_mul_of_nonneg_right (hinv k hk) (sq_nonneg ‖z (k + 1) - xstar‖)
    have hnormk : ‖xstar - z k‖ = ‖z k - xstar‖ := norm_sub_rev _ _
    have h3gap : τ ^ 2 * (F k p - m) + (2 * sk)⁻¹ * ‖z (k + 1) - xstar‖ ^ 2 +
        τ ^ 2 * (2 * sk)⁻¹ *
          (‖p - y k‖ ^ 2 - 2 * sk * inner ℝ (p - y k) (g k) + sk ^ 2 * ‖g k‖ ^ 2) ≤
        (τ ^ 2 - τ) * (F k (x k) - m) +
          (2 * sk)⁻¹ * (‖xstar - z k‖ ^ 2 - 2 * (τ * sk) * inner ℝ (xstar - z k) (g k) +
            (τ * sk) ^ 2 * ‖g k‖ ^ 2) := by
      linarith only [h3]
    rw [hnormk] at h3gap hnormalize
    change τ ^ 2 * (F (k + 1) p - m) +
          (2 * s (k + 1))⁻¹ * ‖z (k + 1) - xstar‖ ^ 2 +
        (t k ^ 2 - τ ^ 2 + τ) * (F k (x k) - m) +
        τ ^ 2 / (2 * sk) * ‖p - y k‖ ^ 2 ≤
      t k ^ 2 * (F k (x k) - m) + (2 * sk)⁻¹ * ‖z k - xstar‖ ^ 2 +
        inner ℝ (z (k + 1) - xstar) (τ • g k)
    have hw : τ ^ 2 * (F (k + 1) p - m) ≤ τ ^ 2 * (F k p - m) :=
      hweight k hk
    change (2 * s (k + 1))⁻¹ * ‖z (k + 1) - xstar‖ ^ 2 ≤
      (2 * sk)⁻¹ * ‖z (k + 1) - xstar‖ ^ 2 at hcompare
    linarith only [h3gap, hnormalize, hw, hcompare]
  refine ⟨hfirst, ?_, ?_⟩
  · intro k hk hK1k
    let sk : ℝ := s k
    let q : H := y k + sk • g k
    let p : H := x (k + 1)
    let τ : ℝ := t (k + 1)
    have hs : 0 < sk := hspos k hk
    have hτ : 0 < τ := lt_of_lt_of_le zero_lt_one (ht_one (k + 1) (by omega))
    have hp : p = (MS k hk).prox q := hprox k hk
    have hprox := (proximal_three_point (G k) sk (MS k hk) hs q (x k)).1
    rw [← hp, hG k hk p, hG k hk (x k)] at hprox
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hprox
    have hq : q - p = -(p - y k - sk • g k) := by dsimp [q]; module
    have hxq : x k - q = x k - y k - sk • g k := by dsimp [q]; module
    rw [hq, norm_neg, hxq, norm_sub_smul_sq_local, norm_sub_smul_sq_local] at hprox
    have hcross : inner ℝ (p - x k) (g k) =
        inner ℝ (p - y k) (g k) - inner ℝ (x k - y k) (g k) := by
      rw [← inner_sub_left]
      congr 1
      module
    have hcancel : (2 * sk)⁻¹ * (2 * sk) = 1 :=
      inv_mul_cancel₀ (by positivity)
    have hperturbed :
        F k p + (2 * sk)⁻¹ * ‖x k - p‖ ^ 2 +
          (2 * sk)⁻¹ * ‖p - y k‖ ^ 2 ≤
        F k (x k) + (2 * sk)⁻¹ * ‖x k - y k‖ ^ 2 +
          inner ℝ (p - x k) (g k) := by
      rw [hcross]
      linear_combination hprox +
        (inner ℝ (p - y k) (g k) - inner ℝ (x k - y k) (g k)) * hcancel
    have hkinetic :
        τ ^ 2 * (2 * sk)⁻¹ * ‖x k - y k‖ ^ 2 =
          (t k - 1) ^ 2 * (2 * sk)⁻¹ * ‖x k - x (k - 1)‖ ^ 2 := by
      have hxy : x k - y k = -(((t k - 1) / τ) • (x k - x (k - 1))) := by
        rw [hy k hk]
        module
      rw [hxy, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
    have hcoeff : (t k - 1) ^ 2 ≤ t k ^ 2 - t k := by linarith only [ht_one k hk]
    have hscale := mul_le_mul_of_nonneg_left hperturbed (sq_nonneg τ)
    have hdrop : 0 ≤ τ ^ 2 * ((2 * sk)⁻¹ * ‖p - y k‖ ^ 2) := by positivity
    have hstep :
        τ ^ 2 * (F k p - m) + τ ^ 2 * (2 * sk)⁻¹ * ‖x k - p‖ ^ 2 ≤
        τ ^ 2 * (F k (x k) - m) +
          (t k - 1) ^ 2 * (2 * sk)⁻¹ * ‖x k - x (k - 1)‖ ^ 2 +
          τ ^ 2 * inner ℝ (p - x k) (g k) := by
      linarith only [hscale, hkinetic, hdrop]
    have hτweight : τ ^ 2 - τ ≤ t k ^ 2 := by
      change τ ^ 2 - t k ^ 2 ≤ τ at hK1k
      linarith only [hK1k]
    have hfun := mul_le_mul_of_nonneg_right hτweight (sub_nonneg.mpr (henv_lower k hk (x k)))
    have hvel := mul_le_mul_of_nonneg_right hcoeff
      (show 0 ≤ (2 * sk)⁻¹ * ‖x k - x (k - 1)‖ ^ 2 by positivity)
    have hw : τ ^ 2 * (F (k + 1) p - m) ≤ τ ^ 2 * (F k p - m) :=
      hweight k hk
    have hsnext : (2 * s (k + 1))⁻¹ ≤ (2 * sk)⁻¹ := hinv k hk
    have hvelnext := mul_le_mul_of_nonneg_right hsnext
      (show 0 ≤ τ ^ 2 * ‖x k - p‖ ^ 2 by positivity)
    simp only [E, Nat.add_sub_cancel, real_inner_smul_right, div_eq_mul_inv]
    rw [norm_sub_rev (x (k - 1)) (x k)]
    change τ ^ 2 * (F (k + 1) p - m) +
          τ ^ 2 * (2 * s (k + 1))⁻¹ * ‖x k - p‖ ^ 2 -
        τ * (F k (x k) - m) + t k * (2 * sk)⁻¹ * ‖x k - x (k - 1)‖ ^ 2 ≤
      t k ^ 2 * (F k (x k) - m) + t k ^ 2 * (2 * sk)⁻¹ * ‖x k - x (k - 1)‖ ^ 2 +
        τ ^ 2 * inner ℝ (p - x k) (g k)
    linarith only [hstep, hfun, hvel, hw, hvelnext]
  · intro hK1 hg
    let a (k : ℕ) := (Real.sqrt (s k))⁻¹ * ‖z k - xstar‖
    let β (j : ℕ) := 2 * (Real.sqrt (s j) * t j * ‖g (j - 1)‖)
    have ha (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
    have hβ (j : ℕ) (hj : 1 ≤ j) : 0 ≤ β j := by
      dsimp [β]
      have := ht_one j hj
      positivity
    have hsummable : Summable (fun j => β (j + 1)) := by
      simpa only [β, Nat.add_sub_cancel] using hg.mul_left 2
    have ha_sq (k : ℕ) (hk : 1 ≤ k) : a k ^ 2 = (s k)⁻¹ * ‖z k - xstar‖ ^ 2 :=
      (scaled_norm_sq_eq_local _ (hspos k hk) _).symm
    have henergy_lower (k : ℕ) (hk : 1 ≤ k) : a k ^ 2 ≤ 2 * energy k := by
      change a k ^ 2 ≤ 2 * (t k ^ 2 * (F k (x k) - m) + (2 * s k)⁻¹ * ‖z k - xstar‖ ^ 2)
      rw [ha_sq k hk]
      have hcoef : 2 * (2 * s k)⁻¹ = (s k)⁻¹ := by
        field_simp [(hspos k hk).ne']
      have hfun := mul_nonneg (sq_nonneg (t k)) (sub_nonneg.mpr (henv_lower k hk (x k)))
      change 0 ≤ t k ^ 2 * (F k (x k) - m) at hfun
      linarith only [hfun, congrArg (· * ‖z k - xstar‖ ^ 2) hcoef]
    have hpert (k : ℕ) (hk : 1 ≤ k) :
        2 * inner ℝ (z (k + 1) - xstar) (t (k + 1) • g k) ≤ β (k + 1) * a (k + 1) := by
      have hroot : 0 < Real.sqrt (s (k + 1)) := Real.sqrt_pos.2 (hspos (k + 1) (by omega))
      have ht : 0 ≤ t (k + 1) := zero_le_one.trans (ht_one (k + 1) (by omega))
      have hcs := real_inner_le_norm (z (k + 1) - xstar) (t (k + 1) • g k)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hcs
      have hfactor : β (k + 1) * a (k + 1) =
          2 * (‖z (k + 1) - xstar‖ * (t (k + 1) * ‖g k‖)) := by
        simp only [β, a, Nat.add_sub_cancel]
        field_simp [hroot.ne']
      rw [hfactor]
      linarith only [hcs]
    have hstep (k : ℕ) (hk : 1 ≤ k) :
        2 * energy (k + 1) ≤ 2 * energy k + β (k + 1) * a (k + 1) := by
      have hδ : 0 ≤ inertialDelta t k := by unfold inertialDelta; linarith only [hK1 k hk]
      have hfun : 0 ≤ inertialDelta t k * (F k (x k) - m) :=
        mul_nonneg hδ (sub_nonneg.mpr (henv_lower k hk (x k)))
      have hvel : 0 ≤ t (k + 1) ^ 2 / (2 * s k) * ‖x (k + 1) - y k‖ ^ 2 := by
        have := hspos k hk
        positivity
      linarith only [hfirst k hk, hpert k hk, hfun, hvel]
    let B := max (a 0 ^ 2) (2 * energy 1)
    have hsum (k : ℕ) (hk : 1 ≤ k) : 2 * energy k ≤ B + ∑ j ∈ Finset.Icc 1 k, β j * a j := by
      induction k with
      | zero => omega
      | succ k ih =>
        have hinterval : insert (k + 1) (Finset.Icc 1 k) = Finset.Icc 1 (k + 1) :=
          Finset.insert_Icc_right_eq_Icc_succ (Nat.succ_pos k)
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [← hinterval, Finset.sum_insert hnotmem]
        by_cases hk : k = 0
        · subst k
          have hbase : 2 * energy 1 ≤ B := le_max_right _ _
          have hterm : 0 ≤ β 1 * a 1 := mul_nonneg (hβ 1 le_rfl) (ha 1)
          simpa only [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty,
            add_zero] using hbase.trans (le_add_of_nonneg_right hterm)
        · have hk' := Nat.pos_of_ne_zero hk
          linarith only [ih hk', hstep k hk']
    have hinit : 0 ≤ B := (sq_nonneg _).trans (le_max_left _ _)
    let c := Real.sqrt B
    have hrec (k : ℕ) : a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, β j * a j := by
      rw [show c ^ 2 = B from Real.sq_sqrt hinit]
      by_cases hk : k = 0
      · subst k
        simpa only [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty,
          add_zero] using (le_max_left (a 0 ^ 2) (2 * energy 1))
      · exact (henergy_lower k (Nat.pos_of_ne_zero hk)).trans (hsum k (Nat.pos_of_ne_zero hk))
    have hbound := quadratic_sequence_bound_positive a β c ha hβ (Real.sqrt_nonneg _) hsummable hrec
    exact ⟨c + ∑' j : ℕ, β (j + 1), by rintro _ ⟨k, rfl⟩; exact hbound k⟩

/-- The extended-real envelope has the same minimum as the objective and is finite everywhere. -/
private theorem extended_envelope_bounds_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Φ : H → EReal} {ell : ℝ} (D : ExtendedMoreauData H Φ ell)
    {xstar : H} (hmin : ∀ u, Φ xstar ≤ Φ u) (htop : Φ xstar ≠ ⊤) (u : H) :
    Φ xstar ≤ D.envelope u ∧ D.envelope u ≠ ⊤ ∧ D.envelope u ≠ ⊥ := by
  have hlo : Φ xstar ≤ D.envelope u := by
    rw [D.envelope_eq]
    apply le_sInf
    rintro _ ⟨v, rfl⟩
    have hpen : (0 : EReal) ≤ (↑((2 * ell)⁻¹ * ‖u - v‖ ^ 2) : EReal) := by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      have := D.parameter_pos
      positivity
    simpa only [add_zero] using add_le_add (hmin v) hpen
  have hub : D.envelope u ≤ Φ xstar + (↑((2 * ell)⁻¹ * ‖u - xstar‖ ^ 2) : EReal) := by
    rw [D.envelope_eq]
    exact sInf_le ⟨xstar, rfl⟩
  have hbot := D.proper.1 xstar
  have hfinite : Φ xstar + (↑((2 * ell)⁻¹ * ‖u - xstar‖ ^ 2) : EReal) ≠ ⊤ := by
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  exact ⟨hlo, ne_top_of_le_ne_top hfinite hub, ne_bot_of_le_ne_bot hbot hlo⟩

/-- The Lyapunov estimates for the proximal iteration (1.46), with a proper extended-real objective. -/
theorem perturbed_ripa_energy_inequalities_extended {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y g : ℕ → H) (α ρ μ : ℕ → ℝ)
    (Φ : H → EReal) (xstar : H) (hA : StandingAssumptions H Φ α ρ μ)
    (hmin : ∀ u, Φ xstar ≤ Φ u)
    (L : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k (hk : 1 ≤ k), ExtendedMoreauData H (L k hk).envelope (ripaS ρ μ k))
    (hy : ∀ k : ℕ, 1 ≤ k → y k = x k +
      ((inertialT α k - 1) / inertialT α (k + 1)) • (x k - x (k - 1)))
    (hprox : ∀ k : ℕ, ∀ hk : 1 ≤ k,
      x (k + 1) = (MS k hk).prox (y k + ripaS ρ μ k • g k)) :
    let t := inertialT α
    let s := ripaS ρ μ
    let F (k : ℕ) (hk : 1 ≤ k) (u : H) := ((L k hk).envelope u).toReal
    let m := (Φ xstar).toReal
    let z (k : ℕ) := x k + (t k - 1) • (x k - x (k - 1))
    let energy (k : ℕ) (hk : 1 ≤ k) :=
      t k ^ 2 * (F k hk (x k) - m) + (2 * s k)⁻¹ * ‖z k - xstar‖ ^ 2
    let E (k : ℕ) (hk : 1 ≤ k) :=
      t k ^ 2 * (F k hk (x k) - m) + t k ^ 2 / (2 * s k) * ‖x (k - 1) - x k‖ ^ 2
    (∀ k, ∀ hk : 1 ≤ k, energy (k + 1) (by omega) +
      inertialDelta t k * (F k hk (x k) - m) +
      t (k + 1) ^ 2 / (2 * s k) * ‖x (k + 1) - y k‖ ^ 2 ≤
      energy k hk + inner ℝ (z (k + 1) - xstar) (t (k + 1) • g k)) ∧
    (HasK1 t → ∀ k, ∀ hk : 1 ≤ k,
      E (k + 1) (by omega) - t (k + 1) * (F k hk (x k) - m) +
        t k / (2 * s k) * ‖x k - x (k - 1)‖ ^ 2 ≤
        E k hk + inner ℝ (x (k + 1) - x k) (t (k + 1) ^ 2 • g k)) ∧
    (HasK1 t → Summable (fun k => Real.sqrt (s (k + 1)) * t (k + 1) * ‖g k‖) →
      BddAbove (Set.range (fun k : ℕ => (Real.sqrt (s k))⁻¹ * ‖z k - xstar‖))) := by
  intro t s F m z energy E
  let G (k : ℕ) (u : H) : EReal := if hk : 1 ≤ k then (L k hk).envelope u else 0
  have hG' (k : ℕ) (hk : 1 ≤ k) : G k = (L k hk).envelope := by
    simp [G, hk]
  obtain ⟨u, hu⟩ := hA.proper.2
  have htop : Φ xstar ≠ ⊤ :=
    ((hmin u).trans_lt ((ERealFunction.mem_dom_iff Φ u).mp hu)).ne
  have hbounds (k : ℕ) (hk : 1 ≤ k) (v : H) :=
    extended_envelope_bounds_local (L k hk) hmin htop v
  have hG (k : ℕ) (hk : 1 ≤ k) (v : H) :
      G k v = (↑((G k v).toReal) : EReal) := by
    rw [hG' k hk]
    exact (EReal.coe_toReal (hbounds k hk v).2.1 (hbounds k hk v).2.2).symm
  have henv_min (k : ℕ) (hk : 1 ≤ k) : (G k xstar).toReal = m := by
    rw [hG' k hk]
    congr 1
    refine le_antisymm ?_ (hbounds k hk xstar).1
    rw [(L k hk).envelope_eq]
    have hmem : Φ xstar + (↑((2 * ripaLambda ρ μ k)⁻¹ * ‖xstar - xstar‖ ^ 2) : EReal) ∈
        Set.range (fun ξ => Φ ξ + (↑((2 * ripaLambda ρ μ k)⁻¹ * ‖xstar - ξ‖ ^ 2) : EReal)) :=
      ⟨xstar, rfl⟩
    simpa using sInf_le hmem
  have henv_lower (k : ℕ) (hk : 1 ≤ k) (v : H) : m ≤ (G k v).toReal := by
    rw [hG' k hk]
    exact EReal.toReal_le_toReal (hbounds k hk v).1 (hA.proper.1 xstar) (hbounds k hk v).2.1
  have henv_mono (k : ℕ) (hk : 1 ≤ k) (v : H) : (G (k + 1) v).toReal ≤ (G k v).toReal := by
    have hn : 1 ≤ k + 1 := by omega
    rw [hG' (k + 1) hn, hG' k hk]
    apply EReal.toReal_le_toReal _ (hbounds (k + 1) hn v).2.2 (hbounds k hk v).2.1
    rw [(L (k + 1) hn).envelope_eq, (L k hk).envelope_eq]
    apply le_sInf
    rintro _ ⟨w, rfl⟩
    have hpos := hA.lambda_pos k hk
    have hnext := hA.lambda_pos (k + 1) hn
    have hinv : (2 * ripaLambda ρ μ (k + 1))⁻¹ ≤ (2 * ripaLambda ρ μ k)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (mul_le_mul_of_nonneg_left (hA.lambda_mono hk hn (Nat.le_succ k)) (by norm_num))
    exact (sInf_le (Set.mem_range_self w)).trans (add_le_add (le_refl (Φ w))
      (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖v - w‖))))
  have ht_one (k : ℕ) (hk : 1 ≤ k) : 1 ≤ t k := by
    change 1 ≤ 1 + _
    refine le_add_of_nonneg_right (tsum_nonneg fun l => ?_)
    split
    · exact Finset.prod_nonneg fun j hj => (hA.alpha_mem j (hk.trans (Finset.mem_Icc.mp hj).1)).1
    · exact le_rfl
  have transport_prox {V W : H → EReal} {r : ℝ} (h : V = W)
      (D : ExtendedMoreauData H V r) : (h ▸ D : ExtendedMoreauData H W r).prox = D.prox := by
    subst W
    rfl
  let P (k : ℕ) (hk : 1 ≤ k) : ExtendedMoreauData H (G k) (s k) :=
    (hG' k hk).symm ▸ MS k hk
  obtain ⟨hfirst, hsecond, hbounded⟩ :=
    perturbed_ripa_energy_core x y g t s G (fun k v => (G k v).toReal) m xstar hG P hy
      (fun k hk => by rw [show (P k hk).prox = (MS k hk).prox from
        transport_prox (hG' k hk).symm (MS k hk)]; exact hprox k hk)
      hA.s_pos hA.s_mono ht_one henv_min henv_lower henv_mono
  refine ⟨?_, ?_, hbounded⟩
  · intro k hk
    simpa [energy, F, hG' k hk, hG' (k + 1) (by omega)] using hfirst k hk
  · intro hK1 k hk
    simpa [E, F, hG' k hk, hG' (k + 1) (by omega)] using hsecond k hk (hK1 k hk)
