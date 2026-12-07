import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_def_2

namespace BurkeQian

private theorem residual_graph_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : SetValuedOperator E E) (c : ℝ) (z d : E)
    (hd : d ∈ proximalResidual T c z) :
    ∃ p u, u ∈ T p ∧ z = p + c • u ∧ d = p - z := by
  exact hd

/-- Lemma 2(a), uniqueness of the zero. -/
theorem external_lemma2_strong_monotonicity_zeros {N : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (kappa : ℝ) (zbar : EuclideanSpace ℝ (Fin N)) (hzbar : zbar ∈ T.zeros)
    (hstrong : IsStronglyMonotoneSetValued T kappa) : T.zeros = {zbar} := by
  have hkpos : 0 < kappa := hstrong.1
  have hcz : 0 ∈ T zbar := by simpa using hzbar
  have hzero : T.zeros = {zbar} := by
    ext x
    constructor
    · intro hx
      have hx0 : 0 ∈ T x := by simpa using hx
      have hm := hstrong.2 x zbar 0 0 hx0 hcz
      have hxeq : x = zbar := by
        have hsq : 0 ≤ ‖x - zbar‖ ^ 2 := sq_nonneg _
        rw [sub_self, inner_zero_right] at hm
        have hsqzero : ‖x - zbar‖ ^ 2 = 0 := by
          apply le_antisymm
          · exact nonpos_of_mul_nonpos_right hm hkpos
          · exact hsq
        have hnormzero : ‖x - zbar‖ = 0 := sq_eq_zero_iff.mp hsqzero
        exact sub_eq_zero.mp (norm_eq_zero.mp hnormzero)
      exact Set.mem_singleton_iff.mpr hxeq
    · intro hx
      have hxeq : x = zbar := Set.mem_singleton_iff.mp hx
      simpa [hxeq] using hzbar
  exact hzero

/-- Lemma 2(a), the distance bound for a positive proximal parameter. -/
theorem external_lemma2_strong_monotonicity_distance {N : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (kappa c : ℝ) (z zbar d : EuclideanSpace ℝ (Fin N)) (hcpos : 0 < c) (hzbar : zbar ∈ T.zeros)
    (hd : d ∈ proximalResidual T c z)
    (hstrong : IsStronglyMonotoneSetValued T kappa) :
    ‖z - zbar‖ ≤ (1 + 1 / (kappa * c)) * ‖d‖ := by
  rcases residual_graph_data T c z d hd with ⟨p, u, hu, hzu, hdz⟩
  have hkpos : 0 < kappa := hstrong.1
  have hcz : 0 ∈ T zbar := by simpa using hzbar
  have hvec : c • u = -d := by
    calc
      c • u = z - p := by rw [hzu]; abel
      _ = -(p - z) := by abel
      _ = -d := by rw [← hdz]
  have hcu : c * ‖u‖ = ‖d‖ := by
    calc
      c * ‖u‖ = ‖c • u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      _ = ‖-d‖ := congrArg norm hvec
      _ = ‖d‖ := norm_neg d
  have hnormu : ‖u‖ = ‖d‖ / c := by
    apply (eq_div_iff (ne_of_gt hcpos)).2
    simpa [mul_comm] using hcu
  have hinner := hstrong.2 p zbar u 0 hu hcz
  have hbound : kappa * ‖p - zbar‖ ^ 2 ≤ ‖p - zbar‖ * (‖d‖ / c) := by
    calc
      kappa * ‖p - zbar‖ ^ 2 ≤ inner ℝ (p - zbar) (u - 0) := hinner
      _ = inner ℝ (p - zbar) u := by rw [sub_zero]
      _ ≤ ‖p - zbar‖ * ‖u‖ := real_inner_le_norm _ _
      _ = ‖p - zbar‖ * (‖d‖ / c) := by rw [hnormu]
  have hpbound : ‖p - zbar‖ ≤ ‖d‖ / (kappa * c) := by
    by_cases hp : p = zbar
    · simp only [hp, sub_self, norm_zero]
      exact div_nonneg (norm_nonneg _) (le_of_lt (mul_pos hkpos hcpos))
    · have hppos : 0 < ‖p - zbar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      apply (le_div_iff₀ (mul_pos hkpos hcpos)).2
      have hbound' := mul_le_mul_of_nonneg_right hbound (le_of_lt hcpos)
      field_simp [ne_of_gt hcpos] at hbound'
      nlinarith
  have hdist : ‖z - zbar‖ ≤ (1 + 1 / (kappa * c)) * ‖d‖ := by
    calc
      ‖z - zbar‖ = ‖(z - p) + (p - zbar)‖ := by congr 1 <;> abel
      _ ≤ ‖z - p‖ + ‖p - zbar‖ := norm_add_le _ _
      _ = ‖d‖ + ‖p - zbar‖ := by
        rw [show z - p = -d by
          calc z - p = -(p - z) := by abel
               _ = -d := by rw [← hdz], norm_neg]
      _ ≤ ‖d‖ + ‖d‖ / (kappa * c) := by gcongr
      _ = (1 + 1 / (kappa * c)) * ‖d‖ := by ring
  exact hdist

/-- Restricted nonzero-residual form of Lemma 2(a)'s acceptance bound.
The supplied quotient is zero at a solution, so the source's unrestricted
positive bound needs clarification. This restriction was already present
in the previous candidate. -/
theorem external_lemma2_strong_monotonicity_acceptance {N : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (kappa c : ℝ) (z zbar d : EuclideanSpace ℝ (Fin N))
    (hcpos : 0 < c) (hzbar : zbar ∈ T.zeros)
    (hd : d ∈ proximalResidual T c z) (hd0 : d ≠ 0)
    (hstrong : IsStronglyMonotoneSetValued T kappa) :
    acceptanceParameter d z zbar ≥ 1 / (5 + 2 / (kappa * c)) := by
  have hkpos : 0 < kappa := hstrong.1
  have hdist := external_lemma2_strong_monotonicity_distance T kappa c z zbar d
    hcpos hzbar hd hstrong
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hden : 2 * ‖z - zbar‖ + 3 * ‖d‖ ≤
      (5 + 2 / (kappa * c)) * ‖d‖ := by
    calc
      2 * ‖z - zbar‖ + 3 * ‖d‖ ≤
          2 * ((1 + 1 / (kappa * c)) * ‖d‖) + 3 * ‖d‖ := by gcongr
      _ = (5 + 2 / (kappa * c)) * ‖d‖ := by ring
  have hconstpos : 0 < 5 + 2 / (kappa * c) := by positivity
  have hdenpos : 0 < 2 * ‖z - zbar‖ + 3 * ‖d‖ := by positivity
  have hgamma1 : acceptanceParameter d z zbar ≥ 1 / (5 + 2 / (kappa * c)) := by
    rw [acceptanceParameter]
    exact (div_le_div_iff₀ hconstpos hdenpos).2 (by simpa [mul_comm] using hden)
  exact hgamma1

/-- The second numerical comparison in Lemma 2(a), under the parameter
lower bound used by the prior candidate. The supplied source does not state
`1 ≤ c`; its uniform comparison requires an attributed clarification. -/
theorem external_lemma2_strong_monotonicity_parameter_comparison
    (kappa c : ℝ) (hkpos : 0 < kappa) (hc : 1 ≤ c) :
    1 / (5 + 2 / kappa) ≤ 1 / (5 + 2 / (kappa * c)) := by
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hconstpos : 0 < 5 + 2 / (kappa * c) := by positivity
  have hconst_le : 5 + 2 / (kappa * c) ≤ 5 + 2 / kappa := by
    have hkc : kappa ≤ kappa * c := by nlinarith
    have hinv : 1 / (kappa * c) ≤ 1 / kappa := one_div_le_one_div_of_le hkpos hkc
    have htwo : 2 / (kappa * c) ≤ 2 / kappa := by
      convert mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring
    linarith
  have hconst2pos : 0 < 5 + 2 / kappa := by positivity
  exact one_div_le_one_div_of_le hconstpos hconst_le

/-- Local inverse slope used for the restricted form of Lemma 2(b).
The proof should use `SetValuedDifferentiableAt.first_order` with epsilon `‖J‖ / 2`
and `ContinuousLinearMap.le_opNorm`; no extra regularity is assumed. -/
lemma external_lemma2_local_inverse_slope {N : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (zbar : EuclideanSpace ℝ (Fin N))
    (J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hJ : 0 < ‖J‖)
    (hdiff : SetValuedDifferentiableAt T.inverse 0 zbar J.toLinearMap) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : EuclideanSpace ℝ (Fin N), ‖u‖ ≤ r →
      ∀ p ∈ T.inverse u, ‖p - zbar‖ ≤ (3 / 2 : ℝ) * ‖J‖ * ‖u‖ := by
  obtain ⟨r, hr, hrem⟩ := hdiff.first_order (‖J‖ / 2) (by positivity)
  refine ⟨r, hr, ?_⟩
  intro u hu p hp
  have herror : ‖p - zbar - J u‖ ≤ (‖J‖ / 2) * ‖u‖ := by
    simpa using (hrem u (by simpa using hu)).2 p hp
  calc
    ‖p - zbar‖ = ‖(p - zbar - J u) + J u‖ := by congr 1 <;> abel
    _ ≤ ‖p - zbar - J u‖ + ‖J u‖ := norm_add_le _ _
    _ ≤ (‖J‖ / 2) * ‖u‖ + ‖J‖ * ‖u‖ :=
      add_le_add herror (J.le_opNorm u)
    _ = (3 / 2 : ℝ) * ‖J‖ * ‖u‖ := by ring

/-- Restricted Lemma 2(b): a uniform residual radius for parameters at least one,
nonzero residuals, and a nonzero derivative. See the round-2 revision record. -/
theorem external_lemma2_inverse_differentiability_acceptance {N : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (zbar : EuclideanSpace ℝ (Fin N))
    (J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hJ : 0 < ‖J‖)
    (hdiff : SetValuedDifferentiableAt T.inverse 0 zbar J.toLinearMap) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ c : ℝ, 1 ≤ c →
      ∀ z d : EuclideanSpace ℝ (Fin N), d ∈ proximalResidual T c z →
      d ≠ 0 → ‖d‖ ≤ delta →
      acceptanceParameter d z zbar ≥ 1 / (5 + 3 * ‖J‖ / c) := by
  obtain ⟨r, hr, hslope⟩ := external_lemma2_local_inverse_slope T zbar J hJ hdiff
  refine ⟨r, hr, ?_⟩
  intro c hc z d hd hdne hdr
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hdne
  rcases residual_graph_data T c z d hd with ⟨p, u, hu, hzu, hdz⟩
  have hvec : c • u = -d := by rw [hdz, hzu]; abel
  have hcu : c * ‖u‖ = ‖d‖ := by
    calc
      c * ‖u‖ = ‖c • u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      _ = ‖-d‖ := congrArg norm hvec
      _ = ‖d‖ := norm_neg d
  have hnormu : ‖u‖ = ‖d‖ / c := by
    apply (eq_div_iff (ne_of_gt hcpos)).2
    simpa [mul_comm] using hcu
  have hur : ‖u‖ ≤ r := by
    have : ‖u‖ ≤ ‖d‖ := by nlinarith [norm_nonneg u]
    exact this.trans hdr
  have hpbound := hslope u hur p (show p ∈ T.inverse u from hu)
  have hdist : ‖z - zbar‖ ≤ ‖d‖ + (3 / 2 : ℝ) * ‖J‖ * (‖d‖ / c) := by
    calc
      ‖z - zbar‖ = ‖(z - p) + (p - zbar)‖ := by congr 1 <;> abel
      _ ≤ ‖z - p‖ + ‖p - zbar‖ := norm_add_le _ _
      _ = ‖d‖ + ‖p - zbar‖ := by rw [hdz, norm_sub_rev p z]
      _ ≤ ‖d‖ + (3 / 2 : ℝ) * ‖J‖ * (‖d‖ / c) := by
        rw [hnormu] at hpbound
        exact add_le_add (le_refl _) hpbound
  have hden : 2 * ‖z - zbar‖ + 3 * ‖d‖ ≤ (5 + 3 * ‖J‖ / c) * ‖d‖ := by
    calc
      _ ≤ 2 * (‖d‖ + (3 / 2 : ℝ) * ‖J‖ * (‖d‖ / c)) + 3 * ‖d‖ := by
        gcongr
      _ = (5 + 3 * ‖J‖ / c) * ‖d‖ := by ring
  have hconstpos : 0 < 5 + 3 * ‖J‖ / c := by positivity
  have hdenpos : 0 < 2 * ‖z - zbar‖ + 3 * ‖d‖ := by positivity
  rw [acceptanceParameter]
  exact (div_le_div_iff₀ hconstpos hdenpos).2 (by simpa [mul_comm] using hden)

/-- Scalar absorption for the perturbation bound (7), including total inverse at zero. -/
lemma external_lemma2_scalar_absorption (M xi g t : ℝ)
    (hM : 0 ≤ M) (hxi0 : 0 ≤ xi) (hxi1 : xi < 1)
    (hg0 : 0 ≤ g) (hg : g ≤ 1 / 3) (ht0 : 0 ≤ t)
    (ht : t ≤ min 1 M⁻¹ * (3 / 7 : ℝ) * (1 - xi) * g) :
    (1 + M + g) * t ≤ (1 - xi) * g := by
  let a : ℝ := (3 / 7 : ℝ) * (1 - xi) * g
  have ha : 0 ≤ a :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hxi1.le)) hg0
  have ht' : t ≤ min 1 M⁻¹ * a := by
    convert ht using 1 <;> dsimp [a] <;> ring
  have hta : t ≤ a := by
    calc
      t ≤ min 1 M⁻¹ * a := ht'
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right (min_le_left _ _) ha
      _ = a := one_mul _
  have hMta : M * t ≤ a := by
    by_cases hzero : M = 0
    · simpa [hzero] using ha
    · have hti : t ≤ M⁻¹ * a :=
        ht'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha)
      calc
        M * t ≤ M * (M⁻¹ * a) := mul_le_mul_of_nonneg_left hti hM
        _ = a := by rw [← mul_assoc, mul_inv_cancel₀ hzero, one_mul]
  have hgta : g * t ≤ (1 / 3 : ℝ) * a := by
    calc
      g * t ≤ (1 / 3 : ℝ) * t := mul_le_mul_of_nonneg_right hg ht0
      _ ≤ (1 / 3 : ℝ) * a := mul_le_mul_of_nonneg_left hta (by norm_num)
  calc
    (1 + M + g) * t = t + M * t + g * t := by ring
    _ ≤ a + a + (1 / 3 : ℝ) * a := add_le_add (add_le_add hta hMta) hgta
    _ = (1 - xi) * g := by dsimp [a]; ring

/-- Vector reduction for (8), using `norm_sub_le` and
`ContinuousLinearMap.le_opNorm` in the forthcoming proof. -/
lemma external_lemma2_perturbation_norm_estimate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E →L[ℝ] E) (w d : E) (xi g t : ℝ)
    (hxi0 : 0 ≤ xi) (hg0 : 0 ≤ g) (ht0 : 0 ≤ t)
    (hmetric : ‖(ContinuousLinearMap.id ℝ E - H) w‖ ≤ xi * g * ‖w‖)
    (happrox : ‖w - d‖ ≤ t * ‖w‖) :
    ‖(ContinuousLinearMap.id ℝ E - H) d‖ ≤
        (xi * g + (1 + ‖H‖) * t) * ‖w‖ ∧
      ‖w‖ ≤ ‖d‖ + t * ‖w‖ := by
  have hdiff : ‖d - w‖ ≤ t * ‖w‖ := by simpa [norm_sub_rev] using happrox
  have hlinear : ‖(ContinuousLinearMap.id ℝ E - H) (d - w)‖ ≤
      (1 + ‖H‖) * ‖d - w‖ := by
    calc
      _ = ‖(d - w) - H (d - w)‖ := rfl
      _ ≤ ‖d - w‖ + ‖H (d - w)‖ := norm_sub_le _ _
      _ ≤ ‖d - w‖ + ‖H‖ * ‖d - w‖ := add_le_add (le_refl _) (H.le_opNorm _)
      _ = (1 + ‖H‖) * ‖d - w‖ := by ring
  constructor
  · calc
      ‖(ContinuousLinearMap.id ℝ E - H) d‖ =
          ‖(ContinuousLinearMap.id ℝ E - H) w +
            (ContinuousLinearMap.id ℝ E - H) (d - w)‖ := by
        rw [← map_add]; congr 1; abel
      _ ≤ ‖(ContinuousLinearMap.id ℝ E - H) w‖ +
            ‖(ContinuousLinearMap.id ℝ E - H) (d - w)‖ := norm_add_le _ _
      _ ≤ xi * g * ‖w‖ + (1 + ‖H‖) * ‖d - w‖ := add_le_add hmetric hlinear
      _ ≤ xi * g * ‖w‖ + (1 + ‖H‖) * (t * ‖w‖) := by gcongr
      _ = (xi * g + (1 + ‖H‖) * t) * ‖w‖ := by ring
  · calc
      ‖w‖ = ‖d + (w - d)‖ := by congr 1 <;> abel
      _ ≤ ‖d‖ + ‖w - d‖ := norm_add_le _ _
      _ ≤ ‖d‖ + t * ‖w‖ := add_le_add (le_refl _) happrox

/-! The supplied dependencies do not define criterion (L). The final theorem
therefore states only the sequence implication from displayed (7)-(8).
Positive gamma bounds exclude zero residuals under total real division.
The restricted part (b) also excludes the zero derivative: the inverse
`u ↦ {u^3}` has derivative zero but gives gamma `1 / (5 + 2*u^2)` at
`c = 1`, `p = u^3`, `z = u^3 + u`, `d = -u`, for nonzero `u`.
-/

/-- Lemma 2(c), the perturbation estimate from the displayed (7)-(8), at one index. -/
theorem external_lemma2_perturbation {N : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (c : ℝ) (z zbar d w : EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (xi gammaHat delta : ℝ) (hzbar : zbar ∈ T.zeros)
    (hd : d ∈ proximalResidual T c z)
    (hxi0 : 0 ≤ xi) (hxi1 : xi < 1) (hgamma0 : 0 ≤ gammaHat)
    (hdelta0 : 0 ≤ delta)
    (hdelta : delta ≤ min 1 (‖H‖⁻¹) * (3 / 7 : ℝ) * (1 - xi) * gammaHat)
    (hgamma : gammaHat ≤ 1 / 3)
    (hmetric : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - H) w‖ ≤
      xi * gammaHat * ‖w‖)
    (happrox : ‖w - d‖ ≤ delta * ‖w‖) :
    ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - H) d‖ ≤
      gammaHat * ‖d‖ := by
  obtain ⟨hupper, hlower⟩ :=
    external_lemma2_perturbation_norm_estimate H w d xi gammaHat delta
      hxi0 hgamma0 hdelta0 hmetric happrox
  have habs := external_lemma2_scalar_absorption ‖H‖ xi gammaHat delta
    (norm_nonneg _) hxi0 hxi1 hgamma0 hgamma hdelta0 hdelta
  have habs' := mul_le_mul_of_nonneg_right habs (norm_nonneg w)
  have hlower' := mul_le_mul_of_nonneg_left hlower hgamma0
  nlinarith only [hupper, habs', hlower']

/-- Lemma 2(c), equation (6) for every index, from the displayed (7)-(8)
and `gammaHat k ≤ gamma k`. A source definition is still needed to name
these explicit inexactness hypotheses criterion (L). -/
theorem external_lemma2_metric_acceptance_of_displayed_conditions {N : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
    (c : ℕ → ℝ) (z d w : ℕ → EuclideanSpace ℝ (Fin N))
    (zbar : EuclideanSpace ℝ (Fin N))
    (H : ℕ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (xi : ℝ) (gammaHat delta : ℕ → ℝ) (hzbar : zbar ∈ T.zeros)
    (hd : ∀ k, d k ∈ proximalResidual T (c k) (z k))
    (hxi0 : 0 ≤ xi) (hxi1 : xi < 1)
    (hgamma0 : ∀ k, 0 ≤ gammaHat k) (hdelta0 : ∀ k, 0 ≤ delta k)
    (hdelta : ∀ k, delta k ≤ min 1 (‖H k‖⁻¹) * (3 / 7 : ℝ) *
      (1 - xi) * gammaHat k)
    (hgamma : ∀ k, gammaHat k ≤ 1 / 3)
    (hmetric : ∀ k, ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - H k) (w k)‖ ≤
      xi * gammaHat k * ‖w k‖)
    (happrox : ∀ k, ‖w k - d k‖ ≤ delta k * ‖w k‖)
    (hacceptance : ∀ k, gammaHat k ≤ acceptanceParameter (d k) (z k) zbar) :
    ∀ k, SatisfiesMetricAcceptance (H k) (d k) (z k) zbar := by
  intro k
  have hp := external_lemma2_perturbation T (c k) (z k) zbar (d k) (w k) (H k)
    xi (gammaHat k) (delta k) hzbar (hd k) hxi0 hxi1 (hgamma0 k)
    (hdelta0 k) (hdelta k) (hgamma k) (hmetric k) (happrox k)
  unfold SatisfiesMetricAcceptance
  calc
    ‖(H k - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) (d k)‖ =
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) - H k) (d k)‖ := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, norm_sub_rev]
    _ ≤ gammaHat k * ‖d k‖ := hp
    _ ≤ acceptanceParameter (d k) (z k) zbar * ‖d k‖ :=
      mul_le_mul_of_nonneg_right (hacceptance k) (norm_nonneg _)

end BurkeQian
