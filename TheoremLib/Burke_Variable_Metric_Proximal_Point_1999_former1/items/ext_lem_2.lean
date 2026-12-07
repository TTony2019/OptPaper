import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_2

namespace BurkeQian

private theorem exists_secant_tail_le_of_positive_margin (e : ℕ → ℝ)
    (_he : Summable e) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℕ, (∑' m : ℕ, e (m + K)) ≤ R := by
  have htail_zero : Filter.Tendsto (fun K : ℕ => ∑' m : ℕ, e (m + K)) Filter.atTop (nhds 0) :=
    tendsto_sum_nat_add e
  have htail_lt : ∀ᶠ K : ℕ in Filter.atTop, (∑' m : ℕ, e (m + K)) < R :=
    (tendsto_order.1 htail_zero).2 R hR
  rcases Filter.eventually_atTop.mp htail_lt with ⟨K, hK⟩
  exact ⟨K, le_of_lt (hK K le_rfl)⟩

open scoped RealInnerProductSpace

section EuclideanSecants

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Inverse estimate for the proposed restricted variant, including dimension zero. -/
private lemma inverse_secant_margin (J G : E →L[ℝ] E) (lam : ℝ)
    (hlam : 0 < lam) (hsmall : 15 * ‖J‖ < lam)
    (hleft : G.comp (ContinuousLinearMap.id ℝ E + lam⁻¹ • J) =
      ContinuousLinearMap.id ℝ E)
    (hright : (ContinuousLinearMap.id ℝ E + lam⁻¹ • J).comp G =
      ContinuousLinearMap.id ℝ E) :
    ‖G‖ ≤ 1 / (1 - ‖J‖ / lam) ∧
      ‖ContinuousLinearMap.id ℝ E - G‖ ≤ (‖J‖ / lam) / (1 - ‖J‖ / lam) ∧
      ‖ContinuousLinearMap.id ℝ E - G‖ < 1 / 14 := by
  have ht0 : 0 ≤ ‖J‖ / lam := div_nonneg (norm_nonneg _) hlam.le
  have ht : ‖J‖ / lam < 1 / 15 := by
    apply (div_lt_iff₀ hlam).2
    linarith
  have hd : 0 < 1 - ‖J‖ / lam := by linarith
  have hid : ContinuousLinearMap.id ℝ E - G = lam⁻¹ • G.comp J := by
    have hh : G + lam⁻¹ • G.comp J = ContinuousLinearMap.id ℝ E := by
      simpa only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.comp_smul] using hleft
    apply sub_eq_iff_eq_add.mpr
    simpa only [add_comm] using hh.symm
  have hdiff : ‖ContinuousLinearMap.id ℝ E - G‖ ≤ ‖G‖ * (‖J‖ / lam) := by
    rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
    calc
      lam⁻¹ * ‖G.comp J‖ ≤ lam⁻¹ * (‖G‖ * ‖J‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le G J) (inv_nonneg.mpr hlam.le)
      _ = ‖G‖ * (‖J‖ / lam) := by ring
  have hg : ‖G‖ ≤ 1 + ‖G‖ * (‖J‖ / lam) := by
    calc
      ‖G‖ = ‖ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.id ℝ E - G)‖ := by
        congr 1 <;> abel
      _ ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖ContinuousLinearMap.id ℝ E - G‖ := norm_sub_le _ _
      _ ≤ 1 + ‖G‖ * (‖J‖ / lam) := add_le_add (ContinuousLinearMap.norm_id_le) hdiff
  have hgb : ‖G‖ ≤ 1 / (1 - ‖J‖ / lam) := by
    apply (le_div_iff₀ hd).2
    nlinarith
  have hdb : ‖ContinuousLinearMap.id ℝ E - G‖ ≤ (‖J‖ / lam) / (1 - ‖J‖ / lam) := by
    calc
      _ ≤ ‖G‖ * (‖J‖ / lam) := hdiff
      _ ≤ (1 / (1 - ‖J‖ / lam)) * (‖J‖ / lam) := mul_le_mul_of_nonneg_right hgb ht0
      _ = _ := by ring
  refine ⟨hgb, hdb, hdb.trans_lt ?_⟩
  apply (div_lt_iff₀ hd).2
  linarith

/-- Geometric contraction keeps every iterate in the quadratic-growth ball. -/
private lemma secant_iterate_radius_bound (w : ℕ → E) (wbar : E) (q r : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hinit : ‖w 0 - wbar‖ ≤ r)
    (hcontract : ∀ j, ‖w (j + 1) - wbar‖ ≤ q * ‖w j - wbar‖) :
    ∀ j, ‖w j - wbar‖ ≤ ‖w 0 - wbar‖ * q ^ j ∧
      ‖w 0 - wbar‖ * q ^ j ≤ r := by
  have hdecay : ∀ j, ‖w j - wbar‖ ≤ ‖w 0 - wbar‖ * q ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ q * ‖w j - wbar‖ := hcontract j
        _ ≤ q * (‖w 0 - wbar‖ * q ^ j) := mul_le_mul_of_nonneg_left ih hq0
        _ = ‖w 0 - wbar‖ * q ^ (j + 1) := by rw [pow_succ]; ring
  intro j
  refine ⟨hdecay j, ?_⟩
  calc
    ‖w 0 - wbar‖ * q ^ j ≤ ‖w 0 - wbar‖ * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1.le) (norm_nonneg _)
    _ ≤ r := by simpa using hinit

/-- Apply the existing quadratic-growth definition to graph points in its ball. -/
private lemma secant_quadratic_remainder_bound
    (Psi : E → Set E) (wbar zbar : E) (J : E →L[ℝ] E)
    (H : HasSetValuedQuadraticGrowthAt Psi wbar zbar J.toLinearMap)
    (w z : ℕ → E) (hgraph : ∀ j, z j ∈ Psi (w j))
    (hwithin : ∀ j, ‖w j - wbar‖ ≤ H.radius) :
    ∀ j, ‖z j - zbar - J (w j - wbar)‖ ≤ H.constant * ‖w j - wbar‖ ^ 2 := by
  intro j
  exact (H.quadratic_bound (w j) (hwithin j)).2 (z j) (hgraph j)

/-- Algebraic identity for the explicitly prescribed resolvent secants. -/
private lemma secant_remainder_identity (J G : E →L[ℝ] E) (lam : ℝ)
    (hleft : G.comp (ContinuousLinearMap.id ℝ E + lam⁻¹ • J) =
      ContinuousLinearMap.id ℝ E)
    (w z : ℕ → E) (wbar zbar : E) :
    let x := fun j => w j + lam⁻¹ • z j
    let s := fun j => x (j + 1) - x j
    let y := fun j => w (j + 1) - w j
    let R := fun j => z j - zbar - J (w j - wbar)
    ∀ j, y j - G (s j) = -(lam⁻¹ • G (R (j + 1) - R j)) := by
  dsimp only
  intro j
  have hinv := congrArg (fun A : E →L[ℝ] E => A (w (j + 1) - w j)) hleft
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply] at hinv
  simp only [map_sub, map_add, map_smul] at hinv ⊢
  rw [← hinv]
  module

/-- Graph monotonicity and contraction bound the two secant lengths.
The Cauchy--Schwarz API is `real_inner_le_norm`. -/
private lemma secant_length_bound (u v a b wbar : E) (lam q : ℝ)
    (hlam : 0 < lam) (hmono : 0 ≤ inner ℝ (b - a) (v - u))
    (hcontract : ‖v - wbar‖ ≤ q * ‖u - wbar‖) :
    ‖v - u‖ ≤ ‖(v + lam⁻¹ • b) - (u + lam⁻¹ • a)‖ ∧
      (1 - q) * ‖u - wbar‖ ≤ ‖v - u‖ := by
  have hs : (v + lam⁻¹ • b) - (u + lam⁻¹ • a) = (v - u) + lam⁻¹ • (b - a) := by
    simp only [smul_sub]; abel
  have hip : ‖v - u‖ ^ 2 ≤ inner ℝ ((v + lam⁻¹ • b) - (u + lam⁻¹ • a)) (v - u) := by
    rw [hs, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hlam.le) hmono)
  have hcs := real_inner_le_norm ((v + lam⁻¹ • b) - (u + lam⁻¹ • a)) (v - u)
  constructor
  · nlinarith [norm_nonneg (v - u), norm_nonneg ((v + lam⁻¹ • b) - (u + lam⁻¹ • a))]
  · have htri : ‖u - wbar‖ ≤ ‖v - u‖ + ‖v - wbar‖ := by
      calc
        _ = ‖(u - v) + (v - wbar)‖ := by congr 1 <;> abel
        _ ≤ ‖u - v‖ + ‖v - wbar‖ := norm_add_le _ _
        _ = ‖v - u‖ + ‖v - wbar‖ := by rw [norm_sub_rev u v]
    nlinarith

/-- Pure numerical domination after the preceding remainder and length estimates.
Real division also handles a zero secant; no cancellation at zero is assumed. -/
private lemma secant_geometric_error_bound (G : E →L[ℝ] E)
    (s y R : ℕ → E) (rho : ℕ → ℝ) (C lam q : ℝ)
    (hC : 0 ≤ C) (hlam : 0 < lam) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrho : ∀ j, 0 ≤ rho j)
    (hdecay : ∀ j, rho j ≤ rho 0 * q ^ j)
    (hcontract : ∀ j, rho (j + 1) ≤ q * rho j)
    (hR : ∀ j, ‖R j‖ ≤ C * rho j ^ 2)
    (hidentity : ∀ j, y j - G (s j) = -(lam⁻¹ • G (R (j + 1) - R j)))
    (hlength : ∀ j, (1 - q) * rho j ≤ ‖s j‖) :
    ∀ j, 0 ≤ ‖y j - G (s j)‖ / ‖s j‖ ∧
      ‖y j - G (s j)‖ / ‖s j‖ ≤
        (C * ‖G‖ * (1 + q ^ 2) / (lam * (1 - q))) * rho 0 * q ^ j := by
  intro j
  have hd : 0 < 1 - q := sub_pos.mpr hq1
  have hD : 0 ≤ C * ‖G‖ * (1 + q ^ 2) / (lam * (1 - q)) := by positivity
  have hnum : ‖y j - G (s j)‖ ≤ (C * ‖G‖ * (1 + q ^ 2) / lam) * rho j ^ 2 := by
    have hsq : rho (j + 1) ^ 2 ≤ q ^ 2 * rho j ^ 2 := by
      have hh := mul_self_le_mul_self (hrho (j + 1)) (hcontract j)
      nlinarith
    have hrem : ‖R (j + 1) - R j‖ ≤ C * (1 + q ^ 2) * rho j ^ 2 := by
      calc
        _ ≤ ‖R (j + 1)‖ + ‖R j‖ := norm_sub_le _ _
        _ ≤ C * rho (j + 1) ^ 2 + C * rho j ^ 2 := add_le_add (hR (j + 1)) (hR j)
        _ ≤ C * (1 + q ^ 2) * rho j ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsq hC]
    rw [hidentity j, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
    calc
      _ ≤ lam⁻¹ * (‖G‖ * ‖R (j + 1) - R j‖) :=
        mul_le_mul_of_nonneg_left (G.le_opNorm _) (inv_nonneg.mpr hlam.le)
      _ ≤ lam⁻¹ * (‖G‖ * (C * (1 + q ^ 2) * rho j ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrem (norm_nonneg G))
          (inv_nonneg.mpr hlam.le)
      _ = _ := by ring
  refine ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  by_cases hz : rho j = 0
  · have hn : ‖y j - G (s j)‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      simpa only [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] using hnum
    rw [hn, zero_div]
    exact mul_nonneg (mul_nonneg hD (hrho 0)) (pow_nonneg hq0 j)
  · have hp : 0 < rho j := lt_of_le_of_ne (hrho j) (Ne.symm hz)
    have hlp : 0 < (1 - q) * rho j := mul_pos hd hp
    have hsp : 0 < ‖s j‖ := hlp.trans_le (hlength j)
    calc
      _ ≤ ((C * ‖G‖ * (1 + q ^ 2) / lam) * rho j ^ 2) / ‖s j‖ :=
        div_le_div_of_nonneg_right hnum hsp.le
      _ ≤ ((C * ‖G‖ * (1 + q ^ 2) / lam) * rho j ^ 2) / ((1 - q) * rho j) :=
        div_le_div_of_nonneg_left (by positivity) hlp (hlength j)
      _ = (C * ‖G‖ * (1 + q ^ 2) / (lam * (1 - q))) * rho j := by
        field_simp
        <;> ring
      _ ≤ (C * ‖G‖ * (1 + q ^ 2) / (lam * (1 - q))) * (rho 0 * q ^ j) :=
        mul_le_mul_of_nonneg_left (hdecay j) hD
      _ = _ := by ring

/-- Restricted variant of the cited secant estimate. The source does not supply
Theorems 3--4 or their secant conventions. The explicit monotonicity, contraction,
inverse and parameter assumptions below are proposed hypotheses of this variant,
not an attribution to that unavailable source. See the round-two revision draft.
Use `summable_geometric_of_norm_lt_one` and `Summable.of_nonneg_of_le` only
after `secant_geometric_error_bound`; `tendsto_sum_nat_add` then controls tails. -/
theorem external_secant_tail_estimate {n : ℕ}
    (Psi : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (wbar zbar : EuclideanSpace ℝ (Fin n))
    (J G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (H : HasSetValuedQuadraticGrowthAt Psi wbar zbar J.toLinearMap)
    (hmono : ∀ u v a b, a ∈ Psi u → b ∈ Psi v → 0 ≤ inner ℝ (a - b) (u - v))
    (lam q : ℝ) (hlam : 0 < lam) (hsmall : 15 * ‖J‖ < lam)
    (hleft : G.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      lam⁻¹ • J) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (hright : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      lam⁻¹ • J).comp G = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (w z : ℕ → EuclideanSpace ℝ (Fin n))
    (hgraph : ∀ j, z j ∈ Psi (w j)) (hinit : ‖w 0 - wbar‖ ≤ H.radius)
    (hcontract : ∀ j, ‖w (j + 1) - wbar‖ ≤ q * ‖w j - wbar‖) :
    let x := fun j => w j + lam⁻¹ • z j
    let s := fun j => x (j + 1) - x j
    let y := fun j => w (j + 1) - w j
    let e := fun j => ‖y j - G (s j)‖ / ‖s j‖
    Summable e ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (∑' m : ℕ, e (m + k)) ≤
        1 / 7 - 2 * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - G‖ := by
  let x := fun j => w j + lam⁻¹ • z j
  let s := fun j => x (j + 1) - x j
  let y := fun j => w (j + 1) - w j
  let e := fun j => ‖y j - G (s j)‖ / ‖s j‖
  let rho := fun j => ‖w j - wbar‖
  let R := fun j => z j - zbar - J (w j - wbar)
  change Summable e ∧ _
  have hradius := secant_iterate_radius_bound w wbar q H.radius hq0 hq1 hinit hcontract
  have hR := secant_quadratic_remainder_bound Psi wbar zbar J H w z hgraph
    (fun j => (hradius j).1.trans (hradius j).2)
  have hi : ∀ j, y j - G (s j) = -(lam⁻¹ • G (R (j + 1) - R j)) :=
    secant_remainder_identity J G lam hleft w z wbar zbar
  have hlen : ∀ j, (1 - q) * rho j ≤ ‖s j‖ := by
    intro j
    have hh := secant_length_bound (w j) (w (j + 1)) (z j) (z (j + 1)) wbar lam q
      hlam (hmono _ _ _ _ (hgraph (j + 1)) (hgraph j)) (hcontract j)
    exact hh.2.trans hh.1
  have he := secant_geometric_error_bound G s y R rho H.constant lam q
    H.constant_nonneg hlam hq0 hq1 (fun j => norm_nonneg _)
    (fun j => (hradius j).1) hcontract hR hi hlen
  have hgeom : Summable (fun j : ℕ => q ^ j) :=
    summable_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1)
  have hsum : Summable e := by
    apply Summable.of_nonneg_of_le (fun j => (he j).1) (fun j => (he j).2)
    exact hgeom.mul_left ((H.constant * ‖G‖ * (1 + q ^ 2) / (lam * (1 - q))) * rho 0)
  refine ⟨hsum, ?_⟩
  have hmargin := (inverse_secant_margin J G lam hlam hsmall hleft hright).2.2
  have hpos : 0 < 1 / 7 - 2 * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - G‖ := by
    linarith
  have htail_zero : Filter.Tendsto (fun k : ℕ => ∑' m : ℕ, e (m + k)) Filter.atTop (nhds 0) :=
    tendsto_sum_nat_add e
  have htail_lt := (tendsto_order.1 htail_zero).2 _ hpos
  rcases Filter.eventually_atTop.mp htail_lt with ⟨K, hK⟩
  exact ⟨K, fun k hk => (hK k hk).le⟩

end EuclideanSecants

end BurkeQian
