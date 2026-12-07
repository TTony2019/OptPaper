import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.thm_3
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_8
import Foundation.Convex.WeakClosed

private theorem functional_weak_transfer_of_norm_sub_tendsto_zero_local
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u v : ℕ → H} {z : H}
    (hu : ∀ f : H →L[ℝ] ℝ,
      Filter.Tendsto (fun k => f (u k)) Filter.atTop (nhds (f z)))
    (hvu : Filter.Tendsto (fun k => ‖v k - u k‖) Filter.atTop (nhds 0)) :
    ∀ f : H →L[ℝ] ℝ,
      Filter.Tendsto (fun k => f (v k)) Filter.atTop (nhds (f z)) := by
  intro f
  have hzero : Filter.Tendsto (fun k => f (v k - u k)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ((f.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr hvu))
  convert (hu f).add hzero using 1 <;> simp [map_sub]

private theorem bounded_nonnegative_mul_tendsto_zero_local {a b : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (hbound : ∃ C, 0 ≤ C ∧ ∀ k, a k ≤ C)
    (hb : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => a k * b k) Filter.atTop (nhds 0) := by
  rcases hbound with ⟨C, hC0, hC⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun k => C * |b k|)
    (Filter.Eventually.of_forall fun k => norm_nonneg _)
  · exact Filter.Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 k)]
      exact mul_le_mul_of_nonneg_right (hC k) (abs_nonneg _)
  · have habs : Filter.Tendsto (fun k => |b k|) Filter.atTop (nhds 0) := by
      simpa using (continuous_abs.tendsto 0).comp hb
    simpa [Real.norm_eq_abs] using tendsto_const_nhds.mul habs

/-- A square estimate with a bounded nonnegative coefficient gives strong decay. -/
private theorem norm_tendsto_zero_of_sq_le_bounded_mul_local
    {H : Type*} [NormedAddCommGroup H] {u : ℕ → H} {a b : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (hbound : ∃ C, 0 ≤ C ∧ ∀ k, a k ≤ C)
    (hb : Filter.Tendsto b Filter.atTop (nhds 0))
    (hsq : ∀ k, ‖u k‖ ^ 2 ≤ a k * b k) :
    Filter.Tendsto (fun k => ‖u k‖) Filter.atTop (nhds 0) := by
  rcases hbound with ⟨C, hC0, hC⟩
  have hprod : Filter.Tendsto (fun k => a k * b k) Filter.atTop (nhds 0) :=
    bounded_nonnegative_mul_tendsto_zero_local ha0 ⟨C, hC0, hC⟩ hb
  have hsq0 : Filter.Tendsto (fun k => ‖u k‖ ^ 2) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
    · intro k
      exact sq_nonneg _
    · exact hsq
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt

private theorem moreau_prox_ne_top_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : H → EReal} {ell : ℝ} (D : ExtendedMoreauData H Φ ell)
    (z w : H) (hw : Φ w ≠ ⊤) : Φ (D.prox z) ≠ ⊤ := by
  intro h
  have hle := D.prox_is_argmin z w
  rw [h, EReal.top_add_coe] at hle
  have htop := top_le_iff.mp hle
  rw [← EReal.coe_toReal hw (D.proper.1 w), ← EReal.coe_add] at htop
  exact EReal.coe_ne_top _ htop

/-- The defining infimum of a Moreau envelope is attained at its proximal point. -/
private theorem moreau_envelope_eq_prox_value_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : H → EReal} {ell : ℝ} (D : ExtendedMoreauData H Φ ell) (z : H) :
    D.envelope z = Φ (D.prox z) + ↑((2 * ell)⁻¹ * ‖z - D.prox z‖ ^ 2) := by
  rw [D.envelope_eq]
  exact le_antisymm (sInf_le (Set.mem_range_self (D.prox z)))
    (le_sInf (by rintro _ ⟨v, rfl⟩; exact D.prox_is_argmin z v))

private theorem norm_tendsto_of_norm_sub_tendsto_zero_local
    {H : Type*} [NormedAddCommGroup H] {a b : ℕ → H} {r : ℝ}
    (ha : Filter.Tendsto (fun k => ‖a k‖) Filter.atTop (nhds r))
    (hab : Filter.Tendsto (fun k => ‖a k - b k‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => ‖b k‖) Filter.atTop (nhds r) := by
  have habs : Filter.Tendsto (fun k => |‖a k‖ - ‖b k‖|) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hab
    · intro k
      exact abs_nonneg _
    · intro k
      exact abs_norm_sub_norm_le (a k) (b k)
  have hdiff : Filter.Tendsto (fun k => ‖a k‖ - ‖b k‖) Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Real.norm_eq_abs] using habs
  have h : Filter.Tendsto (fun k => ‖a k‖ - (‖a k‖ - ‖b k‖)) Filter.atTop (nhds r) := by
    simpa using ha.sub hdiff
  refine h.congr' (Filter.Eventually.of_forall fun k => ?_)
  ring

open Filter

/-- Weak convergence of the RIPA iterates (Theorem 1.2.3). -/
theorem ripa_weak_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (x y : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal)
    (A : StandingAssumptions H Φ α ρ μ)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k))
    (L : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k (hk : 1 ≤ k), ExtendedMoreauData H (L k hk).envelope (ripaS ρ μ k))
    (Q : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (ripaLambda ρ μ k + ripaS ρ μ k))
    (hgen : RIPA x y α ρ μ Φ M) (hK : HasK1Plus (inertialT α))
    (hell : BddAbove (Set.range (fun n : ℕ => ripaLambda ρ μ (n + 1) / inertialT α (n + 1)^2)))
    (hs : BddAbove (Set.range (fun n : ℕ => ripaS ρ μ (n + 1)))) :
    ∃ z : H, (∀ v, Φ z ≤ Φ v) ∧
      (∀ f : H →L[ℝ] ℝ, Tendsto (fun k => f (x k)) atTop (nhds (f z))) ∧
      (∀ f : H →L[ℝ] ℝ, Tendsto (fun n : ℕ => f ((L (n + 1) (by omega)).prox (x (n + 1))))
        atTop (nhds (f z))) ∧
      (∀ f : H →L[ℝ] ℝ, Tendsto (fun n : ℕ => f ((Q (n + 1) (by omega)).prox (x (n + 1))))
        atTop (nhds (f z))) ∧
      (∀ f : H →L[ℝ] ℝ, Tendsto (fun k => f (y k)) atTop (nhds (f z))) := by
  obtain ⟨xstar, hmin⟩ := A.has_minimizer
  let X (n : ℕ) := x (n + 1)
  let t (n : ℕ) := inertialT α (n + 1)
  let s (n : ℕ) := ripaS ρ μ (n + 1)
  let ell (n : ℕ) := ripaLambda ρ μ (n + 1)
  let u (n : ℕ) := ell n + s n
  let m := (Φ xstar).toReal
  let p (n : ℕ) := (L (n + 1) (by omega)).prox (X n)
  let q (n : ℕ) := (Q (n + 1) (by omega)).prox (X n)
  let gap (n : ℕ) := ((L (n + 1) (by omega)).envelope (X n)).toReal - m
  let E (n : ℕ) := inertialE A x (n + 1) (by omega)
  have hinf : sInf (Set.range Φ) = Φ xstar :=
    le_antisymm (sInf_le ⟨xstar, rfl⟩) (le_sInf (by rintro _ ⟨v, rfl⟩; exact hmin v))
  obtain ⟨w, hw⟩ := A.proper.2
  have hm_top : Φ xstar ≠ ⊤ :=
    ((hmin w).trans_lt ((ERealFunction.mem_dom_iff Φ w).mp hw)).ne
  have hm_coe : (m : EReal) = Φ xstar := EReal.coe_toReal hm_top (A.proper.1 _)
  have ht (n : ℕ) : 1 ≤ t n := by
    change 1 ≤ 1 + _
    apply le_add_of_nonneg_right (tsum_nonneg fun l => ?_)
    split
    · exact Finset.prod_nonneg fun j hj =>
        (A.alpha_mem j ((Nat.succ_pos n).trans_le (Finset.mem_Icc.mp hj).1)).1
    · exact le_rfl
  have ht_pos (n : ℕ) : 0 < t n := zero_lt_one.trans_le (ht n)
  have hs_pos (n : ℕ) : 0 < s n := A.s_pos _ (by omega)
  have hell_pos (n : ℕ) : 0 < ell n := A.lambda_pos _ (by omega)
  have hu_pos (n : ℕ) : 0 < u n := add_pos (hell_pos n) (hs_pos n)
  have hK1 : HasK1 (inertialT α) := by
    obtain ⟨c, _, hc1, hc⟩ := hK
    intro k hk
    exact (hc k hk).trans (mul_le_of_le_one_left (ht_pos k).le hc1.le)
  have hptop (n : ℕ) : Φ (p n) ≠ ⊤ :=
    moreau_prox_ne_top_local (L (n + 1) (by omega)) (X n) xstar hm_top
  have hqtop (n : ℕ) : Φ (q n) ≠ ⊤ :=
    moreau_prox_ne_top_local (Q (n + 1) (by omega)) (X n) xstar hm_top
  have hpval0 (n : ℕ) : 0 ≤ (Φ (p n)).toReal - m :=
    sub_nonneg.mpr (EReal.toReal_le_toReal (hmin _) (A.proper.1 _) (hptop n))
  have hqval0 (n : ℕ) : 0 ≤ (Φ (q n)).toReal - m :=
    sub_nonneg.mpr (EReal.toReal_le_toReal (hmin _) (A.proper.1 _) (hqtop n))
  have hgap_split (n : ℕ) :
      gap n = (Φ (p n)).toReal - m + (2 * ell n)⁻¹ * ‖X n - p n‖ ^ 2 := by
    dsimp only [gap]
    rw [moreau_envelope_eq_prox_value_local (L (n + 1) (by omega)) (X n)]
    change (Φ (p n) + ↑((2 * ell n)⁻¹ * ‖X n - p n‖ ^ 2)).toReal - m = _
    rw [EReal.toReal_add (hptop n) (A.proper.1 _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
    ring
  have hgap0 (n : ℕ) : 0 ≤ gap n := by
    rw [hgap_split]
    have := hell_pos n
    exact add_nonneg (hpval0 n) (by positivity)
  have henv (n : ℕ) : (L (n + 1) (by omega)).envelope =
      ERealFunction.moreauEnvelope Φ ⟨ell n, hell_pos n⟩ := by
    funext z
    rw [(L (n + 1) (by omega)).envelope_eq, ERealFunction.moreauEnvelope_apply, one_div]
    rfl
  have hpart (n : ℕ) : t n ^ 2 * gap n ≤ E n := by
    change _ ≤ t n ^ 2 *
      ((ERealFunction.moreauEnvelope Φ ⟨ell n, hell_pos n⟩ (X n)).toReal -
        (sInf (Set.range Φ)).toReal) + t n ^ 2 / (2 * s n) * ‖x ((n + 1) - 1) - X n‖ ^ 2
    rw [← henv n, hinf]
    have := hs_pos n
    exact le_add_of_nonneg_right (by positivity)
  have hrates := ripa_little_o_rates x y α ρ μ Φ xstar A hmin M L MS hgen hK
  rcases hrates with ⟨_, _, _, _, hE, hpvalue, _, hvel⟩
  rw [hinf] at hpvalue
  have hgap_t : Tendsto (fun n => t n ^ 2 * gap n) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE
      (fun n => mul_nonneg (sq_nonneg _) (hgap0 n)) hpart
  have hpvalue0 : Tendsto (fun n => (Φ (p n)).toReal - m) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpvalue hpval0
    intro n
    exact le_mul_of_one_le_left (hpval0 n) (by nlinarith [ht n])
  obtain ⟨Cs, hCs⟩ := hs
  have hCs' (n : ℕ) : s n ≤ Cs := hCs (Set.mem_range_self n)
  have hCs0 : 0 ≤ Cs := (hs_pos 0).le.trans (hCs' 0)
  have hvscaled : Tendsto (fun n => t n * ‖X n - x n‖) atTop (nhds 0) := by
    have h := bounded_nonnegative_mul_tendsto_zero_local
      (a := fun n => Real.sqrt (s n))
      (b := fun n => t n / Real.sqrt (s n) * ‖X n - x n‖)
      (fun n => Real.sqrt_nonneg _) ⟨Real.sqrt Cs, Real.sqrt_nonneg _,
        fun n => Real.sqrt_le_sqrt (hCs' n)⟩ hvel
    refine h.congr' (Eventually.of_forall fun n => ?_)
    field_simp [ne_of_gt (Real.sqrt_pos.2 (hs_pos n))]
  have hv : Tendsto (fun n => ‖X n - x n‖) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvscaled
      (fun n => norm_nonneg _)
    exact fun n => le_mul_of_one_le_left (norm_nonneg _) (ht n)
  have hy : Tendsto (fun n : ℕ => ‖y (n + 1) - X n‖) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun n => norm_nonneg _)
    intro n
    change ‖y (n + 1) - x (n + 1)‖ ≤ ‖x (n + 1) - x n‖
    rw [hgen.y_eq (n + 1) (by omega)]
    simp only [add_sub_cancel_left, Nat.add_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (A.alpha_mem (n + 1) (by omega)).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (A.alpha_mem (n + 1) (by omega)).2
  obtain ⟨Cl, hCl⟩ := hell
  have hCl' (n : ℕ) : ell n / t n ^ 2 ≤ Cl := hCl (Set.mem_range_self n)
  have hCl0 : 0 ≤ Cl := (div_nonneg (hell_pos 0).le (sq_nonneg _)).trans (hCl' 0)
  have hu_bound : ∃ C, 0 ≤ C ∧ ∀ n, 2 * (u n / t n ^ 2) ≤ C := by
    refine ⟨2 * (Cl + Cs), by positivity, fun n => ?_⟩
    have hs_le : s n / t n ^ 2 ≤ Cs :=
      (div_le_self (hs_pos n).le (by nlinarith [ht n])).trans (hCs' n)
    dsimp only [u]
    rw [add_div]
    linarith [hCl' n]
  have hres (r : ℕ → H)
      (hr : ∀ n, (2 * u n)⁻¹ * ‖X n - r n‖ ^ 2 ≤ gap n) :
      Tendsto (fun n => ‖r n - X n‖) atTop (nhds 0) := by
    have hsq (n : ℕ) : ‖r n - X n‖ ^ 2 ≤ (2 * (u n / t n ^ 2)) * (t n ^ 2 * gap n) := by
      have h := hr n
      rw [← div_eq_inv_mul] at h
      calc
        ‖r n - X n‖ ^ 2 = ‖X n - r n‖ ^ 2 := by rw [norm_sub_rev]
        _ ≤ gap n * (2 * u n) := (div_le_iff₀ (mul_pos (by norm_num) (hu_pos n))).mp h
        _ = (2 * (u n / t n ^ 2)) * (t n ^ 2 * gap n) := by
          field_simp [ne_of_gt (ht_pos n)]
          <;> ring
    exact norm_tendsto_zero_of_sq_le_bounded_mul_local
      (fun n => mul_nonneg (by norm_num) (div_nonneg (hu_pos n).le (sq_nonneg _)))
      hu_bound hgap_t hsq
  have hcoeff (n : ℕ) : (2 * u n)⁻¹ ≤ (2 * ell n)⁻¹ := by
    apply (inv_le_inv₀ (mul_pos (by norm_num) (hu_pos n))
      (mul_pos (by norm_num) (hell_pos n))).mpr
    have := (hs_pos n).le
    dsimp only [u]
    linarith
  have hpquad (n : ℕ) : (2 * u n)⁻¹ * ‖X n - p n‖ ^ 2 ≤
      (2 * ell n)⁻¹ * ‖X n - p n‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hcoeff n) (sq_nonneg _)
  have hp : Tendsto (fun n => ‖p n - X n‖) atTop (nhds 0) := by
    apply hres
    intro n
    rw [hgap_split]
    exact (hpquad n).trans (le_add_of_nonneg_left (hpval0 n))
  have hq : Tendsto (fun n => ‖q n - X n‖) atTop (nhds 0) := by
    apply hres
    intro n
    have hcost := (Q (n + 1) (by omega)).prox_is_argmin (X n) (p n)
    change Φ (q n) + ↑((2 * u n)⁻¹ * ‖X n - q n‖ ^ 2) ≤
      Φ (p n) + ↑((2 * u n)⁻¹ * ‖X n - p n‖ ^ 2) at hcost
    rw [← EReal.coe_toReal (hqtop n) (A.proper.1 (q n)),
      ← EReal.coe_toReal (hptop n) (A.proper.1 (p n)),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcost
    rw [hgap_split]
    linarith [hpquad n, hqval0 n]
  let S : Set H := {w | ∀ v, Φ w ≤ Φ v}
  have hdist : ∀ w ∈ S, ∃ r : ℝ, Tendsto (fun n => ‖X n - w‖) atTop (nhds r) := by
    intro w hw
    rcases ripa_rates_under_K1 x y α ρ μ Φ w A hw M L MS hgen hK1 with
      ⟨_, ⟨e, he⟩, _, _, _, _, _, _, _⟩
    let a (n : ℕ) := w - x n + t n • (x n - X n)
    let b (n : ℕ) := w - x n
    have he' (n : ℕ) : inertialEnergy A x w hw (n + 1) (by omega) =
        t n ^ 2 * gap n + (2 * s n)⁻¹ * ‖a n‖ ^ 2 := by
      change t n ^ 2 * ((ERealFunction.moreauEnvelope Φ ⟨ell n, hell_pos n⟩ (X n)).toReal -
        (sInf (Set.range Φ)).toReal) + (2 * s n)⁻¹ *
        ‖w - x ((n + 1) - 1) + t n • (x ((n + 1) - 1) - X n)‖ ^ 2 = _
      rw [← henv n, hinf, Nat.add_sub_cancel]
    have hweight : Tendsto (fun n => (2 * s n)⁻¹ * ‖a n‖ ^ 2) atTop (nhds e) := by
      have h := he.sub hgap_t
      rw [sub_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      change inertialEnergy A x w hw (n + 1) (by omega) - t n ^ 2 * gap n = _
      rw [he']
      ring
    have hmono : Monotone s := by
      intro i j hij
      exact A.s_mono (show i + 1 ∈ Set.Ici 1 from by simp)
        (show j + 1 ∈ Set.Ici 1 from by simp) (Nat.add_le_add_right hij 1)
    have hsconv : Tendsto s atTop (nhds (sSup (Set.range s))) :=
      tendsto_atTop_ciSup hmono ⟨Cs, fun _ h => hCs h⟩
    have hfac : Tendsto (fun n => 2 * s n) atTop (nhds (2 * sSup (Set.range s))) :=
      tendsto_const_nhds.mul hsconv
    have hsq : Tendsto (fun n => ‖a n‖ ^ 2) atTop (nhds ((2 * sSup (Set.range s)) * e)) := by
      refine (hfac.mul hweight).congr' (Eventually.of_forall fun n => ?_)
      field_simp [ne_of_gt (hs_pos n)]
    have ha : Tendsto (fun n => ‖a n‖) atTop (nhds (Real.sqrt ((2 * sSup (Set.range s)) * e))) := by
      refine ((Real.continuous_sqrt.tendsto _).comp hsq).congr' (Eventually.of_forall fun n => ?_)
      change Real.sqrt (‖a n‖ ^ 2) = ‖a n‖
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hab : Tendsto (fun n => ‖a n - b n‖) atTop (nhds 0) := by
      refine hvscaled.congr' (Eventually.of_forall fun n => ?_)
      dsimp [a, b]
      rw [show w - x n + t n • (x n - X n) - (w - x n) =
        t n • (x n - X n) by module, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (ht_pos n).le, norm_sub_rev]
    have hb := norm_tendsto_of_norm_sub_tendsto_zero_local ha hab
    refine ⟨Real.sqrt ((2 * sSup (Set.range s)) * e), ?_⟩
    refine (hb.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n => ?_)
    change ‖w - x (n + 1)‖ = ‖x (n + 1) - w‖
    exact norm_sub_rev _ _
  have hweak_iff (v : ℕ → H) (z : H) :
      Tendsto (fun n => toWeakSpace ℝ H (v n)) atTop (nhds (toWeakSpace ℝ H z)) ↔
      ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (v n)) atTop (nhds (f z)) := by
    rw [weakConvergence_iff_forall_tendsto_inner_right]
    constructor
    · intro h f
      have hf := h ((InnerProductSpace.toDual ℝ H).symm f)
      simpa only [← InnerProductSpace.toDual_symm_apply, real_inner_comm] using hf
    · intro h w
      simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
        h (InnerProductSpace.toDual ℝ H w)
  have hcluster : ∀ z : H,
      IsSequentialClusterPt (fun n => toWeakSpace ℝ H (X n))
        (toWeakSpace ℝ H z) → z ∈ S := by
    rintro z ⟨φ, hφmono, hφweak⟩
    have hXφ := (hweak_iff (X ∘ φ) z).mp hφweak
    have hpφ := functional_weak_transfer_of_norm_sub_tendsto_zero_local hXφ
      (hp.comp hφmono.tendsto_atTop)
    have hpφweak := (hweak_iff (p ∘ φ) z).mpr hpφ
    have hsub (ε : ℝ) (hε : 0 < ε) : Φ z ≤ ↑(m + ε) := by
      let C : Set H := {v | Φ v ≤ ↑(m + ε)}
      have hclosed : IsClosed C := A.lower_semicontinuous.isClosed_preimage _
      have hconvex : Convex ℝ C := by
        intro v hv w hw a b ha hb hab
        have hav : (a : EReal) * Φ v ≤ (a : EReal) * ↑(m + ε) :=
          mul_le_mul_of_nonneg_left hv (EReal.coe_nonneg.mpr ha)
        have hbw : (b : EReal) * Φ w ≤ (b : EReal) * ↑(m + ε) :=
          mul_le_mul_of_nonneg_left hw (EReal.coe_nonneg.mpr hb)
        change Φ (a • v + b • w) ≤ ↑(m + ε)
        calc
          Φ (a • v + b • w) ≤ (a : EReal) * Φ v + (b : EReal) * Φ w :=
            A.convex v w a b ha hb hab
          _ ≤ (a : EReal) * ↑(m + ε) + (b : EReal) * ↑(m + ε) := add_le_add hav hbw
          _ = ↑(m + ε) := by
            rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
            congr 1
            rw [← add_mul, hab, one_mul]
      have hvalueφ := hpvalue0.comp hφmono.tendsto_atTop
      have hmembership : ∀ᶠ n in atTop, p (φ n) ∈ C := by
        filter_upwards [hvalueφ.eventually (eventually_lt_nhds hε)] with n hn
        change (Φ (p (φ n))).toReal - m < ε at hn
        change Φ (p (φ n)) ≤ ↑(m + ε)
        rw [← EReal.coe_toReal (hptop (φ n)) (A.proper.1 _), EReal.coe_le_coe_iff]
        linarith
      obtain ⟨N, hN⟩ := eventually_atTop.1 hmembership
      exact mem_of_tendsto_weakly_of_isClosed_convex hclosed hconvex
        (fun n => hN (n + N) (Nat.le_add_left N n)) (hpφweak.comp (tendsto_add_atTop_nat N))
    have hz_top : Φ z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hsub 1 zero_lt_one)
    have hz_coe := EReal.coe_toReal hz_top (A.proper.1 z)
    have hzmin : (Φ z).toReal ≤ m := by
      apply le_of_forall_pos_le_add
      intro ε hε
      exact EReal.coe_le_coe_iff.mp (hz_coe.trans_le (hsub ε hε))
    intro v
    exact (hz_coe.ge.trans ((EReal.coe_le_coe_iff.mpr hzmin).trans hm_coe.le)).trans (hmin v)
  obtain ⟨z, hz, hXweak⟩ := opial_sequence_converges S X ⟨xstar, hmin⟩ hdist hcluster
  have hXfun := (hweak_iff X z).mp hXweak
  have hyfun := functional_weak_transfer_of_norm_sub_tendsto_zero_local hXfun hy
  exact ⟨z, hz, fun f => (tendsto_add_atTop_iff_nat 1).mp (hXfun f),
    functional_weak_transfer_of_norm_sub_tendsto_zero_local hXfun hp,
    functional_weak_transfer_of_norm_sub_tendsto_zero_local hXfun hq,
    fun f => (tendsto_add_atTop_iff_nat 1).mp (hyfun f)⟩
