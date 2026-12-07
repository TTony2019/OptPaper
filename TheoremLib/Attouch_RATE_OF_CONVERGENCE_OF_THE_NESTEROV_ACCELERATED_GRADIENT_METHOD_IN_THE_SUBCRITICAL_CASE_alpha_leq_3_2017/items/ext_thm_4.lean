import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_3


private theorem strong_minimum_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Phi : H → ℝ) (g y z : H)
    (hc : ConvexOn ℝ Set.univ Phi) (hg : HasFDerivAt Phi (innerSL ℝ g) y) :
    Phi y - Phi z ≤ inner ℝ g (y - z) := by
  let ell : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y z
  let f : ℝ → ℝ := fun s => Phi (y + s • (z - y))
  have hf : ConvexOn ℝ Set.univ f := by
    apply (hc.comp_affineMap ell).congr
    intro s _
    simp [f, ell, AffineMap.lineMap_apply_module', add_comm]
  have hl : HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) 0 := by
    convert ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const (z - y)).const_add y using 1 <;> simp
  have hd : HasDerivAt f (inner ℝ g (z - y)) 0 := by
    have hy : HasFDerivAt Phi (innerSL ℝ g) (y + (0 : ℝ) • (z - y)) := by
      simpa using hg
    simpa only [f, innerSL_apply_apply] using hy.comp_hasDerivAt 0 hl
  have hs := hf.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hd
  norm_num [slope, f] at hs
  rw [show y - z = -(z - y) by module, inner_neg_right]
  linarith

set_option maxHeartbeats 900000 in
/-- Supercritical rates under convexity and quadratic growth at the minimum. -/
theorem supercritical_strong_minimum_rates (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (xStar : H) (mu phiMin alpha t0 : ℝ)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hstrong : HasStrongMinimum H Phi xStar mu)
    (hmu : 0 < mu)
    (hphiMin : Phi xStar = phiMin) (x : AVD H Phi gradPhi alpha t0)
    (ht0_pos : 0 < t0)
    (ha : 3 < alpha) :
    Asymptotics.IsBigO Filter.atTop
        (fun t => Phi (x.x t) - phiMin) (fun t => (t⁻¹) ^ (2 * alpha / 3)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun t => ‖x.x t - xStar‖ ^ 2) (fun t => (t⁻¹) ^ (2 * alpha / 3)) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun t => ‖x.velocity t‖) (fun t => (t⁻¹) ^ (alpha / 3)) ∧
      Filter.Tendsto x.x Filter.atTop (nhds xStar) := by
  let p : ℝ := alpha / 3
  let q : ℝ := 2 * p - 2
  let B : ℝ := p * (p - 1)
  let K : ℝ := 2 * q * (p ^ 2 + p) / mu
  let T : ℝ := max (t0 + 1) (max 1 (4 * B / mu))
  let r : ℝ → H := fun t => x.x t - xStar
  let gap : ℝ → ℝ := fun t => Phi (x.x t) - phiMin
  let Z : ℝ → H := fun t => (2 * p) • r t + t • x.velocity t
  let J : ℝ → ℝ := fun t => t ^ 2 * gap t + (1 / 2 : ℝ) * ‖Z t‖ ^ 2 - B * ‖r t‖ ^ 2
  let E : ℝ → ℝ := fun t => t ^ q * J t
  let A : ℝ → ℝ := fun t => Real.exp (K / t ^ 2) * E t
  have hp : 1 < p := by dsimp [p]; linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hB : 0 ≤ B := mul_nonneg (by linarith) (by linarith)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq)
      (add_nonneg (sq_nonneg p) (by linarith))) hmu.le
  have hT0 : t0 < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hT1 : 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hgrowth (t : ℝ) : (mu / 2) * ‖r t‖ ^ 2 ≤ gap t := by
    have h := hstrong (x.x t)
    dsimp [gap, r]
    linarith
  have hgap (t : ℝ) : 0 ≤ gap t :=
    (mul_nonneg (by positivity) (sq_nonneg _)).trans (hgrowth t)
  have hlower (t : ℝ) (ht : T ≤ t) :
      t ^ 2 * gap t / 2 + (1 / 2 : ℝ) * ‖Z t‖ ^ 2 ≤ J t := by
    have ht1 := hT1.trans ht
    have hcoef : 4 * B / mu ≤ t ^ 2 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (ht.trans (by nlinarith))
    have hcoef' : B ≤ t ^ 2 / 2 * (mu / 2) := by
      have := (div_le_iff₀ hmu).mp hcoef
      linarith
    have h1 := mul_le_mul_of_nonneg_right hcoef' (sq_nonneg ‖r t‖)
    have h2 := mul_le_mul_of_nonneg_left (hgrowth t) (show 0 ≤ t ^ 2 / 2 by positivity)
    dsimp [J]
    linarith [h1, h2]
  have hJnonneg (t : ℝ) (ht : T ≤ t) : 0 ≤ J t := by
    exact (add_nonneg (div_nonneg (mul_nonneg (sq_nonneg t) (hgap t)) (by norm_num))
      (by positivity)).trans (hlower t ht)
  have hAd (t : ℝ) (ht : T ≤ t) : ∃ D ≤ 0, HasDerivAt A D t := by
    have ht0 : t0 < t := hT0.trans_le ht
    have htpos : 0 < t := ht0_pos.trans ht0
    have htne := htpos.ne'
    have htavd : t ∈ Set.Ici t0 \ ({0} : Set ℝ) := ⟨ht0.le, by simpa using htne⟩
    have hnhds : Set.Ici t0 \ ({0} : Set ℝ) ∈ nhds t :=
      Filter.mem_of_superset (Filter.inter_mem (Ici_mem_nhds ht0) (Ioi_mem_nhds htpos))
        (fun s hs => ⟨hs.1, by simpa using (show 0 < s from hs.2).ne'⟩)
    let v := x.velocity t
    let g := gradPhi (x.x t)
    have hg : HasFDerivAt Phi (innerSL ℝ g) (x.x t) :=
      x.gradPhi_isGradient t htavd
    have hx := (x.hasVelocity t htavd).hasDerivAt hnhds
    have hv := (x.hasAcceleration t htavd).hasDerivAt hnhds
    have hacc : x.acceleration t = -(alpha / t) • v - g := by
      have heq := x.equation t htavd
      change x.acceleration t + (alpha / t) • v + g = 0 at heq
      calc
        x.acceleration t = (x.acceleration t + (alpha / t) • v + g) - (alpha / t) • v - g := by abel
        _ = _ := by rw [heq, zero_sub, neg_smul]
    have hdZ : HasDerivAt Z ((1 - p) • v - t • g) t := by
      have hz := ((hx.sub_const xStar).const_smul (2 * p)).add
        ((hasDerivAt_id t).smul hv)
      convert hz using 1
      simp only [id_eq]
      dsimp only [v] at hacc ⊢
      rw [hacc, smul_sub, smul_smul, one_smul]
      have hcoeff : t * -(alpha / t) = -(3 * p) := by
        dsimp [p]
        field_simp
      rw [hcoeff]
      module
    have hdgap : HasDerivAt gap (inner ℝ g v) t := by
      simpa only [gap, v, g, innerSL_apply_apply] using
        (hg.comp_hasDerivAt t hx).sub_const phiMin
    have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1 <;> ring
    let D := 2 * t * gap t + t ^ 2 * inner ℝ g v +
      inner ℝ (Z t) ((1 - p) • v - t • g) - 2 * B * inner ℝ (r t) v
    have hdJ : HasDerivAt J D t := by
      convert ((hp2.mul hdgap).add (hdZ.norm_sq.const_mul (1 / 2 : ℝ))).sub
        ((hx.sub_const xStar).norm_sq.const_mul B) using 1
      dsimp [D, r]
      ring
    have hbal : D + (q / t) * J t =
        2 * p * t * (gap t - inner ℝ g (r t)) +
          (q / t) * (p ^ 2 + p) * ‖r t‖ ^ 2 := by
      have hZsq : ‖Z t‖ ^ 2 = (2 * p) ^ 2 * ‖r t‖ ^ 2 +
          2 * (2 * p) * t * inner ℝ (r t) v + t ^ 2 * ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        change inner ℝ ((2 * p) • r t + t • v) ((2 * p) • r t + t • v) = _
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        rw [real_inner_comm v (r t), norm_smul, norm_smul]
        simp only [Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      dsimp only [D, J]
      rw [hZsq]
      have hinner : inner ℝ (Z t) ((1 - p) • v - t • g) =
          (1 - p) * (2 * p * inner ℝ (r t) v + t * ‖v‖ ^ 2) -
            t * (2 * p * inner ℝ g (r t) + t * inner ℝ g v) := by
        change inner ℝ ((2 * p) • r t + t • v) ((1 - p) • v - t • g) = _
        simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        rw [real_inner_comm (r t) g, real_inner_comm v g]
        ring
      rw [hinner]
      dsimp only [q, B]
      field_simp
      ring
    have hdPow : HasDerivAt (fun u : ℝ => u ^ q) ((q / t) * t ^ q) t := by
      convert Real.hasDerivAt_rpow_const (p := q) (Or.inl htne) using 1
      rw [show q - 1 = q - (1 : ℝ) by rfl, Real.rpow_sub htpos (y := q) (z := 1), Real.rpow_one]
      ring
    have hdE : HasDerivAt E (t ^ q * (D + (q / t) * J t)) t := by
      convert hdPow.mul hdJ using 1
      ring
    have hupper : t ^ q * (D + (q / t) * J t) ≤ (2 * K / t ^ 3) * E t := by
      have hsupp : gap t ≤ inner ℝ g (r t) := by
        simpa [gap, g, r, hphiMin] using
          strong_minimum_support Phi g (x.x t) xStar hconvex hg
      have hJbound : mu * t ^ 2 * ‖r t‖ ^ 2 ≤ 4 * J t := by
        have hg := mul_le_mul_of_nonneg_left (hgrowth t) (sq_nonneg t)
        have hl := hlower t ht
        nlinarith [sq_nonneg ‖Z t‖]
      have hscale : 0 ≤ q * (p ^ 2 + p) / (mu * t ^ 3) := by
        exact div_nonneg (mul_nonneg hq (add_nonneg (sq_nonneg p) (by linarith)))
          (by positivity)
      have hscaled := mul_le_mul_of_nonneg_left hJbound hscale
      have hbound : (q / t) * (p ^ 2 + p) * ‖r t‖ ^ 2 ≤
          (2 * K / t ^ 3) * J t := by
        dsimp only [K]
        field_simp [hmu.ne', htne] at hscaled ⊢
        linear_combination hscaled
      rw [hbal]
      have hneg : 2 * p * t * (gap t - inner ℝ g (r t)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsupp)
      calc
        _ ≤ t ^ q * ((2 * K / t ^ 3) * J t) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg htpos.le _)
        _ = _ := by dsimp [E]; ring
    have hdW : HasDerivAt (fun u : ℝ => K / u ^ 2) (-(2 * K / t ^ 3)) t := by
      convert (hasDerivAt_const t K).div hp2 (pow_ne_zero 2 htne) using 1
      field_simp
      ring
    refine ⟨_, ?_, hdW.exp.mul hdE⟩
    have h := mul_le_mul_of_nonneg_left hupper (Real.exp_pos (K / t ^ 2)).le
    linarith
  have hanti : AntitoneOn A (Set.Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · exact fun t ht => ((hAd t ht).choose_spec.2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hAd t ht.le).choose_spec.2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rcases hAd t ht.le with ⟨D, hD, hd⟩
      rwa [hd.deriv]
  let C : ℝ := max 1 (A T)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hweighted (t : ℝ) (ht : T ≤ t) : E t ≤ C := by
    have htpos : 0 < t := zero_lt_one.trans_le (hT1.trans ht)
    have hEnonneg : 0 ≤ E t := mul_nonneg (Real.rpow_nonneg htpos.le _) (hJnonneg t ht)
    have hw : 1 ≤ Real.exp (K / t ^ 2) := Real.one_le_exp (by positivity)
    exact (le_mul_of_one_le_left hEnonneg hw).trans
      ((hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht).trans (le_max_right _ _))
  have hbasic (t : ℝ) (ht : T ≤ t) :
      t ^ (2 * p) * gap t ≤ 2 * C ∧ t ^ q * ‖Z t‖ ^ 2 ≤ 2 * C := by
    have htpos : 0 < t := zero_lt_one.trans_le (hT1.trans ht)
    have hl := hlower t ht
    have hw := hweighted t ht
    have hw0 : 0 ≤ t ^ q := Real.rpow_nonneg htpos.le _
    have hgap0 := hgap t
    have hgb := mul_le_mul_of_nonneg_left hl hw0
    have hpows : t ^ (2 * p) = t ^ q * t ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add htpos]
      dsimp [q]
      congr 1
      ring
    constructor
    · rw [hpows]
      dsimp only [E] at hw
      nlinarith [mul_nonneg hw0 (sq_nonneg ‖Z t‖)]
    · dsimp only [E] at hw
      nlinarith [mul_nonneg hw0 (mul_nonneg (sq_nonneg t) hgap0)]
  have hgb (t : ℝ) (ht : T ≤ t) : gap t ≤ 2 * C * (t⁻¹) ^ (2 * p) := by
    have htpos : 0 < t := zero_lt_one.trans_le (hT1.trans ht)
    rw [Real.inv_rpow htpos.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos htpos _)).mpr
    exact (mul_comm _ _).le.trans (hbasic t ht).1
  have hrb (t : ℝ) (ht : T ≤ t) : ‖r t‖ ^ 2 ≤ (4 * C / mu) * (t⁻¹) ^ (2 * p) := by
    apply (le_of_mul_le_mul_left ?_ (show 0 < mu / 2 by positivity))
    calc
      (mu / 2) * ‖r t‖ ^ 2 ≤ gap t := hgrowth t
      _ ≤ 2 * C * (t⁻¹) ^ (2 * p) := hgb t ht
      _ = (mu / 2) * ((4 * C / mu) * (t⁻¹) ^ (2 * p)) := by field_simp; ring
  let M : ℝ := 2 * C + (2 * p) ^ 2 * (4 * C / mu)
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hvb (t : ℝ) (ht : T ≤ t) : ‖x.velocity t‖ ≤ Real.sqrt (2 * M) * (t⁻¹) ^ p := by
    have htpos : 0 < t := zero_lt_one.trans_le (hT1.trans ht)
    have hsqv : t ^ 2 * ‖x.velocity t‖ ^ 2 ≤
        2 * (‖Z t‖ ^ 2 + (2 * p) ^ 2 * ‖r t‖ ^ 2) := by
      have hz : t • x.velocity t = Z t - (2 * p) • r t := by dsimp [Z]; abel
      have hnorm := norm_sub_le (Z t) ((2 * p) • r t)
      rw [← hz] at hnorm
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
        abs_of_nonneg (show 0 ≤ 2 * p by positivity)] at hnorm
      have hsq := pow_le_pow_left₀ (mul_nonneg htpos.le (norm_nonneg _)) hnorm 2
      nlinarith [sq_nonneg (‖Z t‖ - 2 * p * ‖r t‖)]
    have hZb : ‖Z t‖ ^ 2 ≤ 2 * C * (t⁻¹) ^ q := by
      rw [Real.inv_rpow htpos.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos htpos _)).mpr
      exact (mul_comm _ _).le.trans (hbasic t ht).2
    have ht1 := hT1.trans ht
    have hi : t⁻¹ ^ (2 * p) ≤ t⁻¹ ^ q := by
      exact Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr htpos)
        ((inv_le_one₀ htpos).mpr ht1) (by dsimp [q]; linarith)
    have hrr := (hrb t ht).trans (mul_le_mul_of_nonneg_left hi (by positivity))
    have huu : t ^ 2 * ‖x.velocity t‖ ^ 2 ≤ (2 * M) * t⁻¹ ^ q := by
      have hrscale := mul_le_mul_of_nonneg_left hrr (sq_nonneg (2 * p))
      dsimp [M]
      linarith [hsqv, hZb, hrscale]
    have hdiv : ‖x.velocity t‖ ^ 2 ≤ (2 * M) * (t⁻¹) ^ (2 * p) := by
      have heq : (t⁻¹) ^ (2 * p) * t ^ 2 = (t⁻¹) ^ q := by
        rw [← Real.rpow_two t, Real.inv_rpow htpos.le, Real.inv_rpow htpos.le,
          ← Real.rpow_neg htpos.le, ← Real.rpow_neg htpos.le, ← Real.rpow_add htpos]
        congr 1
        dsimp [q]
        ring
      apply (le_of_mul_le_mul_right ?_ (show 0 < t ^ 2 by positivity))
      calc
        ‖x.velocity t‖ ^ 2 * t ^ 2 ≤ (2 * M) * t⁻¹ ^ q := by rw [mul_comm]; exact huu
        _ = ((2 * M) * (t⁻¹) ^ (2 * p)) * t ^ 2 := by rw [← heq]; ring
    have hsquare : (Real.sqrt (2 * M) * t⁻¹ ^ p) ^ 2 = (2 * M) * t⁻¹ ^ (2 * p) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
        (inv_nonneg.mpr htpos.le)]
      congr 2
      ring
    exact le_of_sq_le_sq (hdiv.trans_eq hsquare.symm) (by positivity)
  have hden (a : ℝ) (t : ℝ) (ht : T ≤ t) : 0 ≤ (t⁻¹) ^ a :=
    Real.rpow_nonneg (inv_nonneg.mpr (ht0_pos.le.trans (hT0.le.trans ht))) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hex : 2 * p = 2 * alpha / 3 := by dsimp [p]; ring
    rw [← hex]
    apply Asymptotics.IsBigO.of_bound (2 * C)
    filter_upwards [Filter.eventually_ge_atTop T] with t ht
    change ‖gap t‖ ≤ 2 * C * ‖(t⁻¹) ^ (2 * p)‖
    simpa only [Real.norm_of_nonneg (hgap t), Real.norm_of_nonneg (hden _ t ht)] using hgb t ht
  · have hex : 2 * p = 2 * alpha / 3 := by dsimp [p]; ring
    rw [← hex]
    apply Asymptotics.IsBigO.of_bound (4 * C / mu)
    filter_upwards [Filter.eventually_ge_atTop T] with t ht
    simpa only [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hden _ t ht)] using hrb t ht
  · apply Asymptotics.IsBigO.of_bound (Real.sqrt (2 * M))
    filter_upwards [Filter.eventually_ge_atTop T] with t ht
    simpa only [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hden _ t ht)] using hvb t ht
  · have hpow : Filter.Tendsto (fun t : ℝ => (t⁻¹) ^ (2 * p))
        Filter.atTop (nhds 0) := by
      apply (tendsto_rpow_neg_atTop (show 0 < 2 * p by positivity)).congr'
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.inv_rpow ht, Real.rpow_neg ht]
    have hu : Filter.Tendsto (fun t => (4 * C / mu) * (t⁻¹) ^ (2 * p))
        Filter.atTop (nhds 0) := by
      simpa using hpow.const_mul (4 * C / mu)
    have hs : Filter.Tendsto (fun t => ‖r t‖ ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero' (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (by filter_upwards [Filter.eventually_ge_atTop T] with t ht using hrb t ht) hu
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa [r, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hs.sqrt
