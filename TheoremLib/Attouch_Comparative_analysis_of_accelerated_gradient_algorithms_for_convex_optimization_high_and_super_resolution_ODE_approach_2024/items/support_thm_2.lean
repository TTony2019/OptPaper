import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_ext_thm_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_thm_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_ext_def_3

/-! Namespaced reuse of the verified thm_2 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


private theorem rag_convex_supporting_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z) (u z : H) :
    f z ≥ f u + inner ℝ (grad u) (z - u) := by
  let g : ℝ → ℝ := fun t => f (u + t • (z - u))
  have hgconvex : ConvexOn ℝ Set.univ g := by
    simpa only [g, AffineMap.coe_lineMap, Set.preimage_univ, Function.comp_apply,
      AffineMap.lineMap_apply_module', vsub_eq_sub, vadd_eq_add, add_comm] using
      hconvex.comp_affineMap (AffineMap.lineMap u z)
  have hgderiv : HasDerivAt g (inner ℝ (grad u) (z - u)) 0 := by
    have hline : HasFDerivAt (fun t : ℝ => u + t • (z - u))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (z - u)) 0 := by
      fun_prop
    have hu : HasFDerivAt f (innerSL ℝ (grad u))
        (u + (0 : ℝ) • (z - u)) := by
      convert hgrad_is_gradient u using 1; simp
    convert (hu.comp 0 hline).hasDerivAt using 1; simp
  have hslope := hgconvex.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hgderiv
  simp [g, slope] at hslope
  linarith

private theorem rag_eventually_distance_le_velocity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (α s : ℝ) (f : H → ℝ) (x y : ℕ → H)
    (hα : 3 ≤ α) (hNAG : IsNAG α s f x y) :
    ∀ᶠ k in Filter.atTop, ‖y k - x k‖ ≤ ‖x k - x (k - 1)‖ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (α / 2)
  filter_upwards [Filter.eventually_ge_atTop (max 1 N)] with k hk
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkN : N ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hαk : α ≤ 2 * (k : ℝ) := by
    have : α / 2 ≤ (k : ℝ) := le_trans hN (by exact_mod_cast hkN)
    linarith
  have hratio0 : 0 ≤ α / (k : ℝ) := div_nonneg (by linarith) hkpos.le
  have hratio2 : α / (k : ℝ) ≤ 2 := (div_le_iff₀ hkpos).2 (by simpa [mul_comm] using hαk)
  have habs : |1 - α / (k : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [show y k - x k = (1 - α / (k : ℝ)) • (x k - x (k - 1)) by
    rw [(hNAG k hk1).2.1]
    abel, norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_right habs (norm_nonneg (x k - x (k - 1)))

private theorem rag_objective_comparison {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : ℝ) (f : H → ℝ) (grad : H → H) (x y : ℕ → H)
    (xStar : H) (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hs : 0 < s) (hx : ∀ k, x (k + 1) = y k - s • grad (y k)) (k : ℕ) :
    f (y k) - f xStar ≤ f (x k) - f xStar +
      (1 / s) * ‖x (k + 1) - y k‖ * ‖y k - x k‖ := by
  have hsne : s ≠ 0 := ne_of_gt hs
  have hsupport := rag_convex_supporting_gradient f grad hconvex hgrad_is_gradient (y k) (x k)
  have hstep : s • grad (y k) = y k - x (k + 1) := by
    rw [hx k]
    abel
  have hgrad_eq : grad (y k) = (1 / s) • (y k - x (k + 1)) := by
    calc
      grad (y k) = 1 • grad (y k) := (one_smul ℝ _).symm
      _ = ((1 / s) * s) • grad (y k) := by rw [div_mul_cancel₀ _ hsne]
      _ = (1 / s) • (s • grad (y k)) := by rw [mul_smul]
      _ = (1 / s) • (y k - x (k + 1)) := by rw [hstep]
  have hinner : -inner ℝ (grad (y k)) (x k - y k) =
      (1 / s) * inner ℝ (x (k + 1) - y k) (x k - y k) := by
    rw [hgrad_eq, real_inner_smul_left]
    rw [show x (k + 1) - y k = -(y k - x (k + 1)) by abel, inner_neg_left]
    simp
  have hcs : inner ℝ (x (k + 1) - y k) (x k - y k) ≤
      ‖x (k + 1) - y k‖ * ‖y k - x k‖ := by
    simpa [norm_sub_rev] using real_inner_le_norm (x (k + 1) - y k) (x k - y k)
  have hscaled := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 1 / s)
  nlinarith [hsupport, hinner, hscaled]

private theorem rag_rates_of_associated_nag {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (α s L : ℝ) (f : H → ℝ) (grad : H → H) (x y : ℕ → H) (xStar : H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hgrad : LipschitzWith L.toNNReal grad) (hmin : IsMinOn f Set.univ xStar)
    (hx : ∀ k, x (k + 1) = y k - s • grad (y k))
    (hα : 3 ≤ α) (hLpos : 0 < L) (hspos : 0 < s) (hsL : s * L ≤ 1)
    (hNAG : IsNAG α s f x y) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => f (y k) - f xStar)
      (fun k => 1 / ((k : ℝ) ^ 2)) ∧
    (α > 3 → Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => f (y k) - f xStar)
      (fun k => 1 / ((k : ℝ) ^ 2)) ∧
      ∃ xLimit : H, IsMinOn f Set.univ xLimit ∧
        Filter.Tendsto (fun k => toWeakSpace ℝ H (y k)) Filter.atTop
          (nhds (toWeakSpace ℝ H xLimit)) ∧
        Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
          (nhds (toWeakSpace ℝ H xLimit))) := by
  rcases nag_lyapunov_rates α s L f grad x y xStar hconvex hgrad_is_gradient hgrad hLpos
    hmin hNAG hα hspos hsL with ⟨_, hxGapO, hxVelO, hstrict⟩
  have hdist := rag_eventually_distance_le_velocity α s f x y hα hNAG
  have hgap_nonneg (k : ℕ) : 0 ≤ f (y k) - f xStar :=
    sub_nonneg.mpr (hmin (Set.mem_univ _))
  rcases hxGapO.bound with ⟨Cg, hCg⟩
  rcases hxVelO.bound with ⟨Cv, hCvRaw⟩
  have hCvRaw : ∀ᶠ k in Filter.atTop,
      ‖x k - x (k - 1)‖ ≤ Cv * ‖1 / (k : ℝ)‖ :=
    hCvRaw.mono fun k hk => by simpa using hk
  let Cg' : ℝ := max Cg 0
  let Cv' : ℝ := max Cv 0
  have hCg : ∀ᶠ k in Filter.atTop,
      ‖f (x k) - f xStar‖ ≤ Cg' * ‖1 / ((k : ℝ) ^ 2)‖ :=
    hCg.mono fun k hk => hk.trans
      (mul_le_mul_of_nonneg_right (by simp [Cg']) (norm_nonneg _))
  have hCv : ∀ᶠ k in Filter.atTop,
      ‖x k - x (k - 1)‖ ≤ Cv' * ‖1 / (k : ℝ)‖ :=
    hCvRaw.mono fun k hk => hk.trans
      (mul_le_mul_of_nonneg_right (le_max_left Cv 0) (norm_nonneg _))
  constructor
  · refine Asymptotics.IsBigO.of_bound (Cg' + (1 / s) * (2 * Cv' * Cv')) ?_
    filter_upwards [hCg, hCv, (Filter.tendsto_add_atTop_nat 1).eventually hCv, hdist,
      Filter.eventually_ge_atTop 1] with k hkGap hkVel hkVelNext hkDist hk
    have hkpos : 0 < (k : ℝ) := by positivity
    have hr : 0 ≤ 1 / (k : ℝ) := by positivity
    have hsq : 0 ≤ (1 / (k : ℝ)) ^ 2 := sq_nonneg _
    have hrecip : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast (Nat.le_succ k)
    have hvel : ‖x k - x (k - 1)‖ ≤ Cv' * (1 / (k : ℝ)) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hkVel
    have hvelNext : ‖x (k + 1) - x ((k + 1) - 1)‖ ≤ Cv' * (1 / (k : ℝ)) := by
      calc
        ‖x (k + 1) - x ((k + 1) - 1)‖ ≤ Cv' * ‖1 / ((k + 1 : ℕ) : ℝ)‖ := hkVelNext
        _ = Cv' * (1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          positivity
        _ ≤ Cv' * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hrecip (le_max_right _ _)
    have hvelNext' : ‖x (k + 1) - x k‖ ≤ Cv' * (1 / (k : ℝ)) := by
      simpa using hvelNext
    have hxy : ‖y k - x k‖ ≤ Cv' * (1 / (k : ℝ)) := hkDist.trans hvel
    have hstep : ‖x (k + 1) - y k‖ ≤ 2 * Cv' * (1 / (k : ℝ)) := by
      calc
        ‖x (k + 1) - y k‖ ≤ ‖x (k + 1) - x k‖ + ‖x k - y k‖ := by
          rw [show x (k + 1) - y k = (x (k + 1) - x k) + (x k - y k) by abel]
          exact norm_add_le _ _
        _ = ‖x (k + 1) - x k‖ + ‖y k - x k‖ := by
          rw [show ‖x k - y k‖ = ‖y k - x k‖ by exact norm_sub_rev _ _]
        _ ≤ Cv' * (1 / (k : ℝ)) + Cv' * (1 / (k : ℝ)) := add_le_add hvelNext' hxy
        _ = 2 * Cv' * (1 / (k : ℝ)) := by ring
    have hprod : (1 / s) * ‖x (k + 1) - y k‖ * ‖y k - x k‖ ≤
        (1 / s) * (2 * Cv' * Cv') * (1 / (k : ℝ)) ^ 2 := by
      have := mul_le_mul hstep hxy (norm_nonneg _) (by positivity : 0 ≤ 2 * Cv' * (1 / (k : ℝ)))
      nlinarith [show 0 ≤ 1 / s by positivity]
    have hcomp := rag_objective_comparison s f grad x y xStar hconvex hgrad_is_gradient hspos hx k
    have hgap : f (x k) - f xStar ≤ Cg' * (1 / (k : ℝ)) ^ 2 := by
      have := hkGap
      have hxnonneg : 0 ≤ f (x k) - f xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
      rw [Real.norm_eq_abs, abs_of_nonneg hxnonneg, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by norm_num) (sq_nonneg _))] at this
      have hpow : (1 / (k : ℝ)) ^ 2 = 1 / ((k : ℝ) ^ 2) := by
        field_simp
      rw [hpow]
      exact this
    have hmain : f (y k) - f xStar ≤
        (Cg' + (1 / s) * (2 * Cv' * Cv')) * (1 / (k : ℝ)) ^ 2 := by
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (hgap_nonneg k), Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hpow : (1 / (k : ℝ)) ^ 2 = 1 / ((k : ℝ) ^ 2) := by
      field_simp
    rw [← hpow]
    exact hmain
  · intro hαgt
    rcases hstrict hαgt with ⟨hxGapLittle, hxVelLittle, ⟨xLimit, hxLimitMin, hxWeak⟩⟩
    constructor
    · refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
      let δ : ℝ := min 1 (Real.sqrt (ε * s / 4))
      have hεs : 0 < ε * s / 4 := by positivity
      have hδpos : 0 < δ := by
        exact lt_min (by norm_num) (Real.sqrt_pos.2 hεs)
      have hδle : δ ≤ 1 := min_le_left _ _
      have hδsqrt : δ ≤ Real.sqrt (ε * s / 4) := min_le_right _ _
      have hδsq : δ ^ 2 ≤ ε * s / 4 := by
        have hsqrt : (Real.sqrt (ε * s / 4)) ^ 2 = ε * s / 4 := by
          rw [Real.sq_sqrt hεs.le]
        nlinarith [sq_nonneg (Real.sqrt (ε * s / 4) - δ)]
      have hδprod : (1 / s) * (2 * δ * δ) ≤ ε / 2 := by
        have hsne : s ≠ 0 := ne_of_gt hspos
        field_simp [hsne]
        nlinarith
      have hgapE := hxGapLittle.bound (half_pos hε)
      have hvelE := hxVelLittle.bound hδpos
      have hvelShiftE := (Filter.tendsto_add_atTop_nat 1).eventually hvelE
      filter_upwards [hgapE, hvelE, hvelShiftE, hdist,
        Filter.eventually_ge_atTop 1] with k hkGap hkVel hkVelNext hkDist hk
      have hkpos : 0 < (k : ℝ) := by positivity
      have hr : 0 ≤ 1 / (k : ℝ) := by positivity
      have hrNext : 0 ≤ 1 / (((k + 1 : ℕ) : ℝ)) := by positivity
      have hrecip : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
        apply one_div_le_one_div_of_le
        · positivity
        · exact_mod_cast (Nat.le_succ k)
      have hvel : ‖x k - x (k - 1)‖ ≤ δ * (1 / (k : ℝ)) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hkVel
      have hvelNextRaw : ‖x (k + 1) - x ((k + 1) - 1)‖ ≤
          δ * ‖1 / ((k + 1 : ℕ) : ℝ)‖ := by
        simpa using hkVelNext
      have hvelNext : ‖x (k + 1) - x ((k + 1) - 1)‖ ≤ δ * (1 / (k : ℝ)) := by
        calc
          ‖x (k + 1) - x ((k + 1) - 1)‖ ≤ δ * ‖1 / ((k + 1 : ℕ) : ℝ)‖ := hvelNextRaw
          _ = δ * (1 / ((k + 1 : ℕ) : ℝ)) := by
            rw [Real.norm_eq_abs, abs_of_nonneg hrNext]
          _ ≤ δ * (1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hrecip hδpos.le
      have hvelNext' : ‖x (k + 1) - x k‖ ≤ δ * (1 / (k : ℝ)) := by
        simpa using hvelNext
      have hxy : ‖y k - x k‖ ≤ δ * (1 / (k : ℝ)) := hkDist.trans hvel
      have hstep : ‖x (k + 1) - y k‖ ≤ 2 * δ * (1 / (k : ℝ)) := by
        calc
          ‖x (k + 1) - y k‖ ≤ ‖x (k + 1) - x k‖ + ‖x k - y k‖ := by
            rw [show x (k + 1) - y k = (x (k + 1) - x k) + (x k - y k) by abel]
            exact norm_add_le _ _
          _ = ‖x (k + 1) - x k‖ + ‖y k - x k‖ := by
            rw [show ‖x k - y k‖ = ‖y k - x k‖ by exact norm_sub_rev _ _]
          _ ≤ δ * (1 / (k : ℝ)) + δ * (1 / (k : ℝ)) := add_le_add hvelNext' hxy
          _ = 2 * δ * (1 / (k : ℝ)) := by ring
      have hprod : (1 / s) * ‖x (k + 1) - y k‖ * ‖y k - x k‖ ≤
          (ε / 2) * (1 / ((k : ℝ) ^ 2)) := by
        have hmul := mul_le_mul hstep hxy (norm_nonneg _)
          (by positivity : 0 ≤ 2 * δ * (1 / (k : ℝ)))
        have hscale := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / s)
        have hpow : (1 / (k : ℝ)) ^ 2 = 1 / ((k : ℝ) ^ 2) := by
          field_simp [ne_of_gt hkpos]
        rw [← hpow]
        nlinarith
      have hgap : f (x k) - f xStar ≤ (ε / 2) * (1 / ((k : ℝ) ^ 2)) := by
        have hxnonneg : 0 ≤ f (x k) - f xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
        rw [Real.norm_eq_abs, abs_of_nonneg hxnonneg, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)] at hkGap
        exact hkGap
      have hcomp := rag_objective_comparison s f grad x y xStar hconvex hgrad_is_gradient hspos hx k
      rw [Real.norm_eq_abs, abs_of_nonneg (hgap_nonneg k), Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      nlinarith
    · refine ⟨xLimit, hxLimitMin, ?_, hxWeak⟩
      have hvelZero : Filter.Tendsto (fun k : ℕ => ‖x k - x (k - 1)‖)
          Filter.atTop (nhds 0) := by
        exact hxVelLittle.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat
      have hyxNormZero : Filter.Tendsto (fun k : ℕ => ‖y k - x k‖)
          Filter.atTop (nhds 0) :=
        squeeze_zero' (Filter.Eventually.of_forall fun k => norm_nonneg _) hdist hvelZero
      apply (weakConvergence_sequence_iff_forall_tendsto_inner_right y xLimit).2
      intro u
      have hyxZero : Filter.Tendsto (fun k : ℕ => y k - x k) Filter.atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 hyxNormZero
      have hinnerZero : Filter.Tendsto (fun k : ℕ => inner ℝ (y k - x k) u)
          Filter.atTop (nhds 0) := by
        simpa using Filter.Tendsto.inner hyxZero
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => u) Filter.atTop (nhds u))
      have hxInner := (weakConvergence_sequence_iff_forall_tendsto_inner_right x xLimit).1 hxWeak u
      have hadd := hxInner.add hinnerZero
      have hid : (fun k : ℕ => inner ℝ (y k) u) =
          fun k => inner ℝ (x k) u + inner ℝ (y k - x k) u := by
        funext k
        calc
          inner ℝ (y k) u = inner ℝ (x k + (y k - x k)) u := by
            congr 1
            abel
          _ = inner ℝ (x k) u + inner ℝ (y k - x k) u := inner_add_left _ _ _
      rw [hid]
      simpa using hadd

/-- The RAG trajectory inherits the NAG objective-value and weak-limit conclusions. -/
theorem rag_inherits_nag_rates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (α s L : ℝ) (f : H → ℝ) (grad : H → H) (y w : ℕ → H) (xStar : H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hgrad : LipschitzWith L.toNNReal grad) (hmin : IsMinOn f Set.univ xStar)
    (hRAG : IsRAG α s f y w) (hw0 : w 0 = y 0 - s • gradient f (y 0))
    (hα : 3 ≤ α) (hLpos : 0 < L) (hspos : 0 < s) (hsL : s * L ≤ 1) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => f (y k) - f xStar)
      (fun k => 1 / ((k : ℝ) ^ 2)) ∧
    (α > 3 → Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => f (y k) - f xStar)
      (fun k => 1 / ((k : ℝ) ^ 2)) ∧
      ∃ (x : ℕ → H) (xLimit : H), IsNAG α s f x y ∧
        (∀ k, x (k + 1) = y k - s • gradient f (y k)) ∧ IsMinOn f Set.univ xLimit ∧
        Filter.Tendsto (fun k => toWeakSpace ℝ H (y k)) Filter.atTop
          (nhds (toWeakSpace ℝ H xLimit)) ∧
        Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
          (nhds (toWeakSpace ℝ H xLimit))) := by
  obtain ⟨x, hx, hNAG⟩ := (nag_rag_equivalence α s f y y w).2 hRAG
    (hgrad_is_gradient (y 0)).differentiableAt hw0 (fun h => by linarith)
  have hcanonical : gradient f = grad := by
    funext z
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hgrad_is_gradient z)).gradient
  have hx' : ∀ k, x (k + 1) = y k - s • grad (y k) := by
    simpa only [hcanonical] using hx
  obtain ⟨hO, hstrict⟩ := rag_rates_of_associated_nag α s L f grad x y xStar hconvex
    hgrad_is_gradient hgrad hmin hx' hα hLpos hspos hsL hNAG
  refine ⟨hO, fun hαgt => ?_⟩
  obtain ⟨ho, xLimit, hminLimit, hyWeak, hxWeak⟩ := hstrict hαgt
  exact ⟨ho, x, xLimit, hNAG, hx, hminLimit, hyWeak, hxWeak⟩

end ComparativeSupport
