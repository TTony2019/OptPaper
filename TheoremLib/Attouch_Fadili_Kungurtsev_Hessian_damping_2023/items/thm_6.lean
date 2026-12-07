import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_5
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_4
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_5
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_1
import Foundation.Differentiation.Gateaux
namespace AttouchFadiliKungurtsevHessianDamping2023

open Filter MeasureTheory Set
open scoped Topology

/-- Chain rule for the objective along an explicit trajectory. -/
theorem explicit_objective_path_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {gradf : H → H}
    {x dx : ℝ → H} {u : ℝ} (hgrad : HasGradientAt f (gradf (x u)) (x u))
    (hx : HasDerivAt x (dx u) u) :
    HasDerivAt (fun s : ℝ => f (x s)) (inner ℝ (gradf (x u)) (dx u)) u := by
  simpa only [Function.comp_apply, InnerProductSpace.toDual_apply_apply] using
    HasFDerivAt.comp_hasDerivAt (l := f) (f := x) u hgrad.hasFDerivAt hx

/-- A differentiable convex function lies above its tangent hyperplanes. -/
theorem explicit_convex_gradient_support {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℝ H] {f : H → ℝ} {gradf : H → H}
    (hconv : ConvexOn ℝ Set.univ f)
    (hdir : ∀ z v : H, HasDerivAt (fun s : ℝ => f (z + s • v))
      (inner ℝ (gradf z) v) 0) (x y : H) :
    f x - f y ≤ inner ℝ (gradf x) (x - y) := by
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap x y
  have hline : ConvexOn ℝ Set.univ (fun s : ℝ => f (x + s • (y - x))) := by
    simpa [line, Function.comp_def, AffineMap.lineMap_apply_module, sub_eq_add_neg,
      add_smul, one_smul, add_assoc, add_left_comm, add_comm] using hconv.comp_affineMap line
  have hslope := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one (hdir x (y - x))
  rw [slope] at hslope
  norm_num [vsub_eq_sub, sub_eq_add_neg, add_smul] at hslope
  simp only [inner_add_right, inner_neg_right] at hslope
  rw [inner_sub_right]
  linarith

/-- Positivity of the coefficient left after the epsilon-energy calculation. -/
private theorem explicit_epsilon_tail_coefficients (α β a ε t : ℝ)
    (hα : 3 < α) (hβ : 0 < β) (ha : 0 < a) (hε0 : 0 < ε)
    (hε : ε < α - 3)
    (hparam : β * (α - 2) ≤ a * (α - 3 - ε)) (hat : a ≤ t) :
    0 ≤ (α - 3 - ε) * t - β * (α - 2) := by
  have hcoeff : 0 ≤ α - 3 - ε := by linarith
  have htail : (α - 3 - ε) * a ≤ (α - 3 - ε) * t :=
    mul_le_mul_of_nonneg_left hat hcoeff
  linarith

/-- Derivative of the epsilon-modified auxiliary vector. -/
private theorem explicit_epsilon_v_deriv {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (α β ε t : ℝ) (gradf : H → H) (e de x dx ddx dgradf : ℝ → H)
    (z : H) (hx : HasDerivAt x (dx t) t) (hdx : HasDerivAt dx (ddx t) t)
    (hgrad : HasDerivAt (fun s => gradf (x s)) (dgradf t) t)
    (hdyn : ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t = 0)
    (ht : 0 < t) :
    HasDerivAt (fun s => (α - 1 - ε) • (x s - z) +
      s • (dx s + β • gradf (x s)))
      (-t • (1 - β / t) • gradf (x t) - t • explicitPerturbation β e de t - ε • dx t) t := by
  have hq : HasDerivAt (fun s => dx s + β • gradf (x s))
      (ddx t + β • dgradf t) t := hdx.add (hgrad.const_smul β)
  have hv := ((hx.sub_const z).const_smul (α - 1 - ε)).add ((hasDerivAt_id t).smul hq)
  have hddx : ddx t + β • dgradf t =
      -(α / t) • dx t - β • de t - gradf (x t) - e t := by
    calc
      ddx t + β • dgradf t =
          (ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t) -
            ((α / t) • dx t + β • de t + gradf (x t) + e t) := by module
      _ = -(α / t) • dx t - β • de t - gradf (x t) - e t := by rw [hdyn]; module
  convert hv using 1
  simp only [id_eq]
  rw [hddx]
  simp only [explicitPerturbation, smul_sub, smul_add, smul_smul]
  have hα : t * (α / t) = α := by field_simp [ht.ne']
  have hαneg : t * -(α / t) = -α := by rw [mul_neg, hα]
  have hgrad_coeff : -t * (1 - β / t) = β - t := by
    field_simp [ht.ne']
    ring
  rw [hαneg, hgrad_coeff]
  module

/-- The cancellation identity for the epsilon-modified finite-horizon energy. -/
private theorem explicit_epsilon_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (α β ε T u : ℝ) (f : H → ℝ) (gradf : H → H) (e de x dx : ℝ → H)
    (z : H) (hu : 0 < u)
    (hx : HasDerivAt x (dx u) u)
    (hobj : HasDerivAt (fun s => f (x s))
      (inner ℝ (gradf (x u)) (dx u)) u)
    (hv : HasDerivAt
      (fun s => (α - 1 - ε) • (x s - z) + s • (dx s + β • gradf (x s)))
      (-u • (1 - β / u) • gradf (x u) - u • explicitPerturbation β e de u - ε • dx u) u)
    (hqcont : Continuous (fun s => s * inner ℝ
      ((α - 1 - ε) • (x s - z) + s • (dx s + β • gradf (x s)))
      (explicitPerturbation β e de s))) :
    HasDerivAt
      (fun s => ((s ^ 2 - β * s) + ε * β * s) * (f (x s) - f z) +
        ‖(α - 1 - ε) • (x s - z) + s • (dx s + β • gradf (x s))‖ ^ 2 / 2 +
        ε * (α - 1 - ε) * ‖x s - z‖ ^ 2 / 2 -
          ∫ r in s..T, r * inner ℝ
            ((α - 1 - ε) • (x r - z) + r • (dx r + β • gradf (x r)))
            (explicitPerturbation β e de r))
      ((2 * u - β + ε * β) * (f (x u) - f z) -
        (α - 1 - ε) * u * (1 - β / u) * inner ℝ (gradf (x u)) (x u - z) -
        β * (u ^ 2 - β * u) * ‖gradf (x u)‖ ^ 2 - ε * u * ‖dx u‖ ^ 2) u := by
  let V : ℝ → H := fun s => (α - 1 - ε) • (x s - z) +
    s • (dx s + β • gradf (x s))
  let q : ℝ → ℝ := fun s => s * inner ℝ (V s) (explicitPerturbation β e de s)
  have hdelta : HasDerivAt (fun s : ℝ => (s ^ 2 - β * s) + ε * β * s)
      (2 * u - β + ε * β) u := by
    convert (((hasDerivAt_pow 2 u).sub ((hasDerivAt_const (x := u) (c := β)).mul
      (hasDerivAt_id u))).add ((hasDerivAt_const (x := u) (c := ε * β)).mul
        (hasDerivAt_id u))) using 1 <;> ring
  have hgap : HasDerivAt (fun s : ℝ => f (x s) - f z)
      (inner ℝ (gradf (x u)) (dx u)) u := hobj.sub_const _
  have hfirst := hdelta.mul hgap
  have hv' : HasDerivAt V
      (-u • (1 - β / u) • gradf (x u) - u • explicitPerturbation β e de u - ε • dx u) u := by
    simpa [V] using hv
  have hsecond := hv'.norm_sq.div_const 2
  have hxdiff : HasDerivAt (fun s : ℝ => x s - z) (dx u) u := hx.sub_const z
  have hdist := (hxdiff.norm_sq.const_mul (ε * (α - 1 - ε) / 2))
  have hq : Continuous q := by simpa [q, V] using hqcont
  have hthird : HasDerivAt (fun s : ℝ => - ∫ r in s..T, q r) (q u) u := by
    simpa using (intervalIntegral.integral_hasDerivAt_left
      (hq.intervalIntegrable u T) (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).neg
  have henergy_eq :
      (fun s => ((s ^ 2 - β * s) + ε * β * s) * (f (x s) - f z) +
        ‖(α - 1 - ε) • (x s - z) + s • (dx s + β • gradf (x s))‖ ^ 2 / 2 +
        ε * (α - 1 - ε) * ‖x s - z‖ ^ 2 / 2 -
          ∫ r in s..T, r * inner ℝ
            ((α - 1 - ε) • (x r - z) + r • (dx r + β • gradf (x r)))
            (explicitPerturbation β e de r)) =
      (fun s => ((s ^ 2 - β * s) + ε * β * s) * (f (x s) - f z) +
        ‖V s‖ ^ 2 / 2 + ε * (α - 1 - ε) * ‖x s - z‖ ^ 2 / 2 -
          ∫ r in s..T, q r) := by
    funext s
    rfl
  rw [henergy_eq]
  convert hfirst.add hsecond |>.add hdist |>.add hthird using 1
  · ext s
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  · simp only [V, q, explicitPerturbation, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hu.ne']
    simp only [starRingEnd_apply, star_trivial]
    rw [real_inner_comm (x u) (gradf (x u)), real_inner_comm z (gradf (x u)),
      real_inner_comm (dx u) (gradf (x u))]
    ring

/-- Convex support turns the epsilon-energy identity into a descent inequality. -/
private theorem explicit_epsilon_energy_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (α β ε u : ℝ) (E : ℝ → ℝ) (gap support : ℝ) (g d : H)
    (hα : 3 < α) (hβ : 0 < β) (hu : 0 < u) (hε : ε < α - 3)
    (hgap : 0 ≤ gap) (hsupport : gap ≤ support)
    (hweight : 0 ≤ 1 - β / u)
    (hcoeff : 0 ≤ (α - 3 - ε) * u - β * (α - 2))
    (hE : HasDerivAt E ((2 * u - β + ε * β) * gap -
      (α - 1 - ε) * u * (1 - β / u) * support -
      β * (u ^ 2 - β * u) * ‖g‖ ^ 2 - ε * u * ‖d‖ ^ 2) u) :
    deriv E u + ((α - 3 - ε) * u - β * (α - 2)) * gap +
      β * (u ^ 2 - β * u) * ‖g‖ ^ 2 + ε * u * ‖d‖ ^ 2 ≤ 0 := by
  have hA : 0 ≤ (α - 1 - ε) * u * (1 - β / u) := by
    have : 0 ≤ α - 1 - ε := by linarith
    positivity
  have hsuppmul : (α - 1 - ε) * u * (1 - β / u) * gap ≤
      (α - 1 - ε) * u * (1 - β / u) * support :=
    mul_le_mul_of_nonneg_left hsupport hA
  have halgebra : (α - 1 - ε) * u * (1 - β / u) - (2 * u - β + ε * β) =
      (α - 3 - ε) * u - β * (α - 2) := by
    field_simp [hu.ne']
    ring
  rw [hE.deriv]
  nlinarith

/-- Integrating-factor derivative for the scalar anchor argument in Theorem 3.3. -/
private theorem explicit_anchor_integrating_factor_hasDerivAt (q qDot : ℝ → ℝ)
    (p l t : ℝ) (hp : p ≠ 0) (ht : 0 < t)
    (hDeriv : HasDerivAt q (qDot t) t) :
    HasDerivAt (fun s => s ^ p * (q s - l))
      (p * t ^ (p - 1) * ((q t + t / p * qDot t) - l)) t := by
  have hpow : t ^ p = t * t ^ (p - 1) := by
    calc
      t ^ p = t ^ ((p - 1) + 1) := by congr 1; ring
      _ = t ^ (p - 1) * t := Real.rpow_add_one ht.ne' (p - 1)
      _ = t * t ^ (p - 1) := by ring
  convert (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).mul
    (hDeriv.sub (hasDerivAt_const t l)) using 1
  all_goals simp only [Pi.sub_apply]
  all_goals rw [hpow]
  all_goals field_simp [hp, ht.ne']
  all_goals ring

/-- A tail estimate obtained by applying monotonicity to two integrating factors. -/
private theorem explicit_anchor_tail_abs_bound (q qDot : ℝ → ℝ) (p l T δ : ℝ)
    (hp : 0 < p) (hT : 0 < T) (hDeriv : ∀ s ≥ T, HasDerivAt q (qDot s) s)
    (hTail : ∀ s, T ≤ s → |(q s + s / p * qDot s) - l| < δ) (hδ : 0 ≤ δ) :
    ∀ t, T ≤ t → |q t - l| ≤ |T ^ p * (q T - l)| / t ^ p + δ := by
  let H : ℝ → ℝ := fun s => s ^ p * (q s - l)
  let U : ℝ → ℝ := fun s => H s - δ * s ^ p
  let V : ℝ → ℝ := fun s => H s + δ * s ^ p
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hH : ∀ s, T ≤ s → HasDerivAt H
      (p * s ^ (p - 1) * ((q s + s / p * qDot s) - l)) s := by
    intro s hs
    simpa [H] using explicit_anchor_integrating_factor_hasDerivAt q qDot p l s hp0
      (hT.trans_le hs) (hDeriv s hs)
  have hUderiv : ∀ s, T < s → deriv U s =
      p * s ^ (p - 1) * (((q s + s / p * qDot s) - l) - δ) := by
    intro s hs
    have hs0 : 0 < s := lt_trans hT hs
    change deriv (fun x => H x - δ * x ^ p) s = _
    convert ((hH s hs.le).sub (HasDerivAt.const_mul δ
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs0.ne')))).deriv using 1 <;> ring
  have hVderiv : ∀ s, T < s → deriv V s =
      p * s ^ (p - 1) * (((q s + s / p * qDot s) - l) + δ) := by
    intro s hs
    have hs0 : 0 < s := lt_trans hT hs
    change deriv (fun x => H x + δ * x ^ p) s = _
    convert ((hH s hs.le).add (HasDerivAt.const_mul δ
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hs0.ne')))).deriv using 1 <;> ring
  have hUcont : ContinuousOn U (Set.Ici T) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hT hs
    exact ((hH s hs).sub (HasDerivAt.const_mul δ
      (Real.hasDerivAt_rpow_const (Or.inl hs0.ne')))).continuousAt.continuousWithinAt
  have hVcont : ContinuousOn V (Set.Ici T) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hT hs
    exact ((hH s hs).add (HasDerivAt.const_mul δ
      (Real.hasDerivAt_rpow_const (Or.inl hs0.ne')))).continuousAt.continuousWithinAt
  have hUdiff : DifferentiableOn ℝ U (interior (Set.Ici T)) := by
    intro s hs
    have hsT : T < s := by simpa [interior_Ici] using hs
    have hs0 : 0 < s := lt_trans hT hsT
    exact ((hH s hsT.le).sub (HasDerivAt.const_mul δ
      (Real.hasDerivAt_rpow_const (Or.inl hs0.ne')))).differentiableAt.differentiableWithinAt
  have hVdiff : DifferentiableOn ℝ V (interior (Set.Ici T)) := by
    intro s hs
    have hsT : T < s := by simpa [interior_Ici] using hs
    have hs0 : 0 < s := lt_trans hT hsT
    exact ((hH s hsT.le).add (HasDerivAt.const_mul δ
      (Real.hasDerivAt_rpow_const (Or.inl hs0.ne')))).differentiableAt.differentiableWithinAt
  have hUneg : ∀ s ∈ interior (Set.Ici T), deriv U s ≤ 0 := by
    intro s hs
    have hsT : T < s := by simpa [interior_Ici] using hs
    have hs0 : 0 < s := lt_trans hT hsT
    rw [hUderiv s hsT]
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg hp.le (Real.rpow_pos_of_pos hs0 _).le
    · exact sub_nonpos.mpr (le_of_lt (abs_lt.mp (hTail s hsT.le)).2)
  have hVpos : ∀ s ∈ interior (Set.Ici T), 0 ≤ deriv V s := by
    intro s hs
    have hsT : T < s := by simpa [interior_Ici] using hs
    have hs0 : 0 < s := lt_trans hT hsT
    rw [hVderiv s hsT]
    apply mul_nonneg
    · exact mul_nonneg hp.le (Real.rpow_pos_of_pos hs0 _).le
    · linarith [((abs_lt.mp (hTail s hsT.le)).1)]
  have hU := antitoneOn_of_deriv_nonpos (convex_Ici T) hUcont hUdiff hUneg
  have hV := monotoneOn_of_deriv_nonneg (convex_Ici T) hVcont hVdiff hVpos
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le hT ht
  have htpow : 0 < t ^ p := Real.rpow_pos_of_pos ht0 p
  have hTpow : 0 < T ^ p := Real.rpow_pos_of_pos hT p
  have hpow_le : T ^ p ≤ t ^ p := Real.rpow_le_rpow hT.le ht hp.le
  have hu := hU (show T ∈ Set.Ici T by simp) (show t ∈ Set.Ici T by exact ht) ht
  have hv := hV (show T ∈ Set.Ici T by simp) (show t ∈ Set.Ici T by exact ht) ht
  dsimp [U, V, H] at hu hv ⊢
  have hup : t ^ p * (q t - l) ≤ T ^ p * (q T - l) + δ * (t ^ p - T ^ p) := by linarith
  have hlo : T ^ p * (q T - l) - δ * (t ^ p - T ^ p) ≤ t ^ p * (q t - l) := by linarith
  apply abs_le.2
  constructor
  · have hnum : -( |T ^ p * (q T - l)| + δ * t ^ p) ≤ t ^ p * (q t - l) := by
      calc
        -( |T ^ p * (q T - l)| + δ * t ^ p) ≤ T ^ p * (q T - l) - δ * (t ^ p - T ^ p) := by
          calc
            -( |T ^ p * (q T - l)| + δ * t ^ p) = -|T ^ p * (q T - l)| - δ * t ^ p := by ring
            _ ≤ T ^ p * (q T - l) - δ * t ^ p := by gcongr; exact neg_abs_le _
            _ ≤ T ^ p * (q T - l) - δ * t ^ p + δ * T ^ p := by linarith [mul_nonneg hδ hTpow.le]
            _ = T ^ p * (q T - l) - δ * (t ^ p - T ^ p) := by ring
        _ ≤ t ^ p * (q t - l) := hlo
    calc
      -(|T ^ p * (q T - l)| / t ^ p + δ) = -( |T ^ p * (q T - l)| + δ * t ^ p) / t ^ p := by field_simp
      _ ≤ (t ^ p * (q t - l)) / t ^ p := (div_le_div_iff_of_pos_right htpow).2 hnum
      _ = q t - l := by field_simp
  · have hnum : t ^ p * (q t - l) ≤ |T ^ p * (q T - l)| + δ * t ^ p := by
      calc
        t ^ p * (q t - l) ≤ T ^ p * (q T - l) + δ * (t ^ p - T ^ p) := hup
        _ ≤ |T ^ p * (q T - l)| + δ * t ^ p := by nlinarith [le_abs_self (T ^ p * (q T - l)), hpow_le]
    calc
      q t - l = (t ^ p * (q t - l)) / t ^ p := by field_simp
      _ ≤ (|T ^ p * (q T - l)| + δ * t ^ p) / t ^ p := (div_le_div_iff_of_pos_right htpow).2 hnum
      _ = |T ^ p * (q T - l)| / t ^ p + δ := by field_simp

/-- Convergence of the scalar quantity from convergence of its anchor combination. -/
private theorem explicit_anchor_convergence (q qDot : ℝ → ℝ) (α a : ℝ)
    (hα : 1 < α) (hDeriv : ∀ t ≥ a, HasDerivAt q (qDot t) t)
    (hAnchor : ∃ l : ℝ, Filter.Tendsto (fun t => q t + t / (α - 1) * qDot t)
      Filter.atTop (nhds l)) :
    ∃ l : ℝ, Filter.Tendsto q Filter.atTop (nhds l) := by
  rcases hAnchor with ⟨l, hAnchor⟩
  let p : ℝ := α - 1
  have hp : 0 < p := by dsimp [p]; linarith
  refine ⟨l, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 hAnchor δ hδ
  let T : ℝ := max T₀ (max 1 a)
  have hT : 0 < T := zero_lt_one.trans_le ((le_max_left 1 a).trans (le_max_right _ _))
  have hTail : ∀ s, T ≤ s → |(q s + s / p * qDot s) - l| < δ := by
    intro s hs
    have hs₀ : T₀ ≤ s := le_trans (le_max_left _ _) hs
    simpa [p, Real.dist_eq] using hT₀ s hs₀
  have hbound := explicit_anchor_tail_abs_bound q qDot p l T δ hp hT
    (fun s hs => hDeriv s ((le_max_right 1 a).trans ((le_max_right T₀ _).trans hs))) hTail hδ.le
  have hzero : Filter.Tendsto (fun t : ℝ => |T ^ p * (q T - l)| / t ^ p)
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hp)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hzero δ hδ
  refine ⟨max T T₁, fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have htT₁ : T₁ ≤ t := le_trans (le_max_right _ _) ht
  have hsmall : |T ^ p * (q T - l)| / t ^ p < δ := by
    simpa [Real.dist_eq, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hT htT) p)] using hT₁ t htT₁
  rw [Real.dist_eq]
  calc
    |q t - l| ≤ |T ^ p * (q T - l)| / t ^ p + δ := hbound t htT
    _ < δ + δ := by linarith
    _ = ε := by dsimp [δ]; ring

/-- Sequence-level Opial, specialized to real time parameters. -/
private theorem explicit_opial_for_time_sequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Set H) (hS : S.Nonempty) (x : ℝ → H)
    (hdist : ∀ z ∈ S, ∃ l : ℝ, Filter.Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ z, (∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop Filter.atTop ∧
      ∀ v : H, Filter.Tendsto (fun n ↦ inner ℝ (x (u n)) v) Filter.atTop
        (nhds (inner ℝ z v))) → z ∈ S)
    (τ : ℕ → ℝ) (hτ : Filter.Tendsto τ Filter.atTop Filter.atTop) :
    ∃ z ∈ S, Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ n))) Filter.atTop
      (nhds (toWeakSpace ℝ H z)) := by
  refine opial_lemma hS (fun n ↦ x (τ n)) ?_ ?_
  · intro z hz
    rcases hdist z hz with ⟨l, hl⟩
    exact ⟨l, by simpa [Function.comp_def] using hl.comp hτ⟩
  · intro z hz
    rcases hz.exists_subseq_tendsto with ⟨φ, hφ, hφweak⟩
    let ψ : ℕ → ℝ := τ ∘ φ
    have hψ : Filter.Tendsto ψ Filter.atTop Filter.atTop := by
      simpa [ψ, Function.comp_def] using hτ.comp hφ.tendsto_atTop
    have hψweak : ∀ v : H, Filter.Tendsto (fun n ↦ inner ℝ (x (ψ n)) v)
        Filter.atTop (nhds (inner ℝ z v)) := by
      simpa [ψ, Function.comp_def] using
        (weakConvergence_iff_forall_tendsto_inner_right (fun n ↦ x (τ (φ n))) z).1 hφweak
    exact hcluster z ⟨ψ, hψ, hψweak⟩

private theorem explicit_real_tendsto_atTop_of_all_divergent_sequences {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop →
      Filter.Tendsto (f ∘ t) Filter.atTop (nhds a)) :
    Filter.Tendsto f Filter.atTop (nhds a) := by
  by_contra hf
  rw [Metric.tendsto_atTop] at hf
  push Not at hf
  rcases hf with ⟨ε, hε, hbad⟩
  choose s hs_ge hs_bad using hbad
  let t : ℕ → ℝ := fun n ↦ s n
  have ht : Filter.Tendsto t Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine ⟨N, fun n hn ↦ le_trans (le_trans hN (Nat.cast_le.2 hn)) (hs_ge n)⟩
  have hconv := h t ht
  rw [Metric.tendsto_atTop] at hconv
  rcases hconv ε hε with ⟨N, hN⟩
  exact (not_lt_of_ge (hs_bad N)) (by simpa [Function.comp, t] using hN N le_rfl)

private theorem explicit_interleave_tendsto_atTop (t : ℕ → ℝ)
    (ht : Filter.Tendsto t Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ if Even n then ((n / 2 : ℕ) : ℝ) else t (n / 2))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro R
  obtain ⟨N, hN⟩ := exists_nat_ge R
  rcases (Filter.eventually_atTop.1 (ht.eventually (Filter.eventually_ge_atTop R))) with ⟨M, hM⟩
  refine ⟨2 * max N M, ?_⟩
  intro k hk
  have hdiv : max N M ≤ k / 2 := by omega
  by_cases he : Even k
  · simp [he]
    exact le_trans hN (Nat.cast_le.2 (le_trans (le_max_left _ _) hdiv))
  · simp [he]
    exact hM _ (le_trans (le_max_right _ _) hdiv)

/-- A local continuous-time wrapper around the imported sequence Opial lemma. -/
private theorem explicit_continuous_opial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : ℝ → H) (S : Set H)
    (hS : S.Nonempty) (hdist : ∀ z ∈ S, ∃ l,
      Filter.Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ z, (∃ tₙ : ℕ → ℝ, Filter.Tendsto tₙ Filter.atTop Filter.atTop ∧
      ∀ y : H, Filter.Tendsto (fun n ↦ inner ℝ (x (tₙ n)) y) Filter.atTop
        (nhds (inner ℝ z y))) → z ∈ S) :
    ∃ z ∈ S, ∀ y, Filter.Tendsto (fun t ↦ inner ℝ (x t) y) Filter.atTop
      (nhds (inner ℝ z y)) := by
  have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  obtain ⟨z, hzS, hz_nat⟩ := explicit_opial_for_time_sequence S hS x hdist hcluster
    (fun n : ℕ ↦ (n : ℝ)) hnat
  have hall : ∀ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) Filter.atTop
        (nhds (toWeakSpace ℝ H z)) := by
    intro t ht
    let q : ℕ → ℝ := fun n ↦ if Even n then ((n / 2 : ℕ) : ℝ) else t (n / 2)
    have hq : Filter.Tendsto q Filter.atTop Filter.atTop := by
      simpa [q] using explicit_interleave_tendsto_atTop t ht
    obtain ⟨w, hwS, hqweak⟩ := explicit_opial_for_time_sequence S hS x hdist hcluster q hq
    have hEven : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun N ↦ ⟨N, fun n hn ↦ by omega⟩
    have hOdd : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun N ↦ ⟨N, fun n hn ↦ by omega⟩
    have hq_even : ∀ n : ℕ, q (2 * n) = (n : ℝ) := by
      intro n
      simp only [q, if_pos (even_two_mul n)]
      norm_cast
      omega
    have hq_odd : ∀ n : ℕ, q (2 * n + 1) = t n := by
      intro n
      simp only [q, if_neg (Nat.not_even_two_mul_add_one n)]
      congr 1
      omega
    have hnat_w : Filter.Tendsto (fun n : ℕ ↦ toWeakSpace ℝ H (x (n : ℝ)))
        Filter.atTop (nhds (toWeakSpace ℝ H w)) := by
      convert hqweak.comp hEven using 1
      ext n
      simp [Function.comp, hq_even]
    have hzw : z = w := (toWeakSpace ℝ H).injective (tendsto_nhds_unique hz_nat hnat_w)
    have ht_w : Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) Filter.atTop
        (nhds (toWeakSpace ℝ H w)) := by
      convert hqweak.comp hOdd using 1
      ext n
      simp [Function.comp, hq_odd]
    simpa [hzw] using ht_w
  refine ⟨z, hzS, ?_⟩
  intro y
  apply explicit_real_tendsto_atTop_of_all_divergent_sequences
  intro t ht
  exact (weakConvergence_iff_forall_tendsto_inner_right (fun n ↦ x (t n)) z).1 (hall t ht) y

private theorem tail_primitive_deriv {a t : ℝ} {m : ℝ → ℝ} (ht : a ≤ t)
    (hcont : ContinuousOn m (Ici a)) (htcont : ContinuousAt m t)
    (hmeas : StronglyMeasurableAtFilter m (𝓝 t) volume) :
    HasDerivAt (fun u => ∫ s in a..u, m s) (m t) t := by
  have hi : IntervalIntegrable m volume a t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hcont.mono Icc_subset_Ici_self
  exact intervalIntegral.integral_hasDerivAt_right hi hmeas htcont

private theorem tail_primitive_le {a t : ℝ} {m : ℝ → ℝ} (ht : a ≤ t)
    (hm : IntegrableOn m (Ici a)) (hm0 : ∀ u ≥ a, 0 ≤ m u) :
    (∫ s in a..t, m s) ≤ ∫ s in Ici a, m s := by
  rw [intervalIntegral.integral_of_le ht]
  apply setIntegral_mono_set hm
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact hm0 s hs
  · exact Eventually.of_forall fun s hs => hs.1.le

private theorem tail_antitone_of_hasDerivAt_nonpos {a : ℝ} {p d : ℝ → ℝ}
    (hderiv : ∀ t ≥ a, HasDerivAt p (d t) t) (hle : ∀ t ≥ a, d t ≤ 0) :
    AntitoneOn p (Ici a) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici a)
  · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (hderiv t ht.le).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hderiv t ht.le).deriv]
    exact hle t ht.le

private theorem explicit_anchor_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {α β t : ℝ} {f : H → ℝ} {gradf : H → H}
    {x dx e de : ℝ → H} {z : H} (ht : 0 < t)
    (hx : HasDerivAt x (dx t) t)
    (hobj : HasDerivAt (fun s => f (x s)) (inner ℝ (gradf (x t)) (dx t)) t)
    (hV : HasDerivAt (fun s => (α - 1) • (x s - z) +
      s • (dx s + β • gradf (x s)))
      (-t • (1 - β / t) • gradf (x t) - t • explicitPerturbation β e de t) t) :
    HasDerivAt (fun s => inner ℝ ((α - 1) • (x s - z) +
        s • (dx s + β • gradf (x s))) (x s - z) -
      (α - 1) * (‖x s - z‖ ^ 2 / 2) - β * (s * (f (x s) - f z)))
      (t * ‖dx t‖ ^ 2 - β * (f (x t) - f z) -
        (t - β) * inner ℝ (gradf (x t)) (x t - z) -
        t * inner ℝ (explicitPerturbation β e de t) (x t - z)) t := by
  have hr := hx.sub_const z
  have hgap := (hasDerivAt_id t).mul (hobj.sub_const (f z))
  convert ((hV.inner ℝ hr).sub ((hr.norm_sq.div_const 2).const_mul (α - 1))).sub
    (hgap.const_mul β) using 1
  simp only [id_eq, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  field_simp [ht.ne']
  ring

/-- Theorem 3.3: weak convergence of explicit trajectories to a minimizer. -/
theorem theorem_3_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α β : ℝ) (f : H → ℝ) (gradf : H → H) (e de x : ℝ → H)
    (hα : 3 < α) (hβ : 0 < β) (hf_C2 : ContDiff ℝ 2 f) (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (hconvex : ConvexOn ℝ Set.univ f) (hmin : ∃ z, ∀ w, f z ≤ f w) (ht₀ : 0 < t₀)
    (htrajectory : ∃ dx ddx dgradf : ℝ → H, ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt x (dx t) (Set.Ici t₀) t ∧
      HasDerivWithinAt dx (ddx t) (Set.Ici t₀) t ∧
      HasDerivWithinAt (fun s => gradf (x s)) (dgradf t) (Set.Ici t₀) t ∧
      ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t = 0)
    (heDeriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt e (de t) (Set.Ici t₀) t)
    (hde_cont : ContinuousOn de (Set.Ici t₀))
    (he : MeasureTheory.IntegrableOn (fun t => t * ‖e t‖) (Set.Ici t₀))
    (hde : MeasureTheory.IntegrableOn (fun t => t * ‖de t‖) (Set.Ici t₀)) :
    ∃ xstar, xstar ∈ minimizers f ∧ Filter.Tendsto (fun t => toWeakSpace ℝ H (x t)) Filter.atTop
      (nhds (toWeakSpace ℝ H xstar)) := by
  rcases htrajectory with ⟨dx, ddx, dgradf, hpath⟩
  obtain ⟨xstar, hxstar_le⟩ := hmin
  have hbdd : BddBelow (Set.range f) := ⟨f xstar, by rintro _ ⟨w, rfl⟩; exact hxstar_le w⟩
  have hxstar : xstar ∈ minimizers f :=
    le_antisymm (le_csInf (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hxstar_le w))
      (csInf_le hbdd (Set.mem_range_self _))
  have hmin_eq : f xstar = sInf (Set.range f) := by
    simpa [minimizers] using hxstar
  have hminimizer : ∀ z ∈ minimizers f, ∀ w, f z ≤ f w := by
    intro z hz w
    exact (show f z = sInf (Set.range f) from hz).le.trans
      (csInf_le hbdd (Set.mem_range_self w))
  rcases theorem_3_2 t₀ α β f gradf e de x dx hα hβ hf_C2 hgradf hconvex
      ⟨xstar, hxstar_le⟩ ht₀ ⟨ddx, dgradf, hpath⟩ heDeriv hde_cont he hde with
    ⟨hrate, _, _, hsupport_int, hdx_sq, hvelocity⟩
  have hx_deriv u (hu : t₀ < u) : HasDerivAt x (dx u) u :=
    (hpath u hu.le).1.hasDerivAt (Ici_mem_nhds hu)
  have hdx_deriv u (hu : t₀ < u) : HasDerivAt dx (ddx u) u :=
    (hpath u hu.le).2.1.hasDerivAt (Ici_mem_nhds hu)
  have hgrad_path_deriv u (hu : t₀ < u) :
      HasDerivAt (fun s => gradf (x s)) (dgradf u) u :=
    (hpath u hu.le).2.2.1.hasDerivAt (Ici_mem_nhds hu)
  have hobjective_deriv : ∀ u : ℝ, t₀ < u →
      HasDerivAt (fun s : ℝ => f (x s))
        (inner ℝ (gradf (x u)) (dx u)) u := by
    intro u hu
    exact explicit_objective_path_deriv (hgradf (x u)) (hx_deriv u hu)
  have hdirectional : ∀ z v : H,
      HasDerivAt (fun s : ℝ => f (z + s • v)) (inner ℝ (gradf z) v) 0 := by
    intro z v
    have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      convert (hasDerivAt_const (x := (0 : ℝ)) (c := z)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1 <;> simp
    convert explicit_objective_path_deriv
      (x := fun s : ℝ => z + s • v) (dx := fun _ => v)
      (hgradf (z + (0 : ℝ) • v)) hline using 1 <;> simp
  have hsupport : ∀ z : H, z ∈ minimizers f → ∀ t : ℝ,
      f (x t) - f z ≤ inner ℝ (gradf (x t)) (x t - z) := by
    intro z _ t
    exact explicit_convex_gradient_support hconvex hdirectional (x t) z
  have hrate_zero : Filter.Tendsto (fun t : ℝ => f (x t) - f xstar)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := hrate (ε / 2) (by linarith)
    refine ⟨max T 1, fun t ht ↦ ?_⟩
    have htT : T ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have hsq : 1 ≤ t ^ 2 := by nlinarith
    have hbound := hT t htT
    rw [← hmin_eq] at hbound
    rw [dist_zero_right]
    rw [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at hbound
    have habs : |f (x t) - f xstar| ≤ t ^ 2 * |f (x t) - f xstar| := by
      calc
        |f (x t) - f xstar| = 1 * |f (x t) - f xstar| := (one_mul _).symm
        _ ≤ t ^ 2 * |f (x t) - f xstar| :=
          mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
    nlinarith [habs.trans hbound]
  have hcluster : ∀ z, (∃ tₙ : ℕ → ℝ, Filter.Tendsto tₙ Filter.atTop Filter.atTop ∧
      ∀ y : H, Filter.Tendsto (fun n ↦ inner ℝ (x (tₙ n)) y) Filter.atTop
        (nhds (inner ℝ z y))) → z ∈ minimizers f := by
    intro z hz
    rcases hz with ⟨u, hu, hcoord⟩
    have hfx : Filter.Tendsto (fun n : ℕ => f (x (u n))) Filter.atTop
        (nhds (f xstar)) := by
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
        (hrate_zero.comp hu).add (tendsto_const_nhds : Filter.Tendsto
          (fun _ : ℕ => f xstar) Filter.atTop (nhds (f xstar)))
    have hinner : Filter.Tendsto (fun n : ℕ =>
        inner ℝ (gradf z) (z - x (u n))) Filter.atTop (nhds 0) := by
      have hcoord' := hcoord (gradf z)
      have hsub := (tendsto_const_nhds : Filter.Tendsto
        (fun _ : ℕ => inner ℝ z (gradf z)) Filter.atTop
          (nhds (inner ℝ z (gradf z)))).sub hcoord'
      convert hsub using 1
      funext n
      rw [inner_sub_right, real_inner_comm z (gradf z), real_inner_comm (gradf z) (x (u n))]
      simp
    have hupper : Filter.Tendsto (fun n : ℕ => f (x (u n)) +
        inner ℝ (gradf z) (z - x (u n))) Filter.atTop (nhds (f xstar)) := by
      simpa using hfx.add hinner
    have hle : f z ≤ f xstar := ge_of_tendsto hupper (Filter.Eventually.of_forall (fun n ↦ by
      have hs := explicit_convex_gradient_support hconvex hdirectional z (x (u n))
      linarith))
    have hge : f xstar ≤ f z := hxstar_le z
    rw [minimizers, ← hmin_eq]
    exact le_antisymm hle hge
  have hdist : ∀ z ∈ minimizers f, ∃ l : ℝ,
      Filter.Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l) := by
    intro z hz
    let r (t : ℝ) := x t - z
    let h (t : ℝ) := ‖r t‖ ^ 2 / 2
    let gap (t : ℝ) := f (x t) - f z
    let S (t : ℝ) := inner ℝ (gradf (x t)) (r t)
    let V (t : ℝ) := (α - 1) • r t + t • (dx t + β • gradf (x t))
    -- Subtract the weighted objective gap to cancel the gradient-velocity term.
    let P (t : ℝ) := inner ℝ (V t) (r t) - (α - 1) * h t - β * (t * gap t)
    let dP (t : ℝ) := t * ‖dx t‖ ^ 2 - β * gap t - (t - β) * S t -
      t * inner ℝ (explicitPerturbation β e de t) (r t)
    let m (t : ℝ) := t * ‖dx t‖ ^ 2 + t * ‖e t‖ + β * (t * ‖de t‖)
    have hgap0 t : 0 ≤ gap t := sub_nonneg.mpr (hminimizer z hz (x t))
    have hS t : gap t ≤ S t := hsupport z hz t
    have hzval : f z = sInf (Set.range f) := hz
    obtain ⟨b, hb⟩ := eventually_atTop.mp
      (hvelocity.eventually_lt_const (show (0 : ℝ) < 1 by norm_num))
    let a : ℝ := max b (max (t₀ + 1) (max β 1))
    have hb_a : b ≤ a := le_max_left _ _
    have ha₀ : t₀ < a := by
      have := (le_max_left (t₀ + 1) (max β 1)).trans (le_max_right b _)
      linarith
    have haβ : β ≤ a :=
      (le_max_left β 1).trans ((le_max_right _ _).trans (le_max_right _ _))
    have ha1 : 1 ≤ a :=
      (le_max_right β 1).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hPderiv t (ht : a ≤ t) : HasDerivAt P (dP t) t := by
      have hu := ha₀.trans_le ht
      have ht0 := ht₀.trans hu
      have hv := explicit_epsilon_v_deriv α β 0 t gradf e de x dx ddx dgradf z
        (hx_deriv t hu) (hdx_deriv t hu) (hgrad_path_deriv t hu)
        (hpath t hu.le).2.2.2 ht0
      apply explicit_anchor_energy_deriv ht0 (hx_deriv t hu) (hobjective_deriv t hu)
      simpa only [sub_zero, zero_smul] using hv
    have hPexpand t : P t = (α - 1) * h t + t * inner ℝ (dx t) (r t) +
        β * (t * S t) - β * (t * gap t) := by
      simp only [P, V, S, h, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have hP_lower t (ht : a ≤ t) : ‖r t‖ - 1 ≤ P t := by
      have ht0 := ht₀.trans (ha₀.trans_le ht)
      have hs := (abs_real_inner_le_norm (dx t) (r t))
      have hs' : -(‖r t‖) ≤ t * inner ℝ (dx t) (r t) := by
        have hh := mul_le_mul_of_nonneg_left ((neg_le_of_abs_le hs)) ht0.le
        have hspeed := mul_le_mul_of_nonneg_right (hb t (hb_a.trans ht)).le (norm_nonneg (r t))
        linarith only [hh, hspeed]
      have hg := mul_le_mul_of_nonneg_left (hS t) (mul_nonneg hβ.le ht0.le)
      have hcoef := mul_nonneg (show 0 ≤ α - 3 by linarith) (sq_nonneg ‖r t‖)
      rw [hPexpand]
      dsimp [h]
      nlinarith only [hs', hg, hcoef, sq_nonneg (‖r t‖ - 1)]
    have hm_int : IntegrableOn m (Ici a) :=
      ((hdx_sq.add he).add (hde.const_mul β)).mono_set (Ici_subset_Ici.mpr ha₀.le)
    have hm0 t (ht : a ≤ t) : 0 ≤ m t := by
      have ht0 := ht₀.le.trans (ha₀.le.trans ht)
      dsimp [m]
      positivity
    have hm_cont : ∀ t ∈ Ioi t₀, ContinuousAt m t := by
      intro t ht
      change t₀ < t at ht
      have hec := (heDeriv t ht.le).continuousWithinAt.continuousAt (Ici_mem_nhds ht)
      have hdec := (hde_cont t ht.le).continuousAt (Ici_mem_nhds ht)
      exact ((continuousAt_id.mul ((hdx_deriv t ht).continuousAt.norm.pow 2)).add
        (continuousAt_id.mul hec.norm)).add (continuousAt_const.mul (continuousAt_id.mul hdec.norm))
    have hMderiv t (ht : a ≤ t) :
        HasDerivAt (fun u => ∫ s in a..u, m s) (m t) t := by
      have hu := ha₀.trans_le ht
      exact tail_primitive_deriv ht
        (fun u hu => (hm_cont u (ha₀.trans_le hu)).continuousWithinAt) (hm_cont t hu)
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hm_cont t hu)
    have hdP_upper t (ht : a ≤ t) : dP t ≤ m t * (1 + ‖r t‖) := by
      have ht0 := ht₀.trans (ha₀.trans_le ht)
      have herr : ‖explicitPerturbation β e de t‖ ≤ ‖e t‖ + β * ‖de t‖ := by
        calc
          _ ≤ ‖e t‖ + ‖β • de t‖ := norm_add_le _ _
          _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      have hin := (neg_le_of_abs_le (abs_real_inner_le_norm
        (explicitPerturbation β e de t) (r t))).trans' (neg_le_neg
          (mul_le_mul_of_nonneg_right herr (norm_nonneg _)))
      have hin' := mul_le_mul_of_nonneg_left hin ht0.le
      have hsub := mul_nonneg (sub_nonneg.mpr (haβ.trans ht)) ((hgap0 t).trans (hS t))
      have hgap := mul_nonneg hβ.le (hgap0 t)
      have hdx := mul_nonneg (mul_nonneg ht0.le (sq_nonneg ‖dx t‖)) (norm_nonneg (r t))
      have he' := mul_nonneg ht0.le (norm_nonneg (e t))
      have hde' := mul_nonneg (mul_nonneg hβ.le ht0.le) (norm_nonneg (de t))
      dsimp [dP, m]
      linarith only [hin', hsub, hgap, hdx, he', hde']
    let M (t : ℝ) := ∫ s in a..t, m s
    -- The lower bound on P controls the distance in the perturbation term.
    have hlog : AntitoneOn (fun t => Real.log (P t + 2) - M t) (Ici a) := by
      have hpos t (ht : a ≤ t) : 0 < P t + 2 := by
        linarith [hP_lower t ht, norm_nonneg (r t)]
      apply tail_antitone_of_hasDerivAt_nonpos
        (d := fun t => dP t / (P t + 2) - m t)
      · intro t ht
        exact (((hPderiv t ht).add_const 2).log (hpos t ht).ne').sub (hMderiv t ht)
      · intro t ht
        apply sub_nonpos.mpr
        apply (div_le_iff₀ (hpos t ht)).mpr
        exact (hdP_upper t ht).trans (mul_le_mul_of_nonneg_left
          (by linarith [hP_lower t ht]) (hm0 t ht))
    let B := Real.exp (Real.log (P a + 2) + ∫ s in Ici a, m s)
    have hB t (ht : a ≤ t) : ‖r t‖ ≤ B := by
      have hlog' := hlog (mem_Ici.mpr (le_refl a)) (mem_Ici.mpr ht) ht
      simp only [M, intervalIntegral.integral_same, sub_zero] at hlog'
      have hle : Real.log (P t + 2) ≤ Real.log (P a + 2) + ∫ s in Ici a, m s := by
        linarith [tail_primitive_le ht hm_int hm0]
      have hh := Real.exp_le_exp.mpr hle
      rw [Real.exp_log (by linarith [hP_lower t ht, norm_nonneg (r t)])] at hh
      dsimp [B]
      linarith [hP_lower t ht]
    let G (t : ℝ) := P (max a t) - (1 + B) * M (max a t)
    have hG_ray : AntitoneOn (fun t => P t - (1 + B) * M t) (Ici a) := by
      apply tail_antitone_of_hasDerivAt_nonpos
        (d := fun t => dP t - (1 + B) * m t)
      · intro t ht
        exact (hPderiv t ht).sub ((hMderiv t ht).const_mul (1 + B))
      · intro t ht
        have hle := mul_le_mul_of_nonneg_left (add_le_add_left (hB t ht) 1) (hm0 t ht)
        linarith only [hdP_upper t ht, hle]
    have hG : Antitone G := fun t u htu =>
      hG_ray (mem_Ici.mpr (le_max_left a t)) (mem_Ici.mpr (le_max_left a u))
        (max_le_max_left a htu)
    have hG_lower : BddBelow (range G) := by
      refine ⟨-1 - (1 + B) * (∫ s in Ici a, m s), ?_⟩
      rintro _ ⟨t, rfl⟩
      have ht : a ≤ max a t := le_max_left _ _
      have hle := mul_le_mul_of_nonneg_left (tail_primitive_le ht hm_int hm0)
        (show 0 ≤ 1 + B by dsimp [B]; positivity)
      dsimp [G, M]
      linarith only [hle, hP_lower (max a t) ht, norm_nonneg (r (max a t))]
    have hMlim : Tendsto M atTop (𝓝 (∫ s in Ioi a, m s)) :=
      intervalIntegral_tendsto_integral_Ioi a (hm_int.mono_set Ioi_subset_Ici_self) tendsto_id
    have hPlim : ∃ L : ℝ, Tendsto P atTop (𝓝 L) := by
      refine ⟨_, ((tendsto_atTop_ciInf hG hG_lower).add
        ((tendsto_const_nhds (x := 1 + B)).mul hMlim)).congr' ?_⟩
      filter_upwards [eventually_ge_atTop a] with t ht
      simp [G, max_eq_right ht]
    let I (t : ℝ) := ∫ s in a..t, S s
    have hScont : ∀ t ∈ Ioi t₀, ContinuousAt S t := by
      intro t ht
      exact (hgrad_path_deriv t ht).continuousAt.inner ((hx_deriv t ht).sub_const z).continuousAt
    have hIderiv t (ht : a ≤ t) : HasDerivAt I (S t) t := by
      have hu := ha₀.trans_le ht
      exact tail_primitive_deriv ht
        (fun u hu => (hScont u (ha₀.trans_le hu)).continuousWithinAt) (hScont t hu)
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hScont t hu)
    have hS_int : IntegrableOn S (Ici a) := by
      have hw : IntegrableOn (fun s => s * S s) (Ici a) :=
        (hsupport_int z hz).mono_set (Ici_subset_Ici.mpr ha₀.le)
      have hcont : ContinuousOn S (Ici a) :=
        fun u hu => (hScont u (ha₀.trans_le hu)).continuousWithinAt
      refine hw.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg ((hgap0 t).trans (hS t))]
      exact le_mul_of_one_le_left ((hgap0 t).trans (hS t)) (ha1.trans ht)
    have hIlim : Tendsto I atTop (𝓝 (∫ s in Ioi a, S s)) :=
      intervalIntegral_tendsto_integral_Ioi a (hS_int.mono_set Ioi_subset_Ici_self) tendsto_id
    have htgap : Tendsto (fun t => t * gap t) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT⟩ := hrate (ε / 2) (by linarith)
      refine ⟨max T 1, fun t ht => ?_⟩
      have ht1 := (le_max_right T 1).trans ht
      have hbound := hT t ((le_max_left T 1).trans ht)
      rw [← hzval, abs_of_nonneg (mul_nonneg (sq_nonneg t) (hgap0 t))] at hbound
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (zero_le_one.trans ht1) (hgap0 t))]
      nlinarith only [hbound, hε, mul_nonneg (sub_nonneg.mpr ht1)
        (mul_nonneg (zero_le_one.trans ht1) (hgap0 t))]
    -- Integrating the support term lets the scalar convergence lemma recover the distance.
    let q (t : ℝ) := (α - 1) * h t + ((α - 1) * β) * I t
    let qDot (t : ℝ) := (α - 1) * inner ℝ (dx t) (r t) + ((α - 1) * β) * S t
    have hq t (ht : a ≤ t) : HasDerivAt q (qDot t) t := by
      have hh := ((hx_deriv t (ha₀.trans_le ht)).sub_const z).norm_sq.div_const 2
      have hh' : HasDerivAt h (inner ℝ (dx t) (r t)) t := by
        convert hh using 1
        rw [real_inner_comm (r t) (dx t)]
        ring
      exact (hh'.const_mul (α - 1)).add ((hIderiv t ht).const_mul ((α - 1) * β))
    obtain ⟨L, hL⟩ := hPlim
    have hA : ∃ l : ℝ, Tendsto (fun t => q t + t / (α - 1) * qDot t) atTop (𝓝 l) := by
      refine ⟨_, (hL.add ((tendsto_const_nhds (x := β)).mul htgap) |>.add
        ((tendsto_const_nhds (x := (α - 1) * β)).mul hIlim)).congr'
        (Eventually.of_forall fun t => ?_)⟩
      rw [hPexpand]
      dsimp [q, qDot]
      field_simp [show α - 1 ≠ 0 by linarith]
      ring
    obtain ⟨l, hl⟩ := explicit_anchor_convergence q qDot α a (by linarith) hq hA
    have hhlim : Tendsto h atTop
        (𝓝 ((l - ((α - 1) * β) * (∫ s in Ioi a, S s)) / (α - 1))) := by
      refine ((hl.sub (tendsto_const_nhds.mul hIlim)).div_const (α - 1)).congr'
        (Eventually.of_forall fun t => ?_)
      dsimp [q]
      field_simp [show α - 1 ≠ 0 by linarith]
      ring
    refine ⟨_, ((Real.continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.mul hhlim : Tendsto (fun t => 2 * h t) atTop _)).congr'
      (Eventually.of_forall fun t => ?_)⟩
    change √(2 * h t) = ‖r t‖
    rw [show 2 * h t = ‖r t‖ ^ 2 by dsimp [h]; ring, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨z, hz, hweak⟩ := explicit_continuous_opial x (minimizers f) ⟨xstar, hxstar⟩
    hdist hcluster
  refine ⟨z, hz, ?_⟩
  have hinj : Function.Injective (topDualPairing ℝ H).flip := by
    intro u v huv
    have h := LinearMap.congr_fun huv (InnerProductSpace.toDual ℝ H (u - v))
    change inner ℝ (u - v) u = inner ℝ (u - v) v at h
    have hself : inner ℝ (u - v) (u - v) = 0 := by rw [inner_sub_right, h, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ hinj).mpr
  intro g
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective g
  change Tendsto (fun t => inner ℝ y (x t)) atTop (𝓝 (inner ℝ y z))
  simpa only [real_inner_comm y] using hweak y
end AttouchFadiliKungurtsevHessianDamping2023
