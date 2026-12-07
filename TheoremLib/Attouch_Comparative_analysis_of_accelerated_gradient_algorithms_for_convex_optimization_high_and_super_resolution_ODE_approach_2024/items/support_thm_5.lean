import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_def_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_def_2

/-! Namespaced reuse of the verified thm_5 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


/-- A differentiable global minimizer has vanishing represented gradient. -/
theorem rag_grad_eq_zero_at_minimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (xStar : H)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hmin : IsMinOn f Set.univ xStar) : grad xStar = 0 := by
  have hlocal : IsLocalMin f xStar := hmin.isLocalMin Filter.univ_mem
  have hderiv : innerSL ℝ (grad xStar) = 0 :=
    hlocal.hasFDerivAt_eq_zero (hgrad_is_gradient xStar)
  have hnorm : ‖grad xStar‖ ^ 2 = 0 := by
    simpa using DFunLike.congr_fun hderiv (grad xStar)
  exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hnorm)

/-- The square of the positive RAG time step recovers the original step size. -/
theorem rag_sqrt_sq (s : ℝ) (hs : 0 ≤ s) : Real.sqrt s ^ 2 = s := by
  simpa [pow_two] using Real.sq_sqrt hs

/-- Unpack the RAG recurrence at a positive index. -/
theorem rag_step_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α s : ℝ) (f : H → ℝ) (y w : ℕ → H) (hRAG : IsRAG α s f y w)
    (k : ℕ) (hk : 1 ≤ k) :
    w k = y k - s • gradient f (y k) ∧
      y (k + 1) = w k + (1 - α / ((k + 1 : ℕ) : ℝ)) • (w k - w (k - 1)) :=
  (hRAG k hk).2

/-- The objective gap from a global minimizer is nonnegative. -/
theorem rag_objective_gap_nonneg {H : Type*} (f : H → ℝ) (x xStar : H)
    (hmin : IsMinOn f Set.univ xStar) : 0 ≤ f x - f xStar := by
  exact sub_nonneg.mpr (hmin (Set.mem_univ x))

/-- The RAG energy is nonnegative whenever its objective coefficient is nonnegative. -/
theorem rag_energy_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α h : ℝ) (f : H → ℝ) (y : ℕ → H) (xStar : H) (k : ℕ)
    (hcoeff : 0 ≤ h ^ 2 * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1))
    (hgap : 0 ≤ f (y k) - f xStar) : 0 ≤ ragEnergy α h f y xStar k := by
  unfold ragEnergy
  positivity

/-- A differentiable convex function lies above every represented tangent plane. -/
private theorem rag_convex_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (a b : H) : f b + inner ℝ (grad b) (a - b) ≤ f a := by
  by_cases hab : a = b
  · subst a
    simp
  let line : ℝ → H := fun t => t • (a - b) + b
  have hline_zero : line 0 = b := by
    simp [line]
  have hline_one : line 1 = a := by
    simp [line]
  have hline_deriv : HasDerivAt line (a - b) 0 := by
    simpa [line] using ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const (a - b)).add_const b
  have hphi_convex : ConvexOn ℝ Set.univ (f ∘ line) := by
    rw [show line = AffineMap.lineMap b a by
      funext t
      simp [line, AffineMap.lineMap_apply]]
    simpa using hconvex.comp_affineMap (AffineMap.lineMap b a)
  have hphi_deriv : HasDerivAt (f ∘ line) (inner ℝ (grad b) (a - b)) 0 := by
    have hb_deriv : HasFDerivAt f (innerSL ℝ (grad b)) (line 0) := by
      simpa [hline_zero] using hgrad_is_gradient b
    have hcomp := hb_deriv.comp 0 hline_deriv
    convert hcomp.hasDerivAt using 1
    all_goals simp
  have hslope := hphi_convex.le_slope_of_hasDerivAt
    (Set.mem_univ 0) (Set.mem_univ 1) (by norm_num) hphi_deriv
  have hslope' : inner ℝ (grad b) (a - b) ≤ f a - f b := by
    simpa [slope, Function.comp_def, hline_zero, hline_one] using hslope
  linarith

/-- The standard descent estimate, proved locally to keep the item import DAG fixed. -/
private theorem rag_descent_lemma {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (L : ℝ)
    (hLpos : 0 < L)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hgrad : LipschitzWith L.toNNReal grad) (x y : H) :
    f y ≤ f x + inner ℝ (grad x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let phi : ℝ → H := fun t => AffineMap.lineMap x y t
  let r : ℝ → ℝ := fun t =>
    f (phi t) - f x - t * inner ℝ (grad x) (y - x) -
      (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hr0 : r 0 = 0 := by simp [r, phi]
  have hline_f (t0 : ℝ) : HasDerivAt (fun t : ℝ => f (phi t))
      (inner ℝ (grad (phi t0)) (y - x)) t0 := by
    have hline : HasDerivAt phi (y - x) t0 := by
      simpa [phi] using AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t0)
    have hcomp := (hgrad_is_gradient (phi t0)).comp_hasDerivAt t0 hline
    simpa using hcomp
  have hr_deriv (t : ℝ) : HasDerivAt r
      (inner ℝ (grad (phi t) - grad x) (y - x) - L * t * ‖y - x‖ ^ 2) t := by
    have h1 := hline_f t
    have h2 : HasDerivAt (fun _ : ℝ => f x) 0 t := hasDerivAt_const t (f x)
    have h3 : HasDerivAt (fun u : ℝ => u * inner ℝ (grad x) (y - x))
        (inner ℝ (grad x) (y - x)) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (grad x) (y - x))
    have h4 : HasDerivAt (fun u : ℝ => (L / 2) * u ^ 2 * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have hu : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
      convert (hu.const_mul (L / 2)).mul_const (‖y - x‖ ^ 2) using 1
      all_goals ring
    simpa [r, sub_sub, inner_sub_left] using ((h1.sub h2).sub h3).sub h4
  have hr_diff (t : ℝ) : DifferentiableAt ℝ r t := (hr_deriv t).differentiableAt
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun t =>
    (hr_diff t).continuousAt
  have hr_deriv_nonpos {t : ℝ} (ht : 0 < t) :
      inner ℝ (grad (phi t) - grad x) (y - x) - L * t * ‖y - x‖ ^ 2 ≤ 0 := by
    have h_cauchy := real_inner_le_norm (grad (phi t) - grad x) (y - x)
    have h_lip : ‖grad (phi t) - grad x‖ ≤ L * ‖phi t - x‖ := by
      simpa [Real.toNNReal_of_nonneg hLpos.le] using hgrad.norm_sub_le (phi t) x
    have h_norm_phi : ‖phi t - x‖ = t * ‖y - x‖ := by
      have hdist : dist x (AffineMap.lineMap x y t) = ‖t‖ * dist x y :=
        dist_left_lineMap x y t
      simpa [phi, dist_eq_norm, norm_sub_rev, abs_of_pos ht, mul_comm] using hdist
    have h_inner_bound : inner ℝ (grad (phi t) - grad x) (y - x) ≤
        L * t * ‖y - x‖ ^ 2 := by
      calc
        inner ℝ (grad (phi t) - grad x) (y - x) ≤
            ‖grad (phi t) - grad x‖ * ‖y - x‖ := h_cauchy
        _ ≤ (L * ‖phi t - x‖) * ‖y - x‖ := by
          nlinarith [h_lip, norm_nonneg (y - x)]
        _ = L * t * ‖y - x‖ ^ 2 := by rw [h_norm_phi]; ring
    linarith
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope r (by norm_num : (0 : ℝ) < 1)
    hr_cont.continuousOn (fun t _ => (hr_diff t).differentiableWithinAt)
  have h_deriv_c : deriv r c =
      inner ℝ (grad (phi c) - grad x) (y - x) - L * c * ‖y - x‖ ^ 2 :=
    (hr_deriv c).deriv
  have h_deriv_c_nonpos : deriv r c ≤ 0 := by rw [h_deriv_c]; exact hr_deriv_nonpos hc.1
  rw [show (1 : ℝ) - 0 = 1 by norm_num, div_one, hr0, sub_zero] at hc_eq
  have hr1_nonpos : r 1 ≤ 0 := by linarith
  simp [r, phi] at hr1_nonpos
  linarith

/-- The strengthened supporting-plane inequality for a smooth convex function. -/
private theorem rag_smooth_convex_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (L : ℝ)
    (hLpos : 0 < L) (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hgrad : LipschitzWith L.toNNReal grad) (a b : H) :
    f b + inner ℝ (grad b) (a - b) + (1 / (2 * L)) * ‖grad a - grad b‖ ^ 2 ≤ f a := by
  let d : H := grad a - grad b
  let u : H := a - (1 / L) • d
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hu_sub : u - a = -(1 / L) • d := by
    simp [u]
  have hu_sub_b : u - b = (a - b) - (1 / L) • d := by
    simp [u]
    module
  have hdes := rag_descent_lemma f grad L hLpos hgrad_is_gradient hgrad a u
  have hsup := rag_convex_support f grad hconvex hgrad_is_gradient u b
  have hdes' : f u ≤ f a - (1 / L) * inner ℝ (grad a) d +
      (L / 2) * (1 / L) ^ 2 * ‖d‖ ^ 2 := by
    rw [hu_sub] at hdes
    rw [inner_smul_right] at hdes
    have hnorm : ‖-(1 / L) • d‖ ^ 2 = (1 / L) ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_smul]
      rw [Real.norm_eq_abs]
      have habs : |-(1 / L)| = 1 / L := by
        rw [abs_neg, abs_of_pos (one_div_pos.mpr hLpos)]
      rw [habs]
      ring
    rw [hnorm] at hdes
    linarith
  have hsup' : f b + inner ℝ (grad b) (a - b) -
      (1 / L) * inner ℝ (grad b) d ≤ f u := by
    rw [hu_sub_b] at hsup
    rw [inner_sub_right, inner_smul_right] at hsup
    linarith
  have hd : inner ℝ (grad a) d - inner ℝ (grad b) d = ‖d‖ ^ 2 := by
    rw [← inner_sub_left]
    change inner ℝ d d = ‖d‖ ^ 2
    exact real_inner_self_eq_norm_sq d
  have hscalar : (L / 2) * (1 / L) ^ 2 = 1 / (2 * L) := by
    field_simp
  rw [hscalar] at hdes'
  change f b + inner ℝ (grad b) (a - b) + (1 / (2 * L)) * ‖d‖ ^ 2 ≤ f a
  have hco : 1 / L = 2 * (1 / (2 * L)) := by
    field_simp
  have hmult : (1 / L) * inner ℝ (grad a) d - (1 / L) * inner ℝ (grad b) d =
      (1 / L) * ‖d‖ ^ 2 := by
    rw [← mul_sub, hd]
  have hcoefnorm : (1 / L) * ‖d‖ ^ 2 =
      2 * ((1 / (2 * L)) * ‖d‖ ^ 2) := by
    rw [hco]
    ring
  linarith

/-- The quadratic gradient remainder in the RAG energy admits a square completion. -/
private theorem rag_R_complete_square {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (α s L h : ℝ) (k : ℕ) (X Y : H)
    (hLne : L ≠ 0) (hh_sq : h ^ 2 = s) :
    h ^ 2 / (2 * L) * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) * ‖Y - X‖ ^ 2 +
      h ^ 4 / 2 * ((k : ℝ) + 1) * (3 * (k : ℝ) + 7 - 2 * α) * ‖Y‖ ^ 2 -
      h ^ 3 * ((k : ℝ) + 1) *
        inner ℝ Y ((-h * ((k : ℝ) + 2 - α)) • X +
          (h * (2 * (k : ℝ) + 4 - α)) • Y) =
    h ^ 2 / (2 * L) * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) *
        ‖(Y - X) - (s * L) • Y‖ ^ 2 +
      h ^ 4 * ((k : ℝ) + 1) / 2 *
        ((k : ℝ) * (1 - s * L) + s * L * (α - 2) + 3 - 2 * α) * ‖Y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (Y - X),
    ← real_inner_self_eq_norm_sq ((Y - X) - (s * L) • Y),
    ← real_inner_self_eq_norm_sq Y]
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp only [starRingEnd_apply]
  rw [real_inner_comm X Y]
  rw [hh_sq]
  field_simp [hLne]
  simp only [star_trivial]
  have hh_four : h ^ 4 = s ^ 2 := by rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, hh_sq]
  rw [hh_four]
  ring

/-- Recover a consecutive trajectory difference from its discrete velocity. -/
private theorem rag_y_sub_eq_hsmul_velocity {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (h : ℝ) (y : ℕ → H) (hh : h ≠ 0) (k : ℕ) :
    y (k + 1) - y k = h • discreteVelocity h y k := by
  unfold discreteVelocity
  rw [smul_smul, mul_inv_cancel₀ hh, one_smul]

/-- A division-free form of the RAG velocity recurrence. -/
private theorem rag_velocity_recurrence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (α s h : ℝ) (f : H → ℝ) (y w : ℕ → H)
    (hh_sq : h ^ 2 = s) (hh : h ≠ 0) (hRAG : IsRAG α s f y w)
    (k : ℕ) (hk : 2 ≤ k) :
    ((k : ℝ) + 1) • (discreteVelocity h y k + h • gradient f (y k)) -
        ((k : ℝ) + 1 - α) •
          (discreteVelocity h y (k - 1) + h • gradient f (y (k - 1))) =
      (-h * ((k : ℝ) + 1 - α)) • gradient f (y k) := by
  obtain ⟨hwk, hyk⟩ := (hRAG k (by omega)).2
  obtain ⟨hwkm, hykm⟩ := (hRAG (k - 1) (by omega)).2
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [hwk, hwkm] at hyk
  rw [← hh_sq] at hyk
  have hvk := rag_y_sub_eq_hsmul_velocity h y hh k
  have hvkm := rag_y_sub_eq_hsmul_velocity h y hh (k - 1)
  have hrec :
      h • discreteVelocity h y k =
        -h ^ 2 • gradient f (y k) + (1 - α / ((k : ℝ) + 1)) •
          (h • discreteVelocity h y (k - 1) -
            h ^ 2 • (gradient f (y k) - gradient f (y (k - 1)))) := by
    have hvkm' : y k - y (k - 1) = h • discreteVelocity h y (k - 1) := by
      have hkpos : 1 ≤ k := by omega
      simpa [Nat.sub_add_cancel hkpos] using hvkm
    calc
      h • discreteVelocity h y k = y (k + 1) - y k := hvk.symm
      _ = -h ^ 2 • gradient f (y k) + (1 - α / ((k : ℝ) + 1)) •
          ((y k - y (k - 1)) - h ^ 2 • (gradient f (y k) - gradient f (y (k - 1)))) := by
            rw [hyk]
            module
      _ = _ := by rw [hvkm']
  have hscaled := congrArg (fun z : H => h⁻¹ • z) hrec
  simp only [smul_sub, smul_add, smul_smul] at hscaled
  rw [inv_mul_cancel₀ hh] at hscaled
  simp only [one_smul] at hscaled
  have hcoef0 : ((k : ℝ) + 1) * (h⁻¹ * -h ^ 2) = -h * ((k : ℝ) + 1) := by
    field_simp [hh]
  have hcoef1 : ((k : ℝ) + 1) * (h⁻¹ * ((1 - α / ((k : ℝ) + 1)) * h)) =
      (k : ℝ) + 1 - α := by
    field_simp [hh, hk1]
  have hcoef2 : ((k : ℝ) + 1) * (h⁻¹ * ((1 - α / ((k : ℝ) + 1)) * h ^ 2)) =
      h * ((k : ℝ) + 1 - α) := by
    field_simp [hh, hk1]
  rw [hscaled]
  simp only [smul_sub, smul_add, smul_smul]
  rw [hcoef0, hcoef1, hcoef2]
  module

/-- The auxiliary vector in the RAG energy has an explicit one-step increment. -/
private theorem rag_z_increment {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (α s h : ℝ) (f : H → ℝ) (y w : ℕ → H)
    (xStar : H)
    (hh_sq : h ^ 2 = s) (hh : h ≠ 0) (hRAG : IsRAG α s f y w)
    (k : ℕ) (hk : 1 ≤ k) :
    ((α - 1) • (y (k + 2) - xStar) +
        (h * ((k + 1 : ℕ) + 2 - α : ℝ)) •
          (discreteVelocity h y (k + 1) + h • gradient f (y (k + 1)))) -
      ((α - 1) • (y (k + 1) - xStar) +
        (h * ((k : ℝ) + 2 - α)) •
          (discreteVelocity h y k + h • gradient f (y k))) =
      (-(h ^ 2 * ((k : ℝ) + 1))) • gradient f (y (k + 1)) := by
  have hdiff := rag_y_sub_eq_hsmul_velocity h y hh (k + 1)
  have hrec := rag_velocity_recurrence α s h f y w hh_sq hh hRAG (k + 1) (by omega)
  norm_num at hrec ⊢
  calc
    _ = (α - 1) • (y (k + 2) - y (k + 1)) +
        (h * (↑k + 1 + 2 - α)) •
          (discreteVelocity h y (k + 1) + h • gradient f (y (k + 1))) -
        (h * (↑k + 2 - α)) • (discreteVelocity h y k + h • gradient f (y k)) := by module
    _ = _ := by
      rw [show y (k + 2) - y (k + 1) = h • discreteVelocity h y (k + 1) by
        convert hdiff using 1]
      have hrec' :
          (h * (↑k + 1 + 1)) •
              (discreteVelocity h y (k + 1) + h • gradient f (y (k + 1))) -
            (h * (↑k + 1 + 1 - α)) •
              (discreteVelocity h y k + h • gradient f (y k)) =
            (-(h ^ 2 * (↑k + 1 + 1 - α))) • gradient f (y (k + 1)) := by
        calc
          _ = h • ((↑k + 1 + 1) •
              (discreteVelocity h y (k + 1) + h • gradient f (y (k + 1))) -
            (↑k + 1 + 1 - α) • (discreteVelocity h y k + h • gradient f (y k))) := by
              module
          _ = _ := by
            have hsmul := congrArg (fun z : H => h • z) hrec
            convert hsmul using 1 <;> module
      rw [show (α - 1) • (h • discreteVelocity h y (k + 1)) +
          (h * (↑k + 1 + 2 - α)) •
            (discreteVelocity h y (k + 1) + h • gradient f (y (k + 1))) -
          (h * (↑k + 2 - α)) • (discreteVelocity h y k + h • gradient f (y k)) =
          (h * (↑k + 1 + 1)) •
            (discreteVelocity h y (k + 1) + h • gradient f (y (k + 1))) -
          (h * (↑k + 1 + 1 - α)) •
            (discreteVelocity h y k + h • gradient f (y k)) -
          (h ^ 2 * (α - 1)) • gradient f (y (k + 1)) by module]
      rw [hrec']
      module

/-- Polarized form of the difference of two squared Hilbert norms. -/
private theorem rag_half_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (p q : H) :
    (1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * ‖q‖ ^ 2 =
      inner ℝ (p - q) p - (1 / 2 : ℝ) * ‖p - q‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq p, ← real_inner_self_eq_norm_sq q,
    ← real_inner_self_eq_norm_sq (p - q)]
  rw [inner_sub_left, inner_sub_right, inner_sub_left, inner_sub_left]
  rw [real_inner_comm p q]
  ring

/-- The exact decomposition of a consecutive RAG energy difference. -/
private theorem rag_energy_difference {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (α h : ℝ) (f : H → ℝ)
    (y : ℕ → H) (xStar : H) (k : ℕ) :
    ragEnergy α h f y xStar (k + 1) - ragEnergy α h f y xStar k =
      h ^ 2 * (((k + 1 : ℕ) : ℝ) + 2 - α) * (((k + 1 : ℕ) : ℝ) + 1) *
          (f (y (k + 1)) - f xStar) -
        h ^ 2 * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) * (f (y k) - f xStar) +
      ((1 / 2 : ℝ) * ‖(α - 1) • (y (k + 2) - xStar) +
          (h * (((k + 1 : ℕ) : ℝ) + 2 - α)) •
            (discreteVelocity h y (k + 1) + h • gradient f (y (k + 1)))‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(α - 1) • (y (k + 1) - xStar) +
          (h * ((k : ℝ) + 2 - α)) •
            (discreteVelocity h y k + h • gradient f (y k))‖ ^ 2) := by
  unfold ragEnergy
  norm_num [Nat.add_assoc]
  ring

/-- The energy-tail threshold makes both coefficients in the square completion
nonnegative. -/
private theorem rag_tail_coeff_nonneg (α s L : ℝ) (k : ℕ)
    (hα : 3 ≤ α) (hs : 0 < s) (hL : 0 < L) (hsL : s * L < 1)
    (hk : Nat.ceil ((2 * α - 3 + s * L * (2 - α)) / (1 - s * L)) ≤ k) :
    0 ≤ (k : ℝ) + 2 - α ∧
      0 ≤ (k : ℝ) * (1 - s * L) + s * L * (α - 2) + 3 - 2 * α := by
  have hq : 0 < 1 - s * L := sub_pos.mpr hsL
  have hqSL : 0 < s * L := mul_pos hs hL
  have hk' : (2 * α - 3 + s * L * (2 - α)) / (1 - s * L) ≤ (k : ℝ) := by
    have hkceil : (Nat.ceil ((2 * α - 3 + s * L * (2 - α)) / (1 - s * L)) : ℝ) ≤ k := by
      exact_mod_cast hk
    exact (Nat.le_ceil _).trans hkceil
  have hmain : 2 * α - 3 + s * L * (2 - α) ≤ (k : ℝ) * (1 - s * L) :=
    (div_le_iff₀ hq).mp hk'
  constructor <;> nlinarith

/-- Nonnegativity of the quadratic remainder on the energy tail. -/
private theorem rag_remainder_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (α s L h : ℝ) (k : ℕ) (X Y : H)
    (hh_sq : h ^ 2 = s) (hα : 3 ≤ α) (hs : 0 < s) (hL : 0 < L)
    (hsL : s * L < 1)
    (hk : Nat.ceil ((2 * α - 3 + s * L * (2 - α)) / (1 - s * L)) ≤ k) :
    0 ≤ h ^ 2 / (2 * L) * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) * ‖Y - X‖ ^ 2 +
      h ^ 4 / 2 * ((k : ℝ) + 1) * (3 * (k : ℝ) + 7 - 2 * α) * ‖Y‖ ^ 2 -
        h ^ 3 * ((k : ℝ) + 1) *
          inner ℝ Y ((-h * ((k : ℝ) + 2 - α)) • X +
            (h * (2 * (k : ℝ) + 4 - α)) • Y) := by
  have hLne : L ≠ 0 := ne_of_gt hL
  have htail := rag_tail_coeff_nonneg α s L k hα hs hL hsL hk
  rw [rag_R_complete_square α s L h k X Y hLne hh_sq]
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hhalfL : 0 ≤ 1 / (2 * L) := by positivity
  have hdiv : 0 ≤ h ^ 2 / (2 * L) := by positivity
  have hk1 : 0 ≤ (k : ℝ) + 1 := by positivity
  have hfour : 0 ≤ h ^ 4 := by positivity
  have hfirst : 0 ≤ h ^ 2 / (2 * L) * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) *
      ‖(Y - X) - (s * L) • Y‖ ^ 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hdiv htail.1) hk1) (sq_nonneg _)
  have hsecond : 0 ≤ h ^ 4 * ((k : ℝ) + 1) / 2 *
      ((k : ℝ) * (1 - s * L) + s * L * (α - 2) + 3 - 2 * α) * ‖Y‖ ^ 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hfour hk1) (by norm_num)) htail.2)
      (sq_nonneg _)
  exact add_nonneg hfirst hsecond

/-- On a sufficiently large tail, the completed-square remainder controls the
weighted squared norm of its second argument. -/
private theorem rag_remainder_gradient_lower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (α s L h : ℝ) (k : ℕ) (X Y : H)
    (hh_sq : h ^ 2 = s) (hLpos : 0 < L) (hsL : s * L < 1)
    (hkcoef : 0 ≤ (k : ℝ) + 2 - α)
    (hlarge : 2 * |s * L * (α - 2) + 3 - 2 * α| ≤
      (k : ℝ) * (1 - s * L)) :
    h ^ 4 * (1 - s * L) / 4 * (k : ℝ) ^ 2 * ‖Y‖ ^ 2 ≤
      h ^ 2 / (2 * L) * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) * ‖Y - X‖ ^ 2 +
        h ^ 4 / 2 * ((k : ℝ) + 1) * (3 * (k : ℝ) + 7 - 2 * α) * ‖Y‖ ^ 2 -
          h ^ 3 * ((k : ℝ) + 1) *
            inner ℝ Y ((-h * ((k : ℝ) + 2 - α)) • X +
              (h * (2 * (k : ℝ) + 4 - α)) • Y) := by
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hq : 0 < 1 - s * L := sub_pos.mpr hsL
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hd : s * L * (α - 2) + 3 - 2 * α ≥
      -|s * L * (α - 2) + 3 - 2 * α| := neg_abs_le _
  have hB : (k : ℝ) * (1 - s * L) / 2 ≤
      (k : ℝ) * (1 - s * L) + s * L * (α - 2) + 3 - 2 * α := by
    nlinarith
  rw [rag_R_complete_square α s L h k X Y hLne hh_sq]
  have hfirst : 0 ≤ h ^ 2 / (2 * L) * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) *
      ‖(Y - X) - (s * L) • Y‖ ^ 2 := by
    positivity
  have hscale : h ^ 4 * (1 - s * L) / 4 * (k : ℝ) ^ 2 * ‖Y‖ ^ 2 ≤
      h ^ 4 * ((k : ℝ) + 1) / 2 *
        ((k : ℝ) * (1 - s * L) + s * L * (α - 2) + 3 - 2 * α) * ‖Y‖ ^ 2 := by
    have hh4 : 0 ≤ h ^ 4 := by positivity
    have hnorm : 0 ≤ ‖Y‖ ^ 2 := sq_nonneg _
    have hscalar : (1 - s * L) / 4 * (k : ℝ) ^ 2 ≤
        ((k : ℝ) + 1) / 2 *
          ((k : ℝ) * (1 - s * L) + s * L * (α - 2) + 3 - 2 * α) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hscalar hh4
    have hmul' := mul_le_mul_of_nonneg_right hmul hnorm
    convert hmul' using 1 <;> ring
  linarith

/- The local form of the Section 5 energy estimate.  Its proof expands the
energy difference and then applies the two supporting-plane estimates. -/
private theorem rag_lyapunov_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (α s L h : ℝ) (f : H → ℝ)
    (y w : ℕ → H) (xStar : H) (hα : 3 ≤ α) (hLpos : 0 < L)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z, HasFDerivAt f (innerSL ℝ (gradient f z)) z)
    (hgrad : LipschitzWith L.toNNReal (gradient f)) (hh_sq : h ^ 2 = s) (hh : h ≠ 0)
    (hgrad_min : gradient f xStar = 0)
    (hRAG : IsRAG α s f y w) (k : ℕ) (hk : 1 ≤ k)
    (hkcoef : 0 ≤ (k : ℝ) + 2 - α) :
    ragEnergy α h f y xStar (k + 1) - ragEnergy α h f y xStar k +
        h ^ 2 * ((k : ℝ) * (α - 3) + 2 * α - 5) *
          (f (y (k + 1)) - f xStar) +
        h ^ 2 / (2 * L) * ((k : ℝ) + 1) * (α - 1) *
          ‖gradient f (y (k + 1))‖ ^ 2 +
        (h ^ 2 / (2 * L) * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) *
            ‖gradient f (y (k + 1)) - gradient f (y k)‖ ^ 2 +
          h ^ 4 / 2 * ((k : ℝ) + 1) * (3 * (k : ℝ) + 7 - 2 * α) *
              ‖gradient f (y (k + 1))‖ ^ 2 -
            h ^ 3 * ((k : ℝ) + 1) * inner ℝ (gradient f (y (k + 1)))
              ((-h * ((k : ℝ) + 2 - α)) • gradient f (y k) +
                (h * (2 * (k : ℝ) + 4 - α)) • gradient f (y (k + 1)))) ≤ 0 := by
  have hC : 0 ≤ h ^ 2 * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) := by
    exact mul_nonneg (mul_nonneg (sq_nonneg h) hkcoef) (by positivity)
  have hD : 0 ≤ h ^ 2 * ((k : ℝ) + 1) * (α - 1) := by
    exact mul_nonneg (mul_nonneg (sq_nonneg h) (by positivity)) (by linarith)
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hE := rag_energy_difference α h f y xStar k
  have hE' :
      ragEnergy α h f y xStar (k + 1) - ragEnergy α h f y xStar k =
        h ^ 2 * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) *
            (f (y (k + 1)) - f (y k)) +
          h ^ 2 * (2 * (k : ℝ) + 4 - α) * (f (y (k + 1)) - f xStar) +
          ((1 / 2 : ℝ) * ‖(α - 1) • (y (k + 2) - xStar) +
              (h * (((k + 1 : ℕ) : ℝ) + 2 - α)) •
                (discreteVelocity h y (k + 1) + h • gradient f (y (k + 1)))‖ ^ 2 -
            (1 / 2 : ℝ) * ‖(α - 1) • (y (k + 1) - xStar) +
              (h * ((k : ℝ) + 2 - α)) •
                (discreteVelocity h y k + h • gradient f (y k))‖ ^ 2) := by
    rw [hE]
    norm_num [Nat.cast_add, Nat.cast_one]
    ring
  have hz := rag_z_increment α s h f y w xStar hh_sq hh hRAG k hk
  have hq :
      (α - 1) • (y (k + 1) - xStar) +
          (h * ((k : ℝ) + 2 - α)) •
            (discreteVelocity h y k + h • gradient f (y k)) =
        (α - 1) • (y (k + 1) - xStar) +
          (h * ((k : ℝ) + 2)) • discreteVelocity h y (k + 1) +
          (h ^ 2 * (2 * (k : ℝ) + 4 - α)) • gradient f (y (k + 1)) := by
    have hrec := rag_velocity_recurrence α s h f y w hh_sq hh hRAG (k + 1) (by omega)
    norm_num at hrec
    have hvel :
        ((k : ℝ) + 2 - α) • discreteVelocity h y k -
            ((k : ℝ) + 2) • discreteVelocity h y (k + 1) =
          (-h * ((k : ℝ) + 2 - α)) • gradient f (y k) +
            (h * (2 * (k : ℝ) + 4 - α)) • gradient f (y (k + 1)) := by
      calc
        _ = -(((k : ℝ) + 1 + 1) • discreteVelocity h y (k + 1) +
            ((k : ℝ) + 1 + 1) • h • gradient f (y (k + 1)) -
            (((k : ℝ) + 1 + 1 - α) • discreteVelocity h y k +
              ((k : ℝ) + 1 + 1 - α) • h • gradient f (y k))) +
            ((k : ℝ) + 1 + 1) • h • gradient f (y (k + 1)) -
            ((k : ℝ) + 1 + 1 - α) • h • gradient f (y k) := by module
        _ = _ := by rw [hrec]; module
    rw [show (h * ((k : ℝ) + 2 - α)) •
          (discreteVelocity h y k + h • gradient f (y k)) =
        h • (((k : ℝ) + 2 - α) • discreteVelocity h y k) +
          (h ^ 2 * ((k : ℝ) + 2 - α)) • gradient f (y k) by module]
    rw [show (h * ((k : ℝ) + 2)) • discreteVelocity h y (k + 1) =
        h • (((k : ℝ) + 2) • discreteVelocity h y (k + 1)) by module]
    have hvel' : h • (((k : ℝ) + 2 - α) • discreteVelocity h y k) =
        h • (((k : ℝ) + 2) • discreteVelocity h y (k + 1)) +
          (-h ^ 2 * ((k : ℝ) + 2 - α)) • gradient f (y k) +
          (h ^ 2 * (2 * (k : ℝ) + 4 - α)) • gradient f (y (k + 1)) := by
      calc
        _ = h • (((k : ℝ) + 2 - α) • discreteVelocity h y k -
            ((k : ℝ) + 2) • discreteVelocity h y (k + 1)) +
            h • (((k : ℝ) + 2) • discreteVelocity h y (k + 1)) := by module
        _ = _ := by rw [hvel]; module
    rw [hvel']
    module
  have hSmooth := rag_smooth_convex_support f (gradient f) L hLpos hconvex hgrad_is_gradient hgrad
    (y k) (y (k + 1))
  have hSmooth' :
      f (y (k + 1)) - f (y k) ≤
        -inner ℝ (gradient f (y (k + 1))) (y k - y (k + 1)) -
          (1 / (2 * L)) * ‖gradient f (y (k + 1)) - gradient f (y k)‖ ^ 2 := by
    rw [norm_sub_rev]
    linarith
  have hSmoothMul := mul_le_mul_of_nonneg_left hSmooth' hC
  have hMin := rag_smooth_convex_support f (gradient f) L hLpos hconvex
    hgrad_is_gradient hgrad xStar (y (k + 1))
  rw [hgrad_min, zero_sub, norm_neg] at hMin
  have hMin' : inner ℝ (gradient f (y (k + 1))) (xStar - y (k + 1)) ≤
      f xStar - f (y (k + 1)) - (1 / (2 * L)) * ‖gradient f (y (k + 1))‖ ^ 2 := by
    linarith
  have hMinMul := mul_le_mul_of_nonneg_left hMin' hD
  have hy := rag_y_sub_eq_hsmul_velocity h y hh k
  have hy' : y k - y (k + 1) = (-h) • discreteVelocity h y k := by
    rw [← neg_sub, hy]
    module
  have hrec := rag_velocity_recurrence α s h f y w hh_sq hh hRAG (k + 1) (by omega)
  norm_num at hrec
  have hvel :
      ((k : ℝ) + 2 - α) • discreteVelocity h y k -
          ((k : ℝ) + 2) • discreteVelocity h y (k + 1) =
        (-h * ((k : ℝ) + 2 - α)) • gradient f (y k) +
          (h * (2 * (k : ℝ) + 4 - α)) • gradient f (y (k + 1)) := by
    calc
      _ = -(((k : ℝ) + 1 + 1) • discreteVelocity h y (k + 1) +
          ((k : ℝ) + 1 + 1) • h • gradient f (y (k + 1)) -
          (((k : ℝ) + 1 + 1 - α) • discreteVelocity h y k +
            ((k : ℝ) + 1 + 1 - α) • h • gradient f (y k))) +
          ((k : ℝ) + 1 + 1) • h • gradient f (y (k + 1)) -
          ((k : ℝ) + 1 + 1 - α) • h • gradient f (y k) := by module
      _ = _ := by rw [hrec]; module
  have hvelinner := congrArg (inner ℝ (gradient f (y (k + 1)))) hvel
  rw [inner_sub_right, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right] at hvelinner
  have hp :
      (α - 1) • (y (k + 2) - xStar) +
          (h * (((k + 1 : ℕ) : ℝ) + 2 - α)) •
            (discreteVelocity h y (k + 1) + h • gradient f (y (k + 1))) =
        (α - 1) • (y (k + 1) - xStar) +
          (h * ((k : ℝ) + 2 - α)) •
            (discreteVelocity h y k + h • gradient f (y k)) +
          (-(h ^ 2 * ((k : ℝ) + 1))) • gradient f (y (k + 1)) := by
    apply sub_eq_zero.mp
    rw [sub_add_eq_sub_sub, hz, sub_self]
  rw [hE', rag_half_norm_sq_sub]
  rw [hz]
  rw [hp, hq]
  rw [hy'] at hSmoothMul
  simp only [norm_smul, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
    inner_add_right, inner_sub_right, starRingEnd_apply]
  have habs : |-(h ^ 2 * ((k : ℝ) + 1))| = h ^ 2 * ((k : ℝ) + 1) := by
    rw [abs_of_nonpos]
    · ring
    · exact neg_nonpos.mpr (mul_nonneg (sq_nonneg h) (by positivity))
  rw [habs]
  rw [real_inner_self_eq_norm_sq]
  rw [inner_smul_right] at hSmoothMul
  rw [inner_sub_right] at hMinMul
  simp only [star_trivial]
  ring_nf at hSmoothMul hMinMul hvelinner ⊢
  rw [inner_smul_right, real_inner_self_eq_norm_sq] at hvelinner
  ring_nf at hvelinner
  have hvelScaled : h ^ 3 * ((k : ℝ) + 1) *
      (inner ℝ (gradient f (y (k + 1)))
        (((k : ℝ) + 2 - α) • discreteVelocity h y k -
          ((k : ℝ) + 2) • discreteVelocity h y (k + 1))) =
      h ^ 3 * ((k : ℝ) + 1) * inner ℝ (gradient f (y (k + 1)))
        ((-h * ((k : ℝ) + 2 - α)) • gradient f (y k) +
          (h * (2 * (k : ℝ) + 4 - α)) • gradient f (y (k + 1))) := by
    rw [hvel]
  simp only [inner_sub_right, inner_smul_right, inner_add_right,
    real_inner_self_eq_norm_sq] at hvelScaled
  ring_nf at hvelScaled
  linarith [hvelScaled]

/-- The RAG energy is eventually nonincreasing and gradients are weighted-square summable. -/
theorem rag_energy_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α s L : ℝ) (f : H → ℝ) (grad : H → H) (y w : ℕ → H) (xStar : H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hgrad : LipschitzWith L.toNNReal grad) (hmin : IsMinOn f Set.univ xStar)
    (hRAG : IsRAG α s f y w)
    (hα : 3 ≤ α) (hs : 0 < s) (hLpos : 0 < L) (hsL : s * L < 1) :
    (∀ k : ℕ, 2 * α - 3 ≤ (k : ℝ) →
      ragEnergy α (Real.sqrt s) f y xStar (k + 1) ≤ ragEnergy α (Real.sqrt s) f y xStar k) ∧
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖grad (y k)‖ ^ 2) ∧
    (α > 3 → Summable (fun k : ℕ => (k : ℝ) * (f (y k) - f xStar))) := by
  have hcanonical : gradient f = grad := by
    funext z
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hgrad_is_gradient z)).gradient
  subst grad
  have hs0 : 0 ≤ s := hs.le
  have hh_sq : Real.sqrt s ^ 2 = s := rag_sqrt_sq s hs0
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hgrad_xStar : gradient f xStar = 0 :=
    rag_grad_eq_zero_at_minimizer f (gradient f) xStar hgrad_is_gradient hmin
  have hgap : ∀ k : ℕ, 0 ≤ f (y k) - f xStar :=
    fun k => rag_objective_gap_nonneg f (y k) xStar hmin
  have hstep : ∀ k : ℕ, 1 ≤ k →
      w k = y k - s • gradient f (y k) ∧
        y (k + 1) = w k + (1 - α / ((k + 1 : ℕ) : ℝ)) • (w k - w (k - 1)) :=
    fun k hk => rag_step_eq α s f y w hRAG k hk
  let h : ℝ := Real.sqrt s
  have hh : h ≠ 0 := ne_of_gt (by simpa [h] using hsqrt)
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hq : 0 < 1 - s * L := sub_pos.mpr hsL
  have hq0 : 0 ≤ 1 - s * L := hq.le
  have hqSL : 0 < s * L := mul_pos hs hLpos
  have hαm1 : 0 ≤ α - 1 := by linarith
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hh_sq' : h ^ 2 = s := by simpa [h] using hh_sq
  have htail : ∀ k : ℕ,
      Nat.ceil ((2 * α - 3 + s * L * (2 - α)) / (1 - s * L)) ≤ k →
        0 ≤ (k : ℝ) + 2 - α ∧
          0 ≤ (k : ℝ) * (1 - s * L) + s * L * (α - 2) + 3 - 2 * α :=
    fun k hk => rag_tail_coeff_nonneg α s L k hα hs hLpos hsL hk
  have hminLoss (k : ℕ) : 0 ≤ h ^ 2 / (2 * L) * ((k : ℝ) + 1) * (α - 1) *
      ‖gradient f (y (k + 1))‖ ^ 2 := by positivity
  constructor
  · intro k hk
    have hkcoef : 0 ≤ (k : ℝ) + 2 - α := by linarith
    have hcoef : 0 ≤ h ^ 2 * ((k : ℝ) * (α - 3) + 2 * α - 5) *
        (f (y (k + 1)) - f xStar) := by
      have hbase : 0 ≤ (k : ℝ) * (α - 3) + 2 * α - 5 := by
        have hk0 : 0 ≤ (k : ℝ) := by positivity
        nlinarith
      exact mul_nonneg (mul_nonneg hh2 hbase) (hgap (k + 1))
    have hkone : 1 ≤ k := by
      have hkreal : (1 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast hkreal
    have hstep := rag_lyapunov_step α s L h f y w xStar hα hLpos hconvex
      hgrad_is_gradient hgrad hh_sq' hh hgrad_xStar hRAG k hkone hkcoef
    rw [rag_R_complete_square α s L h k _ _ hLne hh_sq'] at hstep
    have hsquare : 0 ≤ h ^ 2 / (2 * L) * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) *
        ‖(gradient f (y (k + 1)) - gradient f (y k)) -
          (s * L) • gradient f (y (k + 1))‖ ^ 2 := by positivity
    have hscaled : 0 ≤ h ^ 2 / (2 * L) * ((k : ℝ) + 1) *
        ((s * L) * ((k : ℝ) - (2 * α - 3)) * (1 - s * L) +
          (1 - (s * L) ^ 2) * (α - 1)) * ‖gradient f (y (k + 1))‖ ^ 2 := by
      have hkdiff := sub_nonneg.mpr hk
      have hqdiff : 0 ≤ 1 - (s * L) ^ 2 := by
        have hmul := mul_nonneg hq.le (show 0 ≤ 1 + s * L by positivity)
        nlinarith only [hmul]
      positivity
    have hcombined :
        h ^ 2 / (2 * L) * ((k : ℝ) + 1) * (α - 1) * ‖gradient f (y (k + 1))‖ ^ 2 +
          h ^ 4 * ((k : ℝ) + 1) / 2 *
            ((k : ℝ) * (1 - s * L) + s * L * (α - 2) + 3 - 2 * α) *
              ‖gradient f (y (k + 1))‖ ^ 2 =
        h ^ 2 / (2 * L) * ((k : ℝ) + 1) *
          ((s * L) * ((k : ℝ) - (2 * α - 3)) * (1 - s * L) +
            (1 - (s * L) ^ 2) * (α - 1)) * ‖gradient f (y (k + 1))‖ ^ 2 := by
      rw [show h ^ 4 = h ^ 2 * s by rw [← hh_sq']; ring]
      field_simp
      ring
    apply sub_nonpos.mp
    linarith only [hstep, hsquare, hscaled, hcombined, hcoef]
  constructor
  · let K0 : ℕ := Nat.ceil ((2 * α - 3 + s * L * (2 - α)) / (1 - s * L))
    let K1 : ℕ := Nat.ceil (2 * |s * L * (α - 2) + 3 - 2 * α| / (1 - s * L))
    let K : ℕ := max K0 K1
    let cG : ℝ := h ^ 4 * (1 - s * L) / 4
    have hK0 : K0 ≤ K := by simp [K]
    have hK1 : K1 ≤ K := by simp [K]
    have hcG : 0 < cG := by
      dsimp [cG]
      positivity
    have hgradDrop (i : ℕ) :
        cG * ((K + i : ℕ) : ℝ) ^ 2 * ‖gradient f (y (K + i + 1))‖ ^ 2 ≤
          ragEnergy α h f y xStar (K + i) - ragEnergy α h f y xStar (K + i + 1) := by
      let j : ℕ := K + i
      have hK0j : K0 ≤ j := hK0.trans (Nat.le_add_right K i)
      have hK1j : K1 ≤ j := hK1.trans (Nat.le_add_right K i)
      have htailj := htail j (by simpa [K0] using hK0j)
      have hlarge' : (2 * |s * L * (α - 2) + 3 - 2 * α| / (1 - s * L) : ℝ) ≤ j := by
        exact (Nat.le_ceil _).trans (by exact_mod_cast hK1j)
      have hlarge : 2 * |s * L * (α - 2) + 3 - 2 * α| ≤ (j : ℝ) * (1 - s * L) :=
        (div_le_iff₀ hq).mp hlarge'
      have hrem := rag_remainder_gradient_lower α s L h j (gradient f (y j)) (gradient f (y (j + 1)))
        hh_sq' hLpos hsL htailj.1 hlarge
      have hobj : 0 ≤ h ^ 2 * ((j : ℝ) * (α - 3) + 2 * α - 5) *
          (f (y (j + 1)) - f xStar) := by
        have : 0 ≤ (j : ℝ) * (α - 3) + 2 * α - 5 := by
          have : 0 ≤ (j : ℝ) := by positivity
          nlinarith
        exact mul_nonneg (mul_nonneg (sq_nonneg h) this) (hgap _)
      have hjone : 1 ≤ j := by
        have : (1 : ℝ) ≤ (j : ℝ) := by linarith [htailj.1]
        exact_mod_cast this
      have hstepj := rag_lyapunov_step α s L h f y w xStar hα hLpos hconvex
        hgrad_is_gradient hgrad hh_sq' hh hgrad_xStar hRAG j hjone htailj.1
      dsimp [cG] at hrem ⊢
      simpa [j, Nat.add_assoc] using (show
        h ^ 4 * (1 - s * L) / 4 * (j : ℝ) ^ 2 * ‖gradient f (y (j + 1))‖ ^ 2 ≤
          ragEnergy α h f y xStar j - ragEnergy α h f y xStar (j + 1) by
            linarith [hminLoss j])
    have hgradSum (N : ℕ) :
        cG * (∑ i ∈ Finset.range N, ((K + i : ℕ) : ℝ) ^ 2 * ‖gradient f (y (K + i + 1))‖ ^ 2) ≤
          ragEnergy α h f y xStar K - ragEnergy α h f y xStar (K + N) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hd := hgradDrop N
        rw [show K + (N + 1) = K + N + 1 by omega]
        nlinarith
    have hsum (N : ℕ) :
        ∑ i ∈ Finset.range N, ((K + i : ℕ) : ℝ) ^ 2 * ‖gradient f (y (K + i + 1))‖ ^ 2 ≤
          ragEnergy α h f y xStar K / cG := by
      have hnon : 0 ≤ ragEnergy α h f y xStar (K + N) := by
        apply rag_energy_nonneg α h f y xStar
        · have ht := htail (K + N) (by simpa [K0] using hK0.trans (Nat.le_add_right K N))
          exact mul_nonneg (mul_nonneg (sq_nonneg h) ht.1) (by positivity)
        · exact hgap _
      have hs := hgradSum N
      apply (le_div_iff₀ hcG).2
      linarith
    have htailSum : Summable (fun i : ℕ => ((K + i : ℕ) : ℝ) ^ 2 * ‖gradient f (y (K + i + 1))‖ ^ 2) := by
      apply summable_of_sum_range_le
      · intro i
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · exact hsum
    have hKpos : 1 ≤ K := by
      have ht := htail K (by simpa [K0] using hK0)
      have : (1 : ℝ) ≤ (K : ℝ) := by linarith [ht.1]
      exact_mod_cast this
    have hshiftSum : Summable (fun i : ℕ =>
        ((K + 1 + i : ℕ) : ℝ) ^ 2 * ‖gradient f (y (K + 1 + i))‖ ^ 2) := by
      refine (htailSum.mul_left 4).of_nonneg_of_le (fun i => ?_) (fun i => ?_)
      · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · have hi : (1 : ℝ) ≤ ((K + i : ℕ) : ℝ) := by
          exact_mod_cast hKpos.trans (Nat.le_add_right K i)
        have hw : ((K + 1 + i : ℕ) : ℝ) ^ 2 ≤ 4 * ((K + i : ℕ) : ℝ) ^ 2 := by
          let x : ℝ := ((K + i : ℕ) : ℝ)
          have hx : 1 ≤ x := by simpa [x] using hi
          have hxw : (x + 1) ^ 2 ≤ 4 * x ^ 2 := by
            nlinarith [sq_nonneg (x - 1)]
          convert hxw using 1
          all_goals simp [x, Nat.cast_add]
          all_goals ring
        have hn : 0 ≤ ‖gradient f (y (K + i + 1))‖ ^ 2 := sq_nonneg _
        have hm := mul_le_mul_of_nonneg_right hw hn
        have hy : K + 1 + i = K + i + 1 := by omega
        simpa [hy, mul_assoc] using hm
    have htailGrad : Summable (fun i : ℕ =>
        ((i + (K + 1) : ℕ) : ℝ) ^ 2 * ‖gradient f (y (i + (K + 1)))‖ ^ 2) := by
      have hindex :
          (fun i : ℕ => ((i + (K + 1) : ℕ) : ℝ) ^ 2 * ‖gradient f (y (i + (K + 1)))‖ ^ 2) =
            fun i => ((K + 1 + i : ℕ) : ℝ) ^ 2 * ‖gradient f (y (K + 1 + i))‖ ^ 2 := by
        funext i
        have hi : i + (K + 1) = K + 1 + i := by omega
        rw [hi]
      rw [hindex]
      exact hshiftSum
    exact (_root_.summable_nat_add_iff
      (f := fun k : ℕ => (k : ℝ) ^ 2 * ‖gradient f (y k)‖ ^ 2) (K + 1)).mp htailGrad
  · intro hαgt
    let K0 : ℕ := Nat.ceil ((2 * α - 3 + s * L * (2 - α)) / (1 - s * L))
    let cF : ℝ := h ^ 2 * (α - 3)
    have hcF : 0 < cF := by
      dsimp [cF]
      rw [hh_sq']
      exact mul_pos hs (by linarith)
    have hobjDrop (i : ℕ) :
        cF * ((K0 + i : ℕ) : ℝ) * (f (y (K0 + i + 1)) - f xStar) ≤
          ragEnergy α h f y xStar (K0 + i) - ragEnergy α h f y xStar (K0 + i + 1) := by
      let j : ℕ := K0 + i
      have hK0j : K0 ≤ j := Nat.le_add_right K0 i
      have htailj := htail j (by simpa [K0] using hK0j)
      have hrem := rag_remainder_nonneg α s L h j (gradient f (y j)) (gradient f (y (j + 1)))
        hh_sq' hα hs hLpos hsL (by simpa [K0] using hK0j)
      have hjone : 1 ≤ j := by
        have : (1 : ℝ) ≤ (j : ℝ) := by linarith [htailj.1]
        exact_mod_cast this
      have hstepj := rag_lyapunov_step α s L h f y w xStar hα hLpos hconvex
        hgrad_is_gradient hgrad hh_sq' hh hgrad_xStar hRAG j hjone htailj.1
      have hcompare : cF * (j : ℝ) * (f (y (j + 1)) - f xStar) ≤
          h ^ 2 * ((j : ℝ) * (α - 3) + 2 * α - 5) * (f (y (j + 1)) - f xStar) := by
        have hg := hgap (j + 1)
        have hrest : 0 ≤ h ^ 2 * (2 * α - 5) * (f (y (j + 1)) - f xStar) := by
          exact mul_nonneg (mul_nonneg (sq_nonneg h) (by linarith)) hg
        dsimp [cF]
        linarith
      dsimp [cF] at hcompare ⊢
      simpa [j, Nat.add_assoc] using (show
        h ^ 2 * (α - 3) * (j : ℝ) * (f (y (j + 1)) - f xStar) ≤
          ragEnergy α h f y xStar j - ragEnergy α h f y xStar (j + 1) by
            linarith [hminLoss j])
    have hobjSum (N : ℕ) :
        cF * (∑ i ∈ Finset.range N, ((K0 + i : ℕ) : ℝ) * (f (y (K0 + i + 1)) - f xStar)) ≤
          ragEnergy α h f y xStar K0 - ragEnergy α h f y xStar (K0 + N) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hd := hobjDrop N
        rw [show K0 + (N + 1) = K0 + N + 1 by omega]
        nlinarith
    have hsum (N : ℕ) :
        ∑ i ∈ Finset.range N, ((K0 + i : ℕ) : ℝ) * (f (y (K0 + i + 1)) - f xStar) ≤
          ragEnergy α h f y xStar K0 / cF := by
      have hnon : 0 ≤ ragEnergy α h f y xStar (K0 + N) := by
        apply rag_energy_nonneg α h f y xStar
        · have ht := htail (K0 + N) (Nat.le_add_right K0 N)
          exact mul_nonneg (mul_nonneg (sq_nonneg h) ht.1) (by positivity)
        · exact hgap _
      have hs := hobjSum N
      apply (le_div_iff₀ hcF).2
      linarith
    have htailSum : Summable (fun i : ℕ => ((K0 + i : ℕ) : ℝ) * (f (y (K0 + i + 1)) - f xStar)) := by
      apply summable_of_sum_range_le
      · intro i
        exact mul_nonneg (by positivity) (hgap _)
      · exact hsum
    have hK0pos : 1 ≤ K0 := by
      have ht := htail K0 (by simp [K0])
      have : (1 : ℝ) ≤ (K0 : ℝ) := by linarith [ht.1]
      exact_mod_cast this
    have hshiftSum : Summable (fun i : ℕ =>
        ((K0 + 1 + i : ℕ) : ℝ) * (f (y (K0 + 1 + i)) - f xStar)) := by
      refine (htailSum.mul_left 2).of_nonneg_of_le (fun i => ?_) (fun i => ?_)
      · exact mul_nonneg (by positivity) (hgap _)
      · have hi : (1 : ℝ) ≤ ((K0 + i : ℕ) : ℝ) := by
          exact_mod_cast hK0pos.trans (Nat.le_add_right K0 i)
        have hw : ((K0 + 1 + i : ℕ) : ℝ) ≤ 2 * ((K0 + i : ℕ) : ℝ) := by
          let x : ℝ := ((K0 + i : ℕ) : ℝ)
          have hx : 1 ≤ x := by simpa [x] using hi
          have hxw : x + 1 ≤ 2 * x := by linarith
          convert hxw using 1
          all_goals simp [x, Nat.cast_add]
          all_goals ring
        have hg := hgap (K0 + i + 1)
        have hm := mul_le_mul_of_nonneg_right hw hg
        have hy : K0 + 1 + i = K0 + i + 1 := by omega
        simpa [hy, mul_assoc] using hm
    have htailObj : Summable (fun i : ℕ =>
        ((i + (K0 + 1) : ℕ) : ℝ) * (f (y (i + (K0 + 1))) - f xStar)) := by
      have hindex :
          (fun i : ℕ => ((i + (K0 + 1) : ℕ) : ℝ) *
            (f (y (i + (K0 + 1))) - f xStar)) =
            fun i => ((K0 + 1 + i : ℕ) : ℝ) * (f (y (K0 + 1 + i)) - f xStar) := by
        funext i
        have hi : i + (K0 + 1) = K0 + 1 + i := by omega
        rw [hi]
      rw [hindex]
      exact hshiftSum
    exact (_root_.summable_nat_add_iff
      (f := fun k : ℕ => (k : ℝ) * (f (y k) - f xStar)) (K0 + 1)).mp htailObj

end ComparativeSupport
