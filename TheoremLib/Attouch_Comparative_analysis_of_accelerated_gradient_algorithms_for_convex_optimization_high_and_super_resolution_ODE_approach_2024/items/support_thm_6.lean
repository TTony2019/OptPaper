import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_thm_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_thm_5

/-! Namespaced reuse of the verified thm_6 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


/-- The standard smooth descent estimate needed for the NAG update. -/
private theorem nag_descent_lemma {H : Type*} [NormedAddCommGroup H]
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
    simpa [r, sub_sub, inner_sub_left] using (((hline_f t).sub h2).sub h3).sub h4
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

/-- NAG has the weighted gradient summability inherited from the RAG analysis. -/
theorem nag_weighted_gradient_summability {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (α s L : ℝ) (f : H → ℝ) (grad : H → H) (x y : ℕ → H) (xStar : H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hgrad : LipschitzWith L.toNNReal grad) (hmin : IsMinOn f Set.univ xStar)
    (hNAG : IsNAG α s f x y)
    (hα : 3 ≤ α) (hs : 0 < s) (hLpos : 0 < L) (hsL : s * L < 1) :
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖grad (x k)‖ ^ 2) ∧
    (α > 3 → Summable (fun k : ℕ => (k : ℝ) * (f (x k) - f xStar))) := by
  let w : ℕ → H := fun k => x (k + 1)
  have hw : ∀ k, w k = x (k + 1) := fun k => rfl
  have hRAG : IsRAG α s f y w := (nag_rag_equivalence α s f x y w).1 hNAG hw
  have hstep (k : ℕ) (hk : 1 ≤ k) : x (k + 1) = y k - s • grad (y k) := by
    have hcanonical := (hasGradientAt_iff_hasFDerivAt.mpr (hgrad_is_gradient (y k))).gradient
    simpa only [hcanonical] using (hNAG k hk).2.2
  rcases rag_energy_descent α s L f grad y w xStar hconvex hgrad_is_gradient hgrad hmin
    hRAG hα hs hLpos hsL with ⟨_, hyGrad, hyObj⟩
  have hyGradTail : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 *
      ‖grad (y (k + 1))‖ ^ 2) :=
    (_root_.summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ 2 *
      ‖grad (y k)‖ ^ 2) 1).mpr hyGrad
  have hgradBound : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) ^ 2 * ‖grad (x (k + 2))‖ ^ 2 ≤
      (4 * (1 + s * L) ^ 2) * (((k + 1 : ℕ) : ℝ) ^ 2 * ‖grad (y (k + 1))‖ ^ 2) := by
    intro k
    have hupdate := hstep (k + 1) (by omega)
    have hdist : ‖x (k + 2) - y (k + 1)‖ = s * ‖grad (y (k + 1))‖ := by
      rw [show k + 2 = k + 1 + 1 by omega, hupdate]
      simp only [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have hgradPoint : ‖grad (x (k + 2))‖ ≤ (1 + s * L) * ‖grad (y (k + 1))‖ := by
      calc
        ‖grad (x (k + 2))‖ ≤
            ‖grad (x (k + 2)) - grad (y (k + 1))‖ + ‖grad (y (k + 1))‖ := by
          simpa only [sub_add_cancel] using
            (norm_add_le (grad (x (k + 2)) - grad (y (k + 1))) (grad (y (k + 1))))
        _ ≤ L * ‖x (k + 2) - y (k + 1)‖ + ‖grad (y (k + 1))‖ := by
          gcongr
          simpa [Real.toNNReal_of_nonneg hLpos.le] using
            hgrad.norm_sub_le (x (k + 2)) (y (k + 1))
        _ = (1 + s * L) * ‖grad (y (k + 1))‖ := by rw [hdist]; ring
    have hcoef : 0 ≤ 1 + s * L := by positivity
    have hsquare : ‖grad (x (k + 2))‖ ^ 2 ≤
        ((1 + s * L) * ‖grad (y (k + 1))‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcoef (norm_nonneg _))).mpr hgradPoint
    have hk : 0 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := sq_nonneg _
    have hweight : ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hkreal : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      norm_num [Nat.cast_add, Nat.cast_one]
      nlinarith
    calc
      _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * ((1 + s * L) * ‖grad (y (k + 1))‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsquare hk
      _ ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 *
          ((1 + s * L) * ‖grad (y (k + 1))‖) ^ 2 := by
        exact mul_le_mul_of_nonneg_right hweight (by positivity)
      _ = _ := by ring
  have hgradTail : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) ^ 2 *
      ‖grad (x (k + 2))‖ ^ 2) := by
    exact (hyGradTail.mul_left (4 * (1 + s * L) ^ 2)).of_nonneg_of_le
      (fun k => by positivity) hgradBound
  have hgradSum : Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖grad (x k)‖ ^ 2) := by
    apply (_root_.summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ 2 *
      ‖grad (x k)‖ ^ 2) 2).mp
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hgradTail
  refine ⟨hgradSum, ?_⟩
  intro hαgt
  have hyObjTail : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) *
      (f (y (k + 1)) - f xStar)) :=
    (_root_.summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) *
      (f (y k) - f xStar)) 1).mpr (hyObj hαgt)
  have hxy : ∀ k : ℕ, f (x (k + 2)) ≤ f (y (k + 1)) := by
    intro k
    have hupdate := hstep (k + 1) (by omega)
    have hdes := nag_descent_lemma f grad L hLpos hgrad_is_gradient hgrad
      (y (k + 1)) (x (k + 2))
    rw [show k + 2 = k + 1 + 1 by omega, hupdate] at hdes
    have hnonneg : 0 ≤ s * (1 - s * L / 2) * ‖grad (y (k + 1))‖ ^ 2 := by
      have hrem : 0 ≤ 1 - s * L / 2 := by nlinarith
      positivity
    rw [show y (k + 1) - s • grad (y (k + 1)) - y (k + 1) =
      -s • grad (y (k + 1)) by module] at hdes
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos hs] at hdes
    have hdes' : f (x (k + 1 + 1)) ≤ f (y (k + 1)) := by
      rw [hupdate]
      nlinarith
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdes'
  have hobjBound : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) * (f (x (k + 2)) - f xStar) ≤
      2 * (((k + 1 : ℕ) : ℝ) * (f (y (k + 1)) - f xStar)) := by
    intro k
    have hgapX : 0 ≤ f (x (k + 2)) - f xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
    have hgapY : 0 ≤ f (y (k + 1)) - f xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
    have hgap : f (x (k + 2)) - f xStar ≤ f (y (k + 1)) - f xStar :=
      sub_le_sub_right (hxy k) _
    have hk : ((k + 2 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
      have hkreal : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      norm_num [Nat.cast_add, Nat.cast_one]
      nlinarith
    calc
      _ ≤ (2 * ((k + 1 : ℕ) : ℝ)) * (f (x (k + 2)) - f xStar) :=
        mul_le_mul_of_nonneg_right hk hgapX
      _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = _ := by ring
  have hobjTail : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) *
      (f (x (k + 2)) - f xStar)) :=
    (hyObjTail.mul_left 2).of_nonneg_of_le
      (fun k => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hmin (Set.mem_univ _)))) hobjBound
  apply (_root_.summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) *
    (f (x k) - f xStar)) 2).mp
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hobjTail

end ComparativeSupport
