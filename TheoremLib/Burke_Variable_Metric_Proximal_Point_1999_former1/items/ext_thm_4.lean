import Mathlib
import Foundation.SetValued.Monotone
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_thm_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_lem_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_lem_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_3

namespace BurkeQian

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

local instance {m n : Type*} [Fintype m] [Fintype n] :
    NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup

/-- Super-linear convergence of a sequence to its limit. -/
def SuperlinearlyConvergesTo {E : Type*} [NormedAddCommGroup E]
    (z : ℕ → E) (zbar : E) : Prop :=
  Filter.Tendsto (fun k => ‖z (k + 1) - zbar‖ / ‖z k - zbar‖)
    Filter.atTop (nhds 0)

/-- A shifted form of the telescoping inverse-Broyden estimate.  This is the
part of equation (12) which remains valid after choosing a reset index. -/
private theorem broyden_shifted_inverse_bound {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (y s : ℕ → Fin n → ℝ) (khat k : ℕ) (hA0 : A khat = 1)
    (hstep : ∀ j, ‖A (j + 1) - G‖ ≤ ‖A j - G‖ +
      ‖y j - G *ᵥ s j‖ / ‖s j‖) :
    ‖A (k + khat + 1) - G‖ ≤ ‖1 - G‖ + ∑ j ∈ Finset.range (k + 1),
      ‖y (j + khat) - G *ᵥ s (j + khat)‖ / ‖s (j + khat)‖ := by
  induction k with
  | zero =>
      simpa [hA0, add_assoc, add_comm, add_left_comm] using hstep khat
  | succ k ih =>
      have hnext := hstep (k + khat + 1)
      have hbound :
          ‖A (k + khat + 1) - G‖ +
              ‖y (k + khat + 1) - G *ᵥ s (k + khat + 1)‖ / ‖s (k + khat + 1)‖ ≤
            (‖1 - G‖ + ∑ j ∈ Finset.range (k + 1),
              ‖y (j + khat) - G *ᵥ s (j + khat)‖ / ‖s (j + khat)‖) +
                ‖y (k + khat + 1) - G *ᵥ s (k + khat + 1)‖ / ‖s (k + khat + 1)‖ := by
        linarith
      have hbound' := hnext.trans hbound
      simpa [Nat.succ_eq_add_one, Finset.sum_range_succ, add_assoc, add_comm,
        add_left_comm] using hbound'

/-- Reconstruct the inverse-graph point and scaled iterate from the fixed
proximal residual. This is an elementary reconstruction, not a cited theorem. -/
private lemma broyden_scaled_residual_graph {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (run : VariableMetricProximalPoint T) (lambda : ℝ) (hlambda : 0 < lambda)
    (k : ℕ) (hc : run.c k = lambda) :
    let p := run.z k + run.d k
    let u := -(lambda⁻¹ • run.d k)
    let x := u + lambda⁻¹ • p
    p ∈ T.inverse u ∧ x = lambda⁻¹ • run.z k := by
  dsimp only
  rcases run.isResidual k with ⟨p, v, hv, hz, hd⟩
  have hp : run.z k + run.d k = p := by rw [hd]; abel
  have hdv : run.d k = -(lambda • v) := by rw [hd, hz, hc]; abel
  have hu : -(lambda⁻¹ • run.d k) = v := by
    rw [hdv]
    simp [smul_smul, ne_of_gt hlambda]
  constructor
  · rw [hp, hu]
    exact hv
  · simp only [smul_add]
    abel

/-- The algorithm's increments, including the inexact residual perturbation,
expressed in the scaled graph coordinates of the preceding lemma. -/
private lemma broyden_scaled_secant_identities {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (run : VariableMetricProximalPoint T) (lambda : ℝ) (hlambda : 0 < lambda)
    (k : ℕ) (hc : run.c k = lambda) (hc_next : run.c (k + 1) = lambda) :
    let p := fun j => run.z j + run.d j
    let u := fun j => -(lambda⁻¹ • run.d j)
    let x := fun j => u j + lambda⁻¹ • p j
    let eta := fun j => run.w j - run.d j
    run.z (k + 1) - run.z k = lambda • (x (k + 1) - x k) ∧
      run.w k - run.w (k + 1) =
        lambda • (u (k + 1) - u k) + eta k - eta (k + 1) := by
  dsimp only
  constructor
  · rw [(broyden_scaled_residual_graph run lambda hlambda (k + 1) hc_next).2,
      (broyden_scaled_residual_graph run lambda hlambda k hc).2]
    simp [smul_sub, smul_smul, ne_of_gt hlambda]
  · simp only [smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ (ne_of_gt hlambda),
      one_smul]
    abel

/-- Norm estimate transporting scaled secant errors to perturbed algorithm
increments. Every vector norm here is Euclidean. -/
private lemma broyden_scaled_secant_error_bound {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (S D du dx eta eta_next : EuclideanSpace ℝ (Fin n))
    (lambda : ℝ) (hlambda : 0 < lambda) (hS : S ≠ 0)
    (hscale : S = lambda • dx)
    (hperturb : D = lambda • du + eta - eta_next) :
    ‖D - G S‖ / ‖S‖ ≤ ‖du - G dx‖ / ‖dx‖ +
      (‖eta‖ + ‖eta_next‖) / ‖S‖ := by
  have hlambda_ne : lambda ≠ 0 := ne_of_gt hlambda
  have hdx : dx ≠ 0 := by
    intro hzero
    apply hS
    simp [hscale, hzero]
  have hnorm : ‖S‖ = lambda * ‖dx‖ := by
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hlambda]
  have herror : D - G S = lambda • (du - G dx) + eta - eta_next := by
    rw [hperturb, hscale, map_smul, smul_sub]
    abel
  have hbound : ‖D - G S‖ ≤ lambda * ‖du - G dx‖ + (‖eta‖ + ‖eta_next‖) := by
    rw [herror]
    calc
      _ ≤ ‖lambda • (du - G dx) + eta‖ + ‖eta_next‖ := norm_sub_le _ _
      _ ≤ (‖lambda • (du - G dx)‖ + ‖eta‖) + ‖eta_next‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlambda]; ring
  calc
    _ ≤ (lambda * ‖du - G dx‖ + (‖eta‖ + ‖eta_next‖)) / ‖S‖ :=
      div_le_div_of_nonneg_right hbound (norm_nonneg _)
    _ = _ := by
      rw [add_div, hnorm]
      congr 1
      field_simp

/-- Tail displacement control from the active reset rule.  This concerns the
Euclidean displacement, not the default norm of its coordinate function. -/
private lemma broyden_active_acceptance {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (alg : BroydenUpdating T) (k1 : ℕ) (hk1 : 0 < k1)
    (hmargin : ∀ k ≥ k1, (1 / 6 : ℝ) ≤ alg.xi k * alg.gammaTilde k) :
    ∀ k ≥ k1,
      let sigma := alg.xi k * alg.gammaTilde k
      let S := alg.run.z (k + 1) - alg.run.z k
      0 ≤ sigma ∧ sigma ≤ alg.gamma k ∧ alg.gamma k ≤ (1 / 3 : ℝ) ∧
        ‖S - alg.run.w k‖ ≤ sigma * ‖alg.run.w k‖ ∧
        (2 / 3 : ℝ) * ‖alg.run.w k‖ ≤ ‖S‖ ∧
        ‖S‖ ≤ (4 / 3 : ℝ) * ‖alg.run.w k‖ ∧ S ≠ 0 := by
  intro k hk
  dsimp only
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
    cases k with
    | zero => omega
    | succ j => exact ⟨j, rfl⟩
  have hm := hmargin (j + 1) hk
  have he := alg.estimate j
  have hx := alg.xi_range j
  have hsigma : 0 ≤ alg.xi (j + 1) * alg.gammaTilde (j + 1) := by linarith
  have hsigma_le : alg.xi (j + 1) * alg.gammaTilde (j + 1) ≤
      alg.gamma (j + 1) := by
    change _ ≤ acceptanceParameter _ _ _
    nlinarith
  have hgamma_pos : 0 < alg.gamma (j + 1) := by linarith
  have hr : alg.run.d (j + 1) ≠ 0 := by
    intro hr
    have : alg.gamma (j + 1) = 0 := by
      simp [BroydenUpdating.gamma, acceptanceParameter, hr]
    linarith
  have hgamma_le : alg.gamma (j + 1) ≤ (1 / 3 : ℝ) := by
    unfold BroydenUpdating.gamma acceptanceParameter
    have hp : 0 < ‖alg.run.d (j + 1)‖ := norm_pos_iff.mpr hr
    have hd : 0 < 2 * ‖alg.run.z (j + 1) - alg.zbar‖ +
        3 * ‖alg.run.d (j + 1)‖ := by
      nlinarith [norm_nonneg (alg.run.z (j + 1) - alg.zbar)]
    rw [div_le_iff₀ hd]
    nlinarith [norm_nonneg (alg.run.z (j + 1) - alg.zbar)]
  have hw : alg.run.w (j + 1) ≠ 0 := by
    intro hw
    have hh := alg.run.relative_error (j + 1)
    simp only [hw, zero_sub, norm_neg, norm_zero, mul_zero] at hh
    exact hr (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  have ha : ‖(alg.run.z (j + 1 + 1) - alg.run.z (j + 1)) -
      alg.run.w (j + 1)‖ ≤
      alg.xi (j + 1) * alg.gammaTilde (j + 1) * ‖alg.run.w (j + 1)‖ := by
    rw [alg.run.step]
    simp only [add_sub_cancel_left]
    have hreset := alg.reset_rule j
    split_ifs at hreset with ht
    · have hid : alg.run.H (j + 1) (alg.run.w (j + 1)) = alg.run.w (j + 1) := by
        rw [← alg.metric_eq, hreset, Matrix.one_mulVec, WithLp.toLp_ofLp]
      rw [hid, sub_self, norm_zero]
      exact mul_nonneg hsigma (norm_nonneg _)
    · have hbound := le_of_not_gt ht
      have htransport :
          (WithLp.toLp 2 ((1 - alg.Hhat (j + 1)) *ᵥ
            WithLp.ofLp (alg.run.w (j + 1))) : EuclideanSpace ℝ (Fin n)) =
          alg.run.w (j + 1) - alg.run.H (j + 1) (alg.run.w (j + 1)) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, WithLp.toLp_sub,
          WithLp.toLp_ofLp, ← hreset, alg.metric_eq]
      rw [htransport, norm_sub_rev] at hbound
      exact hbound
  have hdefect : ‖(alg.run.z (j + 1 + 1) - alg.run.z (j + 1)) -
      alg.run.w (j + 1)‖ ≤ (1 / 3 : ℝ) * ‖alg.run.w (j + 1)‖ := by
    exact ha.trans (mul_le_mul_of_nonneg_right (hsigma_le.trans hgamma_le) (norm_nonneg _))
  have hlo := norm_sub_norm_le (alg.run.w (j + 1))
    (alg.run.z (j + 1 + 1) - alg.run.z (j + 1))
  rw [norm_sub_rev (alg.run.w (j + 1))
    (alg.run.z (j + 1 + 1) - alg.run.z (j + 1))] at hlo
  have hhi := norm_sub_norm_le (alg.run.z (j + 1 + 1) - alg.run.z (j + 1))
    (alg.run.w (j + 1))
  refine ⟨hsigma, hsigma_le, hgamma_le, ha, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · intro hz
    have hp := norm_pos_iff.mpr hw
    rw [hz, zero_sub, norm_neg] at hdefect
    linarith

/-- Pythagorean descent and nonexpansiveness of the fixed proximal residual.
Inverse-graph monotonicity is an explicit hypothesis, not a consequence of
quadratic growth. -/
private lemma broyden_resolvent_geometry {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (run : VariableMetricProximalPoint T) (zbar : EuclideanSpace ℝ (Fin n))
    (hzbar : 0 ∈ T zbar) (hmono : T.inverse.IsMonotone)
    (lambda : ℝ) (hlambda : 0 < lambda) (hc : ∀ k, run.c k = lambda) :
    (∀ k, ‖run.z k + run.d k - zbar‖ ^ 2 + ‖run.d k‖ ^ 2 ≤
      ‖run.z k - zbar‖ ^ 2) ∧
    (∀ i j, ‖run.d i - run.d j‖ ≤ ‖run.z i - run.z j‖) := by
  have hgraph k := (broyden_scaled_residual_graph run lambda hlambda k (hc k)).1
  have hsign (a b : EuclideanSpace ℝ (Fin n))
      (h : 0 ≤ inner ℝ a (-(lambda⁻¹ • b))) : inner ℝ a b ≤ 0 := by
    rw [inner_neg_right, inner_smul_right] at h
    have hi : 0 < lambda⁻¹ := inv_pos.mpr hlambda
    nlinarith
  constructor
  · intro k
    have hm := hmono _ (hgraph k) zbar hzbar
    simp only [sub_zero] at hm
    have hs := hsign _ _ hm
    have hv : run.z k - zbar = (run.z k + run.d k - zbar) + (-run.d k) := by abel
    rw [hv, norm_add_sq_real, norm_neg, inner_neg_right]
    linarith
  · intro i j
    have hm := hmono _ (hgraph i) _ (hgraph j)
    have hu : -(lambda⁻¹ • run.d i) - -(lambda⁻¹ • run.d j) =
        -(lambda⁻¹ • (run.d i - run.d j)) := by module
    rw [hu] at hm
    have hs := hsign _ _ hm
    have hv : run.z i + run.d i - (run.z j + run.d j) =
        (run.z i - run.z j) + (run.d i - run.d j) := by abel
    rw [hv, inner_add_left, real_inner_self_eq_norm_sq] at hs
    have hcs := real_inner_le_norm (-(run.z i - run.z j)) (run.d i - run.d j)
    rw [inner_neg_left, norm_neg] at hcs
    nlinarith [norm_nonneg (run.d i - run.d j), norm_nonneg (run.z i - run.z j)]

/-- Eventual descent for the actual active metrics, obtained before any
matrix boundedness argument.  Convergence is a conclusion of this helper. -/
private lemma broyden_tail_descent {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (alg : BroydenUpdating T) (hmono : T.inverse.IsMonotone)
    (lambda : ℝ) (hlambda : 0 < lambda) (hc : ∀ k, alg.run.c k = lambda)
    (k1 : ℕ) (hk1 : 0 < k1)
    (hmargin : ∀ k ≥ k1, (1 / 6 : ℝ) ≤ alg.xi k * alg.gammaTilde k) :
    ∃ K ≥ k1,
      (∀ k ≥ K, alg.run.delta k ≤ (1 / 20 : ℝ) ∧
        ‖(alg.run.z (k + 1) - alg.run.z k) - alg.run.d k‖ ≤
          (3 / 2 : ℝ) * alg.gamma k * ‖alg.run.d k‖ ∧
        ‖alg.run.z (k + 1) - alg.zbar‖ ≤
          (17 / 18 : ℝ) * ‖alg.run.z k - alg.zbar‖) ∧
      Filter.Tendsto alg.run.z Filter.atTop (nhds alg.zbar) := by
  have ha := broyden_active_acceptance alg k1 hk1 hmargin
  have hg := (broyden_resolvent_geometry alg.run alg.zbar alg.isSolution hmono
    lambda hlambda hc).1
  have ht := (tendsto_order.1 alg.run.delta_summable.tendsto_atTop_zero).2
    (1 / 20 : ℝ) (by norm_num)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp ht
  let K := max k1 K0
  have hK : k1 ≤ K := le_max_left _ _
  have hsmall : ∀ k ≥ K, alg.run.delta k ≤ (1 / 20 : ℝ) := by
    intro k hk
    exact (hK0 k ((le_max_right _ _).trans hk)).le
  have hstep : ∀ k ≥ K,
      ‖(alg.run.z (k + 1) - alg.run.z k) - alg.run.d k‖ ≤
        (3 / 2 : ℝ) * alg.gamma k * ‖alg.run.d k‖ ∧
      ‖alg.run.z (k + 1) - alg.zbar‖ ≤ (17 / 18 : ℝ) * ‖alg.run.z k - alg.zbar‖ := by
    intro k hk
    have hak := ha k (hK.trans hk)
    dsimp only at hak
    let R := ‖alg.run.z k - alg.zbar‖
    let a := ‖alg.run.d k‖
    let b := ‖alg.run.z k + alg.run.d k - alg.zbar‖
    let W := ‖alg.run.w k‖
    let t := ‖(alg.run.z (k + 1) - alg.run.z k) - alg.run.d k‖
    let g := alg.gamma k
    let d := alg.run.delta k
    have hR : 0 ≤ R := norm_nonneg _
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hW : 0 ≤ W := norm_nonneg _
    have ht0 : 0 ≤ t := norm_nonneg _
    have hd0 : 0 ≤ d := alg.run.delta_nonneg k
    have hd1 : d ≤ 1 / 20 := hsmall k hk
    have hg0 : (1 / 6 : ℝ) ≤ g := (hmargin k (hK.trans hk)).trans hak.2.1
    have hg1 : g ≤ 1 / 3 := hak.2.2.1
    have hpyth : b ^ 2 + a ^ 2 ≤ R ^ 2 := hg k
    have hrel := alg.run.relative_error k
    have hWa : W - a ≤ d * W := (norm_sub_norm_le _ _).trans hrel
    have hta : t ≤ (g + d) * W := by
      have htri : t ≤ ‖(alg.run.z (k + 1) - alg.run.z k) - alg.run.w k‖ +
          ‖alg.run.w k - alg.run.d k‖ := by
        calc
          _ = ‖((alg.run.z (k + 1) - alg.run.z k) - alg.run.w k) +
            (alg.run.w k - alg.run.d k)‖ := by dsimp [t]; congr 1 <;> abel
          _ ≤ _ := norm_add_le _ _
      have hs := mul_le_mul_of_nonneg_right hak.2.1 hW
      nlinarith only [htri, hak.2.2.2.1, hs, hrel]
    have ha_pos : 0 < a := by
      by_contra hh
      have hz : alg.run.d k = 0 := norm_eq_zero.mp (by
        dsimp [a] at hh ⊢
        linarith only [hh, norm_nonneg (alg.run.d k)])
      have : g = 0 := by simp [g, BroydenUpdating.gamma, acceptanceParameter, hz]
      linarith only [this, hg0]
    have hden : 0 < 2 * R + 3 * a := by positivity
    have hgamma : g * (2 * R + 3 * a) = a := by
      dsimp [g, BroydenUpdating.gamma, acceptanceParameter, R, a]
      exact div_mul_cancel₀ _ (ne_of_gt hden)
    have hratio : (2 / 3 : ℝ) * R ≤ a := by
      nlinarith only [hgamma, mul_nonneg (sub_nonneg.mpr hg0) hden.le]
    have haR : a ≤ R := by nlinarith only [hpyth, sq_nonneg b, ha0, hR]
    have hRp : 0 < R := ha_pos.trans_le haR
    have hcoeff : g + d ≤ (3 / 2 : ℝ) * g * (1 - d) := by
      have hgd := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ g by linarith)
      nlinarith only [hgd, hg0, hd1]
    have hdefect : t ≤ (3 / 2 : ℝ) * g * a := by
      have h1 := mul_le_mul_of_nonneg_right hcoeff hW
      have h2 := mul_le_mul_of_nonneg_left hWa (show 0 ≤ (3 / 2 : ℝ) * g by linarith)
      nlinarith only [hta, h1, h2]
    have htR : t * R ≤ (3 / 8 : ℝ) * a ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hdefect hR
      have h2 : 4 * g * R ≤ a := by
        have h3 := mul_nonneg (show 0 ≤ g by linarith) (show 0 ≤ 3 * a - 2 * R by linarith)
        nlinarith only [hgamma, h3]
      nlinarith only [h1, mul_le_mul_of_nonneg_right h2 ha0]
    have hblinear : 2 * R * b ≤ 2 * R ^ 2 - a ^ 2 := by
      nlinarith only [hpyth, sq_nonneg (R - b)]
    have hasq : (4 / 9 : ℝ) * R ^ 2 ≤ a ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ a - 2 / 3 * R by linarith only [hratio])
        (show 0 ≤ a + 2 / 3 * R by positivity)]
    have hsum : b + t ≤ (17 / 18 : ℝ) * R := by
      nlinarith only [hblinear, htR, hasq, hRp]
    refine ⟨hdefect, ?_⟩
    have htri : ‖alg.run.z (k + 1) - alg.zbar‖ ≤ b + t := by
      calc
        _ = ‖(alg.run.z k + alg.run.d k - alg.zbar) +
          ((alg.run.z (k + 1) - alg.run.z k) - alg.run.d k)‖ := by congr 1 <;> abel
        _ ≤ _ := norm_add_le _ _
    exact htri.trans hsum
  refine ⟨K, hK, fun k hk => ⟨hsmall k hk, (hstep k hk).1, (hstep k hk).2⟩, ?_⟩
  have hgeom := external_geometric_iteration (fun m => alg.run.z (m + K)) alg.zbar
    (17 / 18 : ℝ) (by norm_num) (fun m => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (hstep (m + K) (Nat.le_add_left _ _)).2)
  have hlim : Filter.Tendsto (fun m => ‖alg.run.z (m + K) - alg.zbar‖)
      Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun m => norm_nonneg _) hgeom
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 17 / 18) (by norm_num : (17 / 18 : ℝ) < 1)).const_mul
        ‖alg.run.z (0 + K) - alg.zbar‖
  have hz := tendsto_iff_norm_sub_tendsto_zero.mpr hlim
  exact (Filter.tendsto_add_atTop_iff_nat K).mp hz

/-- Differentiability sharpens eventual descent to contraction in the scaled
inverse-graph argument.  The lower bound `K` can be the descent index. -/
private lemma broyden_local_residual_contraction {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (alg : BroydenUpdating T) (hmono : T.inverse.IsMonotone)
    (J : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (H : HasSetValuedQuadraticGrowthAt T.inverse 0 alg.zbar J)
    (lambda jBound : ℝ) (hJ_nonneg : 0 ≤ jBound)
    (hJ_bound : ∀ v, ‖J v‖ ≤ jBound * ‖v‖)
    (hlambda : 16 * jBound < lambda) (hc : ∀ k, alg.run.c k = lambda)
    (k1 : ℕ) (hk1 : 0 < k1)
    (hmargin : ∀ k ≥ k1, (1 / 6 : ℝ) ≤ alg.xi k * alg.gammaTilde k)
    (K : ℕ) :
    ∃ L ≥ K, ∀ k ≥ L,
      ‖alg.run.z k + alg.run.d k - alg.zbar‖ ≤ ‖alg.run.d k‖ / 8 ∧
      ‖-(lambda⁻¹ • alg.run.d k)‖ ≤ H.radius ∧
      ‖-(lambda⁻¹ • alg.run.d (k + 1))‖ ≤
        (5 / 7 : ℝ) * ‖-(lambda⁻¹ • alg.run.d k)‖ := by
  have hl : 0 < lambda := by linarith
  obtain ⟨D, hD, hdescent, hz⟩ :=
    broyden_tail_descent alg hmono lambda hl hc k1 hk1 hmargin
  have hgeom := (broyden_resolvent_geometry alg.run alg.zbar alg.isSolution hmono
    lambda hl hc).1
  have hr_le : ∀ k, ‖alg.run.d k‖ ≤ ‖alg.run.z k - alg.zbar‖ := by
    intro k
    nlinarith only [hgeom k, sq_nonneg ‖alg.run.z k + alg.run.d k - alg.zbar‖,
      norm_nonneg (alg.run.d k), norm_nonneg (alg.run.z k - alg.zbar)]
  have hr_zero : Filter.Tendsto (fun k => ‖alg.run.d k‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun k => norm_nonneg _) hr_le
      (tendsto_iff_norm_sub_tendsto_zero.mp hz)
  let u := fun k => -(lambda⁻¹ • alg.run.d k)
  have hu_norm : ∀ k, ‖u k‖ = lambda⁻¹ * ‖alg.run.d k‖ := by
    intro k
    simp only [u, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl)]
  have hu_zero : Filter.Tendsto (fun k => ‖u k‖) Filter.atTop (nhds 0) := by
    simp_rw [hu_norm]
    simpa using hr_zero.const_mul lambda⁻¹
  obtain ⟨rho, hrho, hfirst⟩ := H.differentiable.first_order
    (lambda / 16) (by positivity)
  have hnear := (tendsto_order.1 hu_zero).2 (min rho H.radius)
    (lt_min hrho H.radius_pos)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hnear
  let L := max K (max D U)
  have hLD : D ≤ L := (le_max_left D U).trans (le_max_right K _)
  have hLU : U ≤ L := (le_max_right D U).trans (le_max_right K _)
  have hp : ∀ k ≥ L, ‖alg.run.z k + alg.run.d k - alg.zbar‖ ≤ ‖alg.run.d k‖ / 8 := by
    intro k hk
    have hball : ‖u k - 0‖ ≤ rho := by
      simpa only [sub_zero] using (hU k (hLU.trans hk)).le.trans (min_le_left _ _)
    have hrem := (hfirst (u k) hball).2 _
      (broyden_scaled_residual_graph alg.run lambda hl k (hc k)).1
    simp only [sub_zero] at hrem
    have htri := norm_sub_norm_le (alg.run.z k + alg.run.d k - alg.zbar) (J (u k))
    have hJ := hJ_bound (u k)
    have htotal : ‖alg.run.z k + alg.run.d k - alg.zbar‖ ≤
        (lambda / 16 + jBound) * ‖u k‖ := by
      nlinarith only [hrem, htri, hJ]
    rw [hu_norm] at htotal
    have hcoeff : (lambda / 16 + jBound) * lambda⁻¹ ≤ (1 / 8 : ℝ) := by
      apply (mul_le_mul_iff_left₀ hl).mp
      have hinv : lambda * lambda⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
      calc
        ((lambda / 16 + jBound) * lambda⁻¹) * lambda = lambda / 16 + jBound := by
          calc
            _ = (lambda / 16 + jBound) * (lambda * lambda⁻¹) := by ring
            _ = _ := by rw [hinv, mul_one]
        _ ≤ (1 / 8) * lambda := by linarith only [hlambda]
    have hh := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (alg.run.d k))
    nlinarith only [htotal, hh]
  refine ⟨L, le_max_left _ _, ?_⟩
  intro k hk
  refine ⟨hp k hk, (hU k (hLU.trans hk)).le.trans (min_le_right _ _), ?_⟩
  have hkn : L ≤ k + 1 := by omega
  have hdef := (hdescent k (hLD.trans hk)).2.1
  have hthird := (broyden_active_acceptance alg k1 hk1 hmargin k
    (hD.trans (hLD.trans hk))).2.2.1
  have hupper : ‖alg.run.z (k + 1) - alg.zbar‖ ≤ (5 / 8 : ℝ) * ‖alg.run.d k‖ := by
    have htri : ‖alg.run.z (k + 1) - alg.zbar‖ ≤
        ‖alg.run.z k + alg.run.d k - alg.zbar‖ +
          ‖(alg.run.z (k + 1) - alg.run.z k) - alg.run.d k‖ := by
      calc
        _ = ‖(alg.run.z k + alg.run.d k - alg.zbar) +
          ((alg.run.z (k + 1) - alg.run.z k) - alg.run.d k)‖ := by congr 1 <;> abel
        _ ≤ _ := norm_add_le _ _
    have hh := mul_le_mul_of_nonneg_right hthird (norm_nonneg (alg.run.d k))
    nlinarith only [htri, hp k hk, hdef, hh]
  have hlower : (7 / 8 : ℝ) * ‖alg.run.d (k + 1)‖ ≤ ‖alg.run.z (k + 1) - alg.zbar‖ := by
    have htri : ‖alg.run.d (k + 1)‖ ≤
        ‖alg.run.z (k + 1) + alg.run.d (k + 1) - alg.zbar‖ +
          ‖alg.run.z (k + 1) - alg.zbar‖ := by
      calc
        _ = ‖(alg.run.z (k + 1) + alg.run.d (k + 1) - alg.zbar) -
          (alg.run.z (k + 1) - alg.zbar)‖ := by congr 1 <;> abel
        _ ≤ _ := norm_sub_le _ _
    linarith only [htri, hp (k + 1) hkn]
  change ‖u (k + 1)‖ ≤ (5 / 7 : ℝ) * ‖u k‖
  rw [hu_norm, hu_norm]
  have hh : ‖alg.run.d (k + 1)‖ ≤ (5 / 7 : ℝ) * ‖alg.run.d k‖ := by
    linarith only [hlower, hupper]
  nlinarith only [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hl.le)]

/-- Summable normalized inexactness on any sufficiently small-error tail.
The denominator is the Euclidean iterate displacement throughout. -/
private lemma broyden_normalized_inexactness {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (alg : BroydenUpdating T) (hmono : T.inverse.IsMonotone)
    (lambda : ℝ) (hlambda : 0 < lambda) (hc : ∀ k, alg.run.c k = lambda)
    (k1 : ℕ) (hk1 : 0 < k1)
    (hmargin : ∀ k ≥ k1, (1 / 6 : ℝ) ≤ alg.xi k * alg.gammaTilde k)
    (K : ℕ) (hK : k1 ≤ K)
    (hdelta : ∀ k ≥ K, alg.run.delta k ≤ (1 / 20 : ℝ)) :
    let eta := fun k => alg.run.w k - alg.run.d k
    let S := fun k => alg.run.z (k + 1) - alg.run.z k
    (∀ k ≥ K, (‖eta k‖ + ‖eta (k + 1)‖) / ‖S k‖ ≤
      2 * alg.run.delta k + 3 * alg.run.delta (k + 1)) ∧
    Summable (fun m : ℕ => (‖eta (m + K)‖ + ‖eta (m + K + 1)‖) / ‖S (m + K)‖) := by
  dsimp only
  have ha := broyden_active_acceptance alg k1 hk1 hmargin
  have hg := (broyden_resolvent_geometry alg.run alg.zbar alg.isSolution hmono
    lambda hlambda hc).2
  have hbound : ∀ k ≥ K,
      (‖alg.run.w k - alg.run.d k‖ + ‖alg.run.w (k + 1) - alg.run.d (k + 1)‖) /
        ‖alg.run.z (k + 1) - alg.run.z k‖ ≤
          2 * alg.run.delta k + 3 * alg.run.delta (k + 1) := by
    intro k hk
    have hak := ha k (hK.trans hk)
    dsimp only at hak
    have hkn : K ≤ k + 1 := by omega
    let V := ‖alg.run.z (k + 1) - alg.run.z k‖
    let W := ‖alg.run.w k‖
    let Wn := ‖alg.run.w (k + 1)‖
    let a := ‖alg.run.d k‖
    let an := ‖alg.run.d (k + 1)‖
    have hV : 0 < V := norm_pos_iff.mpr hak.2.2.2.2.2.2
    have hW : W ≤ (3 / 2 : ℝ) * V := by linarith only [hak.2.2.2.2.1]
    have hrel := alg.run.relative_error k
    have hreln := alg.run.relative_error (k + 1)
    have haW : a ≤ (21 / 20 : ℝ) * W := by
      have htri := norm_sub_norm_le (alg.run.d k) (alg.run.w k)
      rw [norm_sub_rev (alg.run.d k) (alg.run.w k)] at htri
      have hh := mul_le_mul_of_nonneg_right (hdelta k hk) (norm_nonneg (alg.run.w k))
      linarith only [htri, hrel, hh]
    have han : an ≤ a + V := by
      have htri : an ≤ ‖alg.run.d (k + 1) - alg.run.d k‖ + a := by
        calc
          _ = ‖(alg.run.d (k + 1) - alg.run.d k) + alg.run.d k‖ := by
            dsimp [an]; rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith only [htri, hg (k + 1) k]
    have hWn : Wn ≤ 3 * V := by
      have htri := norm_sub_norm_le (alg.run.w (k + 1)) (alg.run.d (k + 1))
      have hh := mul_le_mul_of_nonneg_right (hdelta (k + 1) hkn)
        (norm_nonneg (alg.run.w (k + 1)))
      linarith only [htri, hreln, hh, han, haW, hW, hV]
    have he : ‖alg.run.w k - alg.run.d k‖ ≤ 2 * alg.run.delta k * V := by
      have hh := mul_le_mul_of_nonneg_left hW (alg.run.delta_nonneg k)
      have hp := mul_nonneg (alg.run.delta_nonneg k) hV.le
      nlinarith only [hrel, hh, hp]
    have hen : ‖alg.run.w (k + 1) - alg.run.d (k + 1)‖ ≤
        3 * alg.run.delta (k + 1) * V := by
      have hh := mul_le_mul_of_nonneg_left hWn (alg.run.delta_nonneg (k + 1))
      nlinarith only [hreln, hh]
    apply (div_le_iff₀ hV).2
    nlinarith only [he, hen]
  refine ⟨hbound, ?_⟩
  have hs0 : Summable (fun m : ℕ => alg.run.delta (m + K)) :=
    (summable_nat_add_iff K).mpr alg.run.delta_summable
  have hs1 : Summable (fun m : ℕ => alg.run.delta (m + K + 1)) := by
    simpa only [Nat.add_assoc] using
      (summable_nat_add_iff (K + 1)).mpr alg.run.delta_summable
  apply Summable.of_nonneg_of_le
    (fun m => div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    (fun m => hbound (m + K) (Nat.le_add_left _ _))
  exact (hs0.mul_left 2).add (hs1.mul_left 3)

/-- Coordinate reduction in dimension one. Matrix norms use the Frobenius
instance fixed above; the vector norm is Euclidean. The norm anchors are
`EuclideanSpace.norm_single` (now `PiLp.norm_single`) and
`Matrix.frobenius_norm_def`, rather than an identification of norms in general
dimension. -/
private lemma broyden_scalar_coordinates
    (v : EuclideanSpace ℝ (Fin 1)) (M : Matrix (Fin 1) (Fin 1) ℝ) :
    ‖v‖ = |v 0| ∧ ‖M‖ = |M 0 0| ∧
      (WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) : EuclideanSpace ℝ (Fin 1)) =
        M 0 0 • v := by
  have hv : v = EuclideanSpace.single 0 (v 0) := by
    ext i
    fin_cases i
    simp
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hv]
    simp
  · simp [Matrix.frobenius_norm_def]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  · ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]

/-- A real-linear map on Euclidean one-space is multiplication by its value
on the unit vector, with the corresponding scalar derivative bound. -/
private lemma broyden_scalar_derivative
    (J : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
    (jBound : ℝ) (hJ_nonneg : 0 ≤ jBound)
    (hJ_bound : ∀ v, ‖J v‖ ≤ jBound * ‖v‖) :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let j := (J e) 0
    (∀ v, J v = j • v) ∧ |j| ≤ jBound := by
  dsimp only
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hv (v : EuclideanSpace ℝ (Fin 1)) : v = v 0 • e := by
    ext i
    fin_cases i
    simp [e]
  constructor
  · intro v
    calc
      J v = v 0 • J e := by conv_lhs => rw [hv v, map_smul]
      _ = (J e) 0 • v := by
        ext i
        fin_cases i
        change v 0 * (J e) 0 = (J e) 0 * v 0
        ring
  · have hb := hJ_bound e
    rw [(broyden_scalar_coordinates (J e) 1).1] at hb
    simpa [e] using hb

/-- Scalar update/reset stability from the actual scalar secant limit. The
canonical `BroydenUpdating` fields supply both update and reset rules. The
inverse sequence here consists of scalar entries of the supplied inverse
matrices; inverse convergence is a conclusion, not a stability assumption. -/
private lemma broyden_scalar_update_stability
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))}
    (alg : BroydenUpdating T) (a : ℕ → ℝ) (g : ℝ) (hg : g ≠ 0)
    (hS : ∀ᶠ k : ℕ in Filter.atTop, alg.s k 0 ≠ 0)
    (hH : ∀ k, alg.H k 0 0 ≠ 0)
    (hsecant : Filter.Tendsto (fun k => alg.d k 0 / alg.s k 0)
      Filter.atTop (nhds g))
    (hmargin : ∀ᶠ k : ℕ in Filter.atTop,
      (1 / 6 : ℝ) ≤ alg.xi k * alg.gammaTilde k)
    (hclose : |g⁻¹ - 1| < (1 / 6 : ℝ))
    (hinverse : ∀ k, a k * alg.H k 0 0 = 1 ∧ alg.H k 0 0 * a k = 1) :
    (∃ K : ℕ, ∀ k ≥ K,
      dotProduct (alg.s k) (alg.H k *ᵥ alg.d k) ≠ 0 ∧
        alg.H (k + 1) 0 0 = alg.s k 0 / alg.d k 0 ∧
        alg.Hhat (k + 1) 0 0 = alg.s k 0 / alg.d k 0) ∧
      Filter.Tendsto (fun k => alg.H k 0 0) Filter.atTop (nhds g⁻¹) ∧
      Filter.Tendsto a Filter.atTop (nhds g) := by
  have hquot := hsecant.inv₀ hg
  have hquot' : Filter.Tendsto (fun k => alg.s k 0 / alg.d k 0)
      Filter.atTop (nhds g⁻¹) := by
    simpa only [inv_div] using hquot
  have hD : ∀ᶠ k : ℕ in Filter.atTop, alg.d k 0 ≠ 0 := by
    filter_upwards [hsecant.eventually (eventually_ne_nhds hg)] with k hk
    exact fun hd => hk (by simp [hd])
  have hnear : ∀ᶠ k : ℕ in Filter.atTop,
      |alg.s k 0 / alg.d k 0 - 1| < (1 / 6 : ℝ) := by
    exact (hquot'.sub_const 1).abs.eventually (gt_mem_nhds hclose)
  have hm : ∀ᶠ k : ℕ in Filter.atTop,
      (1 / 6 : ℝ) ≤ alg.xi (k + 1) * alg.gammaTilde (k + 1) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr Filter.tendsto_id |>.eventually hmargin
  have htail : ∀ᶠ k : ℕ in Filter.atTop,
      dotProduct (alg.s k) (alg.H k *ᵥ alg.d k) ≠ 0 ∧
        alg.H (k + 1) 0 0 = alg.s k 0 / alg.d k 0 ∧
        alg.Hhat (k + 1) 0 0 = alg.s k 0 / alg.d k 0 := by
    filter_upwards [hS, hD, hnear, hm] with k hs hd hn hm
    have hden : dotProduct (alg.s k) (alg.H k *ᵥ alg.d k) ≠ 0 := by
      simpa [dotProduct, Matrix.mulVec] using mul_ne_zero hs (mul_ne_zero (hH k) hd)
    have hhat : alg.Hhat (k + 1) 0 0 = alg.s k 0 / alg.d k 0 := by
      rw [alg.update]
      change (broydenUpdate (alg.H k) (alg.d k) (alg.s k)) 0 0 = _
      rw [broydenUpdate, if_neg hden]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      change alg.H k 0 0 + (dotProduct (alg.s k) (alg.H k *ᵥ alg.d k))⁻¹ *
        ((alg.s k 0 - (alg.H k *ᵥ alg.d k) 0) *
          ((alg.H k).transpose *ᵥ alg.s k) 0) = _
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply]
      field_simp [hs, hd, hH k]
      <;> ring
    have htest : ‖(WithLp.toLp 2 ((1 - alg.Hhat (k + 1)) *ᵥ
          WithLp.ofLp (alg.run.w (k + 1))) : EuclideanSpace ℝ (Fin 1))‖ ≤
        alg.xi (k + 1) * alg.gammaTilde (k + 1) * ‖alg.run.w (k + 1)‖ := by
      rw [(broyden_scalar_coordinates (alg.run.w (k + 1)) (1 - alg.Hhat (k + 1))).2.2,
        norm_smul, Real.norm_eq_abs]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, hhat]
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hn.le.trans hm) (norm_nonneg _)
    have hactive := alg.reset_rule k
    rw [if_neg (not_lt.mpr htest)] at hactive
    exact ⟨hden, by rw [hactive, hhat], hhat⟩
  have hhnext : Filter.Tendsto (fun k => alg.H (k + 1) 0 0)
      Filter.atTop (nhds g⁻¹) := hquot'.congr' (htail.mono fun k hk => hk.2.1.symm)
  have hh : Filter.Tendsto (fun k => alg.H k 0 0) Filter.atTop (nhds g⁻¹) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hhnext
  refine ⟨Filter.eventually_atTop.mp htail, hh, ?_⟩
  have haeq : a = fun k => (alg.H k 0 0)⁻¹ := by
    funext k
    apply (mul_right_cancel₀ (hH k))
    rw [(hinverse k).1, inv_mul_cancel₀ (hH k)]
  rw [haeq]
  simpa only [inv_inv] using hh.inv₀ (inv_ne_zero hg)

/-- First-order inverse-graph cancellation and normalized inexactness in
one-space. Convergence, residual nonvanishing, and the residual norm bound
are inputs already supplied by the earlier descent/geometry helpers. The
two normalized limits remain conclusions to prove. -/
private lemma broyden_scalar_residual_cancellation
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))}
    (alg : BroydenUpdating T)
    (J : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
    (hdiff : SetValuedDifferentiableAt T.inverse 0 alg.zbar J)
    (lambda j : ℝ) (hlambda : 0 < lambda)
    (hc : ∀ k, alg.run.c k = lambda) (hJ : ∀ v, J v = j • v)
    (hz : Filter.Tendsto alg.run.z Filter.atTop (nhds alg.zbar))
    (hr_le : ∀ k, ‖alg.run.d k‖ ≤ ‖alg.run.z k - alg.zbar‖)
    (hr_ne : ∀ᶠ k : ℕ in Filter.atTop, alg.run.d k ≠ 0) :
    let b := 1 + j / lambda
    Filter.Tendsto (fun k =>
      |(alg.run.z k - alg.zbar) 0 + b * alg.run.d k 0| / |alg.run.d k 0|)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k => |alg.run.w k 0 - alg.run.d k 0| / |alg.run.d k 0|)
      Filter.atTop (nhds 0) := by
  dsimp only
  have hnorm (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| :=
    (broyden_scalar_coordinates v 1).1
  have hrzero : Filter.Tendsto (fun k => ‖alg.run.d k‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun k => norm_nonneg _) hr_le
      (tendsto_iff_norm_sub_tendsto_zero.mp hz)
  let u := fun k => -(lambda⁻¹ • alg.run.d k)
  have hunorm k : ‖u k‖ = lambda⁻¹ * ‖alg.run.d k‖ := by
    simp only [u, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hlambda)]
  have huzero : Filter.Tendsto (fun k => ‖u k‖) Filter.atTop (nhds 0) := by
    simp_rw [hunorm]
    simpa using hrzero.const_mul lambda⁻¹
  have herr k :
      |(alg.run.z k - alg.zbar) 0 + (1 + j / lambda) * alg.run.d k 0| =
        ‖alg.run.z k + alg.run.d k - alg.zbar - J (u k)‖ := by
    rw [hnorm, hJ]
    congr 1
    simp only [u, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  constructor
  · refine tendsto_order.2 ⟨?_, ?_⟩
    · intro t ht
      exact Filter.Eventually.of_forall fun k =>
        ht.trans_le (div_nonneg (abs_nonneg _) (abs_nonneg _))
    · intro eps heps
      obtain ⟨rho, hrho, hfirst⟩ := hdiff.first_order (eps * lambda / 2) (by positivity)
      have hnear := (tendsto_order.1 huzero).2 rho hrho
      filter_upwards [hnear, hr_ne] with k hk hr
      have hrem := (hfirst (u k) (by simpa only [sub_zero] using hk.le)).2 _
        (broyden_scaled_residual_graph alg.run lambda hlambda k (hc k)).1
      simp only [sub_zero] at hrem
      rw [← herr k, hunorm, hnorm] at hrem
      have hrpos : 0 < |alg.run.d k 0| := by rw [← hnorm]; exact norm_pos_iff.mpr hr
      have hid : (eps * lambda / 2) * (lambda⁻¹ * |alg.run.d k 0|) =
          (eps / 2) * |alg.run.d k 0| := by field_simp [hlambda.ne'] <;> ring
      rw [hid] at hrem
      have hd : |(alg.run.z k - alg.zbar) 0 + (1 + j / lambda) * alg.run.d k 0| /
          |alg.run.d k 0| ≤ eps / 2 := (div_le_iff₀ hrpos).2 hrem
      exact hd.trans_lt (by linarith only [heps])
  · have hsmall := (tendsto_order.1 alg.run.delta_summable.tendsto_atTop_zero).2
      (1 / 2 : ℝ) (by norm_num)
    have hbound : ∀ᶠ k : ℕ in Filter.atTop,
        |alg.run.w k 0 - alg.run.d k 0| / |alg.run.d k 0| ≤ 2 * alg.run.delta k := by
      filter_upwards [hsmall, hr_ne] with k hk hr
      have hrel := alg.run.relative_error k
      have htri := norm_sub_norm_le (alg.run.w k) (alg.run.d k)
      have hW : ‖alg.run.w k‖ ≤ 2 * ‖alg.run.d k‖ := by
        have hp := mul_le_mul_of_nonneg_right hk.le (norm_nonneg (alg.run.w k))
        nlinarith only [hrel, htri, hp]
      have hb := hrel.trans (mul_le_mul_of_nonneg_left hW (alg.run.delta_nonneg k))
      rw [hnorm, hnorm] at hb
      change |alg.run.w k 0 - alg.run.d k 0| ≤ _ at hb
      apply (div_le_iff₀ (show 0 < |alg.run.d k 0| by
        rw [← hnorm]; exact norm_pos_iff.mpr hr)).2
      nlinarith only [hb]
    apply squeeze_zero' (Filter.Eventually.of_forall fun k =>
      div_nonneg (abs_nonneg _) (abs_nonneg _)) hbound
    simpa using alg.run.delta_summable.tendsto_atTop_zero.const_mul 2

/-- The scalar step identity turns the two cancellation limits and metric
convergence into the successive-error ratio limit. This helper has no matrix
boundedness or denominator conclusion and does not assume the ratio limit. -/
private lemma broyden_scalar_rate_from_cancellation
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))}
    (alg : BroydenUpdating T) (b : ℝ)
    (hr_le : ∀ k, ‖alg.run.d k‖ ≤ ‖alg.run.z k - alg.zbar‖)
    (hcancellation : Filter.Tendsto (fun k =>
      |(alg.run.z k - alg.zbar) 0 + b * alg.run.d k 0| / |alg.run.d k 0|)
      Filter.atTop (nhds 0))
    (hinexact : Filter.Tendsto
      (fun k => |alg.run.w k 0 - alg.run.d k 0| / |alg.run.d k 0|)
      Filter.atTop (nhds 0))
    (hmetric : Filter.Tendsto (fun k => alg.H k 0 0) Filter.atTop (nhds b))
    (hr_ne : ∀ᶠ k : ℕ in Filter.atTop, alg.run.d k ≠ 0) :
    SuperlinearlyConvergesTo alg.run.z alg.zbar := by
  have hnorm (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| :=
    (broyden_scalar_coordinates v 1).1
  have hlimit : Filter.Tendsto (fun k =>
      |(alg.run.z k - alg.zbar) 0 + b * alg.run.d k 0| / |alg.run.d k 0| +
        |alg.H k 0 0 - b| + |alg.H k 0 0| *
          (|alg.run.w k 0 - alg.run.d k 0| / |alg.run.d k 0|))
      Filter.atTop (nhds 0) := by
    simpa using (hcancellation.add (hmetric.sub_const b).abs).add
      (hmetric.abs.mul hinexact)
  have hbound : ∀ᶠ k : ℕ in Filter.atTop,
      ‖alg.run.z (k + 1) - alg.zbar‖ / ‖alg.run.z k - alg.zbar‖ ≤
        |(alg.run.z k - alg.zbar) 0 + b * alg.run.d k 0| / |alg.run.d k 0| +
          |alg.H k 0 0 - b| + |alg.H k 0 0| *
            (|alg.run.w k 0 - alg.run.d k 0| / |alg.run.d k 0|) := by
    filter_upwards [hr_ne] with k hr
    have hrpos : 0 < |alg.run.d k 0| := by rw [← hnorm]; exact norm_pos_iff.mpr hr
    have hle := hr_le k
    rw [hnorm, hnorm] at hle
    have hepos : 0 < |(alg.run.z k - alg.zbar) 0| := hrpos.trans_le hle
    have hstep : (alg.run.z (k + 1) - alg.zbar) 0 =
        (alg.run.z k - alg.zbar) 0 + alg.H k 0 0 * alg.run.w k 0 := by
      rw [alg.run.step, ← alg.metric_eq,
        (broyden_scalar_coordinates (alg.run.w k) (alg.H k)).2.2]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hnum : |(alg.run.z (k + 1) - alg.zbar) 0| ≤
        |(alg.run.z k - alg.zbar) 0 + b * alg.run.d k 0| +
          |alg.H k 0 0 - b| * |alg.run.d k 0| +
            |alg.H k 0 0| * |alg.run.w k 0 - alg.run.d k 0| := by
      rw [hstep]
      calc
        _ = |((alg.run.z k - alg.zbar) 0 + b * alg.run.d k 0) +
            (alg.H k 0 0 - b) * alg.run.d k 0 +
              alg.H k 0 0 * (alg.run.w k 0 - alg.run.d k 0)| := by congr 1; ring
        _ ≤ |(alg.run.z k - alg.zbar) 0 + b * alg.run.d k 0 +
              (alg.H k 0 0 - b) * alg.run.d k 0| +
            |alg.H k 0 0 * (alg.run.w k 0 - alg.run.d k 0)| := abs_add_le _ _
        _ ≤ (|(alg.run.z k - alg.zbar) 0 + b * alg.run.d k 0| +
              |(alg.H k 0 0 - b) * alg.run.d k 0|) +
            |alg.H k 0 0 * (alg.run.w k 0 - alg.run.d k 0)| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ = _ := by rw [abs_mul, abs_mul]
    rw [hnorm, hnorm]
    calc
      _ ≤ |(alg.run.z (k + 1) - alg.zbar) 0| / |alg.run.d k 0| :=
        div_le_div_of_nonneg_left (abs_nonneg _) hrpos hle
      _ ≤ (|(alg.run.z k - alg.zbar) 0 + b * alg.run.d k 0| +
          |alg.H k 0 0 - b| * |alg.run.d k 0| +
            |alg.H k 0 0| * |alg.run.w k 0 - alg.run.d k 0|) / |alg.run.d k 0| :=
        div_le_div_of_nonneg_right hnum hrpos.le
      _ = _ := by field_simp <;> ring
  exact squeeze_zero' (Filter.Eventually.of_forall fun k =>
    div_nonneg (norm_nonneg _) (norm_nonneg _)) hbound hlimit

/-- Provisional scalar local Broyden conclusion in the canonical Euclidean run
interface. The additional acceptance assumption uses the same fixed residual
as the run's absolute and relative errors. Exact source hypotheses of the
cited theorem remain unavailable; see the round-10 revision and feedback.
Inverse-graph monotonicity is an additional explicit restriction of this variant.
The hypothesis `hn_scalar` restricts this variant to dimension one; no
higher-dimensional matrix stability assertion is made.
The denominator concerns active matrices `alg.H`, not tentative `alg.Hhat`. -/
theorem external_broyden_superlinear_convergence {n : ℕ} (hn : 0 < n)
    (hn_scalar : n = 1)
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (alg : BroydenUpdating T)
    (J : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (lambda jBound : ℝ) (Hinv : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hH1 : HasSetValuedQuadraticGrowthAt T.inverse 0 alg.zbar J)
    (hzero : T.zeros = {alg.zbar})
    (hmono : T.inverse.IsMonotone)
    (hJ_nonneg : 0 ≤ jBound)
    (hJ_bound : ∀ x, ‖J x‖ ≤ jBound * ‖x‖)
    (hH2 : ∀ k, ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
      alg.run.H k) (alg.run.d k)‖ ≤ alg.gamma k * ‖alg.run.d k‖)
    (hH3 : ∀ k, alg.H k ≠ 1 →
      alg.run.delta k ≤ min 1 ‖alg.H k‖⁻¹ * (3 / 7 : ℝ) *
        (1 - alg.xi k) * alg.gammaTilde k)
    (hH4 : ∃ k1 : ℕ, 0 < k1 ∧ (∀ k, alg.run.c k = lambda) ∧
      lambda > 6 * jBound ∧ ∀ k ≥ k1, 1 / 6 ≤ alg.xi k * alg.gammaTilde k)
    (hlambda : lambda > 16 * jBound)
    (hinverse : ∀ k, Hinv k * alg.H k = 1 ∧ alg.H k * Hinv k = 1) :
    (∃ k0 : ℕ, ∀ k ≥ k0, dotProduct (alg.s k) (alg.H k *ᵥ alg.d k) ≠ 0) ∧
    (∃ C : ℝ, ∀ k, ‖alg.H k‖ ≤ C) ∧ (∃ C : ℝ, ∀ k, ‖Hinv k‖ ≤ C) ∧
    SuperlinearlyConvergesTo alg.run.z alg.zbar := by
  have hquadratic := hH1
  have hc := alg.run.c_ge_one
  have heps_nonneg := alg.run.eps_nonneg
  have hdelta_nonneg := alg.run.delta_nonneg
  have hiter := alg.run.step
  have habs := alg.run.absolute_error
  have hrel := alg.run.relative_error
  have hsum_eps := alg.run.eps_summable
  have hsum_delta := alg.run.delta_summable
  rcases hH4 with ⟨k1, hk1, hc_const, hlambda6, hreset_margin⟩
  have hlambda_pos : 0 < lambda := by
    nlinarith
  have hc_pos : ∀ k, 0 < alg.run.c k := by
    intro k
    linarith [hc k]
  have hc_eq_pos : ∀ k, alg.run.c k = lambda ∧ 0 < alg.run.c k := by
    intro k
    exact ⟨hc_const k, hc_pos k⟩
  have hreset_margin_tail : ∀ k ≥ k1, 0 < alg.xi k * alg.gammaTilde k := by
    intro k hk
    linarith [hreset_margin k hk]
  have hxi_nonneg : ∀ k, 0 ≤ alg.xi k := by
    intro k
    cases k with
    | zero => exact alg.xi_initial.1
    | succ k => nlinarith [(alg.xi_range k).1]
  have hestimate_tail : ∀ k ≥ k1,
      0 ≤ alg.gammaTilde k ∧ alg.gammaTilde k ≤ alg.gamma k := by
    intro k hk
    cases k with
    | zero => omega
    | succ j => exact alg.estimate j
  have hxi_pos_tail : ∀ k ≥ k1, 0 < alg.xi k := by
    intro k hk
    have hgammaTilde_nonneg := (hestimate_tail k hk).1
    nlinarith [hreset_margin_tail k hk, hxi_nonneg k]
  have hgammaTilde_pos_tail : ∀ k ≥ k1, 0 < alg.gammaTilde k := by
    intro k hk
    have hgamma_nonneg := (hestimate_tail k hk).1
    nlinarith [hreset_margin_tail k hk, hxi_nonneg k]
  have hgamma_pos_tail : ∀ k ≥ k1, 0 < alg.gamma k := by
    intro k hk
    exact (hgammaTilde_pos_tail k hk).trans_le (hestimate_tail k hk).2
  have hresidual_tail_nonzero : ∀ k ≥ k1, ∃ d ∈ proximalResidual T (alg.run.c k) (alg.run.z k),
      d ≠ 0 ∧ alg.gamma k = acceptanceParameter d (alg.run.z k) alg.zbar ∧
        ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - alg.run.H k) d‖ ≤
          alg.gamma k * ‖d‖ := by
    intro k hk
    let d := alg.run.d k
    have hd : d ∈ proximalResidual T (alg.run.c k) (alg.run.z k) := alg.run.isResidual k
    have hgamma : alg.gamma k = acceptanceParameter d (alg.run.z k) alg.zbar := rfl
    have haccept := hH2 k
    have hd_ne : d ≠ 0 := by
      intro hd_zero
      have : alg.gamma k = 0 := by
        rw [hgamma, hd_zero]
        simp [acceptanceParameter]
      linarith [hgamma_pos_tail k hk]
    exact ⟨d, hd, hd_ne, hgamma, haccept⟩
  have hgamma_le_third_tail : ∀ k ≥ k1, alg.gamma k ≤ 1 / 3 := by
    intro k hk
    rcases hresidual_tail_nonzero k hk with ⟨d, hd, hd_ne, hgamma, haccept⟩
    rw [hgamma, acceptanceParameter]
    have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    have hdenom_pos : 0 < 2 * ‖alg.run.z k - alg.zbar‖ + 3 * ‖d‖ := by
      nlinarith [norm_nonneg (alg.run.z k - alg.zbar)]
    rw [div_le_iff₀ hdenom_pos]
    nlinarith [norm_nonneg (alg.run.z k - alg.zbar)]
  obtain ⟨K, hK, hdescent, hz_converges⟩ :=
    broyden_tail_descent alg hmono lambda hlambda_pos hc_const k1 hk1 hreset_margin
  obtain ⟨L, hL, hlocal⟩ := broyden_local_residual_contraction alg hmono J hH1
    lambda jBound hJ_nonneg hJ_bound hlambda hc_const k1 hk1 hreset_margin K
  have hnormalized := broyden_normalized_inexactness alg hmono lambda hlambda_pos
    hc_const k1 hk1 hreset_margin L (hK.trans hL)
    (fun k hk => (hdescent k (hL.trans hk)).1)
  let Jc := J.toContinuousLinearMap
  have hJc : ‖Jc‖ ≤ jBound := Jc.opNorm_le_bound hJ_nonneg hJ_bound
  have hsmall : ‖-(lambda⁻¹ • Jc)‖ < 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlambda_pos)]
    have hj : ‖Jc‖ < lambda := by linarith only [hJc, hlambda, hJ_nonneg]
    calc
      lambda⁻¹ * ‖Jc‖ < lambda⁻¹ * lambda :=
        mul_lt_mul_of_pos_left hj (inv_pos.mpr hlambda_pos)
      _ = 1 := inv_mul_cancel₀ hlambda_pos.ne'
  have hunit : IsUnit ((1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) +
      lambda⁻¹ • Jc) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hsmall
  obtain ⟨U, hU⟩ := hunit
  let G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := ↑(U⁻¹)
  have hleft : G.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      lambda⁻¹ • Jc) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    change G * (1 + lambda⁻¹ • Jc) = 1
    rw [← hU]
    exact U.inv_mul
  have hright : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      lambda⁻¹ • Jc).comp G = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    change (1 + lambda⁻¹ • Jc) * G = 1
    rw [← hU]
    exact U.mul_inv
  let u := fun j => -(lambda⁻¹ • alg.run.d (j + L))
  let p := fun j => alg.run.z (j + L) + alg.run.d (j + L)
  have hsecants := external_secant_tail_estimate T.inverse 0 alg.zbar Jc G hH1
    (fun _ _ a b ha hb => hmono a ha b hb) lambda (5 / 7) hlambda_pos
    (by linarith only [hJc, hlambda, hJ_nonneg]) hleft hright (by norm_num) (by norm_num)
    u p
    (fun j => (broyden_scaled_residual_graph alg.run lambda hlambda_pos (j + L)
      (hc_const (j + L))).1)
    (by simpa only [u, zero_add, sub_zero] using (hlocal L le_rfl).2.1)
    (fun j => by
      simpa only [u, sub_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (hlocal (j + L) (Nat.le_add_left _ _)).2.2)
  let x := fun j => u j + lambda⁻¹ • p j
  let eclean := fun j => ‖(u (j + 1) - u j) - G (x (j + 1) - x j)‖ /
    ‖x (j + 1) - x j‖
  let eactual := fun j =>
    ‖(alg.run.w (j + L) - alg.run.w (j + L + 1)) -
      G (alg.run.z (j + L + 1) - alg.run.z (j + L))‖ /
        ‖alg.run.z (j + L + 1) - alg.run.z (j + L)‖
  have heclean : Summable eclean := hsecants.1
  have heactual : Summable eactual := by
    apply Summable.of_nonneg_of_le (fun j => div_nonneg (norm_nonneg _) (norm_nonneg _))
      (f := fun j => eclean j +
        (‖alg.run.w (j + L) - alg.run.d (j + L)‖ +
          ‖alg.run.w (j + L + 1) - alg.run.d (j + L + 1)‖) /
            ‖alg.run.z (j + L + 1) - alg.run.z (j + L)‖)
    · intro j
      have hj : k1 ≤ j + L := (hK.trans hL).trans (Nat.le_add_left _ _)
      have hS := (broyden_active_acceptance alg k1 hk1 hreset_margin (j + L) hj).2.2.2.2.2.2
      have hi := broyden_scaled_secant_identities alg.run lambda hlambda_pos (j + L)
        (hc_const (j + L)) (hc_const (j + L + 1))
      have hscale : alg.run.z (j + L + 1) - alg.run.z (j + L) =
          lambda • (x (j + 1) - x j) := by
        simpa only [x, u, p, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi.1
      have hperturb : alg.run.w (j + L) - alg.run.w (j + L + 1) =
          lambda • (u (j + 1) - u j) + (alg.run.w (j + L) - alg.run.d (j + L)) -
            (alg.run.w (j + L + 1) - alg.run.d (j + L + 1)) := by
        simpa only [u, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi.2
      exact broyden_scaled_secant_error_bound G _ _ _ _ _ _ lambda hlambda_pos
        hS hscale hperturb
    · exact heclean.add hnormalized.2
  have heactual_zero := heactual.tendsto_atTop_zero
  have heactual_tail_zero :
      Filter.Tendsto (fun k : ℕ => ∑' m : ℕ, eactual (m + k)) Filter.atTop (nhds 0) :=
    tendsto_sum_nat_add eactual
  -- All remaining norm identifications take place only in dimension one.
  subst n
  have hnorm (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| :=
    (broyden_scalar_coordinates v 1).1
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let j := (J e) 0
  let b := 1 + j / lambda
  have hjrepr : ∀ v, J v = j • v :=
    (broyden_scalar_derivative J jBound hJ_nonneg hJ_bound).1
  have hjbound : |j| ≤ jBound :=
    (broyden_scalar_derivative J jBound hJ_nonneg hJ_bound).2
  have hbsmall : |b - 1| < (1 / 16 : ℝ) := by
    dsimp only [b]
    rw [add_sub_cancel_left, abs_div, abs_of_pos hlambda_pos]
    apply (div_lt_iff₀ hlambda_pos).2
    linarith only [hjbound, hlambda]
  have hbpos : 0 < b := by
    have hh := (abs_lt.mp hbsmall).1
    linarith only [hh]
  have hG : ∀ v, G v = b⁻¹ • v := by
    intro v
    have hid := congrArg (fun F : EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) => F v) hleft
    change G (v + lambda⁻¹ • J v) = v at hid
    have hbv : v + lambda⁻¹ • J v = b • v := by
      rw [hjrepr]
      dsimp [b]
      simp only [div_eq_mul_inv]
      module
    rw [hbv, map_smul] at hid
    calc
      G v = b⁻¹ • (b • G v) := by simp [smul_smul, hbpos.ne']
      _ = b⁻¹ • v := by rw [hid]
  have hinvscalar : ∀ k, Hinv k 0 0 * alg.H k 0 0 = 1 ∧
      alg.H k 0 0 * Hinv k 0 0 = 1 := by
    intro k
    constructor
    · simpa [Matrix.mul_apply] using congrArg (fun M => M 0 0) (hinverse k).1
    · simpa [Matrix.mul_apply] using congrArg (fun M => M 0 0) (hinverse k).2
  have hHne : ∀ k, alg.H k 0 0 ≠ 0 := by
    intro k hh
    have hi := (hinvscalar k).1
    rw [hh, mul_zero] at hi
    norm_num at hi
  have hSscalar : ∀ᶠ k : ℕ in Filter.atTop, alg.s k 0 ≠ 0 := by
    apply Filter.eventually_atTop.2
    refine ⟨k1, ?_⟩
    intro k hk hs
    have hnz := (broyden_active_acceptance alg k1 hk1 hreset_margin k hk).2.2.2.2.2.2
    apply hnz
    ext i
    fin_cases i
    simpa only [BroydenUpdating.s, PiLp.zero_apply] using hs
  have hezero : Filter.Tendsto (fun k =>
      ‖(alg.run.w k - alg.run.w (k + 1)) -
        G (alg.run.z (k + 1) - alg.run.z k)‖ /
          ‖alg.run.z (k + 1) - alg.run.z k‖) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat L).mp heactual_zero
  have hsecant : Filter.Tendsto (fun k => alg.d k 0 / alg.s k 0)
      Filter.atTop (nhds b⁻¹) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have heabs : Filter.Tendsto (fun k => |alg.d k 0 / alg.s k 0 - b⁻¹|)
        Filter.atTop (nhds 0) := by
      apply hezero.congr'
      filter_upwards [hSscalar] with k hs
      rw [hG, hnorm, hnorm]
      simp only [BroydenUpdating.d, BroydenUpdating.s, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [← abs_div]
      congr 1
      have hs' : (alg.run.z (k + 1) - alg.run.z k) 0 ≠ 0 := hs
      simp only [PiLp.sub_apply] at hs'
      field_simp [hs', hbpos.ne'] <;> ring
    simpa only [Real.norm_eq_abs] using heabs
  have hmargin : ∀ᶠ k : ℕ in Filter.atTop,
      (1 / 6 : ℝ) ≤ alg.xi k * alg.gammaTilde k :=
    Filter.eventually_atTop.2 ⟨k1, hreset_margin⟩
  have hclose : |(b⁻¹)⁻¹ - 1| < (1 / 6 : ℝ) := by
    rw [inv_inv]
    exact hbsmall.trans (by norm_num : (1 / 16 : ℝ) < 1 / 6)
  have hstable := broyden_scalar_update_stability alg (fun k => Hinv k 0 0)
    b⁻¹ (inv_ne_zero hbpos.ne') hSscalar hHne hsecant hmargin hclose hinvscalar
  have hHlimit : Filter.Tendsto (fun k => alg.H k 0 0) Filter.atTop (nhds b) := by
    simpa only [inv_inv] using hstable.2.1
  obtain ⟨CH, hCH⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun k => alg.H k 0 0) hHlimit)
  obtain ⟨CI, hCI⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun k => Hinv k 0 0) hstable.2.2)
  have hrle : ∀ k, ‖alg.run.d k‖ ≤ ‖alg.run.z k - alg.zbar‖ := by
    have hgeom := (broyden_resolvent_geometry alg.run alg.zbar alg.isSolution hmono
      lambda hlambda_pos hc_const).1
    intro k
    nlinarith only [hgeom k, sq_nonneg ‖alg.run.z k + alg.run.d k - alg.zbar‖,
      norm_nonneg (alg.run.d k), norm_nonneg (alg.run.z k - alg.zbar)]
  have hrne : ∀ᶠ k : ℕ in Filter.atTop, alg.run.d k ≠ 0 := by
    apply Filter.eventually_atTop.2
    refine ⟨k1, ?_⟩
    intro k hk hr
    have hg := hgamma_pos_tail k hk
    have hh : alg.gamma k = 0 := by
      simp [BroydenUpdating.gamma, acceptanceParameter, hr]
    linarith only [hg, hh]
  have hcanc := broyden_scalar_residual_cancellation alg J hH1.differentiable
    lambda j hlambda_pos hc_const hjrepr hz_converges hrle hrne
  refine ⟨?_, ⟨CH, ?_⟩, ⟨CI, ?_⟩, ?_⟩
  · obtain ⟨K0, hK0⟩ := hstable.1
    exact ⟨K0, fun k hk => (hK0 k hk).1⟩
  · intro k
    rw [(broyden_scalar_coordinates (0 : EuclideanSpace ℝ (Fin 1)) (alg.H k)).2.1]
    simpa only [Real.norm_eq_abs] using hCH _ ⟨k, rfl⟩
  · intro k
    rw [(broyden_scalar_coordinates (0 : EuclideanSpace ℝ (Fin 1)) (Hinv k)).2.1]
    simpa only [Real.norm_eq_abs] using hCI _ ⟨k, rfl⟩
  · exact broyden_scalar_rate_from_cancellation alg b hrle hcanc.1 hcanc.2 hHlimit hrne

end

end BurkeQian
