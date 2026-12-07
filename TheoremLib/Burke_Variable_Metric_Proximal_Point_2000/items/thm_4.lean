import Mathlib
import Foundation.Convex.Subdifferential
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_4
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_5
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.thm_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.thm_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.prop_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.lem_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.lem_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_thm_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_3
namespace BurkeVariableMetric
open Filter
open scoped Topology InnerProductSpace Pointwise

/-- The residual estimate used to verify the BFGS safeguard on a tail. -/
private theorem tail_conjugation_safeguard_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H Hinv J : E →L[ℝ] E) (s : E)
    (lam rho eps zeta : ℝ)
    (hres : ‖H s - s - lam⁻¹ • H (J (Hinv s))‖ ≤ zeta * ‖s‖)
    (hmargin : ‖H.comp (J.comp Hinv)‖ / lam + zeta ≤ (rho - eps) / 2)
    (hlam : 0 < lam) :
    ‖s - H s‖ ≤ ((rho - eps) / 2) * ‖s‖ := by
  let R : E := H s - s - lam⁻¹ • H (J (Hinv s))
  have hrewrite : s - H s = -(lam⁻¹ • H (J (Hinv s))) - R := by
    dsimp [R]
    abel
  rw [hrewrite]
  calc
    ‖-(lam⁻¹ • H (J (Hinv s))) - R‖ ≤
        ‖lam⁻¹ • H (J (Hinv s))‖ + ‖R‖ := by simpa only [norm_neg] using norm_sub_le (-(lam⁻¹ • H (J (Hinv s)))) R
    _ ≤ (‖H.comp (J.comp Hinv)‖ / lam + zeta) * ‖s‖ := by
      have hop : ‖H (J (Hinv s))‖ ≤ ‖H.comp (J.comp Hinv)‖ * ‖s‖ := by
        simpa [ContinuousLinearMap.comp_apply] using
          (ContinuousLinearMap.le_opNorm (H.comp (J.comp Hinv)) s)
      have hfirst : ‖lam⁻¹ • H (J (Hinv s))‖ ≤
          (‖H.comp (J.comp Hinv)‖ / lam) * ‖s‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam]
        rw [← one_div]
        exact (mul_le_mul_of_nonneg_left hop (by positivity)).trans_eq (by ring)
      have hsecond : ‖R‖ ≤ zeta * ‖s‖ := by
        simpa [R] using hres
      linarith
    _ ≤ ((rho - eps) / 2) * ‖s‖ :=
      mul_le_mul_of_nonneg_right hmargin (norm_nonneg _)



/-- The finite-dimensional, reindexed BFGS tail used in Theorem 1 has strict
curvature, bounded direct and inverse matrices, and vanishing Dennis--Moré
residual.  This is the matrix part of the paper's symmetric-updating theorem;
it applies after transport through an orthonormal basis. -/
private theorem candidate_bfgs_matrix_tail {N : Type*} [Fintype N] [DecidableEq N]
    (B : ℕ → Matrix N N ℝ) (G : Matrix N N ℝ) (s y : ℕ → N → ℝ)
    (hB1 : (B 1).PosDef)
    (hupdate : ∀ k, 1 ≤ k → B (k + 1) = BFGS (B k) (y k) (s k))
    (hcurv : ∀ k, 0 < dotProduct (y k) (s k))
    (hG : G.PosDef) (eps : ℕ → ℝ)
    (herror : ∀ k, ‖y k - G.mulVec (s k)‖ / ‖s k‖ ≤ eps k)
    (hsum : Summable eps) :
    (∀ k, 0 < dotProduct (y k) (s k)) ∧
      Filter.Tendsto (fun k => ‖(B k - G).mulVec (s k)‖ / ‖s k‖)
        Filter.atTop (nhds 0) ∧
      Bornology.IsBounded
        (Set.range fun k : {k : ℕ // 1 ≤ k} => bfgsMatrixNorm (B k)) ∧
      ∃ Binv : ℕ → Matrix N N ℝ,
        (∀ k, 1 ≤ k → B k * Binv k = 1 ∧ Binv k * B k = 1) ∧
          Bornology.IsBounded
            (Set.range fun k : {k : ℕ // 1 ≤ k} => bfgsMatrixNorm (Binv k)) := by
  rcases byrd_nocedal_bfgs_conclusion B G s y hB1 hupdate hcurv hG eps herror hsum with
    ⟨hresidual, hbounded, Binv, hinv, hBinvbounded⟩
  exact ⟨hcurv, hresidual, hbounded, Binv, hinv, hBinvbounded⟩

open Filter SetValuedOperator
open scoped InnerProductSpace Topology

private theorem candidate_tendsto_of_tail
    {E : Type*} [TopologicalSpace E] {f : ℕ → E} {a : E} (K : ℕ)
    (hf : Tendsto (fun n => f (n + K)) atTop (nhds a)) :
    Tendsto f atTop (nhds a) := by
  rw [← Filter.map_add_atTop_eq_nat K]
  exact hf



open scoped InnerProductSpace

private theorem candidate_bfgs_next_inverse {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H Hnext B : E →L[ℝ] E) (s y : E)
    (hleft : ∀ x, B (H x) = x) (hright : ∀ x, H (B x) = x)
    (hBsym : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ)
    (hBpos : ∀ x, x ≠ 0 → 0 < ⟪x, B x⟫_ℝ)
    (hc : 0 < ⟪y, s⟫_ℝ)
    (hupdate : ∀ x, Hnext x = H x + (⟪s, x⟫_ℝ / ⟪y, s⟫_ℝ) • (s - H y)
      + (⟪s - H y, x⟫_ℝ / ⟪y, s⟫_ℝ) • s
      - ((⟪s - H y, y⟫_ℝ * ⟪s, x⟫_ℝ) / ⟪y, s⟫_ℝ ^ 2) • s) :
    ∃ Bnext : E →L[ℝ] E,
      (∀ x, Bnext (Hnext x) = x) ∧ (∀ x, Hnext (Bnext x) = x) ∧
      (∀ x z, ⟪Bnext x, z⟫_ℝ = ⟪x, Bnext z⟫_ℝ) ∧
      (∀ x, x ≠ 0 → 0 < ⟪x, Bnext x⟫_ℝ) ∧
      (∀ x, Bnext x = B x - (⟪s, B x⟫_ℝ / ⟪s, B s⟫_ℝ) • B s
        + (⟪y, x⟫_ℝ / ⟪y, s⟫_ℝ) • y) := by
  let b := ⟪s, B s⟫_ℝ
  let c := ⟪y, s⟫_ℝ
  have hs : s ≠ 0 := by intro h; simp [h] at hc
  have hb : 0 < b := hBpos s hs
  have hcs : ⟪s, y⟫_ℝ = c := real_inner_comm _ _
  have hHsym (x z : E) : ⟪H x, z⟫_ℝ = ⟪x, H z⟫_ℝ := by
    simpa only [hleft] using (hBsym (H x) (H z)).symm
  let C := B - (b⁻¹ • innerSL ℝ (B s)).smulRight (B s)
      + (c⁻¹ • innerSL ℝ y).smulRight y
  have hC (x : E) : C x = B x - (⟪s, B x⟫_ℝ / b) • B s + (⟪y, x⟫_ℝ / c) • y := by
    simp only [C, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      smul_eq_mul, hBsym, div_eq_inv_mul]
  have hHC (x : E) : Hnext (C x) = x := by
    let a := ⟪s, B x⟫_ℝ / b
    let d := ⟪y, x⟫_ℝ / c
    let e := ⟪y, H y⟫_ℝ
    have ha : a * b = ⟪s, B x⟫_ℝ := div_mul_cancel₀ _ hb.ne'
    have hd : d * c = ⟪y, x⟫_ℝ := div_mul_cancel₀ _ hc.ne'
    have hsC : ⟪s, C x⟫_ℝ = d * c := by
      rw [hC, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, hcs]
      change ⟪s, B x⟫_ℝ - a * b + d * c = _
      linarith
    have hH : H (C x) = x - a • s + d • H y := by
      rw [hC, map_add, map_sub, map_smul, map_smul, hright, hright]
    have hrC : ⟪s - H y, C x⟫_ℝ = a * c - d * e := by
      rw [inner_sub_left, hHsym, hsC, hH, inner_add_right, inner_sub_right,
        inner_smul_right, inner_smul_right]
      change d * c - (⟪y, x⟫_ℝ - a * c + d * e) = _
      linarith
    have hry : ⟪s - H y, y⟫_ℝ = c - e := by
      rw [inner_sub_left, hcs, real_inner_comm y (H y)]
    rw [hupdate, hH, hsC, hrC, hry]
    change x - a • s + d • H y + ((d * c) / c) • (s - H y) +
      ((a * c - d * e) / c) • s - (((c - e) * (d * c)) / c ^ 2) • s = x
    rw [mul_div_cancel_right₀ _ hc.ne']
    have heq : (a * c - d * e) / c - ((c - e) * (d * c)) / c ^ 2 = a - d := by
      have hc0 : c ≠ 0 := hc.ne'
      field_simp [hc0]
      ring
    rw [show ∀ (a b : ℝ), x - a • s + d • H y + d • (s - H y) + b • s =
        x + (b + d - a) • s by intros; module]
    rw [add_sub_assoc, ← sub_smul,
      show (a * c - d * e) / c + d - a - (c - e) * (d * c) / c ^ 2 = 0 by linarith,
      zero_smul, add_zero]
  have hCL : Function.LeftInverse Hnext C := hHC
  have hCR : Function.RightInverse Hnext C :=
    hCL.rightInverse_of_surjective (LinearMap.injective_iff_surjective.mp
      (show Function.Injective C.toLinearMap from hCL.injective))
  refine ⟨C, hCR, hHC, ?_, ?_, hC⟩
  · intro x z
    rw [hC x, hC z]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, inner_smul_right]
    rw [hBsym x z, hBsym s z, ← hBsym s x, real_inner_comm x (B s), real_inner_comm x y]
    ring
  · intro x hx
    let a := ⟪s, B x⟫_ℝ / b
    let z := x - a • s
    have ha : a * b = ⟪s, B x⟫_ℝ := div_mul_cancel₀ _ hb.ne'
    have horth : ⟪s, B z⟫_ℝ = 0 := by
      simp only [z, map_sub, map_smul, inner_sub_right, inner_smul_right]
      change ⟪s, B x⟫_ℝ - a * b = 0
      linarith
    have hquad : ⟪x, C x⟫_ℝ = ⟪z, B z⟫_ℝ + ⟪y, x⟫_ℝ ^ 2 / c := by
      rw [hC, inner_add_right, inner_smul_right, real_inner_comm x y]
      change ⟪x, B x - a • B s⟫_ℝ + _ = _
      rw [← map_smul, ← map_sub]
      change ⟪x, B z⟫_ℝ + _ = _
      conv_lhs => congr; · rw [show x = z + a • s by dsimp [z]; abel]
      rw [inner_add_left, real_inner_smul_left, horth]
      ring
    rw [hquad]
    by_cases hz : z = 0
    · have hx' : x = a • s := sub_eq_zero.mp hz
      have ha' : a ≠ 0 := by intro h; apply hx; simp [hx', h]
      have ht : ⟪y, x⟫_ℝ ≠ 0 := by
        rw [hx', inner_smul_right]
        exact mul_ne_zero ha' hc.ne'
      rw [hz, inner_zero_left, zero_add]
      exact div_pos (sq_pos_of_ne_zero ht) hc
    · exact add_pos_of_pos_of_nonneg (hBpos z hz) (div_nonneg (sq_nonneg _) hc.le)

private theorem candidate_bfgs_direct_sequence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : ChenFukushimaAcceptedRun E) (step : ChenFukushimaBFGSStep E alg) :
    ∃ B : ℕ → E →L[ℝ] E,
      (∀ k x, B k (step.hatH k x) = x) ∧ (∀ k x, step.hatH k (B k x) = x) ∧
      (∀ k x z, ⟪B k x, z⟫_ℝ = ⟪x, B k z⟫_ℝ) ∧
      (∀ k x, x ≠ 0 → 0 < ⟪x, B k x⟫_ℝ) ∧
      (∀ k, let s := alg.z (k + 1) - alg.z k
        let y := (alg.w k - alg.w (k + 1))
        0 < ⟪y, s⟫_ℝ → ∀ x,
          B (k + 1) x = B k x - (⟪s, B k x⟫_ℝ / ⟪s, B k s⟫_ℝ) • B k s
            + (⟪y, x⟫_ℝ / ⟪y, s⟫_ℝ) • y) := by
  classical
  let inv_ok (H B : E →L[ℝ] E) :=
    (∀ x, B (H x) = x) ∧ (∀ x, H (B x) = x) ∧
    (∀ x z, ⟪B x, z⟫_ℝ = ⟪x, B z⟫_ℝ) ∧ (∀ x, x ≠ 0 → 0 < ⟪x, B x⟫_ℝ)
  have hnext (k : ℕ) (B : E →L[ℝ] E) (hB : inv_ok (step.hatH k) B)
      (hc : 0 < ⟪(alg.w k - alg.w (k + 1)), alg.z (k + 1) - alg.z k⟫_ℝ) :=
    candidate_bfgs_next_inverse (step.hatH k) (step.hatH (k + 1)) B
      (alg.z (k + 1) - alg.z k) ((alg.w k - alg.w (k + 1))) hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 hc
      (fun x => by simpa only [if_pos hc] using step.bfgs_update k x)
  have hex : ∀ k, ∃ B : E →L[ℝ] E, inv_ok (step.hatH k) B := by
    intro k
    induction k with
    | zero =>
      refine ⟨ContinuousLinearMap.id ℝ E, ?_, ?_, ?_, ?_⟩
      · intro x
        simpa only [ContinuousLinearMap.id_apply] using (step.initial_identity x).2
      · intro x
        simpa only [ContinuousLinearMap.id_apply] using (step.initial_identity x).2
      · intro x z
        rfl
      · intro x hx
        simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] using
          sq_pos_of_pos (norm_pos_iff.mpr hx)
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      by_cases hc : 0 < ⟪(alg.w k - alg.w (k + 1)), alg.z (k + 1) - alg.z k⟫_ℝ
      · obtain ⟨C, hl, hr, hs, hp, _⟩ := hnext k B hB hc
        exact ⟨C, hl, hr, hs, hp⟩
      · have heq : step.hatH (k + 1) = step.hatH k := by
          ext x
          simpa only [if_neg hc] using step.bfgs_update k x
        exact ⟨B, by rw [heq]; exact hB⟩
  choose B hB using hex
  refine ⟨B, fun k => (hB k).1, fun k => (hB k).2.1, fun k => (hB k).2.2.1,
    fun k => (hB k).2.2.2, ?_⟩
  intro k
  dsimp only
  intro hc x
  obtain ⟨C, hCleft, hCright, _, _, hCform⟩ := hnext k (B k) (hB k) hc
  have heq : B (k + 1) x = C x := by
    rw [← (hB (k + 1)).2.1 x, hCleft, (hB (k + 1)).1]
  exact heq.trans (hCform x)

open Matrix in
private theorem candidate_bfgs_matrix_transport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H B : ℕ → E →L[ℝ] E) (G : E →L[ℝ] E) (s y : ℕ → E) (K : ℕ)
    (hright : ∀ k x, H k (B k x) = x)
    (hBs : ∀ k x z, ⟪B k x, z⟫_ℝ = ⟪x, B k z⟫_ℝ)
    (hBp : ∀ k x, x ≠ 0 → 0 < ⟪x, B k x⟫_ℝ)
    (hGs : ∀ x z, ⟪G x, z⟫_ℝ = ⟪x, G z⟫_ℝ)
    (hGp : ∀ x, x ≠ 0 → 0 < ⟪x, G x⟫_ℝ)
    (hcurv : ∀ k ≥ K, 0 < ⟪y k, s k⟫_ℝ)
    (hrec : ∀ k ≥ K, ∀ x, B (k + 1) x =
      B k x - (⟪s k, B k x⟫_ℝ / ⟪s k, B k (s k)⟫_ℝ) • B k (s k)
        + (⟪y k, x⟫_ℝ / ⟪y k, s k⟫_ℝ) • y k)
    (hsum : Summable (fun k => ‖y k - G (s k)‖ / ‖s k‖)) :
    Bornology.IsBounded (Set.range fun k => ‖H k‖) ∧
    Bornology.IsBounded (Set.range fun k => ‖B k‖) ∧
    Tendsto (fun k => ‖(B k - G) (s k)‖ / ‖s k‖) atTop (nhds 0) := by
  classical
  let N := Fin (Module.finrank ℝ E)
  let b : OrthonormalBasis N ℝ E := stdOrthonormalBasis ℝ E
  let e : E ≃L[ℝ] (N → ℝ) := b.toBasis.equivFun.toContinuousLinearEquiv
  let mat (A : E →L[ℝ] E) := LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
  have he (x : E) : e x = b.toBasis.repr x := b.toBasis.equivFun_apply x
  have hmul (A : E →L[ℝ] E) (x : E) : (mat A).mulVec (e x) = e (A x) :=
    by simpa only [he] using LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis A.toLinearMap x
  have hdot (x z : E) : dotProduct (e x) (e z) = ⟪x, z⟫_ℝ := by
    have hco (w : E) : e w = WithLp.ofLp (b.repr w) := by
      ext i
      exact congrFun (he w) i |>.trans (b.coe_toBasis_repr_apply w i)
    calc
      dotProduct (e x) (e z) = dotProduct (WithLp.ofLp (b.repr z)) (star (WithLp.ofLp (b.repr x))) := by
        rw [hco x, hco z, star_trivial, dotProduct_comm]
      _ = ⟪b.repr x, b.repr z⟫_ℝ := (EuclideanSpace.inner_eq_star_dotProduct _ _).symm
      _ = ⟪x, z⟫_ℝ := b.repr.inner_map_map x z
  have hpd (A : E →L[ℝ] E)
      (hs : ∀ x z, ⟪A x, z⟫_ℝ = ⟪x, A z⟫_ℝ)
      (hp : ∀ x, x ≠ 0 → 0 < ⟪x, A x⟫_ℝ) : (mat A).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      simp only [mat, Matrix.conjTranspose_apply, star_trivial, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
      exact (real_inner_comm (A (b i)) (b j)).trans (hs (b i) (b j))
    · intro v hv
      obtain ⟨x, rfl⟩ := e.surjective v
      rw [star_trivial, hmul, hdot]
      exact hp x (by intro hx; apply hv; simp [hx])
  let idx (n : ℕ) := n - 1 + K
  let M (n : ℕ) := mat (B (idx n))
  let v (n : ℕ) := e (s (idx n))
  let u (n : ℕ) := e (y (idx n))
  have hcut (n : ℕ) : K ≤ idx n := by dsimp [idx]; omega
  have hup (n : ℕ) (hn : 1 ≤ n) : M (n + 1) = BFGS (M n) (u n) (v n) := by
    have hi : idx (n + 1) = idx n + 1 := by dsimp [idx]; omega
    apply Matrix.mulVec_injective
    funext w
    obtain ⟨x, rfl⟩ := e.surjective w
    simp only [M, u, v, BFGS, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hmul, hdot, hi]
    rw [hrec _ (hcut n), map_add, map_sub, map_smul, map_smul]
    rw [real_inner_comm (B (idx n) (s (idx n))) (s (idx n)), hBs]
    simp only [div_eq_inv_mul, op_smul_eq_smul, smul_smul, hBs]
  let c := ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hratio₁ (a d : E) : ‖e a‖ / ‖e d‖ ≤ c * (‖a‖ / ‖d‖) := by
    by_cases hd : d = 0
    · simp only [hd, map_zero, norm_zero, div_zero, mul_zero, le_refl]
    have hd' : e d ≠ 0 := fun h => hd (e.injective (by simpa using h))
    have ha := e.toContinuousLinearMap.le_opNorm a
    have hb := e.symm.toContinuousLinearMap.le_opNorm (e d)
    change ‖e a‖ ≤ ‖e.toContinuousLinearMap‖ * ‖a‖ at ha
    change ‖e.symm (e d)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e d‖ at hb
    rw [e.symm_apply_apply] at hb
    apply (div_le_iff₀ (norm_pos_iff.mpr hd')).2
    have hb' : 1 ≤ ‖e.symm.toContinuousLinearMap‖ * (‖e d‖ / ‖d‖) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (norm_pos_iff.mpr hd)).2 (by simpa using hb)
    calc
      ‖e a‖ ≤ ‖e.toContinuousLinearMap‖ * ‖a‖ := ha
      _ ≤ (c * (‖a‖ / ‖d‖)) * ‖e d‖ := by
        have h := mul_le_mul_of_nonneg_left hb'
          (mul_nonneg (norm_nonneg e.toContinuousLinearMap) (norm_nonneg a))
        dsimp [c]
        rw [div_eq_mul_inv] at *
        nlinarith only [h]
  have hratio₂ (a d : E) : ‖a‖ / ‖d‖ ≤ c * (‖e a‖ / ‖e d‖) := by
    by_cases hd : d = 0
    · simp only [hd, map_zero, norm_zero, div_zero, mul_zero, le_refl]
    have hd' : e d ≠ 0 := fun h => hd (e.injective (by simpa using h))
    have ha := e.symm.toContinuousLinearMap.le_opNorm (e a)
    have hb := e.toContinuousLinearMap.le_opNorm d
    change ‖e.symm (e a)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e a‖ at ha
    change ‖e d‖ ≤ ‖e.toContinuousLinearMap‖ * ‖d‖ at hb
    rw [e.symm_apply_apply] at ha
    apply (div_le_iff₀ (norm_pos_iff.mpr hd)).2
    have hb' : 1 ≤ ‖e.toContinuousLinearMap‖ * (‖d‖ / ‖e d‖) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (norm_pos_iff.mpr hd')).2 (by simpa using hb)
    calc
      ‖a‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e a‖ := ha
      _ ≤ (c * (‖e a‖ / ‖e d‖)) * ‖d‖ := by
        have h := mul_le_mul_of_nonneg_left hb'
          (mul_nonneg (norm_nonneg e.symm.toContinuousLinearMap) (norm_nonneg (e a)))
        dsimp [c]
        rw [div_eq_mul_inv] at *
        nlinarith only [h]
  have heps : Summable (fun n => c * (‖y (idx n) - G (s (idx n))‖ / ‖s (idx n)‖)) := by
    apply (summable_nat_add_iff 1).1
    simpa [idx] using ((summable_nat_add_iff K).2 hsum).mul_left c
  obtain ⟨_, hlim, hMbdd, Mi, hMi, hMibdd⟩ := candidate_bfgs_matrix_tail
    M (mat G) v u (hpd _ (hBs _) (hBp _)) hup
    (fun n => by rw [show dotProduct (u n) (v n) = ⟪y (idx n), s (idx n)⟫_ℝ from hdot _ _];
                  exact hcurv _ (hcut n)) (hpd _ hGs hGp) _ (fun n => by
      simp only [u, v, hmul, ← map_sub]
      exact hratio₁ _ _) heps
  have hMi_eq (n : ℕ) (hn : 1 ≤ n) : mat (H (idx n)) = Mi n := by
    have hcomp : mat (H (idx n)) * M n = 1 := by
      change LinearMap.toMatrix b.toBasis b.toBasis (H (idx n)).toLinearMap *
        LinearMap.toMatrix b.toBasis b.toBasis (B (idx n)).toLinearMap = 1
      rw [← LinearMap.toMatrix_mul]
      rw [show (H (idx n)).toLinearMap * (B (idx n)).toLinearMap = 1 by
        ext x; exact hright _ x, LinearMap.toMatrix_one]
    calc
      mat (H (idx n)) = mat (H (idx n)) * (M n * Mi n) := by rw [(hMi n hn).1, mul_one]
      _ = Mi n := by rw [← mul_assoc, hcomp, one_mul]
  have hmat_nonneg (A : Matrix N N ℝ) : 0 ≤ bfgsMatrixNorm A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnorm (A : E →L[ℝ] E) : ‖A‖ ≤ c * bfgsMatrixNorm (mat A) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (hmat_nonneg _))
    intro x
    have hmatrix : ‖(mat A).mulVec (e x)‖ ≤ bfgsMatrixNorm (mat A) * ‖e x‖ := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg (hmat_nonneg _) (norm_nonneg _))).2
      intro i
      change ‖∑ j, mat A i j * (e x) j‖ ≤ _
      calc
        _ ≤ ∑ j, ‖mat A i j * (e x) j‖ := norm_sum_le _ _
        _ ≤ ∑ j, |mat A i j| * ‖e x‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul, Real.norm_eq_abs (mat A i j)]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (e x) j) (abs_nonneg _)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun l _ => abs_nonneg (mat A j l))
              (Finset.mem_univ i)) (norm_nonneg _)
    have ha := e.symm.toContinuousLinearMap.le_opNorm (e (A x))
    have hb := e.toContinuousLinearMap.le_opNorm x
    change ‖e.symm (e (A x))‖ ≤ _ at ha
    rw [e.symm_apply_apply, ← hmul] at ha
    calc
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖(mat A).mulVec (e x)‖ := ha
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * (bfgsMatrixNorm (mat A) * ‖e x‖) :=
        mul_le_mul_of_nonneg_left hmatrix (norm_nonneg _)
      _ ≤ c * bfgsMatrixNorm (mat A) * ‖x‖ := by
        have heq : ‖e x‖ ≤ ‖e.toContinuousLinearMap‖ * ‖x‖ := hb
        dsimp [c]
        calc
          _ ≤ ‖e.symm.toContinuousLinearMap‖ * (bfgsMatrixNorm (mat A) *
              (‖e.toContinuousLinearMap‖ * ‖x‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heq (hmat_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
  have hbdd (A : ℕ → E →L[ℝ] E)
      (hA : Bornology.IsBounded (Set.range fun n : {n : ℕ // 1 ≤ n} =>
        bfgsMatrixNorm (mat (A (idx n))))) : Bornology.IsBounded (Set.range fun k => ‖A k‖) := by
    obtain ⟨R, hR⟩ := hA.exists_norm_le
    have hp : ((fun n => ‖A n‖) '' Set.Iio K).Finite := (Set.finite_Iio K).image _
    have ht : Bornology.IsBounded (Set.range fun n => ‖A (n + K)‖) := by
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨c * R, ?_⟩
      rintro _ ⟨n, rfl⟩
      have h := hR _ ⟨⟨n + 1, by omega⟩, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (hmat_nonneg _)] at h
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (A (n + K)))]
      exact (hnorm _).trans (mul_le_mul_of_nonneg_left (by simpa [idx] using h) hc)
    refine (hp.isBounded.union ht).subset ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < K
    · exact Or.inl ⟨k, hk, rfl⟩
    · refine Or.inr ⟨k - K, ?_⟩
      change ‖A (k - K + K)‖ = ‖A k‖
      rw [Nat.sub_add_cancel (le_of_not_gt hk)]
  refine ⟨hbdd H ?_, hbdd B hMbdd, ?_⟩
  · simpa only [hMi_eq _ (Subtype.property _)] using hMibdd
  · apply candidate_tendsto_of_tail K
    let upper (n : ℕ) := c * (‖(M (n + 1) - mat G).mulVec (v (n + 1))‖ / ‖v (n + 1)‖)
    refine squeeze_zero (g := upper) (fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ ?_
    · intro n
      have h := hratio₂ ((B (n + K) - G) (s (n + K))) (s (n + K))
      simpa [upper, M, idx, v, Matrix.sub_mulVec, hmul, map_sub,
        ContinuousLinearMap.sub_apply] using h
    · simpa [upper, Function.comp_def] using (hlim.comp (tendsto_add_atTop_nat 1)).const_mul c

/-- Transfer the inverse-metric update to direct BFGS and apply the matrix
stability theorem in orthonormal coordinates on the strictly curved tail. -/
private theorem candidate_bfgs_stability {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : ChenFukushimaAcceptedRun E) (step : ChenFukushimaBFGSStep E alg)
    (G : E →L[ℝ] E) (K : ℕ)
    (hGsym : ∀ x z, ⟪G x, z⟫_ℝ = ⟪x, G z⟫_ℝ)
    (hGpos : ∀ x, x ≠ 0 → 0 < ⟪x, G x⟫_ℝ)
    (hcurv : ∀ k ≥ K, 0 < ⟪alg.w k - alg.w (k + 1), alg.z (k + 1) - alg.z k⟫_ℝ)
    (hsum : Summable (fun k =>
      ‖alg.w k - alg.w (k + 1) - G (alg.z (k + 1) - alg.z k)‖ /
        ‖alg.z (k + 1) - alg.z k‖)) :
    ∃ B : ℕ → E →L[ℝ] E,
      (∀ k x, B k (step.hatH k x) = x) ∧
      (∀ k x, step.hatH k (B k x) = x) ∧
      Bornology.IsBounded (Set.range fun k => ‖step.hatH k‖) ∧
      Bornology.IsBounded (Set.range fun k => ‖B k‖) ∧
      Tendsto (fun k => ‖(B k - G) (alg.z (k + 1) - alg.z k)‖ /
        ‖alg.z (k + 1) - alg.z k‖) atTop (nhds 0) := by
  obtain ⟨B, hleft, hright, hsym, hpos, hupdate⟩ :=
    candidate_bfgs_direct_sequence alg step
  exact ⟨B, hleft, hright, candidate_bfgs_matrix_transport step.hatH B G
    (fun k => alg.z (k + 1) - alg.z k) (fun k => alg.w k - alg.w (k + 1)) K
    hright hsym hpos hGsym hGpos hcurv (fun k hk => hupdate k (hcurv k hk)) hsum⟩

private def chenFukushimaVmppaTail
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : ChenFukushimaAcceptedRun E) (T : SetValuedOperator E E)
    (hT : T.IsMaximalMonotone) (δ : ℕ → ℝ) (K : ℕ)
    (hlam : 1 ≤ alg.lam)
    (hunit : ∀ k ≥ K, alg.tau k = 1)
    (happrox : LocalApproximationCriterion T hT alg.z alg.w δ
      (fun _ => alg.lam) (fun _ => alg.lambda_pos)) : VariableMetricProximalPoint E where
  T := T
  maximal_monotone := hT
  initialPoint := alg.z K
  initialMetric := alg.H K
  initialLambda := alg.lam
  z k := alg.z (k + K)
  w k := alg.w (k + K)
  H k := alg.H (k + K)
  lam _ := alg.lam
  z0 := by simp
  H0 := by simp
  lambda0 := rfl
  lambda_ge_one _ := hlam
  approximation_error k := δ (k + K)
  approximation := ⟨fun k => happrox.1 (k + K), (summable_nat_add_iff K).mpr happrox.2⟩
  update k := by
    rw [show k + 1 + K = k + K + 1 by omega, alg.update,
      hunit (k + K) (by omega), one_smul]
    have hw := alg.approximate_displacement (k + K)
    rw [show alg.pA (k + K) = alg.z (k + K) + alg.w (k + K) by rw [hw]; abel]
    abel

private theorem chen_fukushima_local_hypotheses
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : ChenFukushimaAcceptedRun E) (T : SetValuedOperator E E)
    (hT : T.IsMaximalMonotone) (δ : ℕ → ℝ) (zbar : E) (J : E →L[ℝ] E)
    (K : ℕ) (hlam : 1 ≤ alg.lam) (hlamJ : 2 * ‖J‖ < alg.lam)
    (hunit : ∀ k ≥ K, alg.tau k = 1)
    (hlinear : ∀ k ≥ K, ‖alg.z (k + 1) - zbar‖ ≤ alg.rho * ‖alg.z k - zbar‖)
    (hquad : SetValuedQuadraticGrowthAt T.inverse 0) (hzero : T.inverse 0 = {zbar})
    (hderiv : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ u z, 0 < ‖u‖ → ‖u‖ ≤ r →
      z ∈ T.inverse u → ‖z - zbar - J u‖ ≤ ε * ‖u‖)
    (happrox : LocalApproximationCriterion T hT alg.z alg.w δ
      (fun _ => alg.lam) (fun _ => alg.lambda_pos)) :
    LocalConvergenceHypotheses E T (chenFukushimaVmppaTail alg T hT δ K hlam hunit happrox)
      zbar J := by
  let vm := chenFukushimaVmppaTail alg T hT δ K hlam hunit happrox
  have hρ := alg.parameters.2.2
  exact {
    operator_eq := rfl
    inverse_quadratic_growth := hquad
    inverse_zero := hzero
    inverse_derivative := ⟨J, rfl, hderiv⟩
    approximation := vm.approximation
    linear_convergence := ⟨alg.rho, hρ.1, hρ.2, 0, fun k _ => by
      change ‖alg.z (k + 1 + K) - zbar‖ ≤ alg.rho * ‖alg.z (k + K) - zbar‖
      rw [show k + 1 + K = k + K + 1 by omega]
      exact hlinear (k + K) (by omega)⟩
    eventually_constant_lambda := ⟨0, alg.lam, hlamJ, fun _ _ => rfl⟩ }

private theorem chen_fukushima_positive_secants
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : ChenFukushimaAcceptedRun E) (T : SetValuedOperator E E)
    (hT : T.IsMaximalMonotone) (δ : ℕ → ℝ) (zbar : E) (J : E →L[ℝ] E)
    (K : ℕ) (hlam : 1 ≤ alg.lam) (hlamJ : 2 * ‖J‖ < alg.lam)
    (hunit : ∀ k ≥ K, alg.tau k = 1)
    (hlinear : ∀ k ≥ K, ‖alg.z (k + 1) - zbar‖ ≤ alg.rho * ‖alg.z k - zbar‖)
    (hnot : ∀ k, alg.z k ≠ zbar)
    (hquad : SetValuedQuadraticGrowthAt T.inverse 0) (hzero : T.inverse 0 = {zbar})
    (hderiv : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ u z, 0 < ‖u‖ → ‖u‖ ≤ r →
      z ∈ T.inverse u → ‖z - zbar - J u‖ ≤ ε * ‖u‖)
    (hδ : ∀ k, 0 ≤ δ k)
    (happrox : LocalApproximationCriterion T hT alg.z alg.w δ
      (fun _ => alg.lam) (fun _ => alg.lambda_pos)) :
    (∀ᶠ k in atTop, 0 < ⟪alg.w k - alg.w (k + 1), alg.z (k + 1) - alg.z k⟫_ℝ) ∧
    ∃ G : E →L[ℝ] E,
      (ContinuousLinearMap.id ℝ E + alg.lam⁻¹ • J).comp G = ContinuousLinearMap.id ℝ E ∧
      G.comp (ContinuousLinearMap.id ℝ E + alg.lam⁻¹ • J) = ContinuousLinearMap.id ℝ E ∧
      Summable (fun k =>
        ‖alg.w k - alg.w (k + 1) - G (alg.z (k + 1) - alg.z k)‖ /
          ‖alg.z (k + 1) - alg.z k‖) := by
  let vm := chenFukushimaVmppaTail alg T hT δ K hlam hunit happrox
  have hρ := alg.parameters.2.2
  have hlocal := chen_fukushima_local_hypotheses alg T hT δ zbar J K hlam hlamJ hunit
    hlinear hquad hzero hderiv happrox
  have hnonzero : ∀ᶠ k in atTop, vm.z (k + 1) - vm.z k ≠ 0 := by
    apply Eventually.of_forall
    intro k heq
    change alg.z (k + 1 + K) - alg.z (k + K) = 0 at heq
    have hsame := sub_eq_zero.mp heq
    have hnext := hlinear (k + K) (by omega)
    rw [show k + K + 1 = k + 1 + K by omega, hsame] at hnext
    exact (not_le_of_gt (mul_lt_of_lt_one_left
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hnot (k + K)))) hρ.2)) hnext
  have hδ' (k : ℕ) : 0 ≤ vm.approximation_error k := hδ (k + K)
  have hcurv := eventual_positive_curvature vm zbar J vm.w rfl vm.maximal_monotone hδ' hlocal hnonzero
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcurv
  constructor
  · apply eventually_atTop.mpr
    refine ⟨N + K, fun k hk => ?_⟩
    have heq : k - K + K = k := Nat.sub_add_cancel (by omega)
    have h := hN (k - K) (by omega)
    change 0 < ⟪alg.w (k - K + K) - alg.w (k - K + 1 + K),
      alg.z (k - K + 1 + K) - alg.z (k - K + K)⟫_ℝ at h
    have heq' : k - K + 1 + K = k + 1 := by omega
    rwa [heq, heq'] at h
  obtain ⟨lam, G, ⟨Klam, _, hlam⟩, hLG, hGL, _, _, _, _, _, _, _, hsum⟩ :=
    summable_secant_residual vm zbar J hδ' hlocal
  have hl : alg.lam = lam := hlam Klam le_rfl
  subst lam
  refine ⟨G, hLG, hGL, (summable_nat_add_iff K).mp ?_⟩
  have heq (k : ℕ) : k + 1 + K = k + K + 1 := by omega
  simpa only [vm, chenFukushimaVmppaTail, heq] using hsum

private theorem guarded_displacement_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E)
    {zbar : E} (hzero : alg.T.inverse 0 = {zbar}) (k : ℕ) :
    ‖alg.D k (alg.z k)‖ ≤ ‖alg.z k - zbar‖ := by
  let d := alg.D k (alg.z k)
  let e := alg.z k - zbar
  have hpos : 0 < alg.lam k := zero_lt_one.trans_le (alg.lambda_ge_one k)
  have hz : (0 : E) ∈ alg.T zbar := by
    rw [← mem_inverse_iff, hzero]
    simp
  have hmon := alg.maximal_monotone.1 _ (alg.proximal_displacement k (alg.z k)) _ hz
  change 0 ≤ ⟪-(alg.lam k)⁻¹ • d - 0, alg.z k + d - zbar⟫_ℝ at hmon
  have hshift : alg.z k + d - zbar = e + d := by dsimp [e]; abel
  rw [hshift, sub_zero, real_inner_comm (e + d) (-(alg.lam k)⁻¹ • d), inner_smul_right,
    inner_add_left, real_inner_self_eq_norm_sq] at hmon
  have hinner : ⟪e, d⟫_ℝ + ‖d‖ ^ 2 ≤ 0 := by
    by_contra! h
    have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hpos)) h
    linarith
  have habs := abs_real_inner_le_norm e d
  have hsquare : ‖d‖ ^ 2 ≤ ‖e‖ * ‖d‖ := by linarith [neg_abs_le ⟪e, d⟫_ℝ]
  change ‖d‖ ≤ ‖e‖
  by_contra! h
  have hd : 0 < ‖d‖ := (norm_nonneg e).trans_lt h
  nlinarith [mul_lt_mul_of_pos_right h hd]


private theorem guarded_displacement_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (zbar : E)
    (hzero : alg.T.inverse 0 = {zbar})
    (hlinear : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K, ∀ n ≥ K,
      ‖alg.z (n + 1) - zbar‖ ≤ q * ‖alg.z n - zbar‖) :
    Tendsto (fun n => ‖alg.D n (alg.z n)‖) atTop (nhds 0) := by
  obtain ⟨q, hq, hq1, K, hK⟩ := hlinear
  have hdist (n : ℕ) : ‖alg.z (n + K) - zbar‖ ≤ ‖alg.z K - zbar‖ * q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n.succ + K = n + K + 1 by omega, pow_succ]
      calc
        _ ≤ q * ‖alg.z (n + K) - zbar‖ := hK _ (by omega)
        _ ≤ q * (‖alg.z K - zbar‖ * q ^ n) := mul_le_mul_of_nonneg_left ih hq.le
        _ = _ := by ring
  apply candidate_tendsto_of_tail K
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (guarded_displacement_bound alg hzero _).trans (hdist n))
  have ht := (summable_geometric_of_lt_one hq.le hq1).tendsto_atTop_zero
  simpa only [mul_zero] using tendsto_const_nhds.mul ht (a := ‖alg.z K - zbar‖)

private theorem accepted_metric_on_tail_of_conjugation_margin
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : ChenFukushimaAcceptedRun E) (step : ChenFukushimaBFGSStep E alg)
    (J : E →L[ℝ] E) (B : ℕ → E →L[ℝ] E)
    (hB : ∀ k, (step.hatH k).comp (B k) = ContinuousLinearMap.id ℝ E)
    (hunit : ∀ᶠ k in atTop, alg.tau k = 1)
    (hH : Bornology.IsBounded (Set.range step.hatH))
    (hDM : Tendsto (fun k =>
      let s := alg.z (k + 1) - alg.z k
      ‖s‖⁻¹ • (ContinuousLinearMap.id ℝ E -
        (ContinuousLinearMap.id ℝ E + alg.lam⁻¹ • J).comp (B k)) s) atTop (nhds 0))
    (hmargin : ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop,
      ‖(step.hatH k).comp (J.comp (B k))‖ / alg.lam ≤ (alg.rho - step.epsilon) / 2 - η) :
    ∀ᶠ k in atTop, alg.H k = step.hatH k := by
  obtain ⟨η, hη, hsmall⟩ := hmargin
  obtain ⟨C, hC⟩ := hH.exists_norm_le
  let M := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L := ContinuousLinearMap.id ℝ E + alg.lam⁻¹ • J
  let s (k : ℕ) := alg.z (k + 1) - alg.z k
  let R (k : ℕ) := (ContinuousLinearMap.id ℝ E - L.comp (B k)) (s k)
  have hnorm : Tendsto (fun k => ‖s k‖⁻¹ * ‖R k‖) atTop (nhds 0) := by
    simpa only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), L, s, R, norm_zero]
      using hDM.norm
  have hRsmall := hnorm.eventually (eventually_lt_nhds (div_pos hη hM))
  filter_upwards [hunit, hsmall, hRsmall, eventually_ge_atTop (1 : ℕ)] with k hu hm hR hk
  let H := step.hatH k
  have hnormH : ‖H‖ ≤ M := (hC _ ⟨k, rfl⟩).trans (le_max_left _ _)
  have hinv (x : E) : H (B k x) = x := DFunLike.congr_fun (hB k) x
  have hr (x : E) : H ((ContinuousLinearMap.id ℝ E - L.comp (B k)) x) =
      H x - x - alg.lam⁻¹ • H (J (B k x)) := by
    simp only [L, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      map_sub, map_add, map_smul, hinv]
    abel
  have hnear : ‖s k - H (s k)‖ ≤ ((alg.rho - step.epsilon) / 2) * ‖s k‖ := by
    by_cases hs : s k = 0
    · simp [hs]
    have hspos : 0 < ‖s k‖ := norm_pos_iff.mpr hs
    have hR' : ‖R k‖ / ‖s k‖ < η / M := by
      simpa [div_eq_mul_inv, mul_comm] using hR
    have hRbound : M * ‖R k‖ ≤ η * ‖s k‖ := by
      have ht := (div_lt_div_iff₀ hspos hM).mp hR'
      linarith
    have hres : ‖H (s k) - s k - alg.lam⁻¹ • H (J (B k (s k)))‖ ≤ η * ‖s k‖ := by
      rw [← hr (s k)]
      exact ((H.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hnormH (norm_nonneg _))).trans hRbound
    exact tail_conjugation_safeguard_local H (B k) J (s k) alg.lam alg.rho
      step.epsilon η hres (by linarith) alg.lambda_pos
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  by_cases hw : ‖alg.w (j + 1) - step.hatH (j + 1) (alg.w (j + 1))‖ ≤
      ((alg.rho - step.epsilon) / 2) * ‖alg.w (j + 1)‖
  · ext x
    simpa only [if_pos hw] using step.safeguarded_update j x
  · exfalso
    have hI (x : E) : alg.H (j + 1) x = x := by
      simpa only [if_neg hw] using step.safeguarded_update j x
    have hs : s (j + 1) = alg.w (j + 1) := by
      dsimp [s]
      rw [alg.update, hu, hI, sub_self, smul_zero, add_zero, alg.approximate_displacement]
    apply hw
    simpa only [hs, H] using hnear

private theorem safeguarded_bfgs_tail_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : ChenFukushimaAcceptedRun E) (step : ChenFukushimaBFGSStep E alg)
    (T : SetValuedOperator E E) (hT : T.IsMaximalMonotone) (δ : ℕ → ℝ)
    (zbar : E) (J : E →L[ℝ] E)
    (K : ℕ) (hlam : 1 ≤ alg.lam) (hlamJ : 2 * ‖J‖ < alg.lam)
    (hunit : ∀ k ≥ K, alg.tau k = 1)
    (hlinear : ∀ k ≥ K, ‖alg.z (k + 1) - zbar‖ ≤ alg.rho * ‖alg.z k - zbar‖)
    (hnot : ∀ k, alg.z k ≠ zbar)
    (hquad : SetValuedQuadraticGrowthAt T.inverse 0) (hzero : T.inverse 0 = {zbar})
    (hderivative : ∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ u z, 0 < ‖u‖ → ‖u‖ ≤ r →
      (T.inverse u).Nonempty ∧ (z ∈ T.inverse u → ‖z - zbar - J u‖ ≤ ε * ‖u‖))
    (hδ : ∀ k, 0 ≤ δ k)
    (happrox : LocalApproximationCriterion T hT alg.z alg.w δ
      (fun _ => alg.lam) (fun _ => alg.lambda_pos))
    (hJsym : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ)
    (hmargin : ∀ B : ℕ → E →L[ℝ] E,
      (∀ k, (step.hatH k).comp (B k) = ContinuousLinearMap.id ℝ E) →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop,
        ‖(step.hatH k).comp (J.comp (B k))‖ / alg.lam ≤ (alg.rho - step.epsilon) / 2 - η) :
    (∃ k0, ∀ k ≥ k0,
      0 < ⟪alg.w k - alg.w (k + 1), alg.z (k + 1) - alg.z k⟫_ℝ ∧ alg.H k = step.hatH k) ∧
    Bornology.IsBounded (Set.range fun k => ‖alg.H k‖) ∧
    (∃ Hinv : ℕ → E →L[ℝ] E, (∀ k x, Hinv k (alg.H k x) = x ∧ alg.H k (Hinv k x) = x) ∧
      Bornology.IsBounded (Set.range fun k => ‖Hinv k‖)) ∧
    Tendsto alg.z atTop (nhds zbar) ∧
    Tendsto (fun k => ‖alg.z (k + 1) - zbar‖ / ‖alg.z k - zbar‖) atTop (nhds 0) := by
  classical
  have hderiv (ε : ℝ) (hε : 0 < ε) : ∃ r > 0, ∀ u z, 0 < ‖u‖ → ‖u‖ ≤ r →
      z ∈ T.inverse u → ‖z - zbar - J u‖ ≤ ε * ‖u‖ := by
    obtain ⟨r, hr, h⟩ := hderivative ε hε
    exact ⟨r, hr, fun u z hu hu' => (h u z hu hu').2⟩
  obtain ⟨hcurve, G, hLG, hGL, hsum⟩ :=
    chen_fukushima_positive_secants alg T hT δ zbar J K hlam hlamJ hunit hlinear hnot hquad
      hzero hderiv hδ happrox
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcurve
  let L := ContinuousLinearMap.id ℝ E + alg.lam⁻¹ • J
  have hLsym (x y : E) : ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := by
    simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, inner_smul_right, hJsym]
  have hLpos (x : E) (hx : x ≠ 0) : 0 < ⟪x, L x⟫_ℝ := by
    have hinner := (abs_le.mp (abs_real_inner_le_norm x (J x))).1
    have hj := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm J x) (norm_nonneg x)
    have hlow : -(‖J‖ * ‖x‖ ^ 2) ≤ ⟪x, J x⟫_ℝ := by nlinarith
    simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hh := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr alg.lambda_pos.le)
    have hs : alg.lam⁻¹ * ‖J‖ < 1 := by
      rw [← div_eq_inv_mul]
      exact (div_lt_one alg.lambda_pos).2 (by linarith [norm_nonneg J])
    nlinarith [mul_pos (sub_pos.mpr hs) (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  have hLGx (x : E) : L (G x) = x := DFunLike.congr_fun hLG x
  have hGsym (x y : E) : ⟪G x, y⟫_ℝ = ⟪x, G y⟫_ℝ := by
    calc
      ⟪G x, y⟫_ℝ = ⟪G x, L (G y)⟫_ℝ := by rw [hLGx]
      _ = ⟪L (G x), G y⟫_ℝ := (hLsym _ _).symm
      _ = ⟪x, G y⟫_ℝ := by rw [hLGx]
  have hGpos (x : E) (hx : x ≠ 0) : 0 < ⟪x, G x⟫_ℝ := by
    have hg : G x ≠ 0 := by
      intro hh
      apply hx
      simpa [hh] using (hLGx x).symm
    simpa only [hLGx, real_inner_comm x (G x)] using hLpos (G x) hg
  obtain ⟨B, hleft, hright, hhatnorm, hBnorm, hres⟩ :=
    candidate_bfgs_stability alg step G N hGsym hGpos hN hsum
  let s (k : ℕ) := alg.z (k + 1) - alg.z k
  have hDM : Tendsto (fun k =>
      ‖s k‖⁻¹ • (ContinuousLinearMap.id ℝ E - L.comp (B k)) (s k)) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero'
      (g := fun k => ‖L‖ * (‖(B k - G) (s k)‖ / ‖s k‖))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · apply Eventually.of_forall
      intro k
      have he : s k - L (B k (s k)) = -L ((B k - G) (s k)) := by
        rw [ContinuousLinearMap.sub_apply, L.map_sub, hLGx]
        abel
      change ‖‖s k‖⁻¹ • (s k - L (B k (s k)))‖ ≤ _
      rw [he, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L _)
        (inv_nonneg.mpr (norm_nonneg _))).trans (by change _ ≤ ‖L‖ * (‖(B k - G) (s k)‖ / ‖s k‖); ring_nf; exact le_rfl)
    · simpa [s] using hres.const_mul ‖L‖
  have hBcomp (k : ℕ) : (step.hatH k).comp (B k) = ContinuousLinearMap.id ℝ E := by
    ext x
    exact hright k x
  have hhat : Bornology.IsBounded (Set.range step.hatH) := by
    obtain ⟨C, hC⟩ := hhatnorm.exists_norm_le
    exact isBounded_iff_forall_norm_le.mpr ⟨C, fun H ⟨k, hk⟩ => by
      subst H
      simpa [Real.norm_eq_abs] using hC _ ⟨k, rfl⟩⟩
  have hactual := accepted_metric_on_tail_of_conjugation_margin alg step J B hBcomp
    ((eventually_ge_atTop K).mono hunit) hhat hDM (hmargin B hBcomp)
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp (hcurve.and hactual)
  have hcase (k : ℕ) : alg.H k = step.hatH k ∨ alg.H k = ContinuousLinearMap.id ℝ E := by
    cases k with
    | zero =>
      left
      ext x
      exact (step.initial_identity x).1.trans (step.initial_identity x).2.symm
    | succ k =>
      by_cases hw : ‖alg.w (k + 1) - step.hatH (k + 1) (alg.w (k + 1))‖ ≤
          ((alg.rho - step.epsilon) / 2) * ‖alg.w (k + 1)‖
      · left
        ext x
        simpa only [if_pos hw] using step.safeguarded_update k x
      · right
        ext x
        simpa only [if_neg hw] using step.safeguarded_update k x
  let Hinv (k : ℕ) : E →L[ℝ] E :=
    if alg.H k = step.hatH k then B k else ContinuousLinearMap.id ℝ E
  have hHinv (k : ℕ) (x : E) : Hinv k (alg.H k x) = x ∧ alg.H k (Hinv k x) = x := by
    by_cases heq : alg.H k = step.hatH k
    · simp only [Hinv, if_pos heq, heq, hleft, hright, and_self]
    · have he := (hcase k).resolve_left heq
      simp only [Hinv, if_neg heq, he, ContinuousLinearMap.id_apply, and_self]
  have hBound : Bornology.IsBounded (Set.range fun k => ‖alg.H k‖) := by
    obtain ⟨C, hC⟩ := hhatnorm.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨max C ‖ContinuousLinearMap.id ℝ E‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    change ‖‖alg.H k‖‖ ≤ _
    rcases hcase k with hk | hk
    · rw [hk]
      exact (hC _ ⟨k, rfl⟩).trans (le_max_left _ _)
    · rw [hk, Real.norm_of_nonneg (norm_nonneg _)]
      exact le_max_right _ _
  have hInvBound : Bornology.IsBounded (Set.range fun k => ‖Hinv k‖) := by
    obtain ⟨C, hC⟩ := hBnorm.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨max C ‖ContinuousLinearMap.id ℝ E‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    change ‖‖Hinv k‖‖ ≤ _
    by_cases hk : alg.H k = step.hatH k
    · simp only [Hinv, if_pos hk]
      exact (hC _ ⟨k, rfl⟩).trans (le_max_left _ _)
    · simp only [Hinv, if_neg hk, Real.norm_of_nonneg (norm_nonneg _)]
      exact le_max_right _ _
  refine ⟨⟨Q, hQ⟩, hBound, ⟨Hinv, hHinv, hInvBound⟩, ?_⟩
  let vm := chenFukushimaVmppaTail alg T hT δ K hlam hunit happrox
  have hρ := alg.parameters.2.2
  have hlin : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ k0,
      ∀ k ≥ k0, ‖vm.z (k + 1) - zbar‖ ≤ q * ‖vm.z k - zbar‖ := by
    refine ⟨alg.rho, hρ.1, hρ.2, 0, fun k _ => ?_⟩
    change ‖alg.z (k + 1 + K) - zbar‖ ≤ alg.rho * ‖alg.z (k + K) - zbar‖
    rw [show k + 1 + K = k + K + 1 by omega]
    exact hlinear (k + K) (by omega)
  have hdiff (ε : ℝ) (hε : 0 < ε) : ∃ r > 0, ∀ u, ‖u‖ ≤ r →
      (T.inverse u).Nonempty ∧ ∀ p ∈ T.inverse u, ‖p - zbar - J u‖ ≤ ε * ‖u‖ := by
    obtain ⟨r, hr, h⟩ := hderivative ε hε
    refine ⟨r, hr, fun u hu => ?_⟩
    by_cases hu0 : u = 0
    · subst u
      simp [hzero, sub_eq_zero]
    · refine ⟨(h u zbar (norm_pos_iff.mpr hu0) hu).1, fun p hp => ?_⟩
      exact (h u p (norm_pos_iff.mpr hu0) hu).2 hp
  have hDMVm : Tendsto (fun k =>
      let sk := vm.z (k + 1) - vm.z k
      ‖sk‖⁻¹ • (ContinuousLinearMap.id ℝ E -
        (ContinuousLinearMap.id ℝ E + (vm.lam k)⁻¹ • J).comp (Hinv (k + K))) sk)
      atTop (nhds 0) := by
    apply (hDM.comp (tendsto_add_atTop_nat K)).congr'
    filter_upwards [(tendsto_add_atTop_nat K).eventually hactual] with k hk
    change ‖s (k + K)‖⁻¹ • (ContinuousLinearMap.id ℝ E - L.comp (B (k + K))) (s (k + K)) = _
    have heq : k + 1 + K = k + K + 1 := by omega
    simp only [vm, chenFukushimaVmppaTail, Hinv, if_pos hk, heq, s, L]
  have hod := guarded_displacement_tendsto vm zbar hzero hlin
  have res := (vmppa_superlinear_iff vm zbar J (fun k => Hinv (k + K))
    (fun k x => (hHinv (k + K) x).1) (fun k x => (hHinv (k + K) x).2) hzero hdiff hod).2 hDMVm
  constructor
  · exact candidate_tendsto_of_tail K res.1
  · apply candidate_tendsto_of_tail K
    have heq (k : ℕ) : k + 1 + K = k + K + 1 := by omega
    simpa only [vm, chenFukushimaVmppaTail, heq] using res.2

private theorem chen_fukushima_finite_convex_real
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (data : ChenFukushimaObjects E) (hfinite : ∀ x, data.f x < ⊤)
    (hconvex : Guler1991.ConvexFunction ℝ data.f) :
    ConvexOn ℝ Set.univ (fun x => (data.f x).toReal) := by
  have hF (x : E) : ((data.f x).toReal : EReal) = data.f x :=
    EReal.coe_toReal (hfinite x).ne (data.proper.1 x)
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := hconvex x y a b ha hb hab
  rw [← hF, ← hF x, ← hF y, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at h
  exact EReal.coe_le_coe_iff.mp h

/-- Theorem 6's line-search argument only needs the uniform tolerance bound on
the tail. Keeping the original prefix preserves the initialized acceptance threshold. -/
private theorem chen_fukushima_unit_tail
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (alg : ChenFukushimaAlgorithm E data)
    (hfinite : ∀ x, data.f x < ⊤) (hconvex : Guler1991.ConvexFunction ℝ data.f)
    (zbar : E) (J : E →L[ℝ] E) (δ : ℕ → ℝ)
    (hT : (Guler1991.subdifferential data.f data.proper hconvex).IsMaximalMonotone)
    (hzero : (Guler1991.subdifferential data.f data.proper hconvex).inverse 0 = {zbar})
    (hderivative : ∀ eps : ℝ, 0 < eps → ∃ r > 0, ∀ u x, 0 < ‖u‖ → ‖u‖ ≤ r →
      ((Guler1991.subdifferential data.f data.proper hconvex).inverse u).Nonempty ∧
      (x ∈ (Guler1991.subdifferential data.f data.proper hconvex).inverse u →
        ‖x - zbar - J u‖ ≤ eps * ‖u‖))
    (hnot : ∀ k, alg.z k ≠ zbar) (hδ : ∀ k, 0 ≤ δ k) (hsum : Summable δ)
    (hsecond : ∀ k, data.f (data.approximateProximal k) ≤
      data.bundleModel k (data.chosen_inner_index k) (data.approximateProximal k) +
        (δ k ^ 2 / (2 * data.lam)) * ‖data.w k‖ ^ 2)
    (kbar : ℕ) (d eps : ℝ) (hd₀ : 0 ≤ d) (hd₁ : 0 < 1 - d) (heps : 0 < eps)
    (hδle : ∀ k ≥ kbar, δ k ≤ d)
    (hbudget : ∀ k ≥ kbar, eps +
      ‖(alg.H k - (ContinuousLinearMap.id ℝ E + data.lam⁻¹ • J)) (alg.w k)‖ /
        ‖alg.w k‖ + (1 + ‖J‖ / data.lam) * d ≤ alg.rho * (1 - d)) :
    (∃ k0, ∀ k ≥ k0, alg.tau k = 1 ∧
      ‖alg.z (k + 1) - zbar‖ ≤ alg.rho * ‖alg.z k - zbar‖) ∧
    LocalApproximationCriterion (Guler1991.subdifferential data.f data.proper hconvex) hT
      alg.z alg.w δ (fun _ => data.lam) (fun _ => data.lambda_pos) := by
  let T := Guler1991.subdifferential data.f data.proper hconvex
  let F (x : E) := (data.f x).toReal
  let L := ContinuousLinearMap.id ℝ E + data.lam⁻¹ • J
  let C := 1 + ‖J‖ / data.lam
  let β (k : ℕ) := ‖(alg.H k - L) (alg.w k)‖ / ‖alg.w k‖
  have hC₀ : 0 ≤ C := add_nonneg zero_le_one
    (div_nonneg (norm_nonneg _) data.lambda_pos.le)
  have hρ := alg.parameters.2.2
  have hF (x : E) : (F x : EReal) = data.f x :=
    EReal.coe_toReal (hfinite x).ne (data.proper.1 x)
  have hconvexF : ConvexOn ℝ Set.univ F := chen_fukushima_finite_convex_real data hfinite hconvex
  have hdom : ERealFunction.dom data.f = Set.univ := by
    ext x
    simpa [ERealFunction.dom] using hfinite x
  have hmin (x : E) : data.f x = sInf (Set.range data.f) ↔ x = zbar := by
    have hzero : (0 : E) ∈ T x ↔ x = zbar := by
      rw [← SetValuedOperator.mem_inverse_iff]
      rw [hzero, Set.mem_singleton_iff]
    rw [← hzero]
    constructor
    · intro hx u
      simpa [hx] using data.infimum_le_value u
    · intro hx
      exact le_antisymm (le_sInf (by rintro _ ⟨u, rfl⟩; simpa using hx u))
        (data.infimum_le_value x)
  have hsol : {x | data.f x = sInf (Set.range data.f)} = {zbar} := by
    ext x
    exact (hmin x).trans Set.mem_singleton_iff.symm
  have hL (x : E) : ‖L x‖ ≤ C * ‖x‖ := by
    have hJ := ContinuousLinearMap.le_opNorm J x
    have ha : 0 ≤ data.lam⁻¹ := inv_nonneg.mpr data.lambda_pos.le
    change ‖x + data.lam⁻¹ • J x‖ ≤ _
    calc
      _ ≤ ‖x‖ + ‖data.lam⁻¹ • J x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + data.lam⁻¹ * (‖J‖ * ‖x‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hJ ha) _
      _ = C * ‖x‖ := by dsimp [C]; rw [div_eq_mul_inv]; ring
  have hw (k : ℕ) : alg.w k = data.w k := by
    rw [alg.approximate_displacement, alg.approximate_proximal, alg.outer_point,
      data.approximate_displacement]
  have hβ (k : ℕ) :
      ‖(alg.H k - L) (alg.w k)‖ = β k * ‖alg.w k‖ := by
    dsimp only [β]
    by_cases hk : alg.w k = 0
    · simp [hk]
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hk)]
  have hmetric_bound (k : ℕ) (hk : kbar ≤ k) : ‖alg.H k (alg.w k)‖ ≤
      (C + alg.rho * (1 - d)) * ‖alg.w k‖ := by
    have hβle : β k ≤ alg.rho * (1 - d) := by
      have h := hbudget k hk
      change eps + β k + C * d ≤ _ at h
      linarith [mul_nonneg hC₀ hd₀]
    calc
      ‖alg.H k (alg.w k)‖ = ‖L (alg.w k) + (alg.H k - L) (alg.w k)‖ := by
        rw [ContinuousLinearMap.sub_apply, add_sub_cancel]
      _ ≤ ‖L (alg.w k)‖ + ‖(alg.H k - L) (alg.w k)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hβ, add_mul]; exact add_le_add (hL _) (mul_le_mul_of_nonneg_right hβle (norm_nonneg _))
  let rat (k : ℕ) := ‖alg.H k (alg.w k)‖ / ‖alg.w k‖
  have hrat₀ (k : ℕ) : 0 ≤ rat k := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hrat (k : ℕ) : rat k ≤ max (C + alg.rho * (1 - d))
      (∑ j ∈ Finset.range kbar, rat j) := by
    by_cases hk : kbar ≤ k
    · apply le_trans _ (le_max_left _ _)
      by_cases hzero : alg.w k = 0
      · simpa [rat, hzero] using add_nonneg hC₀ (mul_nonneg hρ.1.le hd₁.le)
      · exact (div_le_iff₀ (norm_pos_iff.mpr hzero)).2 (hmetric_bound k hk)
    · exact (Finset.single_le_sum (fun j _ => hrat₀ j)
        (Finset.mem_range.mpr (lt_of_not_ge hk))).trans (le_max_right _ _)
  have hmetric : Bornology.IsBounded (Set.range rat) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨max (C + alg.rho * (1 - d)) (∑ j ∈ Finset.range kbar, rat j), ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hrat₀ k)] using hrat k
  have hdiff : SetValuedDifferentiableAt T.inverse 0 := by
    refine ⟨zbar, hzero, J, ?_⟩
    simpa only [sub_zero] using hderivative
  obtain ⟨z', hz', hz, hD, hw₀⟩ := chen_fukushima_converges_to_local_solution
    data alg hfinite (by rw [hsol]; exact ⟨Set.singleton_nonempty _, isCompact_singleton.isBounded⟩)
    hmetric hconvex hdiff
  have hzz : zbar = z' := (hz' zbar).1 ((hmin zbar).2 rfl)
  subst z'
  have hprox (z u : E) :
      data.lam * F (data.p z) + (1 / 2 : ℝ) * ‖data.p z - z‖ ^ 2 ≤
      data.lam * F u + (1 / 2 : ℝ) * ‖u - z‖ ^ 2 := by
    have h := data.proximal_minimizer z u
    rw [← hF (data.p z), ← hF u, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_pow, ← EReal.coe_pow, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  have hp_mem (z : E) : data.p z ∈ T.inverse (-data.lam⁻¹ • data.D z) := by
    rw [SetValuedOperator.mem_inverse_iff, data.displacement, neg_smul, ← smul_neg, neg_sub]
    let p := data.p z
    change ∀ u, data.f p + (⟪data.lam⁻¹ • (z - p), u - p⟫_ℝ : ℝ) ≤ data.f u
    intro u
    let v := u - p
    have hseg (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
        0 ≤ 2 * data.lam * (F u - F p) + 2 * ⟪p - z, v⟫_ℝ + t * ‖v‖ ^ 2 := by
      have hpoint : (1 - t) • p + t • u = p + t • v := by dsimp [v]; module
      have hJensen := hconvexF.2 (Set.mem_univ p) (Set.mem_univ u)
        (sub_nonneg.mpr ht₁) ht.le (show 1 - t + t = 1 by ring)
      rw [hpoint, smul_eq_mul, smul_eq_mul] at hJensen
      have h := hprox z (p + t • v)
      change data.lam * F p + (1 / 2 : ℝ) * ‖p - z‖ ^ 2 ≤ _ at h
      rw [show p + t • v - z = p - z + t • v by abel, norm_add_sq_real,
        real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
      apply nonneg_of_mul_nonneg_left _ ht
      nlinarith only [h, mul_le_mul_of_nonneg_left hJensen data.lambda_pos.le]
    have hlim : 0 ≤ 2 * data.lam * (F u - F p) + 2 * ⟪p - z, v⟫_ℝ := by
      by_contra! hn
      obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt (neg_pos.mpr hn) (‖v‖ ^ 2)
      have hs := hseg (min t 1) (lt_min ht zero_lt_one) (min_le_right _ _)
      have hb := mul_le_mul_of_nonneg_right (min_le_left t 1) (sq_nonneg ‖v‖)
      linarith only [hs, hb, hsmall]
    rw [← hF p, ← hF u, ← EReal.coe_add, EReal.coe_le_coe_iff,
      real_inner_smul_left, ← div_eq_inv_mul]
    rw [show p - z = -(z - p) by abel, inner_neg_left] at hlim
    have hquot : ⟪z - p, v⟫_ℝ / data.lam ≤ F u - F p :=
      (div_le_iff₀ data.lambda_pos).2 (by nlinarith only [hlim])
    linarith
  have hD_le (z : E) : ‖data.D z‖ ≤ ‖z - zbar‖ := by
    have hfmin : F zbar ≤ F (data.p z) := by
      have h := data.infimum_le_value (data.p z)
      rw [← (hmin zbar).2 rfl, ← hF, ← hF, EReal.coe_le_coe_iff] at h
      exact h
    rw [data.displacement, ← norm_sub_rev zbar z]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    linarith [hprox z zbar, mul_le_mul_of_nonneg_left hfmin data.lambda_pos.le]
  have happ (k : ℕ) :
      ‖alg.w k - data.D (alg.z k)‖ ≤ δ k * ‖alg.w k‖ ∧
      (1 - δ k) * ‖alg.w k‖ ≤ ‖data.D (alg.z k)‖ ∧
      ‖data.D (alg.z k)‖ ≤ (1 + δ k) * ‖alg.w k‖ := by
    rw [hw, alg.outer_point]
    exact bundle_criteria_imply_local_approximation data (by rwa [hdom]) k _ (hδ k) (hsecond k)
  have hlocal : LocalApproximationCriterion T hT alg.z alg.w δ
      (fun _ => data.lam) (fun _ => data.lambda_pos) := by
    refine ⟨fun k => ⟨data.D (alg.z k), ?_, (happ k).1⟩, hsum⟩
    refine ⟨data.p (alg.z k), ?_, data.displacement _⟩
    change data.p (alg.z k) ∈ (data.lam • T).resolvent (alg.z k)
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    have hmem : -data.lam⁻¹ • data.D (alg.z k) ∈ T (data.p (alg.z k)) := hp_mem _
    refine ⟨_, hmem, ?_⟩
    rw [smul_smul, mul_neg, mul_inv_cancel₀ data.lambda_pos.ne', neg_smul, one_smul,
      data.displacement]
    abel
  have hwpos (k : ℕ) : 0 < ‖alg.w k‖ := by
    apply norm_pos_iff.mpr
    intro hk
    have hDz : data.D (alg.z k) = 0 := norm_eq_zero.mp (le_antisymm
      (by simpa [hk] using (happ k).2.2) (norm_nonneg _))
    have hp := hp_mem (alg.z k)
    rw [hDz, smul_zero, hzero, Set.mem_singleton_iff] at hp
    have he := data.displacement (alg.z k)
    rw [hDz, hp, eq_comm, sub_eq_zero] at he
    exact hnot k he.symm
  let trial (k : ℕ) := alg.pA k + (alg.H k (alg.w k) - alg.w k)
  have htrial (k : ℕ) : trial k = alg.z k + alg.H k (alg.w k) := by
    change alg.pA k + (alg.H k (alg.w k) - alg.w k) = _
    have hpA : alg.pA k = alg.z k + alg.w k := by rw [alg.approximate_displacement]; abel
    rw [hpA]
    abel
  have htest : ∀ᶠ k in atTop, data.f (trial k) ≤ (alg.M : EReal) := by
    have ht : Tendsto (fun k => alg.H k (alg.w k)) atTop (nhds 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop kbar).mono fun k hk => hmetric_bound k hk)
        (by simpa using hw₀.norm.const_mul (C + alg.rho * (1 - d)))
    have htrial_tendsto : Tendsto trial atTop (nhds zbar) := by
      have heq : trial = fun k => alg.z k + alg.H k (alg.w k) := funext htrial
      rw [heq]
      simpa only [add_zero] using hz.add ht
    have hM : F zbar < alg.M := by
      have hs : data.f zbar < data.f (alg.z 0) := by
        apply lt_of_le_of_ne
        · rw [(hmin zbar).2 rfl]
          exact data.infimum_le_value _
        · exact fun h => hnot 0 ((hmin _).mp (h.symm.trans ((hmin zbar).2 rfl)))
      have hm := alg.M_large_enough
      rw [← hF, ← hF, EReal.coe_lt_coe_iff] at hs
      rw [← hF, EReal.coe_le_coe_iff] at hm
      exact hs.trans_le hm
    have hcont : Continuous F := continuousOn_univ.mp (hconvexF.continuousOn isOpen_univ)
    filter_upwards [(hcont.tendsto zbar).comp htrial_tendsto (Iio_mem_nhds hM)] with k hk
    rw [← hF, EReal.coe_le_coe_iff]
    exact le_of_lt hk
  have hrem : ∀ᶠ k in atTop,
      ‖data.p (alg.z k) - zbar - J (-data.lam⁻¹ • data.D (alg.z k))‖ ≤
        eps * ‖alg.w k‖ := by
    obtain ⟨r, hr, hder⟩ := hderivative (eps * data.lam / (1 + d))
      (div_pos (mul_pos heps data.lambda_pos) (by linarith))
    have hsmall := (Metric.tendsto_atTop.1 hD) (data.lam * r) (mul_pos data.lambda_pos hr)
    obtain ⟨N, hN⟩ := hsmall
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop kbar] with k hk hktail
    let v := data.D (alg.z k)
    let u := -data.lam⁻¹ • v
    have hu : ‖u‖ = ‖v‖ / data.lam := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr data.lambda_pos)]
      ring
    have hur : ‖u‖ ≤ r := by
      rw [hu]
      exact (div_le_iff₀ data.lambda_pos).2 (by simpa [v, dist_zero_right, mul_comm] using (hN k hk).le)
    have hu₀ : 0 < ‖u‖ := by
      by_contra! hn
      have hu_zero := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
      have hv_zero : v = 0 := by
        have hv : ‖v‖ / data.lam = 0 := by rw [← hu, hu_zero, norm_zero]
        exact norm_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right data.lambda_pos.ne')
      have hlower := (happ k).2.1
      change (1 - δ k) * ‖alg.w k‖ ≤ ‖v‖ at hlower
      rw [hv_zero, norm_zero] at hlower
      exact (not_lt_of_ge hlower) (mul_pos (hd₁.trans_le
        (sub_le_sub_left ((hδle k hktail)) 1)) (hwpos k))
    have hb : ‖v‖ ≤ (1 + d) * ‖alg.w k‖ :=
      (happ k).2.2.trans (mul_le_mul_of_nonneg_right
        (add_le_add_right ((hδle k hktail)) 1) (norm_nonneg _))
    calc
      _ ≤ (eps * data.lam / (1 + d)) * ‖u‖ :=
        (hder u (data.p (alg.z k)) hu₀ hur).2 (hp_mem _)
      _ ≤ (eps * data.lam / (1 + d)) * (((1 + d) * ‖alg.w k‖) / data.lam) := by
        rw [hu]
        exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right data.lambda_pos).2 hb)
          (div_nonneg (mul_nonneg heps.le data.lambda_pos.le) (by linarith))
      _ = _ := by field_simp [data.lambda_pos.ne', show 1 + d ≠ 0 by linarith]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htest.and hrem)
  let K := max N (max kbar 1)
  have hK₁ : 1 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hKbar : kbar ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcontract (k : ℕ) (hk : K ≤ k) :
      ‖trial k - zbar‖ ≤ alg.rho * ((1 - d) * ‖alg.w k‖) := by
    let v := data.D (alg.z k)
    let u := -data.lam⁻¹ • v
    let R := data.p (alg.z k) - zbar - J u
    have hsplit : trial k - zbar =
        R + (alg.H k - L) (alg.w k) + L (alg.w k - v) := by
      rw [htrial, ContinuousLinearMap.sub_apply, map_sub]
      dsimp [R, u, L]
      rw [map_smul, show v = data.p (alg.z k) - alg.z k from data.displacement _]
      simp only [neg_smul, map_sub, smul_sub]
      abel
    have he := (hN k ((le_max_left _ _).trans hk)).2
    have hktail : kbar ≤ k := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hk
    have happrox := mul_le_mul_of_nonneg_left (happ k).1 hC₀
    have hbud := hbudget k hktail
    change eps + β k + C * d ≤ alg.rho * (1 - d) at hbud
    rw [hsplit]
    calc
      _ ≤ ‖R‖ + ‖(alg.H k - L) (alg.w k)‖ + ‖L (alg.w k - v)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ eps * ‖alg.w k‖ + β k * ‖alg.w k‖ +
          C * (d * ‖alg.w k‖) := by
        rw [hβ]
        exact add_le_add (add_le_add_left he _) ((hL _).trans (happrox.trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (hδle k hktail) (norm_nonneg _)) hC₀)))
      _ = (eps + β k + C * d) * ‖alg.w k‖ := by ring
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hbud (norm_nonneg (alg.w k))
  have heta : ∀ k ≥ 1, 0 < alg.eta k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [alg.eta_initial]; exact hwpos 0
    | succ k hk ih =>
      by_cases ht : ‖alg.w k‖ ≤ alg.rho * alg.eta k ∧ data.f (trial k) ≤ (alg.M : EReal)
      · rw [(alg.unit_step k hk ht.1 ht.2).2]
        exact hwpos k
      · rw [alg.failed_unit_step k hk ht]
        exact ih
  have hready : ∃ k ≥ K, ‖alg.w k‖ ≤ alg.rho * alg.eta k := by
    by_contra! hf
    have hconstant : ∀ k ≥ K, alg.eta k = alg.eta K := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [alg.failed_unit_step k (hK₁.trans hk) (fun h => (not_le_of_gt (hf k hk)) h.1), ih]
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hw₀ _ (mul_pos hρ.1 (heta K hK₁))
    have hn' := hn (max K n) (le_max_right _ _)
    rw [dist_zero_right, ← hconstant _ (le_max_left _ _)] at hn'
    exact (not_lt_of_ge (hf _ (le_max_left _ _)).le) hn'
  obtain ⟨k0, hk0, hstart⟩ := hready
  have hall : ∀ k ≥ k0, ‖alg.w k‖ ≤ alg.rho * alg.eta k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hstart
    | succ k hk ih =>
      have htail := hk0.trans hk
      have hstep := alg.unit_step k (hK₁.trans htail) ih (hN k ((le_max_left _ _).trans htail)).1
      have hztrial : alg.z (k + 1) = trial k := by rw [alg.update, hstep.1, one_smul]
      have hlow : (1 - d) * ‖alg.w (k + 1)‖ ≤ ‖data.D (alg.z (k + 1))‖ :=
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (hδle _ (hKbar.trans (htail.trans (Nat.le_succ k)))) 1)
          (norm_nonneg _)).trans (happ (k + 1)).2.1
      have hzerr : ‖alg.z (k + 1) - zbar‖ ≤ alg.rho * ((1 - d) * ‖alg.w k‖) := by
        rw [hztrial]
        exact hcontract k htail
      have h := hlow.trans ((hD_le _).trans hzerr)
      rw [hstep.2]
      apply le_of_mul_le_mul_left _ hd₁
      simpa only [mul_left_comm] using h
  refine ⟨⟨k0, fun k hk => ?_⟩, hlocal⟩
  have htail := hk0.trans hk
  have ht := (alg.unit_step k (hK₁.trans htail) (hall k hk)
    (hN k ((le_max_left _ _).trans htail)).1).1
  refine ⟨ht, ?_⟩
  have hztrial : alg.z (k + 1) = trial k := by rw [alg.update, ht, one_smul]
  rw [hztrial]
  exact (hcontract k htail).trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left (hδle k (hKbar.trans htail)) 1)
      (norm_nonneg _)).trans ((happ k).2.1.trans (hD_le _))) hρ.1.le)

/-- The finite prefix of each bundle used by the BFGS safeguard. -/
def ChenFukushimaAlgorithm.acceptedPrefix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {data : ChenFukushimaObjects E} (alg : ChenFukushimaAlgorithm E data)
    (hconvex : Guler1991.ConvexFunction ℝ data.f) : ChenFukushimaAcceptedRun E where
  f := data.f
  proper := data.proper
  convex_epigraph := (ERealFunction.convex_epigraph_iff_jensen_on_dom data.f).2
    (fun {x y} _ _ {a} ha ha1 => hconvex x y a (1 - a) ha.le
      (sub_nonneg.mpr ha1.le) (by ring))
  lam := data.lam
  lambda_pos := data.lambda_pos
  z := alg.z
  w := alg.w
  H := alg.H
  sigma := alg.sigma
  gamma := alg.gamma
  rho := alg.rho
  parameters := alg.parameters
  M := alg.M
  initial_ceiling := alg.M_large_enough
  sigmaK := alg.sigmaK
  sigma_bounds := alg.sigma_bounds
  acceptedIndex := data.chosen_inner_index
  accepted_index_pos := data.chosen_inner_index_pos
  innerPoint k i := data.innerMinimizer k i
  subgradient k i := data.subgradient k i
  cut_support k i := data.bundle_subgradient k i
  bundleModel := data.bundleModel
  bundle_model_eq k j hj hle u := by
    rw [data.bundle_model_eq k j hj]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      let i' : Fin j := ⟨i, Finset.mem_range.mp hi⟩
      exact Finset.le_sup' (fun l : Fin j => data.f (data.innerMinimizer k l) +
        (↑⟪data.subgradient k l, u - data.innerMinimizer k l⟫_ℝ : EReal)) (Finset.mem_univ i')
    · apply Finset.sup'_le
      intro i _
      exact Finset.le_sup' (fun l : ℕ => data.f (data.innerMinimizer k l) +
        (↑⟪data.subgradient k l, u - data.innerMinimizer k l⟫_ℝ : EReal))
        (Finset.mem_range.mpr i.isLt)
  inner_minimizes_bundle k j hj _ u := by
    rw [alg.outer_point]
    exact data.inner_minimizes_bundle k j hj u
  pA := alg.pA
  accepted_point k := (alg.approximate_proximal k).trans (data.approximate_proximal_eq k)
  inner_stopping := alg.inner_stopping
  approximate_displacement := alg.approximate_displacement
  symmetric_positive_definite := alg.symmetric_positive_definite
  tau := alg.tau
  eta := alg.eta
  eta_initial := alg.eta_initial
  m := alg.m
  unit_step := alg.unit_step
  failed_unit_step := alg.failed_unit_step
  backtracking := alg.backtracking
  update := alg.update

/-- Theorem 7 with a strict conjugation margin for the BFGS candidates. -/
theorem chen_fukushima_bfgs_superlinear
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (alg : ChenFukushimaAlgorithm E data)
    (hfinite : ∀ x, data.f x < ⊤) (hconvex : Guler1991.ConvexFunction ℝ data.f)
    (step : ChenFukushimaBFGSStep E (alg.acceptedPrefix hconvex))
    (zbar : E) (J : E →L[ℝ] E) (δ : ℕ → ℝ)
    (hquad : SetValuedQuadraticGrowthAt
      (Guler1991.subdifferential data.f data.proper hconvex).inverse 0)
    (hzero : (Guler1991.subdifferential data.f data.proper hconvex).inverse 0 = {zbar})
    (hderivative : ∀ eps : ℝ, 0 < eps → ∃ r > 0, ∀ u x, 0 < ‖u‖ → ‖u‖ ≤ r →
      ((Guler1991.subdifferential data.f data.proper hconvex).inverse u).Nonempty ∧
      (x ∈ (Guler1991.subdifferential data.f data.proper hconvex).inverse u →
        ‖x - zbar - J u‖ ≤ eps * ‖u‖))
    (hlam : 1 ≤ data.lam)
    (hlambda : 2 * ‖J‖ / (alg.rho - step.epsilon) < data.lam)
    (hδ : ∀ k, 0 ≤ δ k) (hδmono : Antitone δ) (hsum : Summable δ)
    (hsecond : ∀ k, data.f (data.approximateProximal k) ≤
      data.bundleModel k (data.chosen_inner_index k) (data.approximateProximal k) +
        (δ k ^ 2 / (2 * data.lam)) * ‖data.w k‖ ^ 2)
    (hnot : ∀ k, alg.z k ≠ zbar)
    (hJsym : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ)
    (hmargin : ∀ B : ℕ → E →L[ℝ] E,
      (∀ k, (step.hatH k).comp (B k) = ContinuousLinearMap.id ℝ E) →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ k in atTop,
        ‖(step.hatH k).comp (J.comp (B k))‖ / data.lam ≤
          (alg.rho - step.epsilon) / 2 - η) :
    (∃ K, (∀ k ≥ K, alg.tau k = 1) ∧
      ∃ vm : VariableMetricProximalPoint E,
        (∀ k, vm.z k = alg.z (k + K) ∧ vm.w k = alg.w (k + K) ∧
          vm.H k = alg.H (k + K) ∧ vm.lam k = data.lam ∧
          vm.approximation_error k = δ (k + K)) ∧
        LocalConvergenceHypotheses E (Guler1991.subdifferential data.f data.proper hconvex)
          vm zbar J) ∧
    (∃ k0, ∀ k ≥ k0,
      0 < ⟪alg.w k - alg.w (k + 1), alg.z (k + 1) - alg.z k⟫_ℝ ∧
        alg.H k = step.hatH k) ∧
    Bornology.IsBounded (Set.range fun k => ‖alg.H k‖) ∧
    (∃ Hinv : ℕ → E →L[ℝ] E,
      (∀ k x, Hinv k (alg.H k x) = x ∧ alg.H k (Hinv k x) = x) ∧
        Bornology.IsBounded (Set.range fun k => ‖Hinv k‖)) ∧
    Tendsto alg.z atTop (nhds zbar) ∧
    Tendsto (fun k => ‖alg.z (k + 1) - zbar‖ / ‖alg.z k - zbar‖) atTop (nhds 0) := by
  let run := alg.acceptedPrefix hconvex
  let T := Guler1991.subdifferential data.f data.proper hconvex
  have hT : T.IsMaximalMonotone := by
    have hcont := continuousOn_univ.mp
      ((chen_fukushima_finite_convex_real data hfinite hconvex).continuousOn isOpen_univ)
    have hf : (fun x => ((data.f x).toReal : EReal)) = data.f := by
      funext x
      exact EReal.coe_toReal (hfinite x).ne (data.proper.1 x)
    have hc := EReal.continuous_coe_iff.mpr hcont
    rw [hf] at hc
    have hgamma := (ERealFunction.mem_gamma_iff data.f).2
      ⟨ERealFunction.isConvex_of_convex_epigraph data.proper run.convex_epigraph,
        hc.lowerSemicontinuous⟩
    have hmax := ERealFunction.subdifferential_isMaximalMonotone_of_mem_gammaZero
      (ERealFunction.properIoi_mem_gammaZero_of_mem_gamma data.proper hgamma)
    have hEq : T = ERealFunction.subdifferential (ERealFunction.properIoi data.f data.proper) := by
      ext x u
      change (∀ y, data.f x + (↑⟪u, y - x⟫_ℝ : EReal) ≤ data.f y) ↔
        ∀ y, (↑⟪y - x, u⟫_ℝ : EReal) + data.f x ≤ data.f y
      simp only [real_inner_comm u, add_comm (data.f x)]
    exact hEq ▸ hmax
  have hρ := alg.parameters.2.2
  have hε : 0 < step.epsilon := step.epsilon_range.1
  have hεupper : step.epsilon < alg.rho / 10 := step.epsilon_range.2
  have hρeps : 0 < alg.rho - step.epsilon := by linarith [hρ.1]
  have hJ : ‖J‖ / data.lam < (alg.rho - step.epsilon) / 2 := by
    rw [div_lt_iff₀ data.lambda_pos]
    have h := (div_lt_iff₀ hρeps).mp hlambda
    nlinarith
  have hlamJ : 2 * ‖J‖ < data.lam := by
    have h := (div_lt_iff₀ hρeps).mp hlambda
    have h' := mul_lt_mul_of_pos_left (show alg.rho - step.epsilon < 1 by linarith [hρ.2])
      data.lambda_pos
    linarith
  have hguard (k : ℕ) : ‖alg.H k (alg.w k) - alg.w k‖ ≤
      ((alg.rho - step.epsilon) / 2) * ‖alg.w k‖ := by
    cases k with
    | zero =>
      have hinit : alg.H 0 (alg.w 0) = alg.w 0 := (step.initial_identity (alg.w 0)).1
      rw [hinit, sub_self, norm_zero]
      exact mul_nonneg (by linarith) (norm_nonneg _)
    | succ k =>
      have hs := step.safeguarded_update k (alg.w (k + 1))
      change (if ‖alg.w (k + 1) - step.hatH (k + 1) (alg.w (k + 1))‖ ≤
          ((alg.rho - step.epsilon) / 2) * ‖alg.w (k + 1)‖ then
        alg.H (k + 1) (alg.w (k + 1)) = step.hatH (k + 1) (alg.w (k + 1))
        else alg.H (k + 1) (alg.w (k + 1)) = alg.w (k + 1)) at hs
      by_cases h : ‖alg.w (k + 1) - step.hatH (k + 1) (alg.w (k + 1))‖ ≤
          ((alg.rho - step.epsilon) / 2) * ‖alg.w (k + 1)‖
      · rw [if_pos h] at hs
        rw [hs, norm_sub_rev]
        exact h
      · rw [if_neg h] at hs
        rw [hs, sub_self, norm_zero]
        exact mul_nonneg (by linarith) (norm_nonneg _)
  have hβ (k : ℕ) :
      ‖(alg.H k - (ContinuousLinearMap.id ℝ E + data.lam⁻¹ • J)) (alg.w k)‖ /
        ‖alg.w k‖ ≤ alg.rho - step.epsilon := by
    by_cases hw : alg.w k = 0
    · simpa [hw] using hρeps.le
    rw [div_le_iff₀ (norm_pos_iff.mpr hw), ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply,
      ← sub_sub]
    have hJw : ‖data.lam⁻¹ • J (alg.w k)‖ ≤
        (‖J‖ / data.lam) * ‖alg.w k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr data.lambda_pos.le),
        div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (J.le_opNorm _) (inv_nonneg.mpr data.lambda_pos.le)
    calc
      _ ≤ ‖alg.H k (alg.w k) - alg.w k‖ + ‖data.lam⁻¹ • J (alg.w k)‖ := norm_sub_le _ _
      _ ≤ ((alg.rho - step.epsilon) / 2) * ‖alg.w k‖ +
          ((alg.rho - step.epsilon) / 2) * ‖alg.w k‖ :=
        add_le_add (hguard k) (hJw.trans (mul_le_mul_of_nonneg_right hJ.le (norm_nonneg _)))
      _ = _ := by ring
  let C := 1 + ‖J‖ / data.lam
  obtain ⟨d₀, hd₀, hsmall⟩ := exists_pos_mul_lt (half_pos hε) (C + alg.rho)
  let d := min d₀ (1 / 4)
  have hd : 0 < d := lt_min hd₀ (by norm_num)
  have hd₁ : 0 < 1 - d := by
    have h := min_le_right d₀ (1 / 4 : ℝ)
    change d ≤ 1 / 4 at h
    linarith
  have hCd : (C + alg.rho) * d < step.epsilon / 2 := by
    have hC : 0 ≤ C + alg.rho :=
      add_nonneg (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) data.lambda_pos.le)) hρ.1.le
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hC).trans_lt (by simpa [mul_comm] using hsmall)
  have hδevent : ∀ᶠ k in atTop, δ k ≤ d :=
    (hsum.tendsto_atTop_zero.eventually (eventually_lt_nhds hd)).mono fun _ hk => hk.le
  obtain ⟨Kbar, hKbar⟩ := eventually_atTop.mp hδevent
  have hdBound : δ Kbar ≤ d := hKbar Kbar le_rfl
  have hCdBound : (C + alg.rho) * δ Kbar < step.epsilon / 2 := by
    have hC : 0 ≤ C + alg.rho :=
      add_nonneg (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) data.lambda_pos.le)) hρ.1.le
    exact (mul_le_mul_of_nonneg_left hdBound hC).trans_lt hCd
  have hbudget (k : ℕ) :
      step.epsilon / 2 +
        ‖(alg.H k - (ContinuousLinearMap.id ℝ E + data.lam⁻¹ • J)) (alg.w k)‖ /
          ‖alg.w k‖ + C * δ Kbar ≤ alg.rho * (1 - δ Kbar) := by
    nlinarith only [hβ k, hCdBound]
  obtain ⟨⟨K, hK⟩, happrox⟩ := chen_fukushima_unit_tail data alg hfinite hconvex
    zbar J δ hT hzero hderivative hnot hδ hsum hsecond Kbar (δ Kbar) (step.epsilon / 2)
    (hδ Kbar) (by linarith) (half_pos hε) (fun _ hk => hδmono hk) (fun k _ => hbudget k)
  have hunit : ∀ k ≥ K, run.tau k = 1 := fun k hk => (hK k hk).1
  have hlinear : ∀ k ≥ K, ‖run.z (k + 1) - zbar‖ ≤ run.rho * ‖run.z k - zbar‖ :=
    fun k hk => (hK k hk).2
  let vm := chenFukushimaVmppaTail run T hT δ K hlam hunit happrox
  have hderiv (eps : ℝ) (heps : 0 < eps) : ∃ r > 0,
      ∀ u x, 0 < ‖u‖ → ‖u‖ ≤ r → x ∈ T.inverse u →
        ‖x - zbar - J u‖ ≤ eps * ‖u‖ := by
    obtain ⟨r, hr, h⟩ := hderivative eps heps
    exact ⟨r, hr, fun u x hu hu' => (h u x hu hu').2⟩
  refine ⟨⟨K, hunit, vm, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · exact chen_fukushima_local_hypotheses run T hT δ zbar J K hlam hlamJ hunit
      hlinear hquad hzero hderiv happrox
  · exact safeguarded_bfgs_tail_rate run step T hT δ zbar J K hlam hlamJ hunit hlinear
      hnot hquad hzero hderivative hδ happrox hJsym hmargin

end BurkeVariableMetric
