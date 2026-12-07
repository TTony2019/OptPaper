import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.lem_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.lem_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.lem_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_thm_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_thm_2
namespace BurkeVariableMetric
/-- The finite-dimensional, reindexed BFGS tail used in Theorem 1 has strict
curvature, bounded direct and inverse matrices, and vanishing Dennis--Moré
residual.  This is the matrix part of the paper's symmetric-updating theorem;
it applies after transport through an orthonormal basis. -/
private theorem symmetric_bfgs_matrix_tail {N : Type*} [Fintype N] [DecidableEq N]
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

private theorem symmetric_tendsto_of_tail
    {E : Type*} [TopologicalSpace E] {f : ℕ → E} {a : E} (K : ℕ)
    (hf : Tendsto (fun n => f (n + K)) atTop (nhds a)) :
    Tendsto f atTop (nhds a) := by
  rw [← Filter.map_add_atTop_eq_nat K]
  exact hf



open scoped InnerProductSpace

private theorem symmetric_displacement_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E)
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


private theorem symmetric_displacement_tendsto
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
  apply symmetric_tendsto_of_tail K
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (symmetric_displacement_bound alg hzero _).trans (hdist n))
  have ht := (summable_geometric_of_lt_one hq.le hq1).tendsto_atTop_zero
  simpa only [mul_zero] using tendsto_const_nhds.mul ht (a := ‖alg.z K - zbar‖)

private theorem symmetric_bfgs_next_inverse {E : Type*} [NormedAddCommGroup E]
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

private theorem symmetric_bfgs_direct_sequence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (strategy : SymmetricBFGSUpdating E alg) :
    ∃ B : ℕ → E →L[ℝ] E,
      (∀ k x, B k (alg.H k x) = x) ∧ (∀ k x, alg.H k (B k x) = x) ∧
      (∀ k x z, ⟪B k x, z⟫_ℝ = ⟪x, B k z⟫_ℝ) ∧
      (∀ k x, x ≠ 0 → 0 < ⟪x, B k x⟫_ℝ) ∧
      (∀ k, let s := alg.z (k + 1) - alg.z k
        let y := strategy.y k
        0 < ⟪y, s⟫_ℝ → ∀ x,
          B (k + 1) x = B k x - (⟪s, B k x⟫_ℝ / ⟪s, B k s⟫_ℝ) • B k s
            + (⟪y, x⟫_ℝ / ⟪y, s⟫_ℝ) • y) := by
  classical
  let inv_ok (H B : E →L[ℝ] E) :=
    (∀ x, B (H x) = x) ∧ (∀ x, H (B x) = x) ∧
    (∀ x z, ⟪B x, z⟫_ℝ = ⟪x, B z⟫_ℝ) ∧ (∀ x, x ≠ 0 → 0 < ⟪x, B x⟫_ℝ)
  have hnext (k : ℕ) (B : E →L[ℝ] E) (hB : inv_ok (alg.H k) B)
      (hc : 0 < ⟪strategy.y k, alg.z (k + 1) - alg.z k⟫_ℝ) :=
    symmetric_bfgs_next_inverse (alg.H k) (alg.H (k + 1)) B
      (alg.z (k + 1) - alg.z k) (strategy.y k) hB.1 hB.2.1 hB.2.2.1 hB.2.2.2 hc
      (fun x => by simpa only [if_neg (not_le_of_gt hc)] using strategy.bfgs_update k x)
  have hex : ∀ k, ∃ B : E →L[ℝ] E, inv_ok (alg.H k) B := by
    intro k
    induction k with
    | zero =>
      have hker : Function.Injective (alg.H 0) := by
        intro x z h
        by_contra! hne
        have hpos := strategy.initial_positive_definite (x - z) (sub_ne_zero.mpr hne)
        rw [map_sub, h, sub_self, inner_zero_right] at hpos
        exact (lt_irrefl _ hpos)
      let e := (LinearEquiv.ofInjectiveEndo (alg.H 0).toLinearMap hker).toContinuousLinearEquiv
      let B : E →L[ℝ] E := e.symm
      have hl (x : E) : B (alg.H 0 x) = x := e.symm_apply_apply x
      have hr (x : E) : alg.H 0 (B x) = x := e.apply_symm_apply x
      refine ⟨B, hl, hr, ?_, ?_⟩
      · intro x z
        simpa only [hr] using (strategy.initial_symmetric (B x) (B z)).symm
      · intro x hx
        have hBx : B x ≠ 0 := by
          intro hh
          apply hx
          simpa [hh] using (hr x).symm
        rw [real_inner_comm (B x) x]
        simpa only [hr] using strategy.initial_positive_definite (B x) hBx
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      by_cases hc : 0 < ⟪strategy.y k, alg.z (k + 1) - alg.z k⟫_ℝ
      · obtain ⟨C, hl, hr, hs, hp, _⟩ := hnext k B hB hc
        exact ⟨C, hl, hr, hs, hp⟩
      · have heq : alg.H (k + 1) = alg.H k := by
          ext x
          simpa only [if_pos (le_of_not_gt hc)] using strategy.bfgs_update k x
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
private theorem symmetric_bfgs_matrix_transport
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
  obtain ⟨_, hlim, hMbdd, Mi, hMi, hMibdd⟩ := symmetric_bfgs_matrix_tail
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
  · apply symmetric_tendsto_of_tail K
    let upper (n : ℕ) := c * (‖(M (n + 1) - mat G).mulVec (v (n + 1))‖ / ‖v (n + 1)‖)
    refine squeeze_zero (g := upper) (fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ ?_
    · intro n
      have h := hratio₂ ((B (n + K) - G) (s (n + K))) (s (n + K))
      simpa [upper, M, idx, v, Matrix.sub_mulVec, hmul, map_sub,
        ContinuousLinearMap.sub_apply] using h
    · simpa [upper, Function.comp_def] using (hlim.comp (tendsto_add_atTop_nat 1)).const_mul c

/-- Transfer the inverse-metric update to direct BFGS and apply the matrix
stability theorem in orthonormal coordinates on the strictly curved tail. -/
private theorem symmetric_bfgs_stability {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (strategy : SymmetricBFGSUpdating E alg)
    (G : E →L[ℝ] E) (K : ℕ)
    (hGsym : ∀ x y, ⟪G x, y⟫_ℝ = ⟪x, G y⟫_ℝ)
    (hGpos : ∀ x, x ≠ 0 → 0 < ⟪x, G x⟫_ℝ)
    (hcurv : ∀ k ≥ K, 0 < ⟪strategy.y k, alg.z (k + 1) - alg.z k⟫_ℝ)
    (hsum : Summable (fun k => ‖strategy.y k - G (alg.z (k + 1) - alg.z k)‖ /
      ‖alg.z (k + 1) - alg.z k‖)) :
    ∃ B : ℕ → E →L[ℝ] E,
      (∀ k x, B k (alg.H k x) = x) ∧ (∀ k x, alg.H k (B k x) = x) ∧
      (∀ k ≥ K, ∀ x,
        let s := alg.z (k + 1) - alg.z k
        let y := strategy.y k
        B (k + 1) x = B k x - (⟪s, B k x⟫_ℝ / ⟪s, B k s⟫_ℝ) • B k s
          + (⟪y, x⟫_ℝ / ⟪y, s⟫_ℝ) • y) ∧
      Bornology.IsBounded (Set.range fun k => ‖alg.H k‖) ∧
      Bornology.IsBounded (Set.range fun k => ‖B k‖) ∧
      Tendsto (fun k => ‖(B k - G) (alg.z (k + 1) - alg.z k)‖ /
        ‖alg.z (k + 1) - alg.z k‖) atTop (nhds 0) := by
  obtain ⟨B, hleft, hright, hsym, hpos, hupdate⟩ :=
    symmetric_bfgs_direct_sequence alg strategy
  have hrec (k : ℕ) (hk : K ≤ k) := hupdate k (hcurv k hk)
  have hst := symmetric_bfgs_matrix_transport alg.H B G
    (fun k => alg.z (k + 1) - alg.z k) strategy.y K hright hsym hpos
    hGsym hGpos hcurv hrec hsum
  exact ⟨B, hleft, hright, hrec, hst⟩

/-- The symmetric variable-metric method converges superlinearly on nonterminating runs. -/
theorem symmetric_vmppa_superlinear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (strategy : SymmetricBFGSUpdating E alg)
    (zbar : E) (J : E →L[ℝ] E)
    (hlocal : LocalConvergenceHypotheses E alg.T alg zbar J)
    (hδ : ∀ k, 0 ≤ alg.approximation_error k)
    (hinverse : ∃ r > 0, ∀ u, ‖u‖ ≤ r → (alg.T.inverse u).Nonempty)
    (hJsym : ∀ x y, ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ)
    (hstep : ∀ᶠ k in atTop, alg.z (k + 1) - alg.z k ≠ 0) :
    (∃ K, ∀ k ≥ K, 0 < ⟪strategy.y k, alg.z (k + 1) - alg.z k⟫_ℝ) ∧
    Bornology.IsBounded (Set.range fun k => ‖alg.H k‖) ∧
    (∃ B : ℕ → E →L[ℝ] E,
      Bornology.IsBounded (Set.range fun k => ‖B k‖) ∧
      (∀ k x, B k (alg.H k x) = x ∧ alg.H k (B k x) = x) ∧
      ∃ K, ∀ k ≥ K, ∀ x,
        let s := alg.z (k + 1) - alg.z k
        let y := strategy.y k
        B (k + 1) x = B k x - (⟪s, B k x⟫_ℝ / ⟪s, B k s⟫_ℝ) • B k s
          + (⟪y, x⟫_ℝ / ⟪y, s⟫_ℝ) • y) ∧
    Tendsto alg.z atTop (nhds zbar) ∧
    Tendsto (fun k => ‖alg.z (k + 1) - zbar‖ / ‖alg.z k - zbar‖) atTop (nhds 0) := by
  have hcurv := eventual_positive_curvature alg zbar J alg.w rfl alg.maximal_monotone hδ hlocal hstep
  obtain ⟨K, hK⟩ := eventually_atTop.1 (by simpa only [strategy.secant_difference] using hcurv :
    ∀ᶠ k in atTop, 0 < ⟪strategy.y k, alg.z (k + 1) - alg.z k⟫_ℝ)
  obtain ⟨lam, G, ⟨Klam, hlam, hlam_tail⟩, hLG, hGL, L5, L6, L7, h5, h6, h7, hest, hsum⟩ :=
    summable_secant_residual alg zbar J hδ hlocal
  let L := ContinuousLinearMap.id ℝ E + lam⁻¹ • J
  have hLsym (x y : E) : ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := by
    simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, inner_smul_right, hJsym]
  have hLpos (x : E) (hx : x ≠ 0) : 0 < ⟪x, L x⟫_ℝ := by
    have hlam₀ : 0 < lam := (by positivity : 0 ≤ 2 * ‖J‖).trans_lt hlam
    have hinner := (abs_le.mp (abs_real_inner_le_norm x (J x))).1
    have hj := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm J x) (norm_nonneg x)
    have hlow : -(‖J‖ * ‖x‖ ^ 2) ≤ ⟪x, J x⟫_ℝ := by nlinarith
    simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hh := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hlam₀.le)
    have hs : lam⁻¹ * ‖J‖ < 1 := by
      rw [← div_eq_inv_mul]
      exact (div_lt_one hlam₀).2 (by linarith [norm_nonneg J])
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
  obtain ⟨B, hleft, hright, hBupdate, hHbounded, hBbounded, hresidual⟩ :=
    symmetric_bfgs_stability alg strategy G K hGsym hGpos hK
      (by simpa only [strategy.secant_difference] using hsum)
  have hdm : Tendsto (fun k =>
      ‖alg.z (k + 1) - alg.z k‖⁻¹ • (ContinuousLinearMap.id ℝ E -
        (ContinuousLinearMap.id ℝ E + (alg.lam k)⁻¹ • J).comp (B k))
          (alg.z (k + 1) - alg.z k)) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero'
      (g := fun k => ‖L‖ * (‖(B k - G) (alg.z (k + 1) - alg.z k)‖ /
        ‖alg.z (k + 1) - alg.z k‖))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop Klam] with k hk
      let s := alg.z (k + 1) - alg.z k
      have he : s - L (B k s) = -L ((B k - G) s) := by
        rw [ContinuousLinearMap.sub_apply, map_sub L (B k s) (G s), hLGx]
        abel
      change ‖‖s‖⁻¹ • (s - (ContinuousLinearMap.id ℝ E + (alg.lam k)⁻¹ • J) (B k s))‖ ≤
        ‖L‖ * (‖(B k - G) s‖ / ‖s‖)
      rw [hlam_tail k hk]
      change ‖‖s‖⁻¹ • (s - L (B k s))‖ ≤ _
      rw [he, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg s))]
      calc
        _ ≤ ‖s‖⁻¹ * (‖L‖ * ‖(B k - G) s‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L _) (inv_nonneg.mpr (norm_nonneg s))
        _ = ‖L‖ * (‖(B k - G) s‖ / ‖s‖) := by rw [div_eq_mul_inv]; ring
    · simpa using hresidual.const_mul ‖L‖
  have hdiff (ε : ℝ) (hε : 0 < ε) : ∃ r > 0, ∀ u, ‖u‖ ≤ r →
      (alg.T.inverse u).Nonempty ∧ ∀ p ∈ alg.T.inverse u, ‖p - zbar - J u‖ ≤ ε * ‖u‖ := by
    obtain ⟨R, hR, hdom⟩ := hinverse
    obtain ⟨J', rfl, hderivative⟩ := hlocal.inverse_derivative
    obtain ⟨τ, hτ, hderiv⟩ := hderivative ε hε
    refine ⟨min R τ, lt_min hR hτ, fun u hu => ⟨hdom u (hu.trans (min_le_left _ _)), ?_⟩⟩
    intro p hp
    by_cases hz : u = 0
    · subst u
      rw [hlocal.inverse_zero, Set.mem_singleton_iff] at hp
      simp [hp]
    exact hderiv u p (norm_pos_iff.mpr hz) (hu.trans (min_le_right _ _)) hp
  have hD := symmetric_displacement_tendsto alg zbar hlocal.inverse_zero hlocal.linear_convergence
  exact ⟨⟨K, hK⟩, hHbounded, ⟨B, hBbounded, fun k x => ⟨hleft k x, hright k x⟩, K, hBupdate⟩,
    (vmppa_superlinear_iff alg zbar J B hleft hright hlocal.inverse_zero hdiff hD).2 hdm⟩

end BurkeVariableMetric
