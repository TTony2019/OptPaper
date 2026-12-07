import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.algo_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_5

private theorem perturbed_smooth_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : StructuredMinimizationProblem H) (y x : H) :
    P.Phi y + inner ℝ (P.gradPhi y) (x - y) ≤ P.Phi x ∧
    P.Phi x ≤ P.Phi y + inner ℝ (P.gradPhi y) (x - y) +
      P.lipschitz_constant / 2 * ‖x - y‖ ^ 2 := by
  let d := x - y
  let f : ℝ → ℝ := fun t => P.Phi (y + t • d)
  have hf (t : ℝ) : HasDerivAt f (inner ℝ (P.gradPhi (y + t • d)) d) t := by
    have hline : HasDerivAt (fun r : ℝ => y + r • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add y
    simpa [f] using
      (hasGradientAt_iff_hasFDerivAt.mp (P.gradPhi_isGradient (y + t • d))).comp_hasDerivAt t hline
  have hfzero : f 0 = P.Phi y := by simp [f]
  have hfone : f 1 = P.Phi x := by simp [f, d]
  constructor
  · have hconv : ConvexOn ℝ Set.univ f := by
      refine ⟨convex_univ, fun a _ b _ r t hr ht hrs => ?_⟩
      have hline : y + (r • a + t • b) • d =
          r • (y + a • d) + t • (y + b • d) := by
        rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
        have hy : r • y + t • y = y := by rw [← add_smul, hrs, one_smul]
        conv_lhs => rw [← hy]
        simp only [smul_eq_mul]
        abel
      simpa only [f, hline] using
        P.Phi_convex.2 (Set.mem_univ (y + a • d)) (Set.mem_univ (y + b • d)) hr ht hrs
    have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
      zero_lt_one (hf 0)
    simp [slope_def_field, hfzero, hfone] at h
    linarith
  · let B := P.lipschitz_constant * ‖d‖ ^ 2
    let a := inner ℝ (P.gradPhi y) d
    let F : ℝ → ℝ := fun t => a * t + B / 2 * t ^ 2 - f t
    have hF (t : ℝ) : HasDerivAt F
        (a + B * t - inner ℝ (P.gradPhi (y + t • d)) d) t := by
      convert (((hasDerivAt_id t).const_mul a).add
        (((hasDerivAt_id t).pow 2).const_mul (B / 2))).sub (hf t) using 1
      simp only [id_eq]
      ring
    have hmono : MonotoneOn F (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hF t).continuousAt.continuousWithinAt)
        (fun t _ => (hF t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht).1
      rw [(hF t).deriv]
      have hdist := P.gradPhi_lipschitz.dist_le_mul (y + t • d) y
      simp only [dist_eq_norm] at hdist
      change ‖P.gradPhi (y + t • d) - P.gradPhi y‖ ≤
        P.lipschitz_constant * ‖(y + t • d) - y‖ at hdist
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hdist
      have hinner := (le_abs_self (inner ℝ (P.gradPhi (y + t • d) - P.gradPhi y) d)).trans
        (by simpa only [Real.norm_eq_abs] using
          (norm_inner_le_norm (𝕜 := ℝ) (P.gradPhi (y + t • d) - P.gradPhi y) d))
      have h := hinner.trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg d))
      rw [inner_sub_left] at h
      dsimp [a, B]
      nlinarith only [h]
    have h := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) zero_le_one
    simp only [F, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_sub,
      mul_one, one_pow, hfzero, hfone] at h
    dsimp [a, B] at h
    linarith

private theorem perturbed_prox_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : StructuredMinimizationProblem H) (x w v : H) (s : ℝ) (hs : 0 < s)
    (hx : P.Psi x ≠ ⊤) (hw : P.Psi w ≠ ⊤)
    (hmin : IsMinOn (fun u : H => P.Psi u +
      ((‖u - v‖ ^ 2 / (2 * s) : ℝ) : EReal)) Set.univ x) :
    s * ((P.Psi x).toReal - (P.Psi w).toReal) ≤ inner ℝ (x - v) (w - x) := by
  let D := s * ((P.Psi x).toReal - (P.Psi w).toReal) - inner ℝ (x - v) (w - x)
  have hsmall (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      D ≤ t * (‖w - x‖ ^ 2 / 2) := by
    let u := (1 - t) • x + t • w
    have hc := P.Psi_convex x w t ht.le ht1
    change P.Psi u ≤ _ at hc
    rw [← EReal.coe_toReal hx (P.Psi_proper.1 x),
      ← EReal.coe_toReal hw (P.Psi_proper.1 w)] at hc
    change P.Psi u ≤ (((1 : ℝ) : EReal) - (t : EReal)) * ↑(P.Psi x).toReal +
      (t : EReal) * ↑(P.Psi w).toReal at hc
    rw [← EReal.coe_sub, ← EReal.coe_mul,
      ← EReal.coe_mul, ← EReal.coe_add] at hc
    have he := (hmin (Set.mem_univ u)).trans
      (add_le_add hc (le_refl (↑(‖u - v‖ ^ 2 / (2 * s) : ℝ) : EReal)))
    dsimp only at he
    rw [← EReal.coe_toReal hx (P.Psi_proper.1 x), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at he
    simp only [EReal.toReal_coe] at he
    have hvec : u - v = (x - v) + t • (w - x) := by
      dsimp [u]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hvec, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht] at he
    have he' := (le_div_iff₀ (show 0 < 2 * s by positivity)).mp
      (show (P.Psi x).toReal + ‖x - v‖ ^ 2 / (2 * s) -
          ((1 - t) * (P.Psi x).toReal + t * (P.Psi w).toReal) ≤
          (‖x - v‖ ^ 2 + 2 * (t * inner ℝ (x - v) (w - x)) +
            (t * ‖w - x‖) ^ 2) / (2 * s) by linarith only [he])
    have hcancel : ((P.Psi x).toReal + ‖x - v‖ ^ 2 / (2 * s) -
        ((1 - t) * (P.Psi x).toReal + t * (P.Psi w).toReal)) * (2 * s) =
        2 * t * (s * ((P.Psi x).toReal - (P.Psi w).toReal)) + ‖x - v‖ ^ 2 := by
      field_simp [hs.ne']
      ring
    rw [hcancel] at he'
    apply le_of_mul_le_mul_left _ ht
    dsimp [D]
    nlinarith only [he']
  have hD : D ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let K := ‖w - x‖ ^ 2 / 2
    let t := min 1 (ε / (K + 1))
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hK1 : 0 < K + 1 := by positivity
    have ht : 0 < t := lt_min zero_lt_one (div_pos hε hK1)
    have htle : t * (K + 1) ≤ ε :=
      (le_div_iff₀ hK1).mp (min_le_right _ _)
    have h := hsmall t ht (min_le_left _ _)
    change D ≤ t * K at h
    linarith
  exact sub_nonpos.mp hD

private theorem perturbed_forward_backward_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : StructuredMinimizationProblem H) (x y w g : H) (s : ℝ) (hs : 0 < s)
    (hsL : s ≤ 1 / P.lipschitz_constant) (hx : P.Psi x ≠ ⊤) (hw : P.Psi w ≠ ⊤)
    (hmin : IsMinOn (fun u : H => P.Psi u +
      ((‖u - (y - s • P.gradPhi y - s • g)‖ ^ 2 / (2 * s) : ℝ) : EReal))
      Set.univ x) :
    s * ((P.objective x).toReal - (P.objective w).toReal) ≤
      (‖y - w‖ ^ 2 - ‖x - w‖ ^ 2) / 2 - s * inner ℝ g (x - w) := by
  have hobj (a : H) (ha : P.Psi a ≠ ⊤) :
      (P.objective a).toReal = P.Phi a + (P.Psi a).toReal := by
    unfold StructuredMinimizationProblem.objective
    rw [← EReal.coe_toReal ha (P.Psi_proper.1 a), ← EReal.coe_add]
    simp only [EReal.toReal_coe]
  rw [hobj x hx, hobj w hw]
  have hprox := perturbed_prox_bound P x w (y - s • P.gradPhi y - s • g) s hs hx hw hmin
  have hxv : x - (y - s • P.gradPhi y - s • g) =
      -(y - x) + s • P.gradPhi y + s • g := by abel
  have hwx : w - x = -(x - w) := by abel
  rw [hxv, hwx, inner_neg_right, inner_add_left, inner_add_left, inner_neg_left,
    real_inner_smul_left, real_inner_smul_left] at hprox
  have hsum : y - w = (y - x) + (x - w) := by abel
  rw [hsum, norm_add_sq_real]
  have hgrad : inner ℝ (P.gradPhi y) (x - w) =
      inner ℝ (P.gradPhi y) (x - y) - inner ℝ (P.gradPhi y) (w - y) := by
    rw [← inner_sub_right]
    congr 1
    abel
  rw [hgrad] at hprox
  have hPhi := mul_le_mul_of_nonneg_left
    (sub_le_sub (perturbed_smooth_bounds P y x).2 (perturbed_smooth_bounds P y w).1) hs.le
  have hL := (le_div_iff₀ P.lipschitz_pos).mp hsL
  have hsq := mul_le_mul_of_nonneg_right hL (sq_nonneg ‖x - y‖)
  rw [norm_sub_rev x y] at hPhi hsq
  nlinarith only [hprox, hPhi, hsq]

private theorem perturbed_weighted_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (x y u z g : H) (s w d Fnext Fcurr : ℝ)
    (hw : 0 ≤ w) (hd : 0 ≤ d) (hdw : d ≤ w)
    (hu : s * (Fnext - Fcurr) ≤
      (‖y - u‖ ^ 2 - ‖x - u‖ ^ 2) / 2 - s * inner ℝ g (x - u))
    (hz : s * Fnext ≤
      (‖y - z‖ ^ 2 - ‖x - z‖ ^ 2) / 2 - s * inner ℝ g (x - z)) :
    s * w ^ 2 * Fnext + ‖w • (x - u) + d • (u - z)‖ ^ 2 / 2 ≤
      s * w * (w - d) * Fcurr + ‖w • (y - u) + d • (u - z)‖ ^ 2 / 2 -
      s * w * inner ℝ g (w • (x - u) + d • (u - z)) := by
  have hquad (a : H) : ‖w • (a - u) + d • (u - z)‖ ^ 2 =
      w * (w - d) * ‖a - u‖ ^ 2 + w * d * ‖a - z‖ ^ 2 -
        d * (w - d) * ‖u - z‖ ^ 2 := by
    have hvec : a - z = (a - u) + (u - z) := by abel
    rw [hvec, norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw, abs_of_nonneg hd,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hxz : x - z = (x - u) + (u - z) := by abel
  have hi : inner ℝ g (x - z) = inner ℝ g (x - u) + inner ℝ g (u - z) := by
    rw [hxz, inner_add_right]
  have h₁ := mul_le_mul_of_nonneg_left hu (mul_nonneg hw (sub_nonneg.mpr hdw))
  have h₂ := mul_le_mul_of_nonneg_left hz (mul_nonneg hw hd)
  rw [hi] at h₂
  simp only [hquad, inner_add_right, real_inner_smul_right]
  linarith only [h₁, h₂]

private theorem perturbed_kinetic_comparison {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v b : H) (a d e w₀ d₀ e₀ : ℝ)
    (ha : a ^ 2 + e ≤ w₀ ^ 2) (hmix : a * d + e = w₀ * d₀)
    (hanchor : d ^ 2 + e ≤ d₀ ^ 2 + e₀) :
    ‖a • v + d • b‖ ^ 2 / 2 + e * ‖v + b‖ ^ 2 / 2 ≤
      ‖w₀ • v + d₀ • b‖ ^ 2 / 2 + e₀ * ‖b‖ ^ 2 / 2 := by
  simp only [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖)
  have h₂ := mul_le_mul_of_nonneg_right hanchor (sq_nonneg ‖b‖)
  have h₃ := congrArg (fun r : ℝ => r * inner ℝ v b) hmix
  linarith only [h₁, h₂, h₃]

open scoped Topology in
private theorem perturbed_pos_near_zero {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivAt f a 0) (hzero : f 0 = 0) (ha : 0 < a) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, 0 < f t := by
  have hs := hf.tendsto_slope_zero_right
    (IsOpen.mem_nhds isOpen_Ioi ha : Set.Ioi 0 ∈ 𝓝 a)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have ht' : 0 < t⁻¹ * f t := by simpa [hzero, smul_eq_mul] using hsub ht
  exact pos_of_mul_pos_right ht' (inv_nonneg.mpr ht.1.le)

private theorem perturbed_shifted_rpow_deriv (x r : ℝ) (hx : 1 - x ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ r) (-(r * (1 - x) ^ (r - 1))) x := by
  simpa using (Real.hasDerivAt_rpow_const (Or.inl hx)).comp x
    ((hasDerivAt_id x).const_sub 1)

private theorem perturbed_anchor_antitone (alpha r : ℝ) (hr : r < 1) (hra : r < alpha) :
    ∃ R : ℝ, 1 ≤ R ∧ AntitoneOn
      (fun x : ℝ => (x - 1) ^ r - x ^ r + alpha * x ^ (r - 1)) (Set.Ioi R) := by
  let F : ℝ → ℝ := fun t => -(r * ((1 - t) ^ (r - 1) - 1) + alpha * (r - 1) * t)
  have hF : HasDerivAt F ((1 - r) * (alpha - r)) 0 := by
    have hpow := perturbed_shifted_rpow_deriv 0 (r - 1) (by norm_num)
    convert ((((hpow.sub_const 1).const_mul r).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (alpha * (r - 1)))).neg) using 1
    simp only [sub_zero, Real.one_rpow, mul_one]
    ring
  obtain ⟨δ, hδ, hsign⟩ := perturbed_pos_near_zero hF (by simp [F])
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hra))
  let R : ℝ := max 1 δ⁻¹
  have hR : 1 ≤ R := le_max_left _ _
  let A : ℝ → ℝ := fun x => (x - 1) ^ r - x ^ r + alpha * x ^ (r - 1)
  have hA (x : ℝ) (hx : 1 < x) : HasDerivAt A
      (r * (x - 1) ^ (r - 1) - r * x ^ (r - 1) + alpha * ((r - 1) * x ^ (r - 1 - 1))) x := by
    have h₁ := (Real.hasDerivAt_rpow_const (p := r) (Or.inl (sub_ne_zero.mpr hx.ne'))).comp x
      ((hasDerivAt_id x).sub_const 1)
    have hx0 : x ≠ 0 := by linarith
    have h₂ := Real.hasDerivAt_rpow_const (p := r) (Or.inl hx0)
    have h₃ := Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl hx0)
    simpa [A] using ((h₁.sub h₂).add (h₃.const_mul alpha))
  refine ⟨R, hR, antitoneOn_of_deriv_nonpos (convex_Ioi R)
    (fun x hx => (hA x (hR.trans_lt hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hA x (hR.trans_lt (interior_subset hx))).differentiableAt.differentiableWithinAt)
    ?_⟩
  intro x hx
  have hxR : R < x := interior_subset hx
  have hx' : 1 < x := hR.trans_lt hxR
  have hx0 : 0 < x := by linarith
  rw [(hA x hx').deriv]
  have hsign' := hsign x⁻¹ ⟨inv_pos.mpr hx0,
    (inv_lt_comm₀ hx0 hδ).mpr ((le_max_right 1 δ⁻¹).trans_lt hxR)⟩
  have hxmul : x - 1 = x * (1 - x⁻¹) := by field_simp
  have ht : 0 ≤ 1 - x⁻¹ := by
    apply sub_nonneg.mpr
    exact (inv_le_one₀ hx0).mpr hx'.le
  have hpow : x ^ (r - 1 - 1) = x ^ (r - 1) * x⁻¹ := by
    rw [Real.rpow_sub hx0, Real.rpow_one, div_eq_mul_inv]
  have hderiv : r * (x - 1) ^ (r - 1) - r * x ^ (r - 1) +
      alpha * ((r - 1) * x ^ (r - 1 - 1)) = -(x ^ (r - 1) * F x⁻¹) := by
    rw [hpow, hxmul, Real.mul_rpow hx0.le ht]
    dsimp [F]
    ring
  rw [hderiv]
  exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg hx0.le _) hsign'.le)

/-- A summable recurrence bounds the scaled objective gap. -/
private theorem value_rate_of_perturbed_energy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : StructuredMinimizationProblem H) (thetaMin alpha p s : ℝ)
    (hyp : IFBHypothesis H P alpha s)
    (g : ℕ → H) (it : PerturbedIFB H P alpha s hyp.step_pos g)
    (hp0 : 0 ≤ p)
    (hg : Summable (fun k : ℕ => (k : ℝ) ^ p * ‖g k‖))
    (hpert_energy : let q := p / 2; ∃ (E : ℕ → ℝ) (A B : ℝ) (K : ℕ),
        1 ≤ K ∧ 0 ≤ A ∧ 0 < B ∧
        (∀ k : ℕ, K ≤ k → B * (k : ℝ) ^ (2 * q) *
          ((P.objective (it.x k)).toReal - thetaMin) ≤ E k) ∧
        (∀ k, K ≤ k → 0 ≤ E k) ∧
      (∀ k, K ≤ k → E (k + 1) ≤ E k + A * (k : ℝ) ^ q * ‖g k‖ * √(E (k + 1)))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N,
      (P.objective (it.x k)).toReal - thetaMin ≤ C * (k : ℝ)⁻¹ ^ p := by
  let q : ℝ := p / 2
  have hq0 : 0 ≤ q := by
    dsimp [q]
    linarith
  have hq_le : q ≤ p := by
    dsimp [q]
    linarith
  have htwoq : 2 * q = p := by
    dsimp [q]
    ring
  have hq_sum : Summable (fun k : ℕ => (k : ℝ) ^ q * ‖g k‖) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hg
    · intro k
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (norm_nonneg _)
    · intro k
      by_cases hk : k = 0
      · subst k
        by_cases hpz : p = 0
        · have hqzero : q = 0 := by
            dsimp [q]
            rw [hpz]
            norm_num
          rw [hpz, hqzero]
        · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
          have hq_pos : 0 < q := by dsimp [q]; linarith
          norm_num [Real.zero_rpow hp_pos.ne', Real.zero_rpow hq_pos.ne']
      · have hk1 : 1 ≤ (k : ℝ) := by
          exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hk))
        have hrpow : (k : ℝ) ^ q ≤ (k : ℝ) ^ p :=
          Real.rpow_le_rpow_of_exponent_le hk1 hq_le
        exact mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)
  obtain ⟨E, A, D, K, hK, hA0, hD0, hlower, hEnonneg, hstep⟩ := hpert_energy
  let f : ℕ → ℝ := fun k => (k : ℝ) ^ q * ‖g k‖
  have hf0 : ∀ k, 0 ≤ f k := fun k =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (norm_nonneg _)
  have hrootStep (k : ℕ) (hk : K ≤ k) :
      √(E (k + 1)) ≤ √(E k) + A * f k := by
    let a := √(E (k + 1))
    let b := √(E k)
    let c := A * f k
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hc : 0 ≤ c := mul_nonneg hA0 (hf0 k)
    have ha2 : a ^ 2 = E (k + 1) := Real.sq_sqrt (hEnonneg _ (by omega))
    have hb2 : b ^ 2 = E k := Real.sq_sqrt (hEnonneg k hk)
    have hle : a ^ 2 ≤ b ^ 2 + c * a := by
      rw [ha2, hb2]
      simpa [a, c, f, mul_assoc] using hstep k hk
    change a ≤ b + c
    by_contra! h
    have hpos := mul_pos (show 0 < a - b - c by linarith) (by linarith : 0 < a)
    have hnonneg := mul_nonneg hb (show 0 ≤ a - b by linarith)
    nlinarith
  have hE_fin : ∀ k, K ≤ k → √(E k) ≤ √(E K) + A * ∑ i ∈ Finset.range k, f i := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        exact le_add_of_nonneg_right (mul_nonneg hA0 (Finset.sum_nonneg fun i _ => hf0 i))
    | succ k hk ih =>
        rw [Finset.sum_range_succ, mul_add]
        linarith [hrootStep k hk]
  let B : ℝ := √(E K) + A * ∑' i, f i
  have hE : ∀ k, K ≤ k → E k ≤ B ^ 2 := by
    intro k hk
    have hsum := hq_sum.sum_le_tsum (Finset.range k) (fun i _ => hf0 i)
    have hroot : √(E k) ≤ B := by
      dsimp [B]
      linarith [hE_fin k hk, mul_le_mul_of_nonneg_left hsum hA0]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rwa [Real.sq_sqrt (hEnonneg k hk)] at hsq
  let M : ℝ := B ^ 2
  have hCpos : 0 < max 1 (M / D) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨max 1 (M / D), hCpos, K, ?_⟩
  intro k hk
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hK.trans hk))
  have hk_pow_pos : 0 < (k : ℝ) ^ (2 * q) := Real.rpow_pos_of_pos hk_pos _
  have hDpos : 0 < D * (k : ℝ) ^ (2 * q) := mul_pos hD0 hk_pow_pos
  have hbound : D * (k : ℝ) ^ (2 * q) *
      ((P.objective (it.x k)).toReal - thetaMin) ≤ M :=
    (hlower k hk).trans (hE k hk)
  have hgap : (P.objective (it.x k)).toReal - thetaMin ≤
      M / (D * (k : ℝ) ^ (2 * q)) := by
    apply (le_div_iff₀ hDpos).mpr
    nlinarith [hbound]
  have hrewrite : M / (D * (k : ℝ) ^ (2 * q)) =
      (M / D) * ((k : ℝ)⁻¹) ^ p := by
    rw [htwoq, Real.inv_rpow hk_pos.le]
    field_simp [hD0.ne', (Real.rpow_pos_of_pos hk_pos p).ne']
  calc
    (P.objective (it.x k)).toReal - thetaMin ≤ M / (D * (k : ℝ) ^ (2 * q)) := hgap
    _ = (M / D) * ((k : ℝ)⁻¹) ^ p := hrewrite
    _ ≤ max 1 (M / D) * ((k : ℝ)⁻¹) ^ p :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (inv_nonneg.mpr hk_pos.le) _)

/-- Theorem 5.2 for nonnegative exponents. -/
theorem perturbed_ifb_value_rate (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : StructuredMinimizationProblem H) (alpha p s : ℝ)
    (hyp : IFBHypothesis H P alpha s)
    (g : ℕ → H) (it : PerturbedIFB H P alpha s hyp.step_pos g)
    (ha3 : alpha < 3) (hp0 : 0 ≤ p) (hp : p < 2 * alpha / 3)
    (hg : Summable (fun k : ℕ => (k : ℝ) ^ p * ‖g k‖)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N,
      P.objective (it.x k) ≤ hyp.objective_inf + ((C * ((k : ℝ)⁻¹) ^ p : ℝ) : EReal) := by
  obtain ⟨u, hu⟩ := P.Psi_proper.2
  have huTop := ((ERealFunction.mem_dom_iff P.Psi u).mp hu).ne
  have hobjBot (y : H) : P.objective y ≠ ⊥ := by
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, P.Psi_proper.1 y⟩
  have hminTop : hyp.objective_inf ≠ ⊤ := by
    apply ne_of_lt (lt_of_le_of_lt (hyp.objective_inf_le u) _)
    exact lt_top_iff_ne_top.mpr (EReal.add_ne_top (EReal.coe_ne_top _) huTop)
  obtain ⟨z, hz⟩ := hyp.minimizers_nonempty
  have hminBot : hyp.objective_inf ≠ ⊥ := by
    rw [← (hyp.minimizer_spec z).mp hz]
    exact hobjBot z
  have hiterTop (k : ℕ) (hk : 2 ≤ k) : P.objective (it.x k) ≠ ⊤ := by
    let j : ℕ+ := ⟨k - 1, by omega⟩
    have hj : (j : ℕ) + 1 = k := by dsimp [j]; omega
    have h := it.update j (Set.mem_univ u)
    rw [hj] at h
    apply EReal.add_ne_top (EReal.coe_ne_top _)
    intro ht
    let v := it.y j - s • P.gradPhi (it.y j) - s • g j
    change P.Psi (it.x k) + ((‖it.x k - v‖ ^ 2 / (2 * s) : ℝ) : EReal) ≤
      P.Psi u + ((‖u - v‖ ^ 2 / (2 * s) : ℝ) : EReal) at h
    rw [ht, EReal.top_add_coe] at h
    exact (EReal.add_ne_top huTop (EReal.coe_ne_top _)) (top_unique h)
  let m := hyp.objective_inf.toReal
  let q := p / 2
  have henergy : ∃ (E : ℕ → ℝ) (A B : ℝ) (K : ℕ), 1 ≤ K ∧ 0 ≤ A ∧ 0 < B ∧
      (∀ k : ℕ, K ≤ k → B * (k : ℝ) ^ (2 * q) *
        ((P.objective (it.x k)).toReal - m) ≤ E k) ∧
      (∀ k, K ≤ k → 0 ≤ E k) ∧
      (∀ k, K ≤ k → E (k + 1) ≤ E k + A * (k : ℝ) ^ q * ‖g k‖ * √(E (k + 1))) := by
    let c := (2 * q + (alpha - q)) / 2
    let W (k : ℕ) : ℝ := (k : ℝ) ^ q
    let D (k : ℕ) : ℝ := c * W k / (k : ℝ)
    let beta (k : ℕ) : ℝ := 1 - alpha / (k : ℝ)
    let a (k : ℕ) : ℝ := W k * beta k + D k
    -- This choice matches the mixed inner-product coefficient at consecutive steps.
    let e (k : ℕ) : ℝ := W (k - 1) * D (k - 1) - a k * D k
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hc : 0 ≤ c := by dsimp [c, q]; linarith
    have hW (k : ℕ) : 0 ≤ W k := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hD (k : ℕ) : 0 ≤ D k := div_nonneg (mul_nonneg hc (hW k)) (Nat.cast_nonneg _)
    have hcoeff : ∃ K : ℕ, 2 ≤ K ∧
        ∀ k ≥ K, D k ≤ W k ∧ 0 ≤ e k ∧
          W k * (W k - D k) ≤ W (k - 1) ^ 2 ∧
          a k ^ 2 + e k ≤ W (k - 1) ^ 2 ∧
          D (k + 1) ^ 2 + e (k + 1) ≤ D k ^ 2 + e k := by
      let r := 2 * q - 1
      let b := alpha - c
      have hc' : 2 * q < c := by dsimp [c, q]; linarith
      have hb : q < b := by dsimp [b, c, q]; linarith
      have hq1 : q < 1 := by dsimp [q]; linarith
      have hrb : r < b := by dsimp [r]; linarith
      have hr : r < 1 := by dsimp [r]; linarith
      obtain ⟨R, hR, hanti⟩ := perturbed_anchor_antitone alpha r hr (by dsimp [b] at hrb; linarith)
      -- Divide the three comparisons by W k squared and write them in t = 1/k.
      let G : ℝ → ℝ := fun t => (1 - t) ^ (2 * q) - (1 - c * t)
      let J : ℝ → ℝ := fun t => (1 - t) ^ r - (1 - b * t)
      let M : ℝ → ℝ := fun t => (1 - t) ^ (2 * q) - ((1 - b * t) ^ 2 + c * t * J t)
      have hG : HasDerivAt G (c - 2 * q) 0 := by
        convert (perturbed_shifted_rpow_deriv 0 (2 * q) (by norm_num)).sub
          (((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub 1) using 1
        simp
        ring
      have hJ : HasDerivAt J (b - r) 0 := by
        convert (perturbed_shifted_rpow_deriv 0 r (by norm_num)).sub
          (((hasDerivAt_id (0 : ℝ)).const_mul b).const_sub 1) using 1
        simp
        ring
      have hJ0 : J 0 = 0 := by simp [J]
      have hM : HasDerivAt M (2 * b - 2 * q) 0 := by
        convert (perturbed_shifted_rpow_deriv 0 (2 * q) (by norm_num)).sub
          (((((hasDerivAt_id (0 : ℝ)).const_mul b).const_sub 1).pow 2).add
            (((hasDerivAt_id (0 : ℝ)).const_mul c).mul hJ)) using 1
        simp [hJ0]
        ring
      obtain ⟨δG, hδG, hGpos⟩ := perturbed_pos_near_zero hG (by simp [G]) (sub_pos.mpr hc')
      obtain ⟨δJ, hδJ, hJpos⟩ := perturbed_pos_near_zero hJ hJ0 (sub_pos.mpr hrb)
      obtain ⟨δM, hδM, hMpos⟩ := perturbed_pos_near_zero hM (by simp [M]) (by linarith)
      let δ := min δG (min δJ δM)
      have hδ : 0 < δ := lt_min hδG (lt_min hδJ hδM)
      obtain ⟨K, hK⟩ := exists_nat_gt (max R (max c δ⁻¹))
      have hRK : R < (K : ℝ) := (le_max_left _ _).trans_lt hK
      have hK2 : 2 ≤ K := by
        have : (1 : ℝ) < K := hR.trans_lt hRK
        exact_mod_cast this
      refine ⟨K, hK2, fun k hk => ?_⟩
      have hkk : (K : ℝ) ≤ k := by exact_mod_cast hk
      have hkR := hRK.trans_le hkk
      have hk1 : (1 : ℝ) < k := hR.trans_lt hkR
      have hk0 : 0 < (k : ℝ) := by linarith
      have hprev : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      let t : ℝ := (k : ℝ)⁻¹
      have ht0 : 0 < t := inv_pos.mpr hk0
      have htδ : t < δ := (inv_lt_comm₀ hk0 hδ).mpr
        ((le_max_right c δ⁻¹).trans_lt ((le_max_right R _).trans_lt (hK.trans_le hkk)))
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((inv_le_one₀ hk0).mpr hk1.le)
      have hc_k : c ≤ k := (le_max_left c δ⁻¹).trans
        ((le_max_right R _).trans (hK.le.trans hkk))
      have hD' : D k = W k * (c * t) := by dsimp [D, t]; rw [div_eq_mul_inv]; ring
      have ha' : a k = W k * (1 - b * t) := by
        rw [show a k = W k * beta k + D k from rfl, hD']
        dsimp [beta, b, t]
        rw [div_eq_mul_inv]
        ring
      have hWsquare (x : ℝ) (hx : 0 ≤ x) : (x ^ q) ^ 2 = x ^ (2 * q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
        congr 1
        push_cast
        ring
      have hshift : (k : ℝ) - 1 = (k : ℝ) * (1 - t) := by
        dsimp [t]
        field_simp [hk0.ne']
      have hratio : W (k - 1) ^ 2 = W k ^ 2 * (1 - t) ^ (2 * q) := by
        dsimp [W]
        rw [hWsquare _ (Nat.cast_nonneg _), hWsquare _ hk0.le,
          hprev, hshift, Real.mul_rpow hk0.le ht1]
      have hWD (n : ℕ) (hn : 0 < (n : ℝ)) : W n * D n = c * (n : ℝ) ^ r := by
        dsimp [D, W]
        rw [show (n : ℝ) ^ q * (c * (n : ℝ) ^ q / (n : ℝ)) =
          c * ((n : ℝ) ^ q) ^ 2 / (n : ℝ) by ring, hWsquare _ hn.le]
        rw [show (n : ℝ) ^ r = (n : ℝ) ^ (2 * q) / (n : ℝ) by
          dsimp [r]; rw [Real.rpow_sub hn, Real.rpow_one]]
        ring
      have htPow : (k : ℝ) ^ r = W k ^ 2 * t := by
        dsimp [r, W, t]
        rw [hWsquare _ hk0.le, Real.rpow_sub hk0, Real.rpow_one, div_eq_mul_inv]
      have he' : e k = W k ^ 2 * (c * t * J t) := by
        rw [show e k = W (k - 1) * D (k - 1) - a k * D k from rfl,
          hWD _ (by rw [hprev]; linarith), hprev, hshift, Real.mul_rpow hk0.le ht1,
          htPow, ha', hD']
        dsimp [J]
        ring
      have hG' := hGpos t ⟨ht0, htδ.trans_le (min_le_left _ _)⟩
      have hJ' := hJpos t ⟨ht0, htδ.trans_le
        ((min_le_right δG _).trans (min_le_left δJ δM))⟩
      have hM' := hMpos t ⟨ht0, htδ.trans_le
        ((min_le_right δG _).trans (min_le_right δJ δM))⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hD']
        have hct : c * t ≤ 1 := by
          dsimp [t]
          rw [← div_eq_mul_inv]
          exact (div_le_one hk0).mpr hc_k
        simpa using mul_le_mul_of_nonneg_left hct (hW k)
      · rw [he']
        exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hc ht0.le) hJ'.le)
      · rw [hD', hratio]
        have h := mul_nonneg (sq_nonneg (W k)) hG'.le
        dsimp [G] at h
        linarith only [h]
      · rw [ha', he', hratio]
        have h := mul_nonneg (sq_nonneg (W k)) hM'.le
        dsimp [M] at h
        linarith only [h]
      · have hanchor (n : ℕ) (hn : 1 < (n : ℝ)) :
            D n ^ 2 + e n =
              c * (((n : ℝ) - 1) ^ r - (n : ℝ) ^ r + alpha * (n : ℝ) ^ (r - 1)) := by
          have hn0 : 0 < (n : ℝ) := by linarith
          have hn1 : 1 ≤ n := by exact_mod_cast hn.le
          have hnprev : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub hn1, Nat.cast_one]
          calc
            _ = W (n - 1) * D (n - 1) - beta n * (W n * D n) := by
              dsimp only [a, e]
              ring
            _ = _ := by
              rw [hWD _ (by rw [hnprev]; linarith), hWD _ hn0, hnprev]
              dsimp [beta]
              rw [Real.rpow_sub hn0 r 1, Real.rpow_one]
              ring
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hanchor k hk1, hanchor (k + 1) (by rw [hcast]; linarith), hcast]
        exact mul_le_mul_of_nonneg_left
          (hanti hkR (show R < (k : ℝ) + 1 by linarith) (by linarith)) hc
    obtain ⟨K, hK, hcoeff⟩ := hcoeff
    let F (k : ℕ) : ℝ := (P.objective (it.x k)).toReal - m
    let V (k : ℕ) : H := W (k - 1) • (it.x k - it.x (k - 1)) +
      D (k - 1) • (it.x (k - 1) - z)
    let E (k : ℕ) : ℝ := s * W (k - 1) ^ 2 * F k + ‖V k‖ ^ 2 / 2 +
      e (k - 1) * ‖it.x (k - 1) - z‖ ^ 2 / 2
    have hF (k : ℕ) (hk : 2 ≤ k) : 0 ≤ F k := by
      have h := hyp.objective_inf_le (it.x k)
      rw [← EReal.coe_toReal hminTop hminBot,
        ← EReal.coe_toReal (hiterTop k hk) (hobjBot (it.x k)), EReal.coe_le_coe_iff] at h
      exact sub_nonneg.mpr h
    have hE (k : ℕ) (hk : K + 1 ≤ k) :
        s * W (k - 1) ^ 2 * F k + ‖V k‖ ^ 2 / 2 ≤ E k := by
      exact le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (hcoeff (k - 1) (by omega)).2.1 (sq_nonneg _)) (by norm_num))
    have hEnonneg (k : ℕ) (hk : K + 1 ≤ k) : 0 ≤ E k :=
      (add_nonneg (mul_nonneg (mul_nonneg hyp.step_pos.le (sq_nonneg _)) (hF k (by omega)))
        (div_nonneg (sq_nonneg _) (by norm_num))).trans (hE k hk)
    refine ⟨E, 2 * s, s / (2 ^ q) ^ 2, K + 1, by omega, mul_nonneg (by norm_num) hyp.step_pos.le,
      div_pos hyp.step_pos (by positivity), ?_, hEnonneg, ?_⟩
    · intro k hk
      change (s / (2 ^ q) ^ 2) * (k : ℝ) ^ (2 * q) * F k ≤ E k
      have hk_le : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]
        push_cast
        have : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        linarith
      have hpw := Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le hq0
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hpw
      change W k ≤ 2 ^ q * W (k - 1) at hpw
      have hsq := pow_le_pow_left₀ (hW k) hpw 2
      rw [mul_pow] at hsq
      have hwp : (k : ℝ) ^ (2 * q) = W k ^ 2 := by
        dsimp [W]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
        congr 1
        ring
      have hscale : s / (2 ^ q) ^ 2 * W k ^ 2 ≤ s * W (k - 1) ^ 2 := by
        have hpos : 0 < (2 ^ q : ℝ) ^ 2 := by positivity
        simpa only [div_mul_eq_mul_div, mul_comm s] using
          (div_le_iff₀ hpos).mpr (show W k ^ 2 * s ≤ s * W (k - 1) ^ 2 * (2 ^ q) ^ 2 by
            linarith only [mul_le_mul_of_nonneg_right hsq hyp.step_pos.le])
      rw [hwp]
      exact (mul_le_mul_of_nonneg_right hscale (hF k (by omega))).trans
        ((le_add_of_nonneg_right (div_nonneg (sq_nonneg ‖V k‖) (by norm_num))).trans (hE k hk))
    · intro k hk
      let j : ℕ+ := ⟨k, by omega⟩
      have hpsi (u : H) (hu : P.objective u ≠ ⊤) : P.Psi u ≠ ⊤ := by
        intro ht
        apply hu
        simp [StructuredMinimizationProblem.objective, ht]
      have hpsi_k := hpsi (it.x k) (hiterTop k (by omega))
      have hpsi_next := hpsi (it.x (k + 1)) (hiterTop (k + 1) (by omega))
      have hzobj := (hyp.minimizer_spec z).mp hz
      have hpsi_z := hpsi z (by rwa [hzobj])
      have hu := perturbed_forward_backward_descent P (it.x (k + 1)) (it.y j) (it.x k)
        (g k) s hyp.step_pos hyp.step_le hpsi_next hpsi_k (it.update j)
      have hz' := perturbed_forward_backward_descent P (it.x (k + 1)) (it.y j) z
        (g k) s hyp.step_pos hyp.step_le hpsi_next hpsi_z (it.update j)
      rw [hzobj] at hz'
      have hu' : s * (F (k + 1) - F k) ≤
          (‖it.y j - it.x k‖ ^ 2 - ‖it.x (k + 1) - it.x k‖ ^ 2) / 2 -
            s * inner ℝ (g k) (it.x (k + 1) - it.x k) := by
        dsimp [F]
        linarith only [hu]
      obtain ⟨hDW, he, hpot, hvel, hanchor⟩ := hcoeff k (by omega)
      have hdes := perturbed_weighted_descent (it.x (k + 1)) (it.y j) (it.x k) z
        (g k) s (W k) (D k) (F (k + 1)) (F k) (hW k) (hD k) hDW hu' hz'
      have hv : V (k + 1) = W k • (it.x (k + 1) - it.x k) +
          D k • (it.x k - z) := by simp [V]
      let v := it.x k - it.x (k - 1)
      let b := it.x (k - 1) - z
      have hub : it.x k - z = v + b := by dsimp [v, b]; abel
      have hy : it.y j - it.x k = beta k • v := by
        rw [it.extrapolation j]
        change it.x k + beta k • v - it.x k = _
        abel
      have hvec : W k • (it.y j - it.x k) + D k • (it.x k - z) =
          a k • v + D k • b := by
        rw [hy, hub, smul_add, smul_smul, ← add_assoc, ← add_smul]
      rw [← hv, hvec] at hdes
      have hkin := perturbed_kinetic_comparison v b (a k) (D k) (e k) (W (k - 1))
        (D (k - 1)) (e (k - 1)) hvel (by dsimp only [e]; ring)
        (by simpa [show k - 1 + 1 = k by omega] using (hcoeff (k - 1) (by omega)).2.2.2.2)
      have hpot' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpot hyp.step_pos.le) (hF k (by omega))
      have hstep : E (k + 1) ≤ E k - s * W k * inner ℝ (g k) (V (k + 1)) := by
        unfold E
        simp only [Nat.add_sub_cancel]
        change _ ≤ s * W (k - 1) ^ 2 * F k + ‖W (k - 1) • v + D (k - 1) • b‖ ^ 2 / 2 +
          e (k - 1) * ‖b‖ ^ 2 / 2 - _
        rw [hub]
        linarith only [hdes, hkin, hpot']
      have hnorm : ‖V (k + 1)‖ ≤ 2 * √(E (k + 1)) := by
        have hsq := Real.sq_sqrt (hEnonneg (k + 1) (by omega))
        have hf := mul_nonneg (mul_nonneg hyp.step_pos.le (sq_nonneg (W ((k + 1) - 1))))
          (hF (k + 1) (by omega))
        have he' := hE (k + 1) (by omega)
        have hl : ‖V (k + 1)‖ ^ 2 ≤ (2 * √(E (k + 1))) ^ 2 := by
          nlinarith only [hsq, hf, he', hEnonneg (k + 1) (by omega)]
        exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) hl
      have hinner : |inner ℝ (g k) (V (k + 1))| ≤ ‖g k‖ * ‖V (k + 1)‖ := by
        simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (g k) (V (k + 1)))
      have hi : -inner ℝ (g k) (V (k + 1)) ≤ ‖g k‖ * (2 * √(E (k + 1))) :=
        (neg_le_abs _).trans (hinner.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)))
      have hi' := mul_le_mul_of_nonneg_left hi (mul_nonneg hyp.step_pos.le (hW k))
      change E (k + 1) ≤ E k + 2 * s * W k * ‖g k‖ * √(E (k + 1))
      linarith only [hstep, hi']
  obtain ⟨C, hC, N, hrate⟩ :=
    value_rate_of_perturbed_energy H P m alpha p s hyp g it hp0 hg henergy
  refine ⟨C, hC, max N 2, fun k hk => ?_⟩
  have hfin := hiterTop k ((le_max_right N 2).trans hk)
  rw [← EReal.coe_toReal hfin (hobjBot (it.x k)),
    ← EReal.coe_toReal hminTop hminBot, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have h := hrate k ((le_max_left N 2).trans hk)
  dsimp [m] at h
  linarith
