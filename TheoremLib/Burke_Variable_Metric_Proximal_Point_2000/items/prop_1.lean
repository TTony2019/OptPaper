import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_4
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_5
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_6
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_prop_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_prop_3
namespace BurkeVariableMetric

open scoped InnerProductSpace

private theorem prop_two_model_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (data : ChenFukushimaObjects E) (k j : ℕ)
    (hj : 0 < j) (x : E) : data.bundleModel k j x ≤ data.f x := by
  rw [data.bundle_model_eq k j hj x]
  exact Finset.sup'_le _ _ (fun i _ => (data.bundle_subgradient k i).2 x)

private theorem prop_two_model_toReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (data : ChenFukushimaObjects E) (k j : ℕ)
    (hj : 0 < j) (x : E) (hx : x ∈ ERealFunction.dom data.f) :
    ((data.bundleModel k j x).toReal : EReal) = data.bundleModel k j x := by
  apply EReal.coe_toReal
  · exact ne_of_lt ((prop_two_model_le data k j hj x).trans_lt hx)
  · let cut := fun i => data.f (data.innerMinimizer k i) +
      (↑⟪data.subgradient k i, x - data.innerMinimizer k i⟫_ℝ : EReal)
    have hcut : cut 0 ≤ data.bundleModel k j x := by
      rw [data.bundle_model_eq k j hj x]
      exact Finset.le_sup' cut (Finset.mem_range.mpr hj)
    have hfinite := EReal.coe_toReal (ne_of_lt (data.bundle_subgradient k 0).1)
      (data.proper.1 (data.innerMinimizer k 0))
    apply ne_of_gt (lt_of_lt_of_le ?_ hcut)
    dsimp [cut]
    rw [← hfinite, ← EReal.coe_add]
    exact EReal.bot_lt_coe _

/-- One positive inner index satisfies both stopping tests. Shrinking the
tolerance in the second test makes the first test hold at the same index. -/
theorem bundle_stopping_tests_terminate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (k : ℕ) (sigma delta : ℝ)
    (hfinite : ∀ x, x ∈ ERealFunction.dom data.f)
    (hconvex : ConvexOn ℝ Set.univ (fun x => (data.f x).toReal))
    (hsigma : 0 < sigma) (hsigma_one : sigma < 1) (hdelta : 0 < delta)
    (hnot : data.D (data.outerPoint k) ≠ 0) :
    ∃ j > 0, data.f (data.innerMinimizer k j) ≤ data.f (data.outerPoint k) -
        sigma * (data.f (data.outerPoint k) -
          data.bundleModel k j (data.innerMinimizer k j)) ∧
      data.f (data.innerMinimizer k j) ≤ data.bundleModel k j (data.innerMinimizer k j) +
        (delta ^ 2 / (2 * data.lam)) * ‖data.innerMinimizer k j - data.outerPoint k‖ ^ 2 := by
  let tolerance := min delta (1 - sigma)
  have ht : 0 < tolerance := lt_min hdelta (sub_pos.mpr hsigma_one)
  have htd : tolerance ≤ delta := min_le_left _ _
  have hts : tolerance ≤ 1 - sigma := min_le_right _ _
  have htSq : tolerance ^ 2 ≤ 1 - sigma := by
    have htle : tolerance ≤ 1 := by linarith
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr htle)]
  obtain ⟨j, hj, _, htest⟩ := bundle_descent_and_second_test data k tolerance hfinite hconvex ht hnot
  let z := data.outerPoint k
  let u := data.innerMinimizer k j
  let fz := (data.f z).toReal
  let fu := (data.f u).toReal
  let bz := (data.bundleModel k j z).toReal
  let bu := (data.bundleModel k j u).toReal
  let q := ‖u - z‖ ^ 2
  have hden : 0 < 2 * data.lam := mul_pos (by norm_num) data.lambda_pos
  have hcast (t : ℝ) :
      ((t ^ 2 / (2 * data.lam) * q : ℝ) : EReal) =
        (t : EReal) ^ 2 / (2 * (data.lam : EReal)) * (q : EReal) := by
    rw [EReal.coe_mul, EReal.coe_div, EReal.coe_mul, EReal.coe_pow]
    have htwo : ((2 : ℝ) : EReal) = 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
      exact one_add_one_eq_two
    rw [htwo]
  have hfz : (fz : EReal) = data.f z :=
    EReal.coe_toReal (ne_of_lt (hfinite z)) (data.proper.1 z)
  have hfu : (fu : EReal) = data.f u :=
    EReal.coe_toReal (ne_of_lt (hfinite u)) (data.proper.1 u)
  have hbz : (bz : EReal) = data.bundleModel k j z :=
    prop_two_model_toReal data k j hj z (hfinite z)
  have hbu : (bu : EReal) = data.bundleModel k j u :=
    prop_two_model_toReal data k j hj u (hfinite u)
  have hmodel : bz ≤ fz := by
    exact_mod_cast (show (bz : EReal) ≤ (fz : EReal) by
      rw [hbz, hfz]
      exact prop_two_model_le data k j hj z)
  have hmin : data.lam * bu + (1 / 2 : ℝ) * q ≤ data.lam * bz := by
    have h := data.inner_minimizes_bundle k j hj z
    change (data.lam : EReal) * data.bundleModel k j u + (1 / 2 : ℝ) * q ≤
      (data.lam : EReal) * data.bundleModel k j z + (1 / 2 : ℝ) * ‖z - z‖ ^ 2 at h
    rw [← hbz, ← hbu, sub_self, norm_zero] at h
    exact_mod_cast (by simpa using h :
      (data.lam : EReal) * (bu : EReal) + (1 / 2 : ℝ) * q ≤
        (data.lam : EReal) * (bz : EReal))
  have hgap : q / (2 * data.lam) ≤ fz - bu := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hmodel data.lambda_pos.le]
  have hsec : fu ≤ bu + (tolerance ^ 2 / (2 * data.lam)) * q := by
    change data.f u ≤ data.bundleModel k j u +
      (tolerance ^ 2 / (2 * data.lam)) * q at htest
    rw [← hfu, ← hbu, ← hcast] at htest
    exact_mod_cast htest
  refine ⟨j, hj, ?_, ?_⟩
  · change data.f u ≤ data.f z - sigma * (data.f z - data.bundleModel k j u)
    rw [← hfu, ← hfz, ← hbu]
    have hscale : tolerance ^ 2 * (q / (2 * data.lam)) ≤ (1 - sigma) * (fz - bu) :=
      (mul_le_mul_of_nonneg_right htSq (div_nonneg (sq_nonneg _) hden.le)).trans
        (mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr hsigma_one.le))
    have heq : tolerance ^ 2 / (2 * data.lam) * q =
        tolerance ^ 2 * (q / (2 * data.lam)) := by ring
    rw [heq] at hsec
    exact_mod_cast (show fu ≤ fz - sigma * (fz - bu) by nlinarith)
  · change data.f u ≤ data.bundleModel k j u + (delta ^ 2 / (2 * data.lam)) * q
    rw [← hfu, ← hbu, ← hcast]
    have hsq : tolerance ^ 2 ≤ delta ^ 2 :=
      (sq_le_sq₀ ht.le hdelta.le).mpr htd
    exact_mod_cast (hsec.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq hden.le)
        (sq_nonneg ‖u - z‖)) bu))

private theorem prop_two_proximal_growth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (data : ChenFukushimaObjects E)
    (hconvex : ConvexOn ℝ (ERealFunction.dom data.f) (fun x => (data.f x).toReal))
    (z u : E) (hu : u ∈ ERealFunction.dom data.f) :
    data.moreauValue z ≠ ⊤ ∧
      data.moreauValue z + (1 / 2 : ℝ) * ‖u - data.p z‖ ^ 2 ≤
        data.lam * data.f u + (1 / 2 : ℝ) * ‖u - z‖ ^ 2 := by
  let p := data.p z
  let f (x : E) := (data.f x).toReal
  let F (x : E) := data.lam * f x + (1 / 2 : ℝ) * ‖x - z‖ ^ 2
  have hf (x : E) (hx : x ∈ ERealFunction.dom data.f) : (f x : EReal) = data.f x :=
    EReal.coe_toReal (ne_of_lt hx) (data.proper.1 x)
  have hF (x : E) (hx : x ∈ ERealFunction.dom data.f) :
      (F x : EReal) = data.lam * data.f x + (1 / 2 : ℝ) * ‖x - z‖ ^ 2 := by
    simp only [F, EReal.coe_add, EReal.coe_mul, EReal.coe_pow, hf x hx]
  have hp : p ∈ ERealFunction.dom data.f := by
    change data.f p < ⊤
    apply lt_top_iff_ne_top.mpr
    intro ht
    have h := data.proximal_minimizer z u
    change (data.lam : EReal) * data.f p + (1 / 2 : ℝ) * ‖p - z‖ ^ 2 ≤ _ at h
    rw [ht, EReal.mul_top_of_pos (by exact_mod_cast data.lambda_pos), ← hF u hu,
      ← EReal.coe_pow, ← EReal.coe_mul] at h
    have hone : (⊤ : EReal) + (((1 / 2 : ℝ) * ‖p - z‖ ^ 2 : ℝ) : EReal) = ⊤ :=
      EReal.top_add_coe _
    rw [hone] at h
    exact EReal.coe_ne_top _ (top_le_iff.mp h)
  have hmin (x : E) (hx : x ∈ ERealFunction.dom data.f) : F p ≤ F x := by
    exact_mod_cast (show (F p : EReal) ≤ (F x : EReal) by
      rw [hF p hp, hF x hx]
      exact data.proximal_minimizer z x)
  have hmoreau : data.moreauValue z = (F p : EReal) := by
    rw [hF p hp]
    exact data.moreau_value_eq z
  refine ⟨hmoreau.trans_ne (EReal.coe_ne_top _), ?_⟩
  rw [hmoreau, ← hF u hu, ← EReal.coe_pow, ← EReal.coe_mul, ← EReal.coe_add]
  apply EReal.coe_le_coe_iff.mpr
  apply le_of_forall_pos_le_add
  intro ε hε
  let Q := (1 / 2 : ℝ) * ‖u - p‖ ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let t := min (1 / 2 : ℝ) (ε / (Q + 1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have htle : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htQ : t * Q ≤ ε := by
    have ht2 : t ≤ ε / (Q + 1) := min_le_right _ _
    have h := (le_div_iff₀ (by linarith : 0 < Q + 1)).mp ht2
    nlinarith
  let x := (1 - t) • p + t • u
  have hx : x ∈ ERealFunction.dom data.f :=
    hconvex.1 hp hu (sub_nonneg.mpr htle) ht.le (by ring)
  have hc : f x ≤ (1 - t) * f p + t * f u :=
    hconvex.2 hp hu (sub_nonneg.mpr htle) ht.le (by ring)
  have hshift : x - z = (1 - t) • (p - z) + t • (u - z) := by
    dsimp [x]
    module
  have hquad : ‖x - z‖ ^ 2 = (1 - t) * ‖p - z‖ ^ 2 + t * ‖u - z‖ ^ 2 -
      (1 - t) * t * ‖u - p‖ ^ 2 := by
    have hdiff : u - p = (u - z) - (p - z) := by abel
    have hnorm := norm_sub_sq_real (u - z) (p - z)
    rw [← hdiff] at hnorm
    rw [hshift, norm_add_sq_real, hnorm, norm_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr htle), Real.norm_of_nonneg ht.le,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm (u - z) (p - z)]
    ring
  have hstrong : F x ≤ (1 - t) * F p + t * F u - (1 - t) * t * Q := by
    dsimp [F, Q]
    rw [hquad]
    linarith [mul_le_mul_of_nonneg_left hc data.lambda_pos.le]
  have hbound : t * (F p + (1 - t) * Q) ≤ t * F u := by
    linarith [hmin x hx]
  have hlimit := le_of_mul_le_mul_left hbound ht
  change F p + Q ≤ F u + ε
  linarith

/-- At any accepted bundle point, the second test implies (26) and (27). -/
theorem bundle_criteria_imply_local_approximation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (data : ChenFukushimaObjects E)
    (hconvex : ConvexOn ℝ (ERealFunction.dom data.f) (fun x => (data.f x).toReal))
    (k : ℕ) (delta : ℝ) (hdelta_nonneg : 0 ≤ delta)
    (hsecond : data.f (data.approximateProximal k) ≤
      data.bundleModel k (data.chosen_inner_index k) (data.approximateProximal k) +
        (delta ^ 2 / (2 * data.lam)) * ‖data.w k‖ ^ 2) :
    ‖data.w k - data.D (data.outerPoint k)‖ ≤ delta * ‖data.w k‖ ∧
    (1 - delta) * ‖data.w k‖ ≤ ‖data.D (data.outerPoint k)‖ ∧
    ‖data.D (data.outerPoint k)‖ ≤ (1 + delta) * ‖data.w k‖ := by
  let j := data.chosen_inner_index k
  let u := data.approximateProximal k
  let z := data.outerPoint k
  let q : ℝ := ‖data.w k‖ ^ 2
  have hj : 0 < j := data.chosen_inner_index_pos k
  have hu : u = data.innerMinimizer k j := data.approximate_proximal_eq k
  have hw : data.w k = u - z := data.approximate_displacement k
  have hdom : u ∈ ERealFunction.dom data.f := by
    rw [hu]
    exact (data.bundle_subgradient k j).1
  obtain ⟨hmoreau_ne_top, h29_raw⟩ := prop_two_proximal_growth data hconvex z u hdom

  have hlam_nonneg : (0 : EReal) ≤ data.lam := by
    exact_mod_cast data.lambda_pos.le
  have hlam_ne_top : (data.lam : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have hcoeff : (data.lam : EReal) *
      (((delta : EReal) ^ 2 / (2 * (data.lam : EReal))) * (q : EReal)) =
      ((delta ^ 2 / 2 : ℝ) : EReal) * (q : EReal) := by
    norm_cast
    change (data.lam : EReal) * (((delta ^ 2 : ℝ) : EReal) /
        (((2 : ℝ) : EReal) * (data.lam : EReal)) * (q : EReal)) =
      ((delta ^ 2 / 2 * q : ℝ) : EReal)
    rw [← EReal.coe_mul (2 : ℝ) data.lam,
      ← EReal.coe_div (delta ^ 2) (2 * data.lam),
      ← EReal.coe_mul (delta ^ 2 / (2 * data.lam)) q,
      ← EReal.coe_mul data.lam (delta ^ 2 / (2 * data.lam) * q)]
    norm_cast
    field_simp [data.lambda_pos.ne']
  have hsplit : (((1 + delta ^ 2) / 2 : ℝ) : EReal) * (q : EReal) =
      ((1 / 2 : ℝ) : EReal) * (q : EReal) +
        ((delta ^ 2 / 2 : ℝ) : EReal) * (q : EReal) := by
    norm_cast
    ring
  have hscaled_mul := mul_le_mul_of_nonneg_left hsecond hlam_nonneg
  have hscaled : data.lam * data.f u + (1 / 2 : ℝ) * q ≤
      data.lam * data.bundleModel k j u + ((1 + delta ^ 2) / 2 : ℝ) * q := by
    calc
      data.lam * data.f u + (1 / 2 : ℝ) * q ≤
          data.lam * (data.bundleModel k j u +
            (delta ^ 2 / (2 * data.lam)) * q) + (1 / 2 : ℝ) * q :=
        by simpa only [add_comm] using add_le_add_right hscaled_mul ((1 / 2 : ℝ) * q)
      _ = data.lam * data.bundleModel k j u +
          ((1 + delta ^ 2) / 2 : ℝ) * q := by
        rw [EReal.left_distrib_of_nonneg_of_ne_top hlam_nonneg hlam_ne_top, hcoeff, add_assoc,
          add_comm (((delta ^ 2 / 2 : ℝ) : EReal) * (q : EReal)), ← hsplit]
  have hmin : data.lam * data.bundleModel k j u + (1 / 2 : ℝ) * q ≤ data.moreauValue z := by
    calc
      data.lam * data.bundleModel k j u + (1 / 2 : ℝ) * q ≤
          data.lam * data.bundleModel k j (data.p (data.outerPoint k)) +
            (1 / 2 : ℝ) * ‖data.p (data.outerPoint k) - data.outerPoint k‖ ^ 2 := by
        change data.lam * data.bundleModel k j u + (1 / 2 : ℝ) * ‖data.w k‖ ^ 2 ≤ _
        rw [hw, hu]
        exact
          data.inner_minimizes_bundle k j (data.chosen_inner_index_pos k)
            (data.p (data.outerPoint k))
      _ ≤ data.lam * data.f (data.p (data.outerPoint k)) +
            (1 / 2 : ℝ) * ‖data.p (data.outerPoint k) - data.outerPoint k‖ ^ 2 := by
        simpa only [add_comm] using add_le_add_right
          (mul_le_mul_of_nonneg_left (prop_two_model_le data k j hj (data.p (data.outerPoint k))) hlam_nonneg)
          ((1 / 2 : ℝ) * ‖data.p (data.outerPoint k) - data.outerPoint k‖ ^ 2)
      _ = data.moreauValue z := by
        simpa only [q, hw] using (data.moreau_value_eq z).symm
  have h28_raw : data.lam * data.f u + (1 / 2 : ℝ) * q ≤
      data.moreauValue z + (delta ^ 2 / 2 : ℝ) * q := by
    calc
      data.lam * data.f u + (1 / 2 : ℝ) * q ≤
          data.lam * data.bundleModel k j u + ((1 + delta ^ 2) / 2 : ℝ) * q := hscaled
      _ = (data.lam * data.bundleModel k j u + (1 / 2 : ℝ) * q) +
          (delta ^ 2 / 2 : ℝ) * q := by
        rw [hsplit, add_assoc]
      _ ≤ data.moreauValue z + (delta ^ 2 / 2 : ℝ) * q := by
        simpa only [add_comm] using
          (add_le_add_right hmin ((delta ^ 2 / 2 : ℝ) * q))
  have hresidual : data.w k - data.D (data.outerPoint k) =
      data.approximateProximal k - data.p (data.outerPoint k) := by
    rw [data.approximate_displacement, data.displacement]
    abel
  have h29 : data.moreauValue (data.outerPoint k) + (1 / 2 : ℝ) *
      ‖data.w k - data.D (data.outerPoint k)‖ ^ 2 ≤
      data.lam * data.f (data.approximateProximal k) + (1 / 2 : ℝ) * ‖data.w k‖ ^ 2 := by
    rw [hresidual, hw]
    exact h29_raw
  have hsandwich := h29.trans h28_raw
  have hmoreau_ne_bot : data.moreauValue (data.outerPoint k) ≠ ⊥ := by
    rw [data.moreau_value_eq]
    apply EReal.add_ne_bot_iff.mpr
    constructor
    · apply (EReal.mul_ne_bot _ _).mpr
      exact ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (data.proper.1 _),
        Or.inl (EReal.coe_ne_top _), Or.inl hlam_nonneg⟩
    · exact EReal.coe_ne_bot _
  have hmoreau_coe : ∃ m : ℝ, data.moreauValue (data.outerPoint k) = m := by
    induction hM : data.moreauValue (data.outerPoint k) with
    | bot => exact (hmoreau_ne_bot hM).elim
    | coe m => exact ⟨m, rfl⟩
    | top => exact (hmoreau_ne_top hM).elim
  have hreal : (1 / 2 : ℝ) * ‖data.w k - data.D (data.outerPoint k)‖ ^ 2 ≤
      (delta ^ 2 / 2 : ℝ) * ‖data.w k‖ ^ 2 := by
    obtain ⟨m, hm⟩ := hmoreau_coe
    rw [hm] at hsandwich
    have hsum : m + (1 / 2 : ℝ) * ‖data.w k - data.D (data.outerPoint k)‖ ^ 2 ≤
        m + (delta ^ 2 / 2 : ℝ) * ‖data.w k‖ ^ 2 := by
      exact_mod_cast (show (m : EReal) + ((1 / 2 : ℝ) *
      ‖data.w k - data.D (data.outerPoint k)‖ ^ 2 : EReal) ≤
      (m : EReal) + ((delta ^ 2 / 2 : ℝ) * ‖data.w k‖ ^ 2 : EReal) from hsandwich)
    linarith
  have hsq : ‖data.w k - data.D (data.outerPoint k)‖ ^ 2 ≤
      (delta * ‖data.w k‖) ^ 2 := by
    nlinarith [sq_nonneg (delta), sq_nonneg ‖data.w k‖]
  have h26 : ‖data.w k - data.D (data.outerPoint k)‖ ≤ delta * ‖data.w k‖ := by
    exact le_of_sq_le_sq hsq (mul_nonneg (hdelta_nonneg) (norm_nonneg _))
  have htri_lower : ‖data.w k‖ ≤ ‖data.D (data.outerPoint k)‖ +
      ‖data.w k - data.D (data.outerPoint k)‖ := by
    calc
      ‖data.w k‖ = ‖data.D (data.outerPoint k) +
          (data.w k - data.D (data.outerPoint k))‖ := by congr 1 <;> abel
      _ ≤ ‖data.D (data.outerPoint k)‖ + ‖data.w k - data.D (data.outerPoint k)‖ := norm_add_le _ _
  have hlower : (1 - delta) * ‖data.w k‖ ≤ ‖data.D (data.outerPoint k)‖ := by
    nlinarith
  have htri_upper : ‖data.D (data.outerPoint k)‖ ≤ ‖data.w k‖ +
      ‖data.w k - data.D (data.outerPoint k)‖ := by
    calc
      ‖data.D (data.outerPoint k)‖ = ‖data.w k -
          (data.w k - data.D (data.outerPoint k))‖ := by congr 1 <;> abel
      _ ≤ ‖data.w k‖ + ‖data.w k - data.D (data.outerPoint k)‖ := norm_sub_le _ _
  have hupper : ‖data.D (data.outerPoint k)‖ ≤ (1 + delta) * ‖data.w k‖ := by
    nlinarith
  exact ⟨h26, hlower, hupper⟩
end BurkeVariableMetric
