import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_5
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_6
namespace BurkeVariableMetric

open scoped InnerProductSpace Topology

private theorem bundle_model_le_objective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (data : ChenFukushimaObjects E) (k j : ℕ)
    (hj : 0 < j) (x : E) : data.bundleModel k j x ≤ data.f x := by
  rw [data.bundle_model_eq k j hj x]
  exact Finset.sup'_le _ _ (fun i _ => (data.bundle_subgradient k i).2 x)

open Filter

private theorem bundle_model_coe_toReal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (data : ChenFukushimaObjects E) (k j : ℕ)
    (hj : 0 < j) (x : E) (hx : x ∈ ERealFunction.dom data.f) :
    ((data.bundleModel k j x).toReal : EReal) = data.bundleModel k j x := by
  apply EReal.coe_toReal
  · exact ne_of_lt ((bundle_model_le_objective data k j hj x).trans_lt hx)
  · let cut := fun i => data.f (data.innerMinimizer k i) +
      (↑⟪data.subgradient k i, x - data.innerMinimizer k i⟫_ℝ : EReal)
    have hcut : cut 0 ≤ data.bundleModel k j x := by
      rw [data.bundle_model_eq k j hj x]
      exact Finset.le_sup' cut (Finset.mem_range.mpr hj)
    have hf : ((data.f (data.innerMinimizer k 0)).toReal : EReal) =
        data.f (data.innerMinimizer k 0) :=
      EReal.coe_toReal (ne_of_lt (data.bundle_subgradient k 0).1) (data.proper.1 _)
    apply ne_of_gt (lt_of_lt_of_le ?_ hcut)
    dsimp [cut]
    rw [← hf, ← EReal.coe_add]
    exact EReal.bot_lt_coe _

/-- Both the inner iterates and their model values approach the exact proximal
point and its objective value. -/
private theorem bundle_limits {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (k : ℕ)
    (hfinite : ∀ x, x ∈ ERealFunction.dom data.f)
    (hconvex : ConvexOn ℝ Set.univ (fun x => (data.f x).toReal)) :
    Tendsto (fun n : ℕ => data.innerMinimizer k (n + 1)) atTop
      (𝓝 (data.p (data.outerPoint k))) ∧
    Tendsto (fun n : ℕ =>
      (data.bundleModel k (n + 1) (data.innerMinimizer k (n + 1))).toReal) atTop
      (𝓝 (data.f (data.p (data.outerPoint k))).toReal) := by
  let f := fun x : E => (data.f x).toReal
  let z := data.outerPoint k
  let p := data.p z
  let u := fun n : ℕ => data.innerMinimizer k (n + 1)
  let g := fun i : ℕ => data.subgradient k i
  let v := fun i : ℕ => data.innerMinimizer k i
  let c := fun (i : ℕ) (x : E) => f (v i) + ⟪g i, x - v i⟫_ℝ
  let B := fun (n : ℕ) (x : E) => (data.bundleModel k (n + 1) x).toReal
  let Q := fun x : E => (1 / 2 : ℝ) * ‖x - z‖ ^ 2
  let F := fun (n : ℕ) (x : E) => data.lam * B n x + Q x
  let L := fun n : ℕ => F n (u n)
  let P := fun x : E => data.lam * f x + Q x
  have hf_cast (x : E) : (f x : EReal) = data.f x :=
    EReal.coe_toReal (ne_of_lt (hfinite x)) (data.proper.1 x)
  have hc_cast (i : ℕ) (x : E) :
      (c i x : EReal) = data.f (v i) + (↑⟪g i, x - v i⟫_ℝ : EReal) := by
    rw [show c i x = f (v i) + ⟪g i, x - v i⟫_ℝ by rfl, EReal.coe_add, hf_cast]
  have hc_le (n i : ℕ) (hi : i < n + 1) (x : E) :
      (c i x : EReal) ≤ data.bundleModel k (n + 1) x := by
    rw [hc_cast, data.bundle_model_eq k (n + 1) (Nat.succ_pos _) x]
    exact Finset.le_sup' (fun i =>
      data.f (data.innerMinimizer k i) +
        (↑⟪data.subgradient k i, x - data.innerMinimizer k i⟫_ℝ : EReal))
      (Finset.mem_range.mpr hi)
  have hB_cast (n : ℕ) (x : E) : (B n x : EReal) = data.bundleModel k (n + 1) x := by
    exact bundle_model_coe_toReal data k (n + 1) (Nat.succ_pos _) x (hfinite x)
  have hcut (n i : ℕ) (hi : i < n + 1) (x : E) : c i x ≤ B n x := by
    exact EReal.coe_le_coe_iff.mp (by rw [hB_cast]; exact hc_le n i hi x)
  have hB_le (n : ℕ) (x : E) : B n x ≤ f x := by
    apply EReal.coe_le_coe_iff.mp
    rw [hB_cast, hf_cast]
    exact bundle_model_le_objective data k (n + 1) (Nat.succ_pos _) x
  have hB_upper (n : ℕ) (x : E) (r : ℝ) (hr : ∀ i < n + 1, c i x ≤ r) :
      B n x ≤ r := by
    apply EReal.coe_le_coe_iff.mp
    rw [hB_cast, data.bundle_model_eq k (n + 1) (Nat.succ_pos _) x]
    exact Finset.sup'_le _ _ fun i hi => by
      rw [← hc_cast]
      exact EReal.coe_le_coe_iff.mpr (hr i (Finset.mem_range.mp hi))
  have hB_mono (m n : ℕ) (hmn : m ≤ n) (x : E) : B m x ≤ B n x :=
    hB_upper m x (B n x) fun i hi => hcut n i (by omega) x
  have hmin (n : ℕ) (x : E) : L n ≤ F n x := by
    apply EReal.coe_le_coe_iff.mp
    dsimp [L, F, Q, u]
    simp only [hB_cast]
    exact data.inner_minimizes_bundle k (n + 1) (Nat.succ_pos _) x
  have hpmin (x : E) : P p ≤ P x := by
    apply EReal.coe_le_coe_iff.mp
    dsimp [P, Q, p]
    simp only [hf_cast]
    exact data.proximal_minimizer z x
  have hL_le (n : ℕ) : L n ≤ P p :=
    (hmin n p).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hB_le n p)
      data.lambda_pos.le) (Q p))
  have hL_mono : Monotone L := fun m n hmn =>
    (hmin m (u n)).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hB_mono m n hmn _)
      data.lambda_pos.le) (Q (u n)))
  have hQ_mid (x y : E) : Q ((1 / 2 : ℝ) • (x + y)) =
      (Q x + Q y) / 2 - ‖x - y‖ ^ 2 / 8 := by
    have hvec : (1 / 2 : ℝ) • (x + y) - z = (1 / 2 : ℝ) • ((x - z) + (y - z)) := by
      module
    have hsub := norm_sub_sq_real (x - z) (y - z)
    rw [show (x - z) - (y - z) = x - y by abel] at hsub
    dsimp [Q]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      mul_pow, norm_add_sq_real, hsub]
    ring
  have hF_mid (n : ℕ) (x y : E) :
      F n ((1 / 2 : ℝ) • (x + y)) ≤ (F n x + F n y) / 2 - ‖x - y‖ ^ 2 / 8 := by
    let m := (1 / 2 : ℝ) • (x + y)
    have hmodel : B n m ≤ (B n x + B n y) / 2 := by
      apply hB_upper
      intro i hi
      have hvec' : m - v i = (1 / 2 : ℝ) • ((x - v i) + (y - v i)) := by
        dsimp [m]
        module
      have hcut_mid : c i m = (c i x + c i y) / 2 := by
        dsimp [c]
        rw [hvec', real_inner_smul_right, inner_add_right]
        ring
      rw [hcut_mid]
      linarith [hcut n i hi x, hcut n i hi y]
    have hquad : Q m = (Q x + Q y) / 2 - ‖x - y‖ ^ 2 / 8 := hQ_mid x y
    change F n m ≤ _
    dsimp [F]
    rw [hquad]
    linarith [mul_le_mul_of_nonneg_left hmodel data.lambda_pos.le]
  have hdist (m n : ℕ) (hmn : m ≤ n) : ‖u m - u n‖ ^ 2 ≤ 4 * (L n - L m) := by
    have h₁ := hmin m ((1 / 2 : ℝ) • (u m + u n))
    have h₂ := hF_mid m (u m) (u n)
    have h₃ : F m (u n) ≤ L n :=
      add_le_add_left (mul_le_mul_of_nonneg_left (hB_mono m n hmn _) data.lambda_pos.le) (Q (u n))
    linarith
  have hL : Tendsto L atTop (𝓝 (⨆ n, L n)) :=
    tendsto_atTop_ciSup hL_mono ⟨P p, by rintro _ ⟨n, rfl⟩; exact hL_le n⟩
  have hCauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro eps heps
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (eps ^ 2 / 8) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hN' := hN N le_rfl
    have hn' := hN n hn
    rw [Real.dist_eq, abs_lt] at hN' hn'
    have hsq := hdist N n hn
    rw [dist_comm, dist_eq_norm]
    nlinarith [norm_nonneg (u N - u n)]
  obtain ⟨a, hu⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hu' : Tendsto (fun n => u (n + 1)) atTop (𝓝 a) :=
    hu.comp (tendsto_add_atTop_nat 1)
  have href : Tendsto (fun n => u n + (u n - u (n + 1))) atTop (𝓝 a) := by
    simpa using hu.add (hu.sub hu')
  have hfcont : Continuous f := by
    simpa [f, continuousOn_univ] using hconvex.continuousOn isOpen_univ
  have hfu := (hfcont.continuousAt (x := a)).tendsto.comp hu
  have hfu' := (hfcont.continuousAt (x := a)).tendsto.comp hu'
  have hfr := (hfcont.continuousAt (x := a)).tendsto.comp href
  have hlow (n : ℕ) : f (u n) + f (u n) - f (u n + (u n - u (n + 1))) ≤
      B (n + 1) (u (n + 1)) := by
    have hs := (data.bundle_subgradient k (n + 1)).2 (u n + (u n - u (n + 1)))
    change data.f (u n) +
      (↑⟪g (n + 1), u n + (u n - u (n + 1)) - u n⟫_ℝ : EReal) ≤ _ at hs
    have hvec : u n + (u n - u (n + 1)) - u n = -(u (n + 1) - u n) := by abel
    rw [hvec, inner_neg_right, ← hf_cast, ← EReal.coe_add, ← hf_cast] at hs
    have hs' := EReal.coe_le_coe_iff.mp hs
    have hc := hcut (n + 1) (n + 1) (by omega) (u (n + 1))
    change f (u n) + ⟪g (n + 1), u (n + 1) - u n⟫_ℝ ≤ _ at hc
    linarith
  have hblim : Tendsto (fun n => B n (u n)) atTop (𝓝 (f a)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hfu.add hfu |>.sub hfr) hfu' hlow
      (fun n => hB_le (n + 1) (u (n + 1)))
  have hQcont : Continuous Q := by dsimp [Q]; fun_prop
  have hP_le : P a ≤ P p := by
    have hlim : Tendsto L atTop (𝓝 (P a)) :=
      (tendsto_const_nhds.mul hblim).add ((hQcont.continuousAt (x := a)).tendsto.comp hu)
    exact le_of_tendsto hlim (Eventually.of_forall hL_le)
  have hpa : a = p := by
    by_contra hne
    let m := (1 / 2 : ℝ) • (a + p)
    have hfm : f m ≤ (f a + f p) / 2 := by
      have hc : ConvexOn ℝ Set.univ f := hconvex
      have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
      have h := hc.2 (Set.mem_univ a) (Set.mem_univ p) hhalf hhalf (by norm_num)
      change f ((1 / 2 : ℝ) • (a + p)) ≤ _
      rw [smul_add]
      simp only [smul_eq_mul] at h
      linarith
    have hqm : Q m = (Q a + Q p) / 2 - ‖a - p‖ ^ 2 / 8 := hQ_mid a p
    have hp_le_m := hpmin m
    have hdist_pos : 0 < ‖a - p‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
    dsimp [P] at hP_le hp_le_m
    nlinarith [mul_le_mul_of_nonneg_left hfm data.lambda_pos.le]
  rw [hpa] at hu hblim
  exact ⟨hu, hblim⟩

/-- The second stopping inequality controls the proximal objective at any
positive inner index where that test holds. -/
private theorem bundle_descent_at_passing_index {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (data : ChenFukushimaObjects E) (k j : ℕ) (delta : ℝ)
    (hj : 0 < j)
    (hsecond : data.f (data.innerMinimizer k j) ≤ data.bundleModel k j (data.innerMinimizer k j) +
      (delta ^ 2 / (2 * data.lam)) * ‖data.innerMinimizer k j - data.outerPoint k‖ ^ 2) :
    data.lam * data.f (data.innerMinimizer k j) + (1 / 2 : ℝ) *
      ‖data.innerMinimizer k j - data.outerPoint k‖ ^ 2 ≤
    data.moreauValue (data.outerPoint k) + (delta ^ 2 / 2 : ℝ) *
      ‖data.innerMinimizer k j - data.outerPoint k‖ ^ 2 := by
  let u := data.innerMinimizer k j
  let z := data.outerPoint k
  let q : ℝ := ‖u - z‖ ^ 2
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
  change data.f u ≤ data.bundleModel k j u + (delta ^ 2 / (2 * data.lam)) * q at hsecond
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
        exact data.inner_minimizes_bundle k j hj (data.p (data.outerPoint k))
      _ ≤ data.lam * data.f (data.p (data.outerPoint k)) +
            (1 / 2 : ℝ) * ‖data.p (data.outerPoint k) - data.outerPoint k‖ ^ 2 := by
        simpa only [add_comm] using add_le_add_right
          (mul_le_mul_of_nonneg_left
            (bundle_model_le_objective data k j hj (data.p (data.outerPoint k))) hlam_nonneg)
          ((1 / 2 : ℝ) * ‖data.p (data.outerPoint k) - data.outerPoint k‖ ^ 2)
      _ = data.moreauValue z := by
        exact (data.moreau_value_eq z).symm
  calc
    data.lam * data.f u + (1 / 2 : ℝ) * q ≤
        data.lam * data.bundleModel k j u + ((1 + delta ^ 2) / 2 : ℝ) * q := hscaled
    _ = (data.lam * data.bundleModel k j u + (1 / 2 : ℝ) * q) +
        (delta ^ 2 / 2 : ℝ) * q := by
      rw [hsplit, add_assoc]
    _ ≤ data.moreauValue z + (delta ^ 2 / 2 : ℝ) * q := by
      simpa only [add_comm] using (add_le_add_right hmin ((delta ^ 2 / 2 : ℝ) * q))

/-- Finite attainment of the second test and its proximal objective bound at
a nonsolution for a finite convex objective. -/
theorem bundle_descent_and_second_test {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (data : ChenFukushimaObjects E) (k : ℕ) (delta : ℝ)
    (hfinite : ∀ x, x ∈ ERealFunction.dom data.f)
    (hconvex : ConvexOn ℝ Set.univ (fun x => (data.f x).toReal))
    (hdelta : 0 < delta) (hnot : data.D (data.outerPoint k) ≠ 0) :
    ∃ j > 0, data.lam * data.f (data.innerMinimizer k j) + (1 / 2 : ℝ) *
      ‖data.innerMinimizer k j - data.outerPoint k‖ ^ 2 ≤
      data.moreauValue (data.outerPoint k) + (delta ^ 2 / 2 : ℝ) *
        ‖data.innerMinimizer k j - data.outerPoint k‖ ^ 2 ∧
      data.f (data.innerMinimizer k j) ≤ data.bundleModel k j (data.innerMinimizer k j) +
        (delta ^ 2 / (2 * data.lam)) * ‖data.innerMinimizer k j - data.outerPoint k‖ ^ 2 := by
  obtain ⟨hu, hb⟩ := bundle_limits data k hfinite hconvex
  let z := data.outerPoint k
  let p := data.p z
  let u := fun n : ℕ => data.innerMinimizer k (n + 1)
  let model := fun n : ℕ => (data.bundleModel k (n + 1) (u n)).toReal
  let f := fun x : E => (data.f x).toReal
  let coeff := delta ^ 2 / (2 * data.lam)
  have hfcont : Continuous f := by
    simpa [f, continuousOn_univ] using hconvex.continuousOn isOpen_univ
  change Tendsto model atTop (𝓝 (f p)) at hb
  have hgap : Tendsto (fun n => f (u n) - model n) atTop (𝓝 0) := by
    simpa using ((hfcont.continuousAt (x := p)).tendsto.comp hu).sub hb
  have hbound : Tendsto (fun n => coeff * ‖u n - z‖ ^ 2) atTop
      (𝓝 (coeff * ‖p - z‖ ^ 2)) :=
    tendsto_const_nhds.mul ((hu.sub tendsto_const_nhds).norm.pow 2)
  have hp_ne : p - z ≠ 0 := by
    rw [← data.displacement z]
    exact hnot
  have hpos : 0 < coeff * ‖p - z‖ ^ 2 := by
    dsimp [coeff]
    positivity [data.lambda_pos, norm_pos_iff.mpr hp_ne]
  obtain ⟨n, hn⟩ := (hgap.eventually_lt hbound hpos).exists
  let j := n + 1
  have hj : 0 < j := Nat.succ_pos _
  have hreal : f (u n) ≤ model n + coeff * ‖u n - z‖ ^ 2 := by linarith
  have hsecond : data.f (data.innerMinimizer k j) ≤
      data.bundleModel k j (data.innerMinimizer k j) +
        (delta ^ 2 / (2 * data.lam)) * ‖data.innerMinimizer k j - z‖ ^ 2 := by
    have hf : (f (u n) : EReal) = data.f (u n) :=
      EReal.coe_toReal (ne_of_lt (hfinite (u n))) (data.proper.1 _)
    have hm := bundle_model_coe_toReal data k j hj (u n) (hfinite (u n))
    have hs := EReal.coe_le_coe_iff.mpr hreal
    rw [hf, EReal.coe_add, show (model n : EReal) = data.bundleModel k j (u n) from hm] at hs
    exact_mod_cast hs
  exact ⟨j, hj, bundle_descent_at_passing_index data k j delta hj hsecond, hsecond⟩

end BurkeVariableMetric
