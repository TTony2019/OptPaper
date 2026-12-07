import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_bridge
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_ext_thm_2
import Mathlib
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.algo_3
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.def_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.ext_def_2

structure IGAHDConvergenceConclusion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (grad : H → H) (alpha beta s : ℝ) (x y : ℕ → H) (xStar : H) : Prop where
  energy_eventually_nonincreasing : ∃ K : ℕ, ∀ {i j : ℕ}, K ≤ i → i ≤ j →
    igahdEnergy alpha beta s f grad x xStar j ≤ igahdEnergy alpha beta s f grad x xStar i
  objective_eventual_rate : ∃ K C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, K ≤ k →
    f (x k) - f xStar ≤ C / (k : ℝ) ^ 2
  weighted_gradient_summable : 0 < beta →
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖grad (y k)‖ ^ 2) ∧
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖grad (x k)‖ ^ 2)

private theorem igahd_hs_le_one_div_L {s L : ℝ} (hL : 0 < L) (hsL : s * L ≤ 1) :
    s ≤ 1 / L := by
  have hL0 : L ≠ 0 := ne_of_gt hL
  field_simp [hL0]
  nlinarith [hsL]

private theorem igahd_s_pos {beta s : ℝ} (hbeta : 0 ≤ beta)
    (hbetas : beta < 2 * Real.sqrt s) : 0 < s := by
  have hsqrt : 0 < Real.sqrt s := by linarith
  exact Real.sqrt_pos.1 hsqrt

private theorem igahd_minimizer_grad_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H) (xStar : H)
    (hgrad : HasGradientAt f (grad xStar) xStar) (hmin : ∀ z, f xStar ≤ f z) :
    grad xStar = 0 := by
  have hlocal : IsLocalMin f xStar := Filter.Eventually.of_forall hmin
  have hderiv : InnerProductSpace.toDual ℝ H (grad xStar) = 0 :=
    hlocal.hasFDerivAt_eq_zero hgrad.hasFDerivAt
  exact (InnerProductSpace.toDual ℝ H).injective (by simpa using hderiv)

private theorem igahd_local_directional_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H)
    (hdiff : Differentiable ℝ f)
    (hsupport : ∀ z y, f y ≥ f z + inner ℝ (grad z) (y - z)) :
    ∀ x d, HasDerivAt (fun t : ℝ => f (x + t • d)) (inner ℝ (grad x) d) 0 := by
  intro x d
  let phi : ℝ → H := fun t => x + t • d
  let c : ℝ := inner ℝ (grad x) d
  have hphi : HasDerivAt phi d 0 := by
    change HasDerivAt (fun t : ℝ => x + t • d) d 0
    simpa only [id_eq, zero_add, one_smul] using
      (hasDerivAt_const (𝕜 := ℝ) (c := x) (x := (0 : ℝ))).add
        ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const d)
  have hfphi : HasDerivAt (fun t : ℝ => f (phi t)) ((fderiv ℝ f x) d) 0 := by
    have hbase : HasFDerivAt f (fderiv ℝ f x) (phi 0) := by
      simpa [phi] using (hdiff x).hasFDerivAt
    simpa using hbase.comp_hasDerivAt 0 hphi
  let g : ℝ → ℝ := fun t => f (phi t) - t * c
  have hg : HasDerivAt g ((fderiv ℝ f x) d - c) 0 := by
    simpa [g] using hfphi.sub ((hasDerivAt_id (𝕜 := ℝ) 0).mul_const c)
  have hmin : IsLocalMin g 0 := by
    show ∀ᶠ t in nhds 0, g 0 ≤ g t
    filter_upwards [] with t
    have hs := hsupport x (phi t)
    change f (x + t • d) ≥ f x + inner ℝ (grad x) ((x + t • d) - x) at hs
    have hsub : x + t • d - x = t • d := by module
    rw [hsub, inner_smul_right] at hs
    dsimp [g, phi]
    simp only [zero_smul, add_zero, zero_mul]
    dsimp [c]
    linarith [hs]
  have hzero : (fderiv ℝ f x) d - c = 0 := hmin.hasDerivAt_eq_zero hg
  have hderiv : (fderiv ℝ f x) d = c := sub_eq_zero.mp hzero
  rw [hderiv] at hfphi
  simpa [phi, c] using hfphi

private theorem igahd_local_descent_lemma {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (L : ℝ)
    (hdiff : Differentiable ℝ f)
    (hsupport : ∀ z y, f y ≥ f z + inner ℝ (grad z) (y - z))
    (hlip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖) (x y : H) :
    f y ≤ f x + inner ℝ (grad x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let phi : ℝ → H := fun t => x + t • (y - x)
  let g : ℝ → ℝ := fun t => f (phi t)
  let r : ℝ → ℝ := fun t =>
    g t - g 0 - t * inner ℝ (grad x) (y - x) -
      (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hr0 : r 0 = 0 := by simp [r, g, phi]
  have hgrad : ∀ y v, HasDerivAt (fun t : ℝ => f (y + t • v))
      (inner ℝ (grad y) v) 0 := igahd_local_directional_gradient f grad hdiff hsupport
  have hgderiv (t : ℝ) : HasDerivAt g (inner ℝ (grad (phi t)) (y - x)) t := by
    have hraw := hgrad (phi t) (y - x)
    have hshift : (fun s : ℝ => f (phi t + s • (y - x))) =
        (fun s : ℝ => g (t + s)) := by
      ext s
      simp [g, phi, add_smul, add_assoc]
    rw [hshift] at hraw
    have hback := HasDerivAt.comp_add_const t (-t)
      (by simpa [add_neg_cancel] using hraw)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hback
  have hrderiv (t : ℝ) : HasDerivAt r
      (inner ℝ (grad (phi t) - grad x) (y - x) - L * t * ‖y - x‖ ^ 2) t := by
    have h1 := hgderiv t
    have h2 : HasDerivAt (fun _ : ℝ => g 0) 0 t := hasDerivAt_const _ _
    have h3 : HasDerivAt (fun s : ℝ => s * inner ℝ (grad x) (y - x))
        (inner ℝ (grad x) (y - x)) t := hasDerivAt_mul_const _
    have h4 : HasDerivAt (fun s : ℝ => (L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
      convert (hsq.const_mul (L / 2)).mul_const (‖y - x‖ ^ 2) using 1 <;> ring
    simpa [r, sub_sub, inner_sub_left] using ((h1.sub h2).sub h3).sub h4
  have hrdiff (t : ℝ) : DifferentiableAt ℝ r t := (hrderiv t).differentiableAt
  have hrcont : Continuous r := continuous_iff_continuousAt.mpr
    (fun t => (hrdiff t).continuousAt)
  have hnonpos {t : ℝ} (ht : 0 < t) :
      inner ℝ (grad (phi t) - grad x) (y - x) - L * t * ‖y - x‖ ^ 2 ≤ 0 := by
    have hcauchy := real_inner_le_norm (grad (phi t) - grad x) (y - x)
    have hnorm : ‖phi t - x‖ = t * ‖y - x‖ := by
      simp [phi, norm_smul, abs_of_pos ht]
    have hbound : inner ℝ (grad (phi t) - grad x) (y - x) ≤
        L * t * ‖y - x‖ ^ 2 := by
      calc
        _ ≤ ‖grad (phi t) - grad x‖ * ‖y - x‖ := hcauchy
        _ ≤ (L * ‖phi t - x‖) * ‖y - x‖ := by
          nlinarith [hlip (phi t) x, norm_nonneg (y - x)]
        _ = L * t * ‖y - x‖ ^ 2 := by rw [hnorm]; ring
    linarith
  obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope r
    (by norm_num : (0 : ℝ) < 1) hrcont.continuousOn
    (fun t _ => (hrdiff t).differentiableWithinAt)
  have hcderiv : deriv r c =
      inner ℝ (grad (phi c) - grad x) (y - x) - L * c * ‖y - x‖ ^ 2 :=
    (hrderiv c).deriv
  have hcnonpos : deriv r c ≤ 0 := by rw [hcderiv]; exact hnonpos hc.1
  rw [show (1 : ℝ) - 0 = 1 by norm_num, div_one, hr0, sub_zero] at hmc
  have hr1 : r 1 ≤ 0 := by linarith
  simp [r, g, phi] at hr1
  linarith

private theorem igahd_local_shifted_descent_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (L : ℝ) (hL : 0 < L)
    (hsupport : ∀ z y, f y ≥ f z + inner ℝ (grad z) (y - z))
    (hdesc : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) +
      (L / 2) * ‖y - x‖ ^ 2) (x y : H) :
    f y ≥ f x + inner ℝ (grad x) (y - x) +
      (1 / (2 * L)) * ‖grad y - grad x‖ ^ 2 := by
  let p : H := grad y - grad x
  let z : H := y - (1 / L) • p
  have hz : z - y = -(1 / L) • p := by simp [z]
  have hzx : z - x = (y - x) - (1 / L) • p := by simp [z]; module
  have hupper := hdesc y z
  have hlower := hsupport x z
  rw [hz] at hupper
  rw [hzx] at hlower
  have hnorm : ‖-(1 / L) • p‖ ^ 2 = (1 / L) ^ 2 * ‖p‖ ^ 2 := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL)]
    ring
  rw [hnorm] at hupper
  rw [inner_smul_right] at hupper
  rw [inner_sub_right, inner_smul_right] at hlower
  have hp : inner ℝ (grad y) p - inner ℝ (grad x) p = ‖p‖ ^ 2 := by
    dsimp [p]
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq _
  dsimp [p] at hp ⊢
  field_simp [ne_of_gt hL] at hupper hlower ⊢
  nlinarith

private theorem igahd_reinforced_descent_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H) (L s : ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hgrad : ∀ z y, f y ≥ f z + inner ℝ (grad z) (y - z)) (hL : 0 < L)
    (hlip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖) (hs : 0 < s ∧ s ≤ 1 / L) :
    ∀ x y, f (y - s • grad y) ≤ f x + inner ℝ (grad y) (y - x) -
      s / 2 * ‖grad y‖ ^ 2 - s / 2 * ‖grad x - grad y‖ ^ 2 := by
  have _ := hconvex
  intro x y
  have hdesc := igahd_local_descent_lemma f grad L hdiff hgrad hlip
  have hlower := igahd_local_shifted_descent_lower_bound f grad L hL hgrad hdesc
  have hLs : L * s ≤ 1 := by
    calc L * s ≤ L * (1 / L) := mul_le_mul_of_nonneg_left hs.2 hL.le
         _ = 1 := by field_simp
  have hstepRaw := hdesc y (y - s • grad y)
  have hstep : f (y - s • grad y) ≤ f y - s / 2 * ‖grad y‖ ^ 2 := by
    have hsub : y - s • grad y - y = -s • grad y := by module
    rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos hs.1] at hstepRaw
    nlinarith [sq_nonneg s, sq_nonneg ‖grad y‖]
  have hlowerYX := hlower y x
  have hbaseL : f y ≤ f x + inner ℝ (grad y) (y - x) -
      (1 / (2 * L)) * ‖grad x - grad y‖ ^ 2 := by
    have hxy : x - y = -(y - x) := by module
    rw [hxy, inner_neg_right] at hlowerYX
    linarith
  have hsHalf : s / 2 ≤ 1 / (2 * L) := by
    field_simp [ne_of_gt hL]
    nlinarith [hs.2]
  have hnorm : 0 ≤ ‖grad x - grad y‖ ^ 2 := sq_nonneg _
  have hcoef := mul_le_mul_of_nonneg_right hsHalf hnorm
  have hbase : f y ≤ f x + inner ℝ (grad y) (y - x) -
      s / 2 * ‖grad x - grad y‖ ^ 2 := by linarith
  linarith

private theorem igahd_time_identities_local (alpha : ℝ) (k : ℕ) (halpha : 3 ≤ alpha)
    (hk : 1 ≤ k) :
    let t : ℕ → ℝ := fun n => ((n : ℝ) - 1) / (alpha - 1)
    t k = 1 + t (k + 1) * (1 - alpha / (k : ℝ)) ∧
      t (k + 1) * (1 - 1 / (k : ℝ)) = t k ∧
      t (k + 1) ^ 2 - t (k + 1) - t k ^ 2 ≤ 0 := by
  dsimp
  have ha : 0 < alpha - 1 := by nlinarith
  have ha0 : alpha - 1 ≠ 0 := ne_of_gt ha
  have hk0 : (k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (by omega : 0 < k)
  constructor
  · push_cast
    field_simp [ha0, hk0]
    ring
  constructor
  · push_cast
    field_simp [ha0, hk0]
    ring
  · push_cast
    have hkreal : 0 ≤ (k : ℝ) := by positivity
    field_simp [ha0]
    nlinarith

private theorem igahd_velocity_increment_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (grad : H → H) (x y : ℕ → H) (xStar : H) (alpha beta s : ℝ)
    (hIGAHD : IsIGAHD alpha beta s grad x y) (halpha : 3 ≤ alpha)
    {k : ℕ} (hk : 1 ≤ k) :
    igahdVelocity alpha beta s grad x xStar (k + 1) -
      igahdVelocity alpha beta s grad x xStar k =
        (-s * ((k : ℝ) / (alpha - 1))) • grad (y k) := by
  have ha : 0 < alpha - 1 := by nlinarith
  have ha0 : alpha - 1 ≠ 0 := ne_of_gt ha
  have hk0 : (k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (by omega : 0 < k)
  rcases igahd_time_identities_local alpha k halpha hk with ⟨htrec, htshift, _⟩
  let T : ℝ := (k : ℝ) / (alpha - 1)
  let tk : ℝ := ((k : ℝ) - 1) / (alpha - 1)
  let b : ℝ := beta * Real.sqrt s
  have hrec : tk = 1 + T * (1 - alpha / (k : ℝ)) := by simpa [T, tk] using htrec
  have hshift : T * (1 - 1 / (k : ℝ)) = tk := by simpa [T, tk] using htshift
  have hA : 1 + T * (1 - alpha / (k : ℝ)) - tk = 0 := by rw [← hrec]; ring
  have hB : T * b - T * (b / (k : ℝ)) - tk * b = 0 := by
    calc
      T * b - T * (b / (k : ℝ)) - tk * b =
          (T * (1 - 1 / (k : ℝ)) - tk) * b := by field_simp [hk0]
      _ = 0 := by rw [hshift]; ring
  have hcast : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
  rw [igahdVelocity, igahdVelocity]
  unfold igahdTime
  rw [hcast]
  simp only [Nat.add_sub_cancel]
  change x k - xStar + T • (x (k + 1) - x k + b • grad (x k)) -
      (x (k - 1) - xStar + tk • (x k - x (k - 1) + b • grad (x (k - 1)))) =
        (-s * T) • grad (y k)
  calc
    _ = (1 + T * (1 - alpha / (k : ℝ)) - tk) • (x k - x (k - 1)) +
        (T * b - T * (b / (k : ℝ)) - tk * b) • grad (x (k - 1)) +
        T • (x (k + 1) - y k) := by
          rw [(hIGAHD k hk).1]
          module
    _ = T • (x (k + 1) - y k) := by rw [hA, hB]; module
    _ = (-s * T) • grad (y k) := by rw [(hIGAHD k hk).2]; module

private theorem igahd_kinetic_identity_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s a : ℝ) (hs : 0 < s) (ha : 0 ≤ a) (w v : H) :
    (2 * s)⁻¹ * ‖v‖ ^ 2 - (2 * s)⁻¹ * ‖v + (s * a) • w‖ ^ 2 =
      -(s / 2) * a ^ 2 * ‖w‖ ^ 2 - a * inner ℝ w v := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.le ha)]
  rw [real_inner_comm w v]
  field_simp [ne_of_gt hs]
  ring

private theorem igahd_young_local (eta u v : ℝ) (heta : 0 < eta) :
    2 * u * v ≤ eta * u ^ 2 + eta⁻¹ * v ^ 2 := by
  have hsqrt : 0 < Real.sqrt eta := Real.sqrt_pos.2 heta
  have hsq : 0 ≤ (Real.sqrt eta * u - v / Real.sqrt eta) ^ 2 := sq_nonneg _
  have hidentity : eta * u ^ 2 + eta⁻¹ * v ^ 2 - 2 * u * v =
      (Real.sqrt eta * u - v / Real.sqrt eta) ^ 2 := by
    field_simp [ne_of_gt hsqrt]
    rw [Real.sq_sqrt heta.le]
    ring
  linarith

private theorem igahd_quadratic_lower_local (s b eta t u v q : ℝ)
    (hs : 0 < s) (hb : 0 ≤ b) (ht : 0 ≤ t) (heta : 0 < eta)
    (hcross : -u * v ≤ q) :
    (s / 2) * t * u ^ 2 + (s / 2) * (t ^ 2 - t) * v ^ 2 +
        b * t ^ 2 * (u ^ 2 + q) ≥
      (s * t / 2 + b * (2 - eta) * t ^ 2 / 2) * u ^ 2 +
        (t / 2) * ((s - b / eta) * t - s) * v ^ 2 := by
  have hyoung := igahd_young_local eta u v heta
  have hfac : 0 ≤ b * t ^ 2 / 2 := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hyoung hfac
  have hq := mul_le_mul_of_nonneg_left hcross (by positivity : 0 ≤ b * t ^ 2)
  have heta0 : eta ≠ 0 := ne_of_gt heta
  field_simp [heta0] at hscaled ⊢
  nlinarith

private theorem igahd_quadratic_vector_lower_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s b eta t : ℝ) (gY gX : H) (hs : 0 < s) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (heta : 0 < eta) :
    (s / 2) * t * ‖gY‖ ^ 2 + (s / 2) * (t ^ 2 - t) * ‖gX - gY‖ ^ 2 +
        b * t ^ 2 * inner ℝ gY gX ≥
      (s * t / 2 + b * (2 - eta) * t ^ 2 / 2) * ‖gY‖ ^ 2 +
        (t / 2) * ((s - b / eta) * t - s) * ‖gX - gY‖ ^ 2 := by
  let d := gX - gY
  have hinter : -‖gY‖ * ‖d‖ ≤ inner ℝ gY d := by
    have hcs := real_inner_le_norm (-gY) d
    rw [inner_neg_left, norm_neg] at hcs
    linarith
  have hscalar := igahd_quadratic_lower_local s b eta t ‖gY‖ ‖d‖
    (inner ℝ gY d) hs hb ht heta hinter
  rw [show gX = gY + d by dsimp [d]; module, inner_add_right,
    real_inner_self_eq_norm_sq]
  have hsub : gY + d - gY = d := by module
  rw [hsub]
  exact hscalar

private theorem igahd_eventual_telescope_local (E q : ℕ → ℝ) (K N : ℕ)
    (hstep : ∀ k, K ≤ k → E (k + 1) + q k ≤ E k) (hKN : K ≤ N) :
    E (N + 1) + ∑ k ∈ Finset.Icc K N, q k ≤ E K := by
  induction N, hKN using Nat.le_induction with
  | base => simpa using hstep K le_rfl
  | succ N hKN ih =>
      have hnext := hstep (N + 1) (by omega)
      rw [Finset.sum_Icc_succ_top (by omega : K ≤ N + 1)] at ⊢
      linarith

private theorem igahd_range_sum_le_of_Icc_tail_local {u : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (K : ℕ) (Btail : ℝ)
    (htail : ∀ N, K ≤ N → (∑ k ∈ Finset.Icc K N, u k) ≤ Btail) :
    ∃ B : ℝ, ∀ N, (∑ k ∈ Finset.range N, u k) ≤ B := by
  refine ⟨(∑ k ∈ Finset.range K, u k) + max Btail 0, ?_⟩
  intro N
  by_cases hNK : N ≤ K
  · have hsplit := Finset.sum_range_add_sum_Ico u hNK
    have hnonneg : 0 ≤ ∑ k ∈ Finset.Ico N K, u k := Finset.sum_nonneg fun k _ => hu k
    have hprefix : (∑ k ∈ Finset.range N, u k) ≤ ∑ k ∈ Finset.range K, u k := by linarith
    exact le_trans hprefix (by linarith [le_max_right Btail 0])
  · have hKN : K < N := Nat.lt_of_not_ge hNK
    have hKpred : K ≤ N - 1 := by omega
    have hsplit := Finset.sum_range_add_sum_Ico u (le_of_lt hKN)
    have hsets : Finset.Ico K N = Finset.Icc K (N - 1) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [← hsplit, hsets]
    have htail' := htail (N - 1) hKpred
    linarith [le_max_left Btail 0]

private theorem igahd_convex_support_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgradient : ∀ z, HasGradientAt f (grad z) z) (z w : H) :
    f w ≥ f z + inner ℝ (grad z) (w - z) := by
  let phi : ℝ → ℝ := f ∘ AffineMap.lineMap z w
  have hphi_convex : ConvexOn ℝ Set.univ phi := by
    simpa [phi] using hconvex.comp_affineMap (AffineMap.lineMap z w)
  have hpath : HasDerivAt (fun t : ℝ => z + t • (w - z)) (w - z) 0 := by
    convert (hasDerivAt_const (𝕜 := ℝ) 0 z).add
      ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const (w - z)) using 1
    simp
  have houter : HasFDerivAt f (InnerProductSpace.toDual ℝ H (grad z))
      ((fun t : ℝ => z + t • (w - z)) 0) := by
    simpa using (hgradient z).hasFDerivAt
  have hphi_deriv : HasDerivAt phi (inner ℝ (grad z) (w - z)) 0 := by
    simpa [phi, Function.comp_def, AffineMap.lineMap_apply, add_comm, one_smul,
      add_zero, InnerProductSpace.toDual_apply_apply] using
      HasFDerivAt.comp_hasDerivAt 0 houter hpath
  have hslope := hphi_convex.le_slope_of_hasDerivAt
    (by simp) (by simp) zero_lt_one hphi_deriv
  have hbound : inner ℝ (grad z) (w - z) ≤ f w - f z := by
    simpa [phi, slope, Function.comp_def, AffineMap.lineMap_apply, zero_smul,
      one_smul, zero_add, add_zero] using hslope
  linarith

theorem igahd_convergence_positive_L {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (grad : H → H) (L alpha beta s : ℝ) (x y : ℕ → H) (xStar : H)
    (hProblem : IsConvexSmoothMinimization f grad L xStar)
    (hIGAHD : IsIGAHD alpha beta s grad x y) (halpha : 3 ≤ alpha) (hbeta : 0 ≤ beta)
    (hbetas : beta < 2 * Real.sqrt s) (hsL : s * L ≤ 1) (hLpos : 0 < L) :
    IGAHDConvergenceConclusion f grad alpha beta s x y xStar := by
  rcases hProblem with ⟨hconvex, hgradient, ⟨hLnonneg, hlip⟩, hmin⟩
  have hs : s ≤ 1 / L := igahd_hs_le_one_div_L hLpos hsL
  have hspos : 0 < s := igahd_s_pos hbeta hbetas
  have hbeta' : 0 ≤ beta ∧ beta < 2 * Real.sqrt s := ⟨hbeta, hbetas⟩
  have hdiff : Differentiable ℝ f := fun z => (hgradient z).differentiableAt
  have hgap (k : ℕ) : 0 ≤ f (x k) - f xStar := sub_nonneg.mpr (hmin _)
  have hgradStar : grad xStar = 0 :=
    igahd_minimizer_grad_eq_zero f grad xStar (hgradient xStar) hmin
  have hsupport (z w : H) : f w ≥ f z + inner ℝ (grad z) (w - z) :=
    igahd_convex_support_local f grad hconvex hgradient z w
  have hdescent_x (k : ℕ) (hk : 1 ≤ k) :
      f (x (k + 1)) ≤ f (x k) + inner ℝ (grad (y k)) (y k - x k) -
        s / 2 * ‖grad (y k)‖ ^ 2 - s / 2 * ‖grad (x k) - grad (y k)‖ ^ 2 := by
    simpa only [(hIGAHD k hk).2] using
      (igahd_reinforced_descent_local f grad L s hconvex hdiff hsupport hLpos hlip
        ⟨hspos, hs⟩ (x k) (y k))
  have hdescent_star (k : ℕ) (hk : 1 ≤ k) :
      f (x (k + 1)) ≤ f xStar + inner ℝ (grad (y k)) (y k - xStar) -
        s / 2 * ‖grad (y k)‖ ^ 2 - s / 2 * ‖grad (y k)‖ ^ 2 := by
    have hdescent := igahd_reinforced_descent_local f grad L s hconvex hdiff hsupport
      hLpos hlip ⟨hspos, hs⟩ xStar (y k)
    rw [hgradStar] at hdescent
    simpa only [zero_sub, norm_neg, (hIGAHD k hk).2] using hdescent
  have hweighted_value (k : ℕ) (hk : 1 ≤ k)
      (hT : 1 ≤ ((k : ℝ) / (alpha - 1))) :
      ((k : ℝ) / (alpha - 1)) ^ 2 * (f (x (k + 1)) - f xStar) ≤
        (((k : ℝ) - 1) / (alpha - 1)) ^ 2 * (f (x k) - f xStar) +
          (((k : ℝ) / (alpha - 1)) ^ 2 - (k : ℝ) / (alpha - 1) -
            (((k : ℝ) - 1) / (alpha - 1)) ^ 2) * (f (x k) - f xStar) +
          ((k : ℝ) / (alpha - 1)) * inner ℝ (grad (y k))
            ((((k : ℝ) / (alpha - 1)) - 1) • (y k - x k) + (y k - xStar)) -
          (s / 2) * ((k : ℝ) / (alpha - 1)) ^ 2 * ‖grad (y k)‖ ^ 2 -
          (s / 2) * (((k : ℝ) / (alpha - 1)) ^ 2 - (k : ℝ) / (alpha - 1)) *
            ‖grad (x k) - grad (y k)‖ ^ 2 -
          (s / 2) * ((k : ℝ) / (alpha - 1)) * ‖grad (y k)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hdescent_x k hk)
      (show 0 ≤ (k : ℝ) / (alpha - 1) - 1 by linarith)
    have hadd := add_le_add hmul (hdescent_star k hk)
    rw [inner_add_right, real_inner_smul_right]
    nlinarith
  have henergy_step (k : ℕ) (hk : 1 ≤ k)
      (hT : 1 ≤ ((k : ℝ) / (alpha - 1))) :
      igahdEnergy alpha beta s f grad x xStar (k + 1) +
        ((((k : ℝ) - 1) / (alpha - 1)) ^ 2 - ((k : ℝ) / (alpha - 1)) ^ 2 +
          (k : ℝ) / (alpha - 1)) * (f (x k) - f xStar) +
        (s / 2) * ((k : ℝ) / (alpha - 1)) * ‖grad (y k)‖ ^ 2 +
        (s / 2) * (((k : ℝ) / (alpha - 1)) ^ 2 - (k : ℝ) / (alpha - 1)) *
          ‖grad (x k) - grad (y k)‖ ^ 2 +
        beta * Real.sqrt s * ((k : ℝ) / (alpha - 1)) ^ 2 *
          inner ℝ (grad (y k)) (grad (x k)) ≤
        igahdEnergy alpha beta s f grad x xStar k := by
    have hw := hweighted_value k hk hT
    have hv := igahd_velocity_increment_local grad x y xStar alpha beta s hIGAHD halpha hk
    let T : ℝ := (k : ℝ) / (alpha - 1)
    let Vn : H := x k - xStar + T •
      (x (k + 1) - x k + (beta * Real.sqrt s) • grad (x k))
    let V : H := x (k - 1) - xStar + (((k : ℝ) - 1) / (alpha - 1)) •
      (x k - x (k - 1) + (beta * Real.sqrt s) • grad (x (k - 1)))
    have hV : V = Vn + (s * T) • grad (y k) := by
      dsimp [V, Vn, T]
      have hvs : Vn - V = -(s * ((k : ℝ) / (alpha - 1))) • grad (y k) := by
        simpa [igahdVelocity, igahdTime, Vn, V, T, neg_mul] using hv
      calc
        V = Vn - (Vn - V) := by abel
        _ = Vn + (s * ((k : ℝ) / (alpha - 1))) • grad (y k) := by rw [hvs]; module
    have hkin : (2 * s)⁻¹ * ‖Vn‖ ^ 2 - (2 * s)⁻¹ * ‖V‖ ^ 2 =
        -(s / 2) * T ^ 2 * ‖grad (y k)‖ ^ 2 - T * inner ℝ (grad (y k)) Vn := by
      rw [hV]
      exact igahd_kinetic_identity_local s T hspos (by linarith) (grad (y k)) Vn
    have hvec :
        (((k : ℝ) / (alpha - 1)) - 1) • (y k - x k) + (y k - xStar) =
          Vn - ((k : ℝ) / (alpha - 1)) • ((beta * Real.sqrt s) • grad (x k)) +
            (s * ((k : ℝ) / (alpha - 1))) • grad (y k) := by
      dsimp [Vn]
      rw [(hIGAHD k hk).2]
      module
    rw [hvec, inner_add_right, inner_sub_right] at hw
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at hw
    dsimp [Vn] at hw
    dsimp [T] at hkin
    unfold igahdEnergy
    have hcast : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
    simp only [igahdTime, hcast]
    dsimp [T, Vn, V] at hkin
    rw [inv_eq_one_div] at hkin
    simp only [igahdVelocity, igahdTime, hcast]
    simp only [Nat.add_sub_cancel]
    nlinarith
  have halpha1 : 0 < alpha - 1 := by nlinarith
  obtain ⟨K0, hK0⟩ := exists_nat_ge (alpha - 1)
  let Ktime : ℕ := max 1 K0
  have htime_large (k : ℕ) (hk : Ktime ≤ k) :
      1 ≤ k ∧ 1 ≤ (k : ℝ) / (alpha - 1) := by
    have hk1 : 1 ≤ k := le_trans (Nat.le_max_left _ _) hk
    have hcast : alpha - 1 ≤ (k : ℝ) := by
      exact le_trans hK0 (by exact_mod_cast (le_trans (Nat.le_max_right _ _) hk))
    refine ⟨hk1, ?_⟩
    exact (le_div_iff₀ halpha1).2 (by linarith)
  let E : ℕ → ℝ := fun k => igahdEnergy alpha beta s f grad x xStar k
  let T : ℕ → ℝ := fun k => (k : ℝ) / (alpha - 1)
  let Q : ℕ → ℝ := fun k =>
    (s / 2) * T k * ‖grad (y k)‖ ^ 2 +
      (s / 2) * (T k ^ 2 - T k) * ‖grad (x k) - grad (y k)‖ ^ 2 +
      beta * Real.sqrt s * T k ^ 2 * inner ℝ (grad (y k)) (grad (x k))
  have hQnonneg : ∃ K : ℕ, Ktime ≤ K ∧ ∀ k, K ≤ k → 0 ≤ Q k := by
    rcases hbeta.eq_or_lt with rfl | hbetaPos
    · refine ⟨Ktime, le_rfl, ?_⟩
      intro k hk
      have ht := (htime_large k hk).2
      have hsq : 0 ≤ T k ^ 2 - T k := by nlinarith
      dsimp [Q]
      simp only [zero_mul, add_zero]
      positivity
    · let b : ℝ := beta * Real.sqrt s
      let eta : ℝ := 1 + b / (2 * s)
      have hb : 0 < b := mul_pos hbetaPos (Real.sqrt_pos.2 hspos)
      have hb_lt : b < 2 * s := by
        dsimp [b]
        have hsqrt := Real.sq_sqrt hspos.le
        nlinarith [mul_lt_mul_of_pos_right hbetas (Real.sqrt_pos.2 hspos)]
      have heta : 0 < eta := by
        dsimp [eta]
        have : 0 < b / (2 * s) := div_pos hb (by positivity)
        linarith
      have heta_lt : eta < 2 := by
        dsimp [eta]
        have h2s : 0 < 2 * s := by positivity
        have hdiv : b / (2 * s) < 1 := (div_lt_iff₀ h2s).2 (by linarith)
        linarith
      have hd : 0 < s - b / eta := by
        have heta0 : eta ≠ 0 := ne_of_gt heta
        dsimp [eta] at heta heta_lt ⊢
        field_simp [heta0, ne_of_gt hspos]
        nlinarith [hb_lt]
      obtain ⟨K1, hK1⟩ := exists_nat_ge (2 * s * (alpha - 1) / (s - b / eta))
      let K : ℕ := max Ktime K1
      refine ⟨K, Nat.le_max_left _ _, ?_⟩
      intro k hk
      have hkT : Ktime ≤ k := le_trans (Nat.le_max_left _ _) hk
      have hk1 : 1 ≤ k := (htime_large k hkT).1
      have ht : 1 ≤ T k := (htime_large k hkT).2
      have hkbound : 2 * s * (alpha - 1) / (s - b / eta) ≤ (k : ℝ) := by
        exact le_trans hK1 (by exact_mod_cast (le_trans (Nat.le_max_right _ _) hk))
      have hcoef : 0 ≤ (s - b / eta) * T k - s := by
        have hbound' : 2 * s * (alpha - 1) ≤ (k : ℝ) * (s - b / eta) :=
          (div_le_iff₀ hd).mp hkbound
        have hh : s ≤ (s - b / eta) * ((k : ℝ) / (alpha - 1)) := by
          rw [show (s - b / eta) * ((k : ℝ) / (alpha - 1)) =
            ((s - b / eta) * (k : ℝ)) / (alpha - 1) by ring]
          apply (le_div_iff₀ halpha1).2
          nlinarith [hbound']
        dsimp [T]
        linarith
      have hfirst : 0 ≤ s * T k / 2 + b * (2 - eta) * T k ^ 2 / 2 := by
        have : 0 ≤ 2 - eta := by linarith
        positivity
      have hsecond : 0 ≤ (T k / 2) * ((s - b / eta) * T k - s) := by positivity
      have hquad := igahd_quadratic_vector_lower_local s b eta (T k)
        (grad (y k)) (grad (x k)) hspos hb.le (by linarith) heta
      dsimp [b] at hquad
      dsimp [Q]
      linarith [hquad, mul_nonneg hfirst (sq_nonneg ‖grad (y k)‖),
        mul_nonneg hsecond (sq_nonneg ‖grad (x k) - grad (y k)‖)]
  rcases hQnonneg with ⟨K, hKtime, hQ⟩
  have hKone : 1 ≤ K := le_trans (Nat.le_max_left 1 K0) hKtime
  have hEnergyStep : ∀ k, K ≤ k → E (k + 1) ≤ E k := by
    intro k hk
    have hk1 : 1 ≤ k := (htime_large k (le_trans hKtime hk)).1
    have ht : 1 ≤ T k := (htime_large k (le_trans hKtime hk)).2
    have hD : 0 ≤ (((k : ℝ) - 1) / (alpha - 1)) ^ 2 - T k ^ 2 + T k := by
      rcases igahd_time_identities_local alpha k halpha hk1 with ⟨_, _, htime⟩
      have htime' : T k ^ 2 - T k - (((k : ℝ) - 1) / (alpha - 1)) ^ 2 ≤ 0 := by
        simpa [T] using htime
      linarith [htime']
    have hstep := henergy_step k hk1 (by simpa [T] using ht)
    change E (k + 1) ≤ E k
    dsimp [E]
    dsimp [Q] at hQ
    have hprod := mul_nonneg hD (hgap k)
    linarith [hQ k hk]
  have hEnergyDec : ∀ {i j : ℕ}, K ≤ i → i ≤ j → E j ≤ E i := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (hEnergyStep j (le_trans hi hij)).trans ih
  have hEnergy : ∃ K : ℕ, ∀ {i j : ℕ}, K ≤ i → i ≤ j → E j ≤ E i := ⟨K, hEnergyDec⟩
  have hE_nonneg (k : ℕ) : 0 ≤ E k := by
    dsimp [E, igahdEnergy]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (hgap k))
      (mul_nonneg (by positivity) (sq_nonneg _))
  have hweighted (k : ℕ) (hk : K ≤ k) :
      (((k : ℝ) - 1) / (alpha - 1)) ^ 2 * (f (x k) - f xStar) ≤ E K := by
    have hmono := hEnergyDec (i := K) (j := k) le_rfl hk
    have hkin : 0 ≤ (1 / (2 * s)) * ‖igahdVelocity alpha beta s grad x xStar k‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    change (((k : ℝ) - 1) / (alpha - 1)) ^ 2 * (f (x k) - f xStar) +
        (1 / (2 * s)) * ‖igahdVelocity alpha beta s grad x xStar k‖ ^ 2 ≤ E K at hmono
    nlinarith
  let Krate : ℕ := max K 2
  let C : ℝ := 4 * (alpha - 1) ^ 2 * E K
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hE_nonneg K)
  have hRate : ∀ k : ℕ, (Krate : ℝ) ≤ k → f (x k) - f xStar ≤ C / (k : ℝ) ^ 2 := by
    intro k hk
    have hkK : K ≤ k := le_trans (Nat.le_max_left _ _) (by exact_mod_cast hk)
    have hk2 : 2 ≤ k := le_trans (Nat.le_max_right _ _) (by exact_mod_cast hk)
    have hksq : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - 1) ^ 2 := by
      have : 2 ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    have hw := hweighted k hkK
    have hkpos : 0 < (k : ℝ) ^ 2 := by positivity
    dsimp [C]
    apply (le_div_iff₀ hkpos).2
    field_simp [ne_of_gt halpha1] at hw
    nlinarith
  refine ⟨?_, ⟨Krate, C, hC, hRate⟩, ?_⟩
  · simpa [E] using hEnergy
  intro hbetaPos
  have hb : ComparativeSupport.IsIGAHD alpha beta s f x y :=
    Comparative2024.igahd_bridge hgradient hIGAHD hspos.le
  have hl : LipschitzWith L.toNNReal grad := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    simpa [dist_eq_norm, Real.toNNReal_of_nonneg hLnonneg] using hlip u v
  have hm : IsMinOn f Set.univ xStar := fun u _ => hmin u
  have rates := ComparativeSupport.igahd_rates alpha beta s L f grad x y xStar hconvex
    (fun u => (hgradient u).hasFDerivAt) hl hm hb halpha ⟨hbetaPos,hbetas⟩ hLnonneg hsL
  exact ⟨rates.2.2.1,rates.2.2.2.1⟩


/-- The theorem also covers zero Lipschitz constants: 1/s is a positive
admissible Lipschitz bound whenever s*L ≤ 1. -/
theorem igahd_convergence_theorem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (g : H → H) (L a b s : ℝ) (x y : ℕ → H) (z : H)
    (hp : IsConvexSmoothMinimization f g L z) (hx : IsIGAHD a b s g x y)
    (ha : 3 ≤ a) (hb : 0 ≤ b) (hbs : b < 2*Real.sqrt s) (hsL : s*L ≤ 1) :
    IGAHDConvergenceConclusion f g a b s x y z := by
  have hs : 0 < s := Real.sqrt_pos.mp (by linarith : 0 < Real.sqrt s)
  have hLbound : L ≤ 1/s := (le_div_iff₀ hs).2 (by nlinarith)
  have hp' : IsConvexSmoothMinimization f g (1/s) z := by
    refine ⟨hp.1,hp.2.1,⟨by positivity,?_⟩,hp.2.2.2⟩
    intro u v
    exact (hp.2.2.1.2 u v).trans (mul_le_mul_of_nonneg_right hLbound (norm_nonneg _))
  exact igahd_convergence_positive_L f g (1/s) a b s x y z hp' hx ha hb hbs
    (by rw [one_div,mul_inv_cancel₀ (ne_of_gt hs)]) (by positivity)
