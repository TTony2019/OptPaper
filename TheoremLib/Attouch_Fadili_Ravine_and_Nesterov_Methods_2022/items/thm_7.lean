import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.def_3
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.algo_4
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.def_4
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.algo_5
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_thm_4
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_3

open Filter
open scoped Topology

private theorem rapg_step_eq_prox {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H)
    (s : ℝ) (hs : 0 < s) (prox : H → H)
    (hprox : ∀ u, prox u ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs u) (y : H) :
    y - s • forwardBackwardResidual A s hs prox hprox y =
      prox (y - s • A.grad y) := by
  rw [forwardBackwardResidual, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  abel

private theorem rapg_fista_bridge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H)
    (α s : ℝ) (w y : ℕ → H) (hs : 0 < s) (hα : 3 ≤ α)
    (hRAPG : IsRAPG A α s y w hs) :
    ∃ x : ℕ → H, (∀ k, x (k + 1) = w k) ∧
      IsGeneralizedFISTA A α s x y hs := by
  obtain ⟨prox, hprox, hsteps⟩ := hRAPG
  -- Solve the first extrapolation equation for x 0 using 1 - α ≠ 0.
  let initial : H := w 0 - (1 - α)⁻¹ • (y 1 - w 0)
  let x : ℕ → H := fun n => if n = 0 then initial else w (n - 1)
  have hxw (k : ℕ) : x (k + 1) = w k := by simp [x]
  refine ⟨x, hxw, ?_⟩
  intro k hk
  constructor
  · by_cases hk_one : k = 1
    · subst k
      have hne : 1 - α ≠ 0 := by linarith
      simp only [Nat.cast_one, div_one, Nat.sub_self, hxw 0,
        show x 0 = initial by simp [x], initial]
      rw [show w 0 - (w 0 - (1 - α)⁻¹ • (y 1 - w 0)) =
        (1 - α)⁻¹ • (y 1 - w 0) by abel, smul_smul, mul_inv_cancel₀ hne, one_smul]
      abel
    · have hprev := (hsteps (k - 1) (by omega)).2
      have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
      rw [hsub] at hprev
      simpa [x, show k ≠ 0 by omega, show k - 1 ≠ 0 by omega,
        show k - 1 - 1 = k - 2 by omega] using hprev
  · rw [hxw, (hsteps k hk).1, rapg_step_eq_prox A s hs prox hprox]
    exact hprox _

/-- On the eventual tail where the RAPG momentum coefficient has norm at most
one, the forward-backward residual is controlled by two FISTA increments. -/
private theorem rapg_residual_le_fista_increments {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (α s : ℝ) (T : H → H)
    (w y x : ℕ → H) (hs : 0 < s) (hα : 3 ≤ α)
    (hstep : ∀ k : ℕ, 1 ≤ k → w k = y k - s • T (y k))
    (hmomentum : ∀ k : ℕ, 1 ≤ k →
      y (k + 1) = w k + (1 - α / ((k + 1 : ℕ) : ℝ)) • (w k - w (k - 1)))
    (hxw : ∀ k, x (k + 1) = w k) :
    ∀ᶠ k in Filter.atTop, ‖T (y k)‖ ≤
      (1 / s) * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (α / 2)
  filter_upwards [Filter.eventually_ge_atTop (max 2 N)] with k hk
  have hk_two : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk_one : 1 ≤ k := by omega
  have hk_prev : 1 ≤ k - 1 := by omega
  have hkN : N ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : 0 < (k : ℝ) := by positivity
  have hαk : α ≤ 2 * (k : ℝ) := by
    have : α / 2 ≤ (k : ℝ) := le_trans hN (by exact_mod_cast hkN)
    linarith
  have hratio0 : 0 ≤ α / (k : ℝ) := div_nonneg (by linarith) hkpos.le
  have hratio2 : α / (k : ℝ) ≤ 2 :=
    (div_le_iff₀ hkpos).2 (by simpa [mul_comm] using hαk)
  have hcoeff : |1 - α / (k : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hstep_k := hstep k hk_one
  have hT : T (y k) = (1 / s) • (y k - w k) := by
    have hsne : s ≠ 0 := ne_of_gt hs
    calc
      T (y k) = 1 • T (y k) := (one_smul ℝ _).symm
      _ = ((1 / s) * s) • T (y k) := by rw [div_mul_cancel₀ _ hsne]
      _ = (1 / s) • (s • T (y k)) := by rw [mul_smul]
      _ = (1 / s) • (y k - w k) := by rw [hstep_k]; abel
  have hmomentum := hmomentum (k - 1) hk_prev
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk_one
  rw [hsub] at hmomentum
  have htail : ‖y k - w (k - 1)‖ ≤ ‖w (k - 1) - w (k - 2)‖ := by
    rw [show y k - w (k - 1) = (1 - α / (k : ℝ)) •
        (w (k - 1) - w (k - 2)) by rw [hmomentum]; abel,
      norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  have hsplit : ‖y k - w k‖ ≤ ‖w k - w (k - 1)‖ +
      ‖w (k - 1) - w (k - 2)‖ := by
    calc
      ‖y k - w k‖ = ‖w k - y k‖ := norm_sub_rev _ _
      _ = ‖(w k - w (k - 1)) + (w (k - 1) - y k)‖ := by
        congr 1 <;> abel
      _ ≤ ‖w k - w (k - 1)‖ + ‖w (k - 1) - y k‖ := norm_add_le _ _
      _ = ‖w k - w (k - 1)‖ + ‖y k - w (k - 1)‖ := by
        congr 1
        exact norm_sub_rev _ _
      _ ≤ ‖w k - w (k - 1)‖ + ‖w (k - 1) - w (k - 2)‖ :=
        add_le_add_right htail _
  rw [hT, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / s)]
  gcongr
  have hkm1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_one
  have hkm2 : k - 2 + 1 = k - 1 := by omega
  rw [← hxw k, ← hxw (k - 1), ← hxw (k - 2)] at hsplit
  rw [← hxw k]
  simpa [hkm1, hkm2] using hsplit

/- The scalar part of the Chambolle--Dossal Lyapunov calculation. -/
private theorem generalized_fista_time_scale_identities_local (α : ℝ) (hα : 3 ≤ α)
    (k : ℕ) (hk : 1 ≤ k) :
    let t : ℕ → ℝ := fun n => ((n : ℝ) - 1) / (α - 1)
    0 < t (k + 1) ∧
      t (k + 1) * (1 - α / (k : ℝ)) = t k - 1 ∧
      t k ^ 2 - t (k + 1) * (t (k + 1) - 1) =
        ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2 ∧
      t (k + 1) * (t (k + 1) - 1) ≤ t k ^ 2 := by
  dsimp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hden : 0 < α - 1 := by linarith
  have hden_ne : α - 1 ≠ 0 := ne_of_gt hden
  have hsucc : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by norm_num
  constructor
  · rw [hsucc]
    exact div_pos hk0 hden
  constructor
  · rw [hsucc]
    field_simp [hden_ne]
    ring
  constructor
  · rw [hsucc]
    field_simp [hden_ne]
    ring
  · rw [hsucc, ← sub_nonneg]
    have hid : (((k : ℝ) - 1) / (α - 1)) ^ 2 -
        ((k : ℝ) / (α - 1)) * ((k : ℝ) / (α - 1) - 1) =
        ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2 := by
      field_simp [hden_ne]
      ring
    rw [hid]
    exact div_nonneg (by nlinarith) (sq_nonneg _)

/- The recurrence-specific coordinate identities in the Lyapunov energy. -/
private theorem generalized_fista_energy_coordinates_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) (α s : ℝ) (x y : ℕ → H) (xStar : H)
    (hs : 0 < s) (hFISTA : IsGeneralizedFISTA A α s x y hs)
    (hα : 3 ≤ α) (k : ℕ) (hk : 1 ≤ k) :
    let t : ℝ := (((k + 1 : ℕ) : ℝ) - 1) / (α - 1)
    let r : ℝ := ((k : ℝ) - 1) / (α - 1)
    let z : H := (1 - 1 / t) • x k + (1 / t) • xStar
    let uOld : H := x (k - 1) - xStar + r • (x k - x (k - 1))
    let uNext : H := x k - xStar + t • (x (k + 1) - x k)
    t • (z - y k) = -uOld ∧ t • (z - x (k + 1)) = -uNext := by
  have htime := generalized_fista_time_scale_identities_local α hα k hk
  dsimp at htime
  rcases htime with ⟨ht, hmomentum, _, _⟩
  let t : ℝ := (((k + 1 : ℕ) : ℝ) - 1) / (α - 1)
  let r : ℝ := ((k : ℝ) - 1) / (α - 1)
  let uOld : H := x (k - 1) - xStar + r • (x k - x (k - 1))
  let uNext : H := x k - xStar + t • (x (k + 1) - x k)
  have htpos : 0 < t := by simpa [t] using ht
  have htne : t ≠ 0 := ne_of_gt htpos
  have hmomentum' : t * (1 - α / (k : ℝ)) = r - 1 := by
    simpa [t, r] using hmomentum
  let z : H := (1 - 1 / t) • x k + (1 / t) • xStar
  have hzOld : t • (z - y k) = -uOld := by
    rw [(hFISTA k hk).1]
    dsimp [z, uOld]
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_add, smul_smul]
    rw [hmomentum']
    field_simp [htne]
    module
  have hzNext : t • (z - x (k + 1)) = -uNext := by
    dsimp [z, uNext]
    rw [smul_sub, smul_add, smul_smul, smul_smul]
    field_simp [htne]
    module
  exact ⟨hzOld, hzNext⟩

/- Convex combinations of finite composite-objective points are finite. -/
private theorem generalized_fista_theta_segment_lt_top_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) (p z : H) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hpTop : A.theta p < ⊤) (hzTop : A.theta z < ⊤) :
    A.theta (a • p + b • z) < ⊤ := by
  let q : H := a • p + b • z
  have hgpTop : A.g p < ⊤ := by
    rw [A.theta_eq] at hpTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hpTop
    simp at hpTop
  have hgzTop : A.g z < ⊤ := by
    rw [A.theta_eq] at hzTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hzTop
    simp at hzTop
  have hconv := A.g_convex p z a b ha hb hab
  have hmul_p_top : (a : EReal) * A.g p ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge ha) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgpTop) h.2
  have hmul_z_top : (b : EReal) * A.g z ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge hb) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgzTop) h.2
  have hgqTop : A.g q ≠ ⊤ := by
    apply ne_top_of_le_ne_top (EReal.add_ne_top hmul_p_top hmul_z_top)
    simpa [q] using hconv
  rw [A.theta_eq]
  exact EReal.add_lt_top (by simp) hgqTop

/-- The ordered-real endpoint argument used to upgrade strong convexity on
segments to the full proximal comparison.  It is kept local because the
corresponding result in `ext_thm_4` is private. -/
private lemma strong_proximal_endpoint_of_segment_bounds_local {Fp Fz D : ℝ}
    (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → Fp ≤ Fz - (1 - t) * D) :
    Fp + D ≤ Fz := by
  by_contra hnot
  have hlt : Fz < Fp + D := lt_of_not_ge hnot
  let δ : ℝ := Fp + D - Fz
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hden : 0 < 2 * (D + 1) := by nlinarith
  let t : ℝ := min (1 / 2) (δ / (2 * (D + 1)))
  have ht_pos : 0 < t := by
    dsimp [t]
    exact lt_min (by norm_num) (div_pos hδ hden)
  have ht_le_one : t ≤ 1 := by
    dsimp [t]
    exact le_trans (min_le_left _ _) (by norm_num)
  have ht_bound : t ≤ δ / (2 * (D + 1)) := by
    dsimp [t]
    exact min_le_right _ _
  have hratio : D / (2 * (D + 1)) < 1 := by
    apply (div_lt_one₀ hden).2
    nlinarith
  have hmul : t * D < δ := by
    have hscaled : t * D ≤ (δ / (2 * (D + 1))) * D :=
      mul_le_mul_of_nonneg_right ht_bound hD
    have hstrict : (δ / (2 * (D + 1))) * D < δ := by
      rw [div_mul_eq_mul_div]
      have hscaled_ratio := mul_lt_mul_of_pos_left hratio hδ
      field_simp [ne_of_gt hden] at hscaled_ratio ⊢
      nlinarith
    exact lt_of_le_of_lt hscaled hstrict
  have hsegment := h t ht_pos ht_le_one
  have hcontra : Fz - (1 - t) * D < Fp := by
    dsimp [δ] at hmul
    nlinarith
  linarith

/-- The quadratic proximal term is strongly convex along affine segments.
This local form is the algebraic component of the finite-value proximal
comparison used in the boundary `α = 3` energy estimate. -/
private theorem generalized_fista_proximal_quadratic_interpolation_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u p z : H) (t : ℝ) :
    ‖u - ((1 - t) • p + t • z)‖ ^ 2 =
      (1 - t) * ‖u - p‖ ^ 2 + t * ‖u - z‖ ^ 2 -
        t * (1 - t) * ‖p - z‖ ^ 2 := by
  have hpoint : (1 - t) • p + t • z = p + t • (z - p) := by module
  rw [hpoint]
  have hsub : u - (p + t • (z - p)) = (u - p) - t • (z - p) := by abel
  rw [hsub, norm_sub_sq_real]
  have hnormsmul : ‖t • (z - p)‖ ^ 2 = t ^ 2 * ‖z - p‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      (|t| * ‖z - p‖) ^ 2 = |t| ^ 2 * ‖z - p‖ ^ 2 := by ring
      _ = t ^ 2 * ‖z - p‖ ^ 2 := by rw [sq_abs]
  rw [hnormsmul, real_inner_smul_right]
  have huz : u - z = (u - p) - (z - p) := by abel
  have hnormuz : ‖u - z‖ ^ 2 = ‖u - p‖ ^ 2 -
      2 * inner ℝ (u - p) (z - p) + ‖z - p‖ ^ 2 := by
    rw [huz, norm_sub_sq_real]
  have hnormpz : ‖p - z‖ ^ 2 = ‖z - p‖ ^ 2 := by rw [norm_sub_rev]
  rw [hnormuz, hnormpz]
  ring

/-- A convex segment between finite comparison points has a finite nonsmooth
value.  This packages the extended-real side conditions for proximal
strong-convexity arguments. -/
private theorem generalized_fista_segment_g_finite_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) {s : ℝ} (hs : 0 < s) {u p z : H}
    (hp : p ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs u)
    (hpTop : A.theta p < ⊤) (hzTop : A.theta z < ⊤)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    A.g ((1 - t) • p + t • z) ≠ ⊥ ∧ A.g ((1 - t) • p + t • z) ≠ ⊤ := by
  let q := (1 - t) • p + t • z
  have hgpTop : A.g p < ⊤ := by
    rw [A.theta_eq] at hpTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hpTop
    simp at hpTop
  have hgzTop : A.g z < ⊤ := by
    rw [A.theta_eq] at hzTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hzTop
    simp at hzTop
  have hconv := A.g_convex p z (1 - t) t (by linarith) ht.le (by ring)
  have hmul_p_top : ((1 - t : ℝ) : EReal) * A.g p ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge (by linarith : 0 ≤ 1 - t)) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgpTop) h.2
  have hmul_z_top : (t : EReal) * A.g z ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge ht.le) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgzTop) h.2
  have hqTop : A.g q ≠ ⊤ := by
    apply ne_top_of_le_ne_top (EReal.add_ne_top hmul_p_top hmul_z_top)
    simpa [q] using hconv
  exact ⟨A.g_proper.1 q, hqTop⟩

private theorem generalized_fista_proximal_strong_comparison_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) {s : ℝ} (hs : 0 < s) {y p z : H}
    (hp : p ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs (y - s • A.grad y))
    (hpTop : A.theta p < ⊤) (hzTop : A.theta z < ⊤) :
    (A.g p).toReal + ‖p - (y - s • A.grad y)‖ ^ 2 / (2 * s) +
        ‖z - p‖ ^ 2 / (2 * s) ≤
      (A.g z).toReal + ‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) := by
  let u := y - s • A.grad y
  let Fp : ℝ := (A.g p).toReal + ‖p - u‖ ^ 2 / (2 * s)
  let Fz : ℝ := (A.g z).toReal + ‖z - u‖ ^ 2 / (2 * s)
  let D : ℝ := ‖z - p‖ ^ 2 / (2 * s)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact div_nonneg (sq_nonneg _) (by positivity)
  apply strong_proximal_endpoint_of_segment_bounds_local hD
  intro t ht ht1
  have hfinite := generalized_fista_segment_g_finite_local A hs hp hpTop hzTop ht ht1
  let q := (1 - t) • p + t • z
  have hgpTop : A.g p < ⊤ := by
    rw [A.theta_eq] at hpTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hpTop
    simp at hpTop
  have hgzTop : A.g z < ⊤ := by
    rw [A.theta_eq] at hzTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hzTop
    simp at hzTop
  have hmin := hp (Set.mem_univ q)
  have hminReal := EReal.toReal_le_toReal hmin
    (EReal.add_ne_bot_iff.mpr ⟨A.g_proper.1 p, by simp⟩)
    (EReal.add_ne_top hfinite.2 (by simp))
  have hminReal' : (A.g p).toReal + ‖p - u‖ ^ 2 / (2 * s) ≤
      (A.g q).toReal + ‖q - u‖ ^ 2 / (2 * s) := by
    change (A.g p + ((‖p - u‖ ^ 2 / (2 * s) : ℝ) : EReal)).toReal ≤
      (A.g q + ((‖q - u‖ ^ 2 / (2 * s) : ℝ) : EReal)).toReal at hminReal
    rw [EReal.toReal_add (ne_of_lt hgpTop) (A.g_proper.1 p) (by simp) (by simp),
      EReal.toReal_add hfinite.2 hfinite.1 (by simp) (by simp)] at hminReal
    simpa [u] using hminReal
  have hconv := A.g_convex p z (1 - t) t (by linarith) ht.le (by ring)
  have hmul_p_top : ((1 - t : ℝ) : EReal) * A.g p ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge (by linarith : 0 ≤ 1 - t)) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgpTop) h.2
  have hmul_p_bot : ((1 - t : ℝ) : EReal) * A.g p ≠ ⊥ := by
    intro h
    rw [EReal.mul_eq_bot] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact A.g_proper.1 p h.2
    · exact EReal.coe_ne_top _ h.1
    · exact (not_lt_of_ge (by linarith : 0 ≤ 1 - t)) (by exact_mod_cast h.1)
  have hmul_z_top : (t : EReal) * A.g z ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge ht.le) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgzTop) h.2
  have hmul_z_bot : (t : EReal) * A.g z ≠ ⊥ := by
    intro h
    rw [EReal.mul_eq_bot] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact A.g_proper.1 z h.2
    · exact EReal.coe_ne_top _ h.1
    · exact (not_lt_of_ge ht.le) (by exact_mod_cast h.1)
  have hconvReal := EReal.toReal_le_toReal hconv hfinite.1
    (EReal.add_ne_top hmul_p_top hmul_z_top)
  have hconvReal' : (A.g q).toReal ≤
      (1 - t) * (A.g p).toReal + t * (A.g z).toReal := by
    change (A.g q).toReal ≤ (((1 - t : ℝ) : EReal) * A.g p +
      (t : EReal) * A.g z).toReal at hconvReal
    rw [EReal.toReal_add hmul_p_top hmul_p_bot hmul_z_top hmul_z_bot,
      EReal.toReal_mul, EReal.toReal_mul] at hconvReal
    simpa using hconvReal
  have hquad := generalized_fista_proximal_quadratic_interpolation_local u p z t
  have hquad' : ‖q - u‖ ^ 2 =
      (1 - t) * ‖u - p‖ ^ 2 + t * ‖u - z‖ ^ 2 -
        t * (1 - t) * ‖p - z‖ ^ 2 := by
    rw [norm_sub_rev]
    exact hquad
  have hsne : 2 * s ≠ 0 := by nlinarith
  rw [hquad'] at hminReal'
  dsimp [u] at hminReal'
  dsimp [Fp, Fz, D]
  have hconvScaled := mul_le_mul_of_nonneg_left hconvReal' (by positivity : 0 ≤ 2 * s)
  have hnorm_p : ‖p - (y - s • A.grad y)‖ ^ 2 =
      ‖y - s • A.grad y - p‖ ^ 2 := by rw [norm_sub_rev]
  have hnorm_z : ‖z - (y - s • A.grad y)‖ ^ 2 =
      ‖y - s • A.grad y - z‖ ^ 2 := by rw [norm_sub_rev]
  have hnorm_pz : ‖p - z‖ ^ 2 = ‖z - p‖ ^ 2 := by rw [norm_sub_rev]
  rw [hnorm_p, hnorm_pz] at hminReal'
  rw [hnorm_p, hnorm_z]
  field_simp [hsne] at hminReal' ⊢
  ring_nf at hminReal' hconvScaled ⊢
  nlinarith [hconvScaled]


/-- The smooth upper bound for the forward-backward step. -/
private theorem generalized_fista_smooth_upper_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H)
    (hL : 0 ≤ A.L) (u v : H) :
    A.f v ≤ A.f u + inner ℝ (A.grad u) (v - u) + (A.L / 2) * ‖v - u‖ ^ 2 := by
  let d : H := v - u
  let line : ℝ → ℝ := fun t => A.f (u + t • d)
  let remainder : ℝ → ℝ := fun t => line t - t * inner ℝ (A.grad u) d -
    (A.L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hline_deriv (t : ℝ) :
      HasDerivAt line (inner ℝ (A.grad (u + t • d)) d) t := by
    have hline_map : HasFDerivAt (fun r : ℝ => u + r • d)
        ((1 : ℝ →L[ℝ] ℝ).smulRight d) t := by fun_prop
    convert ((A.grad_is_gradient (u + t • d)).comp t hline_map).hasDerivAt using 1 <;> simp
  have hrem_deriv (t : ℝ) : HasDerivAt remainder
      (inner ℝ (A.grad (u + t • d)) d - inner ℝ (A.grad u) d -
        A.L * t * ‖d‖ ^ 2) t := by
    change HasDerivAt (fun r => line r - r * inner ℝ (A.grad u) d -
      (A.L / 2) * r ^ 2 * ‖d‖ ^ 2) _ t
    convert ((hline_deriv t).sub ((hasDerivAt_id t).mul_const
      (inner ℝ (A.grad u) d))).sub
      (((hasDerivAt_id t).pow 2).const_mul (A.L / 2 * ‖d‖ ^ 2)) using 1
    · ext r
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      ring
    · simp [id]
      ring
  have hrem_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv remainder t ≤ 0 := by
    intro t ht
    rw [(hrem_deriv t).deriv]
    have ht0 : 0 ≤ t := ht.1
    have hlip : ‖A.grad (u + t • d) - A.grad u‖ ≤ A.L * ‖(u + t • d) - u‖ := by
      simpa only [dist_eq_norm_sub, Real.coe_toNNReal A.L hL] using
        A.grad_lipschitz.dist_le_mul (u + t • d) u
    have hdist : ‖(u + t • d) - u‖ = t * ‖d‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [hdist] at hlip
    calc
      inner ℝ (A.grad (u + t • d)) d - inner ℝ (A.grad u) d -
          A.L * t * ‖d‖ ^ 2
          ≤ ‖A.grad (u + t • d) - A.grad u‖ * ‖d‖ - A.L * t * ‖d‖ ^ 2 := by
            rw [← inner_sub_left]
            gcongr
            exact real_inner_le_norm _ _
      _ ≤ 0 := by nlinarith [norm_nonneg d]
  have hrem := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun t _ => (hrem_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (hrem_deriv t).differentiableAt.differentiableWithinAt)
    (fun t ht => hrem_bound t (interior_subset ht)) 0 (by simp) 1 (by simp) (by linarith)
  dsimp [remainder, line, d] at hrem
  norm_num at hrem
  linarith

private theorem generalized_fista_three_point_strong_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) {s : ℝ} (hs : 0 < s) (hL : 0 ≤ A.L)
    {y p z : H}
    (hp : p ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs (y - s • A.grad y))
    (hpTop : A.theta p < ⊤) (hzTop : A.theta z < ⊤) :
    (A.theta p).toReal - (A.theta z).toReal ≤
      (‖z - y‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) -
        ((1 - s * A.L) / (2 * s)) * ‖p - y‖ ^ 2 := by
  have hgpTop : A.g p < ⊤ := by
    rw [A.theta_eq] at hpTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hpTop
    simp at hpTop
  have hgzTop : A.g z < ⊤ := by
    rw [A.theta_eq] at hzTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hzTop
    simp at hzTop
  have hgpBot : A.g p ≠ ⊥ := A.g_proper.1 p
  have hgzBot : A.g z ≠ ⊥ := A.g_proper.1 z
  have hprox := generalized_fista_proximal_strong_comparison_local A hs hp hpTop hzTop
  have hproxReal : (A.g p).toReal + ‖p - (y - s • A.grad y)‖ ^ 2 / (2 * s) +
      ‖z - p‖ ^ 2 / (2 * s) ≤
      (A.g z).toReal + ‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) := by
    exact hprox
  have hthetaP : (A.theta p).toReal = A.f p + (A.g p).toReal := by
    rw [A.theta_eq, EReal.toReal_add (by simp) (by simp) (ne_of_lt hgpTop) hgpBot]
    simp
  have hthetaZ : (A.theta z).toReal = A.f z + (A.g z).toReal := by
    rw [A.theta_eq, EReal.toReal_add (by simp) (by simp) (ne_of_lt hgzTop) hgzBot]
    simp
  rw [hthetaP, hthetaZ]
  have hquad :
      ‖z - (y - s • A.grad y)‖ ^ 2 - ‖p - (y - s • A.grad y)‖ ^ 2 =
        ‖z - y‖ ^ 2 - ‖p - y‖ ^ 2 +
          2 * s * inner ℝ (A.grad y) (z - p) := by
    have hzinner : inner ℝ (z - y) (s • A.grad y) =
        s * inner ℝ (A.grad y) (z - y) := by
      rw [real_inner_comm, inner_smul_left]
      simp
    have hpinner : inner ℝ (p - y) (s • A.grad y) =
        s * inner ℝ (A.grad y) (p - y) := by
      rw [real_inner_comm, inner_smul_left]
      simp
    rw [show z - (y - s • A.grad y) = (z - y) + s • A.grad y by abel,
      show p - (y - s • A.grad y) = (p - y) + s • A.grad y by abel,
      norm_add_sq_real, norm_add_sq_real, hzinner, hpinner]
    have hsub : inner ℝ (A.grad y) (z - y) - inner ℝ (A.grad y) (p - y) =
        inner ℝ (A.grad y) (z - p) := by
      rw [← inner_sub_right]
      congr 1
      abel
    rw [← hsub]
    ring
  have hgp : (A.g p).toReal - (A.g z).toReal ≤
      inner ℝ (A.grad y) (z - p) +
        (‖z - y‖ ^ 2 - ‖p - y‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) := by
    have hbound : (A.g p).toReal - (A.g z).toReal ≤
        (‖z - (y - s • A.grad y)‖ ^ 2 -
          ‖p - (y - s • A.grad y)‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) := by
      have hdiv :
          (‖z - (y - s • A.grad y)‖ ^ 2 -
            ‖p - (y - s • A.grad y)‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) =
          ‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) -
            ‖p - (y - s • A.grad y)‖ ^ 2 / (2 * s) -
              ‖z - p‖ ^ 2 / (2 * s) := by ring
      rw [hdiv]
      linarith
    rw [hquad] at hbound
    field_simp [ne_of_gt hs] at hbound ⊢
    linarith
  have hsmooth := generalized_fista_smooth_upper_local A hL y p
  have hsupport := generalized_fista_convex_supporting_gradient A y z
  have hfp : A.f p - A.f z ≤ inner ℝ (A.grad y) (p - z) +
      (A.L / 2) * ‖p - y‖ ^ 2 := by
    rw [show p - z = (p - y) - (z - y) by abel, inner_sub_right]
    linarith
  have hinner : inner ℝ (A.grad y) (p - z) + inner ℝ (A.grad y) (z - p) = 0 := by
    rw [show z - p = -(p - z) by abel, inner_neg_right]
    ring
  have htarget :
      (‖z - y‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) -
          ((1 - s * A.L) / (2 * s)) * ‖p - y‖ ^ 2 =
        (‖z - y‖ ^ 2 - ‖p - y‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) +
          (A.L / 2) * ‖p - y‖ ^ 2 := by
    field_simp [ne_of_gt hs]
    ring
  rw [htarget]
  linarith [hgp, hfp, hinner]

private theorem generalized_fista_theta_segment_toReal_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) (p z : H) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : A.theta p < ⊤) (hz : A.theta z < ⊤) :
    (A.theta (a • p + b • z)).toReal ≤ a * (A.theta p).toReal + b * (A.theta z).toReal := by
  let q := a • p + b • z
  have hq : A.theta q < ⊤ := generalized_fista_theta_segment_lt_top_local A p z a b ha hb hab hp hz
  have hgTop (v : H) (hv : A.theta v < ⊤) : A.g v ≠ ⊤ := by
    intro h
    rw [A.theta_eq, h] at hv
    simpa using hv
  have hgCoe (v : H) (hv : A.theta v < ⊤) : ((A.g v).toReal : EReal) = A.g v :=
    EReal.coe_toReal (hgTop v hv) (A.g_proper.1 v)
  have htheta (v : H) (hv : A.theta v < ⊤) : (A.theta v).toReal = A.f v + (A.g v).toReal := by
    rw [A.theta_eq, EReal.toReal_add (by simp) (by simp) (hgTop v hv) (A.g_proper.1 v)]
    simp
  have hg := A.g_convex p z a b ha hb hab
  change A.g q ≤ (a : EReal) * A.g p + (b : EReal) * A.g z at hg
  rw [← hgCoe q hq, ← hgCoe p hp, ← hgCoe z hz, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hg
  have hf : A.f q ≤ a * A.f p + b * A.f z :=
    A.f_convex.2 (Set.mem_univ p) (Set.mem_univ z) ha hb hab
  change (A.theta q).toReal ≤ _
  rw [htheta q hq, htheta p hp, htheta z hz]
  linarith

/-- The velocity estimate needed to transfer the RAPG residual bound at the
borderline value `α = 3`.  The finite-value reduction below is the part of the
Chambolle--Dossal Lyapunov argument that is specific to the extended-real
composite objective. -/
private theorem generalized_fista_increment_bigO {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H)
    (α s : ℝ) (x y : ℕ → H) (xStar : H) (hs : 0 < s)
    (hFISTA : IsGeneralizedFISTA A α s x y hs) (hα : 3 ≤ α)
    (hsL : s * A.L ≤ 1)
    (hmin : IsMinOn A.theta Set.univ xStar) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖x k - x (k - 1)‖)
      (fun k => 1 / (k : ℝ)) := by
  by_cases hαgt : α > 3
  · exact ((generalized_fista_convergence A α s x y xStar hs hFISTA hα
      hsL hmin).2 hαgt).2.1.isBigO
  have hthetaStar : A.theta xStar < ⊤ :=
    generalized_fista_minimizer_lt_top A hmin
  have htheta_tail : ∀ k : ℕ, 2 ≤ k → A.theta (x k) < ⊤ := by
    intro k hk
    have hk' : 1 ≤ k - 1 := by omega
    rcases hFISTA (k - 1) hk' with ⟨_, hxk⟩
    have hsub : k - 1 + 1 = k := by omega
    rw [← hsub]
    exact generalized_fista_proximal_value_lt_top A hs hxk hthetaStar
  let gap : ℕ → ℝ := fun k => (A.theta (x k)).toReal - (A.theta xStar).toReal
  have hgap_nonneg : ∀ k : ℕ, 2 ≤ k → 0 ≤ gap k := by
    intro k hk
    have hmin_k : A.theta xStar ≤ A.theta (x k) := hmin (Set.mem_univ _)
    have hstar_bot : A.theta xStar ≠ ⊥ := generalized_fista_theta_ne_bot A xStar
    have hk_top : A.theta (x k) ≠ ⊤ := ne_of_lt (htheta_tail k hk)
    have hreal : (A.theta xStar).toReal ≤ (A.theta (x k)).toReal :=
      EReal.toReal_le_toReal hmin_k hstar_bot hk_top
    dsimp [gap]
    linarith
  have hαone : 0 < α - 1 := by linarith
  -- Work past the point where the Chambolle--Dossal interpolation is a convex
  -- combination.  All extended-real values in the forthcoming energy estimate
  -- are therefore finite on this tail.
  obtain ⟨N, hN⟩ := exists_nat_ge (α - 1)
  let K : ℕ := max 2 N
  have hKtwo : 2 ≤ K := by
    dsimp [K]
    exact le_max_left _ _
  have hKα : α - 1 ≤ (K : ℝ) := by
    dsimp [K]
    exact hN.trans (by exact_mod_cast le_max_right 2 N)
  have htail_α : ∀ k : ℕ, K ≤ k → α - 1 ≤ (k : ℝ) := by
    intro k hk
    exact hKα.trans (by exact_mod_cast hk)
  let t : ℕ → ℝ := fun k => ((k : ℝ) - 1) / (α - 1)
  let u (k : ℕ) : H := x (k - 1) - xStar + t k • (x k - x (k - 1))
  let energy (k : ℕ) : ℝ := 2 * s * t k ^ 2 * gap k + ‖u k‖ ^ 2
  have ht_one (k : ℕ) (hk : K ≤ k) : 1 ≤ t (k + 1) := by
    have ht_eq : t (k + 1) = (k : ℝ) / (α - 1) := by simp [t]
    rw [ht_eq]
    exact (le_div_iff₀ hαone).2 (by simpa only [one_mul] using htail_α k hk)
  have hmono (k : ℕ) (hk : K ≤ k) : energy (k + 1) ≤ energy k := by
    have hk_two := hKtwo.trans hk
    have hk_one : 1 ≤ k := by omega
    have ht : 0 < t (k + 1) := lt_of_lt_of_le zero_lt_one (ht_one k hk)
    have ha : 0 ≤ 1 - 1 / t (k + 1) := by
      rw [sub_nonneg]
      simpa using one_div_le_one_div_of_le zero_lt_one (ht_one k hk)
    let z : H := (1 - 1 / t (k + 1)) • x k + (1 / t (k + 1)) • xStar
    have hz : A.theta z < ⊤ :=
      generalized_fista_theta_segment_lt_top_local A (x k) xStar _ _ ha
        (by positivity) (by ring) (htheta_tail k hk_two) hthetaStar
    have hconv := generalized_fista_theta_segment_toReal_local A (x k) xStar _ _ ha
      (one_div_nonneg.mpr ht.le) (by ring) (htheta_tail k hk_two) hthetaStar
    change (A.theta z).toReal ≤ _ at hconv
    have hstep := generalized_fista_three_point_strong_local A hs A.L_nonneg
      (hFISTA k hk_one).2 (htheta_tail (k + 1) (by omega)) hz
    have hres : 0 ≤ ((1 - s * A.L) / (2 * s)) * ‖x (k + 1) - y k‖ ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hsL) (by positivity)) (sq_nonneg _)
    have hgap_step : gap (k + 1) - (1 - 1 / t (k + 1)) * gap k ≤
        (‖z - y k‖ ^ 2 - ‖z - x (k + 1)‖ ^ 2) / (2 * s) := by
      dsimp [gap]
      linarith only [hconv, hstep, hres]
    obtain ⟨hOld, hNext⟩ :=
      generalized_fista_energy_coordinates_local A α s x y xStar hs hFISTA hα k hk_one
    change t (k + 1) • (z - y k) = -u k at hOld
    have hNext' : t (k + 1) • (z - x (k + 1)) = -u (k + 1) := by
      simpa [u, t, z] using hNext
    have hsquare (v q : H) (hv : t (k + 1) • v = -q) :
        t (k + 1) ^ 2 * ‖v‖ ^ 2 = ‖q‖ ^ 2 := by
      have hn := congrArg norm hv
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_neg] at hn
      rw [← hn]
      ring
    have hscaled := mul_le_mul_of_nonneg_left hgap_step
      (show 0 ≤ 2 * s * t (k + 1) ^ 2 by positivity)
    have hcancel (r : ℝ) : (2 * s * t (k + 1) ^ 2) * (r / (2 * s)) =
        t (k + 1) ^ 2 * r := by field_simp [hs.ne']
    rw [hcancel, mul_sub (t (k + 1) ^ 2), hsquare _ _ hOld, hsquare _ _ hNext'] at hscaled
    have ht_weight : t (k + 1) ^ 2 * (1 - 1 / t (k + 1)) =
        t (k + 1) * (t (k + 1) - 1) := by field_simp [ht.ne']
    have htime : t (k + 1) * (t (k + 1) - 1) ≤ t k ^ 2 :=
      (generalized_fista_time_scale_identities_local α hα k hk_one).2.2.2
    have hweight := mul_le_mul_of_nonneg_right (ht_weight.le.trans htime)
      (mul_nonneg (by positivity : 0 ≤ 2 * s) (hgap_nonneg k hk_two))
    dsimp only [energy]
    linarith only [hscaled, hweight]
  have henergy_bound (k : ℕ) (hk : K ≤ k) : energy k ≤ energy K := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (hmono k hk).trans ih
  let B := max ‖x K - xStar‖ (energy K + 1)
  have hu (k : ℕ) (hk : K ≤ k) : ‖u k‖ ≤ B := by
    have hgap0 := mul_nonneg (by positivity : 0 ≤ 2 * s * t k ^ 2)
      (hgap_nonneg k (hKtwo.trans hk))
    have hsq : ‖u k‖ ^ 2 ≤ energy K :=
      (le_add_of_nonneg_left hgap0).trans (henergy_bound k hk)
    exact (show ‖u k‖ ≤ energy K + 1 by nlinarith [sq_nonneg (‖u k‖ - 1)]).trans
      (le_max_right _ _)
  have hx (k : ℕ) (hk : K ≤ k) : ‖x k - xStar‖ ≤ B := by
    induction k, hk using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ k hk ih =>
      have ht : 0 < t (k + 1) := lt_of_lt_of_le zero_lt_one (ht_one k hk)
      have hbt : 0 ≤ 1 / t (k + 1) := by positivity
      have hat : 0 ≤ 1 - 1 / t (k + 1) := by
        rw [sub_nonneg]
        simpa using one_div_le_one_div_of_le zero_lt_one (ht_one k hk)
      have hx_eq : x (k + 1) - xStar =
          (1 - 1 / t (k + 1)) • (x k - xStar) + (1 / t (k + 1)) • u (k + 1) := by
        simp only [u, Nat.add_sub_cancel, smul_add, smul_smul, div_mul_cancel₀ _ ht.ne',
          sub_smul, one_smul]
        abel
      rw [hx_eq]
      calc
        _ ≤ ‖(1 - 1 / t (k + 1)) • (x k - xStar)‖ + ‖(1 / t (k + 1)) • u (k + 1)‖ :=
          norm_add_le _ _
        _ ≤ (1 - 1 / t (k + 1)) * B + (1 / t (k + 1)) * B := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hat, Real.norm_of_nonneg hbt]
          exact add_le_add (mul_le_mul_of_nonneg_left ih hat)
            (mul_le_mul_of_nonneg_left (hu (k + 1) (by omega)) hbt)
        _ = B := by ring
  refine Asymptotics.IsBigO.of_bound (4 * (α - 1) * B) ?_
  filter_upwards [eventually_ge_atTop (K + 1)] with k hk
  have hk_two : 2 ≤ k := by omega
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk_two
  have ht : 0 < t k := div_pos (by linarith) hαone
  have hkpos : 0 < (k : ℝ) := by linarith
  have hscaled : t k * ‖x k - x (k - 1)‖ ≤ 2 * B := by
    rw [← Real.norm_of_nonneg ht.le, ← norm_smul]
    have hid : t k • (x k - x (k - 1)) = u k - (x (k - 1) - xStar) := by
      dsimp [u]
      abel
    rw [hid]
    exact (norm_sub_le _ _).trans (by
      simpa only [two_mul] using add_le_add (hu k (by omega)) (hx (k - 1) (by omega)))
  have hk_le : (k : ℝ) ≤ 2 * (α - 1) * t k := by
    dsimp [t]
    field_simp [hαone.ne']
    linarith
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
  rw [mul_one_div, le_div_iff₀ hkpos]
  calc
    ‖x k - x (k - 1)‖ * (k : ℝ) ≤ ‖x k - x (k - 1)‖ * (2 * (α - 1) * t k) :=
      mul_le_mul_of_nonneg_left hk_le (norm_nonneg _)
    _ = 2 * (α - 1) * (t k * ‖x k - x (k - 1)‖) := by ring
    _ ≤ 2 * (α - 1) * (2 * B) := mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = 4 * (α - 1) * B := by ring

/-- RAPG inherits the generalized-FISTA objective, residual, and weak-limit estimates. -/
theorem rapg_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : CompositeAssumption H) (α s : ℝ) (T : H → H) (w y : ℕ → H)
    (xStar : H) (hsL : 0 < s ∧ 0 < s * A.L ∧ s * A.L ≤ 1) (prox : H → H)
    (hprox : ∀ u, prox u ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hsL.1 u)
    (hRAPG : IsRAPG A α s y w hsL.1) (hα : 3 ≤ α)
    (hmin : IsMinOn A.theta Set.univ xStar)
    (hT : T = forwardBackwardResidual A s hsL.1 prox hprox) :
    (∃ C : ℝ, ∀ᶠ k in Filter.atTop,
      A.theta (w k) ≤ A.theta xStar + (C / ((k : ℝ) ^ 2) : ℝ)) ∧
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖T (y k)‖)
      (fun k => 1 / (k : ℝ)) ∧
    (α > 3 →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        A.theta (w k) ≤ A.theta xStar + (ε / ((k : ℝ) ^ 2) : ℝ)) ∧
      Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => ‖T (y k)‖)
        (fun k => 1 / (k : ℝ)) ∧
      ∃ xLimit : H, IsMinOn A.theta Set.univ xLimit ∧
        Filter.Tendsto (fun k => toWeakSpace ℝ H (y k)) Filter.atTop (nhds (toWeakSpace ℝ H xLimit)) ∧
        Filter.Tendsto (fun k => toWeakSpace ℝ H (w k)) Filter.atTop (nhds (toWeakSpace ℝ H xLimit))) := by
  rcases rapg_fista_bridge A α s w y hsL.1 hα hRAPG with
    ⟨x, hxw, hFISTA⟩
  obtain ⟨P, hP, hsteps⟩ := hRAPG
  have hsame (z : H) : P (z - s • A.grad z) = prox (z - s • A.grad z) := by
    let v := z - s • A.grad z
    have hstar := generalized_fista_minimizer_lt_top A hmin
    have hPfin := generalized_fista_proximal_value_lt_top A hsL.1 (hP v) hstar
    have hpfin := generalized_fista_proximal_value_lt_top A hsL.1 (hprox v) hstar
    have hleft := generalized_fista_proximal_strong_comparison_local A hsL.1 (hP v) hPfin hpfin
    have hright := generalized_fista_proximal_strong_comparison_local A hsL.1 (hprox v) hpfin hPfin
    rw [norm_sub_rev (P v) (prox v)] at hright
    have hzero : ‖prox v - P v‖ ^ 2 / (2 * s) ≤ 0 := by linarith only [hleft, hright]
    have hsq : ‖prox v - P v‖ ^ 2 ≤ 0 := by
      simpa using (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hsL.1)).mp hzero
    have hn : ‖prox v - P v‖ = 0 := by nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  have hstep (k : ℕ) (hk : 1 ≤ k) : w k = y k - s • T (y k) := by
    simpa only [hT, forwardBackwardResidual, hsame] using (hsteps k hk).1
  have hGF := generalized_fista_convergence A α s x y xStar hsL.1 hFISTA hα hsL.2.2 hmin
  rcases hGF with ⟨hObjBig, hTail⟩
  have hIncBig := generalized_fista_increment_bigO A α s x y xStar hsL.1 hFISTA hα
    hsL.2.2 hmin
  have hResidual := rapg_residual_le_fista_increments α s T w y x hsL.1 hα hstep
    (fun k hk => (hsteps k hk).2) hxw
  constructor
  · rcases hObjBig with ⟨C, hC⟩
    refine ⟨max C 0, ?_⟩
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hC,
      Filter.eventually_ge_atTop 1] with k hkC hk
    have hkpos : 0 < (k : ℝ) := by positivity
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    have hC' : A.theta (x (k + 1)) ≤ A.theta xStar +
        ((max C 0) / (((k + 1 : ℕ) : ℝ) ^ 2) : ℝ) :=
      hkC.trans (by
        simpa [add_comm] using add_le_add_left (by
          exact_mod_cast div_le_div_of_nonneg_right (le_max_left C 0)
            (by positivity : 0 ≤ (((k + 1 : ℕ) : ℝ) ^ 2))) (A.theta xStar))
    rw [← hxw k]
    calc
      A.theta (x (k + 1)) ≤ A.theta xStar +
          ((max C 0) / (((k + 1 : ℕ) : ℝ) ^ 2) : ℝ) := hC'
      _ ≤ A.theta xStar + ((max C 0) / ((k : ℝ) ^ 2) : ℝ) := by
        have hsucc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
        have hsq : (k : ℝ) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [hsucc]
          nlinarith [sq_nonneg (k : ℝ)]
        have hdiv := div_le_div_of_nonneg_left hC0 (by positivity : 0 < (k : ℝ) ^ 2) hsq
        have hdiv' : (↑((max C 0) / (((k + 1 : ℕ) : ℝ) ^ 2)) : EReal) ≤
            ↑((max C 0) / ((k : ℝ) ^ 2)) := by exact_mod_cast hdiv
        simpa [add_comm] using add_le_add_left hdiv' (A.theta xStar)
  constructor
  · rcases hIncBig.bound with ⟨Cv, hCv⟩
    have hCvRaw : ∀ᶠ k in Filter.atTop,
        ‖x k - x (k - 1)‖ ≤ Cv * ‖1 / (k : ℝ)‖ :=
      hCv.mono fun k hk => by simpa using hk
    let Cv' : ℝ := max Cv 0
    have hCv_nonneg : 0 ≤ Cv' := by
      dsimp [Cv']
      exact le_max_right _ _
    have hs_inv_nonneg : 0 ≤ 1 / s := one_div_nonneg.mpr hsL.1.le
    refine Asymptotics.IsBigO.of_bound ((1 / s) * (2 * Cv')) ?_
    have hCv' : ∀ᶠ k in Filter.atTop,
        ‖x k - x (k - 1)‖ ≤ Cv' * ‖1 / (k : ℝ)‖ :=
      hCvRaw.mono fun k hk => by
        change ‖x k - x (k - 1)‖ ≤ max Cv 0 * ‖1 / (k : ℝ)‖
        exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    filter_upwards [hResidual, hCv',
      (Filter.tendsto_add_atTop_nat 1).eventually hCv',
      Filter.eventually_ge_atTop 1] with k hkRes hkVel hkVelNext hk
    have hkpos : 0 < (k : ℝ) := by positivity
    have hrecip : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast (Nat.le_succ k)
    have hvel : ‖x k - x (k - 1)‖ ≤ Cv' * (1 / (k : ℝ)) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))] using hkVel
    have hvelNext : ‖x (k + 1) - x k‖ ≤ Cv' * (1 / (k : ℝ)) := by
      have hraw : ‖x (k + 1) - x ((k + 1) - 1)‖ ≤
          Cv' * ‖1 / ((k + 1 : ℕ) : ℝ)‖ := hkVelNext
      calc
        ‖x (k + 1) - x k‖ = ‖x (k + 1) - x ((k + 1) - 1)‖ := by congr 2 <;> omega
        _ ≤ Cv' * ‖1 / ((k + 1 : ℕ) : ℝ)‖ := hraw
        _ = Cv' * (1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        _ ≤ Cv' * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hrecip (le_max_right _ _)
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
    calc
      ‖T (y k)‖ ≤ (1 / s) * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖) := hkRes
      _ ≤ (1 / s) * (Cv' * (1 / (k : ℝ)) + Cv' * (1 / (k : ℝ))) := by
        gcongr
      _ = ((1 / s) * (2 * Cv')) * (1 / (k : ℝ)) := by ring
  intro hαgt
  rcases hTail hαgt with ⟨hObjLittle, hIncLittle, ⟨xLimit, hxMin, hxWeak⟩⟩
  constructor
  · intro ε hε
    have hbound := hObjLittle (ε / 2) (by linarith)
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hbound,
      Filter.eventually_ge_atTop 1] with k hk hk1
    rw [← hxw k]
    calc
      A.theta (x (k + 1)) ≤ A.theta xStar +
          ((ε / 2) / (((k + 1 : ℕ) : ℝ) ^ 2) : ℝ) := by
            simpa [Nat.cast_pow] using hk
      _ ≤ A.theta xStar + (ε / ((k : ℝ) ^ 2) : ℝ) := by
        have hsucc : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_num
        have hsq : (k : ℝ) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [hsucc]
          nlinarith [sq_nonneg (k : ℝ)]
        have hfirst : (ε / 2) / (((k + 1 : ℕ) : ℝ) ^ 2) ≤
            (ε / 2) / ((k : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hsq
        have hsecond : (ε / 2) / ((k : ℝ) ^ 2) ≤ ε / ((k : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hreal := hfirst.trans hsecond
        have hreal' : (↑(((ε / 2) / (((k + 1 : ℕ) : ℝ) ^ 2)) : ℝ) : EReal) ≤
            (↑(ε / ((k : ℝ) ^ 2)) : EReal) := by exact_mod_cast hreal
        simpa [add_comm] using add_le_add_left hreal' (A.theta xStar)
  constructor
  · refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    have heps : 0 < ε * s / 2 := by nlinarith [mul_pos hε hsL.1]
    have hhalfRaw := hIncLittle.bound (c := ε * s / 2) heps
    have hhalf : ∀ᶠ k in Filter.atTop,
        ‖x k - x (k - 1)‖ ≤ (ε * s / 2) * ‖1 / (k : ℝ)‖ :=
      hhalfRaw.mono fun k hk => by simpa using hk
    have hshift := (Filter.tendsto_add_atTop_nat 1).eventually hhalf
    filter_upwards [hResidual, hhalf, hshift, Filter.eventually_ge_atTop 1] with k hkRes hkVel hkVelNext hk
    have hrecip : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast (Nat.le_succ k)
    have hvel : ‖x k - x (k - 1)‖ ≤ (ε * s / 2) * (1 / (k : ℝ)) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))] using hkVel
    have hvelNext : ‖x (k + 1) - x k‖ ≤ (ε * s / 2) * (1 / (k : ℝ)) := by
      have hraw : ‖x (k + 1) - x ((k + 1) - 1)‖ ≤
          (ε * s / 2) * ‖1 / ((k + 1 : ℕ) : ℝ)‖ := hkVelNext
      calc
        ‖x (k + 1) - x k‖ = ‖x (k + 1) - x ((k + 1) - 1)‖ := by congr 2 <;> omega
        _ ≤ (ε * s / 2) * ‖1 / ((k + 1 : ℕ) : ℝ)‖ := hraw
        _ = (ε * s / 2) * (1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        _ ≤ (ε * s / 2) * (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hrecip heps.le
    have hfinal : ‖T (y k)‖ ≤ ε * (1 / (k : ℝ)) := by
      calc
        ‖T (y k)‖ ≤ (1 / s) * (‖x (k + 1) - x k‖ + ‖x k - x (k - 1)‖) := hkRes
        _ ≤ (1 / s) * ((ε * s / 2) * (1 / (k : ℝ)) +
            (ε * s / 2) * (1 / (k : ℝ))) := by
            gcongr
            exact one_div_nonneg.mpr hsL.1.le
        _ = ε * (1 / (k : ℝ)) := by field_simp [ne_of_gt hsL.1]; ring
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))] using hfinal
  refine ⟨xLimit, hxMin, ?_, ?_⟩
  · have hvelZero : Filter.Tendsto (fun k : ℕ => ‖x k - x (k - 1)‖)
        Filter.atTop (nhds 0) :=
      hIncLittle.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat
    have hdist : ∀ᶠ k in Filter.atTop, ‖y k - x k‖ ≤ ‖x k - x (k - 1)‖ := by
      obtain ⟨N, hN⟩ := exists_nat_ge (α / 2)
      filter_upwards [Filter.eventually_ge_atTop (max 1 N)] with k hk
      have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
      have hkN : N ≤ k := le_trans (le_max_right _ _) hk
      have hkpos : 0 < (k : ℝ) := by positivity
      have hαk : α ≤ 2 * (k : ℝ) := by
        have : α / 2 ≤ (k : ℝ) := le_trans hN (by exact_mod_cast hkN)
        linarith
      have hratio0 : 0 ≤ α / (k : ℝ) := div_nonneg (by linarith) hkpos.le
      have hratio2 : α / (k : ℝ) ≤ 2 :=
        (div_le_iff₀ hkpos).2 (by simpa [mul_comm] using hαk)
      have hcoeff : |1 - α / (k : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [show y k - x k = (1 - α / (k : ℝ)) • (x k - x (k - 1)) by
        rw [(hFISTA k hk1).1]
        abel, norm_smul, Real.norm_eq_abs]
      simpa [mul_comm] using mul_le_of_le_one_right (norm_nonneg (x k - x (k - 1))) hcoeff
    have hyxNorm : Filter.Tendsto (fun k : ℕ => ‖y k - x k‖) Filter.atTop (nhds 0) := by
      exact squeeze_zero' (Filter.Eventually.of_forall fun k => norm_nonneg _) hdist hvelZero
    apply (weakConvergence_sequence_iff_forall_tendsto_inner_right y xLimit).2
    intro u
    have hyxZero : Filter.Tendsto (fun k : ℕ => y k - x k) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 hyxNorm
    have hinnerZero : Filter.Tendsto (fun k : ℕ => inner ℝ (y k - x k) u)
        Filter.atTop (nhds 0) := by
      simpa using Filter.Tendsto.inner hyxZero
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => u) Filter.atTop (nhds u))
    have hxInner := (weakConvergence_sequence_iff_forall_tendsto_inner_right x xLimit).1 hxWeak u
    have hadd := hxInner.add hinnerZero
    have hid : (fun k : ℕ => inner ℝ (y k) u) =
        fun k => inner ℝ (x k) u + inner ℝ (y k - x k) u := by
      funext k
      calc
        inner ℝ (y k) u = inner ℝ (x k + (y k - x k)) u := by
          congr 1
          abel
        _ = inner ℝ (x k) u + inner ℝ (y k - x k) u := inner_add_left _ _ _
    rw [hid]
    simpa using hadd
  · have hshift := hxWeak.comp (Filter.tendsto_add_atTop_nat 1)
    have heq : (fun k : ℕ => toWeakSpace ℝ H (w k)) =
        fun k => toWeakSpace ℝ H (x (k + 1)) := by
      funext k
      rw [hxw]
    rw [heq]
    simpa [Function.comp_def] using hshift
