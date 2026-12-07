import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_2
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.prop_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_6
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_8

open MeasureTheory

/-- A directional derivative representation of a damping potential vanishes at the origin. -/
private theorem grad_zero_of_damping_potential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (gradφ : H → H)
    (hdamping : IsDampingPotential φ)
    (hgradφ : ∀ u q, HasDerivAt (fun s : ℝ ↦ φ (u + s • q))
      (inner ℝ (gradφ u) q) 0) : gradφ 0 = 0 := by
  have hinner : ∀ q : H, inner ℝ (gradφ 0) q = 0 := by
    intro q
    have hmin : IsMinOn (fun s : ℝ ↦ φ (s • q)) Set.univ 0 :=
      isMinOn_univ_iff.mpr fun s ↦ by
        simpa [hdamping.2.2.2.1] using hdamping.2.2.1 (s • q)
    apply hmin.isLocalMin Filter.univ_mem |>.hasDerivAt_eq_zero
    simpa using hgradφ 0 q
  have hnorm : ‖gradφ 0‖ ^ 2 = 0 := by
    simpa [real_inner_self_eq_norm_sq] using hinner (gradφ 0)
  exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hnorm)

/-- A Lipschitz map on a bounded set has bounded image. -/
private theorem bounded_image_of_lipschitzOnWith {H : Type*} [NormedAddCommGroup H]
    (g : H → H) (C : Set H) (hC : Bornology.IsBounded C)
    (hL : ∃ L : NNReal, LipschitzOnWith L g C) : Bornology.IsBounded (g '' C) := by
  rcases hL with ⟨L, hL⟩
  rw [Metric.isBounded_iff] at hC ⊢
  rcases hC with ⟨R, hR⟩
  refine ⟨(L : ℝ) * R, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  calc
    dist (g y) (g z) ≤ (L : ℝ) * dist y z := hL.dist_le_mul y hy z hz
    _ ≤ (L : ℝ) * R := mul_le_mul_of_nonneg_left (hR hy hz) L.coe_nonneg

/-- Absolute continuity is invariant under a nonnegative translation of time. -/
private theorem ac_translate_nonneg {X : Type*} [PseudoMetricSpace X]
    (g : ℝ → X) {t0 T : ℝ} (ht0 : 0 ≤ t0) (hT : 0 ≤ T)
    (hAC : AbsolutelyContinuousOnInterval g 0 (t0 + T)) :
    AbsolutelyContinuousOnInterval (fun s => g (t0 + s)) 0 T := by
  rw [absolutelyContinuousOnInterval_iff] at hAC ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := hAC ε hε
  refine ⟨δ, hδ, ?_⟩
  intro E hE hlength
  let E' : ℕ × (ℕ → ℝ × ℝ) :=
    (E.1, fun i => ((E.2 i).1 + t0, (E.2 i).2 + t0))
  have htranslate : ∀ r : ℝ, r ∈ Set.uIcc 0 T → r + t0 ∈ Set.uIcc 0 (t0 + T) := by
    intro r hr
    rw [Set.uIcc_of_le hT] at hr
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.mem_Icc.mpr ⟨by nlinarith [hr.1, ht0], by nlinarith [hr.2]⟩
  have hE' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin 0 (t0 + T) := by
    constructor
    · intro i hi
      have hi' := hE.1 i hi
      exact ⟨htranslate _ hi'.1, htranslate _ hi'.2⟩
    · intro i hi j hj hij
      apply Set.disjoint_left.2
      intro z hzi hzj
      have hzi' : z - t0 ∈ Set.uIoc (E.2 i).1 (E.2 i).2 := by
        simp only [E', Set.mem_uIoc] at hzi ⊢
        rcases hzi with hzi | hzi
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      have hzj' : z - t0 ∈ Set.uIoc (E.2 j).1 (E.2 j).2 := by
        simp only [E', Set.mem_uIoc] at hzj ⊢
        rcases hzj with hzj | hzj
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      exact (Set.disjoint_left.1 (hE.2 hi hj hij)) hzi' hzj'
  have hlength' :
      ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 < δ := by
    simpa [E', Real.dist_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hlength
  have := hsum E' hE' hlength'
  simpa [E', add_comm] using this

set_option maxHeartbeats 750000 in
/-- Exponential convergence for ADIGE-V under strong convexity and local damping growth. -/
theorem adige_v_exponential_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f φ : H → ℝ) (gradf gradφ : H → H) (x v a : ℝ → H) (xbar : H) (μ α ρ c p : ℝ)
    (hsol : IsStrongGlobalADIGEVSolution φ f gradf x v a) (hC1f : ContDiff ℝ 1 f)
    (hC1φ : ContDiff ℝ 1 φ) (hdamping : IsDampingPotential φ)
    (hdf : ∀ y, HasGradientAt f (gradf y) y)
    (hgradf_lipschitz : ∀ C : Set H, Bornology.IsBounded C → ∃ L : NNReal, LipschitzOnWith L gradf C)
    (hgradφ_lipschitz : ∀ C : Set H, Bornology.IsBounded C → ∃ L : NNReal, LipschitzOnWith L gradφ C) (hμ : 0 < μ)
    (hα : 0 < α) (hρ : 0 < ρ) (hc : 0 < c) (hp : 1 ≤ p)
    (hgradφ : ∀ u q, HasDerivAt (fun s : ℝ ↦ φ (u + s • q)) (inner ℝ (gradφ u) q) 0)
    (hmin : ∀ y, f xbar + μ / 2 * ‖y - xbar‖ ^ 2 ≤ f y)
    (hstrong : ∀ y, f xbar - f y ≥ inner ℝ (gradf y) (xbar - y) + μ / 2 * ‖y - xbar‖ ^ 2)
    (hclassical : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
      a t + gradφ (v t) + gradf (x t) = 0)
    (hregular : ∀ T : ℝ, 0 < T →
      AbsolutelyContinuousOnInterval
          (fun t => (1 / 2 : ℝ) * ‖v t‖ ^ 2 + f (x t) - f xbar) 0 T ∧
        AbsolutelyContinuousOnInterval
          (fun t => inner ℝ (x t - xbar) (v t)) 0 T ∧
        (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T),
          deriv (fun s => (1 / 2 : ℝ) * ‖v s‖ ^ 2 + f (x s) - f xbar) t =
            -inner ℝ (gradφ (v t)) (v t)) ∧
        (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T),
          deriv (fun s => inner ℝ (x s - xbar) (v s)) t =
            ‖v t‖ ^ 2 + inner ℝ (x t - xbar) (a t)))
    (hlocal : ∀ u, ‖u‖ ≤ ρ → α * ‖u‖ ^ 2 ≤ inner ℝ (gradφ u) u)
    (hglobal : ∀ u, c * ‖u‖ ^ p ≤ φ u) :
    ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧ ∀ t, 0 ≤ t →
      f (x t) - f xbar ≤ C * Real.exp (-rate * t) ∧ ‖x t - xbar‖ ≤ C * Real.exp (-rate * t) ∧ ‖v t‖ ≤ C * Real.exp (-rate * t) := by
  have hf_bdd : BddBelow (Set.range f) := by
    refine ⟨f xbar, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy := hmin y
    nlinarith [sq_nonneg ‖y - xbar‖]
  obtain ⟨henergy, hv_bounded, _, _, hv_tendsto_imp⟩ :=
    adige_v_energy_dissipation f φ gradf x v a hdamping hf_bdd hdf hgradf_lipschitz
      ⟨hsol.1, hsol.2.1, hsol.2.2.2⟩
  let E0 : ℝ := f (x 0) - sInf (Set.range f) + (1 / 2 : ℝ) * ‖v 0‖ ^ 2
  have hE_le : ∀ t : ℝ, 0 ≤ t →
      f (x t) - sInf (Set.range f) + (1 / 2 : ℝ) * ‖v t‖ ^ 2 ≤ E0 := by
    intro t ht
    simpa [E0] using henergy (show 0 ∈ Set.Ici (0 : ℝ) by simp)
      (show t ∈ Set.Ici (0 : ℝ) from ht) ht
  have hsInf_le_xbar : sInf (Set.range f) ≤ f xbar :=
    csInf_le hf_bdd (show f xbar ∈ Set.range f from ⟨xbar, rfl⟩)
  have hx_sq_le : ∀ t : ℝ, 0 ≤ t → (μ / 2) * ‖x t - xbar‖ ^ 2 ≤ E0 := by
    intro t ht
    have hE := hE_le t ht
    have hmin_t := hmin (x t)
    nlinarith [sq_nonneg ‖v t‖]
  have hE0_nonneg : 0 ≤ E0 := by
    have hE := hE_le 0 le_rfl
    have hmin_0 := hmin (x 0)
    nlinarith [sq_nonneg ‖v 0‖]
  have hx_norm_le : ∀ t : ℝ, 0 ≤ t →
      ‖x t - xbar‖ ≤ Real.sqrt (2 * E0 / μ) := by
    intro t ht
    have hsq := hx_sq_le t ht
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hμ).2
    nlinarith
  have hx_Ici_bounded : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)) := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * Real.sqrt (2 * E0 / μ), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    calc
      dist (x s) (x t) = ‖x s - x t‖ := dist_eq_norm _ _
      _ ≤ ‖x s - xbar‖ + ‖x t - xbar‖ := by
        rw [← sub_add_sub_cancel (x s) xbar (x t)]
        simpa only [norm_sub_rev] using norm_add_le (x s - xbar) (xbar - x t)
      _ ≤ 2 * Real.sqrt (2 * E0 / μ) := by
        nlinarith [hx_norm_le s hs, hx_norm_le t ht]
  have hv_tendsto := hv_tendsto_imp hx_Ici_bounded ⟨p, c, hp, hc, hglobal⟩
  rcases (Metric.tendsto_atTop.1 hv_tendsto) ρ hρ with ⟨T, hT⟩
  let t1 : ℝ := max 0 T
  have ht1 : 0 ≤ t1 := le_max_left _ _
  have hv_tail : ∀ t : ℝ, t1 ≤ t → ‖v t‖ ≤ ρ := by
    intro t ht
    have hd : dist ‖v t‖ 0 < ρ := by
      simpa [t1] using hT t (le_trans (le_max_right 0 T) ht)
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hd.le
  rcases hv_bounded with ⟨M, hM⟩
  have hM0 : 0 ≤ M := by
    have := hM 0 (by simp)
    exact le_trans (norm_nonneg _) this
  let Cvel : Set H := Metric.closedBall (0 : H) M
  have hCvel : Bornology.IsBounded Cvel := by
    simpa [Cvel] using (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : H) M))
  obtain ⟨L, hL⟩ := hgradφ_lipschitz Cvel hCvel
  have hgradphi_norm : ∀ t : ℝ, 0 ≤ t → ‖gradφ (v t)‖ ≤ (L : ℝ) * ‖v t‖ := by
    intro t ht
    have hvt : v t ∈ Cvel := by
      simpa [Cvel, dist_zero_right] using hM t ht
    have hzero : (0 : H) ∈ Cvel := by
      simpa [Cvel, dist_zero_right] using hM0
    have hdist := hL.dist_le_mul (v t) hvt 0 hzero
    rw [grad_zero_of_damping_potential φ gradφ hdamping hgradφ] at hdist
    simpa [dist_eq_norm, norm_sub_rev] using hdist
  have hcross_upper : ∀ t : ℝ,
      inner ℝ (x t - xbar) (v t) ≤
        (1 / μ) * (f (x t) - f xbar) + (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by
    intro t
    have hmin_t := hmin (x t)
    have hcs := real_inner_le_norm (x t - xbar) (v t)
    have hsq := sq_nonneg (‖x t - xbar‖ - ‖v t‖)
    have hcs_mu := mul_le_mul_of_nonneg_left hcs hμ.le
    have haux : μ * inner ℝ (x t - xbar) (v t) ≤
        f (x t) - f xbar + μ * ((1 / 2 : ℝ) * ‖v t‖ ^ 2) := by
      nlinarith
    rw [show (1 / μ) * (f (x t) - f xbar) + (1 / 2 : ℝ) * ‖v t‖ ^ 2 =
        (f (x t) - f xbar + μ * ((1 / 2 : ℝ) * ‖v t‖ ^ 2)) / μ by field_simp]
    exact (le_div_iff₀ hμ).2 (by simpa [mul_comm] using haux)
  have hgap : ∀ t : ℝ, 0 ≤ f (x t) - f xbar := by
    intro t
    have := hmin (x t)
    nlinarith [sq_nonneg ‖x t - xbar‖]
  have hgap_xsq : ∀ t : ℝ, (μ / 2) * ‖x t - xbar‖ ^ 2 ≤ f (x t) - f xbar := by
    intro t
    have := hmin (x t)
    linarith
  have hyoung : ∀ t : ℝ, ‖x t - xbar‖ * ‖v t‖ ≤
      (1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2 + (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by
    intro t
    have hs := sq_nonneg (‖x t - xbar‖ - ‖v t‖)
    nlinarith
  have hcross_lower : ∀ t : ℝ,
      -((1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2 + (1 / 2 : ℝ) * ‖v t‖ ^ 2) ≤
        inner ℝ (x t - xbar) (v t) := by
    intro t
    have hneg_prod : -(‖x t - xbar‖ * ‖v t‖) ≤ inner ℝ (x t - xbar) (v t) := by
      exact (abs_le.mp (abs_real_inner_le_norm (x t - xbar) (v t))).1
    linarith [hyoung t]
  let A : ℝ := 1 + (L : ℝ)^2 / (2 * μ)
  let eps : ℝ := min (1 / 2) (min (μ / 2) (α / (2 * A)))
  let E : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖v t‖ ^ 2 + f (x t) - f xbar
  let cross : ℝ → ℝ := fun t => inner ℝ (x t - xbar) (v t)
  let hε : ℝ → ℝ := fun t => E t + eps * cross t
  let C1 : ℝ := min (α - eps * A) eps
  let B : ℝ := 1 + eps * ((1 / 2 : ℝ) + 1 / μ)
  let C2 : ℝ := C1 / B
  let C3 : ℝ := min ((1 - eps) / 2) (1 - eps / μ)
  have hA_pos : 0 < A := by
    dsimp [A]
    positivity
  have heps_pos : 0 < eps := by
    dsimp [eps]
    positivity
  have heps_nonneg : 0 ≤ eps := heps_pos.le
  have heps_le_half : eps ≤ 1 / 2 := by
    exact min_le_left _ _
  have heps_le_mu_half : eps ≤ μ / 2 := by
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have heps_A : eps * A ≤ α / 2 := by
    have h := min_le_right (μ / 2) (α / (2 * A))
    have he : eps ≤ α / (2 * A) := le_trans (min_le_right _ _) h
    calc
      eps * A ≤ (α / (2 * A)) * A := mul_le_mul_of_nonneg_right he hA_pos.le
      _ = α / 2 := by field_simp [ne_of_gt hA_pos]
  have hC1_pos : 0 < C1 := by
    dsimp [C1]
    have : 0 < α - eps * A := by linarith
    exact lt_min this heps_pos
  have hB_pos : 0 < B := by
    dsimp [B]
    have hq : 0 ≤ (1 / 2 : ℝ) + 1 / μ := by positivity
    nlinarith [mul_nonneg heps_nonneg hq]
  have hC2_pos : 0 < C2 := div_pos hC1_pos hB_pos
  have hC3_pos : 0 < C3 := by
    apply lt_min
    · linarith
    · have : eps / μ ≤ 1 / 2 := (div_le_iff₀ hμ).2 (by linarith [heps_le_mu_half])
      linarith
  have hlower : ∀ t : ℝ, C3 * (‖v t‖ ^ 2 + f (x t) - f xbar) ≤ hε t := by
    intro t
    have hcross_scaled := mul_le_mul_of_nonneg_left (hcross_lower t) heps_nonneg
    have hx_scaled : (eps / 2) * ‖x t - xbar‖ ^ 2 ≤
        (eps / μ) * (f (x t) - f xbar) := by
      calc
        (eps / 2) * ‖x t - xbar‖ ^ 2 =
            (eps / μ) * ((μ / 2) * ‖x t - xbar‖ ^ 2) := by
              field_simp [ne_of_gt hμ]
        _ ≤ (eps / μ) * (f (x t) - f xbar) :=
              mul_le_mul_of_nonneg_left (hgap_xsq t) (div_nonneg heps_nonneg hμ.le)
    have hlower_raw : ((1 - eps) / 2) * ‖v t‖ ^ 2 +
        (1 - eps / μ) * (f (x t) - f xbar) ≤ hε t := by
      dsimp [hε, E, cross]
      linarith
    have hC3v : C3 ≤ (1 - eps) / 2 := min_le_left _ _
    have hC3g : C3 ≤ 1 - eps / μ := min_le_right _ _
    have hv := mul_le_mul_of_nonneg_right hC3v (sq_nonneg ‖v t‖)
    have hg := mul_le_mul_of_nonneg_right hC3g (hgap t)
    linarith
  have hε_nonneg : ∀ t : ℝ, 0 ≤ hε t := by
    intro t
    have hsum : 0 ≤ ‖v t‖ ^ 2 + f (x t) - f xbar := by
      nlinarith [sq_nonneg ‖v t‖, hgap t]
    have := hlower t
    nlinarith [mul_nonneg hC3_pos.le hsum]
  have hupper : ∀ t : ℝ, hε t ≤ B * (‖v t‖ ^ 2 + f (x t) - f xbar) := by
    intro t
    have hv_coeff : (1 / 2 : ℝ) * (1 + eps) ≤ B := by
      dsimp [B]
      ring_nf
      have hinv : 0 ≤ eps * μ⁻¹ := mul_nonneg heps_nonneg (inv_nonneg.mpr hμ.le)
      nlinarith
    have hg_coeff : 1 + eps / μ ≤ B := by
      dsimp [B]
      field_simp [ne_of_gt hμ]
      nlinarith
    have hv := mul_le_mul_of_nonneg_right hv_coeff (sq_nonneg ‖v t‖)
    have hg := mul_le_mul_of_nonneg_right hg_coeff (hgap t)
    have hcross_scaled := mul_le_mul_of_nonneg_left (hcross_upper t) heps_nonneg
    have hcross_scaled' : eps * inner ℝ (x t - xbar) (v t) ≤
        (eps / μ) * (f (x t) - f xbar) + (eps / 2) * ‖v t‖ ^ 2 := by
      convert hcross_scaled using 1 <;> ring
    calc
      hε t ≤ ((1 / 2 : ℝ) * (1 + eps)) * ‖v t‖ ^ 2 +
          (1 + eps / μ) * (f (x t) - f xbar) := by
            dsimp [hε, E, cross] at *
            linarith [hcross_scaled']
      _ ≤ B * ‖v t‖ ^ 2 + B * (f (x t) - f xbar) := add_le_add hv hg
      _ = B * (‖v t‖ ^ 2 + f (x t) - f xbar) := by ring
  have hAC (T : ℝ) (hT : 0 < T) : AbsolutelyContinuousOnInterval hε 0 T :=
    (hregular T hT).1.add ((hregular T hT).2.1.const_mul eps)
  have htail_deriv : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      t1 ≤ t → DifferentiableAt ℝ hε t ∧ deriv hε t ≤ -C2 * hε t := by
    have hcover : (⋃ n : ℕ, Set.Ioc (0 : ℝ) ((n : ℝ) + 1)) = Set.Ioi 0 := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · rintro ⟨n, ht, _⟩
        exact ht
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_gt t
        exact ⟨n, ht, by linarith⟩
    rw [← hcover, ae_restrict_iUnion_iff]
    intro n
    let U : ℝ := (n : ℝ) + 1
    have hU : 0 < U := by dsimp [U]; positivity
    have hsub : Set.Ioc (0 : ℝ) U ⊆ Set.Icc 0 U := fun _ ht => ⟨ht.1.le, ht.2⟩
    have hsub' : Set.Ioc (0 : ℝ) U ⊆ Set.Ioi 0 := fun _ ht => ht.1
    obtain ⟨hacE, hacCross, hderE, hderCross⟩ := hregular U hU
    have haeE := hacE.ae_differentiableAt
    have haeCross := hacCross.ae_differentiableAt
    rw [Set.uIcc_of_le hU.le] at haeE haeCross
    filter_upwards [ae_restrict_of_ae haeE, ae_restrict_of_ae haeCross,
      ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) U)),
      ae_restrict_of_ae_restrict_of_subset hsub hderE,
      ae_restrict_of_ae_restrict_of_subset hsub hderCross,
      ae_restrict_of_ae_restrict_of_subset hsub' hclassical] with t hEd hXd htU hEeq hXeq hode ht
    have hd : HasDerivAt hε
        (-inner ℝ (gradφ (v t)) (v t) +
          eps * (‖v t‖ ^ 2 + inner ℝ (x t - xbar) (a t))) t := by
      have hdE : HasDerivAt E (-inner ℝ (gradφ (v t)) (v t)) t :=
        hEeq ▸ (hEd (hsub htU)).hasDerivAt
      have hdX : HasDerivAt cross (‖v t‖ ^ 2 + inner ℝ (x t - xbar) (a t)) t :=
        hXeq ▸ (hXd (hsub htU)).hasDerivAt
      exact hdE.add (hdX.const_mul eps)
    refine ⟨hd.differentiableAt, ?_⟩
    have ht0 := ht1.trans ht
    have hlam := hlocal (v t) (hv_tail t ht)
    have ha : a t = -gradφ (v t) - gradf (x t) := by
      have heq := eq_neg_of_add_eq_zero_left (show a t + (gradφ (v t) + gradf (x t)) = 0 by
        rwa [← add_assoc])
      simpa only [neg_add, sub_eq_add_neg] using heq
    have damp_bound : -inner ℝ (x t - xbar) (gradφ (v t)) ≤
        ‖x t - xbar‖ * ((L : ℝ) * ‖v t‖) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hgradphi_norm t ht0) (norm_nonneg _)))
    have young_bound : ‖x t - xbar‖ * ((L : ℝ) * ‖v t‖) ≤
        μ / 2 * ‖x t - xbar‖ ^ 2 + ((L : ℝ) ^ 2 / (2 * μ)) * ‖v t‖ ^ 2 := by
      have hs := div_nonneg (sq_nonneg (μ * ‖x t - xbar‖ - (L : ℝ) * ‖v t‖))
        (show 0 ≤ 2 * μ by positivity)
      have hid : (μ * ‖x t - xbar‖ - (L : ℝ) * ‖v t‖) ^ 2 / (2 * μ) =
          μ / 2 * ‖x t - xbar‖ ^ 2 + ((L : ℝ) ^ 2 / (2 * μ)) * ‖v t‖ ^ 2 -
          ‖x t - xbar‖ * ((L : ℝ) * ‖v t‖) := by
        field_simp [ne_of_gt hμ] <;> ring
      rw [hid] at hs
      linarith only [hs]
    have strong_bound : -inner ℝ (x t - xbar) (gradf (x t)) +
        μ / 2 * ‖x t - xbar‖ ^ 2 ≤ f xbar - f (x t) := by
      rw [← inner_neg_left, neg_sub, real_inner_comm]
      exact hstrong (x t)
    have cross_bound : ‖v t‖ ^ 2 + inner ℝ (x t - xbar) (a t) ≤
        A * ‖v t‖ ^ 2 - (f (x t) - f xbar) := by
      rw [ha, inner_sub_right, inner_neg_right]
      dsimp [A]
      linarith only [damp_bound, young_bound, strong_bound]
    have hvcoef : C1 ≤ α - eps * A := min_le_left _ _
    have hgcoef : C1 ≤ eps := min_le_right _ _
    have hscaled := mul_le_mul_of_nonneg_left (hupper t) hC2_pos.le
    have hCB : C2 * B = C1 := div_mul_cancel₀ _ hB_pos.ne'
    rw [← mul_assoc, hCB] at hscaled
    rw [hd.deriv]
    linarith only [hlam, hscaled, mul_le_mul_of_nonneg_left cross_bound heps_nonneg,
      mul_le_mul_of_nonneg_right hvcoef (sq_nonneg ‖v t‖),
      mul_le_mul_of_nonneg_right hgcoef (hgap t)]
  let Htail : ℝ → ℝ := fun s => hε (t1 + s)
  have hHAC (T : ℝ) (hT : 0 < T) : AbsolutelyContinuousOnInterval Htail 0 T :=
    ac_translate_nonneg hε ht1 hT.le (hAC (t1 + T) (by linarith))
  have hHderiv : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
      deriv Htail s ≤ (-C2) * Htail s + (fun _ : ℝ => (0 : ℝ)) s := by
    have hfull := (ae_restrict_iff' measurableSet_Ioi).mp htail_deriv
    have htrans := (measurePreserving_add_left volume t1).quasiMeasurePreserving.ae hfull
    filter_upwards [ae_restrict_of_ae htrans, ae_restrict_mem measurableSet_Ioi] with s h hs
    have hs' : 0 < s := hs
    obtain ⟨hd, hineq⟩ := h (show 0 < t1 + s by linarith only [ht1, hs'])
      (le_add_of_nonneg_right hs'.le)
    have hcomp := hd.hasDerivAt.comp_const_add t1 s
    change deriv (fun u => hε (t1 + u)) s ≤ -C2 * hε (t1 + s) + 0
    rw [hcomp.deriv, add_zero]
    exact hineq
  have hG := Attouch_Bot_Csetnek_Closed_loop_damping_2023.gronwall_inequality
    Htail (fun _ => -C2) (fun _ => 0) (fun s _ => hε_nonneg (t1 + s)) hHAC
    (fun T _ => continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
    (fun T _ => continuous_const.continuousOn.integrableOn_compact isCompact_Icc) hHderiv
  have hdecay (s : ℝ) (hs : 0 ≤ s) :
      hε (t1 + s) ≤ Real.exp (-C2 * s) * hε t1 := by
    have hint : (∫ u in Set.Icc 0 s, (-C2 : ℝ)) = -C2 * s := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs,
        intervalIntegral.integral_const]
      ring
    simpa [Htail, hint] using hG s hs
  let D : ℝ := 1 + max (hε t1) (B * (2 * E0))
  have hD : 0 < D := by
    dsimp [D]
    linarith [le_max_left (hε t1) (B * (2 * E0)), hε_nonneg t1]
  have hbound (t : ℝ) (ht : 0 ≤ t) : hε t ≤ D * Real.exp (-C2 * (t - t1)) := by
    by_cases ht' : t1 ≤ t
    · have hd := hdecay (t - t1) (sub_nonneg.mpr ht')
      have hD' : hε t1 ≤ D := by
        dsimp [D]
        linarith [le_max_left (hε t1) (B * (2 * E0))]
      rw [show t1 + (t - t1) = t by ring] at hd
      rw [mul_comm D]
      exact hd.trans (mul_le_mul_of_nonneg_left hD' (Real.exp_pos _).le)
    · have hE := hE_le t ht
      have hsum : ‖v t‖ ^ 2 + f (x t) - f xbar ≤ 2 * E0 := by
        linarith only [hE, hsInf_le_xbar, hgap t]
      have hD' : B * (2 * E0) ≤ D := by
        dsimp [D]
        linarith [le_max_right (hε t1) (B * (2 * E0))]
      have he : 1 ≤ Real.exp (-C2 * (t - t1)) :=
        Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hC2_pos.le)
          (sub_nonpos.mpr (le_of_not_ge ht')))
      calc
        hε t ≤ B * (‖v t‖ ^ 2 + f (x t) - f xbar) := hupper t
        _ ≤ B * (2 * E0) := mul_le_mul_of_nonneg_left hsum hB_pos.le
        _ ≤ D := hD'
        _ ≤ D * Real.exp (-C2 * (t - t1)) := le_mul_of_one_le_right hD.le he
  let Q : ℝ := D * Real.exp (C2 * t1) / C3
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let rate : ℝ := C2 / 2
  let Mx : ℝ := Real.sqrt (2 * Q / μ)
  let Mv : ℝ := Real.sqrt Q
  let C : ℝ := Q + Mx + Mv
  have hrate : 0 < rate := by dsimp [rate]; positivity
  have hMx : 0 ≤ Mx := Real.sqrt_nonneg _
  have hMv : 0 ≤ Mv := Real.sqrt_nonneg _
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, rate, hC, hrate, fun t ht => ?_⟩
  have hsum : ‖v t‖ ^ 2 + (f (x t) - f xbar) ≤ Q * (Real.exp (-rate * t)) ^ 2 := by
    have hb := (hlower t).trans (hbound t ht)
    have hb' : ‖v t‖ ^ 2 + f (x t) - f xbar ≤
        D * Real.exp (-C2 * (t - t1)) / C3 :=
      (le_div_iff₀ hC3_pos).2 (by simpa only [mul_comm] using hb)
    have hexp : Real.exp (-C2 * (t - t1)) =
        Real.exp (C2 * t1) * (Real.exp (-rate * t)) ^ 2 := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [rate]
      ring
    rw [hexp] at hb'
    dsimp [Q]
    linarith only [hb', show D * (Real.exp (C2 * t1) * Real.exp (-rate * t) ^ 2) / C3 =
      D * Real.exp (C2 * t1) / C3 * Real.exp (-rate * t) ^ 2 by ring]
  have hv_sq : ‖v t‖ ^ 2 ≤ (Mv * Real.exp (-rate * t)) ^ 2 := by
    rw [mul_pow, show Mv ^ 2 = Q from Real.sq_sqrt hQ.le]
    linarith only [hsum, hgap t]
  have hx_sq : ‖x t - xbar‖ ^ 2 ≤ (Mx * Real.exp (-rate * t)) ^ 2 := by
    rw [mul_pow, show Mx ^ 2 = 2 * Q / μ from Real.sq_sqrt (by positivity)]
    have hg : (μ / 2) * ‖x t - xbar‖ ^ 2 ≤ Q * Real.exp (-rate * t) ^ 2 := by
      linarith only [hgap_xsq t, hsum, sq_nonneg ‖v t‖]
    have hg' := (le_div_iff₀ hμ).2
      (show ‖x t - xbar‖ ^ 2 * μ ≤ 2 * (Q * Real.exp (-rate * t) ^ 2) by
        linarith only [hg])
    convert hg' using 1 <;> ring
  have he : 0 < Real.exp (-rate * t) := Real.exp_pos _
  have he_le : Real.exp (-rate * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) ht)
  have hQ_le : Q ≤ C := by dsimp [C]; linarith
  have hMx_le : Mx ≤ C := by dsimp [C]; linarith
  have hMv_le : Mv ≤ C := by dsimp [C]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hg : f (x t) - f xbar ≤ Q * (Real.exp (-rate * t)) ^ 2 := by
      linarith only [hsum, sq_nonneg ‖v t‖]
    calc
      _ ≤ Q * (Real.exp (-rate * t)) ^ 2 := hg
      _ ≤ Q * Real.exp (-rate * t) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right he.le he_le) hQ.le
      _ ≤ C * Real.exp (-rate * t) := mul_le_mul_of_nonneg_right hQ_le he.le
  · exact (le_of_sq_le_sq hx_sq (mul_nonneg hMx he.le)).trans
      (mul_le_mul_of_nonneg_right hMx_le he.le)
  · exact (le_of_sq_le_sq hv_sq (mul_nonneg hMv he.le)).trans
      (mul_le_mul_of_nonneg_right hMv_le he.le)
