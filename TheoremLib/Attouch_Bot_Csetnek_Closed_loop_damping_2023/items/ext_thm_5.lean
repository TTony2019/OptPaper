import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_2
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_4
import Foundation.Differentiation.MoreauGradient
import Foundation.Hilbert.WeakConvergence

open ERealFunction
open Attouch_Bot_Csetnek_Closed_loop_damping_2023
open Filter

/- EXTERNAL DEPENDENCY: Yosida approximation and subdifferential graph convergence
   Source: Brezis (1973), Theorem 3.1; Attouch (1984), Theorem 3.66.
-/
private theorem yosida_real_mem_gammaZero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {φ : H → ℝ} (hc : Continuous φ)
    (hv : ConvexOn ℝ Set.univ φ) : φ.toEReal ∈ Γ₀(H) := by
  rw [mem_gammaZero_iff]
  refine ⟨(continuous_coe_real_ereal.comp hc).lowerSemicontinuous, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.effectiveDomain_toEReal]
    exact Set.univ_nonempty
  · rw [Function.effectiveDomain_toEReal]
  · intro x _ y _ a ha₀ ha₁
    have h : φ (a • x + (1 - a) • y) ≤ a * φ x + (1 - a) * φ y := by
      simpa [smul_eq_mul] using hv.2 (Set.mem_univ x) (Set.mem_univ y) ha₀.le
        (sub_nonneg.mpr ha₁.le) (show a + (1 - a) = 1 by ring)
    have he : ((φ (a • x + (1 - a) • y) : ℝ) : EReal) ≤
        ((a * φ x + (1 - a) * φ y : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr h
    simpa [Function.toEReal_apply, EReal.coe_mul, EReal.coe_add] using he

private theorem mosco_real_convexOn {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → ℝ}
    (h : Convex ℝ (epigraph (fun x ↦ (f x : EReal)))) : _root_.ConvexOn ℝ Set.univ f := by
  rw [convexOn_iff_forall_pos]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hx : (x, f x) ∈ epigraph (fun x ↦ (f x : EReal)) := by
    rw [mem_epigraph_iff]
  have hy : (y, f y) ∈ epigraph (fun x ↦ (f x : EReal)) := by
    rw [mem_epigraph_iff]
  have hxy := h hx hy ha.le hb.le hab
  change (f (a • x + b • y) : EReal) ≤ ((a * f x + b * f y : ℝ) : EReal) at hxy
  exact EReal.coe_le_coe_iff.mp hxy

private theorem mosco_real_subgradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {p w : H} :
    w ∈ subdifferential (fun x ↦ (f x : EReal)) p ↔
      ∀ r, inner ℝ (r - p) w + f p ≤ f r := by
  constructor
  · intro hw r
    have h := (mem_subdifferential_iff _ _ _).mp hw r
    change (inner ℝ (r - p) w : EReal) + (f p : EReal) ≤ (f r : EReal) at h
    rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  · intro hw
    rw [mem_subdifferential_iff]
    intro r
    change (inner ℝ (r - p) w : EReal) + (f p : EReal) ≤ (f r : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hw r

private theorem mosco_segment_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} (hf : _root_.ConvexOn ℝ Set.univ f)
    {z w p r : H} (hp : z + w - p ∈ subdifferential (fun x ↦ (f x : EReal)) p)
    {ε : ℝ} (hε : 0 < ε) (hbad : ε ≤ ‖p - r‖) (hr : ‖z - r‖ ≤ ε / 2) :
    ∃ q, ‖q - r‖ = ε ∧ f q - inner ℝ (q - z) w ≤ f r - inner ℝ (r - z) w - ε ^ 2 / 2 := by
  let d := p - r
  let D := ‖d‖
  let c := ε / D
  have hD : 0 < D := hε.trans_le hbad
  have hc : 0 ≤ c := div_nonneg hε.le hD.le
  have hc₁ : c ≤ 1 := (div_le_one hD).2 hbad
  have hcD : c * D = ε := div_mul_cancel₀ _ hD.ne'
  let q := (1 - c) • r + c • p
  have hqr : q - r = c • d := by
    dsimp [q, d]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hnorm : ‖q - r‖ = ε := by
    rw [hqr, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hcD]
  refine ⟨q, hnorm, ?_⟩
  have hconv : f q ≤ (1 - c) * f r + c * f p :=
    hf.2 (Set.mem_univ r) (Set.mem_univ p) (sub_nonneg.mpr hc₁) hc (by ring)
  have hsupport := mosco_real_subgradient.mp hp r
  have hinner : inner ℝ (r - p) (z + w - p) =
      D ^ 2 - inner ℝ d (z - r) - inner ℝ d w := by
    rw [show r - p = -d by dsimp [d]; abel,
      show z + w - p = (z - r) + w - d by dsimp [d]; abel,
      inner_neg_left, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq]
    dsimp [D]
    ring
  rw [hinner] at hsupport
  have hcross : inner ℝ d (z - r) ≤ D ^ 2 / 2 := calc
    _ ≤ D * ‖z - r‖ := real_inner_le_norm _ _
    _ ≤ D * (ε / 2) := mul_le_mul_of_nonneg_left hr hD.le
    _ ≤ D ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hbad hD.le]
  have hdrop : c * (D ^ 2 - inner ℝ d (z - r)) ≥ ε ^ 2 / 2 := calc
    _ ≥ c * (D ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hc
    _ = ε * D / 2 := by linear_combination D / 2 * hcD
    _ ≥ ε ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hbad hε.le]
  have hqz : inner ℝ (q - z) w = inner ℝ (r - z) w + c * inner ℝ d w := by
    rw [show q - z = (r - z) + (q - r) by abel, inner_add_left, hqr, real_inner_smul_left]
  rw [hqz]
  nlinarith only [hconv, hdrop, mul_le_mul_of_nonneg_left hsupport hc]

private theorem mosco_tendsto_extend {X : Type*} [TopologicalSpace X]
    {s : ℕ → ℕ} (hs : StrictMono s) {u : ℕ → X} {x : X}
    (hu : Tendsto u atTop (nhds x)) :
    Tendsto (Function.extend s u (fun _ ↦ x)) atTop (nhds x) := by
  rw [Filter.tendsto_def] at hu ⊢
  intro U hU
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu U hU)
  refine eventually_atTop.mpr ⟨s N, fun n hn ↦ ?_⟩
  change Function.extend s u (fun _ ↦ x) n ∈ U
  by_cases h : ∃ k, s k = n
  · obtain ⟨k, rfl⟩ := h
    rw [hs.injective.extend_apply]
    exact hN k (hs.le_iff_le.mp hn)
  · rw [Function.extend_apply' _ _ _ h]
    exact mem_of_mem_nhds hU

private theorem mosco_real_graph_recovery {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {Ψ : ℕ → H → ℝ}
    (hMosco : MoscoConverges (fun n x ↦ (Ψ n x : EReal)) (fun x ↦ (φ x : EReal)))
    {z w : H} (hw : w ∈ subdifferential (fun x ↦ (φ x : EReal)) z) :
    ∃ p v : ℕ → H, Tendsto p atTop (nhds z) ∧ Tendsto v atTop (nhds w) ∧
      ∀ n, v n ∈ subdifferential (fun x ↦ (Ψ n x : EReal)) (p n) := by
  classical
  rcases hMosco with ⟨hΨ, _, hlow, hrec⟩
  obtain ⟨r, hr, hval⟩ := hrec z
  have hval : Tendsto (fun n ↦ Ψ n (r n)) atTop (nhds (φ z)) := EReal.tendsto_coe.mp hval
  have hc (n : ℕ) : _root_.ConvexOn ℝ Set.univ (Ψ n) := mosco_real_convexOn (hΨ n).1
  have hΓ (n : ℕ) : (Ψ n).toEReal ∈ Γ₀(H) := by
    rw [mem_gammaZero_iff]
    refine ⟨(hΨ n).2.1, ?_, ?_, ?_⟩
    · rw [Function.effectiveDomain_toEReal]
      exact Set.univ_nonempty
    · rw [Function.effectiveDomain_toEReal]
    · intro x _ y _ a ha hb
      have h := (hc n).2 (Set.mem_univ x) (Set.mem_univ y) ha.le
        (sub_nonneg.mpr hb.le) (show a + (1 - a) = 1 by ring)
      have he := EReal.coe_le_coe_iff.mpr h
      simpa [Function.toEReal_apply, EReal.coe_mul, EReal.coe_add, smul_eq_mul] using he
  let γ : PosReal := ⟨1, zero_lt_one⟩
  let p (n : ℕ) := Prox[γ, (Ψ n).toEReal, hΓ n] (z + w)
  have hp (n : ℕ) : z + w - p n ∈ subdifferential (fun x ↦ (Ψ n x : EReal)) (p n) := by
    simpa [p, γ] using scaledProximityOperator_residual_mem (hΓ n) γ (z + w)
  have hpr : Tendsto p atTop (nhds z) := by
    suffices h : Tendsto (fun n ↦ p n - r n) atTop (nhds (0 : H)) by
      simpa using h.add hr
    by_contra h
    rw [Metric.tendsto_nhds] at h
    push_neg at h
    obtain ⟨ε, hε, hbad⟩ := h
    have hclose : ∀ᶠ n in atTop, ‖z - r n‖ ≤ ε / 2 := by
      filter_upwards [Metric.tendsto_nhds.mp hr (ε / 2) (by positivity)] with n hn
      rw [dist_comm, dist_eq_norm] at hn
      exact hn.le
    have hlarge : ∃ᶠ n in atTop, ε ≤ ‖p n - r n‖ ∧ ‖z - r n‖ ≤ ε / 2 := by
      simpa [dist_eq_norm] using hbad.and_eventually hclose
    -- Cut each bad segment at a fixed distance from the recovery point.
    obtain ⟨s, hs, hseg⟩ := extraction_of_frequently_atTop hlarge
    choose q hnorm hdrop using fun k ↦ mosco_segment_descent (hc (s k)) (hp (s k))
      hε (hseg k).1 (hseg k).2
    have hb : Bornology.IsBounded (Set.range q) := by
      apply (Metric.isBounded_closedBall (x := z) (r := ε + ε / 2)).subset
      rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc
        ‖q k - z‖ ≤ ‖q k - r (s k)‖ + ‖r (s k) - z‖ := by
          rw [show q k - z = (q k - r (s k)) + (r (s k) - z) by abel]
          exact norm_add_le _ _
        _ ≤ ε + ε / 2 := by
          rw [hnorm, norm_sub_rev (r (s k)) z]
          exact add_le_add_right (hseg k).2 ε
    obtain ⟨y, τ, hτ, hy⟩ := bounded_sequence_has_weakly_convergent_subsequence q hb
    let σ := s ∘ τ
    have hσ : StrictMono σ := hs.comp hτ
    -- Fill the indices off the subsequence with its weak limit to apply the Mosco lower bound.
    let Q := Function.extend σ (fun k ↦ q (τ k)) (fun _ ↦ y)
    have hQ (k : ℕ) : Q (σ k) = q (τ k) := hσ.injective.extend_apply _ _ _
    have hweak (u : H) : Tendsto (fun n ↦ inner ℝ (Q n) u) atTop (nhds (inner ℝ y u)) := by
      have h := mosco_tendsto_extend hσ hy
      have h' := ((weakSpace_continuous_inner_right u).tendsto (toWeakSpace ℝ H y)).comp h
      apply h'.congr
      intro n
      simp only [Function.comp_apply]
      by_cases hn : ∃ k, σ k = n
      · obtain ⟨k, rfl⟩ := hn
        rw [hσ.injective.extend_apply, hQ]
        rfl
      · rw [Function.extend_apply' _ _ _ hn]
        unfold Q
        rw [Function.extend_apply' _ _ _ hn]
        rfl
    have hupper : Tendsto
        (fun n ↦ Ψ n (r n) - inner ℝ (r n - z) w + inner ℝ (Q n - z) w)
        atTop (nhds (φ z + inner ℝ (y - z) w)) := by
      have hr' : Tendsto (fun n ↦ inner ℝ (r n - z) w) atTop
          (nhds (inner ℝ (z - z) w)) := (hr.sub tendsto_const_nhds).inner tendsto_const_nhds
      have hQ' := (hweak w).sub (tendsto_const_nhds (x := inner ℝ z w))
      simpa [inner_sub_left] using (hval.sub hr').add hQ'
    have hsmall := hupper.eventually_lt_const (show φ z + inner ℝ (y - z) w <
      φ z + inner ℝ (y - z) w + ε ^ 2 / 4 by linarith [sq_pos_of_pos hε])
    let b := φ z + inner ℝ (y - z) w - ε ^ 2 / 4
    have hbound : ∃ᶠ n in atTop, (Ψ n (Q n) : EReal) ≤ (b : EReal) := by
      have hσsmall := hσ.tendsto_atTop.eventually hsmall
      apply hσ.tendsto_atTop.frequently
      apply hσsmall.frequently.mono
      intro k hk
      apply EReal.coe_le_coe_iff.mpr
      change Ψ (σ k) (Q (σ k)) ≤ b
      change Ψ (σ k) (r (σ k)) - inner ℝ (r (σ k) - z) w + inner ℝ (Q (σ k) - z) w <
        φ z + inner ℝ (y - z) w + ε ^ 2 / 4 at hk
      rw [hQ] at hk ⊢
      have hd := hdrop (τ k)
      change Ψ (σ k) (q (τ k)) - inner ℝ (q (τ k) - z) w ≤
        Ψ (σ k) (r (σ k)) - inner ℝ (r (σ k) - z) w - ε ^ 2 / 2 at hd
      dsimp [b]
      linarith only [hk, hd]
    have hlim : φ y ≤ b :=
      EReal.coe_le_coe_iff.mp ((hlow Q y hweak).trans (liminf_le_of_frequently_le hbound))
    have hsupport := mosco_real_subgradient.mp hw y
    dsimp [b] at hlim
    nlinarith only [hlim, hsupport, sq_pos_of_pos hε]
  refine ⟨p, fun n ↦ z + w - p n, hpr, ?_, hp⟩
  simpa only [add_sub_cancel_left] using (tendsto_const_nhds (x := z + w)).sub hpr

/-- Norm graph convergence of convex subdifferentials under finite-valued Mosco convergence. -/
theorem mosco_real_subdifferential_graph_converges {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {Ψ : ℕ → H → ℝ}
    (hMosco : MoscoConverges (fun n x ↦ (Ψ n x : EReal)) (fun x ↦ (φ x : EReal))) :
    (∀ z w, w ∈ subdifferential (fun x ↦ (φ x : EReal)) z →
      ∃ p v : ℕ → H, Tendsto p atTop (nhds z) ∧ Tendsto v atTop (nhds w) ∧
        ∀ n, v n ∈ subdifferential (fun x ↦ (Ψ n x : EReal)) (p n)) ∧
    ∀ (p v : ℕ → H) z w, Tendsto p atTop (nhds z) → Tendsto v atTop (nhds w) →
      (∀ n, v n ∈ subdifferential (fun x ↦ (Ψ n x : EReal)) (p n)) →
      w ∈ subdifferential (fun x ↦ (φ x : EReal)) z := by
  refine ⟨fun _ _ hw ↦ mosco_real_graph_recovery hMosco hw, ?_⟩
  intro p v z w hp hv hsub
  rcases hMosco with ⟨_, _, hlow, hrec⟩
  apply mosco_real_subgradient.mpr
  intro y
  obtain ⟨r, hr, hval⟩ := hrec y
  have hval : Tendsto (fun n ↦ Ψ n (r n)) atTop (nhds (φ y)) := EReal.tendsto_coe.mp hval
  have hupper : Tendsto (fun n ↦ Ψ n (r n) - inner ℝ (r n - p n) (v n)) atTop
      (nhds (φ y - inner ℝ (y - z) w)) := hval.sub ((hr.sub hp).inner hv)
  have hlo := hlow p z fun q ↦ hp.inner tendsto_const_nhds
  suffices h : φ z ≤ φ y - inner ℝ (y - z) w by linarith only [h]
  by_contra! h
  let b := (φ y - inner ℝ (y - z) w + φ z) / 2
  have hb : φ y - inner ℝ (y - z) w < b := by dsimp [b]; linarith only [h]
  have hbound : ∃ᶠ n in atTop, (Ψ n (p n) : EReal) ≤ (b : EReal) := by
    apply (hupper.eventually_lt_const hb).frequently.mono
    intro n hn
    apply EReal.coe_le_coe_iff.mpr
    have h := mosco_real_subgradient.mp (hsub n) (r n)
    linarith only [h, hn]
  have h' := EReal.coe_le_coe_iff.mp (hlo.trans (liminf_le_of_frequently_le hbound))
  dsimp [b] at h'
  linarith only [h, h']

theorem yosida_and_mosco_graph_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (φ : H → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ) :
    ∃ proxφ : H → H, IsProximalMap φ ρ proxφ ∧
      ContDiff ℝ 1 (fun x : H => (({}^[⟨ρ, hρ⟩] φ) x).toReal) ∧
      (∀ z q, HasDerivAt (fun s : ℝ ↦ (({}^[⟨ρ, hρ⟩] φ) (z + s • q)).toReal)
        (inner ℝ (yosidaApproximation proxφ ρ hρ z) q) 0) ∧
      (∀ z w, w ∈ subdifferential (fun x => (φ x : EReal)) z →
        (∀ q ∈ subdifferential (fun x => (φ x : EReal)) z, ‖w‖ ≤ ‖q‖) →
        ‖yosidaApproximation proxφ ρ hρ z‖ ≤ ‖w‖) ∧
      (∀ z w, ‖yosidaApproximation proxφ ρ hρ z - yosidaApproximation proxφ ρ hρ w‖ ≤ ρ⁻¹ * ‖z - w‖) ∧
      (∀ (Ψ : ℕ → H → ℝ),
        MoscoConverges (fun n x ↦ (Ψ n x : EReal)) (fun x ↦ (φ x : EReal)) →
        ∀ z w, w ∈ subdifferential (fun x => (φ x : EReal)) z →
    ∃ zₙ wₙ : ℕ → H, Filter.Tendsto zₙ Filter.atTop (nhds z) ∧
            (∀ q : H, Filter.Tendsto (fun n => inner ℝ (wₙ n) q) Filter.atTop
              (nhds (inner ℝ w q))) ∧
    ∀ n, wₙ n ∈ subdifferential (fun x => ((Ψ n) x : EReal)) (zₙ n)) := by
  let γ : PosReal := ⟨ρ, hρ⟩
  let f := φ.toEReal
  let hΓ := yosida_real_mem_gammaZero hcont hconv
  let p := Prox[γ, f, hΓ]
  let G := fun x ↦ yosidaApproximation p ρ hρ x
  let E := fun x : H ↦ (({}^[γ] f) x).toReal
  have hgrad (x : H) : HasGradientAt E (G x) x :=
    moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero f γ hΓ x
  have hgrad_eq : gradient E = G :=
    funext fun x ↦ (hgrad x).gradient
  have hlip : LipschitzWith (Real.toNNReal ρ⁻¹) G := by
    rw [← hgrad_eq]
    exact lipschitzWith_inv_of_gradient_moreauEnvelope_toReal_of_mem_gammaZero f γ hΓ
  refine ⟨p, ⟨hρ, hconv, hcont, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have hp := (proximal_moreau_yosida f hΓ γ u).1
    have hscale : γ • f = Function.toEReal (fun x ↦ ρ * φ x) := by
      ext x
      change (γ : ℝ) * (f x : EReal) = (ρ * φ x : ℝ)
      exact (EReal.coe_mul _ _).symm
    rw [hscale] at hp
    exact hp
  · change ContDiff ℝ 1 E
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (hgrad x).differentiableAt, by simp, ?_⟩
    rw [contDiff_zero]
    have hfderiv : fderiv ℝ E = fun x ↦ innerSL ℝ (G x) :=
      funext fun x ↦ (hgrad x).hasFDerivAt.fderiv
    rw [hfderiv]
    exact (innerSL ℝ).continuous.comp hlip.continuous
  · intro z q
    change HasDerivAt (fun s : ℝ ↦ E (z + s • q)) (inner ℝ (G z) q) 0
    have ha : HasDerivAt (fun s : ℝ ↦ z + s • q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add z
    have hd : HasFDerivAt E (innerSL ℝ (G z)) (z + (0 : ℝ) • q) := by
      simpa using (hgrad z).hasFDerivAt
    exact hd.comp_hasDerivAt 0 ha
  · intro z w hw _
    change ‖G z‖ ≤ ‖w‖
    have hG : G z ∈ subdifferential (fun x ↦ (φ x : EReal)) (p z) :=
      scaledProximityOperator_residual_mem hΓ γ z
    have hsub : z - p z = ρ • G z := by
      simp [G, yosidaApproximation, smul_smul, hρ.ne']
    have hm := isMonotone_subdifferential (fun x ↦ (φ x : EReal))
      ⟨by simp, ⟨0, by simp⟩⟩ w hw (G z) hG
    rw [hsub, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq] at hm
    have hsq := sub_nonneg.mp (nonneg_of_mul_nonneg_right hm hρ)
    by_cases hGz : G z = 0
    · simp [hGz]
    · apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hGz)
      simpa only [pow_two] using hsq.trans (real_inner_le_norm w (G z))
  · intro z w
    have h := hlip.dist_le_mul z w
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hρ.le)] at h
    exact h
  · intro Ψ hMosco z w hw
    obtain ⟨p, v, hp, hv, hsub⟩ := (mosco_real_subdifferential_graph_converges hMosco).1 z w hw
    exact ⟨p, v, hp, fun q ↦ hv.inner tendsto_const_nhds, hsub⟩
