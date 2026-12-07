import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_2
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_2

set_option maxHeartbeats 800000

namespace AttouchBalhagChbaniRiahi2022

/-- The supporting-hyperplane inequality, in the form used by the energy
calculation below. -/
private theorem convex_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ)
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f) (u v : H) :
    f u - f v ≤ inner ℝ (gradient f u) (u - v) := by
  let L : ℝ → H := AffineMap.lineMap u v
  have hline : ConvexOn ℝ Set.univ (fun s : ℝ => f (L s)) := by
    simpa only [L, Function.comp_apply, Set.preimage_univ] using
      hconv.comp_affineMap (AffineMap.lineMap u v)
  have hLderiv : HasDerivAt L (v - u) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) u).add
      ((hasDerivAt_id 0).smul_const (v - u)) using 1
    · ext s
      simp [L, AffineMap.lineMap_apply_module']
      module
    · simp
  have hderiv : HasDerivAt (fun s : ℝ => f (L s))
      (inner ℝ (gradient f u) (v - u)) 0 := by
    have hfL : HasFDerivAt f (innerSL ℝ (gradient f u)) (L 0) := by
      convert (hdf u).hasFDerivAt using 1
      ext w
      exact inner_gradient_left (hdf u)
      simp [L, AffineMap.lineMap_apply_module']
    simpa [L, AffineMap.lineMap_apply_module'] using hfL.comp_hasDerivAt 0 hLderiv
  have hslope := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hderiv
  simp [slope, L, AffineMap.lineMap_apply_module'] at hslope
  have hinter : inner ℝ (gradient f u) (v - u) = -inner ℝ (gradient f u) (u - v) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [hinter] at hslope
  linarith

/-- Cancellation of the Hessian term in the derivative of the shifted velocity. -/
private theorem shiftedVelocity_hasDerivWithinAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (γ β b : ℝ → ℝ)
    (hx : IsClassicalIGSSolution t₀ f x γ β b)
    (hβ : DifferentiableOn ℝ β (Set.Ici t₀)) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt
      (fun s => derivWithin x (Set.Ici t₀) s + β s • gradient f (x s))
      (-γ t • derivWithin x (Set.Ici t₀) t +
        (derivWithin β (Set.Ici t₀) t - b t) • gradient f (x t)) (Set.Ici t₀) t := by
  have hunique := uniqueDiffOn_Ici t₀
  have hv := (hx.1.derivWithin hunique (m := 1) (by norm_num)).differentiableOn
    one_ne_zero t ht
  have hx' := (hx.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  obtain ⟨_, hessian, higs⟩ := hx.2.2 t ht
  have hg := hessian.hasFDerivAt.comp_hasDerivWithinAt t hx'
  have hw := hv.hasDerivWithinAt.add ((hβ t ht).hasDerivWithinAt.smul hg)
  have hacc :
      derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t =
        -(γ t • derivWithin x (Set.Ici t₀) t +
          β t • (fderiv ℝ (gradient f) (x t)) (derivWithin x (Set.Ici t₀) t) +
          b t • gradient f (x t)) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using higs)
  convert hw using 1
  simp only [Function.comp_apply]
  rw [hacc]
  module

/-- Expansion of the energy's quadratic part in the shifted velocity. -/
private theorem lyapunov_quadratic_expand {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (q w : H) (θ σ ξ : ℝ) (hσ : σ ≠ 0) :
    θ * σ ^ 2 / 2 * ‖q + σ⁻¹ • w‖ ^ 2 + ξ / 2 * ‖q‖ ^ 2 =
      (θ * σ ^ 2 + ξ) / 2 * ‖q‖ ^ 2 + θ * σ * inner ℝ q w + θ / 2 * ‖w‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm w q]
  field_simp
  ring

/-- Nonnegativity of the Lyapunov energy at a minimizer. -/
theorem lyapunovEnergy_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t₀ : ℝ) (f : H → ℝ) (x grad : ℝ → H) (b c θ σ ξ β : ℝ → ℝ) (z : H)
    (hz : z ∈ Optimization.argminSet f)
    (hb_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ b t)
    (hθ_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ θ t)
    (hξ_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ ξ t)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    0 ≤ lyapunovEnergy f x grad z b c θ σ ξ β t := by
  unfold lyapunovEnergy
  have hgap : 0 ≤ f (x t) - f z := sub_nonneg.mpr (hz (x t))
  have hvalue : 0 ≤ c t ^ 2 * b t * (f (x t) - f z) := by
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hb_nonneg t ht)) hgap
  have hvelocity : 0 ≤ θ t * σ t ^ 2 / 2 * ‖lyapunovVelocity x grad z β σ t‖ ^ 2 := by
    exact mul_nonneg
      (div_nonneg (mul_nonneg (hθ_nonneg t ht) (sq_nonneg _)) (by norm_num))
      (sq_nonneg _)
  have hanchor : 0 ≤ ξ t / 2 * ‖x t - z‖ ^ 2 := by
    exact mul_nonneg (div_nonneg (hξ_nonneg t ht) (by norm_num)) (sq_nonneg _)
  linarith

/-- Theorem 2.1 on the trajectory interval, with the initial velocity taken from the right. -/
theorem theorem_2_1_on {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (γ β b c θ σ ξ : ℝ → ℝ) (z : H)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f) (hz : z ∈ Optimization.argminSet f)
    (hx : IsClassicalIGSSolution t₀ f x γ β b)
    (hL : LyapunovConditionsOn t₀ γ β b c θ σ ξ)
    (_hγ : ContDiffOn ℝ 1 γ (Set.Ici t₀))
    (hβ : ContDiffOn ℝ 1 β (Set.Ici t₀))
    (hb : ContDiffOn ℝ 1 b (Set.Ici t₀))
    (hθ_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ θ t)
    (hξ_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ ξ t)
    (hσ_ne : ∀ t ∈ Set.Ici t₀, σ t ≠ 0)
    (hcb_pos : ∀ t ∈ Set.Ici t₀, 0 < c t ^ 2 * b t) :
    let E := fun t : Set.Ici t₀ => lyapunovEnergyOn t₀ f x z hz b c θ σ ξ β t
      (hx.1.differentiableOn (by norm_num) t t.property) (hf.2 (x t)) (hσ_ne t t.property)
    Antitone E ∧
      (∀ t : Set.Ici t₀, f (x t) - f z ≤ E ⟨t₀, Set.self_mem_Ici⟩ / (c t ^ 2 * b t)) ∧
      (∀ t : Set.Ici t₀, c t ^ 2 * b t * (f (x t) - f z) ≤ E ⟨t₀, Set.self_mem_Ici⟩) ∧
      TailIntegrable t₀ (fun t =>
        (θ t * b t * σ t -
          derivWithin (fun s => c s ^ 2 * b s + β s * θ s * σ s) (Set.Ici t₀) t) *
          (f (x t) - Optimization.minimumValue f)) ∧
      TailIntegrable t₀ (fun t =>
        (b t * θ t * β t - derivWithin (fun s => θ s * β s ^ 2) (Set.Ici t₀) t / 2) *
          ‖gradient f (x t)‖ ^ 2) := by
  let I := Set.Ici t₀
  let v := derivWithin x I
  let g := fun t => gradient f (x t)
  let q := fun t => x t - z
  let w := fun t => v t + β t • g t
  let W := fun t => c t ^ 2 * b t
  let K := fun t => θ t * σ t
  let A := fun t => θ t * σ t ^ 2 + ξ t
  let F₁ := fun t => β t * θ t * σ t
  let F₂ := fun t => W t + F₁ t
  let F₃ := fun t => β t * θ t
  let T := fun t => θ t * β t ^ 2
  let gap := fun t => f (x t) - f z
  let E := fun t => W t * gap t + (A t / 2) * ‖q t‖ ^ 2 +
    K t * inner ℝ (q t) (w t) + (θ t / 2) * ‖w t‖ ^ 2
  let Dv := fun t => (θ t * b t * σ t - derivWithin F₂ I t) * gap t
  let Dg := fun t => (b t * θ t * β t - derivWithin T I t / 2) * ‖g t‖ ^ 2
  obtain ⟨hF₁, hF₂, hF₃, hK, hA, hθ, _, hconditions⟩ := hL
  have hW : DifferentiableOn ℝ W I := by
    convert (show DifferentiableOn ℝ F₂ I from hF₂).sub hF₁ using 1
    funext t
    simp [F₂, F₁]
  have hg_cont : ContinuousOn g I := hx.2.1.continuousOn
  have hgap_cont : ContinuousOn gap I :=
    (hf.2.continuous.comp_continuousOn hx.1.continuousOn).sub continuousOn_const
  have hgap : ∀ t, 0 ≤ gap t := fun t => sub_nonneg.mpr (hz (x t))
  have hE_eq : ∀ t : Set.Ici t₀, E t =
      lyapunovEnergyOn t₀ f x z hz b c θ σ ξ β t
        (hx.1.differentiableOn (by norm_num) t t.property) (hf.2 (x t)) (hσ_ne t t.property) := by
    intro t
    have h := lyapunov_quadratic_expand (q t) (w t) (θ t) (σ t) (ξ t) (hσ_ne t t.property)
    unfold lyapunovEnergyOn lyapunovVelocityOn
    change E t = W t * gap t + θ t * σ t ^ 2 / 2 * ‖q t + (σ t)⁻¹ • w t‖ ^ 2 +
      ξ t / 2 * ‖q t‖ ^ 2
    dsimp only [E, A, K]
    linarith
  have hE_point : ∀ t ∈ I, W t * gap t ≤ E t := by
    intro t ht
    rw [hE_eq ⟨t, ht⟩]
    unfold lyapunovEnergyOn
    have hkin := mul_nonneg
      (div_nonneg (mul_nonneg (hθ_nonneg t ht) (sq_nonneg (σ t))) (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg ‖lyapunovVelocityOn t₀ f x z β σ ⟨t, ht⟩
        (hx.1.differentiableOn (by norm_num) t ht) (hf.2 (x t)) (hσ_ne t ht)‖)
    have hanchor := mul_nonneg (div_nonneg (hξ_nonneg t ht) (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg ‖x t - z‖)
    change 0 ≤ _ at hkin
    dsimp [W, gap]
    linarith
  have hE_nonneg : ∀ t ∈ I, 0 ≤ E t := by
    intro t ht
    exact (mul_nonneg (hcb_pos t ht).le (hgap t)).trans (hE_point t ht)
  have hderiv : ∀ t ∈ I, ∃ e : ℝ, HasDerivWithinAt E e I t ∧
      0 ≤ Dv t ∧ 0 ≤ Dg t ∧ e + Dv t + Dg t ≤ 0 := by
    intro t ht
    have hu := uniqueDiffOn_Ici t₀ t ht
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hconditions t ht
    have hx' : HasDerivWithinAt x (v t) I t :=
      (hx.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hq' : HasDerivWithinAt q (v t) I t := hx'.sub_const z
    have hw' : HasDerivWithinAt w (-γ t • v t +
        (derivWithin β I t - b t) • g t) I t :=
      shiftedVelocity_hasDerivWithinAt t₀ f x γ β b hx
        (hβ.differentiableOn one_ne_zero) ht
    have hgap' : HasDerivWithinAt gap (inner ℝ (g t) (v t)) I t := by
      have h := (hf.2 (x t)).hasFDerivAt.comp_hasDerivWithinAt t hx'
      simpa only [gap, g, Function.comp_apply, ← inner_gradient_left (hf.2 (x t))] using
        h.sub_const (f z)
    have hW' := (hW t ht).hasDerivWithinAt
    have hK' : HasDerivWithinAt K (derivWithin K I t) I t := (hK t ht).hasDerivWithinAt
    have hA' : HasDerivWithinAt A (derivWithin A I t) I t := (hA t ht).hasDerivWithinAt
    have hθ' := (hθ t ht).hasDerivWithinAt
    have hβ' := (hβ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hF₁' : derivWithin F₁ I t = derivWithin β I t * K t +
        β t * derivWithin K I t := by
      have h := (hβ'.mul hK').derivWithin hu
      have heq : F₁ = β * K := by
        funext s
        dsimp [F₁, K]
        ring
      rwa [← heq] at h
    have hF₂' : derivWithin F₂ I t = derivWithin W I t + derivWithin F₁ I t :=
      (hW'.add (hF₁ t ht).hasDerivWithinAt).derivWithin hu
    have hF₃' : derivWithin F₃ I t = derivWithin β I t * θ t +
        β t * derivWithin θ I t := (hβ'.mul hθ').derivWithin hu
    have hT' : derivWithin T I t =
        derivWithin θ I t * β t ^ 2 + θ t * (2 * β t * derivWithin β I t) := by
      convert (hθ'.mul (hβ'.pow 2)).derivWithin hu using 1
      simp [I, Pi.pow_apply]
    have hv_nonneg : 0 ≤ Dv t :=
      mul_nonneg (sub_nonneg.mpr (sub_nonpos.mp h₂)) (hgap t)
    have hg_coeff : b t * θ t * β t - derivWithin T I t / 2 =
        -(β t * (β t * derivWithin θ I t + 2 * (derivWithin β I t - b t) * θ t) / 2) := by
      rw [hT']
      ring
    have hg_nonneg : 0 ≤ Dg t := by
      dsimp only [Dg]
      rw [hg_coeff]
      exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg h₇ (by norm_num)))
        (sq_nonneg _)
    have hE' := (((hW'.mul hgap').add ((hA'.div_const 2).mul hq'.norm_sq)).add
      (hK'.mul (hq'.inner ℝ hw'))).add ((hθ'.div_const 2).mul hw'.norm_sq)
    refine ⟨_, hE', hv_nonneg, hg_nonneg, ?_⟩
    have hsupp : gap t ≤ inner ℝ (g t) (q t) :=
      convex_gap_le_inner_gradient f hf.1 hf.2 (x t) z
    have hvalue := mul_le_mul_of_nonpos_left hsupp h₁
    have hanchor := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg h₅ (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg ‖q t‖)
    have hvelocity := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg h₆ (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg ‖v t‖)
    change _ + Dv t + Dg t ≤ 0
    dsimp only [Dg, Dv]
    rw [hg_coeff, hF₂']
    change (derivWithin F₁ I t - θ t * b t * σ t) * inner ℝ (g t) (q t) ≤
      (derivWithin F₁ I t - θ t * b t * σ t) * gap t at hvalue
    change b t * (c t ^ 2 - θ t) + β t * θ t * (σ t - γ t) + derivWithin F₃ I t = 0 at h₃
    change derivWithin K I t + θ t * σ t * (σ t - γ t) + ξ t = 0 at h₄
    change derivWithin A I t / 2 * ‖q t‖ ^ 2 ≤ 0 at hanchor
    simp only [w, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, ← real_inner_self_eq_norm_sq,
      real_inner_comm (q t) (g t),
      real_inner_comm (v t) (g t)] at ⊢ hvalue hanchor hvelocity
    rw [hF₁'] at ⊢ hvalue
    rw [hF₃'] at h₃
    dsimp only [W, A, K, I] at ⊢ hvalue hanchor hvelocity h₃ h₄
    nlinarith only [hvalue, hanchor, hvelocity,
      congrArg (fun k : ℝ => k * inner ℝ (v t) (g t)) h₃,
      congrArg (fun k : ℝ => k * inner ℝ (q t) (v t)) h₄]
  have hE_cont : ContinuousOn E I := by
    intro t ht
    obtain ⟨e, he, _⟩ := hderiv t ht
    exact he.continuousWithinAt
  have hE_deriv : ∀ t ∈ Set.Ioi t₀, HasDerivAt E (deriv E t) t := by
    intro t ht
    obtain ⟨e, he, _⟩ := hderiv t (Set.Ioi_subset_Ici_self ht)
    have he' := he.hasDerivAt (Ici_mem_nhds ht)
    rwa [he'.deriv]
  have hD : ∀ t ∈ Set.Ioi t₀, 0 ≤ Dv t ∧ 0 ≤ Dg t ∧
      deriv E t + Dv t + Dg t ≤ 0 := by
    intro t ht
    obtain ⟨e, he, hbound⟩ := hderiv t (Set.Ioi_subset_Ici_self ht)
    simpa only [(he.hasDerivAt (Ici_mem_nhds ht)).deriv] using hbound
  have hE_anti : AntitoneOn E I := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hE_cont
    · rw [interior_Ici]
      exact fun t ht => (hE_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      obtain ⟨hv, hg, h⟩ := hD t ht
      linarith
  let Eextend := fun t => E (max t₀ t)
  have hmax (t : ℝ) : max t₀ t ∈ I := Set.mem_Ici.mpr (le_max_left _ _)
  have hext : Antitone Eextend := fun _ _ h => hE_anti (hmax _) (hmax _) (max_le_max_left _ h)
  have hlow : BddBelow (Set.range Eextend) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hE_nonneg _ (hmax t)
  have hlim : Filter.Tendsto E Filter.atTop (nhds (⨅ t, Eextend t)) := by
    apply (tendsto_atTop_ciInf hext hlow).congr'
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    exact congrArg E (max_eq_right ht)
  have hInt : MeasureTheory.IntegrableOn (deriv E) (Set.Ioi t₀) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonpos (hE_cont t₀ Set.self_mem_Ici) hE_deriv
      (fun t ht => by obtain ⟨hv, hg, h⟩ := hD t ht; linarith) hlim
  have hmeas {F : ℝ → ℝ} :
      MeasureTheory.AEStronglyMeasurable (fun t => derivWithin F I t)
        (MeasureTheory.volume.restrict (Set.Ioi t₀)) := by
    apply (measurable_deriv F).aestronglyMeasurable.congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact (derivWithin_of_mem_nhds (Ici_mem_nhds ht)).symm
  have hK_cont : ContinuousOn K I := hK.continuousOn
  have hb_cont := hb.continuousOn
  have hDv_meas : MeasureTheory.AEStronglyMeasurable Dv
      (MeasureTheory.volume.restrict (Set.Ioi t₀)) := by
    have hc : ContinuousOn (fun t => θ t * b t * σ t) I := by
      convert hK_cont.mul hb_cont using 1
      funext t
      dsimp [K]
      ring
    exact (((hc.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).sub
      (hmeas (F := F₂))).mul
      ((hgap_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  have hDg_meas : MeasureTheory.AEStronglyMeasurable Dg
      (MeasureTheory.volume.restrict (Set.Ioi t₀)) := by
    have htwo : AEMeasurable (fun _ : ℝ => (2 : ℝ))
        (MeasureTheory.volume.restrict (Set.Ioi t₀)) := aemeasurable_const
    have hd := ((hmeas (F := T)).aemeasurable.div htwo).aestronglyMeasurable
    exact ((((hb_cont.mul hθ.continuousOn).mul hβ.continuousOn).mono Set.Ioi_subset_Ici_self
      |>.aestronglyMeasurable measurableSet_Ioi).sub hd).mul
      (((hg_cont.norm.pow 2).mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  have htail (D : ℝ → ℝ)
      (hDm : MeasureTheory.AEStronglyMeasurable D
        (MeasureTheory.volume.restrict (Set.Ioi t₀)))
      (hDb : ∀ t ∈ Set.Ioi t₀, 0 ≤ D t ∧ D t ≤ -deriv E t) :
      TailIntegrable t₀ D := by
    unfold TailIntegrable
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply hInt.neg.mono' hDm
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨hn, hle⟩ := hDb t ht
    simpa only [Real.norm_of_nonneg hn, Pi.neg_apply] using hle
  have hvalue_bound (t : Set.Ici t₀) : W t * gap t ≤ E t₀ :=
    (hE_point t t.property).trans (hE_anti Set.self_mem_Ici t.property t.property)
  have hminimum := Optimization.minimumValue_eq_of_mem_argminSet f hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    dsimp only
    rw [← hE_eq s, ← hE_eq t]
    exact hE_anti s.property t.property hst
  · intro t
    dsimp only
    rw [← hE_eq ⟨t₀, Set.self_mem_Ici⟩]
    exact (le_div_iff₀ (hcb_pos t t.property)).mpr (by simpa [W, gap, mul_comm] using hvalue_bound t)
  · intro t
    dsimp only
    rw [← hE_eq ⟨t₀, Set.self_mem_Ici⟩]
    exact hvalue_bound t
  · simpa only [hminimum] using htail Dv hDv_meas (fun t ht => by
      obtain ⟨hv, hg, h⟩ := hD t ht
      exact ⟨hv, by linarith⟩)
  · exact htail Dg hDg_meas (fun t ht => by
      obtain ⟨hv, hg, h⟩ := hD t ht
      exact ⟨hg, by linarith⟩)


/-- Equation (5) and the coefficient conditions agree with their ambient-time
versions away from the initial time. Continuity gives the endpoint agreement
needed by the ambient-time interface. -/
theorem theorem_2_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (γ β b c θ σ ξ : ℝ → ℝ) (z : H)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f) (hz : z ∈ Optimization.argminSet f)
    (hx : IsClassicalIGSSolution t₀ f x γ β b) (hL : LyapunovConditions γ β b c θ σ ξ)
    (hγ : ContDiffOn ℝ 1 γ (Set.Ici t₀))
    (hβ : ContDiffOn ℝ 1 β (Set.Ici t₀))
    (hb : ContDiffOn ℝ 1 b (Set.Ici t₀))
    (hc : ContDiffOn ℝ 1 c (Set.Ici t₀))
    (hθ : ContDiffOn ℝ 1 θ (Set.Ici t₀))
    (hσ : ContDiffOn ℝ 1 σ (Set.Ici t₀))
    (hξ : ContDiffOn ℝ 1 ξ (Set.Ici t₀))
    (hb_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ b t)
    (hθ_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ θ t)
    (hξ_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ ξ t)
    (hσ_ne : ∀ t ∈ Set.Ici t₀, σ t ≠ 0)
    (hcb_pos : ∀ t ∈ Set.Ici t₀, 0 < c t ^ 2 * b t)
    (hE_ac : ∀ u v, t₀ ≤ u → u ≤ v →
      AbsolutelyContinuousOnInterval
        (lyapunovEnergy f x (fun s => gradient f (x s)) z b c θ σ ξ β) u v) :
    AntitoneOn (lyapunovEnergy f x (fun t => gradient f (x t)) z b c θ σ ξ β) (Set.Ici t₀) ∧
      (∀ t ∈ Set.Ici t₀, f (x t) - f z ≤
        lyapunovEnergy f x (fun s => gradient f (x s)) z b c θ σ ξ β t₀ /
          (c t ^ 2 * b t)) ∧
      (∀ t ∈ Set.Ici t₀, c t ^ 2 * b t * (f (x t) - f z) ≤
        lyapunovEnergy f x (fun s => gradient f (x s)) z b c θ σ ξ β t₀) ∧
      TailIntegrable t₀ (fun t =>
        (θ t * b t * σ t - deriv (fun s => c s ^ 2 * b s + β s * θ s * σ s) t) *
          (f (x t) - Optimization.minimumValue f)) ∧
      TailIntegrable t₀ (fun t =>
        (b t * θ t * β t - deriv (fun s => θ s * β s ^ 2) t / 2) *
          ‖gradient f (x t)‖ ^ 2) := by
  let I := Set.Ici t₀
  let F₁ := fun t => β t * θ t * σ t
  let F₂ := fun t => c t ^ 2 * b t + F₁ t
  let F₃ := fun t => β t * θ t
  let F₄ := fun t => θ t * σ t
  let F₅ := fun t => θ t * σ t ^ 2 + ξ t
  have hF₁ : ContDiffOn ℝ 1 F₁ I := (hβ.mul hθ).mul hσ
  have hF₂ : ContDiffOn ℝ 1 F₂ I := ((hc.pow 2).mul hb).add hF₁
  have hF₃ : ContDiffOn ℝ 1 F₃ I := hβ.mul hθ
  have hF₄ : ContDiffOn ℝ 1 F₄ I := hθ.mul hσ
  have hF₅ : ContDiffOn ℝ 1 F₅ I := (hθ.mul (hσ.pow 2)).add hξ
  have hunique := uniqueDiffOn_Ici t₀
  have hc₁ := hF₁.continuousOn_derivWithin hunique (by norm_num)
  have hc₂ := hF₂.continuousOn_derivWithin hunique (by norm_num)
  have hc₃ := hF₃.continuousOn_derivWithin hunique (by norm_num)
  have hc₄ := hF₄.continuousOn_derivWithin hunique (by norm_num)
  have hc₅ := hF₅.continuousOn_derivWithin hunique (by norm_num)
  have hcθ := hθ.continuousOn_derivWithin hunique (by norm_num)
  have hcβ := hβ.continuousOn_derivWithin hunique (by norm_num)
  have hγ_cont := hγ.continuousOn
  have hβ_cont := hβ.continuousOn
  have hb_cont := hb.continuousOn
  have hc_cont := hc.continuousOn
  have hθ_cont := hθ.continuousOn
  have hσ_cont := hσ.continuousOn
  have hξ_cont := hξ.continuousOn
  have hL_on : LyapunovConditionsOn t₀ γ β b c θ σ ξ := by
    refine ⟨hF₁.differentiableOn one_ne_zero, hF₂.differentiableOn one_ne_zero,
      hF₃.differentiableOn one_ne_zero, hF₄.differentiableOn one_ne_zero,
      hF₅.differentiableOn one_ne_zero, hθ.differentiableOn one_ne_zero,
      hβ.differentiableOn one_ne_zero, ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hL
    intro t ht
    have hclosure : t ∈ closure (Set.Ioi t₀) := by rwa [closure_Ioi]
    have hle {u : ℝ → ℝ} (hu : ContinuousOn u I) (hle : ∀ s ∈ Set.Ioi t₀, u s ≤ 0) :
        u t ≤ 0 :=
      ContinuousWithinAt.closure_le hclosure ((hu t ht).mono Set.Ioi_subset_Ici_self)
        continuousWithinAt_const hle
    have heq {u : ℝ → ℝ} (hu : ContinuousOn u I) (heq : ∀ s ∈ Set.Ioi t₀, u s = 0) :
        u t = 0 :=
      le_antisymm (hle hu (fun s hs => (heq s hs).le))
        (neg_nonpos.mp (hle hu.neg (fun s hs => by simp [heq s hs])))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply hle (u := fun s => derivWithin F₁ I s - θ s * b s * σ s) (by fun_prop)
      intro s hs
      simpa only [F₁, I, derivWithin_of_mem_nhds (Ici_mem_nhds (Set.mem_Ioi.mp hs))] using h₁ s
    · apply hle (u := fun s => derivWithin F₂ I s - θ s * b s * σ s) (by fun_prop)
      intro s hs
      simpa only [F₂, F₁, I, derivWithin_of_mem_nhds (Ici_mem_nhds (Set.mem_Ioi.mp hs))] using h₂ s
    · apply heq (u := fun s => b s * (c s ^ 2 - θ s) + β s * θ s * (σ s - γ s) +
        derivWithin F₃ I s) (by fun_prop)
      intro s hs
      simpa only [F₃, I, derivWithin_of_mem_nhds (Ici_mem_nhds (Set.mem_Ioi.mp hs))] using h₃ s
    · apply heq (u := fun s => derivWithin F₄ I s + θ s * σ s * (σ s - γ s) + ξ s)
        (by fun_prop)
      intro s hs
      simpa only [F₄, I, derivWithin_of_mem_nhds (Ici_mem_nhds (Set.mem_Ioi.mp hs))] using h₄ s
    · apply hle hc₅
      intro s hs
      simpa only [F₅, I, derivWithin_of_mem_nhds (Ici_mem_nhds (Set.mem_Ioi.mp hs))] using h₅ s
    · apply hle (u := fun s => derivWithin θ I s + 2 * (σ s - γ s) * θ s) (by fun_prop)
      intro s hs
      simpa only [I, derivWithin_of_mem_nhds (Ici_mem_nhds (Set.mem_Ioi.mp hs))] using h₆ s
    · apply hle (u := fun s => β s * (β s * derivWithin θ I s +
        2 * (derivWithin β I s - b s) * θ s)) (by fun_prop)
      intro s hs
      simpa only [I, derivWithin_of_mem_nhds (Ici_mem_nhds (Set.mem_Ioi.mp hs))] using h₇ s
  let g := fun t => gradient f (x t)
  let E := lyapunovEnergy f x g z b c θ σ ξ β
  let Eright := fun t => c t ^ 2 * b t * (f (x t) - f z) + θ t * σ t ^ 2 / 2 *
    ‖x t - z + (σ t)⁻¹ • (derivWithin x I t + β t • g t)‖ ^ 2 +
    ξ t / 2 * ‖x t - z‖ ^ 2
  have hEqInterior : Set.EqOn Eright E (Set.Ioi t₀) := by
    intro t ht
    dsimp [Eright, E, lyapunovEnergy, lyapunovVelocity]
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  have hEright_cont : ContinuousOn Eright I := by
    have hg : ContinuousOn g I := hx.2.1.continuousOn
    have hfx : ContinuousOn (fun t => f (x t)) I :=
      hf.2.continuous.comp_continuousOn hx.1.continuousOn
    have hvelocity := hx.1.continuousOn_derivWithin hunique (by norm_num)
    have hinv : ContinuousOn (fun t => (σ t)⁻¹) I := hσ.continuousOn.inv₀ hσ_ne
    have hq := hx.1.continuousOn.sub (continuousOn_const (c := z))
    have hw := hvelocity.add (hβ_cont.smul hg)
    have hv := hq.add (hinv.smul hw)
    have hvalue := ((hc_cont.pow 2).mul hb_cont).mul
      (hfx.sub (continuousOn_const (c := f z)))
    have hkinetic := ((hθ_cont.mul (hσ_cont.pow 2)).div_const 2).mul (hv.norm.pow 2)
    have hanchor := (hξ_cont.div_const 2).mul (hq.norm.pow 2)
    exact (hvalue.add hkinetic).add hanchor
  have hleft : Eright t₀ = E t₀ := by
    let R := t₀ + 1
    have hR : t₀ < R := by dsimp [R]; linarith
    have hEa : ContinuousOn E (Set.Icc t₀ R) := by
      simpa only [Set.uIcc_of_le hR.le] using (hE_ac t₀ R le_rfl hR.le).continuousOn
    have hcl : t₀ ∈ closure (Set.Ioo t₀ R) := by
      rw [closure_Ioo hR.ne]
      exact ⟨le_rfl, hR.le⟩
    have hs : Set.Ioo t₀ R ⊆ I := fun t ht => Set.mem_Ici.mpr ht.1.le
    have ha := (hEright_cont t₀ Set.self_mem_Ici).mono hs
    have hbb := (hEa t₀ ⟨le_rfl, hR.le⟩).mono Set.Ioo_subset_Icc_self
    exact le_antisymm
      (ContinuousWithinAt.closure_le hcl ha hbb
        (fun t ht => (hEqInterior (show t ∈ Set.Ioi t₀ from ht.1)).le))
      (ContinuousWithinAt.closure_le hcl hbb ha
        (fun t ht => (hEqInterior (show t ∈ Set.Ioi t₀ from ht.1)).ge))
  have hEq (t : ℝ) (ht : t ∈ I) : Eright t = E t := by
    rcases (Set.mem_Ici.mp ht).eq_or_lt with he | hlt
    · rwa [← he]
    · exact hEqInterior (show t ∈ Set.Ioi t₀ from hlt)
  obtain ⟨hmono, hgap, hweight, hvalue, hgrad⟩ :=
    theorem_2_1_on t₀ f x γ β b c θ σ ξ z hf hz hx hL_on hγ hβ hb
      hθ_nonneg hξ_nonneg hσ_ne hcb_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    show E t ≤ E s
    rw [← hEq s hs, ← hEq t ht]
    exact hmono (show (⟨s, hs⟩ : Set.Ici t₀) ≤ ⟨t, ht⟩ from hst)
  · intro t ht
    change f (x t) - f z ≤ E t₀ / _
    rw [← hleft]
    exact hgap ⟨t, ht⟩
  · intro t ht
    change _ ≤ E t₀
    rw [← hleft]
    exact hweight ⟨t, ht⟩
  · unfold TailIntegrable at hvalue ⊢
    rw [integrableOn_Ici_iff_integrableOn_Ioi] at hvalue ⊢
    apply hvalue.congr_fun _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds (Set.mem_Ioi.mp ht))]
  · unfold TailIntegrable at hgrad ⊢
    rw [integrableOn_Ici_iff_integrableOn_Ioi] at hgrad ⊢
    apply hgrad.congr_fun _ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds (Set.mem_Ioi.mp ht))]

end AttouchBalhagChbaniRiahi2022
