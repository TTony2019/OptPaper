import Mathlib
import Foundation.Convex.Subdifferential

namespace AttouchFadiliKungurtsevHessianDamping2023

open Set Filter MeasureTheory
open scoped Topology

/-- The extended-real convex subdifferential used in the Brézis inclusion. -/
def brezisSubdifferential {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : H → WithTop ℝ) (x : H) : Set H :=
  {ξ | ∀ y : H, G x + ((inner ℝ ξ (y - x) : ℝ) : WithTop ℝ) ≤ G y}

private theorem brezis_subgradient_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ w, G w ≠ ⊤)
    {x u : H} (hu : u ∈ brezisSubdifferential G x) : G x ≠ ⊤ := by
  obtain ⟨w, hw⟩ := hproper
  intro hx
  have h := hu w
  simp [hx, hw] at h

private theorem brezis_subgradient_untop_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} {x y u : H}
    (hu : u ∈ brezisSubdifferential G x) (hx : G x ≠ ⊤) (hy : G y ≠ ⊤) :
    (G x).untop hx + inner ℝ u (y - x) ≤ (G y).untop hy := by
  apply WithTop.coe_le_coe.mp
  simpa only [WithTop.coe_add, WithTop.coe_untop] using hu y

/-- The extended-real subdifferential defined above is monotone on its graph. -/
theorem brezisSubdifferential_monotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (G : H → WithTop ℝ) (hproper : ∃ w, G w ≠ ⊤)
    {x y u v : H} (hu : u ∈ brezisSubdifferential G x)
    (hv : v ∈ brezisSubdifferential G y) :
    0 ≤ inner ℝ (u - v) (x - y) := by
  rcases hproper with ⟨w, hw⟩
  have hx : G x ≠ ⊤ := by
    intro hxtop
    have h := hu w
    simp [hxtop, hw] at h
  have hy : G y ≠ ⊤ := by
    intro hytop
    have h := hv w
    simp [hytop, hw] at h
  have hu' : (G x).untop hx + inner ℝ u (y - x) ≤ (G y).untop hy := by
    apply WithTop.coe_le_coe.mp
    simpa only [WithTop.coe_add, WithTop.coe_untop] using hu y
  have hv' : (G y).untop hy + inner ℝ v (x - y) ≤ (G x).untop hx := by
    apply WithTop.coe_le_coe.mp
    simpa only [WithTop.coe_add, WithTop.coe_untop] using hv x
  rw [inner_sub_left]
  have hxy : x - y = -(y - x) := by abel
  simp_rw [hxy, inner_neg_right] at hv' ⊢
  linarith

private theorem brezis_resolvent_exists {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (G : H → WithTop ℝ)
    (hproper : ∃ x, G x ≠ ⊤) (hlsc : LowerSemicontinuous G)
    (hconvex : Convex ℝ {p : H × ℝ | G p.1 ≤ p.2}) :
    ∀ (ε : ℝ), 0 < ε → ∀ x : H, ∃ y : H, ε⁻¹ • (x - y) ∈ brezisSubdifferential G y := by
  let F : H → EReal := fun x => WithBot.some (G x)
  have hFproper : ERealFunction.IsProper F := by
    refine ⟨fun x => WithBot.coe_ne_bot, ?_⟩
    obtain ⟨x, hx⟩ := hproper
    refine ⟨x, ?_⟩
    rw [ERealFunction.mem_dom_iff]
    exact WithBot.coe_lt_coe.mpr (lt_top_iff_ne_top.mpr hx)
  have hFconv : Convex ℝ (ERealFunction.epigraph F) := by
    have hepi : ERealFunction.epigraph F = {p : H × ℝ | G p.1 ≤ p.2} := by
      ext p
      exact WithBot.coe_le_coe
    rwa [hepi]
  have hFlsc : LowerSemicontinuous F := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    induction r with
    | bot =>
      have heq : F ⁻¹' Ioi ⊥ = univ := by
        ext x
        exact iff_true_intro (WithBot.bot_lt_coe (G x))
      rw [heq]
      exact isOpen_univ
    | top => simp
    | coe r =>
      have heq : F ⁻¹' Ioi (r : EReal) = G ⁻¹' Ioi (r : WithTop ℝ) := by
        ext x
        exact WithBot.coe_lt_coe
      rw [heq]
      exact lowerSemicontinuous_iff_isOpen_preimage.mp hlsc _
  let f := ERealFunction.properIoi F hFproper
  have hf : f ∈ ERealFunction.gammaZero H :=
    ERealFunction.properIoi_mem_gammaZero_of_mem_gamma hFproper
      ⟨ERealFunction.isConvex_of_convex_epigraph hFproper hFconv, hFlsc⟩
  intro ε hε x
  let γ : ERealFunction.PosReal := ⟨ε, hε⟩
  let y := ERealFunction.scaledProximityOperator f hf γ x
  have hy := ERealFunction.scaledProximityOperator_residual_mem hf γ x
  rw [ERealFunction.mem_subdifferential_iff] at hy
  refine ⟨y, fun w => ?_⟩
  have hw := hy w
  have hi : inner ℝ (w - y) (ε⁻¹ • (x - y)) = inner ℝ (ε⁻¹ • (x - y)) (w - y) :=
    real_inner_comm _ _
  change ((inner ℝ (w - y) (ε⁻¹ • (x - y)) : ℝ) : EReal) + F y ≤ F w at hw
  rw [hi] at hw
  rw [add_comm]
  exact WithBot.coe_le_coe.mp hw

private theorem brezis_mem_of_monotone_relation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → WithTop ℝ}
    (hproper : ∃ x, G x ≠ ⊤) (hlsc : LowerSemicontinuous G)
    (hconvex : Convex ℝ {p : H × ℝ | G p.1 ≤ p.2}) {x u : H}
    (hmon : ∀ q v, v ∈ brezisSubdifferential G q → 0 ≤ inner ℝ (u - v) (x - q)) :
    u ∈ brezisSubdifferential G x := by
  obtain ⟨q, hq⟩ := brezis_resolvent_exists G hproper hlsc hconvex 1 zero_lt_one (x + u)
  simp only [inv_one, one_smul] at hq
  have h := hmon q (x + u - q) hq
  have heq : u - (x + u - q) = -(x - q) := by abel
  rw [heq, inner_neg_left, real_inner_self_eq_norm_sq] at h
  have hnorm : ‖x - q‖ = 0 := by nlinarith
  obtain rfl := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  convert hq using 1
  abel

/-- The Yosida approximation is globally Lipschitz and takes subgradient values
at the corresponding resolvent points. -/
private theorem brezis_yosida_exists {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (G : H → WithTop ℝ)
    (hproper : ∃ x, G x ≠ ⊤) (hlsc : LowerSemicontinuous G)
    (hconvex : Convex ℝ {p : H × ℝ | G p.1 ≤ p.2}) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : H → H, LipschitzWith ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩ A ∧
      ∀ x, A x ∈ brezisSubdifferential G (x - ε • A x) := by
  choose J hJ using brezis_resolvent_exists G hproper hlsc hconvex ε hε
  let R : H → H := fun x => x - J x
  let A : H → H := fun x => ε⁻¹ • R x
  have hA (x : H) : A x ∈ brezisSubdifferential G (J x) := hJ x
  refine ⟨A, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro x y
    let r : H := R x - R y
    have hmon := brezisSubdifferential_monotone G hproper (hA x) (hA y)
    change 0 ≤ inner ℝ (ε⁻¹ • R x - ε⁻¹ • R y) (J x - J y) at hmon
    rw [← smul_sub, real_inner_smul_left] at hmon
    have hcross : 0 ≤ inner ℝ r (J x - J y) :=
      nonneg_of_mul_nonneg_right hmon (inv_pos.mpr hε)
    have hs : x - y = r + (J x - J y) := by dsimp [r, R]; abel
    have hsq : ‖r‖ ^ 2 ≤ ‖r‖ * ‖x - y‖ := by
      calc
        ‖r‖ ^ 2 = inner ℝ r r := (real_inner_self_eq_norm_sq r).symm
        _ ≤ inner ℝ r (x - y) := by rw [hs, inner_add_right]; linarith
        _ ≤ ‖r‖ * ‖x - y‖ := real_inner_le_norm _ _
    have hr : ‖r‖ ≤ ‖x - y‖ := by
      rcases (norm_nonneg r).eq_or_lt with hz | hp
      · rw [← hz]
        exact norm_nonneg _
      · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hsq) hp
    simp only [dist_eq_norm, A, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hε.le), NNReal.coe_mk]
    exact mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hε.le)
  · intro x
    have hJx : x - ε • A x = J x := by
      simp only [A, R, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
      abel
    rw [hJx]
    exact hA x

private noncomputable def brezisEnvelope {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (G : H → WithTop ℝ) (ε : ℝ) (A : H → H) (x : H) : ℝ :=
  (G (x - ε • A x)).untopD 0 + (ε / 2) * ‖A x‖ ^ 2

private theorem brezis_untopD_eq {v : WithTop ℝ} (hv : v ≠ ⊤) :
    v.untopD 0 = v.untop hv := by
  lift v to ℝ using hv
  rfl

private theorem brezis_envelope_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ w, G w ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) {A : H → H}
    (hA : ∀ x, A x ∈ brezisSubdifferential G (x - ε • A x)) (x y : H) :
    brezisEnvelope G ε A x + inner ℝ (A x) (y - x) ≤ brezisEnvelope G ε A y := by
  let J (z : H) := z - ε • A z
  have hfinite (z : H) : G (J z) ≠ ⊤ := brezis_subgradient_finite hproper (hA z)
  have hsub := brezis_subgradient_untop_le (hA x) (hfinite x) (hfinite y)
  have hdiff : J y - J x = (y - x) - ε • (A y - A x) := by
    dsimp [J]
    rw [smul_sub]
    abel
  change (G (J x)).untop (hfinite x) + inner ℝ (A x) (J y - J x) ≤
    (G (J y)).untop (hfinite y) at hsub
  rw [hdiff, inner_sub_right, real_inner_smul_right,
    inner_sub_right (A x) (A y) (A x), real_inner_self_eq_norm_sq] at hsub
  have hsquare : 0 ≤ ε * ‖A y - A x‖ ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  rw [norm_sub_sq_real] at hsquare
  change (G (J x)).untopD 0 + (ε / 2) * ‖A x‖ ^ 2 + inner ℝ (A x) (y - x) ≤
    (G (J y)).untopD 0 + (ε / 2) * ‖A y‖ ^ 2
  rw [brezis_untopD_eq (hfinite x), brezis_untopD_eq (hfinite y)]
  rw [real_inner_comm (A x) (A y)] at hsquare
  linarith

private theorem brezis_envelope_initial_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ w, G w ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) {A : H → H}
    (hA : ∀ x, A x ∈ brezisSubdifferential G (x - ε • A x))
    {x : H} (hx : G x ≠ ⊤) : brezisEnvelope G ε A x ≤ (G x).untop hx := by
  have hJ := brezis_subgradient_finite hproper (hA x)
  have hsub := brezis_subgradient_untop_le (hA x) hJ hx
  have hdiff : x - (x - ε • A x) = ε • A x := by abel
  rw [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsub
  simp only [brezisEnvelope, brezis_untopD_eq hJ]
  have h := mul_nonneg hε.le (sq_nonneg ‖A x‖)
  linarith

private theorem brezis_envelope_hasFDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ w, G w ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) {A : H → H} (hAc : Continuous A)
    (hA : ∀ x, A x ∈ brezisSubdifferential G (x - ε • A x)) (x : H) :
    HasFDerivAt (brezisEnvelope G ε A) (innerSL ℝ (A x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hsmall : ∀ᶠ y in 𝓝 x, ‖A y - A x‖ < c := by
    have hcont : ContinuousAt (fun y => ‖A y - A x‖) x :=
      (hAc.sub continuous_const).norm.continuousAt
    exact hcont.eventually (gt_mem_nhds (by simpa using hc))
  filter_upwards [hsmall] with y hy
  let E := brezisEnvelope G ε A
  have hxy := brezis_envelope_support hproper hε hA x y
  have hyx := brezis_envelope_support hproper hε hA y x
  have hneg : x - y = -(y - x) := by abel
  rw [hneg, inner_neg_right] at hyx
  simp only [innerSL_apply_apply, Real.norm_eq_abs]
  change |E y - E x - inner ℝ (A x) (y - x)| ≤ c * ‖y - x‖
  rw [abs_of_nonneg (by dsimp [E]; linarith)]
  calc
    E y - E x - inner ℝ (A x) (y - x) ≤ inner ℝ (A y - A x) (y - x) := by
      rw [inner_sub_left]
      dsimp [E]
      linarith
    _ ≤ ‖A y - A x‖ * ‖y - x‖ := real_inner_le_norm _ _
    _ ≤ c * ‖y - x‖ := mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)

private theorem brezis_envelope_lower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ w, G w ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) {A : H → H}
    (hA : ∀ x, A x ∈ brezisSubdifferential G (x - ε • A x))
    {q u : H} (hu : u ∈ brezisSubdifferential G q) (x : H) :
    (G q).untop (brezis_subgradient_finite hproper hu) + inner ℝ u (x - q) -
      (ε / 2) * ‖u‖ ^ 2 ≤ brezisEnvelope G ε A x := by
  have hJ := brezis_subgradient_finite hproper (hA x)
  have hsub := brezis_subgradient_untop_le hu (brezis_subgradient_finite hproper hu) hJ
  have hdiff : x - ε • A x - q = (x - q) - ε • A x := by abel
  rw [hdiff, inner_sub_right, real_inner_smul_right] at hsub
  have hsquare : 0 ≤ ε * ‖u - A x‖ ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  rw [norm_sub_sq_real] at hsquare
  simp only [brezisEnvelope, brezis_untopD_eq hJ]
  linarith

private theorem brezis_yosida_energy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ w, G w ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) {A : H → H} (hAc : Continuous A)
    (hA : ∀ x, A x ∈ brezisSubdifferential G (x - ε • A x))
    {a b : ℝ} (hab : a ≤ b) {z f : ℝ → H}
    (hz : ContinuousOn z (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hode : ∀ t ∈ Ioo a b, HasDerivAt z (-A (z t) - f t) t) :
    (∫ t in a..b, ‖A (z t)‖ ^ 2) ≤
      2 * (brezisEnvelope G ε A (z a) - brezisEnvelope G ε A (z b)) +
        ∫ t in a..b, ‖f t‖ ^ 2 := by
  let dE (t : ℝ) := inner ℝ (A (z t)) (-A (z t) - f t)
  have hderiv (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun s => brezisEnvelope G ε A (z s)) (dE t) t :=
    (brezis_envelope_hasFDerivAt hproper hε hAc hA (z t)).comp_hasDerivAt t (hode t ht)
  have hAz := hAc.comp_continuousOn hz
  have hdE : ContinuousOn dE (Icc a b) := hAz.inner (hAz.neg.sub hf)
  have hnormA := hAz.norm.pow (2 : ℕ)
  have hnormf := hf.norm.pow (2 : ℕ)
  have integralA := hnormA.intervalIntegrable_of_Icc (μ := volume) hab
  have integralF := hnormf.intervalIntegrable_of_Icc (μ := volume) hab
  have integralE := hdE.intervalIntegrable_of_Icc (μ := volume) hab
  have hEc : Continuous (brezisEnvelope G ε A) := continuous_iff_continuousAt.mpr
    fun x => (brezis_envelope_hasFDerivAt hproper hε hAc hA x).continuousAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hEc.comp_continuousOn hz) hderiv integralE
  have hbound : (∫ t in a..b, ‖A (z t)‖ ^ 2) ≤
      ∫ t in a..b, (-2) * dE t + ‖f t‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on hab integralA ((integralE.const_mul _).add integralF)
    intro t _
    have hsq := sq_nonneg ‖A (z t) - (- f t)‖
    rw [norm_sub_sq_real, norm_neg, inner_neg_right] at hsq
    dsimp [dE]
    rw [inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq]
    linarith
  rw [intervalIntegral.integral_add (integralE.const_mul _) integralF,
    intervalIntegral.integral_const_mul, hFTC] at hbound
  simp only [Function.comp_apply] at hbound
  linarith

private theorem brezis_yosida_pairwise {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ w, G w ≠ ⊤)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {x y u v : H}
    (hu : u ∈ brezisSubdifferential G (x - ε • u))
    (hv : v ∈ brezisSubdifferential G (y - δ • v)) :
    -((ε + δ) / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ inner ℝ (u - v) (x - y) := by
  have hmon := brezisSubdifferential_monotone G hproper hu hv
  have hdiff : (x - ε • u) - (y - δ • v) = (x - y) - (ε • u - δ • v) := by abel
  rw [hdiff, inner_sub_right, inner_sub_right (u - v) (ε • u) (δ • v), real_inner_smul_right,
    real_inner_smul_right, inner_sub_left (u) (v) (u), inner_sub_left (u) (v) (v),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm u v] at hmon
  have hεu := mul_nonneg hε (sq_nonneg ‖u‖)
  have hδv := mul_nonneg hδ (sq_nonneg ‖v‖)
  have hsquare := mul_nonneg (add_nonneg hε hδ) (sq_nonneg ‖u - v‖)
  rw [norm_sub_sq_real] at hsquare
  linarith

private theorem brezis_integral_gronwall {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    {e de g : ℝ → ℝ} (he : ContinuousOn e (Icc a b))
    (hde : ContinuousOn de (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt e (de t) t)
    (hbound : ∀ t ∈ Ioo a b, de t ≤ c * e t + g t)
    (hpositive : ∀ t ∈ Ioo a b, 0 ≤ g t) :
    e b ≤ Real.exp (c * (b - a)) * (e a + ∫ t in a..b, g t) := by
  let w (t : ℝ) := Real.exp (-(c * (t - a)))
  let dW (t : ℝ) := w t * (de t - c * e t)
  have hw : Continuous w := Real.continuous_exp.comp ((continuous_const.mul
    (continuous_id.sub continuous_const)).neg)
  have hdW : ContinuousOn dW (Icc a b) :=
    hw.continuousOn.mul (hde.sub (continuousOn_const.mul he))
  have hint := hdW.intervalIntegrable_of_Icc (μ := volume) hab
  have hintg := hg.intervalIntegrable_of_Icc (μ := volume) hab
  have hdw (t : ℝ) : HasDerivAt w (w t * (-c)) t := by
    simpa [w] using (((((hasDerivAt_id t).sub_const a).const_mul c).neg).exp)
  have hFTC : (∫ t in a..b, dW t) = w b * e b - w a * e a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hw.continuousOn.mul he) _ hint
    intro t ht
    convert (hdw t).mul (hderiv t ht) using 1
    dsimp [dW]
    ring
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hab hint hintg fun t ht => by
    change w t * (de t - c * e t) ≤ g t
    have hwpos : 0 ≤ w t := (Real.exp_pos _).le
    have hwle : w t ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hc (sub_nonneg.mpr ht.1.le)))
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by linarith [hbound t ht]))
      hwpos).trans (mul_le_of_le_one_left (hpositive t ht) hwle)
  rw [hFTC, show w a = 1 by simp [w], one_mul] at hle
  have h := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hle) (Real.exp_pos (c * (b - a))).le
  rw [← mul_assoc, show Real.exp (c * (b - a)) * w b = 1 by simp [w, Real.exp_neg], one_mul] at h
  simpa only [add_comm] using h

private theorem brezis_yosida_stability {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ w, G w ≠ ⊤)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    {x y u v f g : ℝ → H}
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hxd : ∀ t ∈ Ioo a b, HasDerivAt x (-u t - f t) t)
    (hyd : ∀ t ∈ Ioo a b, HasDerivAt y (-v t - g t) t)
    (hux : ∀ t ∈ Ioo a b, u t ∈ brezisSubdifferential G (x t - ε • u t))
    (hvy : ∀ t ∈ Ioo a b, v t ∈ brezisSubdifferential G (y t - δ • v t))
    (hforce : ∀ t ∈ Ioo a b, ‖f t - g t‖ ≤ L * ‖x t - y t‖) :
    ‖x b - y b‖ ^ 2 ≤ Real.exp (2 * L * (b - a)) *
      (‖x a - y a‖ ^ 2 + (ε + δ) * ∫ t in a..b, ‖u t‖ ^ 2 + ‖v t‖ ^ 2) := by
  let e (t : ℝ) := ‖x t - y t‖ ^ 2
  let de (t : ℝ) := 2 * inner ℝ (x t - y t) ((-u t - f t) - (-v t - g t))
  let r (t : ℝ) := (ε + δ) * (‖u t‖ ^ 2 + ‖v t‖ ^ 2)
  have he : ContinuousOn e (Icc a b) := (hx.sub hy).norm.pow 2
  have hde : ContinuousOn de (Icc a b) := continuousOn_const.mul
    ((hx.sub hy).inner ((hu.neg.sub hf).sub (hv.neg.sub hg)))
  have hr : ContinuousOn r (Icc a b) :=
    continuousOn_const.mul ((hu.norm.pow 2).add (hv.norm.pow 2))
  have hder (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt e (de t) t :=
    ((hxd t ht).sub (hyd t ht)).norm_sq
  have hbound (t : ℝ) (ht : t ∈ Ioo a b) : de t ≤ 2 * L * e t + r t := by
    have hmon := brezis_yosida_pairwise hproper hε hδ (hux t ht) (hvy t ht)
    have hforce' : inner ℝ (-(f t - g t)) (x t - y t) ≤ L * ‖x t - y t‖ ^ 2 := by
      calc
        _ ≤ ‖-(f t - g t)‖ * ‖x t - y t‖ := real_inner_le_norm _ _
        _ ≤ L * ‖x t - y t‖ ^ 2 := by
          rw [norm_neg, pow_two, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hforce t ht) (norm_nonneg _)
    have hdiff : (-u t - f t) - (-v t - g t) = -(u t - v t) + -(f t - g t) := by abel
    dsimp [de, e, r]
    rw [real_inner_comm, hdiff, inner_add_left, inner_neg_left (u t - v t)]
    linarith
  have hpos (t : ℝ) (_ : t ∈ Ioo a b) : 0 ≤ r t := by
    dsimp [r]
    positivity
  have h := brezis_integral_gronwall hab (mul_nonneg zero_le_two hL) he hde hr hder hbound hpos
  dsimp only [r] at h
  rw [intervalIntegral.integral_const_mul] at h
  exact h

private theorem brezis_yosida_state_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ w, G w ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) {a b L M : ℝ} (hab : a ≤ b)
    (hL : 0 ≤ L) (hM : 0 ≤ M) {q v : H} (hv : v ∈ brezisSubdifferential G q)
    {z u f : ℝ → H} (hz : ContinuousOn z (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hode : ∀ t ∈ Ioo a b, HasDerivAt z (-u t - f t) t)
    (huz : ∀ t ∈ Ioo a b, u t ∈ brezisSubdifferential G (z t - ε • u t))
    (hforce : ∀ t ∈ Ioo a b, ‖f t‖ ≤ L * ‖z t - q‖ + M) :
    ‖z b - q‖ ^ 2 ≤ Real.exp ((2 * L + 1) * (b - a)) *
      (‖z a - q‖ ^ 2 + (b - a) * (‖v‖ ^ 2 + (M + ‖v‖) ^ 2)) := by
  let e (t : ℝ) := ‖z t - q‖ ^ 2
  let de (t : ℝ) := 2 * inner ℝ (z t - q) (-u t - f t)
  let r : ℝ := ‖v‖ ^ 2 + (M + ‖v‖) ^ 2
  have hzq : ContinuousOn (fun t => z t - q) (Icc a b) := hz.sub continuousOn_const
  have he : ContinuousOn e (Icc a b) := hzq.norm.pow 2
  have hde : ContinuousOn de (Icc a b) := continuousOn_const.mul (hzq.inner (hu.neg.sub hf))
  have hder (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt e (de t) t := by
    simpa only [sub_zero] using ((hode t ht).sub (hasDerivAt_const t q)).norm_sq
  have hbound (t : ℝ) (ht : t ∈ Ioo a b) : de t ≤ (2 * L + 1) * e t + r := by
    have hmon := brezisSubdifferential_monotone G hproper (huz t ht) hv
    have hJ : z t - ε • u t - q = (z t - q) - ε • u t := by abel
    rw [hJ, inner_sub_right, real_inner_smul_right, inner_sub_left (u t) v (u t),
      real_inner_self_eq_norm_sq, real_inner_comm (u t) v] at hmon
    have hsquare := mul_nonneg hε (sq_nonneg ‖u t - v‖)
    rw [norm_sub_sq_real] at hsquare
    have huε := mul_nonneg hε (sq_nonneg ‖u t‖)
    have hvε := mul_le_mul_of_nonneg_right hε₁ (sq_nonneg ‖v‖)
    have hmon' : -(‖v‖ ^ 2 / 2) ≤ inner ℝ (u t - v) (z t - q) := by linarith
    have hnorm : ‖-(v + f t)‖ ≤ L * ‖z t - q‖ + (M + ‖v‖) := by
      rw [norm_neg]
      have htri := norm_add_le v (f t)
      linarith [hforce t ht]
    have hforce' : inner ℝ (-(v + f t)) (z t - q) ≤
        (L * ‖z t - q‖ + (M + ‖v‖)) * ‖z t - q‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    have hdiff : -u t - f t = -(u t - v) + -(v + f t) := by abel
    dsimp [de, e, r]
    rw [real_inner_comm, hdiff, inner_add_left, inner_neg_left (u t - v)]
    nlinarith [sq_nonneg (‖z t - q‖ - (M + ‖v‖))]
  have h := brezis_integral_gronwall hab (by positivity : 0 ≤ 2 * L + 1) he hde
    (continuousOn_const (c := r)) hder hbound (fun _ _ => by dsimp [r]; positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact h

private theorem brezis_picard_short {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (f : ℝ → H → H) {a b : ℝ} (hab : a ≤ b)
    {K : NNReal} (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hf : ∀ x, ContinuousOn (fun t => f t x) (Icc a b)) (x : H)
    (hshort : ((K : ℝ) + 1) * (b - a) ≤ 1) :
    ∃ z : ℝ → H, z a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt z (f t (z t)) (Icc a b) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf x)
  let R : NNReal := ⟨max 1 M, le_trans zero_le_one (le_max_left _ _)⟩
  let t₀ : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  have hpic : IsPicardLindelof f t₀ x R 0 ((K + 1) * R) K := by
    refine ⟨fun t ht => (hK t ht).lipschitzOnWith, fun y _ => hf y, ?_, ?_⟩
    · intro t ht y hy
      have hdist := (hK t ht).dist_le_mul y x
      rw [dist_eq_norm] at hdist
      have hy' : dist y x ≤ (R : ℝ) := Metric.mem_closedBall.mp hy
      have hR : ‖f t x‖ ≤ (R : ℝ) := (hM t ht).trans (le_max_right _ _)
      calc
        ‖f t y‖ ≤ ‖f t y - f t x‖ + ‖f t x‖ := norm_le_norm_sub_add _ _
        _ ≤ (K : ℝ) * (R : ℝ) + (R : ℝ) :=
          add_le_add (hdist.trans (mul_le_mul_of_nonneg_left hy' K.coe_nonneg)) hR
        _ = (((K + 1) * R : NNReal) : ℝ) := by push_cast; ring
    · change (((K + 1) * R : NNReal) : ℝ) * max (b - a) (a - a) ≤ (R : ℝ) - 0
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab), sub_zero]
      push_cast
      calc
        ((K : ℝ) + 1) * (R : ℝ) * (b - a) =
            (((K : ℝ) + 1) * (b - a)) * (R : ℝ) := by ring
        _ ≤ 1 * (R : ℝ) := mul_le_mul_of_nonneg_right hshort R.coe_nonneg
        _ = (R : ℝ) := one_mul _
  exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem brezis_picard_append {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (f : ℝ → H → H) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {x y : ℝ → H} (hxy : y b = x b)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (f t (x t)) (Icc a b) t)
    (hy : ∀ t ∈ Icc b c, HasDerivWithinAt y (f t (y t)) (Icc b c) t) :
    ∃ z : ℝ → H, z a = x a ∧
      ∀ t ∈ Icc a c, HasDerivWithinAt z (f t (z t)) (Icc a c) t := by
  let z (t : ℝ) := if t ≤ b then x t else y t
  have hleft : EqOn z x (Icc a b) := fun t ht => if_pos ht.2
  have hright : EqOn z y (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      simp [z, hxy]
    · exact if_neg h.not_ge
  refine ⟨z, hleft (left_mem_Icc.mpr hab), fun t ht => ?_⟩
  rcases lt_trichotomy t b with h | rfl | h
  · have hmem : t ∈ Icc a b := ⟨ht.1, h.le⟩
    have hd := (hx t hmem).congr_of_mem hleft hmem
    rw [hleft hmem]
    apply hd.congr_set
    filter_upwards [gt_mem_nhds h] with s hs
    apply propext
    constructor
    · exact fun hs' => ⟨hs'.1, hs'.2.trans hbc⟩
    · exact fun hs' => ⟨hs'.1, hs.le⟩
  · have hm₁ := right_mem_Icc.mpr hab
    have hm₂ := left_mem_Icc.mpr hbc
    have h₁ := (hx t hm₁).congr_of_mem hleft hm₁
    have h₂ := (hy t hm₂).congr_of_mem hright hm₂
    rw [← hleft hm₁] at h₁
    rw [← hright hm₂] at h₂
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact h₁.union h₂
  · have hmem : t ∈ Icc b c := ⟨h.le, ht.2⟩
    have hd := (hy t hmem).congr_of_mem hright hmem
    rw [hright hmem]
    apply hd.congr_set
    filter_upwards [lt_mem_nhds h] with s hs
    apply propext
    constructor
    · exact fun hs' => ⟨hab.trans hs'.1, hs'.2⟩
    · exact fun hs' => ⟨hs.le, hs'.2⟩

private theorem brezis_picard_compact {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (f : ℝ → H → H) {a b : ℝ} (hab : a ≤ b)
    {K : NNReal} (hK : ∀ t ∈ Icc a b, LipschitzWith K (f t))
    (hf : ∀ x, ContinuousOn (fun t => f t x) (Icc a b)) (x : H) :
    ∃ z : ℝ → H, z a = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt z (f t (z t)) (Icc a b) t := by
  let k : ℝ := (K : ℝ) + 1
  have hk : 0 < k := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  let s (n : ℕ) := min b (a + (n : ℝ) / k)
  have hsa (n : ℕ) : a ≤ s n := le_min hab (le_add_of_nonneg_right (by positivity))
  have hsb (n : ℕ) : s n ≤ b := min_le_left _ _
  have hs₀ : s 0 = a := by simp [s, min_eq_right hab]
  have hsteps (n : ℕ) : s n ≤ s (n + 1) ∧ k * (s (n + 1) - s n) ≤ 1 := by
    have heq : a + ((n + 1 : ℕ) : ℝ) / k = (a + (n : ℝ) / k) + 1 / k := by
      push_cast
      rw [add_div]
      ring
    refine ⟨min_le_min_left _ ?_, ?_⟩
    · rw [heq]
      exact le_add_of_nonneg_right (by positivity)
    · dsimp [s]
      rw [heq]
      have hdiff : min b ((a + (n : ℝ) / k) + 1 / k) - min b (a + (n : ℝ) / k) ≤
          1 / k := by
        rcases le_total b (a + (n : ℝ) / k) with h | h
        · rw [min_eq_left h, min_eq_left (h.trans (le_add_of_nonneg_right (by positivity))),
            sub_self]
          positivity
        · rw [min_eq_right h]
          exact sub_le_iff_le_add.mpr (by simpa [add_comm] using min_le_right b _)
      calc
        _ ≤ k * (1 / k) := mul_le_mul_of_nonneg_left hdiff hk.le
        _ = 1 := by field_simp
  have hex (n : ℕ) : ∃ z : ℝ → H, z a = x ∧
      ∀ t ∈ Icc a (s n), HasDerivWithinAt z (f t (z t)) (Icc a (s n)) t := by
    induction n with
    | zero =>
      rw [hs₀]
      have hsub : Icc a a ⊆ Icc a b := Icc_subset_Icc le_rfl hab
      exact brezis_picard_short f le_rfl (fun t ht => hK t (hsub ht))
        (fun y => (hf y).mono hsub) x (by simp)
    | succ n ih =>
      obtain ⟨z, hz₀, hz⟩ := ih
      have hsub : Icc (s n) (s (n + 1)) ⊆ Icc a b :=
        Icc_subset_Icc (hsa n) (hsb (n + 1))
      obtain ⟨w, hw₀, hw⟩ := brezis_picard_short f (hsteps n).1
        (fun t ht => hK t (hsub ht)) (fun y => (hf y).mono hsub) (z (s n)) (hsteps n).2
      obtain ⟨v, hv₀, hv⟩ := brezis_picard_append f (hsa n) (hsteps n).1 hw₀ hz hw
      exact ⟨v, hv₀.trans hz₀, hv⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) * k)
  have hn' : b - a ≤ (n : ℝ) / k := (le_div_iff₀ hk).mpr hn.le
  have hs : s n = b := min_eq_left (by linarith)
  simpa only [hs] using hex n

private theorem brezis_continuousOn_force {H : Type*} [NormedAddCommGroup H]
    {D : ℝ → H → H} {s : Set ℝ} {L : NNReal}
    (hD : ∀ x, ContinuousOn (fun t => D t x) s)
    (hL : ∀ t ∈ s, LipschitzWith L (D t)) {z : ℝ → H}
    (hz : ContinuousOn z s) : ContinuousOn (fun t => D t (z t)) s := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hzlim := tendsto_iff_dist_tendsto_zero.mp (hz t ht)
  have hDlim := tendsto_iff_dist_tendsto_zero.mp (hD (z t) t ht)
  refine squeeze_zero' (g := fun u => (L : ℝ) * dist (z u) (z t) + dist (D u (z t)) (D t (z t)))
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (dist_triangle _ (D u (z t)) _).trans
      (add_le_add ((hL u hu).dist_le_mul (z u) (z t)) le_rfl)
  · simpa only [mul_zero, zero_add] using (tendsto_const_nhds.mul hzlim).add hDlim

private theorem brezis_regularized_paths {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → WithTop ℝ}
    (hproper : ∃ x, G x ≠ ⊤) (hlsc : LowerSemicontinuous G)
    (hconvex : Convex ℝ {p : H × ℝ | G p.1 ≤ p.2}) {D : ℝ → H → H}
    {a b : ℝ} (hab : a ≤ b) {L : NNReal}
    (hD : ∀ x, ContinuousOn (fun t => D t x) (Icc a b))
    (hL : ∀ t ∈ Icc a b, LipschitzWith L (D t)) {z₀ : H} (hdom : G z₀ ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ z u : ℝ → H, z a = z₀ ∧ ContinuousOn z (Icc a b) ∧
        ContinuousOn u (Icc a b) ∧
        (∀ t ∈ Ioo a b, HasDerivAt z (-u t - D t (z t)) t) ∧
        (∀ t, u t ∈ brezisSubdifferential G (z t - ε • u t)) ∧
        (∫ t in a..b, ‖u t‖ ^ 2) ≤ C ∧
        (∀ t ∈ Icc a b, ‖D t (z t)‖ ≤ C) := by
  obtain ⟨q, hq⟩ := brezis_resolvent_exists G hproper hlsc hconvex 1 zero_lt_one z₀
  let v := (1 : ℝ)⁻¹ • (z₀ - q)
  change v ∈ brezisSubdifferential G q at hq
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (hD q)
  let M := max 0 m
  have hM : 0 ≤ M := le_max_left _ _
  let R := Real.exp ((2 * (L : ℝ) + 1) * (b - a)) *
    (‖z₀ - q‖ ^ 2 + (b - a) * (‖v‖ ^ 2 + (M + ‖v‖) ^ 2))
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let B := (L : ℝ) * (R + 1) + M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let ℓ := (G q).untop (brezis_subgradient_finite hproper hq) -
    ‖v‖ * (R + 1) - ‖v‖ ^ 2 / 2
  let C := max B (2 * ((G z₀).untop hdom - ℓ) + (b - a) * B ^ 2)
  refine ⟨C, hB.trans (le_max_left _ _), fun ε hε hε₁ => ?_⟩
  obtain ⟨A, hAlip, hA⟩ := brezis_yosida_exists G hproper hlsc hconvex ε hε
  let f (t : ℝ) (x : H) := -A x - D t x
  obtain ⟨z, hz₀, hz⟩ := brezis_picard_compact f hab
    (fun t ht => hAlip.neg.sub (hL t ht))
    (fun x => continuousOn_const.sub (hD x)) z₀
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hDzc := brezis_continuousOn_force hD hL hzc
  have hAzc := hAlip.continuous.comp_continuousOn hzc
  have hode (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt z (-A (z t) - D t (z t)) t :=
    (hz t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hd (t : ℝ) (ht : t ∈ Icc a b) : ‖D t (z t)‖ ≤ (L : ℝ) * ‖z t - q‖ + M := by
    calc
      _ ≤ ‖D t (z t) - D t q‖ + ‖D t q‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add (by simpa only [dist_eq_norm] using (hL t ht).dist_le_mul (z t) q)
        ((hm t ht).trans (le_max_right _ _))
  have hstate (t : ℝ) (ht : t ∈ Icc a b) : ‖z t - q‖ ≤ R + 1 := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hsq := brezis_yosida_state_bound hproper hε.le hε₁ ht.1 L.coe_nonneg hM hq
      (hzc.mono hsub) (hAzc.mono hsub) (hDzc.mono hsub)
      (fun s hs => hode s ⟨hs.1, hs.2.trans_le ht.2⟩) (fun s _ => hA (z s))
      (fun s hs => hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    rw [hz₀] at hsq
    have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
    have hsq' : ‖z t - q‖ ^ 2 ≤ R := hsq.trans <| mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (by positivity)))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (by positivity)))
      (by positivity : 0 ≤ ‖z₀ - q‖ ^ 2 + (t - a) * (‖v‖ ^ 2 + (M + ‖v‖) ^ 2))
      (Real.exp_pos _).le
    nlinarith [sq_nonneg (‖z t - q‖ - 1)]
  have hforce (t : ℝ) (ht : t ∈ Icc a b) : ‖D t (z t)‖ ≤ B :=
    (hd t ht).trans (add_le_add (mul_le_mul_of_nonneg_left (hstate t ht) L.coe_nonneg) le_rfl)
  refine ⟨z, A ∘ z, hz₀, hzc, hAzc, hode, fun t => hA (z t), ?_,
    fun t ht => (hforce t ht).trans (le_max_left _ _)⟩
  have henergy := brezis_yosida_energy hproper hε hAlip.continuous hA hab hzc hDzc hode
  have hstart := brezis_envelope_initial_le hproper hε hA hdom
  have hstop : ℓ ≤ brezisEnvelope G ε A (z b) := by
    have hlower := brezis_envelope_lower hproper hε hA hq (z b)
    have hin : -(‖v‖ * (R + 1)) ≤ inner ℝ v (z b - q) := by
      rw [← neg_le_neg_iff, ← inner_neg_left, neg_neg]
      exact (real_inner_le_norm (-v) (z b - q)).trans (by
        rw [norm_neg]; exact mul_le_mul_of_nonneg_left (hstate b ⟨hab, le_rfl⟩) (norm_nonneg v))
    have hεv := mul_le_mul_of_nonneg_right hε₁ (sq_nonneg ‖v‖)
    dsimp [ℓ]
    linarith
  have hforceInt : (∫ t in a..b, ‖D t (z t)‖ ^ 2) ≤ (b - a) * B ^ 2 := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hab
      ((hDzc.norm.pow 2).intervalIntegrable_of_Icc hab) (intervalIntegrable_const (c := B ^ 2))
    intro t ht
    exact pow_le_pow_left₀ (norm_nonneg _) (hforce t ht) 2
  rw [hz₀] at henergy
  apply le_trans _ (le_max_right _ _)
  change (∫ t in a..b, ‖A (z t)‖ ^ 2) ≤ _
  linarith

private theorem brezis_uniform_limit {X H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {s : Set X} {z : ℕ → X → H} {ε : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hε : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ n m t, t ∈ s → ‖z n t - z m t‖ ^ 2 ≤ C * (ε n + ε m)) :
    ∃ x : X → H, TendstoUniformlyOn z x atTop s := by
  have hcauchy (r : ℝ) (hr : 0 < r) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t ∈ s, dist (z n t) (z m t) < r := by
    have hlim : Tendsto (fun n : ℕ => C * ε n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hε
    have hsml : ∀ᶠ n in atTop, C * ε n < r ^ 2 / 2 :=
      hlim.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsml
    refine ⟨N, fun n hn m hm t ht => ?_⟩
    rw [dist_eq_norm]
    have h := hbound n m t ht
    rw [mul_add] at h
    nlinarith [hN n hn, hN m hm, norm_nonneg (z n t - z m t)]
  have hlim (t : X) (ht : t ∈ s) : ∃ x, Tendsto (fun n => z n t) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro r hr
    obtain ⟨N, hN⟩ := hcauchy r hr
    exact ⟨N, fun n hn m hm => hN n hn m hm t ht⟩
  classical
  let x (t : X) : H := if ht : t ∈ s then Classical.choose (hlim t ht) else 0
  have hx (t : X) (ht : t ∈ s) : Tendsto (fun n => z n t) atTop (𝓝 (x t)) := by
    simpa only [x, dif_pos ht] using Classical.choose_spec (hlim t ht)
  refine ⟨x, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro r hr
  obtain ⟨N, hN⟩ := hcauchy (r / 2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  have hdist : Tendsto (fun m => dist (z m t) (z n t)) atTop (𝓝 (dist (x t) (z n t))) :=
    (hx t ht).dist tendsto_const_nhds
  have hle : dist (x t) (z n t) ≤ r / 2 := le_of_tendsto hdist (by
    filter_upwards [eventually_ge_atTop N] with m hm using (hN m hm n hn t ht).le)
  exact hle.trans_lt (by linarith)

private theorem brezis_regularized_evi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ w, G w ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) {a b : ℝ} (hab : a ≤ b)
    {z u f : ℝ → H} (hz : ContinuousOn z (Icc a b))
    (hu : ContinuousOn u (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hode : ∀ t ∈ Ioo a b, HasDerivAt z (-u t - f t) t)
    (hsub : ∀ t ∈ Ioo a b, u t ∈ brezisSubdifferential G (z t - ε • u t))
    (q v : H) (hv : v ∈ brezisSubdifferential G q) :
    ‖z b - q‖ ^ 2 - ‖z a - q‖ ^ 2 +
      (∫ t in a..b, 2 * inner ℝ (v + f t) (z t - q)) ≤
      ε * ∫ t in a..b, ‖u t‖ ^ 2 + ‖v‖ ^ 2 := by
  let E (t : ℝ) := ‖z t - q‖ ^ 2
  let dE (t : ℝ) := 2 * inner ℝ (z t - q) (-u t - f t)
  let F (t : ℝ) := 2 * inner ℝ (v + f t) (z t - q)
  let B (t : ℝ) := ‖u t‖ ^ 2 + ‖v‖ ^ 2
  have hzq : ContinuousOn (fun t => z t - q) (Icc a b) := hz.sub continuousOn_const
  have hdc : ContinuousOn dE (Icc a b) := continuousOn_const.mul (hzq.inner (hu.neg.sub hf))
  have hFc : ContinuousOn F (Icc a b) := continuousOn_const.mul ((continuousOn_const.add hf).inner hzq)
  have hBc : ContinuousOn B (Icc a b) := (hu.norm.pow 2).add continuousOn_const
  have hd := hdc.intervalIntegrable_of_Icc (μ := volume) hab
  have hiF := hFc.intervalIntegrable_of_Icc (μ := volume) hab
  have hiB := hBc.intervalIntegrable_of_Icc (μ := volume) hab
  have hFTC : (∫ t in a..b, dE t) = E b - E a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hzq.norm.pow 2) _ hd
    intro t ht
    simpa only [sub_zero] using ((hode t ht).sub (hasDerivAt_const t q)).norm_sq
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hab (hd.add hiF)
      (hiB.const_mul ε) fun t ht => by
    have hv' : v ∈ brezisSubdifferential G (q - (0 : ℝ) • v) := by simpa using hv
    have hmon := brezis_yosida_pairwise hproper hε le_rfl (hsub t ht) hv'
    have hdiff : -u t - f t = -(u t - v) - (v + f t) := by abel
    dsimp [dE, F, B]
    rw [real_inner_comm, hdiff, inner_sub_left, inner_neg_left]
    linarith
  rw [intervalIntegral.integral_add hd hiF, hFTC] at hle
  simpa only [E, F, B, intervalIntegral.integral_const_mul] using hle

private theorem brezis_weak_cluster {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u : ℕ → H} {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (l : Filter ℕ) (v : H), l.NeBot ∧ l ≤ atTop ∧
      ∀ w : H, Tendsto (fun n => inner ℝ w (u n)) l (𝓝 (inner ℝ w v)) := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  let g (n : ℕ) : WeakDual ℝ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n))
  have hg (n : ℕ) : g n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C := by
    change InnerProductSpace.toDual ℝ H (u n) ∈ Metric.closedBall 0 C
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hC n
  obtain ⟨w, _, hw⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C).ultrafilter_le_nhds'
    (l.map g) (show ∀ᶠ n in (l : Filter ℕ), g n ∈ _ from Eventually.of_forall hg)
  change Tendsto g (l : Filter ℕ) (𝓝 w) at hw
  let v := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual w)
  refine ⟨l, v, inferInstance, Ultrafilter.of_le _, fun q => ?_⟩
  have hq := (WeakDual.eval_continuous (𝕜 := ℝ) q).continuousAt.tendsto.comp hw
  have hqv : w q = inner ℝ v q := by
    rw [← InnerProductSpace.toDual_apply_apply]
    change (WeakDual.toStrongDual w) q = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  change Tendsto (fun n => inner ℝ (u n) q) (l : Filter ℕ) (𝓝 (w q)) at hq
  rw [hqv] at hq
  simpa only [real_inner_comm q] using hq

private theorem brezis_limit_primitive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℝ} (hab : a ≤ b)
    {z : ℕ → ℝ → H} {v : ℕ → ℝ → H} {x : ℝ → H} (hlim : TendstoUniformlyOn z x atTop (Icc a b))
    (hzc : ∀ n, ContinuousOn (z n) (Icc a b)) (hvc : ∀ n, ContinuousOn (v n) (Icc a b))
    (hd : ∀ n t, t ∈ Ioo a b → HasDerivAt (z n) (v n t) t)
    {C : ℝ} (hC : ∀ n, (∫ t in a..b, ‖v n t‖ ^ 2) ≤ C) :
    ∃ u : ℝ → H, IntervalIntegrable u volume a b ∧
      ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, u s := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hLp (n : ℕ) : MemLp (v n) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm ?_).mpr
    · exact ((hvc n).norm.pow 2).intervalIntegrable_of_Icc hab |>.1
    · exact ((hvc n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  let V (n : ℕ) : Lp H 2 μ := (hLp n).toLp (v n)
  have hV (n : ℕ) : ‖V n‖ ≤ C + 1 := by
    have hsq : ‖V n‖ ^ 2 = ∫ t in a..b, ‖v n t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hab]
      apply integral_congr_ae
      filter_upwards [(hLp n).coeFn_toLp] with t ht
      rw [show V n t = v n t from ht, real_inner_self_eq_norm_sq]
    have h := hC n
    rw [← hsq] at h
    nlinarith [sq_nonneg (‖V n‖ - 1)]
  obtain ⟨l, U, hln, hl, hweak⟩ := brezis_weak_cluster hV
  letI : l.NeBot := hln
  have hUi : Integrable U μ := integrableOn_univ.mp
    (integrableOn_Lp_of_measure_ne_top U fact_one_le_two_ennreal.elim (measure_ne_top μ univ))
  refine ⟨U, (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hUi, fun t ht => ?_⟩
  have hsub : Ioc a t ⊆ Ioc a b := Ioc_subset_Ioc le_rfl ht.2
  have hrestrict : μ.restrict (Ioc a t) = volume.restrict (Ioc a t) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
  have hident (n : ℕ) : (∫ s in Ioc a t, V n s ∂μ) = z n t - z n a := by
    rw [hrestrict, ← intervalIntegral.integral_of_le ht.1]
    have hsub' : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hint := ((hvc n).mono hsub').intervalIntegrable_of_Icc (μ := volume) ht.1
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ((hzc n).mono hsub')
      (fun s hs => hd n s ⟨hs.1, hs.2.trans_le ht.2⟩) hint,
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    rw [← hrestrict]
    exact ae_restrict_of_ae ((hLp n).coeFn_toLp)
  have htest (q : H) : inner ℝ q (x t - x a) = inner ℝ q (∫ s in a..t, U s) := by
    let W : Lp H 2 μ := indicatorConstLp 2 measurableSet_Ioc (by finiteness : μ (Ioc a t) ≠ ⊤) q
    have hw := hweak W
    have hW (f : Lp H 2 μ) : inner ℝ W f = inner ℝ q (∫ s in Ioc a t, f s ∂μ) :=
      L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ measurableSet_Ioc _ q f
    simp only [hW, hident] at hw
    have hx := ((hlim.tendsto_at ht).sub (hlim.tendsto_at (left_mem_Icc.mpr hab))).mono_left hl
    have hx' := (continuous_const.inner continuous_id : Continuous fun y : H => inner ℝ q y)
      |>.continuousAt.tendsto.comp hx
    rw [hrestrict, ← intervalIntegral.integral_of_le ht.1] at hw
    exact tendsto_nhds_unique hx' hw
  have hdiff : x t - x a = ∫ s in a..t, U s := by
    let q := (x t - x a) - ∫ s in a..t, U s
    have hzero : inner ℝ q q = 0 := by
      change inner ℝ q ((x t - x a) - ∫ s in a..t, U s) = 0
      rw [inner_sub_right, htest, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  exact eq_add_of_sub_eq' hdiff

private theorem brezis_tendsto_integral {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {a b : ℝ} (hab : a ≤ b) {f : ℕ → ℝ → H} {g : ℝ → H}
    (hf : ∀ n, ContinuousOn (f n) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hlim : TendstoUniformlyOn f g atTop (Icc a b)) :
    Tendsto (fun n => ∫ t in a..b, f n t) atTop (𝓝 (∫ t in a..b, g t)) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  have hlen : 0 ≤ b - a := sub_nonneg.mpr hab
  have hlen' : 0 < b - a + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (r / (b - a + 1)) (div_pos hr hlen')]
    with n hn
  rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_sub
    (hg.intervalIntegrable_of_Icc hab) ((hf n).intervalIntegrable_of_Icc hab)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => g t - f n t) (a := a) (b := b) fun t ht => by
      rw [← dist_eq_norm]
      exact (hn t (uIcc_of_le hab ▸ uIoc_subset_uIcc ht)).le
  rw [abs_of_nonneg hlen] at h
  apply h.trans_lt
  rw [div_mul_eq_mul_div, div_lt_iff₀ hlen']
  nlinarith

private theorem brezis_tendsto_evi_integrand {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b : ℝ} {D : ℝ → H → H} {L : NNReal}
    (hL : ∀ t ∈ Icc a b, LipschitzWith L (D t)) {z : ℕ → ℝ → H} {x : ℝ → H}
    (hx : ContinuousOn x (Icc a b)) (hlim : TendstoUniformlyOn z x atTop (Icc a b))
    {C : ℝ} (hC : 0 ≤ C) (hforce : ∀ n t, t ∈ Icc a b → ‖D t (z n t)‖ ≤ C) (q v : H) :
    TendstoUniformlyOn (fun n t => 2 * inner ℝ (v + D t (z n t)) (z n t - q))
      (fun t => 2 * inner ℝ (v + D t (x t)) (x t - q)) atTop (Icc a b) := by
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx.sub continuousOn_const :
    ContinuousOn (fun t => x t - q) (Icc a b))
  let Z := max 0 m
  have hZ : 0 ≤ Z := le_max_left _ _
  let K := 2 * ((L : ℝ) * Z + (‖v‖ + C))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro r hr
  have hK' : 0 < K + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim (r / (K + 1)) (div_pos hr hK')]
    with n hn t ht
  have hDx : ‖D t (x t) - D t (z n t)‖ ≤ (L : ℝ) * ‖x t - z n t‖ := by
    simpa only [dist_eq_norm] using (hL t ht).dist_le_mul (x t) (z n t)
  have hterm₁ : ‖inner ℝ (D t (x t) - D t (z n t)) (x t - q)‖ ≤
      ((L : ℝ) * ‖x t - z n t‖) * Z :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul hDx ((hm t ht).trans (le_max_right _ _)) (norm_nonneg _) (by positivity))
  have hterm₂ : ‖inner ℝ (v + D t (z n t)) (x t - z n t)‖ ≤ (‖v‖ + C) * ‖x t - z n t‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add le_rfl (hforce n t ht))) (norm_nonneg _))
  rw [dist_eq_norm, ← mul_sub]
  have hsplit : inner ℝ (v + D t (x t)) (x t - q) - inner ℝ (v + D t (z n t)) (z n t - q) =
      inner ℝ (D t (x t) - D t (z n t)) (x t - q) +
        inner ℝ (v + D t (z n t)) (x t - z n t) := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left]
    ring
  rw [hsplit, norm_mul, show ‖(2 : ℝ)‖ = 2 by norm_num]
  have hbound : 2 * ‖inner ℝ (D t (x t) - D t (z n t)) (x t - q) +
      inner ℝ (v + D t (z n t)) (x t - z n t)‖ ≤ K * ‖x t - z n t‖ := by
    have h := (norm_add_le _ _).trans (add_le_add hterm₁ hterm₂)
    calc
      _ ≤ 2 * (((L : ℝ) * ‖x t - z n t‖) * Z + (‖v‖ + C) * ‖x t - z n t‖) :=
        mul_le_mul_of_nonneg_left h zero_le_two
      _ = K * ‖x t - z n t‖ := by dsimp [K]; ring
  refine hbound.trans_lt ?_
  have hn' := hn t ht
  rw [dist_eq_norm, lt_div_iff₀ hK'] at hn'
  nlinarith [norm_nonneg (x t - z n t)]

private theorem brezis_ae_hasDerivAt_integral {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {f : ℝ → H} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, ∀ c, HasDerivAt (fun x => ∫ t in c..x, f t) (f x) x := by
  have hint (x y : ℝ) : IntervalIntegrable f volume x y :=
    intervalIntegrable_iff.mpr <|
      (hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hLDT := (IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_average hf
  have hset (a b : ℝ) : ∫ t in Ioc a b, f t = ∫ t in Icc a b, f t :=
    integral_Icc_eq_integral_Ioc (x := a) (y := b) (X := ℝ) |>.symm
  filter_upwards [hLDT] with x hx
  intro c
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_left)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≤ x := (show y < x from hy).le
    simp [slope, average, intervalIntegral.integral_interval_sub_left, hint,
      intervalIntegral.integral_of_ge, hy', hset, smul_neg, ← neg_smul]
    rw [neg_inv, neg_sub]
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_right)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : x ≤ y := (show x < y from hy).le
    simp [slope, average, intervalIntegral.integral_interval_sub_left, hint,
      intervalIntegral.integral_of_le, hy', hset]

private theorem brezis_primitive_regular {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {a b : ℝ} (hab : a ≤ b) {x u : ℝ → H}
    (hu : IntervalIntegrable u volume a b) (hx : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, u s) :
    AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt x (u t) t := by
  let g := (Ioc a b).indicator u
  have hg : Integrable g volume := hu.1.integrable_indicator measurableSet_Ioc
  have hrep (t : ℝ) (ht : t ∈ Icc a b) : x t = x a + ∫ s in a..t, g s := by
    rw [hx t ht]
    congr 1
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (indicator_of_mem (Ioc_subset_Ioc le_rfl ht.2 hs) u).symm
  constructor
  · let E (t : ℝ) := ∫ s in a..t, ‖g s‖
    have hE : AbsolutelyContinuousOnInterval E a b :=
      (hg.norm.intervalIntegrable (a := a) (b := b)).absolutelyContinuousOnInterval_intervalIntegral
        (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
    have hle (t s : ℝ) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hst : s ≤ t) :
        dist (x t) (x s) ≤ dist (E t) (E s) := by
      rw [dist_eq_norm, hrep t ht, hrep s hs, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left hg.intervalIntegrable hg.intervalIntegrable,
        Real.dist_eq, show E t - E s = ∫ r in s..t, ‖g r‖ from
          intervalIntegral.integral_interval_sub_left hg.norm.intervalIntegrable hg.norm.intervalIntegrable]
      exact (intervalIntegral.norm_integral_le_integral_norm hst).trans (le_abs_self _)
    rw [absolutelyContinuousOnInterval_iff] at hE ⊢
    intro r hr
    obtain ⟨δ, hδ, hd⟩ := hE r hr
    refine ⟨δ, hδ, fun F hF hlen => lt_of_le_of_lt (Finset.sum_le_sum ?_) (hd F hF hlen)⟩
    intro i hi
    have ht := (hF.1 i hi).1
    have hs := (hF.1 i hi).2
    rw [uIcc_of_le hab] at ht hs
    rcases le_total (F.2 i).2 (F.2 i).1 with h | h
    · exact hle _ _ ht hs h
    · rw [dist_comm (x (F.2 i).1), dist_comm (E (F.2 i).1)]
      exact hle _ _ hs ht h
  · have hd := brezis_ae_hasDerivAt_integral hg.locallyIntegrable
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioo] with t ht htab
    have htg : g t = u t := indicator_of_mem (show t ∈ Ioc a b from ⟨htab.1, htab.2.le⟩) _
    have hder := (ht a).const_add (x a)
    rw [htg] at hder
    exact hder.congr_of_eventuallyEq <| Filter.Eventually.mono (Icc_mem_nhds htab.1 htab.2) hrep

private theorem brezis_subgradient_of_evi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → WithTop ℝ}
    (hproper : ∃ x, G x ≠ ⊤) (hlsc : LowerSemicontinuous G)
    (hconvex : Convex ℝ {p : H × ℝ | G p.1 ≤ p.2}) {a b : ℝ}
    {x f : ℝ → H} (hx : ContinuousOn x (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hEVI : ∀ q v, v ∈ brezisSubdifferential G q → ∀ c d, a ≤ c → c ≤ d → d ≤ b →
      ‖x d - q‖ ^ 2 - ‖x c - q‖ ^ 2 + (∫ s in c..d, 2 * inner ℝ (v + f s) (x s - q)) ≤ 0)
    {t : ℝ} (ht : t ∈ Ioo a b) {u : H} (hu : HasDerivAt x u t) :
    -u - f t ∈ brezisSubdifferential G (x t) := by
  apply brezis_mem_of_monotone_relation hproper hlsc hconvex
  intro q v hv
  let B (s : ℝ) := 2 * inner ℝ (v + f s) (x s - q)
  let E (s : ℝ) := ‖x s - q‖ ^ 2 + ∫ r in a..s, B r
  have hB : ContinuousOn B (Icc a b) := continuousOn_const.mul
    ((continuousOn_const.add hf).inner (hx.sub continuousOn_const))
  have hint (s : ℝ) (hs : s ∈ Icc a b) : IntervalIntegrable B volume a s :=
    (hB.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  have hanti : AntitoneOn E (Icc a b) := by
    intro c hc d hd hcd
    have h := hEVI q v hv c d hc.1 hcd hd.2
    rw [← intervalIntegral.integral_interval_sub_left (hint d hd) (hint c hc)] at h
    dsimp [E]
    linarith
  have hnhds := Icc_mem_nhds ht.1 ht.2
  have hBc : ContinuousAt B t := (hB t (Ioo_subset_Icc_self ht)).continuousAt hnhds
  have hBi : StronglyMeasurableAtFilter B (𝓝 t) := ⟨Icc a b, hnhds,
    hB.aestronglyMeasurable measurableSet_Icc⟩
  have hdi := intervalIntegral.integral_hasDerivAt_right (hint t (Ioo_subset_Icc_self ht)) hBi hBc
  have hder : HasDerivAt E (2 * inner ℝ (x t - q) u + B t) t := by
    simpa only [sub_zero] using ((hu.sub (hasDerivAt_const t q)).norm_sq.add hdi)
  have hle : 2 * inner ℝ (x t - q) u + B t ≤ 0 := by
    rw [← hder.deriv, ← derivWithin_of_mem_nhds hnhds]
    exact hanti.derivWithin_nonpos
  dsimp [B] at hle
  rw [real_inner_comm (u) (x t - q), inner_add_left] at hle
  rw [inner_sub_left, inner_sub_left, inner_neg_left]
  linarith

private theorem brezis_compact_solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H → WithTop ℝ}
    (hproper : ∃ x, G x ≠ ⊤) (hlsc : LowerSemicontinuous G)
    (hconvex : Convex ℝ {p : H × ℝ | G p.1 ≤ p.2}) {D : ℝ → H → H}
    {a b : ℝ} (hab : a ≤ b) {L : NNReal}
    (hD : ∀ x, ContinuousOn (fun t => D t x) (Icc a b))
    (hL : ∀ t ∈ Icc a b, LipschitzWith L (D t)) {z₀ : H} (hdom : G z₀ ≠ ⊤) :
    ∃ x dx : ℝ → H, x a = z₀ ∧ ContinuousOn x (Icc a b) ∧
      (∀ c d, a ≤ c → c ≤ d → d ≤ b → AbsolutelyContinuousOnInterval x c d) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt x (dx t) t ∧
        -dx t - D t (x t) ∈ brezisSubdifferential G (x t) := by
  obtain ⟨C, hC, hpaths⟩ := brezis_regularized_paths hproper hlsc hconvex hab hD hL hdom
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    rw [div_le_iff₀ (by positivity)]
    simp
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z u hz₀ hz hu hode hgraph henergy hforce using fun n => hpaths (ε n) (hε n) (hε₁ n)
  let f (n : ℕ) (t : ℝ) := D t (z n t)
  have hf (n : ℕ) : ContinuousOn (f n) (Icc a b) := brezis_continuousOn_force hD hL (hz n)
  have hint (n : ℕ) := ((hu n).norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hsubint (n : ℕ) {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
      (∫ t in c..d, ‖u n t‖ ^ 2) ≤ C :=
    (intervalIntegral.integral_mono_interval hac hcd hdb
      (Eventually.of_forall (fun t => sq_nonneg ‖u n t‖)) (hint n)).trans (henergy n)
  let M := Real.exp (2 * (L : ℝ) * (b - a)) * (2 * C)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hdifference (n m : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖z n t - z m t‖ ^ 2 ≤ M * (ε n + ε m) := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have h := brezis_yosida_stability hproper (hε n).le (hε m).le ht.1 L.coe_nonneg
      ((hz n).mono hsub) ((hz m).mono hsub) ((hu n).mono hsub) ((hu m).mono hsub)
      ((hf n).mono hsub) ((hf m).mono hsub)
      (fun s hs => hode n s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs => hode m s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s _ => hgraph n s) (fun s _ => hgraph m s)
      (fun s hs => by
        simpa only [f, dist_eq_norm] using
          (hL s ⟨hs.1.le, hs.2.le.trans ht.2⟩).dist_le_mul (z n s) (z m s))
    have hsum : (∫ s in a..t, ‖u n s‖ ^ 2 + ‖u m s‖ ^ 2) ≤ 2 * C := by
      rw [intervalIntegral.integral_add
        (((hu n).mono hsub).norm.pow 2 |>.intervalIntegrable_of_Icc ht.1)
        (((hu m).mono hsub).norm.pow 2 |>.intervalIntegrable_of_Icc ht.1)]
      linarith [hsubint n le_rfl ht.1 ht.2, hsubint m le_rfl ht.1 ht.2]
    simp only [hz₀ n, hz₀ m, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at h
    have hεnm := add_nonneg (hε n).le (hε m).le
    have hexp : Real.exp (2 * (L : ℝ) * (t - a)) ≤ Real.exp (2 * (L : ℝ) * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (by positivity))
    calc
      _ ≤ Real.exp (2 * (L : ℝ) * (t - a)) * ((ε n + ε m) * (2 * C)) :=
        h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hεnm) (Real.exp_pos _).le)
      _ ≤ Real.exp (2 * (L : ℝ) * (b - a)) * ((ε n + ε m) * (2 * C)) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = M * (ε n + ε m) := by dsimp [M]; ring
  obtain ⟨x, hlim⟩ := brezis_uniform_limit hM hεlim hdifference
  have hxa : x a = z₀ := tendsto_nhds_unique (hlim.tendsto_at (left_mem_Icc.mpr hab))
    (by simpa only [hz₀] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => z₀) atTop (𝓝 z₀)))
  have hx := hlim.continuousOn (Eventually.of_forall hz).frequently
  let v (n : ℕ) (t : ℝ) := -u n t - f n t
  have hvc (n : ℕ) : ContinuousOn (v n) (Icc a b) := (hu n).neg.sub (hf n)
  have hvelocity (n : ℕ) : (∫ t in a..b, ‖v n t‖ ^ 2) ≤ 2 * C + (b - a) * (2 * C ^ 2) := by
    have hconst : IntervalIntegrable (fun _ : ℝ => 2 * C ^ 2) volume a b := intervalIntegrable_const
    have hle := intervalIntegral.integral_mono_on hab
      (((hvc n).norm.pow 2).intervalIntegrable_of_Icc hab) (((hint n).const_mul 2).add hconst)
      fun t ht => by
        have htri : ‖v n t‖ ≤ ‖u n t‖ + C := by
          simpa only [v, norm_neg] using (norm_sub_le (-u n t) (f n t)).trans
            (add_le_add le_rfl (hforce n t ht))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖u n t‖ - C)]
    rw [intervalIntegral.integral_add ((hint n).const_mul 2) hconst,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith [henergy n]
  obtain ⟨dx, hdx, hrep⟩ := brezis_limit_primitive hab hlim hz hvc hode hvelocity
  have hae := (brezis_primitive_regular hab hdx hrep).2
  have hAc (c d : ℝ) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
      AbsolutelyContinuousOnInterval x c d := by
    have hsub (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable dx volume a t :=
      hdx.mono_set' (by rw [uIoc_of_le ht.1, uIoc_of_le hab]; exact Ioc_subset_Ioc le_rfl ht.2)
    have hc : c ∈ Icc a b := ⟨hac, hcd.trans hdb⟩
    have hint' : IntervalIntegrable dx volume c d :=
      hdx.mono_set' (by rw [uIoc_of_le hcd, uIoc_of_le hab]; exact Ioc_subset_Ioc hac hdb)
    refine (brezis_primitive_regular hcd hint' (fun t ht => ?_)).1
    have ht' : t ∈ Icc a b := ⟨hac.trans ht.1, ht.2.trans hdb⟩
    rw [hrep t ht', hrep c hc,
      ← intervalIntegral.integral_interval_sub_left (hsub t ht') (hsub c hc)]
    abel
  refine ⟨x, dx, hxa, hx, hAc, ?_⟩
  have hfx := brezis_continuousOn_force hD hL hx
  have hEVI (q w : H) (hw : w ∈ brezisSubdifferential G q)
      (c d : ℝ) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
      ‖x d - q‖ ^ 2 - ‖x c - q‖ ^ 2 +
        (∫ s in c..d, 2 * inner ℝ (w + D s (x s)) (x s - q)) ≤ 0 := by
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    have hF := brezis_tendsto_evi_integrand hL hx hlim hC hforce q w
    have hI := brezis_tendsto_integral hcd
      (fun n => continuousOn_const.mul ((continuousOn_const.add ((hf n).mono hsub)).inner
        (((hz n).mono hsub).sub continuousOn_const)))
      (continuousOn_const.mul ((continuousOn_const.add (hfx.mono hsub)).inner
        ((hx.mono hsub).sub continuousOn_const))) (hF.mono hsub)
    have hendpoint (t : ℝ) (ht : t ∈ Icc c d) :
        Tendsto (fun n => ‖z n t - q‖ ^ 2) atTop (𝓝 (‖x t - q‖ ^ 2)) :=
      ((hlim.tendsto_at (hsub ht)).sub tendsto_const_nhds).norm.pow 2
    have h₁ := hendpoint d (right_mem_Icc.mpr hcd)
    have h₂ := hendpoint c (left_mem_Icc.mpr hcd)
    have hright : Tendsto (fun n => ε n * (C + (d - c) * ‖w‖ ^ 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hεlim.mul tendsto_const_nhds
    apply le_of_tendsto_of_tendsto ((h₁.sub h₂).add hI) hright
    refine Eventually.of_forall fun n => ?_
    have h := brezis_regularized_evi hproper (hε n).le hcd ((hz n).mono hsub)
      ((hu n).mono hsub) ((hf n).mono hsub)
      (fun t ht => hode n t ⟨hac.trans_lt ht.1, ht.2.trans_le hdb⟩) (fun t _ => hgraph n t) q w hw
    have hi := (((hu n).mono hsub).norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hcd
    rw [intervalIntegral.integral_add hi (intervalIntegrable_const (c := ‖w‖ ^ 2)),
      intervalIntegral.integral_const, smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (hsubint n hac hcd hdb) le_rfl) (hε n).le)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htab
  exact ⟨ht, brezis_subgradient_of_evi hproper hlsc hconvex hx hfx hEVI htab ht⟩

private theorem absContinuous_norm {H : Type*} [NormedAddCommGroup H]
    {f : ℝ → H} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖f t‖) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt ?_ (hsmall E hE hlen)⟩
  exact Finset.sum_le_sum fun _ _ => by
    simpa only [dist_eq_norm] using dist_norm_norm_le (f _) (f _)

private theorem brezis_comparison {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (G : H → WithTop ℝ) (hproper : ∃ x, G x ≠ ⊤)
    (D : ℝ → H → H) {a b : ℝ} (hab : a < b) {L : NNReal}
    (hD : ∀ t ∈ Icc a b, LipschitzWith L (D t)) {x y dx dy : ℝ → H}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hy : AbsolutelyContinuousOnInterval y a b)
    (hsolx : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt x (dx t) t ∧
      ∃ u ∈ brezisSubdifferential G (x t), dx t + u + D t (x t) = 0)
    (hsoly : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt y (dy t) t ∧
      ∃ v ∈ brezisSubdifferential G (y t), dy t + v + D t (y t) = 0) :
    Real.exp (-(2 * (L : ℝ)) * b) * ‖x b - y b‖ ^ 2 ≤
      Real.exp (-(2 * (L : ℝ)) * a) * ‖x a - y a‖ ^ 2 := by
  let c : ℝ := 2 * (L : ℝ)
  let factor (t : ℝ) := Real.exp (-c * t)
  let energy (t : ℝ) := factor t * ‖x t - y t‖ ^ 2
  have hnorm : AbsolutelyContinuousOnInterval (fun t => ‖x t - y t‖) a b :=
    absContinuous_norm (f := fun t => x t - y t) (hx.sub hy)
  have hfactor : ContDiff ℝ 1 factor :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have henergy : AbsolutelyContinuousOnInterval energy a b := by
    simpa only [energy, pow_two] using
      hfactor.contDiffOn.absolutelyContinuousOnInterval.mul (hnorm.mul hnorm)
  have hderiv : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv energy t ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hsolx, hsoly] with t ht htx hty
    obtain ⟨hdtX, u, hu, huEq⟩ := htx
    obtain ⟨hdtY, v, hv, hvEq⟩ := hty
    have hmon := brezisSubdifferential_monotone G hproper hu hv
    have hdiff : dx t - dy t = -(u - v) - (D t (x t) - D t (y t)) := by
      rw [add_assoc] at huEq hvEq
      rw [eq_neg_of_add_eq_zero_left huEq, eq_neg_of_add_eq_zero_left hvEq]
      abel
    have hlip : ‖D t (x t) - D t (y t)‖ ≤ (L : ℝ) * ‖x t - y t‖ := by
      simpa only [dist_eq_norm] using
        (hD t ⟨ht.1.le, ht.2⟩).dist_le_mul (x t) (y t)
    have hinner :
        inner ℝ (x t - y t) (dx t - dy t) ≤ (L : ℝ) * ‖x t - y t‖ ^ 2 := by
      have hbound := le_trans
        (le_abs_self (inner ℝ (-(D t (x t) - D t (y t))) (x t - y t)))
        (by
          simpa only [Real.norm_eq_abs, norm_neg] using
            (norm_inner_le_norm (𝕜 := ℝ) (-(D t (x t) - D t (y t))) (x t - y t)))
      have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (x t - y t))
      rw [real_inner_comm, hdiff, sub_eq_add_neg, inner_add_left,
        inner_neg_left (u - v)]
      nlinarith
    have hdfactor : HasDerivAt factor (factor t * (-c)) t := by
      simpa [factor] using ((hasDerivAt_id t).const_mul (-c)).exp
    rw [show deriv energy t =
        factor t * (-c) * ‖x t - y t‖ ^ 2 +
          factor t * (2 * inner ℝ (x t - y t) (dx t - dy t)) from
      (hdfactor.mul (hdtX.sub hdtY).norm_sq).deriv]
    have hsign : 0 ≤ factor t := (Real.exp_pos _).le
    have hweighted := mul_le_mul_of_nonneg_left hinner hsign
    dsimp [c] at *
    nlinarith
  have hint : (∫ t in a..b, deriv energy t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact integral_nonpos_of_ae hderiv
  rw [henergy.integral_deriv_eq_sub] at hint
  exact sub_nonpos.mp hint

private theorem brezis_compact_agree {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} (hproper : ∃ x, G x ≠ ⊤) {D : ℝ → H → H}
    {a b c t : ℝ} (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a c) {L : NNReal}
    (hL : ∀ s ∈ Icc a t, LipschitzWith L (D s)) {x y dx dy : ℝ → H}
    (hstart : x a = y a) (hxc : ContinuousOn x (Icc a b)) (hyc : ContinuousOn y (Icc a c))
    (hx : ∀ l r, a ≤ l → l ≤ r → r ≤ b → AbsolutelyContinuousOnInterval x l r)
    (hy : ∀ l r, a ≤ l → l ≤ r → r ≤ c → AbsolutelyContinuousOnInterval y l r)
    (hxd : ∀ᵐ s ∂volume.restrict (Ioo a b), HasDerivAt x (dx s) s ∧
      -dx s - D s (x s) ∈ brezisSubdifferential G (x s))
    (hyd : ∀ᵐ s ∂volume.restrict (Ioo a c), HasDerivAt y (dy s) s ∧
      -dy s - D s (y s) ∈ brezisSubdifferential G (y s)) : x t = y t := by
  let E (s : ℝ) := Real.exp (-(2 * (L : ℝ)) * s) * ‖x s - y s‖ ^ 2
  have hcomp : ∀ s ∈ Ioo a t, E t ≤ E s := by
    intro s hs
    have hsubx : Ioc s t ⊆ Ioo a b := fun r hr => ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
    have hsuby : Ioc s t ⊆ Ioo a c := fun r hr => ⟨hs.1.trans hr.1, hr.2.trans_lt ht'.2⟩
    have hsolx : ∀ᵐ r ∂volume.restrict (Ioc s t), HasDerivAt x (dx r) r ∧
        ∃ u ∈ brezisSubdifferential G (x r), dx r + u + D r (x r) = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubx hxd] with r hr
      exact ⟨hr.1, -dx r - D r (x r), hr.2, by abel⟩
    have hsoly : ∀ᵐ r ∂volume.restrict (Ioc s t), HasDerivAt y (dy r) r ∧
        ∃ u ∈ brezisSubdifferential G (y r), dy r + u + D r (y r) = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsuby hyd] with r hr
      exact ⟨hr.1, -dy r - D r (y r), hr.2, by abel⟩
    exact brezis_comparison G hproper D hs.2 (fun r hr => hL r ⟨hs.1.le.trans hr.1, hr.2⟩)
      (hx s t hs.1.le hs.2.le ht.2.le) (hy s t hs.1.le hs.2.le ht'.2.le) hsolx hsoly
  have he : ContinuousOn E (Icc a t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (((hxc.mono (Icc_subset_Icc le_rfl ht.2.le)).sub
        (hyc.mono (Icc_subset_Icc le_rfl ht'.2.le))).norm.pow 2)
  have he₀ : E a = 0 := by simp [E, hstart]
  have hle : E t ≤ 0 := by
    rw [← he₀]
    have hmem := Ioo_mem_nhdsGT ht.1
    have hfilter : 𝓝[>] a ≤ 𝓝[Icc a t] a := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Filter.Eventually.mono hmem (fun _ hs => Ioo_subset_Icc_self hs)))
    exact ge_of_tendsto ((he a (left_mem_Icc.mpr ht.1.le)).mono_left hfilter)
      (Filter.Eventually.mono hmem (fun _ hs => hcomp _ hs))
  have hsq : ‖x t - y t‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

private theorem realNormedSpace_eq {H : Type*} [NormedAddCommGroup H]
    (A B : NormedSpace ℝ H) : A = B := by
  have hA : (letI := A; ContinuousSMul ℝ H) := by
    letI := A
    infer_instance
  have hB : (letI := B; ContinuousSMul ℝ H) := by
    letI := B
    infer_instance
  apply NormedSpace.ext
  funext r x
  exact @map_real_smul H _ A.toModule _ hA H _ B.toModule _ hB _
    (H →+ H) _ _ (AddMonoidHom.id H) continuous_id r x

/-- A strong solution on `[a, b]`, with derivatives taken on its interior. -/
def BrezisStrongSolutionOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : H → WithTop ℝ) (D : ℝ → H → H) (z : ℝ → H) (a b : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval z a b ∧
    ∃ dz : ℝ → H, ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt z (dz t) t ∧
      -dz t - D t (z t) ∈ brezisSubdifferential G (z t)

private theorem brezis_affine_uniform_lipschitz {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {D : ℝ → H → H} {a b : ℝ}
    (hDcontinuous : ∀ x, ContinuousOn (fun t => D t x) (Icc a b))
    (hDaffine : ∀ t ∈ Icc a b, ∃ A : H →L[ℝ] H, ∀ x, D t x = A x + D t 0) :
    ∃ L : NNReal, ∀ t ∈ Icc a b, LipschitzWith L (D t) := by
  let A (t : Icc a b) : H →L[ℝ] H := Classical.choose (hDaffine t t.property)
  have hA (t : Icc a b) (x : H) : D t x = A t x + D t 0 :=
    Classical.choose_spec (hDaffine t t.property) x
  have hpointwise (x : H) : ∃ C : ℝ, ∀ t : Icc a b, ‖A t x‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hDcontinuous x).sub (hDcontinuous 0))
    refine ⟨C, fun t => ?_⟩
    have hlinear : A t x = D t x - D t 0 := eq_sub_of_add_eq (hA t x).symm
    rw [hlinear]
    exact hC t t.property
  obtain ⟨C, hC⟩ := banach_steinhaus (g := A) hpointwise
  let L : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨L, fun t ht => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  let s : Icc a b := ⟨t, ht⟩
  have hnorm : ‖A s‖ ≤ (L : ℝ) := (hC s).trans (le_max_left _ _)
  have hlip := (A s).lipschitzWith_of_opNorm_le hnorm
  change dist (D s x) (D s y) ≤ (L : ℝ) * dist x y
  rw [hA s x, hA s y]
  simpa only [dist_eq_norm, add_sub_add_right_eq_sub] using hlip.dist_le_mul x y

theorem brezis_evolution_inclusion {H : Type*} [NormedAddCommGroup H] [S : NormedSpace ℝ H]
    [I : InnerProductSpace ℝ H] [CompleteSpace H] (G : H → WithTop ℝ)
    (D : ℝ → H → H) (z₀ : H) (t₀ T : ℝ) (hT : t₀ ≤ T) (hproper : ∃ x, G x ≠ ⊤)
    (hlsc : LowerSemicontinuous G) (hconvex : Convex ℝ {p : H × ℝ | G p.1 ≤ p.2})
    (hDcontinuous : ∀ x, ContinuousOn (fun t => D t x) (Icc t₀ T))
    (hDaffine : ∀ t ∈ Icc t₀ T, ∃ A : H →L[ℝ] H, ∀ x, D t x = A x + D t 0)
    (hdom : G z₀ ≠ ⊤) :
    ∃ z : ℝ → H, z t₀ = z₀ ∧ BrezisStrongSolutionOn G D z t₀ T ∧
      ∀ w : ℝ → H, w t₀ = z₀ → BrezisStrongSolutionOn G D w t₀ T →
        EqOn w z (Icc t₀ T) := by
  have hSpace : S = I.toNormedSpace := realNormedSpace_eq _ _
  subst S
  obtain ⟨L, hL⟩ := brezis_affine_uniform_lipschitz hDcontinuous hDaffine
  obtain ⟨z, dz, hz₀, hzcont, hzAC, hdz⟩ :=
    brezis_compact_solution hproper hlsc hconvex hT hDcontinuous hL hdom
  refine ⟨z, hz₀, ⟨hzAC t₀ T le_rfl hT le_rfl, dz, hdz⟩, ?_⟩
  intro w hw₀ hw
  obtain ⟨hwAC, dw, hdw⟩ := hw
  rcases hT.eq_or_lt with heq | hlt
  · intro t ht
    have ht₀ : t = t₀ := le_antisymm (ht.2.trans_eq heq.symm) ht.1
    rw [ht₀, hw₀, hz₀]
  have hwcont : ContinuousOn w (Icc t₀ T) := by
    simpa only [uIcc_of_le hlt.le] using hwAC.continuousOn
  have hwSub (a b : ℝ) (ha : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      AbsolutelyContinuousOnInterval w a b := by
    apply hwAC.mono
    simpa only [uIcc_of_le hlt.le, uIcc_of_le hab] using
      (Icc_subset_Icc ha hb : Icc a b ⊆ Icc t₀ T)
  have hinterior : EqOn w z (Ioo t₀ T) := by
    intro t ht
    exact brezis_compact_agree hproper ht ht
      (fun s hs => hL s ⟨hs.1, hs.2.trans ht.2.le⟩) (hw₀.trans hz₀.symm)
      hwcont hzcont hwSub hzAC hdw hdz
  exact hinterior.of_subset_closure hwcont hzcont Ioo_subset_Icc_self
    (closure_Ioo hlt.ne).ge

end AttouchFadiliKungurtsevHessianDamping2023
