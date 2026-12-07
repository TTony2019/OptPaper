import Mathlib

noncomputable section

open Filter MeasureTheory Topology
open scoped Topology

namespace OsherSethian1988

/-- The concave flux occurring in the graph formulation. -/
def concaveGraphFlux (u : ℝ) : ℝ :=
  -Real.sqrt (1 + u ^ 2)

/-- A classical solution of the parabolic regularization
`u_t + (G(u))_x = ε ∂_x (G(u)^2 u_x)`. -/
def IsViscousConcaveGraphSolution (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ,
    deriv (fun τ => u τ x) t
        + deriv (fun y => concaveGraphFlux (u t y)) x
      = ε * deriv
          (fun y => concaveGraphFlux (u t y) ^ 2 * deriv (u t) y) x

/-- The distributional conservation law obtained when the viscosity vanishes.
The two coordinates are time and space, in that order. -/
def IsWeakConcaveGraphSolution (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ × ℝ → ℝ,
    HasCompactSupport ψ →
    ContDiff ℝ 1 ψ →
    (∫ z : ℝ × ℝ,
        u z.1 z.2 * deriv (fun τ => ψ (τ, z.2)) z.1
          + concaveGraphFlux (u z.1 z.2) *
              deriv (fun y => ψ (z.1, y)) z.2) = 0

/-- Rankine--Hugoniot speed for the fixed concave flux. -/
def concaveGraphShockSpeed (uLeft uRight : ℝ) : ℝ :=
  (concaveGraphFlux uRight - concaveGraphFlux uLeft) / (uRight - uLeft)

/-- Lax's incoming-characteristic condition at a jump. -/
def CharacteristicsEnterShock (uLeft uRight : ℝ) : Prop :=
  uLeft ≠ uRight ∧
    deriv concaveGraphFlux uRight < concaveGraphShockSpeed uLeft uRight ∧
    concaveGraphShockSpeed uLeft uRight < deriv concaveGraphFlux uLeft

/-- The left and right traces of a solution at a possible shock. -/
def HasShockTraces (u : ℝ → ℝ → ℝ) (t x uLeft uRight : ℝ) : Prop :=
  Tendsto (fun y => u t y) (𝓝[<] x) (𝓝 uLeft) ∧
    Tendsto (fun y => u t y) (𝓝[>] x) (𝓝 uRight)

/-- Every genuine jump of the limiting conservation-law solution has
characteristics entering it from both sides. -/
def SatisfiesIncomingCharacteristicCriterion (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃t x uLeft uRight : ℝ⦄,
    HasShockTraces u t x uLeft uRight →
    uLeft ≠ uRight →
    CharacteristicsEnterShock uLeft uRight

/-- A corner of a graph, expressed by its two one-sided secant slopes. -/
def HasGraphCornerSlopes
    (graph : ℝ → ℝ → ℝ) (t x slopeLeft slopeRight : ℝ) : Prop :=
  Tendsto
      (fun y => (graph t y - graph t x) / (y - x))
      (𝓝[<] x) (𝓝 slopeLeft) ∧
    Tendsto
      (fun y => (graph t y - graph t x) / (y - x))
      (𝓝[>] x) (𝓝 slopeRight) ∧
    slopeLeft ≠ slopeRight

/-- The corner version of the incoming-characteristic entropy criterion. -/
def GraphCornersSatisfyIncomingCharacteristicCriterion
    (graph : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃t x slopeLeft slopeRight : ℝ⦄,
    HasGraphCornerSlopes graph t x slopeLeft slopeRight →
    CharacteristicsEnterShock slopeLeft slopeRight

/-- `graph` corresponds to `u` at shocks when the one-sided values of `u`
are exactly the one-sided slopes of the graph. -/
def IsCorrespondingGraph
    (u graph : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃t x slopeLeft slopeRight : ℝ⦄,
    (HasShockTraces u t x slopeLeft slopeRight ∧ slopeLeft ≠ slopeRight) ↔
      HasGraphCornerSlopes graph t x slopeLeft slopeRight

/-- Classical unit-viscosity traveling-profile data. The profile equation is
the differential equation, rather than an assumed integrated flux identity. -/
structure IsConcaveGraphTravelingProfile
    (a b s : ℝ) (U : ℝ → ℝ) : Prop where
  distinct : a ≠ b
  smooth : ContDiff ℝ 2 U
  left_limit : Tendsto U atBot (𝓝 a)
  right_limit : Tendsto U atTop (𝓝 b)
  left_deriv_limit : Tendsto (deriv U) atBot (𝓝 0)
  right_deriv_limit : Tendsto (deriv U) atTop (𝓝 0)
  profile_eq : ∀ r : ℝ,
    (deriv concaveGraphFlux (U r) - s) * deriv U r =
      deriv (fun q => (1 + U q ^ 2) * deriv U q) r

/-- The viscosity-rescaled classical traveling wave. -/
def concaveGraphViscousTravelingWave
    (s : ℝ) (U : ℝ → ℝ) (ε t x : ℝ) : ℝ :=
  U ((x - s * t) / ε)

/-- A moving step, with the value on the shock line specified separately. -/
def concaveGraphMovingStep (a b s c t x : ℝ) : ℝ :=
  if x < s * t then a else if s * t < x then b else c

/-- The squared graph flux is the diffusion coefficient in the profile ODE. -/
lemma concaveGraphFlux_sq (v : ℝ) :
    concaveGraphFlux v ^ 2 = 1 + v ^ 2 := by
  dsimp [concaveGraphFlux]
  rw [neg_sq, Real.sq_sqrt (by positivity)]

/-- The diffusion coefficient never degenerates. -/
lemma concaveGraphDiffusion_pos (v : ℝ) : 0 < 1 + v ^ 2 := by
  positivity

/-- Classical regularity of the fixed graph flux. -/
lemma concaveGraphFlux_contDiff : ContDiff ℝ 2 concaveGraphFlux := by
  exact ((contDiff_const.add (contDiff_id.pow 2)).sqrt
    (fun v => ne_of_gt (concaveGraphDiffusion_pos v))).neg

/-- The first derivative, in a form suitable for the chain rule. -/
lemma concaveGraphFlux_hasDerivAt (v : ℝ) :
    HasDerivAt concaveGraphFlux (-v / Real.sqrt (1 + v ^ 2)) v := by
  have h := (((hasDerivAt_id v).pow 2).const_add 1).sqrt
    (ne_of_gt (concaveGraphDiffusion_pos v))
  convert h.neg using 1 <;> dsimp [concaveGraphFlux] <;> ring

/-- The second derivative of the fixed flux. -/
lemma concaveGraphFlux_second_deriv (v : ℝ) :
    deriv (deriv concaveGraphFlux) v =
      -1 / ((1 + v ^ 2) * Real.sqrt (1 + v ^ 2)) := by
  have hpos := Real.sqrt_pos.2 (concaveGraphDiffusion_pos v)
  have hs := (((hasDerivAt_id v).pow 2).const_add 1).sqrt
    (ne_of_gt (concaveGraphDiffusion_pos v))
  have hder := ((hasDerivAt_id v).neg.div hs (ne_of_gt hpos)).deriv
  have heq : deriv concaveGraphFlux = fun x => -x / Real.sqrt (1 + x ^ 2) :=
    funext (fun x => (concaveGraphFlux_hasDerivAt x).deriv)
  simp only [Pi.pow_apply, Pi.neg_apply, Pi.div_apply, id_eq] at hder
  change deriv (fun x => -x / Real.sqrt (1 + x ^ 2)) v = _ at hder
  norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one] at hder
  rw [heq, hder]
  have hsq := Real.sq_sqrt (le_of_lt (concaveGraphDiffusion_pos v))
  field_simp
  rw [hsq]
  ring

/-- Input for `strictConcaveOn_univ_of_deriv2_neg`; no new concavity API. -/
lemma concaveGraphFlux_second_deriv_neg (v : ℝ) :
    deriv (deriv concaveGraphFlux) v < 0 := by
  rw [concaveGraphFlux_second_deriv]
  exact div_neg_of_neg_of_pos (by norm_num)
    (mul_pos (concaveGraphDiffusion_pos v)
      (Real.sqrt_pos.2 (concaveGraphDiffusion_pos v)))

/-- The first integral must be derived from the differential profile equation
and its limits at negative infinity. -/
lemma concaveGraphProfile_integrated
    {a b s : ℝ} {U : ℝ → ℝ}
    (hprofile : IsConcaveGraphTravelingProfile a b s U) (r : ℝ) :
    (1 + U r ^ 2) * deriv U r =
      concaveGraphFlux (U r) - concaveGraphFlux a - s * (U r - a) := by
  let D : ℝ → ℝ := fun q => (1 + U q ^ 2) * deriv U q
  let F : ℝ → ℝ := fun q => D q - concaveGraphFlux (U q) + s * U q
  have hU : Differentiable ℝ U := hprofile.smooth.differentiable (by norm_num)
  have hD : Differentiable ℝ D :=
    ((differentiable_const (1 : ℝ)).add (hU.pow 2)).mul hprofile.smooth.differentiable_deriv_two
  have hF : ∀ q, HasDerivAt F 0 q := by
    intro q
    have h := ((hD q).hasDerivAt.sub
      ((concaveGraphFlux_hasDerivAt (U q)).comp q (hU q).hasDerivAt)).add
        ((hU q).hasDerivAt.const_mul s)
    have heq := hprofile.profile_eq q
    have hg := (concaveGraphFlux_hasDerivAt (U q)).deriv
    convert h using 1 <;> dsimp [F, D] at * <;> rw [hg] at heq <;> nlinarith
  have hc : ∀ q, F q = F r := fun q =>
    is_const_of_deriv_eq_zero (fun z => (hF z).differentiableAt)
      (fun z => (hF z).deriv) q r
  have hlim : Tendsto F atBot (𝓝 (-concaveGraphFlux a + s * a)) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (𝓝 1) := tendsto_const_nhds
    have h := ((h1.add (hprofile.left_limit.pow 2)).mul
      hprofile.left_deriv_limit).sub
        (concaveGraphFlux_contDiff.continuous.continuousAt.tendsto.comp hprofile.left_limit)
    simpa [F, D] using h.add (hprofile.left_limit.const_mul s)
  have hv := tendsto_nhds_unique
    (hlim.congr' (Filter.Eventually.of_forall hc)) tendsto_const_nhds
  dsimp [F, D] at hv
  linarith

/-- The positive-infinity limit of the first integral fixes the shock speed. -/
lemma concaveGraphProfile_rankineHugoniot
    {a b s : ℝ} {U : ℝ → ℝ}
    (hprofile : IsConcaveGraphTravelingProfile a b s U) :
    s * (b - a) = concaveGraphFlux b - concaveGraphFlux a := by
  have hl : Tendsto (fun r => (1 + U r ^ 2) * deriv U r) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.add (hprofile.right_limit.pow 2)).mul
      hprofile.right_deriv_limit
  have hr : Tendsto
      (fun r => concaveGraphFlux (U r) - concaveGraphFlux a - s * (U r - a))
      atTop (𝓝 (concaveGraphFlux b - concaveGraphFlux a - s * (b - a))) :=
    ((concaveGraphFlux_contDiff.continuous.continuousAt.tendsto.comp
      hprofile.right_limit).sub_const _).sub
        ((hprofile.right_limit.sub_const a).const_mul s)
  have he := tendsto_nhds_unique hl
    (hr.congr' (Filter.Eventually.of_forall
      (fun r => (concaveGraphProfile_integrated hprofile r).symm)))
  linarith

/-- A descending connection has a negative derivative at an interior value. -/
lemma exists_descending_crossing
    (V : ℝ → ℝ) (a b : ℝ) (hsmooth : ContDiff ℝ 1 V)
    (hleft : Tendsto V atBot (𝓝 a))
    (hright : Tendsto V atTop (𝓝 b)) (hba : b < a) :
    ∃ r : ℝ, b < V r ∧ V r < a ∧ deriv V r < 0 := by
  let α := (2 * a + b) / 3
  let β := (a + 2 * b) / 3
  have hbβ : b < β := by dsimp [β]; linarith
  have hβα : β < α := by dsimp [α, β]; linarith
  have hαa : α < a := by dsimp [α]; linarith
  obtain ⟨A, hA, hA0⟩ :=
    ((hleft.eventually (eventually_gt_nhds hαa)).and (eventually_lt_atBot 0)).exists
  obtain ⟨B, hB, hB0⟩ :=
    ((hright.eventually (eventually_lt_nhds hbβ)).and (eventually_gt_atTop 0)).exists
  have hAB : A < B := lt_trans hA0 hB0
  have hc := hsmooth.continuous
  let K := Set.Icc A B ∩ V ⁻¹' {α}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hKne : K.Nonempty := by
    obtain ⟨z, hz, hv⟩ := intermediate_value_Icc' hAB.le hc.continuousOn
      (show α ∈ Set.Icc (V B) (V A) from ⟨by linarith, hA.le⟩)
    exact ⟨z, hz, hv⟩
  obtain ⟨X, hXm, hXmax⟩ := hK.exists_isGreatest hKne
  have hVX : V X = α := hXm.2
  have hXB : X < B := lt_of_le_of_ne hXm.1.2 (by
    intro he
    rw [he] at hVX
    linarith)
  let J := Set.Icc X B ∩ V ⁻¹' {β}
  have hJ : IsCompact J := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hJne : J.Nonempty := by
    obtain ⟨z, hz, hv⟩ := intermediate_value_Icc' hXB.le hc.continuousOn
      (show β ∈ Set.Icc (V B) (V X) from ⟨hB.le, by rw [hVX]; exact hβα.le⟩)
    exact ⟨z, hz, hv⟩
  obtain ⟨Y, hYm, hYmin⟩ := hJ.exists_isLeast hJne
  have hVY : V Y = β := hYm.2
  have hXY : X < Y := lt_of_le_of_ne hYm.1.1 (by
    intro he
    rw [← he, hVX] at hVY
    exact (ne_of_gt hβα) hVY)
  obtain ⟨r, hr, hdr⟩ := exists_deriv_eq_slope V hXY hc.continuousOn
    (hsmooth.differentiable (by norm_num)).differentiableOn
  have hrB : r < B := lt_of_lt_of_le hr.2 hYm.1.2
  have hra : V r < α := by
    by_contra hn
    obtain ⟨z, hz, hv⟩ := intermediate_value_Icc' hrB.le hc.continuousOn
      (show α ∈ Set.Icc (V B) (V r) from ⟨by linarith, le_of_not_gt hn⟩)
    have hzK : z ∈ K := ⟨⟨le_trans hXm.1.1 (le_trans hr.1.le hz.1), hz.2⟩, hv⟩
    have := hXmax hzK
    linarith [hz.1, hr.1]
  have hbr : β < V r := by
    by_contra hn
    obtain ⟨z, hz, hv⟩ := intermediate_value_Icc' hr.1.le hc.continuousOn
      (show β ∈ Set.Icc (V r) (V X) from ⟨le_of_not_gt hn, by rw [hVX]; exact hβα.le⟩)
    have hzJ : z ∈ J := ⟨⟨hz.1, le_trans hz.2 hrB.le⟩, hv⟩
    have := hYmin hzJ
    linarith [hz.2, hr.2]
  refine ⟨r, lt_trans hbβ hbr, lt_trans hra hαa, ?_⟩
  rw [hdr, hVX, hVY]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hβα) (sub_pos.mpr hXY)

/-- Positive diffusion and strict flux concavity select the increasing jump. -/
lemma concaveGraphProfile_endpoints_order
    {a b s : ℝ} {U : ℝ → ℝ}
    (hprofile : IsConcaveGraphTravelingProfile a b s U) : a < b := by
  by_contra hn
  have hba : b < a := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hprofile.distinct)
  obtain ⟨r, hbr, hra, hd⟩ := exists_descending_crossing U a b
    (hprofile.smooth.of_le (by norm_num)) hprofile.left_limit hprofile.right_limit hba
  have hc : StrictConcaveOn ℝ Set.univ concaveGraphFlux :=
    strictConcaveOn_univ_of_deriv2_neg concaveGraphFlux_contDiff.continuous
      concaveGraphFlux_second_deriv_neg
  let α := (a - U r) / (a - b)
  let β := (U r - b) / (a - b)
  have hden : 0 < a - b := sub_pos.mpr hba
  have hα : 0 < α := div_pos (sub_pos.mpr hra) hden
  have hβ : 0 < β := div_pos (sub_pos.mpr hbr) hden
  have hab : α + β = 1 := by dsimp [α, β]; field_simp [ne_of_gt hden]; ring
  have hv : α * b + β * a = U r := by dsimp [α, β]; field_simp [ne_of_gt hden]; ring
  have hc' := hc.2 (Set.mem_univ b) (Set.mem_univ a) (ne_of_lt hba) hα hβ hab
  simp only [smul_eq_mul] at hc'
  rw [hv] at hc'
  have hRH := concaveGraphProfile_rankineHugoniot hprofile
  have hchord : α * concaveGraphFlux b + β * concaveGraphFlux a =
      concaveGraphFlux a + s * (U r - a) := by
    dsimp [α, β]
    field_simp [ne_of_gt hden]
    linear_combination (U r - a) * hRH
  rw [hchord] at hc'
  have hi := concaveGraphProfile_integrated hprofile r
  have hneg := mul_neg_of_pos_of_neg (concaveGraphDiffusion_pos (U r)) hd
  linarith

/-- Rescaling a classical unit-viscosity profile gives the required PDE. -/
lemma concaveGraphProfile_rescaled_viscous
    {a b s : ℝ} {U : ℝ → ℝ}
    (hprofile : IsConcaveGraphTravelingProfile a b s U)
    (ε : ℝ) (hε : 0 < ε) :
    IsViscousConcaveGraphSolution ε (concaveGraphViscousTravelingWave s U ε) := by
  have hU : Differentiable ℝ U := hprofile.smooth.differentiable (by norm_num)
  let D : ℝ → ℝ := fun q => (1 + U q ^ 2) * deriv U q
  have hD : Differentiable ℝ D :=
    ((differentiable_const (1 : ℝ)).add (hU.pow 2)).mul hprofile.smooth.differentiable_deriv_two
  intro t x
  let r := (x - s * t) / ε
  have hspace : ∀ y, HasDerivAt (fun y => (y - s * t) / ε) (1 / ε) y := by
    intro y
    simpa using ((hasDerivAt_id y).sub_const (s * t)).div_const ε
  have htime : HasDerivAt (fun τ => (x - s * τ) / ε) (-s / ε) t := by
    simpa using (((hasDerivAt_id t).const_mul s).const_sub x).div_const ε
  have hx : ∀ y, deriv (concaveGraphViscousTravelingWave s U ε t) y =
      deriv U ((y - s * t) / ε) * (1 / ε) := by
    intro y
    exact ((hU _).hasDerivAt.comp y (hspace y)).deriv
  have ht : deriv (fun τ => concaveGraphViscousTravelingWave s U ε τ x) t =
      deriv U r * (-s / ε) :=
    ((hU _).hasDerivAt.comp t htime).deriv
  have hg : deriv (fun y => concaveGraphFlux
      (concaveGraphViscousTravelingWave s U ε t y)) x =
      deriv concaveGraphFlux (U r) * (deriv U r * (1 / ε)) := by
    exact (((concaveGraphFlux_contDiff.differentiable (by norm_num) _).hasDerivAt).comp x
      ((hU _).hasDerivAt.comp x (hspace x))).deriv
  have hf : (fun y => concaveGraphFlux
      (concaveGraphViscousTravelingWave s U ε t y) ^ 2 *
        deriv (concaveGraphViscousTravelingWave s U ε t) y) =
      fun y => D ((y - s * t) / ε) / ε := by
    funext y
    rw [hx, concaveGraphFlux_sq]
    dsimp [concaveGraphViscousTravelingWave, D]
    ring
  have hd : deriv (fun y => D ((y - s * t) / ε) / ε) x =
      (deriv D r * (1 / ε)) / ε := by
    have hcomp : HasDerivAt (fun y => D ((y - s * t) / ε))
        (deriv D r * (1 / ε)) x := by
      have hDr : HasDerivAt D (deriv D r) ((x - s * t) / ε) := (hD r).hasDerivAt
      simpa only [Function.comp_def] using hDr.comp x (hspace x)
    exact (hcomp.div_const ε).deriv
  change _ + _ = ε * _
  rw [ht, hg, hf, hd]
  have he := hprofile.profile_eq r
  change (deriv concaveGraphFlux (U r) - s) * deriv U r = deriv D r at he
  rw [← he]
  field_simp [ne_of_gt hε]
  <;> ring

/-- The shock-line representative is `U 0`, so convergence is pointwise there
as well as on either side. -/
lemma concaveGraphProfile_rescaled_limit
    {a b s : ℝ} {U : ℝ → ℝ}
    (hprofile : IsConcaveGraphTravelingProfile a b s U) (t x : ℝ) :
    Tendsto (fun ε => concaveGraphViscousTravelingWave s U ε t x)
      (𝓝[>] (0 : ℝ)) (𝓝 (concaveGraphMovingStep a b s (U 0) t x)) := by
  rcases lt_trichotomy x (s * t) with hx | hx | hx
  · simp only [concaveGraphMovingStep, if_pos hx]
    apply hprofile.left_limit.comp
    simpa [concaveGraphViscousTravelingWave, div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr hx)
  · simp only [concaveGraphViscousTravelingWave, concaveGraphMovingStep, hx,
      sub_self, zero_div, lt_self_iff_false, if_false]
    exact tendsto_const_nhds
  · simp only [concaveGraphMovingStep, if_neg (not_lt.mpr (le_of_lt hx)), if_pos hx]
    apply hprofile.right_limit.comp
    simpa [concaveGraphViscousTravelingWave, div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr hx)

private lemma integral_jump_deriv (a b c r : ℝ) (f : ℝ → ℝ)
    (hdiff : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    (∫ x, (if x < r then a else if r < x then b else c) * deriv f x) =
      (a - b) * f r := by
  have hi : Integrable (deriv f) :=
    hdiff.continuous_deriv_one.integrable_of_hasCompactSupport hsupp.deriv
  have he : (fun x => (if x < r then a else if r < x then b else c) * deriv f x)
      =ᵐ[volume] (Set.Iic r).piecewise (fun x => a * deriv f x) (fun x => b * deriv f x) := by
    filter_upwards [volume.ae_ne r] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [Set.piecewise, h, h.le]
    · simp [Set.piecewise, h, not_lt.mpr h.le, not_le.mpr h]
  rw [integral_congr_ae he, integral_piecewise measurableSet_Iic
    (hi.const_mul a).integrableOn (hi.const_mul b).integrableOn,
    Set.compl_Iic, integral_const_mul, integral_const_mul,
    HasCompactSupport.integral_Iic_deriv_eq hdiff hsupp r,
    HasCompactSupport.integral_Ioi_deriv_eq hdiff hsupp r]
  ring

private lemma test_slice_support_left (ψ : ℝ × ℝ → ℝ)
    (hsupp : HasCompactSupport ψ) (x : ℝ) :
    HasCompactSupport (fun t => ψ (t, x)) := by
  apply hsupp.comp_isClosedEmbedding
  refine ⟨isEmbedding_prodMkLeft x, ?_⟩
  convert isClosed_eq (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    (continuous_const : Continuous (fun _ : ℝ × ℝ => x)) using 1
  ext ⟨u, v⟩
  simp [Prod.mk.injEq, eq_comm]

private lemma test_slice_support_right (ψ : ℝ × ℝ → ℝ)
    (hsupp : HasCompactSupport ψ) (t : ℝ) :
    HasCompactSupport (fun x => ψ (t, x)) := by
  apply hsupp.comp_isClosedEmbedding
  refine ⟨isEmbedding_prodMkRight t, ?_⟩
  convert isClosed_eq (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    (continuous_const : Continuous (fun _ : ℝ × ℝ => t)) using 1
  ext ⟨u, v⟩
  simp [Prod.mk.injEq, eq_comm]

private lemma movingStep_mul_integrable (a b s c : ℝ)
    (f : ℝ × ℝ → ℝ) (hf : Integrable f) :
    Integrable (fun z => concaveGraphMovingStep a b s c z.1 z.2 * f z) := by
  have hL : MeasurableSet {z : ℝ × ℝ | z.2 < s * z.1} :=
    (isOpen_lt continuous_snd (continuous_const.mul continuous_fst)).measurableSet
  have hR : MeasurableSet {z : ℝ × ℝ | s * z.1 < z.2} :=
    (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd).measurableSet
  have hbc := Integrable.piecewise hR (hf.const_mul b).integrableOn
    (hf.const_mul c).integrableOn
  have habc := Integrable.piecewise hL (hf.const_mul a).integrableOn hbc.integrableOn
  simpa only [concaveGraphMovingStep, Set.piecewise, ite_mul] using habc

/-- The moving-step weak integral, before imposing Rankine--Hugoniot. -/
lemma concaveGraphMovingStep_weak_identity
    (a b s c : ℝ) (ψ : ℝ × ℝ → ℝ)
    (hsupport : HasCompactSupport ψ) (hsmooth : ContDiff ℝ 1 ψ) :
    (∫ z : ℝ × ℝ,
        concaveGraphMovingStep a b s c z.1 z.2 *
            deriv (fun τ => ψ (τ, z.2)) z.1
          + concaveGraphFlux (concaveGraphMovingStep a b s c z.1 z.2) *
            deriv (fun y => ψ (z.1, y)) z.2) =
      (s * (b - a) - (concaveGraphFlux b - concaveGraphFlux a)) *
        ∫ t : ℝ, ψ (t, s * t) := by
  have hψ := hsmooth.differentiable (by norm_num)
  have ht : (fun z : ℝ × ℝ => deriv (fun τ => ψ (τ, z.2)) z.1) =
      fun z => fderiv ℝ ψ z (1, 0) := by
    funext z
    exact ((hψ z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have hx : (fun z : ℝ × ℝ => deriv (fun y => ψ (z.1, y)) z.2) =
      fun z => fderiv ℝ ψ z (0, 1) := by
    funext z
    exact ((hψ z).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  have hti : Integrable (fun z : ℝ × ℝ => deriv (fun τ => ψ (τ, z.2)) z.1) := by
    rw [ht]
    exact ((hsmooth.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport (hsupport.fderiv_apply ℝ (1, 0))
  have hxi : Integrable (fun z : ℝ × ℝ => deriv (fun y => ψ (z.1, y)) z.2) := by
    rw [hx]
    exact ((hsmooth.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport (hsupport.fderiv_apply ℝ (0, 1))
  have hIt := movingStep_mul_integrable a b s c _ hti
  have hIx : Integrable (fun z : ℝ × ℝ =>
      concaveGraphFlux (concaveGraphMovingStep a b s c z.1 z.2) *
        deriv (fun y => ψ (z.1, y)) z.2) := by
    convert movingStep_mul_integrable (concaveGraphFlux a) (concaveGraphFlux b) s
      (concaveGraphFlux c) _ hxi using 1
    funext z
    dsimp [concaveGraphMovingStep]
    split_ifs <;> rfl
  have hspace : (∫ z : ℝ × ℝ,
      concaveGraphFlux (concaveGraphMovingStep a b s c z.1 z.2) *
        deriv (fun y => ψ (z.1, y)) z.2) =
      (concaveGraphFlux a - concaveGraphFlux b) * ∫ t, ψ (t, s * t) := by
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hIx]
    have hinner : ∀ t, (∫ x, concaveGraphFlux (concaveGraphMovingStep a b s c t x) *
        deriv (fun y => ψ (t, y)) x) =
        (concaveGraphFlux a - concaveGraphFlux b) * ψ (t, s * t) := by
      intro t
      convert integral_jump_deriv (concaveGraphFlux a) (concaveGraphFlux b)
        (concaveGraphFlux c) (s * t) (fun x => ψ (t, x))
        (hsmooth.comp (contDiff_const.prodMk contDiff_id))
        (test_slice_support_right ψ hsupport t) using 1
      congr 1
      funext x
      dsimp [concaveGraphMovingStep]
      split_ifs <;> rfl
    simp_rw [hinner]
    exact integral_const_mul _ _
  have htime : (∫ z : ℝ × ℝ,
      concaveGraphMovingStep a b s c z.1 z.2 * deriv (fun τ => ψ (τ, z.2)) z.1) =
      s * (b - a) * ∫ t, ψ (t, s * t) := by
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hIt]
    have hsd : ∀ x, ContDiff ℝ 1 (fun t => ψ (t, x)) := fun x =>
      hsmooth.comp (contDiff_id.prodMk contDiff_const)
    have hsc : ∀ x, HasCompactSupport (fun t => ψ (t, x)) :=
      test_slice_support_left ψ hsupport
    by_cases hs : s = 0
    · subst s
      have hz : ∀ x, (∫ t, concaveGraphMovingStep a b 0 c t x *
          deriv (fun τ => ψ (τ, x)) t) = 0 := by
        intro x
        have hd := integral_jump_deriv 1 1 1 0 (fun t => ψ (t, x)) (hsd x) (hsc x)
        simp only [ite_self, one_mul, sub_self, zero_mul] at hd
        simp only [concaveGraphMovingStep, zero_mul, integral_const_mul, hd, mul_zero]
      simp_rw [hz]
      simp
    · have hscale : (∫ x, ψ (x / s, x)) = |s| * ∫ t, ψ (t, s * t) := by
        have hh := Measure.integral_comp_mul_left (fun x => ψ (x / s, x)) s
        simp only [mul_div_cancel_left₀ _ hs, smul_eq_mul, abs_inv] at hh
        calc
          (∫ x, ψ (x / s, x)) = |s| * (|s|⁻¹ * ∫ x, ψ (x / s, x)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hs), one_mul]
          _ = |s| * ∫ t, ψ (t, s * t) := by rw [← hh]
      rcases lt_or_gt_of_ne hs with hsneg | hspos
      · have hinner : ∀ x, (∫ t, concaveGraphMovingStep a b s c t x *
            deriv (fun τ => ψ (τ, x)) t) = (a - b) * ψ (x / s, x) := by
          intro x
          convert integral_jump_deriv a b c (x / s) (fun t => ψ (t, x))
            (hsd x) (hsc x) using 1
          congr 1
          funext t
          have h1 : x < s * t ↔ t < x / s := by
            rw [lt_div_iff_of_neg hsneg, mul_comm]
          have h2 : s * t < x ↔ x / s < t := by
            rw [div_lt_iff_of_neg hsneg, mul_comm]
          simp only [concaveGraphMovingStep, h1, h2]
        simp_rw [hinner]
        rw [integral_const_mul, hscale, abs_of_neg hsneg]
        ring
      · have hinner : ∀ x, (∫ t, concaveGraphMovingStep a b s c t x *
            deriv (fun τ => ψ (τ, x)) t) = (b - a) * ψ (x / s, x) := by
          intro x
          convert integral_jump_deriv b a c (x / s) (fun t => ψ (t, x))
            (hsd x) (hsc x) using 1
          congr 1
          funext t
          have h1 : x < s * t ↔ x / s < t := by
            rw [div_lt_iff₀ hspos, mul_comm]
          have h2 : s * t < x ↔ t < x / s := by
            rw [lt_div_iff₀ hspos, mul_comm]
          simp only [concaveGraphMovingStep, h1, h2]
          split_ifs <;> first | rfl | exfalso; linarith
        simp_rw [hinner]
        rw [integral_const_mul, hscale, abs_of_pos hspos]
        ring
  rw [integral_add hIt hIx, htime, hspace]
  ring

/-- Every genuine jump of this step lies on the shock line and has the
prescribed end states. -/
lemma concaveGraphMovingStep_traces
    (a b s c t x L R : ℝ) (hab : a ≠ b)
    (htraces : HasShockTraces (concaveGraphMovingStep a b s c) t x L R)
    (hjump : L ≠ R) : x = s * t ∧ L = a ∧ R = b := by
  rcases lt_trichotomy x (s * t) with hx | hx | hx
  · have he : Tendsto (fun y => concaveGraphMovingStep a b s c t y) (𝓝 x) (𝓝 a) :=
      tendsto_const_nhds.congr' ((eventually_lt_nhds hx).mono
        (fun y hy => by simp [concaveGraphMovingStep, hy]))
    have hL := tendsto_nhds_unique htraces.1 (he.mono_left nhdsWithin_le_nhds)
    have hR := tendsto_nhds_unique htraces.2 (he.mono_left nhdsWithin_le_nhds)
    exact (hjump (hL.trans hR.symm)).elim
  · subst x
    refine ⟨rfl, ?_, ?_⟩
    · apply tendsto_nhds_unique htraces.1
      have hl : ∀ᶠ y in 𝓝[<] (s * t), y < s * t := self_mem_nhdsWithin
      exact tendsto_const_nhds.congr' (hl.mono
        (fun y hy => by simp [concaveGraphMovingStep, hy]))
    · apply tendsto_nhds_unique htraces.2
      have hr : ∀ᶠ y in 𝓝[>] (s * t), s * t < y := self_mem_nhdsWithin
      exact tendsto_const_nhds.congr' (hr.mono
        (fun y hy => by simp [concaveGraphMovingStep, hy, not_lt.mpr (le_of_lt hy)]))
  · have he : Tendsto (fun y => concaveGraphMovingStep a b s c t y) (𝓝 x) (𝓝 b) :=
      tendsto_const_nhds.congr' ((eventually_gt_nhds hx).mono
        (fun y hy => by simp [concaveGraphMovingStep, hy, not_lt.mpr (le_of_lt hy)]))
    have hL := tendsto_nhds_unique htraces.1 (he.mono_left nhdsWithin_le_nhds)
    have hR := tendsto_nhds_unique htraces.2 (he.mono_left nhdsWithin_le_nhds)
    exact (hjump (hL.trans hR.symm)).elim

/-- The given trace/corner correspondence transfers the entropy criterion. -/
lemma incomingCharacteristicCriterion_iff_graphCorners
    (u graph : ℝ → ℝ → ℝ) (hcorresponding : IsCorrespondingGraph u graph) :
    SatisfiesIncomingCharacteristicCriterion u ↔
      GraphCornersSatisfyIncomingCharacteristicCriterion graph := by
  constructor
  · intro h t x L R hc
    obtain ⟨ht, hn⟩ := hcorresponding.mpr hc
    exact h ht hn
  · intro h t x L R ht hn
    exact h (hcorresponding.mp ⟨ht, hn⟩)

/-- Restricted traveling-profile version of viscosity selection. The PDE,
pointwise limit, weak law, and incoming-characteristic criterion are conclusions;
only classical profile data are assumed. General viscous families are outside
the scope of this revised statement. -/
theorem vanishingViscosityEntropyCriterion
    (a b s : ℝ) (U : ℝ → ℝ)
    (hprofile : IsConcaveGraphTravelingProfile a b s U) :
    let uε := concaveGraphViscousTravelingWave s U
    let u := concaveGraphMovingStep a b s (U 0)
    (∀ ε : ℝ, 0 < ε → IsViscousConcaveGraphSolution ε (uε ε)) ∧
    (∀ t x : ℝ,
      Tendsto (fun ε => uε ε t x) (𝓝[>] (0 : ℝ)) (𝓝 (u t x))) ∧
    IsWeakConcaveGraphSolution u ∧
    SatisfiesIncomingCharacteristicCriterion u ∧
    ∀ graph : ℝ → ℝ → ℝ,
      IsCorrespondingGraph u graph →
        (SatisfiesIncomingCharacteristicCriterion u ↔
          GraphCornersSatisfyIncomingCharacteristicCriterion graph) := by
  refine ⟨concaveGraphProfile_rescaled_viscous hprofile,
    concaveGraphProfile_rescaled_limit hprofile, ?_, ?_, ?_⟩
  · intro ψ hsupp hdiff
    rw [concaveGraphMovingStep_weak_identity a b s (U 0) ψ hsupp hdiff,
      concaveGraphProfile_rankineHugoniot hprofile]
    simp
  · intro t x L R htraces hjump
    obtain ⟨hx, hL, hR⟩ := concaveGraphMovingStep_traces a b s (U 0) t x L R
      hprofile.distinct htraces hjump
    subst L
    subst R
    have hab := concaveGraphProfile_endpoints_order hprofile
    have hc : StrictConcaveOn ℝ Set.univ concaveGraphFlux :=
      strictConcaveOn_univ_of_deriv2_neg concaveGraphFlux_contDiff.continuous
        concaveGraphFlux_second_deriv_neg
    refine ⟨hprofile.distinct, ?_, ?_⟩
    · rw [(concaveGraphFlux_hasDerivAt b).deriv]
      simpa only [concaveGraphShockSpeed, slope_def_field] using
        hc.lt_slope_of_hasDerivAt (Set.mem_univ a) (Set.mem_univ b) hab
          (concaveGraphFlux_hasDerivAt b)
    · rw [(concaveGraphFlux_hasDerivAt a).deriv]
      simpa only [concaveGraphShockSpeed, slope_def_field] using
        hc.slope_lt_of_hasDerivAt (Set.mem_univ a) (Set.mem_univ b) hab
          (concaveGraphFlux_hasDerivAt a)
  · intro graph hgraph
    exact incomingCharacteristicCriterion_iff_graphCorners _ graph hgraph

end OsherSethian1988
