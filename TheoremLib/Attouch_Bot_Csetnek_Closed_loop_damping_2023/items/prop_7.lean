import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.Subdifferential
import Foundation.Convex.WeakClosed

open ERealFunction

/-- A convex subgradient of a proper function is a supporting vector at a finite value. -/
theorem perturbed_subgradient_flow_mem_subdifferential_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hproper : ERealFunction.IsProper f) {x w : H} :
    w ∈ subdifferential f x ↔
      f x ≠ ⊤ ∧ f x ≠ ⊥ ∧
        ∀ y : H, (inner ℝ w (y - x) : EReal) + f x ≤ f y := by
  change (∀ y : H, (inner ℝ (y - x) w : EReal) + f x ≤ f y) ↔ _
  constructor
  · intro hw
    have hx : f x ≠ ⊤ := by
      obtain ⟨y, hy⟩ := hproper.2
      intro htop
      have h := hw y
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h
      exact (ne_top_of_lt (show f y < ⊤ from hy)) (top_le_iff.mp h)
    exact ⟨hx, hproper.1 x, fun y ↦ by simpa only [real_inner_comm w (y - x)] using hw y⟩
  · rintro ⟨-, -, hw⟩ y
    simpa only [real_inner_comm (y - x) w] using hw y

/-- A strong solution on the positive half-line with its continuous initial trace. -/
structure StrongGlobalExtendedSubgradientFlow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (x k : ℝ → H) : Prop where
  continuousOn : ContinuousOn x (Set.Ici 0)
  locally_absolutelyContinuous :
    ∀ s t : ℝ, 0 < s → s ≤ t → AbsolutelyContinuousOnInterval x s t
  subgradient_flow : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
    ∃ v w : H, HasDerivAt x v t ∧ w ∈ subdifferential f (x t) ∧ v + w = k t

/-- The inclusion makes the squared distance to a minimizer dissipative, up to the forcing. -/
private theorem subgradient_flow_distance_deriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hproper : ERealFunction.IsProper f) {x k : ℝ → H}
    (hstrong : StrongGlobalExtendedSubgradientFlow f x k)
    {z : H} (hz : ∀ y, f z ≤ f y) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
      deriv (fun s ↦ ‖x s - z‖ ^ 2) t ≤ 2 * inner ℝ (k t) (x t - z) := by
  have hzsub : (0 : H) ∈ subdifferential f z := by
    change ∀ y : H, (inner ℝ (y - z) (0 : H) : EReal) + f z ≤ f y
    simpa using hz
  filter_upwards [hstrong.subgradient_flow] with t ht
  obtain ⟨v, w, hv, hw, heq⟩ := ht
  have hm := isMonotone_subdifferential f hproper w hw 0 hzsub
  rw [sub_zero] at hm
  have hd := ((hv.sub_const z).norm_sq).deriv
  rw [hd, ← heq, inner_add_left, real_inner_comm (x t - z) v]
  linarith

private theorem subgradient_flow_distance_ac
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {x k : ℝ → H} (hstrong : StrongGlobalExtendedSubgradientFlow f x k)
    (z : H) (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval (fun r ↦ ‖x r - z‖ ^ 2) s t := by
  have hnorm : AbsolutelyContinuousOnInterval (fun r ↦ ‖x r - z‖) s t := by
    apply squeeze_zero _ _ (hstrong.locally_absolutelyContinuous s t hs hst)
    · intro E
      exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    · intro E
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using
          (dist_norm_norm_le (x (E.2 i).1 - z) (x (E.2 i).2 - z))
  simpa [pow_two] using hnorm.mul hnorm

/-- Integrable forcing bounds the orbit and gives a limit for the distance to each minimizer. -/
private theorem subgradient_flow_minimizer_distance_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hproper : ERealFunction.IsProper f) {x k : ℝ → H}
    (hk : MeasureTheory.IntegrableOn k (Set.Ioi 0))
    (hstrong : StrongGlobalExtendedSubgradientFlow f x k)
    {z : H} (hz : ∀ y, f z ≤ f y) :
    ∃ R l : ℝ, (∀ t, 1 ≤ t → ‖x t - z‖ ≤ R) ∧
      Filter.Tendsto (fun t ↦ ‖x t - z‖ ^ 2) Filter.atTop (nhds l) := by
  let D : ℝ → ℝ := fun t ↦ ‖x t - z‖ ^ 2
  let g : ℝ → ℝ := fun t ↦ ‖k t‖
  have hg : MeasureTheory.IntegrableOn g (Set.Ioi 0) := hk.norm
  have g_nonneg (t : ℝ) : 0 ≤ g t := norm_nonneg _
  let K := ∫ t in Set.Ioi 0, g t
  have hK : 0 ≤ K := MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    (fun t _ ↦ g_nonneg t)
  have hDac := subgradient_flow_distance_ac hstrong z
  have hgbd (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      ∫ u in s..t, g u ≤ K := by
    rw [intervalIntegral.integral_of_le hst]
    apply MeasureTheory.setIntegral_mono_set hg (Filter.Eventually.of_forall g_nonneg)
    exact Filter.Eventually.of_forall fun u hu ↦ hs.trans hu.1
  have hineq := subgradient_flow_distance_deriv hproper hstrong hz
  have hstep (s t M : ℝ) (hs : 0 < s) (hst : s ≤ t) (hM : 0 ≤ M)
      (hbound : ∀ u ∈ Set.Icc s t, ‖x u - z‖ ≤ M) :
      D t - D s ≤ (2 * M) * ∫ u in s..t, g u := by
    have hac := hDac s t hs hst
    have hgI : IntervalIntegrable g MeasureTheory.volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
      exact hg.mono_set (fun u hu ↦ hs.trans_le hu.1)
    have hae : deriv D ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc s t)] fun u ↦ (2 * M) * g u := by
      change ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Icc s t), deriv D u ≤ (2 * M) * g u
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mp hineq] with u hu hut
      have hinner := norm_inner_le_norm (𝕜 := ℝ) (k u) (x u - z)
      rw [Real.norm_eq_abs] at hinner
      have hlin := (le_abs_self _).trans (hinner.trans
        (mul_le_mul_of_nonneg_left (hbound u hut) (norm_nonneg (k u))))
      change deriv D u ≤ (2 * M) * g u
      have hd := hu (hs.trans_le hut.1)
      change deriv D u ≤ _ at hd
      dsimp [g]
      linarith
    have hint := intervalIntegral.integral_mono_ae_restrict hst
      hac.intervalIntegrable_deriv (hgI.const_mul (2 * M)) hae
    rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hint
    exact hint
  let R := ‖x 1 - z‖ + 2 * K
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hbound (t : ℝ) (ht : 1 ≤ t) : ‖x t - z‖ ≤ R := by
    have hnorm : ContinuousOn (fun u ↦ ‖x u - z‖) (Set.Icc 1 t) :=
      ((hstrong.continuousOn.mono (fun _ hu ↦ zero_le_one.trans hu.1)).sub
        continuousOn_const).norm
    obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, le_rfl, ht⟩ hnorm
    let M := ‖x u - z‖
    have hM : 0 ≤ M := norm_nonneg _
    have hstep' := hstep 1 u M zero_lt_one hu.1 hM
      (fun w hw ↦ hmax ⟨hw.1, hw.2.trans hu.2⟩)
    have hb := mul_le_mul_of_nonneg_left (hgbd 1 u zero_lt_one hu.1)
      (show 0 ≤ 2 * M by positivity)
    change M ^ 2 - ‖x 1 - z‖ ^ 2 ≤ _ at hstep'
    have hMR : M ≤ R := by
      by_contra! hlt
      have hh : 0 < M * (M - R) :=
        mul_pos (hR.trans_lt hlt) (sub_pos.mpr hlt)
      have hbase : ‖x 1 - z‖ ≤ M := hmax ⟨le_rfl, ht⟩
      have hbprod := mul_le_mul_of_nonneg_left hbase (norm_nonneg (x 1 - z))
      dsimp [R] at hh
      nlinarith
    exact (hmax ⟨ht, le_rfl⟩).trans hMR
  let P : ℝ → ℝ := fun t ↦ ∫ u in 1..t, g u
  let Q : ℝ → ℝ := fun t ↦ D t - (2 * R) * P t
  have hQanti : AntitoneOn Q (Set.Ici 1) := by
    intro s hs t ht hst
    have hig (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
        IntervalIntegrable g MeasureTheory.volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hg.mono_set (fun u hu ↦ zero_lt_one.trans_le (ha.trans hu.1))
    have hPadd : P s + (∫ u in s..t, g u) = P t :=
      intervalIntegral.integral_add_adjacent_intervals (hig 1 s le_rfl hs) (hig s t hs hst)
    have hs' : 0 < s := zero_lt_one.trans_le hs
    have hineq' := hstep s t R hs' hst hR (fun u hu ↦ hbound u (hs.trans hu.1))
    have hPeq : (∫ u in s..t, g u) = P t - P s := by linarith
    rw [hPeq, mul_sub] at hineq'
    change D t - (2 * R) * P t ≤ D s - (2 * R) * P s
    linarith
  let Q₁ : ℝ → ℝ := fun t ↦ Q (max 1 t)
  have hQ₁anti : Antitone Q₁ := fun s t hst ↦
    hQanti (Set.mem_Ici.mpr (le_max_left 1 s)) (Set.mem_Ici.mpr (le_max_left 1 t))
      (max_le_max le_rfl hst)
  have hQbdd : BddBelow (Set.range Q₁) := by
    refine ⟨-(2 * R) * K, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hb := mul_le_mul_of_nonneg_left (hgbd 1 (max 1 t) zero_lt_one (le_max_left _ _))
      (show 0 ≤ 2 * R by positivity)
    dsimp [Q₁, Q, D, P]
    linarith [sq_nonneg ‖x (max 1 t) - z‖]
  have hQlim : Filter.Tendsto Q Filter.atTop (nhds (⨅ t, Q₁ t)) :=
    (tendsto_atTop_ciInf hQ₁anti hQbdd).congr' <|
      (Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by simp [Q₁, max_eq_right ht]
  have hPlim : Filter.Tendsto P Filter.atTop (nhds (∫ u in Set.Ioi 1, g u)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
      (hg.mono_set (fun _ hu ↦ Set.mem_Ioi.mpr (zero_lt_one.trans (Set.mem_Ioi.mp hu))))
      Filter.tendsto_id
  refine ⟨R, (⨅ t, Q₁ t) + 2 * R * (∫ u in Set.Ioi 1, g u), hbound, ?_⟩
  have hsum := hQlim.add (hPlim.const_mul (2 * R))
  apply hsum.congr'
  apply Filter.Eventually.of_forall
  intro t
  dsimp [Q, D]
  ring

open MeasureTheory
open scoped Pointwise

private theorem subgradient_flow_integrated_distance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {x k : ℝ → H} (hstrong : StrongGlobalExtendedSubgradientFlow f x k)
    (hk : IntegrableOn k (Set.Ioi 0)) (y : H) (s t A B : ℝ) (hs : 0 < s) (hst : s ≤ t)
    (h : ∀ᵐ u ∂volume.restrict (Set.Icc s t),
      deriv (fun r ↦ ‖x r - y‖ ^ 2) u ≤ A * ‖k u‖ + B) :
    ‖x t - y‖ ^ 2 - ‖x s - y‖ ^ 2 ≤
      A * (∫ u in s..t, ‖k u‖) + B * (t - s) := by
  have hac := subgradient_flow_distance_ac hstrong y s t hs hst
  have hgI : IntervalIntegrable (fun u ↦ ‖k u‖) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
    exact IntegrableOn.mono_set hk.norm (fun u hu ↦ Set.mem_Ioi.mpr (hs.trans_le hu.1))
  have hin := intervalIntegral.integral_mono_ae_restrict hst hac.intervalIntegrable_deriv
    ((hgI.const_mul A).add intervalIntegrable_const) h
  rw [hac.integral_deriv_eq_sub,
    intervalIntegral.integral_add (hgI.const_mul A) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hin
  simpa [mul_comm] using hin

private theorem subgradient_flow_support
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hproper : ERealFunction.IsProper f) (x y w : H)
    (hw : w ∈ subdifferential f x) (hy : f y ≠ ⊤) :
    f x ≠ ⊤ ∧ (f x).toReal - (f y).toReal ≤ inner ℝ w (x - y) := by
  change ∀ u : H, (inner ℝ (u - x) w : EReal) + f x ≤ f u at hw
  have h := hw y
  have hx : f x ≠ ⊤ := by
    intro ht
    rw [ht, EReal.add_top_of_ne_bot (by simp)] at h
    exact hy (top_le_iff.mp h)
  refine ⟨hx, ?_⟩
  rw [← EReal.coe_toReal hx (hproper.1 x), ← EReal.coe_toReal hy (hproper.1 y),
    ← EReal.coe_add, EReal.coe_le_coe_iff, ← neg_sub x y, inner_neg_left] at h
  have hsym : inner ℝ w (x - y) = inner ℝ (x - y) w := real_inner_comm _ _
  linarith only [h, hsym]

private theorem subgradient_flow_energy_distance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hproper : ERealFunction.IsProper f) {x k : ℝ → H}
    (hstrong : StrongGlobalExtendedSubgradientFlow f x k) (y : H) (hy : f y ≠ ⊤) :
    ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      f (x u) ≠ ⊤ ∧ deriv (fun r ↦ ‖x r - y‖ ^ 2) u ≤
        2 * (‖k u‖ * ‖x u - y‖ + (f y).toReal - (f (x u)).toReal) := by
  filter_upwards [hstrong.subgradient_flow] with u hu
  obtain ⟨v, w, hv, hw, heq⟩ := hu
  obtain ⟨hf, hineq⟩ := subgradient_flow_support hproper (x u) y w hw hy
  have hc := norm_inner_le_norm (𝕜 := ℝ) (k u) (x u - y)
  rw [Real.norm_eq_abs] at hc
  have hc' := (le_abs_self _).trans hc
  refine ⟨hf, ?_⟩
  rw [((hv.sub_const y).norm_sq).deriv, ← heq, inner_add_left, real_inner_comm (x u - y) v] at *
  linarith

/-- An integrably perturbed convex subgradient flow converges weakly to a minimizer. -/
theorem perturbed_subgradient_flow_converges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f : H → EReal) (x k : ℝ → H) (hconvex : Convex ℝ (ERealFunction.epigraph f))
    (hlsc : LowerSemicontinuous f) (hproper : ERealFunction.IsProper f)
    (hmin : ∃ z, ∀ y, f z ≤ f y)
    (hk : MeasureTheory.IntegrableOn k (Set.Ioi 0))
    (hstrong : StrongGlobalExtendedSubgradientFlow f x k) : ∃ z, (∀ y, f z ≤ f y) ∧
      ∀ q, Filter.Tendsto (fun t ↦ inner ℝ (x t) q) Filter.atTop (nhds (inner ℝ z q)) := by
  obtain ⟨z, hz⟩ := hmin
  obtain ⟨R, l, hbound, hdist⟩ := subgradient_flow_minimizer_distance_tendsto hproper hk hstrong hz
  have hzf : f z ≠ ⊤ := by
    obtain ⟨y, hy⟩ := hproper.2
    exact ne_top_of_lt ((hz y).trans_lt (show f y < ⊤ from hy))
  have hR : 0 ≤ R := (norm_nonneg _).trans (hbound 1 le_rfl)
  let P : ℝ → ℝ := fun t ↦ ∫ u in 1..t, ‖k u‖
  have hPlim : Filter.Tendsto P Filter.atTop (nhds (∫ u in Set.Ioi 1, ‖k u‖)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1
      (IntegrableOn.mono_set hk.norm (fun _ hu ↦ Set.mem_Ioi.mpr (zero_lt_one.trans (Set.mem_Ioi.mp hu))))
      Filter.tendsto_id
  have hPdiff (s t : ℝ) (hs : 1 ≤ s) (hst : s ≤ t) :
      ∫ u in s..t, ‖k u‖ = P t - P s := by
    have hI (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
        IntervalIntegrable (fun u ↦ ‖k u‖) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact IntegrableOn.mono_set hk.norm
        (fun u hu ↦ Set.mem_Ioi.mpr (zero_lt_one.trans_le (ha.trans hu.1)))
    have h := intervalIntegral.integral_add_adjacent_intervals (hI 1 s le_rfl hs) (hI s t hs hst)
    change P s + (∫ u in s..t, ‖k u‖) = P t at h
    linarith
  have hlim_near (g : ℝ → ℝ) (v : ℝ) (hg : Filter.Tendsto g Filter.atTop (nhds v))
      (ε : ℝ) (hε : 0 < ε) :
      ∃ T ≥ 1, ∀ s ≥ T, ∀ t ≥ T, |g t - g s| < ε := by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (by positivity)
    refine ⟨max 1 T, le_max_left _ _, ?_⟩
    intro s hs t ht
    have h1 := hT t ((le_max_right _ _).trans ht)
    have h2 := hT s ((le_max_right _ _).trans hs)
    rw [Real.dist_eq] at h1 h2
    calc
      |g t - g s| = |(g t - v) + -(g s - v)| := by congr 1; ring
      _ ≤ |g t - v| + |-(g s - v)| := abs_add_le _ _
      _ < ε := by rw [abs_neg]; linarith
  have hnear (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in Filter.atTop,
      ∃ y : H, f y ≤ ((f z).toReal + ε : ℝ) ∧ ‖x t - y‖ ≤ Real.sqrt (3 * ε) := by
    obtain ⟨T₁, hT₁, hDsmall⟩ := hlim_near _ l hdist ε hε
    obtain ⟨T₂, hT₂, hPsmall⟩ := hlim_near P _ hPlim (ε / (4 * (R + 1))) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop (max T₁ T₂ + 1)] with t ht
    let s := t - 1
    have hs₁ : T₁ ≤ s := by dsimp [s]; linarith [le_max_left T₁ T₂]
    have hs₂ : T₂ ≤ s := by dsimp [s]; linarith [le_max_right T₁ T₂]
    have hs : 1 ≤ s := hT₁.trans hs₁
    have hst : s ≤ t := by dsimp [s]; linarith
    have ht₁ : T₁ ≤ t := hs₁.trans hst
    have ht₂ : T₂ ≤ t := hs₂.trans hst
    have hsmall (r : ℝ) (hr : s ≤ r) (hrt : r ≤ t) :
        4 * R * (∫ u in r..t, ‖k u‖) < ε := by
      rw [hPdiff r t (hs.trans hr) hrt]
      have h := (le_abs_self _).trans_lt (hPsmall r (hs₂.trans hr) t ht₂)
      have hmul := (lt_div_iff₀ (show 0 < 4 * (R + 1) by positivity)).mp h
      have hnonneg : 0 ≤ P t - P r := by
        rw [← hPdiff r t (hs.trans hr) hrt]
        exact intervalIntegral.integral_nonneg hrt (fun _ _ ↦ norm_nonneg _)
      linarith only [hmul, hnonneg]
    have hex : ∃ r ∈ Set.Icc s t, f (x r) ≤ ((f z).toReal + ε : ℝ) := by
      by_contra! hn
      have henergy := subgradient_flow_energy_distance hproper hstrong z hzf
      have hae : ∀ᵐ u ∂volume.restrict (Set.Icc s t),
          deriv (fun r ↦ ‖x r - z‖ ^ 2) u ≤ (2 * R) * ‖k u‖ + (-2 * ε) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp henergy] with u hu huI
        obtain ⟨huf, hud⟩ := hu (Set.mem_Ioi.mpr (zero_lt_one.trans_le (hs.trans huI.1)))
        have hc := hn u huI
        rw [← EReal.coe_toReal huf (hproper.1 (x u)), EReal.coe_lt_coe_iff] at hc
        have hb := mul_le_mul_of_nonneg_left (hbound u (hs.trans huI.1)) (norm_nonneg (k u))
        linarith
      have hh := subgradient_flow_integrated_distance hstrong hk z s t (2 * R) (-2 * ε)
        (zero_lt_one.trans_le hs) hst hae
      have htime : t - s = 1 := by dsimp [s]; ring
      rw [htime, mul_one] at hh
      have hd := (abs_lt.mp (hDsmall s hs₁ t ht₁)).1
      linarith [hsmall s le_rfl hst]
    obtain ⟨r, hr, hfr⟩ := hex
    refine ⟨x r, hfr, ?_⟩
    have hrfinite : f (x r) ≠ ⊤ :=
      ((hfr.trans_lt (EReal.coe_lt_top _))).ne
    have hrε : (f (x r)).toReal ≤ (f z).toReal + ε := by
      rwa [← EReal.coe_toReal hrfinite (hproper.1 (x r)), EReal.coe_le_coe_iff] at hfr
    have henergy := subgradient_flow_energy_distance hproper hstrong (x r) hrfinite
    have hae : ∀ᵐ u ∂volume.restrict (Set.Icc r t),
        deriv (fun w ↦ ‖x w - x r‖ ^ 2) u ≤ (4 * R) * ‖k u‖ + 2 * ε := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp henergy] with u hu huI
      have hu₁ : 1 ≤ u := hs.trans (hr.1.trans huI.1)
      obtain ⟨huf, hud⟩ := hu (Set.mem_Ioi.mpr (zero_lt_one.trans_le hu₁))
      have hfu := hz (x u)
      rw [← EReal.coe_toReal hzf (hproper.1 z), ← EReal.coe_toReal huf (hproper.1 (x u)),
        EReal.coe_le_coe_iff] at hfu
      have hdist' : ‖x u - x r‖ ≤ 2 * R := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (x u) z (x r)
        rw [norm_sub_rev z (x r)] at htri
        linarith [hbound u hu₁, hbound r (hs.trans hr.1)]
      have hb := mul_le_mul_of_nonneg_left hdist' (norm_nonneg (k u))
      linarith
    have hh := subgradient_flow_integrated_distance hstrong hk (x r) r t (4 * R) (2 * ε)
      (zero_lt_one.trans_le (hs.trans hr.1)) hr.2 hae
    rw [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hh
    have h₁ : t - r ≤ 1 := by dsimp [s] at hr; linarith [hr.1]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * ε by positivity)
    have hsq : ‖x t - x r‖ ^ 2 ≤ 3 * ε := by linarith [hsmall r hr.1 hr.2]
    have hsq' := Real.sq_sqrt (show 0 ≤ 3 * ε by positivity)
    by_contra! hn
    have hlt := sq_lt_sq' (by linarith [norm_nonneg (x t - x r), Real.sqrt_nonneg (3 * ε)]) hn
    linarith
  have hcluster_min (τ : ℕ → ℝ) (hτ : Filter.Tendsto τ Filter.atTop Filter.atTop)
      (w : H) (hw : Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ n))) Filter.atTop
        (nhds (toWeakSpace ℝ H w))) : ∀ y, f w ≤ f y := by
    have hw_z : f w ≤ f z := by
      by_contra! hzw
      obtain ⟨u, hu1, hu2⟩ := EReal.lt_iff_exists_real_btwn.mp hzw
      rw [← EReal.coe_toReal hzf (hproper.1 z), EReal.coe_lt_coe_iff] at hu1
      let C : Set H := {y | f y ≤ (u : EReal)}
      have hzC : z ∈ C := by
        change f z ≤ (u : EReal)
        rw [← EReal.coe_toReal hzf (hproper.1 z), EReal.coe_le_coe_iff]
        exact hu1.le
      have hClosed : IsClosed C := hlsc.isClosed_preimage u
      have hConvex : Convex ℝ C := by
        intro y hy y' hy' a b ha hb hab
        have hyE : (y, u) ∈ ERealFunction.epigraph f := hy
        have hy'E : (y', u) ∈ ERealFunction.epigraph f := hy'
        have h := hconvex hyE hy'E ha hb hab
        change f (a • y + b • y') ≤ ((a * u + b * u : ℝ) : EReal) at h
        rw [← add_mul, hab, one_mul] at h
        exact h
      have hinf (δ : ℝ) (hδ : 0 < δ) : Metric.infDist w C ≤ δ := by
        let A : Set H := C + Metric.closedBall 0 δ
        have hA : Convex ℝ A := hConvex.add (convex_closedBall _ _)
        have hweakClosed := (isClosed_iff_weak_image_isClosed_of_convex hA.closure).mp
          (isClosed_closure : IsClosed (closure A))
        let ε := min (u - (f z).toReal) (δ ^ 2 / 3)
        have hε : 0 < ε := lt_min (sub_pos.mpr hu1) (by positivity)
        have hεu : (f z).toReal + ε ≤ u := by
          have h := min_le_left (u - (f z).toReal) (δ ^ 2 / 3)
          linarith
        have hεδ : Real.sqrt (3 * ε) ≤ δ := by
          rw [← Real.sqrt_sq hδ.le]
          apply Real.sqrt_le_sqrt
          have h := min_le_right (u - (f z).toReal) (δ ^ 2 / 3)
          linarith
        have htA : ∀ᶠ t in Filter.atTop, x t ∈ A := (hnear ε hε).mono fun t ht ↦ by
          obtain ⟨y, hy, hd⟩ := ht
          have hyC : y ∈ C :=
            hy.trans (EReal.coe_le_coe_iff.mpr hεu)
          refine Set.mem_add.mpr ⟨y, hyC, x t - y, ?_, by abel⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hd.trans hεδ
        have hwA : w ∈ closure A := by
          have hw' := hweakClosed.mem_of_tendsto hw
            ((hτ.eventually htA).mono fun n hn ↦ ⟨x (τ n), subset_closure hn, rfl⟩)
          obtain ⟨w', hw', he⟩ := hw'
          exact (toWeakSpace ℝ H).injective he ▸ hw'
        have hc : IsClosed {x | Metric.infDist x C ≤ δ} :=
          isClosed_le (Metric.continuous_infDist_pt C) continuous_const
        apply closure_minimal _ hc hwA
        intro y hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hy
        have hd := Metric.infDist_le_dist_of_mem (x := a + b) ha
        rw [dist_eq_norm, add_sub_cancel_left] at hd
        exact hd.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hb)
      have hzero : Metric.infDist w C = 0 := by
        by_contra hn
        have hp := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hn)
        have h := hinf _ (half_pos hp)
        linarith
      have hwC := hClosed.closure_eq ▸ (Metric.mem_closure_iff_infDist_zero ⟨z, hzC⟩).mpr hzero
      exact (not_le_of_gt hu2) hwC
    exact fun y ↦ hw_z.trans (hz y)
  have hsub (τ : ℕ → ℝ) (hτ : ∀ n, 1 ≤ τ n) :
      ∃ w : H, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ (σ n)))) Filter.atTop
          (nhds (toWeakSpace ℝ H w)) := by
    obtain ⟨w, -, σ, hσ, hw⟩ :=
      exists_subsequence_tendsto_weakly_mem_of_bounded_isClosed_convex
        (Metric.isBounded_closedBall (x := z) (r := R)) Metric.isClosed_closedBall
        (convex_closedBall z R) (fun n ↦ x (τ n)) (fun n ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact hbound _ (hτ n))
    exact ⟨w, σ, hσ, hw⟩
  let τ₀ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hτ₀ : Filter.Tendsto τ₀ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ by dsimp [τ₀]; linarith) tendsto_natCast_atTop_atTop
  have hτ₀one (n : ℕ) : 1 ≤ τ₀ n := by
    dsimp [τ₀]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨w₀, σ₀, hσ₀, hw₀⟩ := hsub τ₀ hτ₀one
  have hw₀min := hcluster_min (τ₀ ∘ σ₀) (hτ₀.comp hσ₀.tendsto_atTop) w₀ hw₀
  have hunique (τ : ℕ → ℝ) (hτ : Filter.Tendsto τ Filter.atTop Filter.atTop)
      (w : H) (hw : Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ n))) Filter.atTop
        (nhds (toWeakSpace ℝ H w))) : w = w₀ := by
    have hwmin := hcluster_min τ hτ w hw
    obtain ⟨_, l₁, _, h₁⟩ := subgradient_flow_minimizer_distance_tendsto hproper hk hstrong hwmin
    obtain ⟨_, l₂, _, h₂⟩ := subgradient_flow_minimizer_distance_tendsto hproper hk hstrong hw₀min
    let q := w - w₀
    have hproj : Filter.Tendsto (fun t ↦ inner ℝ (x t) q) Filter.atTop
        (nhds ((‖w‖ ^ 2 - ‖w₀‖ ^ 2 - (l₁ - l₂)) / 2)) := by
      have hlim := (tendsto_const_nhds (x := ‖w‖ ^ 2 - ‖w₀‖ ^ 2)).sub (h₁.sub h₂)
      apply (hlim.div_const 2).congr'
      apply Filter.Eventually.of_forall
      intro t
      dsimp [q]
      rw [inner_sub_right, norm_sub_sq_real, norm_sub_sq_real]
      ring
    have hl : inner ℝ w q = inner ℝ w₀ q := by
      have h₁ := (weakSpace_continuous_inner_right q).continuousAt.tendsto.comp hw
      have h₂ := (weakSpace_continuous_inner_right q).continuousAt.tendsto.comp hw₀
      exact (tendsto_nhds_unique h₁ (hproj.comp hτ)).trans
        (tendsto_nhds_unique (hproj.comp (hτ₀.comp hσ₀.tendsto_atTop)) h₂)
    have hzero : inner ℝ q q = 0 := by dsimp [q] at *; rw [inner_sub_left, hl, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  refine ⟨w₀, hw₀min, ?_⟩
  intro q
  rw [Metric.tendsto_atTop]
  by_contra! hn
  obtain ⟨ε, hε, hbad⟩ := hn
  choose τ hτ hbad' using fun n : ℕ ↦ hbad (τ₀ n)
  have hτlim := Filter.tendsto_atTop_mono hτ hτ₀
  obtain ⟨w, σ, hσ, hw⟩ := hsub τ (fun n ↦ (hτ₀one n).trans (hτ n))
  have hwEq := hunique (τ ∘ σ) (hτlim.comp hσ.tendsto_atTop) w hw
  have hwq : Filter.Tendsto (fun n ↦ inner ℝ (x (τ (σ n))) q) Filter.atTop
      (nhds (inner ℝ w₀ q)) := by
    rw [← hwEq]
    exact (weakSpace_continuous_inner_right q).continuousAt.tendsto.comp hw
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hwq) ε hε).exists
  exact (not_lt_of_ge (hbad' (σ n))) hn
