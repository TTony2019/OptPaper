import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.cor_3

namespace Guler1991

private noncomputable def sqrtCounterexample : ℝ → EReal :=
  fun x => if 0 ≤ x then (-Real.sqrt x : ℝ) else ⊤

private theorem sqrtCounterexample_proper : ERealFunction.IsProper sqrtCounterexample := by
  rw [ERealFunction.isProper_iff]
  constructor
  · intro x
    by_cases hx : 0 ≤ x <;> simp [sqrtCounterexample, hx]
  · refine ⟨0, ?_⟩
    simp [ERealFunction.mem_dom_iff, sqrtCounterexample]

private theorem sqrt_tangent_upper {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) :
    Real.sqrt z ≤ Real.sqrt x + (z - x) / (2 * Real.sqrt x) := by
  have hu : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsquare : 0 ≤ (Real.sqrt z - Real.sqrt x) ^ 2 := sq_nonneg _
  have hx_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have hz_sq : (Real.sqrt z) ^ 2 = z := Real.sq_sqrt hz
  have hmul : 2 * Real.sqrt x * Real.sqrt z ≤ x + z := by
    nlinarith
  have hdiv : Real.sqrt z ≤ (x + z) / (2 * Real.sqrt x) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt x)).2
    nlinarith
  calc
    Real.sqrt z ≤ (x + z) / (2 * Real.sqrt x) := hdiv
    _ = Real.sqrt x + (z - x) / (2 * Real.sqrt x) := by
      field_simp
      nlinarith

private theorem sqrtCounterexample_convex : ConvexFunction ℝ sqrtCounterexample := by
  intro x y a b ha hb hab
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · have hxy : 0 ≤ a • x + b • y := by
        dsimp [HSMul.hSMul, SMul.smul]
        positivity
      have hs := Real.strictConcaveOn_sqrt.concaveOn.2 hx hy ha hb hab
      have hreal : -Real.sqrt (a • x + b • y) ≤
          a * (-Real.sqrt x) + b * (-Real.sqrt y) := by
        dsimp [HSMul.hSMul, SMul.smul] at hs ⊢
        linarith
      rw [sqrtCounterexample, if_pos hxy]
      simp only [sqrtCounterexample, if_pos hx, if_pos hy]
      norm_cast
    · by_cases hb0 : b = 0
      · subst b
        have ha1 : a = 1 := by linarith
        subst a
        simp [sqrtCounterexample, hx, hy]
      · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have htop : (b : EReal) * ⊤ = ⊤ := by
          rw [mul_comm]
          exact EReal.top_mul_of_pos (EReal.coe_pos.2 hbpos)
        simp only [sqrtCounterexample, if_pos hx, if_neg hy]
        rw [htop]
        exact le_top
  · by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      subst b
      simp [sqrtCounterexample, hx]
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have htop : (a : EReal) * ⊤ = ⊤ := by
        rw [mul_comm]
        exact EReal.top_mul_of_pos (EReal.coe_pos.2 hapos)
      simp only [sqrtCounterexample, if_neg hx]
      rw [htop]
      by_cases hy : 0 ≤ y
      · rw [if_pos hy, ← EReal.coe_mul, EReal.top_add_coe]
        exact le_top
      · rw [if_neg hy]
        by_cases hb0 : b = 0
        · subst b
          simp
        · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          have hbt : (b : EReal) * ⊤ = ⊤ := by
            rw [mul_comm]
            exact EReal.top_mul_of_pos (EReal.coe_pos.2 hbpos)
          rw [hbt, EReal.top_add_top]
          exact le_top

private theorem sqrtCounterexample_sInf_eq_bot : sInf (Set.range sqrtCounterexample) = (⊥ : EReal) := by
  apply (eq_bot_iff).2
  generalize hq : sInf (Set.range sqrtCounterexample) = q
  induction q using EReal.rec with
  | bot => exact le_rfl
  | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_gt (-r)
      have hmem : sqrtCounterexample ((n : ℝ) ^ 2) ∈ Set.range sqrtCounterexample := ⟨_, rfl⟩
      have hle := sInf_le hmem
      have hval : sqrtCounterexample ((n : ℝ) ^ 2) = (-(n : ℝ) : ℝ) := by
        simp [sqrtCounterexample, sq_nonneg, Real.sqrt_sq_eq_abs, abs_of_nonneg]
      rw [hval] at hle
      rw [hq] at hle
      have hreal : r ≤ -(n : ℝ) := EReal.coe_le_coe_iff.1 hle
      exact False.elim ((not_le_of_gt (by nlinarith : -(n : ℝ) < r)) hreal)
  | top =>
      have hmem : sqrtCounterexample 0 ∈ Set.range sqrtCounterexample := ⟨0, rfl⟩
      have hle := sInf_le hmem
      have hzero : sqrtCounterexample 0 = (0 : EReal) := by simp [sqrtCounterexample]
      rw [hzero] at hle
      rw [hq] at hle
      exact False.elim (EReal.top_ne_coe 0 (by simpa using hle))

private theorem sqrtCounterexample_data : ∃ (f : ℝ → EReal)
    (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f),
    (∀ x, f x = if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤) ∧ sInf (Set.range f) = ⊥ ∧
      (∀ x, 0 < x → -(2 * Real.sqrt x)⁻¹ ∈ subdifferential f hproper hconvex x) ∧
      Filter.Tendsto (fun x : ℝ ↦ -(2 * Real.sqrt x)⁻¹) Filter.atTop (nhds 0) := by
  have hproper := sqrtCounterexample_proper
  have hconvex := sqrtCounterexample_convex
  refine ⟨sqrtCounterexample, hproper, hconvex, ?_, sqrtCounterexample_sInf_eq_bot, ?_, ?_⟩
  · intro x
    rfl
  · intro x hx
    change ∀ z, sqrtCounterexample z ≥ sqrtCounterexample x +
      (inner ℝ (-(2 * Real.sqrt x)⁻¹) (z - x) : ℝ)
    intro z
    by_cases hz : 0 ≤ z
    · have ht := sqrt_tangent_upper hx hz
      have hreal : -Real.sqrt x - (2 * Real.sqrt x)⁻¹ * (z - x) ≤ -Real.sqrt z := by
        have hs : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hx)
        apply (neg_le_neg_iff).mp
        convert ht using 1
        field_simp [hs]
        ring
      have hinter : inner ℝ (-(2 * Real.sqrt x)⁻¹) (z - x) =
          (-(2 * Real.sqrt x)⁻¹) * (z - x) := by
        change (z - x) * (-(2 * Real.sqrt x)⁻¹) =
          (-(2 * Real.sqrt x)⁻¹) * (z - x)
        ring
      rw [hinter]
      rw [sqrtCounterexample, if_pos hz]
      simp only [sqrtCounterexample, if_pos hx.le]
      norm_cast
      nlinarith [hreal]
    · simp [sqrtCounterexample, hz]
  · have hinv := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have hmul := hinv.const_mul (-(1 / 2 : ℝ))
    simpa [mul_inv, mul_comm] using hmul

open Filter

private theorem subdifferential_eq_singleton_of_local_derivative
    {f : ℝ → EReal} {hp : ERealFunction.IsProper f} {hc : ConvexFunction ℝ f}
    {g : ℝ → ℝ} {x d : ℝ} (heq : ∀ᶠ z in nhds x, f z = (g z : EReal))
    (hd : HasDerivAt g d x) (hm : d ∈ subdifferential f hp hc x) :
    subdifferential f hp hc x = {d} := by
  ext v
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hv => ?_, fun h => h.symm ▸ hm⟩
  have hmin : IsLocalMin (fun z => g z - v * z) x := by
    filter_upwards [heq] with z hz
    have hs := hv z
    change f x + (inner ℝ v (z - x) : EReal) ≤ f z at hs
    rw [mem_of_mem_nhds heq, hz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hs
    change g x + (z - x) * v ≤ g z at hs
    linarith
  have hdv := hmin.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id x).const_mul v))
  linarith

private noncomputable def logCounterexampleReal (x : ℝ) : ℝ :=
  if x ≤ 1 then 1 - x else -Real.log x

private theorem logCounterexample_support (x z : ℝ) :
    logCounterexampleReal x + (if x ≤ 1 then -1 else -x⁻¹) * (z - x) ≤
      logCounterexampleReal z := by
  by_cases hx : x ≤ 1
  · simp only [logCounterexampleReal, if_pos hx]
    by_cases hz : z ≤ 1
    · simp [hz]
    · simp only [if_neg hz]
      linarith [Real.log_le_sub_one_of_pos (show 0 < z by linarith [lt_of_not_ge hz])]
  · have hx' : 1 < x := lt_of_not_ge hx
    have hxp : 0 < x := by linarith
    have htan (u : ℝ) (hu : 0 < u) :
        -Real.log x + -x⁻¹ * (u - x) ≤ -Real.log u := by
      have h := Real.log_le_sub_one_of_pos (div_pos hu hxp)
      rw [Real.log_div hu.ne' hxp.ne', div_eq_mul_inv] at h
      have hi : x * x⁻¹ = 1 := mul_inv_cancel₀ hxp.ne'
      linarith
    simp only [logCounterexampleReal, if_neg hx]
    by_cases hz : z ≤ 1
    · simp only [if_pos hz]
      have h := htan 1 (by norm_num)
      rw [Real.log_one, neg_zero] at h
      have hi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx'.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hz)]
    · simp only [if_neg hz]
      exact htan z (by linarith [lt_of_not_ge hz])

private theorem logCounterexample_convex :
    ConvexFunction ℝ (fun x => (logCounterexampleReal x : EReal)) := by
  intro x z a b ha hb hab
  let u : ℝ := a * x + b * z
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  change logCounterexampleReal u ≤ a * logCounterexampleReal x + b * logCounterexampleReal z
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (logCounterexample_support u x) ha)
    (mul_le_mul_of_nonneg_left (logCounterexample_support u z) hb)
  have he : a * (x - u) + b * (z - u) = 0 := by
    calc
      _ = u - (a + b) * u := by dsimp [u]; ring
      _ = 0 := by rw [hab, one_mul, sub_self]
  let d : ℝ := if u ≤ 1 then -1 else -u⁻¹
  change a * (logCounterexampleReal u + d * (x - u)) +
    b * (logCounterexampleReal u + d * (z - u)) ≤ _ at h
  calc
    logCounterexampleReal u =
        a * (logCounterexampleReal u + d * (x - u)) +
          b * (logCounterexampleReal u + d * (z - u)) := by
      linear_combination -logCounterexampleReal u * hab - d * he
    _ ≤ _ := h

private def CounterexampleLimits (f : ℝ → EReal) (hp : ERealFunction.IsProper f)
    (hc : ConvexFunction ℝ f) (a : ℝ) (d : ℝ → ℝ) : Prop :=
  Tendsto f atTop (nhds ⊥) ∧ sInf (Set.range f) = ⊥ ∧
    (∀ x, a < x → subdifferential f hp hc x = {d x}) ∧
    Tendsto d atTop (nhds 0) ∧
    0 ∈ closure (⋃ x, subdifferential f hp hc x)

private theorem counterexampleLimits_of_limits {f : ℝ → EReal}
    {hp : ERealFunction.IsProper f} {hc : ConvexFunction ℝ f} {a : ℝ} {d : ℝ → ℝ}
    (hf : Tendsto f atTop (nhds ⊥))
    (hs : ∀ x, a < x → subdifferential f hp hc x = {d x})
    (hd : Tendsto d atTop (nhds 0)) : CounterexampleLimits f hp hc a d := by
  refine ⟨hf, eq_bot_iff.mpr ?_, hs, hd, ?_⟩
  · exact le_of_tendsto_of_tendsto' tendsto_const_nhds hf (fun x => sInf_le ⟨x, rfl⟩)
  · apply mem_closure_of_tendsto hd
    filter_upwards [eventually_gt_atTop a] with x hx
    exact Set.mem_iUnion.mpr ⟨x, by simp [hs x hx]⟩

theorem converse_of_subgradient_decay_is_false_remark :
    (∃ (f : ℝ → EReal) (hp : ERealFunction.IsProper f) (hc : ConvexFunction ℝ f),
      LowerSemicontinuous f ∧
      (∀ x, f x = if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤) ∧
      CounterexampleLimits f hp hc 0 (fun x => -(2 * Real.sqrt x)⁻¹)) ∧
    (∃ (f : ℝ → EReal) (hp : ERealFunction.IsProper f) (hc : ConvexFunction ℝ f),
      LowerSemicontinuous f ∧
      (∀ x, f x = if x ≤ 1 then ((1 - x : ℝ) : EReal) else ((-Real.log x : ℝ) : EReal)) ∧
      CounterexampleLimits f hp hc 1 (fun x => -x⁻¹)) := by
  constructor
  · obtain ⟨f, hp, hc, heq, _, hmem, hd⟩ := sqrtCounterexample_data
    have hfun : f = sqrtCounterexample := funext heq
    subst f
    refine ⟨_, hp, hc, ?_, heq, counterexampleLimits_of_limits ?_ ?_ hd⟩
    · rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro b
      by_cases hb : b = ⊤
      · subst b
        simp
      · have he : sqrtCounterexample ⁻¹' Set.Iic b =
            Set.Ici 0 ∩ (fun x => ((-Real.sqrt x : ℝ) : EReal)) ⁻¹' Set.Iic b := by
          ext x
          by_cases hx : 0 ≤ x <;> simp [sqrtCounterexample, hx, hb]
        rw [he]
        exact isClosed_Ici.inter
          (isClosed_Iic.preimage (continuous_coe_real_ereal.comp Real.continuous_sqrt.neg))
    · apply (EReal.tendsto_coe_atBot.comp (tendsto_neg_atTop_atBot.comp
        Real.tendsto_sqrt_atTop)).congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp [sqrtCounterexample, hx]
    · intro x hx
      refine subdifferential_eq_singleton_of_local_derivative (g := fun z => -Real.sqrt z)
        ?_ ?_ (hmem x hx)
      · filter_upwards [lt_mem_nhds hx] with z hz
        simp [sqrtCounterexample, le_of_lt hz]
      · simpa [one_div] using (Real.hasDerivAt_sqrt hx.ne').neg
  · let f : ℝ → EReal := fun x => logCounterexampleReal x
    have hp : ERealFunction.IsProper f := (ERealFunction.isProper_iff _).2
      ⟨fun _ => EReal.coe_ne_bot _, ⟨0, (ERealFunction.mem_dom_iff _ _).2 (EReal.coe_lt_top _)⟩⟩
    refine ⟨f, hp, logCounterexample_convex, ?_, ?_, counterexampleLimits_of_limits ?_ ?_ ?_⟩
    · apply Continuous.lowerSemicontinuous
      apply continuous_coe_real_ereal.comp
      apply continuous_iff_continuousAt.2
      intro x
      by_cases hx : x < 1
      · apply (continuousAt_const.sub continuousAt_id :
          ContinuousAt (fun z : ℝ => 1 - z) x).congr
        filter_upwards [gt_mem_nhds hx] with z hz
        simp [logCounterexampleReal, hz.le]
      · have hxpos : 0 < x := by linarith
        have hlog := (Real.continuousAt_log hxpos.ne').neg
        by_cases he : x = 1
        · subst x
          have hlin : Tendsto (fun z : ℝ => 1 - z) (nhds 1) (nhds 0) := by
            simpa only [ContinuousAt, sub_self] using (continuousAt_const.sub continuousAt_id :
              ContinuousAt (fun z : ℝ => 1 - z) 1)
          have hlog' : Tendsto (fun z : ℝ => -Real.log z) (nhds 1) (nhds 0) := by
            simpa only [ContinuousAt, Real.log_one, neg_zero] using hlog
          change Tendsto logCounterexampleReal (nhds 1) (nhds (logCounterexampleReal 1))
          rw [show logCounterexampleReal 1 = 0 by simp [logCounterexampleReal]]
          refine tendsto_def.2 fun s hs => ?_
          filter_upwards [hlin.eventually_mem hs, hlog'.eventually_mem hs] with z h₁ h₂
          change (if z ≤ 1 then 1 - z else -Real.log z) ∈ s
          split <;> assumption
        · apply hlog.congr
          filter_upwards [lt_mem_nhds (show 1 < x from lt_of_le_of_ne (le_of_not_gt hx)
            (Ne.symm he))] with z hz
          simp [logCounterexampleReal, not_le_of_gt hz]
    · intro x
      simp only [f, logCounterexampleReal]
      split <;> rfl
    · apply (EReal.tendsto_coe_atBot.comp (tendsto_neg_atTop_atBot.comp
        Real.tendsto_log_atTop)).congr'
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      simp [f, logCounterexampleReal, not_le_of_gt hx]
    · intro x hx
      have hxpos : 0 < x := by linarith
      refine subdifferential_eq_singleton_of_local_derivative (g := fun z => -Real.log z)
        ?_ (Real.hasDerivAt_log hxpos.ne').neg ?_
      · filter_upwards [lt_mem_nhds hx] with z hz
        simp [f, logCounterexampleReal, not_le_of_gt hz]
      · intro z
        change (logCounterexampleReal x : EReal) + (inner ℝ (-x⁻¹) (z - x) : EReal) ≤ _
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        change logCounterexampleReal x + (z - x) * (-x⁻¹) ≤ logCounterexampleReal z
        simpa [not_le_of_gt hx, mul_comm] using logCounterexample_support x z
    · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg

end Guler1991
