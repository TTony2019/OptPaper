import Mathlib.Tactic
import Foundation.Projection.BestApproximation
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.thm_5
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_def_1

open scoped InnerProductSpace

namespace AttouchSvaiter2011

open Filter Topology MeasureTheory ERealFunction
open scoped InnerProductSpace

/- The infimum in Remark 4.2 is taken over the effective domain: `EReal.toReal`
would otherwise turn values equal to `⊤` into the unrelated real number `0`. -/
private theorem zero_subgradient_toReal_eq_sInf_dom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (hf : ERealFunction.IsProper f) {y : H}
    (hy : y ∈ SetValuedOperator.zeros (subdifferential f)) :
    (f y).toReal = sInf ((fun z => (f z).toReal) '' ERealFunction.dom f) := by
  have hy0 : (0 : H) ∈ subdifferential f y := hy
  have hymin : ∀ z : H, (f y : EReal) ≤ (f z : EReal) := by
    simpa [mem_subdifferential_iff, inner_zero_left] using hy0
  have hydom : y ∈ ERealFunction.dom f := by
    by_contra hnot
    have hytop : f y = ⊤ := le_antisymm le_top (not_lt.mp (by simpa [mem_dom_iff] using hnot))
    rcases hf.2 with ⟨z, hzdom⟩
    have hz0 := hy0 z
    change (⟪z - y, 0⟫_ℝ : EReal) + (f y : EReal) ≤ (f z : EReal) at hz0
    rw [hytop] at hz0
    have hle : (⊤ : EReal) ≤ f z := by simpa [inner_zero_right] using hz0
    exact (ne_of_lt hzdom) (top_unique hle)
  have hytop : f y ≠ ⊤ := ne_of_lt hydom
  have hybot : f y ≠ ⊥ := hf.1 y
  have hbelow : ∀ r ∈ ((fun z => (f z).toReal) '' ERealFunction.dom f),
      (f y).toReal ≤ r := by
    rintro r ⟨z, hzdom, rfl⟩
    have hztop : f z ≠ ⊤ := ne_of_lt hzdom
    have hzbot : f z ≠ ⊥ := hf.1 z
    change (f y).toReal ≤ (f z).toReal
    exact EReal.toReal_le_toReal (hymin z) hybot hztop
  apply le_antisymm
  · exact le_csInf ⟨(f y).toReal, ⟨y, hydom, rfl⟩⟩ hbelow
  · apply csInf_le
    · exact ⟨(f y).toReal, hbelow⟩
    · exact ⟨y, hydom, rfl⟩

private theorem ac_real_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : ℝ → H} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun u => inner ℝ (f u) (g u)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  unfold AbsolutelyContinuousOnInterval at hf hg ⊢
  apply squeeze_zero' ?_ ?_ (by simpa using (hg.const_mul C).add (hf.const_mul D))
  · exact Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  · rw [Filter.eventually_inf_principal]
    filter_upwards with E hE
    simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_setOf_eq] at hE
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hleft := hE.left i hi
    have hright := hleft
    rw [Real.dist_eq]
    calc
      |inner ℝ (f (E.2 i).1) (g (E.2 i).1) - inner ℝ (f (E.2 i).2) (g (E.2 i).2)| =
          |inner ℝ (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2) +
              inner ℝ (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)| := by
            congr 1
            rw [inner_sub_right, inner_sub_left]
            ring
      _ ≤ |inner ℝ (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2)| +
            |inner ℝ (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)| := abs_add_le _ _
      _ ≤ C * dist (g (E.2 i).1) (g (E.2 i).2) +
            D * dist (f (E.2 i).1) (f (E.2 i).2) := by
            gcongr
            · calc
                |inner ℝ (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2)| ≤
                    ‖f (E.2 i).1‖ * ‖g (E.2 i).1 - g (E.2 i).2‖ := abs_real_inner_le_norm _ _
                _ ≤ C * dist (g (E.2 i).1) (g (E.2 i).2) := by
                  rw [dist_eq_norm_sub]
                  exact mul_le_mul_of_nonneg_right (hC _ hleft.left) (norm_nonneg _)
            · calc
                |inner ℝ (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)| ≤
                    ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖g (E.2 i).2‖ := abs_real_inner_le_norm _ _
                _ ≤ D * dist (f (E.2 i).1) (f (E.2 i).2) := by
                  rw [dist_eq_norm_sub]
                  calc
                    ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖g (E.2 i).2‖ ≤
                        ‖f (E.2 i).1 - f (E.2 i).2‖ * D :=
                      mul_le_mul_of_nonneg_left (hD _ hright.right) (norm_nonneg _)
                    _ = D * ‖f (E.2 i).1 - f (E.2 i).2‖ := mul_comm _ _

/-- Remark 4.2: the suboptimality gap has an integrable \(O(1/t)\) bound. -/
theorem suboptimality_gap_integrable_and_rate :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (f : H → EReal) (hf : ERealFunction.IsProper f) (x v : ℝ → H) (lambda : ℝ → ℝ) (x0 v0 y : H) (C : ℝ),
      ConvexOn ℝ Set.univ (fun y => (f y).toReal) → LowerSemicontinuous f →
      Continuous lambda →
      (∀ t, 0 ≤ t → 0 < lambda t) →
      (∀ b, 0 < b →
        AbsolutelyContinuousOnInterval x 0 b ∧ AbsolutelyContinuousOnInterval v 0 b) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval lambda 0 b) →
      IsStrongGlobalSolution (subdifferential f) lambda x v x0 v0 →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) →
      (∀ s t, 0 ≤ s → s ≤ t → lambda t ≤ lambda s) →
      y ∈ SetValuedOperator.zeros (subdifferential f) →
      IsBestApproximation x0 (SetValuedOperator.zeros (subdifferential f)) y →
      C = (f y).toReal - ((f x0).toReal + ⟪y - x0, v0⟫_ℝ) +
        (lambda 0 / 2) * ‖y - x0‖ ^ 2 →
      (∫ t in Set.Ici 0, (f (x t)).toReal -
        sInf ((fun z => (f z).toReal) '' ERealFunction.dom f)) ≤ C ∧
      (∀ t, 0 < t → (f (x t)).toReal -
        sInf ((fun z => (f z).toReal) '' ERealFunction.dom f) ≤ C / t) := by
  intro H _ _ _ f hf x v lambda x0 v0 y C hconv hlsc hlambdaCont hlambdaPos hxvAC
    hlambdaAC hsol hderiv hlamAnti hy hbest hC
  let dx := deriv x
  let dv := deriv v
  have hm : (f y).toReal = sInf ((fun z => (f z).toReal) '' ERealFunction.dom f) :=
    zero_subgradient_toReal_eq_sInf_dom f hf hy
  have henergy := subdifferential_flow_energy_dissipation f hf x v lambda x0 v0
    hconv hlsc hlambdaCont hlambdaPos hxvAC hlambdaAC hsol hderiv
  rcases henergy with ⟨hmonoE, hLipF, hAEF, _⟩
  rcases hsol with ⟨hxcont, hvcont, htrajAC, hmem, hode, hxzero, hvzero⟩
  have hy0 : (0 : H) ∈ subdifferential f y := hy
  have hymin : ∀ z : H, (f y : EReal) ≤ (f z : EReal) := by
    simpa [mem_subdifferential_iff, inner_zero_left] using hy0
  let F : ℝ → ℝ := fun t => (f (x t)).toReal
  let g : ℝ → ℝ := fun t => F t - (f y).toReal
  let phi : ℝ → ℝ := fun t =>
    (f y).toReal - (F t + inner ℝ (y - x t) (v t)) +
      (lambda t / 2) * ‖y - x t‖ ^ 2
  have hg_nonneg : ∀ t, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    have hsub : v t ∈ subdifferential f (x t) := hmem t ht
    have hxtdom : f (x t) ≠ ⊤ := by
      intro htop
      rcases hf.2 with ⟨z, hzdom⟩
      have hz0 := hsub z
      change (⟪z - x t, v t⟫_ℝ : EReal) + (f (x t) : EReal) ≤ (f z : EReal) at hz0
      rw [htop] at hz0
      have hle : (⊤ : EReal) ≤ f z := by simpa [inner_zero_right] using hz0
      exact (ne_of_lt hzdom) (top_unique hle)
    have hytop : f y ≠ ⊤ := by
      intro htop
      rcases hf.2 with ⟨z, hzdom⟩
      have hz0 := hy0 z
      change (⟪z - y, 0⟫_ℝ : EReal) + (f y : EReal) ≤ (f z : EReal) at hz0
      rw [htop] at hz0
      have hle : (⊤ : EReal) ≤ f z := by simpa [inner_zero_right] using hz0
      exact (ne_of_lt hzdom) (top_unique hle)
    have hybot : f y ≠ ⊥ := hf.1 y
    have hxtop : f (x t) ≠ ⊤ := hxtdom
    have hreal : (f y).toReal ≤ F t := by
      dsimp [F]
      exact EReal.toReal_le_toReal (hymin (x t)) hybot hxtop
    dsimp [g]
    linarith
  have hphi_nonneg : ∀ t, 0 ≤ t → 0 ≤ phi t := by
    intro t ht
    have hsub : v t ∈ subdifferential f (x t) := hmem t ht
    have hxtdom : f (x t) ≠ ⊤ := by
      intro htop
      rcases hf.2 with ⟨z, hzdom⟩
      have hz0 := hsub z
      change (⟪z - x t, v t⟫_ℝ : EReal) + (f (x t) : EReal) ≤ (f z : EReal) at hz0
      rw [htop] at hz0
      have hle : (⊤ : EReal) ≤ f z := by simpa [inner_zero_right] using hz0
      exact (ne_of_lt hzdom) (top_unique hle)
    have hytop : f y ≠ ⊤ := by
      intro htop
      rcases hf.2 with ⟨z, hzdom⟩
      have hz0 := hy0 z
      change (⟪z - y, 0⟫_ℝ : EReal) + (f y : EReal) ≤ (f z : EReal) at hz0
      rw [htop] at hz0
      have hle : (⊤ : EReal) ≤ f z := by simpa [inner_zero_right] using hz0
      exact (ne_of_lt hzdom) (top_unique hle)
    have hybot : f y ≠ ⊥ := hf.1 y
    have hxtop : f (x t) ≠ ⊤ := hxtdom
    have hsuby := hsub y
    rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_toReal hxtop (hf.1 _)] at hsuby
    have hsuby_real : inner ℝ (y - x t) (v t) + (f (x t)).toReal ≤ (f y).toReal := by
      exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_add, real_inner_comm] using hsuby)
    have hlin : 0 ≤ (f y).toReal - (F t + inner ℝ (y - x t) (v t)) := by
      dsimp [F]
      linarith
    have hquad : 0 ≤ (lambda t / 2) * ‖y - x t‖ ^ 2 := by
      exact mul_nonneg (div_nonneg (hlambdaPos t ht).le (by norm_num)) (sq_nonneg _)
    dsimp [phi]
    linarith
  have hlambda_deriv_nonpos : ∀ {t : ℝ}, 0 < t → DifferentiableAt ℝ lambda t → deriv lambda t ≤ 0 := by
    intro t ht hd
    apply le_of_tendsto hd.hasDerivAt.tendsto_slope
    refine (Metric.eventually_nhds_iff.2 ⟨t, ht, ?_⟩).filter_mono inf_le_left
    intro s hs
    rw [slope_fun_def_field]
    have hs0 : 0 ≤ s := by
      rw [Real.dist_eq] at hs
      nlinarith [abs_lt.mp hs]
    rcases le_total s t with hst | hts
    · exact div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hlamAnti s t hs0 hst)) (sub_nonpos.mpr hst)
    · exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hlamAnti t s ht.le hts)) (sub_nonneg.mpr hts)
  have hFAC : ∀ T, 0 < T → AbsolutelyContinuousOnInterval F 0 T := by
    intro T hT
    rcases hLipF T hT with ⟨L, hL⟩
    let K : NNReal := ⟨max L 0, le_max_right L 0⟩
    have hLK : L ≤ (K : ℝ) := by
      change L ≤ max L 0
      exact le_max_left L 0
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [Set.uIcc_of_le hT.le]
    apply LipschitzOnWith.of_dist_le_mul (K := K)
    intro s hs t ht
    have hmul : L * |t - s| ≤ (K : ℝ) * |t - s| :=
      mul_le_mul_of_nonneg_right hLK (abs_nonneg _)
    simpa [Real.dist_eq, abs_sub_comm] using (le_trans (hL s t hs ht) hmul)
  have hphiAC : ∀ T, 0 < T → AbsolutelyContinuousOnInterval phi 0 T := by
    intro T hT
    have hyconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => y) 0 T :=
      (LipschitzWith.const y).lipschitzOnWith.absolutelyContinuousOnInterval
    have hymx : AbsolutelyContinuousOnInterval (fun t => y - x t) 0 T :=
      hyconst.sub (hxvAC T hT).1
    have hinner : AbsolutelyContinuousOnInterval
        (fun t => inner ℝ (y - x t) (v t)) 0 T :=
      ac_real_inner hymx (hxvAC T hT).2
    have hsq0 := ac_real_inner hymx hymx
    have hsq : AbsolutelyContinuousOnInterval (fun t => ‖y - x t‖ ^ 2) 0 T := by
      simpa [real_inner_self_eq_norm_sq] using hsq0
    have hquad : AbsolutelyContinuousOnInterval
        (fun t => (lambda t / 2) * ‖y - x t‖ ^ 2) 0 T := by
      convert ((hlambdaAC T hT).const_mul ((2 : ℝ)⁻¹)).mul hsq using 1
      ext t
      change lambda t / 2 * ‖y - x t‖ ^ 2 =
        (2⁻¹ * lambda t) * ‖y - x t‖ ^ 2
      rw [div_eq_mul_inv]
      ring
    have hmain : AbsolutelyContinuousOnInterval
        (fun t => F t + inner ℝ (y - x t) (v t)) 0 T :=
      (hFAC T hT).add hinner
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => (f y).toReal) 0 T :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    convert (hconst.sub hmain).add hquad using 1
  have hphiDeriv : ∀ T, 0 < T →
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), deriv phi t ≤ -g t := by
    intro T hT
    have hne0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simpa using (MeasureTheory.NoAtoms.measure_singleton (μ := MeasureTheory.volume) (0 : ℝ))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
      MeasureTheory.ae_restrict_of_ae hAEF, MeasureTheory.ae_restrict_of_ae hderiv,
      MeasureTheory.ae_restrict_of_ae hode, MeasureTheory.ae_restrict_of_ae hne0,
      MeasureTheory.ae_restrict_of_ae (hlambdaAC T hT |>.ae_differentiableAt)] with
        t ht hF hdxv htode htne hdl
    have htui : t ∈ Set.uIcc 0 T := by
      simpa [Set.uIcc_of_le hT.le] using ht
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
    have hlamderiv : deriv lambda t ≤ 0 := hlambda_deriv_nonpos htpos (hdl htui)
    rcases hF ht.1 with ⟨hF', _⟩
    rcases hdxv ht.1 with ⟨hxd, hvd⟩
    have hvm : HasDerivAt (fun s => y - x s) (-dx t) t :=
      by simpa using (hasDerivAt_const t y).sub hxd
    have hinter : HasDerivAt (fun s => inner ℝ (y - x s) (v s))
        (inner ℝ (-dx t) (v t) + inner ℝ (y - x t) (dv t)) t :=
      by simpa [add_comm] using hvm.inner ℝ hvd
    have hsq : HasDerivAt (fun s => ‖y - x s‖ ^ 2)
        (inner ℝ (-dx t) (y - x t) + inner ℝ (y - x t) (-dx t)) t := by
      simpa [real_inner_self_eq_norm_sq, add_comm] using hvm.inner ℝ hvm
    have hl : HasDerivAt (fun s => lambda s / 2) (deriv lambda t / 2) t :=
      (hdl htui).hasDerivAt.div_const 2
    have hquad := hl.mul hsq
    have hsum := hF'.add hinter
    have hphi' := ((hasDerivAt_const t (f y).toReal).sub hsum).add hquad
    have hderphi := hphi'.deriv
    have hphi_eq : phi = (fun s => (f y).toReal -
        (F s + inner ℝ (y - x s) (v s)) +
        (lambda s / 2) * ‖y - x s‖ ^ 2) := by
      rfl
    have hderphi' : deriv phi t =
        -inner ℝ (y - x t) (dv t) + lambda t * inner ℝ (x t - y) (dx t) +
          (deriv lambda t / 2) * ‖y - x t‖ ^ 2 := by
      rw [hphi_eq]
      change deriv (fun s => (f y).toReal -
        ((f (x s)).toReal + inner ℝ (y - x s) (v s)) +
        (lambda s / 2) * ‖y - x s‖ ^ 2) t = _
      change deriv (fun s => (f y).toReal -
        ((f (x s)).toReal + inner ℝ (y - x s) (v s)) +
        (lambda s / 2) * ‖y - x s‖ ^ 2) t = _ at hderphi
      rw [hderphi]
      simp only [inner_neg_left, inner_neg_right, inner_sub_left, inner_sub_right,
        real_inner_comm]
      ring
    have hode' := congrArg (fun z : H => inner ℝ (y - x t) z) (htode ht.1)
    change inner ℝ (y - x t) ((lambda t) • dx t + dv t + v t) =
      inner ℝ (y - x t) 0 at hode'
    simp only [inner_zero_right] at hode'
    rw [inner_add_right, inner_add_right, real_inner_smul_right] at hode'
    have hmain_eq : -inner ℝ (y - x t) (dv t) +
        lambda t * inner ℝ (x t - y) (dx t) = inner ℝ (y - x t) (v t) := by
      simp only [inner_sub_left] at hode' ⊢
      linarith [hode']
    have hsub : v t ∈ subdifferential f (x t) := hmem t ht.1
    have hxtdom : f (x t) ≠ ⊤ := by
      intro htop
      rcases hf.2 with ⟨z, hzdom⟩
      have hz0 := hsub z
      change (⟪z - x t, v t⟫_ℝ : EReal) + (f (x t) : EReal) ≤ (f z : EReal) at hz0
      rw [htop] at hz0
      have hle : (⊤ : EReal) ≤ f z := by simpa [inner_zero_right] using hz0
      exact (ne_of_lt hzdom) (top_unique hle)
    have hytop : f y ≠ ⊤ := by
      intro htop
      rcases hf.2 with ⟨z, hzdom⟩
      have hz0 := hy0 z
      change (⟪z - y, 0⟫_ℝ : EReal) + (f y : EReal) ≤ (f z : EReal) at hz0
      rw [htop] at hz0
      have hle : (⊤ : EReal) ≤ f z := by simpa [inner_zero_right] using hz0
      exact (ne_of_lt hzdom) (top_unique hle)
    have hybot : f y ≠ ⊥ := hf.1 y
    have hxtop : f (x t) ≠ ⊤ := hxtdom
    have hsuby := hsub y
    rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_toReal hxtop (hf.1 _)] at hsuby
    have hsuby_real : inner ℝ (y - x t) (v t) + (f (x t)).toReal ≤ (f y).toReal := by
      exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_add, real_inner_comm] using hsuby)
    have hsubgap : inner ℝ (y - x t) (v t) ≤ -g t := by
      dsimp [g, F]
      linarith
    have hquad_nonpos : (deriv lambda t / 2) * ‖y - x t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    rw [hderphi', hmain_eq]
    linarith
  have hfinite : ∀ T : ℝ, 0 ≤ T → (∫ s in 0..T, g s) ≤ C := by
    intro T hT
    rcases hT.eq_or_lt with rfl | hT
    · simp
      have h0 := hphi_nonneg 0 le_rfl
      dsimp [phi, F] at h0
      rw [hxzero, hvzero, ← hC] at h0
      exact h0
    · have hgint : IntervalIntegrable g MeasureTheory.volume 0 T := by
        have hcont : ContinuousOn g (Set.uIcc 0 T) := by
          exact (hFAC T hT).continuousOn.sub continuousOn_const
        exact hcont.intervalIntegrable
      have hdint : IntervalIntegrable (fun s => -deriv phi s) MeasureTheory.volume 0 T :=
        (hphiAC T hT).intervalIntegrable_deriv.neg
      have hpoint : g ≤ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Icc 0 T))]
          fun s => -deriv phi s := by
        filter_upwards [hphiDeriv T hT] with s hs
        linarith
      have hmono := intervalIntegral.integral_mono_ae_restrict hT.le hgint hdint hpoint
      calc
        ∫ s in 0..T, g s ≤ ∫ s in 0..T, -deriv phi s := hmono
        _ = -(∫ s in 0..T, deriv phi s) := by rw [intervalIntegral.integral_neg]
        _ = -(phi T - phi 0) := by rw [(hphiAC T hT).integral_deriv_eq_sub]
        _ = phi 0 - phi T := by ring
        _ ≤ phi 0 := sub_le_self _ (hphi_nonneg T hT.le)
        _ = C := by
          dsimp [phi, F]
          rw [hxzero, hvzero, ← hC]
  have hFmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → F t ≤ F s := by
    intro s t hs hst
    have hsdom : x s ∈ ERealFunction.dom f := by
      by_contra hnot
      have htop : f (x s) = ⊤ := le_antisymm le_top (not_lt.mp (by simpa [mem_dom_iff] using hnot))
      rcases hf.2 with ⟨z, hzdom⟩
      have hz0 := hmem s hs z
      change (⟪z - x s, v s⟫_ℝ : EReal) + (f (x s) : EReal) ≤ (f z : EReal) at hz0
      rw [htop] at hz0
      have hle : (⊤ : EReal) ≤ f z := by simpa [inner_zero_right] using hz0
      exact (ne_of_lt hzdom) (top_unique hle)
    have htdom : x t ∈ ERealFunction.dom f := by
      by_contra hnot
      have htop : f (x t) = ⊤ := le_antisymm le_top (not_lt.mp (by simpa [mem_dom_iff] using hnot))
      rcases hf.2 with ⟨z, hzdom⟩
      have hz0 := hmem t (le_trans hs hst) z
      change (⟪z - x t, v t⟫_ℝ : EReal) + (f (x t) : EReal) ≤ (f z : EReal) at hz0
      rw [htop] at hz0
      have hle : (⊤ : EReal) ≤ f z := by simpa [inner_zero_right] using hz0
      exact (ne_of_lt hzdom) (top_unique hle)
    dsimp [F]
    exact EReal.toReal_le_toReal (hmonoE s t hs hst) (hf.1 (x t)) (ne_of_lt hsdom)
  have hgmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → g t ≤ g s := by
    intro s t hs hst
    have h := hFmono s t hs hst
    dsimp [g]
    linarith
  have hprod : ∀ T : ℝ, 0 < T → T * g T ≤ C := by
    intro T hT
    have hgint : IntervalIntegrable g MeasureTheory.volume 0 T := by
      exact ((hFAC T hT).continuousOn.sub continuousOn_const).intervalIntegrable
    have hconstint : IntervalIntegrable (fun _ : ℝ => g T) MeasureTheory.volume 0 T :=
      intervalIntegrable_const
    have hmono : (∫ s in 0..T, g T) ≤ ∫ s in 0..T, g s := by
      apply intervalIntegral.integral_mono_on hT.le hconstint hgint
      intro s hs
      exact hgmono s T hs.1 hs.2
    calc
      T * g T = ∫ s in 0..T, g T := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ ≤ ∫ s in 0..T, g s := hmono
      _ ≤ C := hfinite T hT.le
  have hrate : ∀ t : ℝ, 0 < t → g t ≤ C / t := by
    intro t ht
    apply (le_div_iff₀ ht).mpr
    simpa [mul_comm] using hprod t ht
  have hlocal : ∀ R : ℝ, IntegrableOn g (Set.Ioc 0 R) := by
    intro R
    rcases le_total R 0 with hR | hR
    · rw [Set.Ioc_eq_empty_of_le hR]
      exact MeasureTheory.integrableOn_empty
    · rcases hR.eq_or_lt with rfl | hR
      · simp
      · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
        exact ((hFAC R hR).continuousOn.sub continuousOn_const).intervalIntegrable
  have hbound : ∀ᶠ R : ℝ in atTop, (∫ s in 0..R, ‖g s‖) ≤ C := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hnorm : (∫ s in 0..R, ‖g s‖) = ∫ s in 0..R, g s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s hs
      have hsI : s ∈ Set.Ioc 0 R := by
        simpa [Set.uIoc_of_le hR] using hs
      have hs0 : 0 ≤ s := hsI.1.le
      exact Real.norm_of_nonneg (hg_nonneg s hs0)
    rw [hnorm]
    exact hfinite R hR
  have hIoi : IntegrableOn g (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C 0 hlocal tendsto_id hbound
  have hIoiBound : (∫ t in Set.Ioi 0, g t) ≤ C := by
    apply le_of_tendsto_of_tendsto
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hIoi tendsto_id)
      tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact hfinite T hT
  have hIciBound : (∫ t in Set.Ici 0, g t) ≤ C := by
    rw [integral_Ici_eq_integral_Ioi]
    exact hIoiBound
  constructor
  · simpa [g, F, hm] using hIciBound
  · intro t ht
    simpa [g, F, hm] using hrate t ht

end AttouchSvaiter2011
