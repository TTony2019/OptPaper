import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_2
namespace AttouchBalhagChbaniRiahi2022

open MeasureTheory

/-- The supporting-hyperplane inequality in the form used by the Lyapunov estimate. -/
theorem convex_gap_le_inner_gradient_local {H : Type*} [NormedAddCommGroup H]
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
      · ext w
        exact inner_gradient_left (hdf u)
      · simp [L, AffineMap.lineMap_apply_module']
    simpa [L, AffineMap.lineMap_apply_module'] using hfL.comp_hasDerivAt 0 hLderiv
  have hslope := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hderiv
  simp [slope, L, AffineMap.lineMap_apply_module'] at hslope
  have hinter : inner ℝ (gradient f u) (v - u) =
      -inner ℝ (gradient f u) (u - v) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [hinter] at hslope
  linarith

private theorem tail_integrable_of_tail_and_compact_local {t₀ T : ℝ} {u : ℝ → ℝ}
    (hT : t₀ ≤ T) (hcompact : MeasureTheory.IntegrableOn u (Set.Icc t₀ T))
    (htail : TailIntegrable T u) : TailIntegrable t₀ u := by
  rw [TailIntegrable, ← Set.Icc_union_Ici_eq_Ici hT]
  exact hcompact.union htail

/-- Removes a positive tail weight whose reciprocal is measurable and bounded. -/
private theorem tail_integrable_of_pos_weight_local {T : ℝ} {a u : ℝ → ℝ}
    (ha : ∀ t ∈ Set.Ici T, 0 < a t)
    (hameas : MeasureTheory.AEStronglyMeasurable (fun t => (a t)⁻¹)
      (MeasureTheory.volume.restrict (Set.Ici T)))
    (hbound : ∃ C : ℝ, ∀ t ∈ Set.Ici T, ‖(a t)⁻¹‖ ≤ C)
    (hweighted : TailIntegrable T (fun t => a t * u t)) : TailIntegrable T u := by
  unfold TailIntegrable at hweighted ⊢
  rcases hbound with ⟨C, hC⟩
  have hinv_bound : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici T)),
      ‖(a t)⁻¹‖ ≤ C := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    exact hC t ht
  have hmul := hweighted.bdd_mul hameas hinv_bound
  have hmul_int : MeasureTheory.Integrable (fun t => (a t)⁻¹ * (a t * u t))
      (MeasureTheory.volume.restrict (Set.Ici T)) := ⟨hmul.1, hmul.2⟩
  apply hmul_int.congr
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
  field_simp [ne_of_gt (ha t ht)]

/-- A uniform positive lower bound controls the reciprocal on a tail. -/
private theorem tail_inverse_bound_of_lower_bound_local {T c : ℝ} {a : ℝ → ℝ}
    (hc : 0 < c) (ha : ∀ t ∈ Set.Ici T, c ≤ a t) :
    ∃ C : ℝ, ∀ t ∈ Set.Ici T, ‖(a t)⁻¹‖ ≤ C := by
  refine ⟨c⁻¹, ?_⟩
  intro t ht
  have hat : 0 < a t := lt_of_lt_of_le hc (ha t ht)
  have hinv : (a t)⁻¹ ≤ c⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hc (ha t ht)
  simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hat)] using hinv

/-- The scalar coefficient estimates used by the constant-damping specialization. -/
private theorem constant_hessian_tail_coefficients_local
    {T α β : ℝ} (hα : 3 < α) (hT : 0 < T)
    (hTβ : 2 * β < T)
    (hTratio : 2 * β * (α - 2) / (α - 3) < T) :
    ∀ t ∈ Set.Ici T,
      0 < t ∧
      0 < 1 - β / t ∧
      deriv (fun s : ℝ => 1 - β / s) t = β / t ^ 2 ∧
      0 < (α - 3) * (1 - β / t) -
        t * deriv (fun s : ℝ => 1 - β / s) t := by
  intro t ht
  have hα3 : 0 < α - 3 := by linarith
  have htpos : 0 < t := lt_of_lt_of_le hT ht
  have htβ : 2 * β < t := lt_of_lt_of_le hTβ ht
  have htratio : 2 * β * (α - 2) / (α - 3) < t :=
    lt_of_lt_of_le hTratio ht
  have hne : t ≠ 0 := ne_of_gt htpos
  have hderiv : deriv (fun s : ℝ => 1 - β / s) t = β / t ^ 2 := by
    have h' : HasDerivAt (fun s : ℝ => 1 - β / s) (β / t ^ 2) t := by
      convert ((hasDerivAt_const t 1).sub
        ((hasDerivAt_const t β).div (hasDerivAt_id t) hne)) using 1 <;>
        simp only [id_eq, div_eq_mul_inv] <;>
        field_simp [hne] <;> ring
    exact h'.deriv
  have hhalf : β / t < 1 / 2 := by
    apply (div_lt_iff₀ htpos).mpr
    nlinarith
  have hw : 0 < 1 - β / t := by linarith
  have hq : 0 < (α - 3) * (1 - β / t) -
      t * deriv (fun s : ℝ => 1 - β / s) t := by
    rw [hderiv]
    have hratio' : (α - 2) * β / t < (α - 3) / 2 := by
      apply (div_lt_iff₀ htpos).mpr
      have := (div_lt_iff₀ hα3).mp htratio
      nlinarith
    have hformula : (α - 3) * (1 - β / t) - t * (β / t ^ 2) =
        (α - 3) - (α - 2) * β / t := by
      field_simp [hne]
      ring
    rw [hformula]
    linarith
  exact ⟨htpos, hw, hderiv, hq⟩

/-- A positive lower bound on a tail weight transfers the corresponding rate. -/
private theorem tail_rate_of_weighted_rate_local {T : ℝ} {G w : ℝ → ℝ}
    (hw : ∀ t ∈ Set.Ici T, (1 / 2 : ℝ) ≤ w t)
    (hpos : ∀ t ∈ Set.Ici T, 0 < t)
    (hG : HasRate G (fun t => (t ^ 2 * w t)⁻¹)) :
    HasRate G (fun t => t⁻¹ ^ 2) := by
  unfold HasRate at hG ⊢
  apply hG.trans
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.2 ⟨T, ?_⟩⟩
  intro t ht
  have htpos := hpos t ht
  have hw' := hw t ht
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
  have htw : 0 < t ^ 2 * w t :=
    mul_pos ht2 (lt_of_lt_of_le (by norm_num) hw')
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htw), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  have hbound : (t ^ 2 * w t)⁻¹ ≤ 2 * (t⁻¹ ^ 2) := by
    rw [show t⁻¹ ^ 2 = (t ^ 2)⁻¹ by field_simp [ne_of_gt htpos]]
    calc
      (t ^ 2 * w t)⁻¹ = 1 / (t ^ 2 * w t) := by rw [one_div]
      _ ≤ 1 / (t ^ 2 * (1 / 2 : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos ht2 (by norm_num))
          (mul_le_mul_of_nonneg_left hw' ht2.le)
      _ = 2 * (t ^ 2)⁻¹ := by field_simp [ne_of_gt htpos]
  simpa using hbound

/-- Quantitative positivity of the two constant-damping Lyapunov weights. -/
private theorem constant_hessian_tail_weight_lower_bounds_local
    {T α β : ℝ} (hα : 3 < α) (hT : 0 < T)
    (hTβ : 2 * β < T)
    (hTratio : 2 * β * (α - 2) / (α - 3) < T) :
    ∀ t ∈ Set.Ici T,
      (1 / 2 : ℝ) ≤ 1 - β / t ∧
      (α - 3) / 2 ≤ (α - 3) * (1 - β / t) -
        t * deriv (fun s : ℝ => 1 - β / s) t := by
  intro t ht
  have hα3 : 0 < α - 3 := by linarith
  have htpos : 0 < t := lt_of_lt_of_le hT ht
  have htβ : 2 * β < t := lt_of_lt_of_le hTβ ht
  have htratio : 2 * β * (α - 2) / (α - 3) < t :=
    lt_of_lt_of_le hTratio ht
  have hne : t ≠ 0 := ne_of_gt htpos
  have hderiv : deriv (fun s : ℝ => 1 - β / s) t = β / t ^ 2 := by
    have h' : HasDerivAt (fun s : ℝ => 1 - β / s) (β / t ^ 2) t := by
      convert ((hasDerivAt_const t 1).sub
        ((hasDerivAt_const t β).div (hasDerivAt_id t) hne)) using 1 <;>
        simp only [id_eq, div_eq_mul_inv] <;>
        field_simp [hne] <;> ring
    exact h'.deriv
  have hhalf : β / t < 1 / 2 := by
    apply (div_lt_iff₀ htpos).mpr
    linarith
  have hratio' : (α - 2) * β / t < (α - 3) / 2 := by
    apply (div_lt_iff₀ htpos).mpr
    have hratio'' := (div_lt_iff₀ hα3).mp htratio
    nlinarith
  have hformula : (α - 3) * (1 - β / t) - t * (β / t ^ 2) =
      (α - 3) - (α - 2) * β / t := by
    field_simp [hne]
    ring
  constructor
  · linarith
  · rw [hderiv, hformula]
    linarith

set_option maxHeartbeats 400000 in
/-- Corollary 1 for constant Hessian damping. -/
theorem corollary_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α β : ℝ) (f : H → ℝ) (x : ℝ → H) (ht₀ : 0 < t₀)
    (hα : 3 < α) (hβ : 0 < β)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f)
    (hmin : (Optimization.argminSet f).Nonempty)
    (hx : IsClassicalIGSSolution t₀ f x (fun t => α / t) (fun _ => β) (fun _ => 1)) :
    HasRate (fun t => f (x t) - Optimization.minimumValue f) (fun t => t⁻¹ ^ 2) ∧
      TailIntegrable t₀ (fun t => t * (f (x t) - Optimization.minimumValue f)) ∧
      TailIntegrable t₀ (fun t => t ^ 2 * ‖gradient f (x t)‖ ^ 2) := by
  let T : ℝ := max (max (t₀ + 1) (2 * β + 1))
    (2 * β * (α - 2) / (α - 3) + 1)
  have hT : t₀ < T :=
    (lt_add_one t₀).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hTpos : 0 < T := by
    have hsmall : 0 < 2 * β + 1 := by nlinarith
    exact lt_of_lt_of_le hsmall (le_trans (le_max_right _ _) (le_max_left _ _))
  have hTβ : 2 * β < T := by
    have hsmall : 2 * β < 2 * β + 1 := by linarith
    exact lt_of_lt_of_le hsmall (le_trans (le_max_right _ _) (le_max_left _ _))
  have hTratio : 2 * β * (α - 2) / (α - 3) < T := by
    have hsmall : 2 * β * (α - 2) / (α - 3) <
        2 * β * (α - 2) / (α - 3) + 1 := by linarith
    exact lt_of_lt_of_le hsmall (le_max_right _ _)
  have hcoeff := constant_hessian_tail_coefficients_local hα hTpos hTβ hTratio
  have hweight_bounds :=
    constant_hessian_tail_weight_lower_bounds_local hα hTpos hTβ hTratio
  rcases hmin with ⟨z, hz⟩
  have hminimum : Optimization.minimumValue f = f z :=
    Optimization.minimumValue_eq_of_mem_argminSet f hz
  have hgap_nonneg : ∀ t, 0 ≤ f (x t) - Optimization.minimumValue f := by
    intro t
    rw [hminimum]
    exact sub_nonneg.mpr (hz (x t))
  have hsupport : ∀ t, f (x t) - Optimization.minimumValue f ≤
      inner ℝ (gradient f (x t)) (x t - z) := by
    intro t
    rw [hminimum]
    exact convex_gap_le_inner_gradient_local f hf.1 hf.2 (x t) z
  let w : ℝ → ℝ := fun t => 1 - β / t
  have hw (t : ℝ) (ht : T ≤ t) : (1 / 2 : ℝ) ≤ w t := (hweight_bounds t ht).1
  have hwd (t : ℝ) (ht : T ≤ t) : HasDerivAt w (deriv w t) t := by
    have htpos : 0 < t := hTpos.trans_le ht
    exact ((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_const t β).div (hasDerivAt_id t) htpos.ne')).differentiableAt.hasDerivAt
  have hgrowth (t : ℝ) (ht : T ≤ t) :
      (α - 3) / 2 ≤ (α - 3) * w t - t * deriv w t := (hweight_bounds t ht).2
  let A : ℝ := α - 1
  have hA : 0 < A := by dsimp [A]; linarith
  let g : ℝ → H := fun t => gradient f (x t)
  let G : ℝ → ℝ := fun t => f (x t) - Optimization.minimumValue f
  let V : ℝ → H := fun t => deriv x t + β • g t
  let U : ℝ → H := fun t => x t - z + (t / A) • V t
  let W : ℝ → ℝ := fun t => t ^ 2 * w t / A ^ 2
  let E : ℝ → ℝ := fun t => W t * G t + ‖U t‖ ^ 2 / 2
  let P : ℝ → ℝ := fun t => t * G t
  let Q : ℝ → ℝ := fun t => t ^ 2 * ‖g t‖ ^ 2
  let cP : ℝ := (α - 3) / 2 / A ^ 2
  let cQ : ℝ := β / 2 / A ^ 2
  let D : ℝ → ℝ := fun t => cP * P t + cQ * Q t
  have hcP : 0 ≤ cP :=
    div_nonneg (div_nonneg (sub_nonneg.mpr hα.le) (by norm_num)) (sq_nonneg A)
  have hcQ : 0 < cQ := by dsimp [cQ]; positivity
  have htpos (t : ℝ) (ht : T ≤ t) : 0 < t := ht₀.trans (hT.trans_le ht)
  have hW (t : ℝ) (ht : T ≤ t) : 0 < W t := by
    exact div_pos (mul_pos (sq_pos_of_pos (htpos t ht))
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hw t ht))) (sq_pos_of_pos hA)
  have hGcont : ContinuousOn G (Set.Ici t₀) :=
    (hf.2.continuous.continuousOn.comp hx.1.continuousOn
      (Set.mapsTo_univ x _)).sub continuousOn_const
  have hgcont : ContinuousOn g (Set.Ici t₀) := hx.2.1.continuousOn
  have hPcont : ContinuousOn P (Set.Ici t₀) := continuousOn_id.mul hGcont
  have hQcont : ContinuousOn Q (Set.Ici t₀) :=
    (continuousOn_id.pow 2).mul (hgcont.norm.pow 2)
  have hPnon (t : ℝ) (ht : T ≤ t) : 0 ≤ P t := mul_nonneg (htpos t ht).le (hgap_nonneg t)
  have hQnon (t : ℝ) : 0 ≤ Q t := by dsimp [Q]; positivity
  have hDnon (t : ℝ) (ht : T ≤ t) : 0 ≤ D t :=
    add_nonneg (mul_nonneg hcP (hPnon t ht)) (mul_nonneg hcQ.le (hQnon t))
  have hDcont : ContinuousOn D (Set.Ici T) :=
    ((continuousOn_const.mul hPcont).add (continuousOn_const.mul hQcont)).mono
      (Set.Ici_subset_Ici.mpr hT.le)
  have hdiff (t : ℝ) (ht : T ≤ t) :
      ∃ e, HasDerivAt E e t ∧ e + D t ≤ 0 := by
    have ht' : t₀ < t := hT.trans_le ht
    have hIci := Ici_mem_nhds ht'
    have hxd : HasDerivAt x (deriv x t) t :=
      ((hx.1 t ht'.le).contDiffAt hIci).differentiableAt (by norm_num) |>.hasDerivAt
    have hxdd : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
      (((hx.1 t ht'.le).contDiffAt hIci).derivWithin (m := 1) (by norm_num)).differentiableAt
        one_ne_zero |>.hasDerivAt
    have hvEq : derivWithin x (Set.Ici t₀) =ᶠ[nhds t] deriv x := by
      filter_upwards [Ioi_mem_nhds ht'] with s hs
      exact derivWithin_of_mem_nhds (Ici_mem_nhds hs)
    have hode := (hx.2.2 t ht'.le).2.2
    rw [derivWithin_of_mem_nhds hIci, hvEq.deriv_eq, derivWithin_of_mem_nhds hIci] at hode
    have hgd : HasDerivAt g ((fderiv ℝ (gradient f) (x t)) (deriv x t)) t :=
      (hx.2.2 t ht'.le).2.1.hasFDerivAt.comp_hasDerivAt t hxd
    have hVd := hxdd.add (hgd.const_smul β)
    have htime : HasDerivAt (fun s : ℝ => s / A) (1 / A) t := by
      simpa using (hasDerivAt_id t).div_const A
    have hUd : HasDerivAt U (-(t / A * w t) • g t) t := by
      convert (hxd.sub_const z).add (htime.smul hVd) using 1
      change _ = deriv x t + ((t / A) •
        (deriv (deriv x) t + β • (fderiv ℝ (gradient f) (x t)) (deriv x t)) +
          (1 / A) • V t)
      have hacc : deriv (deriv x) t + β • (fderiv ℝ (gradient f) (x t)) (deriv x t) =
          -(α / t) • deriv x t - (w t + β / t) • g t := by
        have hh : deriv (deriv x) t + (α / t) • deriv x t +
            β • (fderiv ℝ (gradient f) (x t)) (deriv x t) +
            (w t + β / t) • g t = 0 := by simpa only [g, w, sub_add_cancel] using hode
        calc
          _ = (deriv (deriv x) t + (α / t) • deriv x t +
              β • (fderiv ℝ (gradient f) (x t)) (deriv x t) +
              (w t + β / t) • g t) - (α / t) • deriv x t - (w t + β / t) • g t := by abel
          _ = _ := by rw [hh]; module
      rw [hacc]
      dsimp [V]
      have htn : t ≠ 0 := (htpos t ht).ne'
      have hvcoef : 1 + t / A * -(α / t) + 1 / A = 0 := by
        change 1 + t / (α - 1) * -(α / t) + 1 / (α - 1) = 0
        have hAn : α - 1 ≠ 0 := hA.ne'
        field_simp [htn, hAn] <;> ring
      have hgcoef : t / A * (-(w t + β / t)) + 1 / A * β = -(t / A * w t) := by
        field_simp [htn, hA.ne'] <;> ring
      calc
        _ = (0 : ℝ) • deriv x t + (-(t / A * w t)) • g t := by simp
        _ = (1 + t / A * -(α / t) + 1 / A) • deriv x t +
            (t / A * (-(w t + β / t)) + 1 / A * β) • g t := by rw [hvcoef, hgcoef]
        _ = _ := by rw [add_smul, add_smul, add_smul]; module
    have hGd : HasDerivAt G (inner ℝ (g t) (deriv x t)) t := by
      convert ((hf.2 (x t)).hasFDerivAt.comp_hasDerivAt t hxd).sub_const
        (Optimization.minimumValue f) using 1
      exact inner_gradient_left (hf.2 (x t))
    have hWd : HasDerivAt W ((2 * t * w t + t ^ 2 * deriv w t) / A ^ 2) t := by
      convert (((hasDerivAt_id t).pow 2).mul (hwd t ht)).div_const (A ^ 2) using 1 <;>
        simp [W] <;> ring
    have hE := (hWd.mul hGd).add (hUd.norm_sq.div_const 2)
    refine ⟨_, hE, ?_⟩
    have hsupport' : -(t / A * w t) * inner ℝ (g t) (x t - z) ≤
        -(t / A * w t) * G t := by
      have hsign : 0 ≤ t / A * w t :=
        mul_nonneg (div_nonneg (htpos t ht).le hA.le) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hw t ht))
      exact mul_le_mul_of_nonpos_left (hsupport t) (neg_nonpos.mpr hsign)
    have hbalance :
        (2 * t * w t + t ^ 2 * deriv w t) / A ^ 2 - t / A * w t =
          -(t / A ^ 2 * ((α - 3) * w t - t * deriv w t)) := by
      dsimp [A] at hA ⊢
      field_simp [ne_of_gt hA] <;> ring
    have hGP : cP * P t ≤ t / A ^ 2 * ((α - 3) * w t - t * deriv w t) * G t := by
      calc
        cP * P t = (t / A ^ 2 * ((α - 3) / 2)) * G t := by dsimp [cP, P]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hgrowth t ht)
            (div_nonneg (htpos t ht).le (sq_nonneg A))) (hgap_nonneg t)
    have hGQ : cQ * Q t ≤ (β * t ^ 2 / A ^ 2 * w t) * ‖g t‖ ^ 2 := by
      calc
        cQ * Q t = (β * t ^ 2 / A ^ 2 * (1 / 2)) * ‖g t‖ ^ 2 := by dsimp [cQ, Q]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hw t ht)
            (div_nonneg (mul_nonneg hβ.le (sq_nonneg t)) (sq_nonneg A))) (sq_nonneg _)
    have hexpand : inner ℝ (U t) (-(t / A * w t) • g t) =
        -(t / A * w t) * inner ℝ (g t) (x t - z) -
          W t * inner ℝ (g t) (deriv x t) -
          (β * t ^ 2 / A ^ 2 * w t) * ‖g t‖ ^ 2 := by
      simp only [U, V, W, real_inner_smul_right, inner_add_left, real_inner_smul_left,
        real_inner_comm (x t - z) (g t), real_inner_comm (deriv x t) (g t), real_inner_self_eq_norm_sq]
      ring
    change _ + _ + (2 * inner ℝ (U t) (-(t / A * w t) • g t)) / 2 + D t ≤ 0
    rw [hexpand]
    have hbG := congrArg (fun c : ℝ => c * G t) hbalance
    dsimp [D]
    linarith only [hsupport', hGP, hGQ, hbG]
  let Dext : ℝ → ℝ := fun t => D (max t T)
  have hDext : Continuous Dext :=
    hDcont.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t T)
  let J : ℝ → ℝ := fun t => ∫ s in T..t, Dext s
  have hJ (t : ℝ) : HasDerivAt J (Dext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hDext.intervalIntegrable T t)
      hDext.stronglyMeasurable.stronglyMeasurableAtFilter hDext.continuousAt
  have hED (t : ℝ) (ht : T ≤ t) :
      ∃ e, HasDerivAt (fun s => E s + J s) e t ∧ e ≤ 0 := by
    obtain ⟨e, he, hineq⟩ := hdiff t ht
    exact ⟨_, he.add (hJ t), by simpa [Dext, max_eq_left ht] using hineq⟩
  have hanti : AntitoneOn (fun t => E t + J t) (Set.Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · intro t ht
      obtain ⟨e, he, _⟩ := hED t ht
      exact he.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨e, he, _⟩ := hED t (interior_subset ht)
      exact he.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨e, he, hle⟩ := hED t (interior_subset ht)
      rwa [he.deriv]
  have hEpos (t : ℝ) (ht : T ≤ t) : 0 ≤ E t :=
    add_nonneg (mul_nonneg (hW t ht).le (hgap_nonneg t))
      (div_nonneg (sq_nonneg _) (by norm_num))
  have hDint : TailIntegrable T D := by
    rw [TailIntegrable, integrableOn_Ici_iff_integrableOn_Ioi]
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (E T) T
      (b := fun t : ℝ => t) ?_ Filter.tendsto_id ?_
    · intro R
      rcases le_total R T with hR | hR
      · rw [Set.Ioc_eq_empty_of_le hR]
        exact MeasureTheory.integrableOn_empty
      · have hc := hDcont.mono (Set.Icc_subset_Ici_self : Set.Icc T R ⊆ Set.Ici T)
        exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [Filter.eventually_ge_atTop T] with R hR
      have hm := hanti (show T ∈ Set.Ici T by simp) (show R ∈ Set.Ici T from hR) hR
      have hJ0 : J T = 0 := intervalIntegral.integral_same
      have hJnorm : (∫ s in T..R, ‖D s‖) = J R := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hR] at hs
        exact (Real.norm_of_nonneg (hDnon s hs.1)).trans (by simp [Dext, max_eq_left hs.1])
      change E R + J R ≤ E T + J T at hm
      rw [hJnorm]
      linarith [hEpos R hR]
  have hQtail : TailIntegrable T Q := by
    have hmeas : AEStronglyMeasurable Q (volume.restrict (Set.Ici T)) :=
      (hQcont.mono (Set.Ici_subset_Ici.mpr hT.le)).aestronglyMeasurable measurableSet_Ici
    apply (hDint.const_mul cQ⁻¹).mono' hmeas
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (hQnon t)]
    change Q t ≤ cQ⁻¹ * D t
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hcQ).2 (by dsimp [D]; nlinarith [mul_nonneg hcP (hPnon t ht)])
  have hPtail : TailIntegrable T P := by
    have hc : 0 < cP := div_pos (div_pos (sub_pos.mpr hα) (by norm_num)) (sq_pos_of_pos hA)
    have hmeas : AEStronglyMeasurable P (volume.restrict (Set.Ici T)) :=
      (hPcont.mono (Set.Ici_subset_Ici.mpr hT.le)).aestronglyMeasurable measurableSet_Ici
    apply (hDint.const_mul cP⁻¹).mono' hmeas
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (hPnon t ht)]
    change P t ≤ cP⁻¹ * D t
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hc).2 (by dsimp [D]; nlinarith [mul_nonneg hcQ.le (hQnon t)])
  have extend {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Ici t₀))
      (hint : TailIntegrable T u) : TailIntegrable t₀ u := by
    rw [TailIntegrable, ← Set.Icc_union_Ici_eq_Ici hT.le]
    exact ((hu.mono Set.Icc_subset_Ici_self).integrableOn_Icc).union hint
  have hrate : HasRate G (fun t => t⁻¹ ^ 2) := by
    rw [HasRate, Asymptotics.isBigO_iff]
    refine ⟨2 * A ^ 2 * E T, Filter.eventually_atTop.2 ⟨T, ?_⟩⟩
    intro t ht
    have hm := hanti (show T ∈ Set.Ici T by simp) (show t ∈ Set.Ici T from ht) ht
    have hJ0 : J T = 0 := intervalIntegral.integral_same
    have hJnon : 0 ≤ J t := by
      apply intervalIntegral.integral_nonneg ht
      intro s hs
      exact hDnon _ (le_max_right s T)
    change E t + J t ≤ E T + J T at hm
    have hweighted : W t * G t ≤ E T := by
      have hk : 0 ≤ ‖U t‖ ^ 2 / 2 := by positivity
      change W t * G t + ‖U t‖ ^ 2 / 2 + J t ≤ E T + J T at hm
      linarith
    have hsmall : t ^ 2 * G t / (2 * A ^ 2) ≤ W t * G t := by
      calc
        _ = (t ^ 2 / A ^ 2 * (1 / 2)) * G t := by ring
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left (hw t ht)
            (div_nonneg (sq_nonneg t) (sq_nonneg A))
          have hh' : t ^ 2 / A ^ 2 * (1 / 2) ≤ W t := by
            convert hh using 1
            dsimp [W]
            ring
          exact mul_le_mul_of_nonneg_right hh' (hgap_nonneg t)
    have hbound : t ^ 2 * G t ≤ (2 * A ^ 2) * E T := by
      have hh : 0 < 2 * A ^ 2 := by positivity
      linarith [(div_le_iff₀ hh).1 (hsmall.trans hweighted)]
    rw [Real.norm_of_nonneg (hgap_nonneg t), Real.norm_of_nonneg (sq_nonneg _)]
    rw [inv_pow, ← div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos (htpos t ht))).2
    calc
      G t * t ^ 2 = t ^ 2 * G t := mul_comm _ _
      _ ≤ _ := hbound
  exact ⟨hrate, extend hPcont hPtail, extend hQcont hQtail⟩
end AttouchBalhagChbaniRiahi2022
