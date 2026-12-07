import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_7
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_4
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_5

/-- Global well-posedness of the first-order form of system (1.1) on the
half-line `[t₀, ∞)`, Theorem 1.6.2.  The explicit vector-field hypotheses are
the Cauchy--Lipschitz regularity conditions established for the Moreau
gradient in the analytic proof. -/
theorem regularized_inertial_gradient_global_solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → ℝ) (lam : ℝ → ℝ)
    (gradient : ℝ → H → H) (t₀ α : ℝ) (x₀ v₀ : H)
    (ht₀ : 0 < t₀) (hlamcont : Continuous lam) (hlammono : MonotoneOn lam (Set.Ici t₀))
    (hlampos : ∀ t, t₀ ≤ t → 0 < lam t)
    (M : ∀ t, t₀ ≤ t → MoreauData H Φ (lam t))
    (hgradient : ∀ t ht, gradient t = (M t ht).gradient)
    (L : ℝ) (hL : 0 ≤ L)
    (hFcont : ContinuousOn
      (Function.uncurry (fun t (z : H × H) =>
        (z.2, -(α / t) • z.2 - gradient t z.1)))
      (Set.Ici t₀ ×ˢ Set.univ))
    (hFlip : ∀ t ∈ Set.Ici t₀, ∀ z w : H × H,
      ‖(z.2, -(α / t) • z.2 - gradient t z.1) -
          (w.2, -(α / t) • w.2 - gradient t w.1)‖ ≤ L * ‖z - w‖) :
    ∃! u : Set.Ici t₀ → H × H,
      u ⟨t₀, by simp⟩ = (x₀, v₀) ∧ Continuous u ∧
        ContDiffOn ℝ 1 (fun q : ℝ => u ⟨max q t₀, by simp⟩) (Set.Ici t₀) ∧
        ∀ t : Set.Ici t₀,
          HasDerivWithinAt (fun q : ℝ => u ⟨max q t₀, by simp⟩)
            ((u t).2, -(α / (t : ℝ)) • (u t).2 - gradient (t : ℝ) (u t).1)
            (Set.Ici t₀) t := cauchy_lipschitz_banach
  (fun t (z : H × H) => (z.2, -(α / t) • z.2 - gradient t z.1)) t₀ hFcont L hL hFlip
  (x₀, v₀)

open Filter
open scoped Topology

private theorem moreau_gradient_joint_continuous_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → EReal) (r : ℝ → ℝ)
    (hr : Continuous r) (M : ∀ t, ExtendedMoreauData H Φ (r t))
    (C : ℝ) (hlip : ∀ t x y, ‖(M t).gradient x - (M t).gradient y‖ ≤ C * ‖x - y‖) :
    Continuous (fun q : ℝ × H => (M q.1).gradient q.2) := by
  have hprox (x : H) : Continuous (fun t => (M t).prox x) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hupper : Tendsto (fun q => |r q / r t - 1| * ‖(M t).prox x - x‖) (𝓝 t) (𝓝 0) := by
      have hct : ContinuousAt (fun q => |r q / r t - 1| * ‖(M t).prox x - x‖) t :=
        (((hr.continuousAt.div_const (r t)).sub continuousAt_const).abs).mul continuousAt_const
      simpa [(M t).parameter_pos.ne'] using hct.tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun q => prox_parameter_comparison Φ (r t) (r q) (M t) (M q)
        (M t).parameter_pos (M q).parameter_pos x)
  have htime (x : H) : Continuous (fun t => (M t).gradient x) := by
    simp_rw [(M _).gradient_eq]
    exact (hr.inv₀ fun t => (M t).parameter_pos.ne').smul (continuous_const.sub (hprox x))
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hupper : Tendsto (fun w : ℝ × H => C * ‖w.2 - q.2‖ +
      ‖(M w.1).gradient q.2 - (M q.1).gradient q.2‖) (𝓝 q) (𝓝 0) := by
    have hct : Continuous (fun w : ℝ × H => C * ‖w.2 - q.2‖ +
        ‖(M w.1).gradient q.2 - (M q.1).gradient q.2‖) :=
      (continuous_const.mul ((continuous_snd.sub continuous_const).norm)).add
        ((((htime q.2).comp continuous_fst).sub continuous_const).norm)
    simpa using (hct.continuousAt (x := q)).tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun w => ?_)
  rw [show (M w.1).gradient w.2 - (M q.1).gradient q.2 =
      ((M w.1).gradient w.2 - (M w.1).gradient q.2) +
        ((M w.1).gradient q.2 - (M q.1).gradient q.2) by abel]
  exact (norm_add_le _ _).trans
    (add_le_add (hlip w.1 w.2 q.2) le_rfl)

/-- The global classical trajectory of (1.1) for a proper extended-real objective. -/
theorem regularized_inertial_gradient_global_solution_extended {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → EReal) (lam : ℝ → ℝ) (t₀ α : ℝ) (x₀ v₀ : H)
    (hproper : ERealFunction.IsProper Φ) (hlsc : LowerSemicontinuous Φ) (hconv : IsERealConvex Φ)
    (ht₀ : 0 < t₀) (hlamcont : ContinuousOn lam (Set.Ici t₀))
    (hlammono : MonotoneOn lam (Set.Ici t₀)) (hlampos : ∀ t ∈ Set.Ici t₀, 0 < lam t) :
    let M (t : Set.Ici t₀) : ExtendedMoreauData H Φ (lam t) :=
      Classical.choose (ExtendedMoreauData.exists_on_hilbert hproper hlsc hconv (hlampos t t.property))
    ∃! x : Set.Ici t₀ → H,
      ContDiffOn ℝ 2 (fun q : ℝ => x ⟨max q t₀, by simp⟩) (Set.Ici t₀) ∧
      SolvesRegularizedInertialGradient t₀ α Φ lam M x x₀ v₀ := by
  intro M
  let r (q : ℝ) := lam (max q t₀)
  let D (q : ℝ) : ExtendedMoreauData H Φ (r q) := M ⟨max q t₀, by simp⟩
  let C := (lam t₀)⁻¹
  have hr : Continuous r := hlamcont.comp_continuous (continuous_id.max continuous_const)
    (fun _ => by simp)
  have hC : 0 ≤ C := inv_nonneg.mpr (hlampos t₀ Set.self_mem_Ici).le
  have hlip (q : ℝ) (x y : H) : ‖(D q).gradient x - (D q).gradient y‖ ≤ C * ‖x - y‖ := by
    have h := (moreau_envelope_identities Φ (r q) (D q)).2.2.2.2 x y
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (inv_le_inv₀ (D q).parameter_pos (hlampos t₀ Set.self_mem_Ici)).mpr
      (hlammono Set.self_mem_Ici (by simp : max q t₀ ∈ Set.Ici t₀) (le_max_right q t₀))
  let G (q : ℝ × H) := (D q.1).gradient q.2
  have hG : Continuous G := moreau_gradient_joint_continuous_local Φ r hr D C hlip
  have hclamp (q : ℝ) (hq : q ∈ Set.Ici t₀) :
      (⟨max q t₀, by simp⟩ : Set.Ici t₀) = ⟨q, hq⟩ :=
    Subtype.ext (max_eq_left (show t₀ ≤ q from hq))
  have hG_eq (q : ℝ) (hq : t₀ ≤ q) (x : H) :
      G (q, x) = (M ⟨q, hq⟩).gradient x := by
    change (M ⟨max q t₀, _⟩).gradient x = _
    rw [hclamp q hq]
  let F (q : ℝ) (z : H × H) := (z.2, -(α / q) • z.2 - G (q, z.1))
  have hFcont : ContinuousOn (Function.uncurry F) (Set.Ici t₀ ×ˢ Set.univ) := by
    have ht : ContinuousOn (fun p : ℝ × (H × H) => -(α / p.1)) (Set.Ici t₀ ×ˢ Set.univ) :=
      (continuousOn_const.div continuous_fst.continuousOn
        (fun _ hp => (ht₀.trans_le hp.1).ne')).neg
    have hv : Continuous (fun p : ℝ × (H × H) => p.2.2) := continuous_snd.comp continuous_snd
    have hx : Continuous (fun p : ℝ × (H × H) => G (p.1, p.2.1)) :=
      hG.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact hv.continuousOn.prodMk ((ht.smul hv.continuousOn).sub hx.continuousOn)
  let B := |α| / t₀
  have hB : 0 ≤ B := div_nonneg (abs_nonneg _) ht₀.le
  let L := 1 + B + C
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hFlip (q : ℝ) (hq : q ∈ Set.Ici t₀) (z w : H × H) :
      ‖F q z - F q w‖ ≤ L * ‖z - w‖ := by
    have hqpos := ht₀.trans_le hq
    have hd : ‖-(α / q)‖ ≤ B := by
      rw [norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos hqpos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) ht₀ hq
    have hv : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
    have hx : ‖z.1 - w.1‖ ≤ ‖z - w‖ := norm_fst_le (z - w)
    change max ‖z.2 - w.2‖ ‖(-(α / q) • z.2 - G (q, z.1)) -
      (-(α / q) • w.2 - G (q, w.1))‖ ≤ L * ‖z - w‖
    have h₁ : ‖z - w‖ ≤ L * ‖z - w‖ := by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ L by dsimp [L]; linarith) (norm_nonneg (z - w))
    apply max_le (hv.trans h₁)
    rw [show (-(α / q) • z.2 - G (q, z.1)) - (-(α / q) • w.2 - G (q, w.1)) =
      -(α / q) • (z.2 - w.2) - (G (q, z.1) - G (q, w.1)) by module]
    have hvel : ‖-(α / q) • (z.2 - w.2)‖ ≤ B * ‖z - w‖ := by
      rw [norm_smul]
      exact mul_le_mul hd hv (norm_nonneg _) hB
    have hpos : ‖G (q, z.1) - G (q, w.1)‖ ≤ C * ‖z - w‖ :=
      (hlip q _ _).trans (mul_le_mul_of_nonneg_left hx hC)
    have hsum := (norm_sub_le _ _).trans (add_le_add hvel hpos)
    exact hsum.trans (by dsimp [L]; nlinarith only [norm_nonneg (z - w)])
  obtain ⟨u, ⟨hu₀, hucont, huC1, hud⟩, hu_unique⟩ :=
    cauchy_lipschitz_banach F t₀ hFcont L hL hFlip (x₀, v₀)
  let x (t : Set.Ici t₀) := (u t).1
  let U (q : ℝ) := u ⟨max q t₀, by simp⟩
  let X (q : ℝ) := (U q).1
  let V (q : ℝ) := (U q).2
  have hX (q : ℝ) (hq : t₀ ≤ q) : HasDerivWithinAt X (V q) (Set.Ici t₀) q := by
    have hd := (hud ⟨q, hq⟩).hasFDerivWithinAt.fst.hasDerivWithinAt
    simpa [F, X, V, U, max_eq_left hq] using hd
  have hXderiv : Set.EqOn (derivWithin X (Set.Ici t₀)) V (Set.Ici t₀) :=
    fun q hq => (hX q hq).derivWithin (uniqueDiffOn_Ici _ q hq)
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · change ContDiffOn ℝ (1 + 1) X (Set.Ici t₀)
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici _)]
    refine ⟨fun q hq => (hX q hq).differentiableWithinAt, by simp, ?_⟩
    exact huC1.snd.congr hXderiv
  · refine ⟨ht₀, congrArg Prod.fst hu₀, X, V, ?_, ?_, ?_⟩
    · intro t
      simp [X, U, x, hclamp (t : ℝ) t.property]
    · simpa [V, U] using congrArg Prod.snd hu₀
    · intro t
      have ht : t₀ ≤ (t : ℝ) := t.property
      have hd := (hud t).snd
      change HasDerivWithinAt V (-(α / (t : ℝ)) • (u t).2 - G (t, (u t).1))
        (Set.Ici t₀) t at hd
      refine ⟨hX t ht, _, hd, ?_⟩
      rw [hG_eq (t : ℝ) ht]
      simp only [V, U, x, max_eq_left ht]
      module
  · rintro y ⟨_, _, hy₀, Y, W, hY, hW₀, hsol⟩
    let v (t : Set.Ici t₀) := (y t, W t)
    let Q (q : ℝ) := (Y q, W q)
    let Qc (q : ℝ) := v ⟨max q t₀, by simp⟩
    have hrestrict (q : ℝ) (hq : q ∈ Set.Ici t₀) : Qc q = Q q := by
      change v ⟨max q t₀, _⟩ = Q q
      rw [hclamp q hq]
      exact congrArg (fun b => (b, W q)) (hY ⟨q, hq⟩).symm
    have hvd (t : Set.Ici t₀) : HasDerivWithinAt Qc (F t (v t)) (Set.Ici t₀) t := by
      obtain ⟨hy, a, hw, heq⟩ := hsol t
      have ha : a = ((F t (v t)).2) := by
        change a = -(α / (t : ℝ)) • W t - G (t, y t)
        rw [hG_eq (t : ℝ) t.property]
        calc
          a = (a + (α / (t : ℝ)) • W t + (M t).gradient (y t)) -
              (α / (t : ℝ)) • W t - (M t).gradient (y t) := by abel
          _ = _ := by rw [heq]; module
      rw [ha] at hw
      exact (hy.prodMk hw).congr_of_mem hrestrict t.property
    have hvc : ContinuousOn Qc (Set.Ici t₀) :=
      fun q hq => (hvd ⟨q, hq⟩).continuousWithinAt
    have hvc' : Continuous v := by
      have hc := hvc.restrict
      have he : ((Set.Ici t₀).restrict Qc) = v := by
        funext t
        change Qc t = v t
        simp [Qc, hclamp (t : ℝ) t.property]
      rwa [he] at hc
    have hFcomp : ContinuousOn (fun q : ℝ => F q (Qc q)) (Set.Ici t₀) :=
      hFcont.comp (continuousOn_id.prodMk hvc) (fun q hq => ⟨hq, Set.mem_univ _⟩)
    have hvC1 : ContDiffOn ℝ 1 Qc (Set.Ici t₀) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici _)]
      refine ⟨fun q hq => (hvd ⟨q, hq⟩).differentiableWithinAt, hFcomp.congr ?_⟩
      intro q hq
      have h := (hvd ⟨q, hq⟩).derivWithin (uniqueDiffOn_Ici _ q hq)
      simpa [Qc, hclamp q hq] using h
    have hv_eq := hu_unique v ⟨Prod.ext hy₀ hW₀, hvc', hvC1, hvd⟩
    exact funext fun t => congrArg (fun b : Set.Ici t₀ → H × H => (b t).1) hv_eq
