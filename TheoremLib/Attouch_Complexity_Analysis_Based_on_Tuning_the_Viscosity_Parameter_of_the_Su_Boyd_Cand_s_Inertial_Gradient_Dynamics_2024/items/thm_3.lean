import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.thm_2
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_thm_3

namespace AttouchComplexity
open Filter
open scoped NNReal

/-- A uniform majorant obtained from the corrected comparison estimate.
`C2` is explicitly a constant upper bound for the initial-data remainder. -/
noncomputable def tuningBound (Lf C1 C2 C3 t α : ℝ) : ℝ :=
  Lf * (C1 * t / (α + 1) + C2 / (α + 1) ^ (1 / 2 : ℝ)) +
    2 * C3 * (α + 1) / t ^ 2

/-- Negative part of the derivative of the corrected majorant. -/
noncomputable def tuningCritical (Lf C1 C2 t α : ℝ) : ℝ :=
  Lf * (C1 * t / (α + 1) ^ 2 + C2 / (2 * (α + 1) ^ (3 / 2 : ℝ)))

private theorem inv_shift_rpow_hasDerivAt (p α : ℝ) (hα : -1 < α) :
    HasDerivAt (fun β : ℝ => 1 / (β + 1) ^ p)
      (-p / (α + 1) ^ (p + 1)) α := by
  have hu : 0 < α + 1 := by linarith
  have hp := ((hasDerivAt_id α).add_const 1).rpow_const
    (p := p) (Or.inl (ne_of_gt hu))
  have hp' : HasDerivAt (fun β : ℝ => (β + 1) ^ p)
      (p * (α + 1) ^ (p - 1)) α := by
    simpa only [id_eq, one_mul] using hp
  convert (hasDerivAt_const α (1 : ℝ)).div hp'
    (ne_of_gt (Real.rpow_pos_of_pos hu p)) using 1
  simp only [zero_mul, one_mul, zero_sub,
    Real.rpow_sub hu p 1, Real.rpow_add hu p 1, Real.rpow_one]
  field_simp [ne_of_gt hu, ne_of_gt (Real.rpow_pos_of_pos hu p)] <;> ring

/-- The corrected derivative includes every parameter dependence. -/
theorem tuningBound_hasDerivAt (Lf C1 C2 C3 t α : ℝ) (hα : -1 < α) :
    HasDerivAt (tuningBound Lf C1 C2 C3 t)
      (2 * C3 / t ^ 2 - tuningCritical Lf C1 C2 t α) α := by
  have hfirst := (inv_shift_rpow_hasDerivAt 1 α hα).const_mul (C1 * t)
  have hsecond := (inv_shift_rpow_hasDerivAt (1 / 2) α hα).const_mul C2
  have hlast := ((hasDerivAt_id α).add_const 1).const_mul (2 * C3 / t ^ 2)
  convert ((hfirst.add hsecond).const_mul Lf).add hlast using 1
  · funext β
    simp [tuningBound, Pi.add_apply, Real.rpow_one]
    ring
  · norm_num [tuningCritical]
    ring

/-- Strict decrease of the critical expression in the nondegenerate regime. -/
theorem tuningCritical_strictAnti (Lf C1 C2 t : ℝ)
    (hLf : 0 < Lf) (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (ht : 0 < t) :
    StrictAntiOn (tuningCritical Lf C1 C2 t) (Set.Ici (1 : ℝ)) := by
  intro a ha b hb hab
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  have ha0 : 0 < a + 1 := by linarith [ha]
  have hb0 : 0 < b + 1 := by linarith [hb]
  have hpow : (a + 1) ^ 2 < (b + 1) ^ 2 := by nlinarith
  have hfirst : C1 * t / (b + 1) ^ 2 < C1 * t / (a + 1) ^ 2 :=
    div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos ha0) hpow
  have hsecond : C2 / (2 * (b + 1) ^ (3 / 2 : ℝ)) ≤
      C2 / (2 * (a + 1) ^ (3 / 2 : ℝ)) := by
    apply div_le_div_of_nonneg_left hC2 (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact Real.rpow_le_rpow ha0.le (by linarith) (by norm_num)
  exact mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hfirst hsecond) hLf

/-- Corrected Theorem 4: a unique interior optimum of the explicit upper bound
exists for every time beyond a concrete sufficient threshold. The positivity
conditions specify the nondegenerate optimization regime. -/
theorem optimal_viscosity_parameter (Lf C1 C2 C3 t : ℝ)
    (hLf : 0 < Lf) (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (hC3 : 0 < C3)
    (ht : 1 < t) (hlarge : 8 * C3 / (Lf * C1) < t) :
    ∃ αbar : ℝ, 1 < αbar ∧
      tuningCritical Lf C1 C2 t αbar = 2 * C3 / t ^ 2 ∧
      StrictAntiOn (tuningBound Lf C1 C2 C3 t) (Set.Icc 1 αbar) ∧
      StrictMonoOn (tuningBound Lf C1 C2 C3 t) (Set.Ici αbar) ∧
      (∀ α, 1 ≤ α → tuningBound Lf C1 C2 C3 t αbar ≤ tuningBound Lf C1 C2 C3 t α) ∧
      (∀ α, 1 ≤ α → tuningBound Lf C1 C2 C3 t α =
        tuningBound Lf C1 C2 C3 t αbar → α = αbar) := by
  have ht0 : 0 < t := by linarith
  let c := 2 * C3 / t ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hanti := tuningCritical_strictAnti Lf C1 C2 t hLf hC1 hC2 ht0
  have hstart : c < tuningCritical Lf C1 C2 t 1 := by
    have hmain : 8 * C3 < t * (Lf * C1) := (div_lt_iff₀ (by positivity)).mp hlarge
    have ht2 : 1 < t ^ 2 := by nlinarith
    have hcsmall : c < Lf * C1 * t / 4 := by
      dsimp [c]
      apply (div_lt_iff₀ (sq_pos_of_pos ht0)).mpr
      nlinarith [mul_pos hLf hC1]
    have hsecond : 0 ≤ C2 / (2 * (1 + 1) ^ (3 / 2 : ℝ)) := by positivity
    dsimp [tuningCritical]
    norm_num only [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) ^ 2 = 4 by norm_num]
    nlinarith
  have hlim : Tendsto (tuningCritical Lf C1 C2 t) atTop (nhds 0) := by
    have hs : Tendsto (fun α : ℝ => α + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_id
    have h1 := ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hs).const_div_atTop (C1 * t)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hs
    have h2' := (h2.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop C2
    convert (h1.add h2').const_mul Lf using 1 <;> simp [tuningCritical]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hc))
  let R := max N 2
  have hR : 1 < R := by dsimp [R]; linarith [le_max_right N 2]
  have hright : tuningCritical Lf C1 C2 t R < c := hN R (le_max_left _ _)
  have hcont : ContinuousOn (tuningCritical Lf C1 C2 t) (Set.Icc 1 R) := by
    intro α hα
    have hα0 : 0 < α + 1 := by linarith [hα.1]
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun β : ℝ => Lf * (C1 * t / (β + 1) ^ 2 +
      C2 / (2 * (β + 1) ^ (3 / 2 : ℝ)))) α
    fun_prop (disch := positivity)
  obtain ⟨abar, hab, heq⟩ := intermediate_value_Icc' hR.le hcont ⟨hright.le, hstart.le⟩
  have habar : 1 < abar := by
    have hh := hab.1
    by_contra hn
    have he : abar = 1 := le_antisymm (le_of_not_gt hn) hh
    rw [he] at heq
    linarith
  have hanti_g : StrictAntiOn (tuningBound Lf C1 C2 C3 t) (Set.Icc 1 abar) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro α hα
      exact (tuningBound_hasDerivAt Lf C1 C2 C3 t α (by linarith [hα.1])).continuousAt.continuousWithinAt
    · intro α hα
      have hα' : 1 < α ∧ α < abar := by simpa only [interior_Icc, Set.mem_Ioo] using hα
      rw [(tuningBound_hasDerivAt Lf C1 C2 C3 t α (by linarith [hα'.1])).deriv]
      have hh := hanti (show α ∈ Set.Ici 1 from hα'.1.le) hab.1 hα'.2
      linarith
  have hmono_g : StrictMonoOn (tuningBound Lf C1 C2 C3 t) (Set.Ici abar) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro α hα
      exact (tuningBound_hasDerivAt Lf C1 C2 C3 t α (by change abar ≤ α at hα; linarith)).continuousAt.continuousWithinAt
    · intro α hα
      have hα' : abar < α := by simpa only [interior_Ici, Set.mem_Ioi] using hα
      rw [(tuningBound_hasDerivAt Lf C1 C2 C3 t α (by linarith [habar, hα'])).deriv]
      have hh := hanti hab.1 (show α ∈ Set.Ici 1 by change 1 ≤ α; linarith) hα'
      linarith
  refine ⟨abar, habar, heq, hanti_g, hmono_g, ?_, ?_⟩
  · intro α hα
    by_cases hle : α ≤ abar
    · exact hanti_g.antitoneOn ⟨hα, hle⟩ ⟨habar.le, le_rfl⟩ hle
    · exact hmono_g.monotoneOn (show abar ∈ Set.Ici abar from (show abar ≤ abar from le_rfl)) (show α ∈ Set.Ici abar from (lt_of_not_ge hle).le) (lt_of_not_ge hle).le
  · intro α hα he
    rcases lt_trichotomy α abar with hlt | heq | hgt
    · have hh := hanti_g ⟨hα, hlt.le⟩ ⟨habar.le, le_rfl⟩ hlt
      linarith
    · exact heq
    · have hh := hmono_g (show abar ∈ Set.Ici abar from (show abar ≤ abar from le_rfl)) (show α ∈ Set.Ici abar from hgt.le) hgt
      linarith

/-- The corrected trajectory comparison implies a uniform scalar majorant.
The initial-data coefficient is bounded at alpha >= 1 before optimizing; this
constant majorant is distinct from the parameter-dependent printed coefficient. -/
theorem comparison_bound_le_tuning (C D n t0 t α : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hn : 0 ≤ n) (ht0 : 0 ≤ t0)
    (ht : 0 ≤ t) (hα : 1 ≤ α) :
    4 * Real.sqrt (2 * C * (t ^ 2 / (2 * (α + 1)))) / (α + 1) +
      4 * Real.sqrt (3 * C * (t ^ 2 / (2 * (α + 1))) / (α + 1)) +
      t0 / Real.sqrt (α + 1) * Real.sqrt
        (D + 2 * Real.sqrt 2 * n / Real.sqrt (α + 1) * Real.sqrt D) ≤
    (4 * Real.sqrt C + 4 * Real.sqrt (3 * C / 2)) * t / (α + 1) +
      (t0 * Real.sqrt (D + 2 * n * Real.sqrt D)) / (α + 1) ^ (1 / 2 : ℝ) := by
  have hA : 0 < α + 1 := by linarith
  have hroot : Real.sqrt (2 * C * (t ^ 2 / (2 * (α + 1)))) ≤ Real.sqrt C * t := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt hC]
      have hdiv : t ^ 2 / (α + 1) ≤ t ^ 2 :=
        (div_le_self (sq_nonneg _) (by linarith))
      have hh := mul_le_mul_of_nonneg_left hdiv hC
      convert hh using 1 <;> field_simp <;> ring
  have hsecond : Real.sqrt (3 * C * (t ^ 2 / (2 * (α + 1))) / (α + 1)) =
      Real.sqrt (3 * C / 2) * t / (α + 1) := by
    rw [show 3 * C * (t ^ 2 / (2 * (α + 1))) / (α + 1) =
        (3 * C / 2) * (t / (α + 1)) ^ 2 by field_simp <;> ring,
      Real.sqrt_mul (by positivity : 0 ≤ 3 * C / 2), Real.sqrt_sq (by positivity)]
    ring
  have hsqrta : Real.sqrt 2 ≤ Real.sqrt (α + 1) := Real.sqrt_le_sqrt (by linarith)
  have hcoef : 2 * Real.sqrt 2 * n / Real.sqrt (α + 1) ≤ 2 * n := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hA)).mpr
    nlinarith
  have hrem : t0 / Real.sqrt (α + 1) * Real.sqrt
      (D + 2 * Real.sqrt 2 * n / Real.sqrt (α + 1) * Real.sqrt D) ≤
      t0 * Real.sqrt (D + 2 * n * Real.sqrt D) / (α + 1) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hh := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add_left (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg D)) D))
      (show 0 ≤ t0 / Real.sqrt (α + 1) by positivity)
    convert hh using 1 <;> ring
  have hfirst := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hroot
    (show (0 : ℝ) ≤ 4 by norm_num)) hA.le
  rw [hsecond]
  convert add_le_add (add_le_add hfirst (le_refl (4 * (Real.sqrt (3 * C / 2) * t / (α + 1))))) hrem using 1 <;> ring

/-- Objective bound following from the corrected Theorem 3. Lipschitz continuity
is needed only on a set containing the two compared trajectory points. -/
theorem objective_value_tuning_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : AVDProblem H) (S : Set H) (x0 x1 : H) (t0 t α : ℝ)
    (Y W Q y vy : ℝ → H) (B : Set H) (Lf : ℝ≥0)
    (hS : S.Nonempty) (hmin : ∀ z, z ∈ S ↔ P.f z = sInf (Set.range P.f))
    (hconvex : ConvexOn ℝ Set.univ P.f) (hbelow : BddBelow (Set.range P.f))
    (hα : 1 < α) (ht : t0 ≤ t)
    (htraj : IsRescaledAVDTrajectory P α t0 Y W Q)
    (hdata : Y (t0 ^ 2 / (2 * (α + 1))) = x0 ∧
      W (t0 ^ 2 / (2 * (α + 1))) = ((α + 1) / t0) • x1)
    (hflow : IsSteepestDescentTrajectory P x0 y vy)
    (hgradcont : ContinuousOn (fun u => P.grad (Y u)) (Set.Ici (t0 ^ 2 / (2 * (α + 1)))))
    (hvy : ContinuousOn vy (Set.Ici 0))
    (hLf : LipschitzOnWith Lf P.f B)
    (hYB : Y (t ^ 2 / (2 * (α + 1))) ∈ B)
    (hyB : y (t ^ 2 / (2 * (α + 1))) ∈ B) :
    let C := (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f)
    let D := P.f x0 - sInf (Set.range P.f)
    let C1 := 4 * Real.sqrt C + 4 * Real.sqrt (3 * C / 2)
    let C2 := t0 * Real.sqrt (D + 2 * ‖x1‖ * Real.sqrt D)
    let C3 := (1 / 2 : ℝ) * Metric.infDist x0 S ^ 2
    |P.f (Y (t ^ 2 / (2 * (α + 1)))) - sInf (Set.range P.f)| ≤
      tuningBound Lf C1 C2 C3 t α := by
  dsimp only
  have ht0 : 0 < t0 := htraj.2.1
  have htpos : 0 < t := ht0.trans_le ht
  have hA : 0 < α + 1 := by linarith
  let s := t ^ 2 / (2 * (α + 1))
  have hs : 0 < s := by dsimp [s]; positivity
  have hstart : t0 ^ 2 / (2 * (α + 1)) ≤ s := by dsimp [s]; gcongr
  have hext : extendedRescaledTrajectory x0 α t0 Y s = Y s := by
    rw [extendedRescaledTrajectory]
    split_ifs with hle
    · have heq : s = t0 ^ 2 / (2 * (α + 1)) := le_antisymm hle hstart
      rw [heq, hdata.1]
    · rfl
  have hc := (quantitative_rescaled_avd_comparison P t0 α s x0 x1 Y W Q y vy
    hconvex hbelow hα hs htraj hdata hflow hgradcont hvy).1
  rw [hext] at hc
  have hD : 0 ≤ P.f x0 - sInf (Set.range P.f) :=
    sub_nonneg.mpr (csInf_le hbelow ⟨x0, rfl⟩)
  have hC : 0 ≤ (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f) := by
    nlinarith [sq_nonneg ‖x1‖]
  have hb := comparison_bound_le_tuning _ _ ‖x1‖ t0 t α hC hD (norm_nonneg _) ht0.le htpos.le hα.le
  have hlip := hLf.norm_sub_le hYB hyB
  rw [Real.norm_eq_abs] at hlip
  have hvalue := gradient_flow_value_estimate P S x0 y vy hS hmin hbelow hconvex hflow s hs
  have hgap : 0 ≤ P.f (Y s) - sInf (Set.range P.f) :=
    sub_nonneg.mpr (csInf_le hbelow ⟨Y s, rfl⟩)
  rw [abs_of_nonneg hgap]
  have hflowterm : Metric.infDist x0 S ^ 2 / (2 * s) =
      2 * ((1 / 2 : ℝ) * Metric.infDist x0 S ^ 2) * (α + 1) / t ^ 2 := by
    dsimp [s]
    field_simp
    <;> ring
  rw [hflowterm] at hvalue
  have hcmp := hc.trans hb
  have hscaled := mul_le_mul_of_nonneg_left hcmp Lf.coe_nonneg
  have hdecomp : P.f (Y s) - sInf (Set.range P.f) ≤
      (Lf : ℝ) * ‖Y s - y s‖ + (P.f (y s) - sInf (Set.range P.f)) := by
    have hh := le_abs_self (P.f (Y s) - P.f (y s))
    linarith
  dsimp [tuningBound]
  linarith

/-- When the distance term vanishes but the decreasing contribution is positive,
there is no finite optimal damping. This explains the nondegenerate regime. -/
theorem tuningBound_strictAnti_of_zero_distance (Lf C1 C2 t : ℝ)
    (hLf : 0 < Lf) (hC1 : 0 < C1) (hC2 : 0 ≤ C2) (ht : 0 < t) :
    StrictAntiOn (tuningBound Lf C1 C2 0 t) (Set.Ici (1 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro α hα
    have hα0 : -1 < α := by change 1 ≤ α at hα; linarith
    exact (tuningBound_hasDerivAt Lf C1 C2 0 t α hα0).continuousAt.continuousWithinAt
  · intro α hα
    have hα0 : 0 < α + 1 := by
      have hh : 1 < α := by simpa only [interior_Ici, Set.mem_Ioi] using hα
      linarith
    rw [(tuningBound_hasDerivAt Lf C1 C2 0 t α (by linarith)).deriv]
    dsimp [tuningCritical]
    have hphi : 0 < Lf * (C1 * t / (α + 1) ^ 2 + C2 / (2 * (α + 1) ^ (3 / 2 : ℝ))) := by positivity
    simpa only [mul_zero, zero_mul, zero_div, zero_sub, neg_lt_zero] using hphi

/-- For nonminimal initial data the constants of the corrected objective
majorant are nondegenerate. This condition is explicit, unlike the printed
argument's unqualified division by the distance term. -/
theorem tuning_data_positive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (S : Set H) (x0 x1 : H) (t0 : ℝ)
    (hf : Continuous P.f) (hS : S.Nonempty)
    (hmin : ∀ z, z ∈ S ↔ P.f z = sInf (Set.range P.f))
    (hbelow : BddBelow (Set.range P.f)) (hnotmin : x0 ∉ S) (ht0 : 0 ≤ t0) :
    let C := (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f)
    let D := P.f x0 - sInf (Set.range P.f)
    0 < 4 * Real.sqrt C + 4 * Real.sqrt (3 * C / 2) ∧
    0 ≤ t0 * Real.sqrt (D + 2 * ‖x1‖ * Real.sqrt D) ∧
    0 < (1 / 2 : ℝ) * Metric.infDist x0 S ^ 2 := by
  dsimp only
  have hD : 0 < P.f x0 - sInf (Set.range P.f) := by
    have hle := csInf_le hbelow ⟨x0, rfl⟩
    have hne : P.f x0 ≠ sInf (Set.range P.f) := fun h => hnotmin ((hmin x0).mpr h)
    exact sub_pos.mpr (lt_of_le_of_ne hle (Ne.symm hne))
  have hC : 0 < (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f) := by
    nlinarith [sq_nonneg ‖x1‖]
  have hclosed : IsClosed S := by
    have heq : S = {z | P.f z = sInf (Set.range P.f)} := Set.ext hmin
    rw [heq]
    exact isClosed_eq hf continuous_const
  have hd : 0 < Metric.infDist x0 S := (hclosed.notMem_iff_infDist_pos hS).mp hnotmin
  exact ⟨by positivity, by positivity, by positivity⟩

/-- A corrected version of the paper's optimization conclusion: use the
proved uniform majorant, distinguish nonminimal initial data, and quantify the
large-time threshold. The local Lipschitz set contains both trajectories. -/
theorem corrected_optimal_viscosity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : AVDProblem H) (S : Set H) (x0 x1 : H) (t0 : ℝ)
    (Y W Q : ℝ → ℝ → H) (y vy : ℝ → H) (B : Set H) (Lf : ℝ≥0)
    (hS : S.Nonempty) (hmin : ∀ z, z ∈ S ↔ P.f z = sInf (Set.range P.f))
    (hconvex : ConvexOn ℝ Set.univ P.f) (hbelow : BddBelow (Set.range P.f))
    (hnotmin : x0 ∉ S) (hLfpos : 0 < (Lf : ℝ))
    (htraj : ∀ α, 1 < α → IsRescaledAVDTrajectory P α t0 (Y α) (W α) (Q α))
    (hdata : ∀ α, 1 < α → Y α (t0 ^ 2 / (2 * (α + 1))) = x0 ∧
      W α (t0 ^ 2 / (2 * (α + 1))) = ((α + 1) / t0) • x1)
    (hflow : IsSteepestDescentTrajectory P x0 y vy)
    (hgradcont : ∀ α, 1 < α → ContinuousOn (fun u => P.grad (Y α u))
      (Set.Ici (t0 ^ 2 / (2 * (α + 1)))))
    (hvy : ContinuousOn vy (Set.Ici 0)) (hLf : LipschitzOnWith Lf P.f B)
    (hYB : ∀ α, 1 < α → ∀ t, t0 ≤ t → Y α (t ^ 2 / (2 * (α + 1))) ∈ B)
    (hyB : ∀ s, 0 ≤ s → y s ∈ B) :
    let C := (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f)
    let D := P.f x0 - sInf (Set.range P.f)
    let C1 := 4 * Real.sqrt C + 4 * Real.sqrt (3 * C / 2)
    let C2 := t0 * Real.sqrt (D + 2 * ‖x1‖ * Real.sqrt D)
    let C3 := (1 / 2 : ℝ) * Metric.infDist x0 S ^ 2
    ∃ tbar : ℝ, t0 ≤ tbar ∧ ∀ t, tbar ≤ t →
      (∀ α, 1 < α → |P.f (Y α (t ^ 2 / (2 * (α + 1)))) - sInf (Set.range P.f)| ≤
        tuningBound Lf C1 C2 C3 t α) ∧
      ∃ αbar : ℝ, 1 < αbar ∧
        tuningCritical Lf C1 C2 t αbar = 2 * C3 / t ^ 2 ∧
        StrictAntiOn (tuningBound Lf C1 C2 C3 t) (Set.Icc 1 αbar) ∧
        StrictMonoOn (tuningBound Lf C1 C2 C3 t) (Set.Ici αbar) ∧
        (∀ α, 1 ≤ α → tuningBound Lf C1 C2 C3 t αbar ≤ tuningBound Lf C1 C2 C3 t α) ∧
        (∀ α, 1 ≤ α → tuningBound Lf C1 C2 C3 t α =
          tuningBound Lf C1 C2 C3 t αbar → α = αbar) := by
  dsimp only
  let C := (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f)
  let C1 := 4 * Real.sqrt C + 4 * Real.sqrt (3 * C / 2)
  let C2 := t0 * Real.sqrt (P.f x0 - sInf (Set.range P.f) +
    2 * ‖x1‖ * Real.sqrt (P.f x0 - sInf (Set.range P.f)))
  let C3 := (1 / 2 : ℝ) * Metric.infDist x0 S ^ 2
  have ht0 : 0 < t0 := (htraj 2 (by norm_num)).2.1
  obtain ⟨hC1, hC2, hC3⟩ := tuning_data_positive P S x0 x1 t0 hflow.1.1.continuous
    hS hmin hbelow hnotmin ht0.le
  let tbar := max t0 (max 1 (8 * C3 / ((Lf : ℝ) * C1))) + 1
  have htbar : t0 ≤ tbar := by dsimp [tbar]; linarith [le_max_left t0 (max 1 (8 * C3 / ((Lf : ℝ) * C1)))]
  refine ⟨tbar, htbar, ?_⟩
  intro t ht
  have htlarge : 1 < t := by dsimp [tbar] at ht; linarith [le_max_right t0 (max 1 (8 * C3 / ((Lf : ℝ) * C1))), le_max_left (1 : ℝ) (8 * C3 / ((Lf : ℝ) * C1))]
  have hthreshold : 8 * C3 / ((Lf : ℝ) * C1) < t := by
    dsimp [tbar] at ht
    linarith [le_max_right t0 (max 1 (8 * C3 / ((Lf : ℝ) * C1))), le_max_right (1 : ℝ) (8 * C3 / ((Lf : ℝ) * C1))]
  constructor
  · intro α hα
    exact objective_value_tuning_bound P S x0 x1 t0 t α (Y α) (W α) (Q α) y vy B Lf
      hS hmin hconvex hbelow hα (htbar.trans ht) (htraj α hα) (hdata α hα)
      hflow (hgradcont α hα) hvy hLf (hYB α hα t (htbar.trans ht))
      (hyB _ (by
        have hA : 0 < α + 1 := by linarith
        positivity))
  · exact optimal_viscosity_parameter Lf C1 C2 C3 t hLfpos hC1 hC2 hC3 htlarge hthreshold

/-- The sharper corrected envelope, retaining the actual parameter-dependent
initial-data coefficient. Its optimizer equation must use the product rule. -/
noncomputable def sharpTuningBound (Lf Cfast Cslow C3 t α : ℝ) (C2 : ℝ → ℝ) : ℝ :=
  Lf * (Cfast * t / (α + 1) ^ (3 / 2 : ℝ) + Cslow * t / (α + 1) +
    C2 α / (α + 1) ^ (1 / 2 : ℝ)) + 2 * C3 * (α + 1) / t ^ 2

/-- Exact differentiation of the sharper envelope, including the missing term. -/
theorem sharpTuningBound_hasDerivAt (Lf Cfast Cslow C3 t α d : ℝ) (C2 : ℝ → ℝ)
    (hα : -1 < α) (hC2 : HasDerivAt C2 d α) :
    HasDerivAt (fun β => sharpTuningBound Lf Cfast Cslow C3 t β C2)
      (2 * C3 / t ^ 2 - Lf *
        (3 * Cfast * t / (2 * (α + 1) ^ (5 / 2 : ℝ)) +
          Cslow * t / (α + 1) ^ 2 + C2 α / (2 * (α + 1) ^ (3 / 2 : ℝ))) +
        Lf * d / (α + 1) ^ (1 / 2 : ℝ)) α := by
  have hfast := (inv_shift_rpow_hasDerivAt (3 / 2) α hα).const_mul (Cfast * t)
  have hslow := (inv_shift_rpow_hasDerivAt 1 α hα).const_mul (Cslow * t)
  have hrem := hC2.mul (inv_shift_rpow_hasDerivAt (1 / 2) α hα)
  have hlin := ((hasDerivAt_id α).add_const 1).const_mul (2 * C3 / t ^ 2)
  convert (((hfast.add hslow).add hrem).const_mul Lf).add hlin using 1
  · funext β
    simp only [sharpTuningBound, Pi.add_apply, Pi.mul_apply, Real.rpow_one, id_eq]
    ring
  · norm_num
    ring

theorem initial_data_coefficient_hasDerivAt (Δ k t0 α : ℝ)
    (hΔ : 0 < Δ) (hk : 0 ≤ k) (hα : 1 < α) :
    HasDerivAt (fun β : ℝ => t0 * Real.sqrt (Δ + k / Real.sqrt (β + 1)))
      (-t0 * k / (4 * Real.sqrt (Δ + k / Real.sqrt (α + 1)) *
        (α + 1) ^ (3 / 2 : ℝ))) α := by
  have hu : 0 < α + 1 := by linarith
  have hr : 0 < Δ + k / Real.sqrt (α + 1) :=
    add_pos_of_pos_of_nonneg hΔ (div_nonneg hk (Real.sqrt_nonneg _))
  have hi := (inv_shift_rpow_hasDerivAt (1 / 2) α (by linarith)).const_mul k
  have hi' : HasDerivAt (fun β : ℝ => Δ + k / Real.sqrt (β + 1))
      (k * (-(1 / 2) / (α + 1) ^ ((1 / 2 : ℝ) + 1))) α := by
    simpa only [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_one, one_mul] using hi.const_add Δ
  convert (hi'.sqrt (ne_of_gt hr)).const_mul t0 using 1 <;> norm_num <;> ring


end AttouchComplexity
