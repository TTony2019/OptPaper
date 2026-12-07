import Mathlib

set_option maxHeartbeats 2000000
namespace AttouchContinuousNewton

/-- A continuous function with a finite limit is bounded on the positive ray. -/
theorem bounded_on_ray_of_tendsto
    {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) (L : E)
    (hc : ContinuousOn g (Set.Ici 0)) (hl : Filter.Tendsto g Filter.atTop (nhds L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 ≤ t → ‖g t‖ ≤ C := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hl.norm.eventually_lt_const (lt_add_one ‖L‖))
  obtain ⟨B, hB, hBb⟩ := (isCompact_Icc.image_of_continuousOn
    (hc.mono (show Set.Icc (0:ℝ) (max N 0) ⊆ Set.Ici 0 from fun _ ht => ht.1))).isBounded.exists_pos_norm_le
  refine ⟨B + ‖L‖ + 1, by positivity, ?_⟩
  intro t ht
  by_cases hn : t ≤ max N 0
  · have hb := hBb (g t) ⟨t, ⟨ht, hn⟩, rfl⟩
    linarith [norm_nonneg L]
  · have hh := hN t ((le_max_left N 0).trans (le_of_not_ge hn))
    linarith

/-- Multiplication by a bounded continuous coefficient preserves integrability
on the ray. -/
theorem integrableOn_bounded_coefficient_mul
    (f g : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 0))
    (hb : ∃ C : ℝ, ∀ t, 0 ≤ t → ‖f t‖ ≤ C)
    (hg : MeasureTheory.IntegrableOn g (Set.Ici 0)) :
    MeasureTheory.IntegrableOn (fun t => f t * g t) (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := hb
  apply hg.bdd_mul (hc.aestronglyMeasurable measurableSet_Ici)
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
  exact hC t ht

/-- Integrability of the LG residual after scaling `R = ε² r`. The only
potential singular term is exactly the square-over-mass condition of Assumption 5. -/
theorem scaled_lg_residual_integrable
    (ε R R₁ R₂ φ : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (he : ContinuousOn ε (Set.Ici 0))
    (hR : ContinuousOn R (Set.Ici 0)) (hR₁ : ContinuousOn R₁ (Set.Ici 0))
    (hRp : ∀ t, 0 ≤ t → 0 < R t)
    (hel : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hRl : Filter.Tendsto R Filter.atTop (nhds L))
    (hR₁l : Filter.Tendsto R₁ Filter.atTop (nhds 0))
    (hR₁i : MeasureTheory.IntegrableOn R₁ (Set.Ici 0))
    (hR₂i : MeasureTheory.IntegrableOn R₂ (Set.Ici 0))
    (hei : MeasureTheory.IntegrableOn (deriv ε) (Set.Ici 0))
    (heei : MeasureTheory.IntegrableOn (deriv (deriv ε)) (Set.Ici 0))
    (hesi : MeasureTheory.IntegrableOn (fun t => (deriv ε t)^2 / ε t) (Set.Ici 0))
    (hφ : ∀ t, 0 ≤ t → φ t =
      ε t / (4 * (R t)^(3/2:ℝ)) * R₂ t -
      (5 * ε t / (16 * (R t)^(5/2:ℝ))) * (R₁ t)^2 +
      (1 / (4 * (R t)^(3/2:ℝ))) * (R₁ t * deriv ε t) -
      (1 / (2 * Real.sqrt (R t))) * deriv (deriv ε) t +
      (1 / (4 * Real.sqrt (R t))) * ((deriv ε t)^2 / ε t)) :
    MeasureTheory.IntegrableOn (fun t => |φ t|) (Set.Ici 0) := by
  have hRp3 : ContinuousOn (fun t => (R t)^(3/2:ℝ)) (Set.Ici 0) :=
    hR.rpow_const (fun t ht => Or.inl (hRp t ht).ne')
  have hRp5 : ContinuousOn (fun t => (R t)^(5/2:ℝ)) (Set.Ici 0) :=
    hR.rpow_const (fun t ht => Or.inl (hRp t ht).ne')
  have hRs : ContinuousOn (fun t => Real.sqrt (R t)) (Set.Ici 0) :=
    Real.continuous_sqrt.comp_continuousOn hR
  have hRl3 : Filter.Tendsto (fun t => (R t)^(3/2:ℝ)) Filter.atTop (nhds (L^(3/2:ℝ))) :=
    hRl.rpow_const (Or.inl hL.ne')
  have hRl5 : Filter.Tendsto (fun t => (R t)^(5/2:ℝ)) Filter.atTop (nhds (L^(5/2:ℝ))) :=
    hRl.rpow_const (Or.inl hL.ne')
  have hRls := hRl.sqrt
  have hcoeff : ∀ (f : ℝ → ℝ) (l : ℝ), ContinuousOn f (Set.Ici 0) →
      Filter.Tendsto f Filter.atTop (nhds l) →
      ∀ g, MeasureTheory.IntegrableOn g (Set.Ici 0) →
        MeasureTheory.IntegrableOn (fun t => f t * g t) (Set.Ici 0) := by
    intro f l hc hl g hg
    obtain ⟨C, _, hC⟩ := bounded_on_ray_of_tendsto f l hc hl
    exact integrableOn_bounded_coefficient_mul f g hc ⟨C, hC⟩ hg
  have hsq : MeasureTheory.IntegrableOn (fun t => (R₁ t)^2) (Set.Ici 0) := by
    have hh := hcoeff R₁ 0 hR₁ hR₁l R₁ hR₁i
    simpa only [pow_two] using hh
  have hcross : MeasureTheory.IntegrableOn (fun t => R₁ t * deriv ε t) (Set.Ici 0) :=
    hcoeff R₁ 0 hR₁ hR₁l (deriv ε) hei
  have h1 := hcoeff (fun t => ε t / (4 * (R t)^(3/2:ℝ)))
    (0 / (4 * L^(3/2:ℝ)))
    (he.div (continuousOn_const.mul hRp3) (fun t ht => by have hp := hRp t ht; positivity))
    (hel.div (tendsto_const_nhds.mul hRl3) (by positivity)) R₂ hR₂i
  have h2 := hcoeff (fun t => 5 * ε t / (16 * (R t)^(5/2:ℝ)))
    (5 * 0 / (16 * L^(5/2:ℝ)))
    ((continuousOn_const.mul he).div (continuousOn_const.mul hRp5) (fun t ht => by have hp := hRp t ht; positivity))
    ((tendsto_const_nhds.mul hel).div (tendsto_const_nhds.mul hRl5) (by positivity)) _ hsq
  have h3 := hcoeff (fun t => 1 / (4 * (R t)^(3/2:ℝ)))
    (1 / (4 * L^(3/2:ℝ)))
    (continuousOn_const.div (continuousOn_const.mul hRp3) (fun t ht => by have hp := hRp t ht; positivity))
    (tendsto_const_nhds.div (tendsto_const_nhds.mul hRl3) (by positivity)) _ hcross
  have h4 := hcoeff (fun t => 1 / (2 * Real.sqrt (R t)))
    (1 / (2 * Real.sqrt L))
    (continuousOn_const.div (continuousOn_const.mul hRs) (fun t ht => by have hp := hRp t ht; positivity))
    (tendsto_const_nhds.div (tendsto_const_nhds.mul hRls) (by positivity)) _ heei
  have h5 := hcoeff (fun t => 1 / (4 * Real.sqrt (R t)))
    (1 / (4 * Real.sqrt L))
    (continuousOn_const.div (continuousOn_const.mul hRs) (fun t ht => by have hp := hRp t ht; positivity))
    (tendsto_const_nhds.div (tendsto_const_nhds.mul hRls) (by positivity)) _ hesi
  apply (((h1.sub h2).add h3).sub h4 |>.add h5).abs.congr
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
  exact congrArg abs (hφ t ht).symm
/-- Exact algebraic scaling of the LG residual. -/
theorem scaled_lg_residual_identity
    (ε R r R₁ R₂ : ℝ → ℝ)
    (he : ContDiff ℝ 2 ε) (hR : ContDiff ℝ 2 R)
    (hR₁ : ∀ t, HasDerivAt R (R₁ t) t)
    (hR₂ : ∀ t, HasDerivAt R₁ (R₂ t) t)
    (hr : ∀ t, ε t ≠ 0 → r t = R t / (ε t)^2)
    (t : ℝ) (het : 0 < ε t) (hRt : 0 < R t) :
    (4 * r t * deriv (deriv r) t - 5 * (deriv r t)^2) /
        (16 * (r t)^(5/2:ℝ)) =
      ε t / (4 * (R t)^(3/2:ℝ)) * R₂ t -
      (5 * ε t / (16 * (R t)^(5/2:ℝ))) * (R₁ t)^2 +
      (1 / (4 * (R t)^(3/2:ℝ))) * (R₁ t * deriv ε t) -
      (1 / (2 * Real.sqrt (R t))) * deriv (deriv ε) t +
      (1 / (4 * Real.sqrt (R t))) * ((deriv ε t)^2 / ε t) := by
  have hfirst : ∀ u, ε u ≠ 0 → deriv r u =
      (R₁ u * ε u - 2 * R u * deriv ε u) / (ε u)^3 := by
    intro u heu
    have hev : ∀ᶠ s in nhds u, ε s ≠ 0 := he.continuous.continuousAt.eventually_ne heu
    have heq : r =ᶠ[nhds u] fun s => R s / (ε s)^2 := hev.mono (fun s hs => hr s hs)
    rw [heq.deriv_eq]
    have hh := (hR₁ u).div (((he.differentiable (by norm_num) u).hasDerivAt).pow 2)
      (pow_ne_zero 2 heu)
    change deriv (R / ε ^ 2) u = _
    rw [hh.deriv]
    simp only [Pi.pow_apply]
    field_simp [heu]
    ring
  have he' := (he.differentiable (by norm_num) t).hasDerivAt
  have he'' := ((ContDiff.deriv' (n := 1) he).differentiable (by norm_num) t).hasDerivAt
  have hev : ∀ᶠ s in nhds t, ε s ≠ 0 := he.continuous.continuousAt.eventually_ne het.ne'
  have heq : deriv r =ᶠ[nhds t] fun s =>
      (R₁ s * ε s - 2 * R s * deriv ε s) / (ε s)^3 := hev.mono (fun s hs => hfirst s hs)
  have hsecond : deriv (deriv r) t =
      (R₂ t * (ε t)^2 - 4 * R₁ t * deriv ε t * ε t -
        2 * R t * deriv (deriv ε) t * ε t + 6 * R t * (deriv ε t)^2) / (ε t)^4 := by
    rw [heq.deriv_eq]
    have hh := (((hR₂ t).mul he').sub
      ((((hasDerivAt_const t (2:ℝ)).mul (hR₁ t)).mul he''))).div (he'.pow 3)
      (pow_ne_zero 3 het.ne')
    convert hh.deriv using 1
    simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp [het.ne']
    ring
  have hrt : 0 < r t := by rw [hr t het.ne']; positivity
  have hsqrt : Real.sqrt (r t) = Real.sqrt (R t) / ε t := by
    rw [hr t het.ne', Real.sqrt_div hRt.le, Real.sqrt_sq_eq_abs, abs_of_pos het]
  have hp3 : (R t)^(3/2:ℝ) = R t * Real.sqrt (R t) := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hRt,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hp5 : (R t)^(5/2:ℝ) = (R t)^2 * Real.sqrt (R t) := by
    rw [show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add hRt,
      Real.rpow_two, ← Real.sqrt_eq_rpow]
  have hrp5 : (r t)^(5/2:ℝ) = (r t)^2 * Real.sqrt (r t) := by
    rw [show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add hrt,
      Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [hfirst t het.ne', hsecond, hp3, hp5, hrp5, hsqrt, hr t het.ne']
  field_simp [het.ne', hRt.ne', (Real.sqrt_pos.2 hRt).ne']
  ring
private theorem sqrt_phase_algebra (A e w S : ℝ) (he : e ≠ 0)
    (hS : 1 + S ≠ 0) (hsq : S^2 = 1 + e*w) :
    A / (2*e)*S - (A/e)/2 = A*w/4 - e*A*w^2/(4*(1+S)^2) := by
  field_simp [he, hS]
  linear_combination 2 * A * (2*(S+1)-e*w) * hsq

/-- Exact rationalization of the square root gives the second-order phase
expansion. The slow-variation condition is explicit; no Taylor remainder is
postulated. -/
theorem lg_slow_phase_expansion
    (α ε p r : ℝ → ℝ) (β lam : ℝ)
    (hαC : ContDiff ℝ 1 α) (hεC : ContDiff ℝ 1 ε)
    (hβ : 0 < β) (hlam : 0 < lam)
    (hαpos : ∀ t, 0 ≤ t → 0 ≤ α t) (hεpos : ∀ t, 0 ≤ t → 0 < ε t)
    (hrpos : ∀ t, 0 ≤ t → 0 < r t)
    (L : ℝ) (hL : 0 ≤ L)
    (hαlim : Filter.Tendsto α Filter.atTop (nhds L))
    (hαdlim : Filter.Tendsto (deriv α) Filter.atTop (nhds 0))
    (hεlim : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hεslow : Filter.Tendsto (fun t => deriv ε t / ε t) Filter.atTop (nhds 0))
    (hp : ∀ t, p t = (α t + β * lam) / ε t)
    (hr : ∀ t, r t = (p t)^2 / 4 + deriv p t / 2 - lam / ε t) :
    ∃ q : ℝ → ℝ, Filter.Tendsto (fun t => q t / ε t) Filter.atTop (nhds 0) ∧
      ∀ t, 0 ≤ t → Real.sqrt (r t) - p t / 2 =
        deriv p t / (2 * p t) - lam / (α t + β * lam) -
          lam^2 * ε t / (α t + β * lam)^3 + q t := by
  let A := fun t => α t + β * lam
  let w := fun t => (2 * deriv α t - 2 * A t * (deriv ε t / ε t) - 4 * lam) / (A t)^2
  let S := fun t => Real.sqrt (1 + ε t * w t)
  let q := fun t => ε t * (lam^2 / (A t)^3 - A t * (w t)^2 / (4 * (1 + S t)^2))
  have hApos : ∀ t, 0 ≤ t → 0 < A t := by
    intro t ht
    dsimp [A]
    exact add_pos_of_nonneg_of_pos (hαpos t ht) (mul_pos hβ hlam)
  have hA₀ : 0 < L + β * lam := add_pos_of_nonneg_of_pos hL (mul_pos hβ hlam)
  have hAlim : Filter.Tendsto A Filter.atTop (nhds (L + β * lam)) := hαlim.add_const _
  have hwlim : Filter.Tendsto w Filter.atTop (nhds (-4 * lam / (L + β * lam)^2)) := by
    have hh := (((hαdlim.const_mul 2).sub ((hAlim.const_mul 2).mul hεslow)).sub_const (4 * lam)).div
      (hAlim.pow 2) (pow_ne_zero 2 hA₀.ne')
    simpa [w] using hh
  have hSlim : Filter.Tendsto S Filter.atTop (nhds 1) := by
    have hh := ((hεlim.mul hwlim).const_add 1).sqrt
    simpa [S] using hh
  refine ⟨q, ?_, ?_⟩
  · have hlim := ((tendsto_const_nhds (x := lam^2)).div (hAlim.pow 3) (pow_ne_zero 3 hA₀.ne')).sub
      ((hAlim.mul (hwlim.pow 2)).div
        (((hSlim.const_add 1).pow 2).const_mul 4) (by norm_num))
    have hz : lam^2 / (L + β * lam)^3 -
        (L + β * lam) * (-4 * lam / (L + β * lam)^2)^2 / (4 * (1 + (1:ℝ))^2) = 0 := by
      field_simp
      ring
    rw [hz] at hlim
    apply hlim.congr'
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
    dsimp [q]
    field_simp [(hεpos t ht).ne']
  · intro t ht
    have he := hεpos t ht
    have ha := hApos t ht
    have hd : deriv p t = (deriv α t * ε t - A t * deriv ε t) / (ε t)^2 := by
      rw [show p = fun t => (α t + β * lam) / ε t from funext hp]
      exact (((hαC.differentiable (by norm_num) t).hasDerivAt.add_const (β * lam)).div
        (hεC.differentiable (by norm_num) t).hasDerivAt he.ne').deriv
    have hpt : p t = A t / ε t := hp t
    have hrw : r t = ((A t) / (2 * ε t))^2 * (1 + ε t * w t) := by
      rw [hr t, hpt, hd]
      dsimp [w]
      field_simp [he.ne', ha.ne']
      ring
    have harg : 0 < 1 + ε t * w t := by
      have h := hrpos t ht
      rw [hrw] at h
      exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (by positivity))).1 h
    have hSsq : (S t)^2 = 1 + ε t * w t := Real.sq_sqrt harg.le
    have hSp : 0 ≤ S t := Real.sqrt_nonneg _
    have hsqrt : Real.sqrt (r t) = A t / (2 * ε t) * S t := by
      rw [hrw, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
    have hratio : deriv p t / (2 * p t) - lam / A t = A t * w t / 4 := by
      rw [hd, hpt]
      dsimp [w]
      field_simp [he.ne', ha.ne']
      ring
    change Real.sqrt (r t) - p t / 2 =
      (deriv p t / (2 * p t) - lam / A t) - lam^2 * ε t / (A t)^3 + q t
    rw [hsqrt, hratio, hpt]
    change A t / (2 * ε t) * S t - (A t / ε t) / 2 = _
    have hh := sqrt_phase_algebra (A t) (ε t) (w t) (S t) he.ne'
      (by positivity) hSsq
    rw [hh]
    dsimp [q]
    ring

/-- Uniqueness for a continuous scalar second-order solution on the time ray,
allowing a one-sided acceleration at the initial endpoint. -/
theorem scalar_ray_zero_solution
    (r y v : ℝ → ℝ) (hr : ContinuousOn r (Set.Ici 0))
    (hy : ContinuousOn y (Set.Ici 0)) (hv : ContinuousOn v (Set.Ici 0))
    (hy0 : y 0 = 0) (hv0 : v 0 = 0)
    (hyd : ∀ t, 0 < t → HasDerivAt y (v t) t)
    (hvd : ∀ t, 0 < t → HasDerivAt v (r t * y t) t) :
    ∀ t, 0 ≤ t → y t = 0 := by
  let q := fun t => (y t, v t)
  let dq := fun t => (v t, r t * y t)
  have hqc : ContinuousOn q (Set.Ici 0) := hy.prodMk hv
  have hdqc : ContinuousOn dq (Set.Ici 0) := hv.prodMk (hr.mul hy)
  have hqd : ∀ t, 0 < t → HasDerivAt q (dq t) t := fun t ht =>
    (hyd t ht).prodMk (hvd t ht)
  have hq0 : q 0 = 0 := by simp [q, hy0, hv0]
  have hright : HasDerivWithinAt q (dq 0) (Set.Ici 0) 0 := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht => (hqd t ht).differentiableAt.differentiableWithinAt)
      ((hqc 0 (by simp)).mono Set.Ioi_subset_Ici_self) self_mem_nhdsWithin
    have hh := (hdqc 0 (by simp)).mono Set.Ioi_subset_Ici_self
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hqd t ht).deriv.symm
  intro t ht
  obtain ⟨K, hK, hKb⟩ := (isCompact_Icc.image_of_continuousOn
    (hr.mono (show Set.Icc (0:ℝ) t ⊆ Set.Ici 0 from fun _ ht => ht.1))).isBounded.exists_pos_norm_le
  have hbound : ∀ s ∈ Set.Icc 0 t, ‖dq s‖ ≤ (1 + K) * ‖q s‖ := by
    intro s hs
    have hrs := hKb (r s) ⟨s, hs, rfl⟩
    have hyb : |y s| ≤ ‖q s‖ := norm_fst_le (q s)
    have hvb : |v s| ≤ ‖q s‖ := norm_snd_le (q s)
    have hmul := mul_le_mul hrs hyb (abs_nonneg _) hK.le
    change |r s| * |y s| ≤ K * ‖q s‖ at hmul
    rw [Prod.norm_def]
    change max |v s| |r s * y s| ≤ _
    rw [abs_mul]
    apply max_le <;> nlinarith [norm_nonneg (q s)]
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ := 0) (K := 1 + K) (ε := 0) (hqc.mono Set.Icc_subset_Ici_self)
    (fun s hs => by
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst s; exact hright
      · exact (hqd s h).hasDerivWithinAt)
    (by rw [hq0]; simp) (fun s hs => by simpa only [add_zero] using hbound s ⟨hs.1, hs.2.le⟩) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at h
  have hzero := norm_le_zero_iff.1 h
  exact congrArg Prod.fst hzero

/-- Superposition from a nonvanishing initial Wronskian on the half-line. -/
theorem scalar_ray_basis_representation
    (r y z₁ z₂ : ℝ → ℝ) (hr : ContinuousOn r (Set.Ici 0))
    (hy : ContinuousOn y (Set.Ici 0)) (hz₁ : ContinuousOn z₁ (Set.Ici 0))
    (hz₂ : ContinuousOn z₂ (Set.Ici 0))
    (hdy : ContinuousOn (deriv y) (Set.Ici 0))
    (hdz₁ : ContinuousOn (deriv z₁) (Set.Ici 0)) (hdz₂ : ContinuousOn (deriv z₂) (Set.Ici 0))
    (hy' : ∀ t, 0 < t → HasDerivAt y (deriv y t) t)
    (hz₁' : ∀ t, 0 < t → HasDerivAt z₁ (deriv z₁ t) t)
    (hz₂' : ∀ t, 0 < t → HasDerivAt z₂ (deriv z₂ t) t)
    (hy'' : ∀ t, 0 < t → HasDerivAt (deriv y) (r t * y t) t)
    (hz₁'' : ∀ t, 0 < t → HasDerivAt (deriv z₁) (r t * z₁ t) t)
    (hz₂'' : ∀ t, 0 < t → HasDerivAt (deriv z₂) (r t * z₂ t) t)
    (hW : z₁ 0 * deriv z₂ 0 - deriv z₁ 0 * z₂ 0 ≠ 0) :
    ∃ A B : ℝ, ∀ t, 0 ≤ t → y t = A * z₁ t + B * z₂ t := by
  let W := z₁ 0 * deriv z₂ 0 - deriv z₁ 0 * z₂ 0
  let A := (y 0 * deriv z₂ 0 - deriv y 0 * z₂ 0) / W
  let B := (z₁ 0 * deriv y 0 - deriv z₁ 0 * y 0) / W
  let e := fun t => y t - (A * z₁ t + B * z₂ t)
  let v := fun t => deriv y t - (A * deriv z₁ t + B * deriv z₂ t)
  have he0 : e 0 = 0 := by
    dsimp [e, A, B]
    have hWn : W ≠ 0 := hW
    field_simp [hWn]
    dsimp [W]
    ring
  have hv0 : v 0 = 0 := by
    dsimp [v, A, B]
    have hWn : W ≠ 0 := hW
    field_simp [hWn]
    dsimp [W]
    ring
  have hec : ContinuousOn e (Set.Ici 0) := hy.sub ((hz₁.const_mul A).add (hz₂.const_mul B))
  have hvc : ContinuousOn v (Set.Ici 0) := hdy.sub ((hdz₁.const_mul A).add (hdz₂.const_mul B))
  have hed : ∀ t, 0 < t → HasDerivAt e (v t) t := fun t ht =>
    (hy' t ht).sub (((hz₁' t ht).const_mul A).add ((hz₂' t ht).const_mul B))
  have hvd : ∀ t, 0 < t → HasDerivAt v (r t * e t) t := by
    intro t ht
    convert (hy'' t ht).sub (((hz₁'' t ht).const_mul A).add ((hz₂'' t ht).const_mul B)) using 1
    dsimp [e]
    ring
  have hh := scalar_ray_zero_solution r e v hr hec hvc he0 hv0 hed hvd
  exact ⟨A, B, fun t ht => sub_eq_zero.mp (hh t ht)⟩
/-- Integrating the logarithmic derivative accounts exactly for the square-root
prefactor in formula (4.9). -/
theorem lg_logarithmic_integrating_factor
    (p : ℝ → ℝ) (hp : ContDiff ℝ 1 p)
    (hpos : ∀ t, 0 ≤ t → 0 < p t) :
    ∀ t, 0 ≤ t → Real.exp (∫ s in (0:ℝ)..t, deriv p s / (2 * p s)) =
      Real.sqrt (p t) / Real.sqrt (p 0) := by
  intro t ht
  have hc : ContinuousOn (fun s => deriv p s / (2 * p s)) (Set.Ici 0) :=
    (hp.continuous_deriv (by norm_num)).continuousOn.div
      (hp.continuous.continuousOn.const_mul 2) (fun s hs => by have h := hpos s hs; positivity)
  have hlog : ContinuousOn (fun s => Real.log (p s) / 2) (Set.Icc 0 t) :=
    ((hp.continuous.continuousOn.log (fun s hs => (hpos s hs.1).ne')).div_const 2)
  have hd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun s => Real.log (p s) / 2)
      (deriv p s / (2 * p s)) s := by
    intro s hs
    convert (((hp.differentiable (by norm_num) s).hasDerivAt.log (hpos s hs.1.le).ne').div_const 2) using 1 <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hlog hd
    (hc.mono Set.Icc_subset_Ici_self |>.intervalIntegrable_of_Icc ht)
  rw [hi, Real.exp_sub]
  have he : ∀ s, 0 ≤ s → Real.exp (Real.log (p s) / 2) = Real.sqrt (p s) := by
    intro s hs
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hpos s hs)]
    congr 1
    ring
  rw [he t ht, he 0 le_rfl]

/-- Algebraic conversion between exact modal phases and the usual slow/fast
prefactors. -/
theorem lg_modal_prefactor_conversion
    (p r Y₁ Y₂ x : ℝ → ℝ) (A B : ℝ)
    (hp : ContDiff ℝ 1 p) (hpos : ∀ t, 0 ≤ t → 0 < p t)
    (hr : Continuous r)
    (hrep : ∀ t, 0 ≤ t → x t =
      A * (r t)^(-1/4:ℝ) * Y₁ t * Real.exp (∫ s in (0:ℝ)..t, Real.sqrt (r s) - p s / 2) +
      B * (r t)^(-1/4:ℝ) * Y₂ t * Real.exp (∫ s in (0:ℝ)..t, -Real.sqrt (r s) - p s / 2)) :
    ∃ A' B' : ℝ, ∀ t, 0 ≤ t → x t =
      A' * (r t)^(-1/4:ℝ) * Real.sqrt (p t) * Y₁ t *
        Real.exp (∫ s in (0:ℝ)..t, Real.sqrt (r s) - p s / 2 - deriv p s / (2 * p s)) +
      B' * (r t)^(-1/4:ℝ) / Real.sqrt (p t) * Y₂ t *
        Real.exp (∫ s in (0:ℝ)..t, -Real.sqrt (r s) - p s / 2 + deriv p s / (2 * p s)) := by
  refine ⟨A / Real.sqrt (p 0), B * Real.sqrt (p 0), ?_⟩
  intro t ht
  have hc : ContinuousOn (fun s => deriv p s / (2 * p s)) (Set.Ici 0) :=
    (hp.continuous_deriv (by norm_num)).continuousOn.div
      (hp.continuous.continuousOn.const_mul 2) (fun s hs => by have h := hpos s hs; positivity)
  have hi : IntervalIntegrable (fun s => deriv p s / (2 * p s)) MeasureTheory.volume 0 t :=
    hc.mono Set.Icc_subset_Ici_self |>.intervalIntegrable_of_Icc ht
  have hslow : Continuous (fun s => Real.sqrt (r s) - p s / 2) :=
    (Real.continuous_sqrt.comp hr).sub (hp.continuous.div_const 2)
  have hfast : Continuous (fun s => -Real.sqrt (r s) - p s / 2) :=
    (Real.continuous_sqrt.comp hr).neg.sub (hp.continuous.div_const 2)
  rw [hrep t ht, intervalIntegral.integral_sub (hslow.intervalIntegrable 0 t) hi,
    intervalIntegral.integral_add (hfast.intervalIntegrable 0 t) hi, Real.exp_sub, Real.exp_add,
    lg_logarithmic_integrating_factor p hp hpos t ht]
  field_simp [(Real.sqrt_pos.2 (hpos 0 le_rfl)).ne', (Real.sqrt_pos.2 (hpos t ht)).ne']
  ring

end AttouchContinuousNewton
