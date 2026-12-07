import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.lem_1

/-- A scalar trajectory with integrable velocity has a limit at `+∞`.  This is
the analytic last step once the flat-bottom argument has established finite
length. -/
theorem tendsto_of_integrable_velocity (x v : ℝ → ℝ)
    (hvelocity : ∀ t, HasDerivAt x (v t) t)
    (hintegrable : MeasureTheory.IntegrableOn v (Set.Ioi 0)) :
    ∃ l, Filter.Tendsto x Filter.atTop (nhds l) := by
  refine ⟨Filter.atTop.limUnder x, ?_⟩
  exact MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t _ => hvelocity t) hintegrable

/-- An eventual visit to a closed interval forces the limit of a convergent
trajectory to lie in that interval. -/
theorem limit_mem_Icc_of_eventually_mem (x : ℝ → ℝ) (a b l : ℝ)
    (hlimit : Filter.Tendsto x Filter.atTop (nhds l))
    (htail : ∀ᶠ t in Filter.atTop, x t ∈ Set.Icc a b) : l ∈ Set.Icc a b := by
  exact isClosed_Icc.mem_of_tendsto hlimit htail

/-- The generated header without `a < b` is false: the fixed solution at
`b` cannot have a limit in the empty interval `[a, b]` when `b < a`. -/
theorem strong_damping_current_header_counterexample :
    ¬ (∀ (p a b : ℝ), (2 ≤ p ∧ p < 3) → ∀ (x v : ℝ → ℝ),
      (∀ t, deriv v t + |v t| ^ (p - 2) * v t + (x t - a) * (x t - b) = 0) →
      (∀ t, HasDerivAt x (v t) t) → (∀ t, HasDerivAt v (deriv v t) t) →
      ∃ l ∈ Set.Icc a b, Filter.Tendsto x Filter.atTop (nhds l)) := by
  intro h
  have hsystem : ∀ t, deriv (fun _ : ℝ => (0 : ℝ)) t + |(0 : ℝ)| ^ ((2 : ℝ) - 2) * 0 +
      (0 - 1) * (0 - 0) = 0 := by
    intro t
    simp
  have hvelocity : ∀ t, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := fun t =>
    hasDerivAt_const (x := t) (c := (0 : ℝ))
  have hacceleration : ∀ t, HasDerivAt (fun _ : ℝ => (0 : ℝ))
      (deriv (fun _ : ℝ => (0 : ℝ)) t) t := by
    intro t
    simpa using (hasDerivAt_const (x := t) (c := (0 : ℝ)))
  obtain ⟨l, hl, _⟩ := h 2 1 0 (by norm_num) (fun _ => 0) (fun _ => 0)
    hsystem hvelocity hacceleration
  linarith [hl.1, hl.2]

/-- A finite-length scalar trajectory which eventually remains in the
minimizer interval converges to a point of that interval. -/
theorem strong_damping_converges_of_integrable_velocity (a b : ℝ) (x v : ℝ → ℝ)
    (hvelocity : ∀ t, HasDerivAt x (v t) t)
    (hintegrable : MeasureTheory.IntegrableOn v (Set.Ioi 0))
    (htail : ∀ᶠ t in Filter.atTop, x t ∈ Set.Icc a b) :
    ∃ l ∈ Set.Icc a b, Filter.Tendsto x Filter.atTop (nhds l) := by
  obtain ⟨l, hlimit⟩ := tendsto_of_integrable_velocity x v hvelocity hintegrable
  exact ⟨l, limit_mem_Icc_of_eventually_mem x a b l hlimit htail, hlimit⟩

/-- On an upward crossing of the flat part of the objective, the available
displacement is bounded in terms of the entry speed. -/
private theorem strong_damping_flat_displacement (p s t : ℝ) (hp : p < 3) (hst : s < t)
    (x v : ℝ → ℝ) (hx : ∀ r, HasDerivAt x (v r) r) (hv : Differentiable ℝ v)
    (hpos : ∀ r ∈ Set.Ioo s t, 0 < v r)
    (hflat : ∀ r ∈ Set.Ioo s t, deriv v r + |v r| ^ (p - 2) * v r = 0) :
    x t - x s ≤ (v s) ^ (3 - p) / (3 - p) := by
  let q : ℝ := 3 - p
  have hq : 0 < q := sub_pos.mpr hp
  let X : ℝ → ℝ := fun r ↦ x r + (v r) ^ q / q
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun r ↦ (hx r).continuousAt
  have hc : Continuous X :=
    hxc.add ((hv.continuous.rpow_const (fun _ ↦ Or.inr hq.le)).div_const q)
  have hd (r : ℝ) (hr : r ∈ Set.Ioo s t) : HasDerivAt X 0 r := by
    have hvr := hpos r hr
    have hvd : deriv v r = -(v r ^ (p - 2) * v r) := by
      have hh := hflat r hr
      rw [abs_of_pos hvr] at hh
      linarith
    have hrpow := (Real.hasDerivAt_rpow_const (p := q) (Or.inl hvr.ne')).comp r
      (hv r).hasDerivAt
    have hpow : v r ^ (q - 1) * v r ^ (p - 2) = 1 := by
      rw [← Real.rpow_add hvr, show q - 1 + (p - 2) = 0 by dsimp [q]; ring, Real.rpow_zero]
    convert (hx r).add (hrpow.div_const q) using 1
    rw [hvd]
    calc
      0 = v r - v r * (v r ^ (q - 1) * v r ^ (p - 2)) := by rw [hpow, mul_one, sub_self]
      _ = _ := by field_simp [hq.ne']; ring
  have hanti : AntitoneOn X (Set.Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t) hc.continuousOn
    · intro r hr
      rw [interior_Icc] at hr
      exact (hd r hr).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hd r hr).deriv]
  have hbound : X t ≤ X s := hanti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
  have hclosed : IsClosed {r : ℝ | 0 ≤ v r} := isClosed_le continuous_const hv.continuous
  have hclosed_nonneg := closure_minimal (fun r hr ↦ (hpos r hr).le) hclosed
  rw [closure_Ioo hst.ne] at hclosed_nonneg
  have ht : 0 ≤ (v t) ^ q / q :=
    div_nonneg (Real.rpow_nonneg (hclosed_nonneg ⟨hst.le, le_rfl⟩) _) hq.le
  dsimp [X] at hbound
  linarith

private theorem strong_damping_flat_displacement_upper (p s t : ℝ) (hp : p < 3)
    (hst : s ≤ t) (x v : ℝ → ℝ) (hx : ∀ r, HasDerivAt x (v r) r)
    (hv : Differentiable ℝ v)
    (hflat : ∀ r ∈ Set.Ioo s t, deriv v r + |v r| ^ (p - 2) * v r = 0) :
    x t - x s ≤ |v s| ^ (3 - p) / (3 - p) := by
  have hbound : 0 ≤ |v s| ^ (3 - p) / (3 - p) :=
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sub_nonneg.mpr hp.le)
  have hx_diff : Differentiable ℝ x := fun r ↦ (hx r).differentiableAt
  have hdec : AntitoneOn (fun r ↦ (v r) ^ 2) (Set.Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s t) (hv.continuous.pow 2).continuousOn
    · exact (hv.pow 2).differentiableOn
    · intro r hr
      rw [interior_Icc] at hr
      have hpow : HasDerivAt (fun w ↦ (v w) ^ 2) (2 * v r * deriv v r) r := by
        convert (hv r).hasDerivAt.pow 2 using 1 <;> ring
      rw [hpow.deriv]
      have heq : deriv v r = -(|v r| ^ (p - 2) * v r) := by linarith [hflat r hr]
      rw [heq]
      nlinarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg (v r)) (p - 2)) (sq_nonneg (v r))]
  have hstop (u : ℝ) (hu : u ∈ Set.Icc s t) (hzero : v u = 0) : x t = x u := by
    have hw (r : ℝ) (hr : r ∈ Set.Icc u t) : v r = 0 := by
      have hh := hdec hu ⟨hu.1.trans hr.1, hr.2⟩ hr.1
      change v r ^ 2 ≤ v u ^ 2 at hh
      rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hh
      nlinarith
    rcases hu.2.eq_or_lt with rfl | hut
    · rfl
    obtain ⟨r, hr, he⟩ :=
      exists_deriv_eq_slope x hut hx_diff.continuous.continuousOn hx_diff.differentiableOn
    rw [(hx r).deriv, hw r ⟨hr.1.le, hr.2.le⟩, eq_comm, div_eq_zero_iff] at he
    exact sub_eq_zero.mp (he.resolve_right (sub_ne_zero.mpr hut.ne'))
  have hbefore (u : ℝ) (hu : u ∈ Set.Icc s t)
      (hnz : ∀ r ∈ Set.Ioo s u, v r ≠ 0) : x u - x s ≤ |v s| ^ (3 - p) / (3 - p) := by
    rcases hu.1.eq_or_lt with rfl | hsu
    · rwa [sub_self]
    rcases lt_trichotomy 0 (v s) with hv₀ | hv₀ | hv₀
    · have hpos (r : ℝ) (hr : r ∈ Set.Ioo s u) : 0 < v r := by
        by_contra! hn
        have hmem : (0 : ℝ) ∈ Set.Icc (v r) (v s) := ⟨hn, hv₀.le⟩
        obtain ⟨q, hq, hz⟩ :=
          intermediate_value_Icc' hr.1.le hv.continuous.continuousOn hmem
        have hsq : s < q := lt_of_le_of_ne hq.1 (by rintro rfl; exact hv₀.ne' hz)
        exact hnz q ⟨hsq, hq.2.trans_lt hr.2⟩ hz
      rw [abs_of_pos hv₀]
      exact strong_damping_flat_displacement p s u hp hsu x v hx hv hpos
        (fun r hr ↦ hflat r ⟨hr.1, hr.2.trans_le hu.2⟩)
    · rw [← hstop s ⟨le_rfl, hst⟩ hv₀.symm, hstop u hu (by
        have he := hdec ⟨le_rfl, hst⟩ hu hu.1
        change v u ^ 2 ≤ v s ^ 2 at he
        rw [← hv₀] at he
        nlinarith)]
      simpa using hbound
    · obtain ⟨r, hr, he⟩ :=
        exists_deriv_eq_slope x hsu hx_diff.continuous.continuousOn hx_diff.differentiableOn
      have hrneg : v r < 0 := by
        by_contra! hn
        have hmem : (0 : ℝ) ∈ Set.Icc (v s) (v r) := ⟨hv₀.le, hn⟩
        obtain ⟨q, hq, hz⟩ :=
          intermediate_value_Icc hr.1.le hv.continuous.continuousOn hmem
        have hsq : s < q := lt_of_le_of_ne hq.1 (by rintro rfl; exact hv₀.ne hz)
        exact hnz q ⟨hsq, hq.2.trans_lt hr.2⟩ hz
      rw [(hx r).deriv] at he
      have hneg : (x u - x s) / (u - s) < 0 := he ▸ hrneg
      have hxu : x u - x s < 0 := by
        have hm := mul_lt_mul_of_pos_right hneg (sub_pos.mpr hsu)
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hsu.ne'), zero_mul] at hm
        exact hm
      exact hxu.le.trans hbound
  by_cases hz : (Set.Icc s t ∩ {r | v r = 0}).Nonempty
  · obtain ⟨u, hu⟩ :=
      (isCompact_Icc.inter_right (isClosed_eq hv.continuous continuous_const)).exists_isLeast hz
    rw [hstop u hu.1.1 hu.1.2]
    exact hbefore u hu.1.1 (fun r hr he ↦
      (not_le_of_gt hr.2) (hu.2 ⟨⟨hr.1.le, hr.2.le.trans hu.1.1.2⟩, he⟩))
  · exact hbefore t ⟨hst, le_rfl⟩
      (fun r hr he ↦ hz ⟨r, ⟨hr.1.le, hr.2.le⟩, he⟩)

private theorem strong_damping_flat_displacement_abs (p s t : ℝ) (hp : p < 3)
    (hst : s ≤ t) (x v : ℝ → ℝ) (hx : ∀ r, HasDerivAt x (v r) r)
    (hv : Differentiable ℝ v)
    (hflat : ∀ r ∈ Set.Ioo s t, deriv v r + |v r| ^ (p - 2) * v r = 0) :
    |x t - x s| ≤ |v s| ^ (3 - p) / (3 - p) := by
  apply abs_le.mpr
  refine ⟨?_, strong_damping_flat_displacement_upper p s t hp hst x v hx hv hflat⟩
  have hrev := strong_damping_flat_displacement_upper p s t hp hst
    (fun r ↦ -x r) (fun r ↦ -v r) (fun r ↦ (hx r).neg) hv.neg (by
      intro r hr
      change deriv (fun r ↦ -v r) r + |-v r| ^ (p - 2) * -v r = 0
      have hd : HasDerivAt (fun w ↦ -v w) (-deriv v r) r := (hv r).hasDerivAt.neg
      rw [hd.deriv, abs_neg]
      linear_combination -(hflat r hr))
  rw [abs_neg] at hrev
  linarith

private theorem strong_damping_deriv_tendsto_zero {g : ℝ → ℝ} {l : ℝ}
    (hg : Differentiable ℝ g) (hlim : Filter.Tendsto g Filter.atTop (nhds l))
    (huc : UniformContinuousOn (deriv g) (Set.Ici 0)) :
    Filter.Tendsto (deriv g) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  let d : ℝ := δ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε * d / 4) (by positivity)
  refine ⟨max 0 N, ?_⟩
  intro t ht
  have ht₀ : 0 ≤ t := le_trans (le_max_left _ _) ht
  have htN : N ≤ t := le_trans (le_max_right _ _) ht
  have htd : t < t + d := by linarith
  obtain ⟨r, hr, hr'⟩ := exists_deriv_eq_slope g htd hg.continuous.continuousOn hg.differentiableOn
  have hr₀ : 0 ≤ r := ht₀.trans hr.1.le
  have htr : dist t r < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.1.le)]
    change t < r ∧ r < t + d at hr
    dsimp [d] at hr
    linarith [hr.2]
  have hnear := hclose t ht₀ r hr₀ htr
  have hslope : |deriv g r| < ε / 2 := by
    rw [hr', show t + d - t = d by ring, abs_div, abs_of_pos hd, div_lt_iff₀ hd]
    have ha := hN t htN
    have hb := hN (t + d) (htN.trans htd.le)
    rw [Real.dist_eq] at ha hb
    calc
      |g (t + d) - g t| = |(g (t + d) - l) + -(g t - l)| := by congr 1; ring
      _ ≤ |g (t + d) - l| + |-(g t - l)| := abs_add_le _ _
      _ < ε / 2 * d := by rw [abs_neg]; linarith
  rw [Real.dist_eq, sub_zero]
  rw [Real.dist_eq] at hnear
  calc
    |deriv g t| = |(deriv g t - deriv g r) + deriv g r| := by congr 1; ring
    _ ≤ |deriv g t - deriv g r| + |deriv g r| := abs_add_le _ _
    _ < ε := by linarith

/-- For the one-dimensional closed-loop equation (44), every trajectory with
`2 ≤ p < 3` converges to a point of the minimizer interval. -/
theorem strong_damping_converges (p a b : ℝ) (hp₂ : 2 ≤ p) (hp₃ : p < 3) (hab : a < b)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_lip : ∀ R : ℝ, ∃ L : NNReal,
      LipschitzOnWith L (deriv f) (Set.Icc (-R) R))
    (hgrad_zero : ∀ y, deriv f y = 0 ↔ y ∈ Set.Icc a b)
    (x v : ℝ → ℝ) (hx : ∀ t, HasDerivAt x (v t) t) (hv : Differentiable ℝ v)
    (hflow : ∀ t, 0 ≤ t → deriv v t + |v t| ^ (p - 2) * v t + deriv f (x t) = 0) :
    ∃ l ∈ Set.Icc a b, Filter.Tendsto x Filter.atTop (nhds l) := by
  let E : ℝ → ℝ := fun t ↦ f (x t) + (v t) ^ 2 / 2
  have hE (t : ℝ) : HasDerivAt E (deriv f (x t) * v t + v t * deriv v t) t := by
    convert (((hf (x t)).hasDerivAt.comp t (hx t)).add (((hv t).hasDerivAt.pow 2).div_const 2))
      using 1
    ring
  have hdiss (t : ℝ) (ht : 0 ≤ t) :
      deriv E t = -(|v t| ^ (p - 2) * (v t) ^ 2) := by
    rw [(hE t).deriv]
    linear_combination v t * hflow t ht
  have hE_anti : AntitoneOn E (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hE t).continuousAt).continuousOn
    · exact fun t _ ↦ (hE t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [hdiss t (interior_subset ht)]
      exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))
  have hgrad_mono : Monotone (deriv f) := by
    intro y z hyz
    exact hconvex.monotoneOn_deriv (fun y _ ↦ hf y) (Set.mem_univ y) (Set.mem_univ z) hyz
  have hga : deriv f a = 0 := (hgrad_zero a).2 ⟨le_rfl, hab.le⟩
  have hgb : deriv f b = 0 := (hgrad_zero b).2 ⟨hab.le, le_rfl⟩
  have hmin (y : ℝ) : f a ≤ f y := by
    rcases lt_trichotomy y a with hy | rfl | hy
    · have hs := hconvex.slope_le_deriv (Set.mem_univ y) (Set.mem_univ a) hy (hf a)
      rw [hga, slope_def_field, div_le_iff₀ (sub_pos.mpr hy), zero_mul] at hs
      exact sub_nonpos.mp hs
    · exact le_rfl
    · have hs := hconvex.deriv_le_slope (Set.mem_univ a) (Set.mem_univ y) hy (hf a)
      rw [hga, slope_def_field, le_div_iff₀ (sub_pos.mpr hy), zero_mul] at hs
      exact sub_nonneg.mp hs
  have henergy_bound (t : ℝ) (ht : 0 ≤ t) : E t ≤ E 0 :=
    hE_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hf_bound (t : ℝ) (ht : 0 ≤ t) : f (x t) ≤ E 0 := by
    have he := henergy_bound t ht
    change f (x t) + (v t) ^ 2 / 2 ≤ E 0 at he
    linarith [sq_nonneg (v t)]
  have hv_bound : ∃ V : ℝ, ∀ t, 0 ≤ t → |v t| ≤ V := by
    refine ⟨(E 0 - f a) + 1, ?_⟩
    intro t ht
    have he := henergy_bound t ht
    change f (x t) + (v t) ^ 2 / 2 ≤ E 0 at he
    nlinarith [hmin (x t), sq_nonneg (|v t| - 1), sq_abs (v t)]
  have hleft : deriv f (a - 1) < 0 := by
    apply lt_of_le_of_ne (le_trans (hgrad_mono (sub_le_self a zero_le_one)) hga.le)
    intro he
    have ha := ((hgrad_zero _).1 he).1
    linarith
  have hright : 0 < deriv f (b + 1) := by
    apply lt_of_le_of_ne (le_trans hgb.ge (hgrad_mono (le_add_of_nonneg_right zero_le_one)))
    intro he
    have hb := ((hgrad_zero _).1 he.symm).2
    linarith
  have hx_bound : ∃ X Y : ℝ, ∀ t, 0 ≤ t → x t ∈ Set.Icc X Y := by
    let A : ℝ := a - 1
    let B : ℝ := b + 1
    refine ⟨A - |(E 0 - f A) / (-deriv f A)|,
      B + |(E 0 - f B) / deriv f B|, ?_⟩
    intro t ht
    have hf_le := hf_bound t ht
    constructor
    · have hp : 0 < -deriv f A := neg_pos.mpr hleft
      by_cases hy : x t < A
      · have hs := hconvex.slope_le_deriv (Set.mem_univ (x t)) (Set.mem_univ A) hy (hf A)
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hy)] at hs
        have hdist : A - x t ≤ (E 0 - f A) / (-deriv f A) := by
          rw [le_div_iff₀ hp]
          linarith
        linarith [le_abs_self ((E 0 - f A) / (-deriv f A))]
      · linarith [abs_nonneg ((E 0 - f A) / (-deriv f A))]
    · by_cases hy : B < x t
      · have hs := hconvex.deriv_le_slope (Set.mem_univ B) (Set.mem_univ (x t)) hy (hf B)
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy)] at hs
        have hdist : x t - B ≤ (E 0 - f B) / deriv f B := by
          rw [le_div_iff₀ (show 0 < deriv f B from hright)]
          linarith
        linarith [le_abs_self ((E 0 - f B) / deriv f B)]
      · linarith [abs_nonneg ((E 0 - f B) / deriv f B)]
  have hD_cont : Continuous (fun w : ℝ ↦ |w| ^ (p - 2) * w) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hp₂))).mul continuous_id
  have hg_cont : Continuous (deriv f) := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨K, hK⟩ := hgrad_lip (|y| + 1)
    apply hK.continuousOn.continuousAt
    apply Filter.mem_of_superset (Ioo_mem_nhds (a := -(|y| + 1)) (b := |y| + 1) ?_ ?_)
      Set.Ioo_subset_Icc_self
    · linarith [neg_abs_le y]
    · linarith [le_abs_self y]
  obtain ⟨X, Y, hxy⟩ := hx_bound
  obtain ⟨V, hV⟩ := hv_bound
  let S : Set (ℝ × ℝ) := Set.Icc X Y ×ˢ Set.Icc (-V) V
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hstate (t : ℝ) (ht : t ∈ Set.Ici 0) : (x t, v t) ∈ S := by
    exact ⟨hxy t ht, abs_le.mp (hV t ht)⟩
  let A : ℝ × ℝ → ℝ := fun y ↦ -(|y.2| ^ (p - 2) * y.2) - deriv f y.1
  have hA : Continuous A := (hD_cont.comp continuous_snd).neg.sub (hg_cont.comp continuous_fst)
  have hacc (t : ℝ) (ht : t ∈ Set.Ici 0) : deriv v t = A (x t, v t) := by
    dsimp [A]
    linarith [hflow t ht]
  obtain ⟨M, hM⟩ := (hS.image hA.norm).bddAbove
  have hx_diff : Differentiable ℝ x := fun t ↦ (hx t).differentiableAt
  have hx_lip : LipschitzOnWith ⟨max V 0, le_max_right _ _⟩ x (Set.Ici 0) := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun t _ ↦ hx_diff t) ?_ (convex_Ici 0)
    intro t ht
    change ‖deriv x t‖ ≤ max V 0
    rw [(hx t).deriv, Real.norm_eq_abs]
    exact (hV t ht).trans (le_max_left _ _)
  have hv_lip : LipschitzOnWith ⟨max M 0, le_max_right _ _⟩ v (Set.Ici 0) := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun t _ ↦ hv t) ?_ (convex_Ici 0)
    intro t ht
    change ‖deriv v t‖ ≤ max M 0
    rw [hacc t ht]
    exact (hM ⟨(x t, v t), hstate t ht, rfl⟩).trans (le_max_left _ _)
  have hacc_uc : UniformContinuousOn (deriv v) (Set.Ici 0) :=
    ((hS.uniformContinuousOn_of_continuous hA.continuousOn).comp
      (hx_lip.prodMk hv_lip).uniformContinuousOn hstate).congr (fun t ht ↦ (hacc t ht).symm)
  let D : ℝ → ℝ := fun w ↦ -(|w| ^ (p - 2) * w ^ 2)
  have hD : Continuous D :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hp₂))).mul
      (continuous_id.pow 2)).neg
  have hE_uc : UniformContinuousOn (deriv E) (Set.Ici 0) :=
    ((isCompact_Icc.uniformContinuousOn_of_continuous hD.continuousOn).comp
      hv_lip.uniformContinuousOn (fun t ht ↦ abs_le.mp (hV t ht))).congr
        (fun t ht ↦ (hdiss t ht).symm)
  let E₀ : ℝ → ℝ := fun t ↦ E (max 0 t)
  have hE₀_anti : Antitone E₀ := fun s t hst ↦
    hE_anti (Set.mem_Ici.mpr (le_max_left 0 s)) (Set.mem_Ici.mpr (le_max_left 0 t))
      (max_le_max le_rfl hst)
  have hE₀_bdd : BddBelow (Set.range E₀) := by
    refine ⟨f a, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hmin (x (max 0 t))).trans (le_add_of_nonneg_right (by positivity))
  have hE_lim : Filter.Tendsto E Filter.atTop (nhds (⨅ t, E₀ t)) :=
    (tendsto_atTop_ciInf hE₀_anti hE₀_bdd).congr' <|
      (Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [E₀, max_eq_right ht]
  have hE_deriv_lim :=
    strong_damping_deriv_tendsto_zero (fun t ↦ (hE t).differentiableAt) hE_lim hE_uc
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpos : 0 < ε ^ (p - 2) * ε ^ 2 := mul_pos (Real.rpow_pos_of_pos hε _) (sq_pos_of_pos hε)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hE_deriv_lim _ hpos
    refine ⟨max 0 T, ?_⟩
    intro t ht
    have he := hT t (le_trans (le_max_right _ _) ht)
    rw [Real.dist_eq, sub_zero, hdiss t (le_trans (le_max_left _ _) ht), abs_neg,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))] at he
    rw [Real.dist_eq, sub_zero]
    by_contra! habs
    have hpow := Real.rpow_le_rpow hε.le habs (sub_nonneg.mpr hp₂)
    have hsq : ε ^ 2 ≤ (v t) ^ 2 := by nlinarith [sq_abs (v t)]
    exact (not_le_of_gt he) (mul_le_mul hpow hsq (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hv_deriv_lim := strong_damping_deriv_tendsto_zero hv hv_lim hacc_uc
  have hforce_lim : Filter.Tendsto (fun t ↦ deriv f (x t)) Filter.atTop (nhds 0) := by
    have hD_lim : Filter.Tendsto (fun t ↦ |v t| ^ (p - 2) * v t)
        Filter.atTop (nhds 0) := by
      simpa using hD_cont.continuousAt.tendsto.comp hv_lim
    have hsum : Filter.Tendsto (fun t ↦ -(deriv v t + |v t| ^ (p - 2) * v t))
        Filter.atTop (nhds 0) := by simpa using (hv_deriv_lim.add hD_lim).neg
    apply hsum.congr'
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [hflow t ht]
  have hx_lower : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop x :=
    Filter.isBoundedUnder_of_eventually_ge
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hxy t ht).1)
  have hx_upper : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop x :=
    Filter.isBoundedUnder_of_eventually_le
      ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hxy t ht).2)
  let c := Filter.liminf x Filter.atTop
  let d := Filter.limsup x Filter.atTop
  have hcd : c ≤ d := Filter.liminf_le_limsup hx_upper hx_lower
  have hac : a ≤ c := by
    by_contra! hca
    let y := (a + c) / 2
    have hy : y < a := by dsimp [y]; linarith
    have hgy : deriv f y < 0 := by
      refine lt_of_le_of_ne ((hgrad_mono hy.le).trans hga.le) ?_
      exact fun he ↦ (not_le_of_gt hy) ((hgrad_zero y).mp he).1
    have htail : ∀ᶠ t in Filter.atTop, y ≤ x t :=
      ((tendsto_order.mp hforce_lim).1 _ hgy).mono fun t ht ↦
        le_of_not_gt fun hlt ↦ (not_lt_of_ge (hgrad_mono hlt.le)) ht
    have hcy : y ≤ c := Filter.le_liminf_of_le hx_upper.isCoboundedUnder_ge htail
    dsimp [y] at hcy
    linarith
  have hdb : d ≤ b := by
    by_contra! hbd
    let y := (b + d) / 2
    have hy : b < y := by dsimp [y]; linarith
    have hgy : 0 < deriv f y := by
      refine lt_of_le_of_ne (hgb.ge.trans (hgrad_mono hy.le)) ?_
      exact fun he ↦ (not_le_of_gt hy) ((hgrad_zero y).mp he.symm).2
    have htail : ∀ᶠ t in Filter.atTop, x t ≤ y :=
      ((tendsto_order.mp hforce_lim).2 _ hgy).mono fun t ht ↦
        le_of_not_gt fun hlt ↦ (not_lt_of_ge (hgrad_mono hlt.le)) ht
    have hdy : d ≤ y := Filter.limsup_le_of_le hx_lower.isCoboundedUnder_le htail
    dsimp [y] at hdy
    linarith
  have heq : c = d := by
    by_contra hne
    have hlt : c < d := lt_of_le_of_ne hcd hne
    let m := (c + d) / 2
    let δ := (d - c) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hcm : c < m := by dsimp [m]; linarith
    have hdm : m + δ < d := by dsimp [m, δ]; linarith
    have hbounds : a ≤ m - δ ∧ m + δ ≤ b := by
      dsimp [m, δ]
      constructor <;> linarith
    have hq : 0 < 3 - p := sub_pos.mpr hp₃
    have hsmall_lim : Filter.Tendsto (fun r ↦ |v r| ^ (3 - p) / (3 - p))
        Filter.atTop (nhds 0) := by
      simpa [Real.zero_rpow hq.ne'] using
        (hv_lim.abs.rpow_const (Or.inr hq.le)).div_const (3 - p)
    have hsmall := (tendsto_order.mp hsmall_lim).2 δ hδ
    have hlo := Filter.frequently_lt_of_liminf_lt hx_upper.isCoboundedUnder_ge hcm
    have hhi := Filter.frequently_lt_of_lt_limsup hx_lower.isCoboundedUnder_le hdm
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp hsmall
    -- Choose a midpoint crossing after the displacement bound becomes small.
    have hcross : ∃ r ≥ max 0 S₀, x r = m := by
      obtain ⟨i, hi, hi₀⟩ := (hlo.and_eventually (Filter.eventually_ge_atTop (max 0 S₀))).exists
      obtain ⟨j, hj, hij⟩ := (hhi.and_eventually (Filter.eventually_ge_atTop i)).exists
      obtain ⟨r, hr, hrm⟩ := intermediate_value_Icc hij hx_diff.continuous.continuousOn
        (show m ∈ Set.Icc (x i) (x j) from ⟨hi.le, by linarith⟩)
      exact ⟨r, hi₀.trans hr.1, hrm⟩
    obtain ⟨r, hr, hrm⟩ := hcross
    obtain ⟨j, hj, hrj⟩ := (hhi.and_eventually (Filter.eventually_ge_atTop r)).exists
    have hr₀ := (le_max_left (0 : ℝ) S₀).trans hr
    have hsmall_r := hS₀ r ((le_max_right (0 : ℝ) S₀).trans hr)
    let Q : ℝ → ℝ := fun t ↦ |x t - m|
    have hQ : Continuous Q := (hx_diff.continuous.sub continuous_const).abs
    have hQr : Q r = 0 := by simp [Q, hrm]
    have hQj : δ ≤ Q j := by dsimp [Q]; linarith [le_abs_self (x j - m)]
    have hhit : (Set.Icc r j ∩ {t | Q t = δ}).Nonempty := by
      obtain ⟨u, hu, huδ⟩ := intermediate_value_Icc hrj hQ.continuousOn
        (show δ ∈ Set.Icc (Q r) (Q j) from ⟨hQr.symm ▸ hδ.le, hQj⟩)
      exact ⟨u, hu, huδ⟩
    obtain ⟨u, hu⟩ :=
      (isCompact_Icc.inter_right (isClosed_eq hQ continuous_const)).exists_isLeast hhit
    have hflat (w : ℝ) (hw : w ∈ Set.Ioo r u) :
        deriv v w + |v w| ^ (p - 2) * v w = 0 := by
      have hQw : Q w ≤ δ := by
        by_contra! hgt
        obtain ⟨e, he, heδ⟩ := intermediate_value_Icc hw.1.le hQ.continuousOn
          (show δ ∈ Set.Icc (Q r) (Q w) from ⟨hQr.symm ▸ hδ.le, hgt.le⟩)
        exact (not_le_of_gt (he.2.trans_lt hw.2))
          (hu.2 ⟨⟨he.1, he.2.trans (hw.2.le.trans hu.1.1.2)⟩, heδ⟩)
      have hwab : x w ∈ Set.Icc a b := by
        change |x w - m| ≤ δ at hQw
        obtain ⟨hlo', hhi'⟩ := abs_le.mp hQw
        exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩
      simpa [(hgrad_zero (x w)).mpr hwab] using hflow w (hr₀.trans hw.1.le)
    have hdisp := strong_damping_flat_displacement_abs p r u hp₃ hu.1.1.1 x v hx hv hflat
    rw [hrm] at hdisp
    change Q u ≤ _ at hdisp
    have huδ : Q u = δ := hu.1.2
    linarith
  refine ⟨c, ⟨hac, hcd.trans hdb⟩, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro y hy
    exact Filter.eventually_lt_of_lt_liminf hy hx_lower
  · intro y hy
    change c < y at hy
    rw [heq] at hy
    exact Filter.eventually_lt_of_limsup_lt hy hx_upper
