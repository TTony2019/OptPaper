import Mathlib

/- Inlined from `TheoremLib.Attouch_Fast_convex_optimization_via_inertial_dynamics_with_Hessian_driven_damping_2016.items.ext_lem_2`. -/
section
/-!
Paper item: ext_lem_2 (lemma) — Scalar Gronwall-Bellman inequality

Source statement:
Let $c\geq0$, let $b\in L^1(t_0,T)$ be nonnegative, and let $v:[t_0,T]\to[0,\infty)$ be continuous. If $$\frac12v(t)^2\leq C+\int_{t_0}^t v(s)b(s)\,ds,$$ then $$v(t)\leq\sqrt{2C}+\int_{t_0}^t b(s)\,ds.$$

Planning remark:
[External: used exactly in Lemma 5.2 and Theorem 5.4; the squared-norm form is the required specialization.]
-/
private theorem sqrt_le_of_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  have hs : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy
  have hs0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  nlinarith

private theorem sqrt_primitive_le_add_intervalIntegral {a b K ε : ℝ} {p q : ℝ → ℝ}
    (hab : a ≤ b) (hp : IntervalIntegrable p MeasureTheory.volume a b)
    (hq : IntervalIntegrable q MeasureTheory.volume a b)
    (hR : ∀ u ∈ Set.Icc a b, 0 ≤ K + 2 * (∫ s in a..u, p s)) (hε : 0 < ε)
    (hcomp : ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Icc a b),
      u ∈ Set.Icc a b → p u / Real.sqrt (K + 2 * (∫ s in a..u, p s) + ε) ≤ q u) :
    Real.sqrt (K + 2 * (∫ s in a..b, p s) + ε) ≤
      Real.sqrt (K + ε) + ∫ s in a..b, q s := by
  let P : ℝ → ℝ := fun u => ∫ s in a..u, p s
  let G : ℝ → ℝ := fun u => Real.sqrt (K + ε + 2 * P u)
  have hP_ac : AbsolutelyContinuousOnInterval P a b := by
    apply hp.absolutelyContinuousOnInterval_intervalIntegral
    rw [Set.uIcc_of_le hab]
    exact ⟨le_rfl, hab⟩
  have hsqrt_lip : ∀ x y : ℝ, ε ≤ x → ε ≤ y →
      dist (Real.sqrt x) (Real.sqrt y) ≤ (1 / (2 * Real.sqrt ε)) * dist x y := by
    intro x y hx hy
    rw [Real.dist_eq, Real.dist_eq]
    have hεs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
    have hsx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (hε.le.trans hx)
    have hsy : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (hε.le.trans hy)
    have hsxε : Real.sqrt ε ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have hsyε : Real.sqrt ε ≤ Real.sqrt y := Real.sqrt_le_sqrt hy
    have hsum : 2 * Real.sqrt ε ≤ Real.sqrt x + Real.sqrt y := by linarith
    have hsum_pos : 0 < Real.sqrt x + Real.sqrt y := by linarith
    have hid : |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) = |x - y| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul]
      congr 1
      nlinarith
    calc
      |Real.sqrt x - Real.sqrt y| = |x - y| / (Real.sqrt x + Real.sqrt y) := by
        rw [← hid]
        field_simp
      _ ≤ |x - y| / (2 * Real.sqrt ε) := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsum
      _ = (1 / (2 * Real.sqrt ε)) * |x - y| := by ring
  have hG_ac : AbsolutelyContinuousOnInterval G a b := by
    rw [absolutelyContinuousOnInterval_iff]
    intro δ hδ
    have hδP : 0 < δ * Real.sqrt ε := mul_pos hδ (Real.sqrt_pos.2 hε)
    obtain ⟨η, hη, hPη⟩ := (absolutelyContinuousOnInterval_iff P a b).1 hP_ac
      (δ * Real.sqrt ε) hδP
    refine ⟨η, hη, ?_⟩
    intro E hE hEη
    have hPsum := hPη E hE hEη
    have hterm : ∀ i ∈ Finset.range E.1,
        dist (G (E.2 i).1) (G (E.2 i).2) ≤
          (1 / Real.sqrt ε) * dist (P (E.2 i).1) (P (E.2 i).2) := by
      intro i hi
      have hmem := hE.1 i hi
      have hx : ε ≤ K + ε + 2 * P (E.2 i).1 := by
        have := hR (E.2 i).1 (by simpa [Set.uIcc_of_le hab] using hmem.1)
        linarith
      have hy : ε ≤ K + ε + 2 * P (E.2 i).2 := by
        have := hR (E.2 i).2 (by simpa [Set.uIcc_of_le hab] using hmem.2)
        linarith
      calc
        dist (G (E.2 i).1) (G (E.2 i).2) =
            dist (Real.sqrt (K + ε + 2 * P (E.2 i).1))
              (Real.sqrt (K + ε + 2 * P (E.2 i).2)) := by rfl
        _ ≤ (1 / (2 * Real.sqrt ε)) *
            dist (K + ε + 2 * P (E.2 i).1) (K + ε + 2 * P (E.2 i).2) :=
              hsqrt_lip _ _ hx hy
        _ = (1 / Real.sqrt ε) * dist (P (E.2 i).1) (P (E.2 i).2) := by
              rw [Real.dist_eq, Real.dist_eq]
              ring_nf
              have hd : P (E.2 i).1 * 2 - P (E.2 i).2 * 2 =
                  2 * (P (E.2 i).1 - P (E.2 i).2) := by ring
              rw [hd, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              field_simp [ne_of_gt (Real.sqrt_pos.2 hε)]
    calc
      ∑ i ∈ Finset.range E.1, dist (G (E.2 i).1) (G (E.2 i).2) ≤
          ∑ i ∈ Finset.range E.1,
            (1 / Real.sqrt ε) * dist (P (E.2 i).1) (P (E.2 i).2) :=
        Finset.sum_le_sum fun i hi => hterm i hi
      _ = (1 / Real.sqrt ε) *
          ∑ i ∈ Finset.range E.1, dist (P (E.2 i).1) (P (E.2 i).2) := by
            rw [Finset.mul_sum]
      _ < δ := by
        have hs : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
        calc
          (1 / Real.sqrt ε) * ∑ i ∈ Finset.range E.1,
              dist (P (E.2 i).1) (P (E.2 i).2) <
              (1 / Real.sqrt ε) * (δ * Real.sqrt ε) :=
            mul_lt_mul_of_pos_left hPsum (by positivity)
          _ = δ := by field_simp [ne_of_gt hs]
  have hp_deriv : ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Icc a b),
      HasDerivAt P (p u) u := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hp.ae_hasDerivAt_integral] with u hu huu
    exact hu (by simpa [Set.uIcc_of_le hab] using huu) a
      (by rw [Set.uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
  have hG_deriv : ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Icc a b),
      HasDerivAt G (p u / Real.sqrt (K + ε + 2 * P u)) u := by
    filter_upwards [hp_deriv, MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu huu
    have hpos : 0 < K + 2 * P u + ε := by linarith [hR u huu]
    have hpos' : 0 < K + ε + 2 * P u := by linarith
    have hchain := ((hu.const_mul 2).const_add (K + ε)).sqrt (ne_of_gt hpos')
    convert hchain using 1 <;> simp [G, P] <;>
      field_simp [ne_of_gt (Real.sqrt_pos.2 hpos)] <;> ring
  have hderiv_le : ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Icc a b), deriv G u ≤ q u := by
    filter_upwards [hG_deriv, hcomp, MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu hc huu
    rw [hu.deriv]
    simpa [P, add_comm, add_left_comm, add_assoc, mul_comm] using hc huu
  have hint_le : (∫ u in a..b, deriv G u) ≤ ∫ u in a..b, q u :=
    intervalIntegral.integral_mono_ae_restrict hab hG_ac.intervalIntegrable_deriv hq hderiv_le
  have hendpoint : G b - G a ≤ ∫ u in a..b, q u := by
    rw [← hG_ac.integral_deriv_eq_sub]
    exact hint_le
  simp only [G, P, intervalIntegral.integral_same] at hendpoint
  have hendpoint' : Real.sqrt (K + 2 * (∫ s in a..b, p s) + ε) ≤
      Real.sqrt (K + ε) + ∫ s in a..b, q s := by
    convert (sub_le_iff_le_add.mp hendpoint) using 1 <;> ring
  exact hendpoint'

theorem ext_lem_2 (t0 T C : ℝ) (v b integral : ℝ → ℝ)
    (hT : t0 < T) (hC : 0 ≤ C) (hcontinuous : ContinuousOn v (Set.Icc t0 T))
    (hbnonneg : ∀ t, t0 ≤ t → t ≤ T → 0 ≤ b t) (hv : ∀ t, t0 ≤ t → t ≤ T → 0 ≤ v t)
    (hineq : ∀ t, t0 ≤ t → t ≤ T → (1 / 2) * v t ^ 2 ≤ C + integral t)
    (hL1 : MeasureTheory.IntegrableOn b (Set.Icc t0 T))
    (hbound : ∀ t, t0 ≤ t → t ≤ T → integral t = ∫ s in t0..t, v s * b s) :
    ∀ t, t0 ≤ t → t ≤ T → v t ≤ Real.sqrt (2 * C) + ∫ s in t0..t, b s := by
  intro t ht0 htT
  have hTle : t0 ≤ T := hT.le
  have hb_int : IntervalIntegrable b MeasureTheory.volume t0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hTle).2 hL1
  have hp_int : IntervalIntegrable (fun s => v s * b s) MeasureTheory.volume t0 T := by
    have hcont_u : ContinuousOn v (Set.uIcc t0 T) := by
      simpa [Set.uIcc_of_le hTle] using hcontinuous
    simpa [mul_comm] using hb_int.mul_continuousOn hcont_u
  have hp_nonneg : ∀ u ∈ Set.Icc t0 T, 0 ≤ v u * b u := by
    intro u hu
    exact mul_nonneg (hv u hu.1 hu.2) (hbnonneg u hu.1 hu.2)
  let F : ℝ → ℝ := fun u => 2 * C + 2 * ∫ s in t0..u, v s * b s
  have hF_nonneg : ∀ u ∈ Set.Icc t0 T, 0 ≤ F u := by
    intro u hu
    have hI : 0 ≤ ∫ s in t0..u, v s * b s := by
      apply intervalIntegral.integral_nonneg hu.1
      intro s hs
      exact hp_nonneg s ⟨hs.1, hs.2.trans hu.2⟩
    dsimp [F]
    nlinarith
  have hv_sq_F : ∀ u ∈ Set.Icc t0 T, v u ^ 2 ≤ F u := by
    intro u hu
    have huineq := hineq u hu.1 hu.2
    rw [hbound u hu.1 hu.2] at huineq
    dsimp [F]
    norm_num at huineq
    nlinarith
  have hv_le_sqrt_F : ∀ u ∈ Set.Icc t0 T, v u ≤ Real.sqrt (F u) := by
    intro u hu
    have hsquare : (Real.sqrt (F u)) ^ 2 = F u := Real.sq_sqrt (hF_nonneg u hu)
    have hsqrt : 0 ≤ Real.sqrt (F u) := Real.sqrt_nonneg _
    nlinarith [hv u hu.1 hu.2, hv_sq_F u hu]
  have hv_sq := hv_sq_F t ⟨ht0, htT⟩
  have hv_nonneg := hv t ht0 htT
  have hF_t_nonneg := hF_nonneg t ⟨ht0, htT⟩
  have hregularized : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (F t + ε) ≤ Real.sqrt (2 * C + ε) + ∫ s in t0..t, b s := by
    intro ε hε
    have hp_t : IntervalIntegrable (fun s => v s * b s) MeasureTheory.volume t0 t :=
      hp_int.mono_set (by
        rw [Set.uIcc_of_le ht0, Set.uIcc_of_le hTle]
        exact Set.Icc_subset_Icc le_rfl htT)
    have hb_t : IntervalIntegrable b MeasureTheory.volume t0 t :=
      hb_int.mono_set (by
        rw [Set.uIcc_of_le ht0, Set.uIcc_of_le hTle]
        exact Set.Icc_subset_Icc le_rfl htT)
    have hreg := sqrt_primitive_le_add_intervalIntegral (a := t0) (b := t)
      (K := 2 * C) (ε := ε) (p := fun s => v s * b s) (q := b) ht0 hp_t hb_t
      (by
        intro u hu
        exact hF_nonneg u ⟨hu.1, hu.2.trans htT⟩)
      hε (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
        intro _
        have huT : u ∈ Set.Icc t0 T := ⟨hu.1, hu.2.trans htT⟩
        have hD : 0 < Real.sqrt (F u + ε) :=
          Real.sqrt_pos.2 (by linarith [hF_nonneg u huT])
        have hvD : v u ≤ Real.sqrt (F u + ε) :=
          (hv_le_sqrt_F u huT).trans (Real.sqrt_le_sqrt (by linarith [hε]))
        have hratio : v u / Real.sqrt (F u + ε) ≤ 1 :=
          (div_le_iff₀ hD).2 (by simpa using hvD)
        have hmul := mul_le_mul_of_nonneg_right hratio (hbnonneg u huT.1 huT.2)
        have hid : (v u * b u) / Real.sqrt (F u + ε) =
            (v u / Real.sqrt (F u + ε)) * b u := by
          field_simp [hD.ne']
        change (v u * b u) /
          Real.sqrt (2 * C + 2 * (∫ s in t0..u, v s * b s) + ε) ≤ b u
        change (v u * b u) / Real.sqrt (F u + ε) ≤ b u
        rw [hid]
        simpa using hmul)
    simpa [F] using hreg
  have hsqrtC_sq : (Real.sqrt (2 * C)) ^ 2 = 2 * C := by
    apply Real.sq_sqrt
    positivity
  by_contra hgoal
  have hlt : Real.sqrt (2 * C) + (∫ s in t0..t, b s) < v t := lt_of_not_ge hgoal
  let d : ℝ := v t - (Real.sqrt (2 * C) + ∫ s in t0..t, b s)
  have hd : 0 < d := by
    dsimp [d]
    linarith
  let ε : ℝ := ((Real.sqrt (2 * C) + d) ^ 2 - (Real.sqrt (2 * C)) ^ 2) / 2
  have hε : 0 < ε := by
    dsimp [ε]
    have hA : 0 ≤ Real.sqrt (2 * C) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg d, mul_nonneg hA hd.le]
  have hFle : F t ≤ F t + ε := by linarith
  have hmain := hregularized ε hε
  have hsqrtF : Real.sqrt (F t) ≤ Real.sqrt (F t + ε) :=
    Real.sqrt_le_sqrt hFle
  have hvt : v t ≤ Real.sqrt (F t + ε) :=
    (hv_le_sqrt_F t ⟨ht0, htT⟩).trans hsqrtF
  have hdelta : 0 < (Real.sqrt (2 * C) + d) ^ 2 - (Real.sqrt (2 * C)) ^ 2 := by
    have hA : 0 ≤ Real.sqrt (2 * C) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg d, mul_nonneg hA hd.le]
  have heps_lt : (Real.sqrt (2 * C)) ^ 2 + ε < (Real.sqrt (2 * C) + d) ^ 2 := by
    dsimp [ε]
    linarith
  have hrad : 2 * C + ε < (Real.sqrt (2 * C) + d) ^ 2 := by
    calc
      2 * C + ε = (Real.sqrt (2 * C)) ^ 2 + ε := by rw [hsqrtC_sq]
      _ < (Real.sqrt (2 * C) + d) ^ 2 := heps_lt
  have hright_nonneg : 0 ≤ Real.sqrt (2 * C) + d := by
    exact add_nonneg (Real.sqrt_nonneg _) hd.le
  have hsqrt_lt : Real.sqrt (2 * C + ε) < Real.sqrt (2 * C) + d := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * C + ε)]
  have hcontr : v t < v t := by
    calc
      v t ≤ Real.sqrt (F t + ε) := hvt
      _ ≤ Real.sqrt (2 * C + ε) + ∫ s in t0..t, b s := hmain
      _ < (Real.sqrt (2 * C) + d) + ∫ s in t0..t, b s := by linarith
      _ = v t := by
        dsimp [d]
        ring
  exact lt_irrefl _ hcontr
end

/-- The scalar square-root Gronwall estimate used for perturbed trajectories. -/
theorem square_root_gronwall (t0 T c : ℝ) (m w : ℝ → ℝ)
    (hc : 0 < c) (hm_integrable : MeasureTheory.IntegrableOn m (Set.Icc t0 T))
    (hm : ∀ t ∈ Set.Icc t0 T, 0 ≤ m t)
    (hw : ContinuousOn w (Set.Icc t0 T))
    (hineq : ∀ t ∈ Set.Icc t0 T,
      (1 / 2 : ℝ) * w t ^ 2 ≤ (1 / 2 : ℝ) * c ^ 2 + ∫ s in t0..t, m s * w s) :
    ∀ t ∈ Set.Icc t0 T, |w t| ≤ c + ∫ s in t0..t, m s := by
  intro t ht
  by_cases hEq : t0 = T
  · have htEq : t = t0 := by
      exact le_antisymm (by
        rw [hEq]
        exact ht.2) ht.1
    subst t
    rw [intervalIntegral.integral_same, add_zero]
    have h := hineq t0 ⟨le_rfl, le_of_eq hEq⟩
    rw [intervalIntegral.integral_same, add_zero] at h
    have habs : 0 ≤ |w t0| := abs_nonneg _
    have hc0 : 0 ≤ c := hc.le
    norm_num at h
    nlinarith [sq_abs (w t0)]
  · have hT : t0 < T := lt_of_le_of_ne (ht.1.trans ht.2) hEq
    have hm_int : IntervalIntegrable m MeasureTheory.volume t0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hm_integrable
    have hwabs : ContinuousOn (fun s : ℝ => |w s|) (Set.Icc t0 T) := hw.abs
    have hmw_int : IntervalIntegrable (fun s : ℝ => m s * w s) MeasureTheory.volume t0 T := by
      have hwu : ContinuousOn w (Set.uIcc t0 T) := by
        simpa [Set.uIcc_of_le hT.le] using hw
      simpa using hm_int.mul_continuousOn hwu
    have habs_mul_int : IntervalIntegrable (fun s : ℝ => |w s| * m s)
        MeasureTheory.volume t0 T := by
      have hwabsu : ContinuousOn (fun s : ℝ => |w s|) (Set.uIcc t0 T) := by
        simpa [Set.uIcc_of_le hT.le] using hwabs
      simpa [mul_comm] using hm_int.mul_continuousOn hwabsu
    have hAbsIneq : ∀ u, t0 ≤ u → u ≤ T →
        (1 / 2 : ℝ) * |w u| ^ 2 ≤ c ^ 2 / 2 + ∫ s in t0..u, |w s| * m s := by
      intro u hu0 huT
      have hmw_u : IntervalIntegrable (fun s : ℝ => m s * w s)
          MeasureTheory.volume t0 u := hmw_int.mono_set (by
            rw [Set.uIcc_of_le hu0, Set.uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc le_rfl huT)
      have habs_u : IntervalIntegrable (fun s : ℝ => |w s| * m s)
          MeasureTheory.volume t0 u := habs_mul_int.mono_set (by
            rw [Set.uIcc_of_le hu0, Set.uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc le_rfl huT)
      have hmono : (∫ s in t0..u, m s * w s) ≤ ∫ s in t0..u, |w s| * m s := by
        apply intervalIntegral.integral_mono_on hu0 hmw_u habs_u
        intro s hs
        have hms : 0 ≤ m s := hm s ⟨hs.1, hs.2.trans huT⟩
        calc
          m s * w s ≤ m s * |w s| := mul_le_mul_of_nonneg_left (le_abs_self _) hms
          _ = |w s| * m s := mul_comm _ _
      calc
        (1 / 2 : ℝ) * |w u| ^ 2 = (1 / 2 : ℝ) * w u ^ 2 := by rw [sq_abs]
        _ ≤ (1 / 2 : ℝ) * c ^ 2 + ∫ s in t0..u, m s * w s := hineq u ⟨hu0, huT⟩
        _ = c ^ 2 / 2 + ∫ s in t0..u, m s * w s := by ring
        _ ≤ c ^ 2 / 2 + ∫ s in t0..u, |w s| * m s := by linarith
    have hG := ext_lem_2 t0 T (c ^ 2 / 2)
      (fun s : ℝ => |w s|) m
      (fun u : ℝ => ∫ s in t0..u, |w s| * m s)
      hT (by positivity) hwabs
      (by intro u hu0 huT; exact hm u ⟨hu0, huT⟩)
      (by intro u hu0 huT; exact abs_nonneg (w u))
      hAbsIneq hm_integrable
      (by intro u hu0 huT; rfl)
      t ht.1 ht.2
    have hsqrt : Real.sqrt (2 * (c ^ 2 / 2)) = c := by
      rw [show 2 * (c ^ 2 / 2) = c ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos hc]
    simpa [hsqrt] using hG
