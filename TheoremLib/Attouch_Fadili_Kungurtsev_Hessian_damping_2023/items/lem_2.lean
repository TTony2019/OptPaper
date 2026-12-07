import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.lem_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_3
namespace AttouchFadiliKungurtsevHessianDamping2023

open Set Filter MeasureTheory
open scoped Topology

private theorem local_sqrt_le_of_sq_le {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ^ 2 ≤ y) : x ≤ Real.sqrt y := by
  have hs : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy
  have hs0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  nlinarith

private theorem implicit_scaled_velocity_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (b : ℝ) (p q dx : ℝ → H)
    (hq : ∀ s, q s = b • p s + s • dx s) :
    ∀ s, s * ‖dx s‖ ≤ ‖q s‖ + |b| * ‖p s‖ := by
  intro s
  have hrewrite : s • dx s = q s - b • p s := by
    rw [hq]
    module
  calc
    s * ‖dx s‖ ≤ |s| * ‖dx s‖ := mul_le_mul_of_nonneg_right (le_abs_self s) (norm_nonneg _)
    _ = ‖s • dx s‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖q s - b • p s‖ := by rw [hrewrite]
    _ ≤ ‖q s‖ + ‖b • p s‖ := norm_sub_le _ _
    _ = ‖q s‖ + |b| * ‖p s‖ := by rw [norm_smul, Real.norm_eq_abs]

private theorem implicit_energy_quadratic_lower_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α b : ℝ) (a β : ℝ → ℝ) (f : H → ℝ) (x dx : ℝ → H) (xstar : H)
    (E : ℝ → ℝ)
    (_hb : 2 < b) (_hbalpha : b < α - 1)
    (hbounded_below : BddBelow (Set.range f))
    (henergy : ∀ t, E t = a t * (f (x t + β t • dx t) - sInf (Set.range f)) +
      (1 / 2 : ℝ) * ‖b • (x t - xstar) + t • dx t‖ ^ 2 +
      b * (α - 1 - b) / 2 * ‖x t - xstar‖ ^ 2) :
    ∀ t, 0 < a t → ‖b • (x t - xstar) + t • dx t‖ ^ 2 / 2 +
      (b * (α - 1 - b)) * ‖x t - xstar‖ ^ 2 / 2 ≤ E t := by
  intro t hat
  have hgap : 0 ≤ f (x t + β t • dx t) - sInf (Set.range f) := by
    exact sub_nonneg.mpr (csInf_le hbounded_below ⟨x t + β t • dx t, rfl⟩)
  have hfirst : 0 ≤ a t * (f (x t + β t • dx t) - sInf (Set.range f)) :=
    mul_nonneg hat.le hgap
  rw [henergy]
  nlinarith

private theorem local_sqrt_primitive_le_add_intervalIntegral {a b K ε : ℝ} {p q : ℝ → ℝ}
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
              (Real.sqrt (K + ε + 2 * P (E.2 i).2)) := rfl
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
    convert hchain using 1
    all_goals simp [P]
    all_goals field_simp [ne_of_gt (Real.sqrt_pos.2 hpos)]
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

private theorem local_ext_lem_2 (t0 T C : ℝ) (v b integral : ℝ → ℝ)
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
    have hreg := local_sqrt_primitive_le_add_intervalIntegral (a := t0) (b := t)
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

/-- Lemma A.3, the scalar Gronwall estimate used for Lyapunov bounds. -/
private theorem local_gronwall_lemma (t₀ T c : ℝ) (m w : ℝ → ℝ) (hc : 0 ≤ c)
    (hm_nonneg : ∀ t, t₀ ≤ t → t ≤ T → 0 ≤ m t)
    (hm_integrable : IntervalIntegrable m MeasureTheory.volume t₀ T)
    (hw_continuous : ContinuousOn w (Set.Icc t₀ T))
    (h : ∀ t, t₀ ≤ t → t ≤ T → w t ^ 2 / 2 ≤ c ^ 2 / 2 + ∫ s in t₀..t, m s * w s) :
    ∀ t, t₀ ≤ t → t ≤ T → |w t| ≤ c + ∫ s in t₀..t, m s := by
  intro t ht₀ htT
  have ht₀T : t₀ ≤ T := ht₀.trans htT
  rcases ht₀T.eq_or_lt with hEq | hlt
  · have ht_eq : t = t₀ := by
      apply le_antisymm
      · simpa [hEq] using htT
      · exact ht₀
    subst t
    rw [intervalIntegral.integral_same, add_zero]
    have h0 := h t₀ le_rfl (by simp [hEq])
    rw [intervalIntegral.integral_same, add_zero] at h0
    have habs : 0 ≤ |w t₀| := abs_nonneg _
    nlinarith [sq_abs (w t₀)]
  · have hm_on : MeasureTheory.IntegrableOn m (Set.Icc t₀ T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).1 hm_integrable
    have hwabs : ContinuousOn (fun s : ℝ => |w s|) (Set.Icc t₀ T) :=
      hw_continuous.abs
    have hmw_int : IntervalIntegrable (fun s : ℝ => m s * w s) MeasureTheory.volume t₀ T := by
      have hwu : ContinuousOn w (Set.uIcc t₀ T) := by
        simpa [Set.uIcc_of_le hlt.le] using hw_continuous
      simpa using hm_integrable.mul_continuousOn hwu
    have habs_mul_int : IntervalIntegrable (fun s : ℝ => |w s| * m s)
        MeasureTheory.volume t₀ T := by
      have hwabsu : ContinuousOn (fun s : ℝ => |w s|) (Set.uIcc t₀ T) := by
        simpa [Set.uIcc_of_le hlt.le] using hwabs
      simpa [mul_comm] using hm_integrable.mul_continuousOn hwabsu
    have hAbsIneq : ∀ u, t₀ ≤ u → u ≤ T →
        (1 / 2 : ℝ) * |w u| ^ 2 ≤ c ^ 2 / 2 + ∫ s in t₀..u, |w s| * m s := by
      intro u hu₀ huT
      have hmw_u : IntervalIntegrable (fun s : ℝ => m s * w s)
          MeasureTheory.volume t₀ u := hmw_int.mono_set (by
            rw [Set.uIcc_of_le hu₀, Set.uIcc_of_le hlt.le]
            exact Set.Icc_subset_Icc le_rfl huT)
      have habs_u : IntervalIntegrable (fun s : ℝ => |w s| * m s)
          MeasureTheory.volume t₀ u := habs_mul_int.mono_set (by
            rw [Set.uIcc_of_le hu₀, Set.uIcc_of_le hlt.le]
            exact Set.Icc_subset_Icc le_rfl huT)
      have hmono : (∫ s in t₀..u, m s * w s) ≤ ∫ s in t₀..u, |w s| * m s := by
        apply intervalIntegral.integral_mono_on hu₀ hmw_u habs_u
        intro s hs
        have hms : 0 ≤ m s := hm_nonneg s hs.1 (hs.2.trans huT)
        calc
          m s * w s ≤ m s * |w s| := mul_le_mul_of_nonneg_left (le_abs_self _) hms
          _ = |w s| * m s := mul_comm _ _
      calc
        (1 / 2 : ℝ) * |w u| ^ 2 = (1 / 2 : ℝ) * w u ^ 2 := by rw [sq_abs]
        _ = w u ^ 2 / 2 := by ring
        _ ≤ c ^ 2 / 2 + ∫ s in t₀..u, m s * w s := h u hu₀ huT
        _ ≤ c ^ 2 / 2 + ∫ s in t₀..u, |w s| * m s := by linarith
    have hG := local_ext_lem_2 t₀ T (c ^ 2 / 2)
      (fun s : ℝ => |w s|) m
      (fun u : ℝ => ∫ s in t₀..u, |w s| * m s)
      hlt (by positivity) hwabs hm_nonneg
      (by intro u _ _; exact abs_nonneg (w u))
      hAbsIneq hm_on
      (by intro u _ _; rfl)
      t ht₀ htT
    have hsqrt : Real.sqrt (2 * (c ^ 2 / 2)) = c := by
      rw [show 2 * (c ^ 2 / 2) = c ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg hc]
    simpa [hsqrt] using hG
/-- Lemma 3.2: boundedness of the implicit Lyapunov energy and trajectory variables. -/
private theorem implicit_energy_bounds {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α L b : ℝ) (a β : ℝ → ℝ) (f : H → ℝ) (e x dx : ℝ → H) (xstar : H) (E : ℝ → ℝ)
    (hb : 2 < b) (hba : b < α - 1) (hL : 0 ≤ L)
    (hx_continuous : ContinuousOn x (Set.Ici t₀))
    (hdx_continuous : ContinuousOn dx (Set.Ici t₀))
    (ht0_pos : 0 < t₀) (ha_pos : ∀ t, t₀ ≤ t → 0 < a t)
    (hbounded_below : BddBelow (Set.range f))
    (henergy : ∀ t, E t = a t * (f (x t + β t • dx t) - sInf (Set.range f)) +
      (1 / 2 : ℝ) * ‖b • (x t - xstar) + t • dx t‖ ^ 2 +
      b * (α - 1 - b) / 2 * ‖x t - xstar‖ ^ 2)
    (hforce : ∀ t, t₀ ≤ t → E t ≤ E t₀ + ∫ s in t₀..t,
      (s * ‖b • (x s - xstar) + s • dx s‖ +
        L * |a s * β s| * ‖x s - xstar‖ +
        L * |a s| * (β s) ^ 2 * ‖dx s‖) * ‖e s‖)
    (hforce_integrable : ∀ T, t₀ ≤ T → IntervalIntegrable (fun s =>
      (s * ‖b • (x s - xstar) + s • dx s‖ +
        L * |a s * β s| * ‖x s - xstar‖ +
        L * |a s| * (β s) ^ 2 * ‖dx s‖) * ‖e s‖) MeasureTheory.volume t₀ T)
    (hme_integrable : MeasureTheory.IntegrableOn (fun t => max t (max (L * |a t * β t|) (L * |a t| * β t^2)) • e t) (Set.Ici t₀)) :
    BddAbove (Set.range (fun t : Set.Ici t₀ => E t)) ∧
    BddAbove (Set.range (fun t : Set.Ici t₀ => t * ‖dx t‖)) ∧
      BddAbove (Set.range (fun t : Set.Ici t₀ => ‖x t - xstar‖)) := by
  have hquad : ∀ t, t₀ ≤ t →
      ‖b • (x t - xstar) + t • dx t‖ ^ 2 / 2 +
        (b * (α - 1 - b)) * ‖x t - xstar‖ ^ 2 / 2 ≤ E t := by
    intro t ht
    exact implicit_energy_quadratic_lower_bound α b a β f x dx xstar E hb
      hba hbounded_below henergy t (ha_pos t ht)
  let d : ℝ := b * (α - 1 - b)
  let p : ℝ → H := fun t => x t - xstar
  let q : ℝ → H := fun t => b • p t + t • dx t
  let w : ℝ → ℝ := fun t => ‖q t‖ + Real.sqrt d * ‖p t‖
  let m : ℝ → ℝ := fun t => max t (max (L * |a t * β t|) (L * |a t| * β t ^ 2))
  have hd : 0 < d := by
    dsimp [d]
    nlinarith
  have hp_continuous : ContinuousOn p (Set.Ici t₀) :=
    hx_continuous.sub continuousOn_const
  have hq_continuous : ContinuousOn q (Set.Ici t₀) :=
    (continuousOn_const.smul hp_continuous).add (continuousOn_id.smul hdx_continuous)
  have hw_continuous : ContinuousOn w (Set.Ici t₀) :=
    hq_continuous.norm.add (continuousOn_const.mul hp_continuous.norm)
  have hw_interval (t : ℝ) (ht : t₀ ≤ t) : ContinuousOn w (Set.uIcc t₀ t) := by
    rw [Set.uIcc_of_le ht]
    exact hw_continuous.mono (fun _ hs => hs.1)
  have hm_nonneg : ∀ t, t₀ ≤ t → 0 ≤ m t := by
    intro t ht
    dsimp [m]
    exact (ht0_pos.trans_le ht).le.trans (le_max_left _ _)
  have hm_dominates_time : ∀ t, t ≤ m t := by
    intro t
    exact le_max_left _ _
  have hm_scalar_integrable : MeasureTheory.IntegrableOn (fun t => m t * ‖e t‖)
      (Set.Ici t₀) := by
    refine MeasureTheory.IntegrableOn.congr_fun hme_integrable.norm ?_
      (measurableSet_Ici : MeasurableSet (Set.Ici (t₀ : ℝ)))
    intro t ht
    change ‖m t • e t‖ = m t * ‖e t‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hm_nonneg t ht)]
  have hq_quad : ∀ t, t₀ ≤ t →
      ‖q t‖ ^ 2 / 2 + d * ‖p t‖ ^ 2 / 2 ≤ E t := by
    intro t ht
    simpa [q, p, d] using hquad t ht
  have hw_square : ∀ t, t₀ ≤ t → w t ^ 2 / 4 ≤ E t := by
    intro t ht
    have hroot_sq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd.le
    have hsq := sq_nonneg (‖q t‖ - Real.sqrt d * ‖p t‖)
    have henergy := hq_quad t ht
    dsimp [w]
    nlinarith
  have hvelocity : ∀ t, t * ‖dx t‖ ≤ ‖q t‖ + |b| * ‖p t‖ := by
    apply implicit_scaled_velocity_bound b p q dx
    intro t
    rfl
  have hw_nonneg : ∀ t, 0 ≤ w t := by
    intro t
    dsimp [w]
    exact add_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hp_le_w : ∀ t, Real.sqrt d * ‖p t‖ ≤ w t := by
    intro t
    dsimp [w]
    linarith [norm_nonneg (q t)]
  have hq_le_w : ∀ t, ‖q t‖ ≤ w t := by
    intro t
    dsimp [w]
    exact le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  -- The remaining estimates use the strictly positive quadratic coefficient.
  let r : ℝ := Real.sqrt d
  have hr : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.2 hd
  let C : ℝ := 1 + r⁻¹ + t₀⁻¹ * (1 + |b| * r⁻¹)
  have hC : 0 ≤ C := by
    dsimp [C]
    have ht0_inv : 0 ≤ t₀⁻¹ := by positivity
    have hr_inv : 0 ≤ r⁻¹ := by positivity
    positivity
  have hposition_seed : ∀ t, t₀ ≤ t → r * ‖p t‖ ≤ w t := by
    intro t ht
    simpa [r] using hp_le_w t
  let F : ℝ → ℝ := fun s =>
    (s * ‖q s‖ + L * |a s * β s| * ‖p s‖ +
      L * |a s| * (β s) ^ 2 * ‖dx s‖) * ‖e s‖
  have hF_integrable : ∀ T, t₀ ≤ T → IntervalIntegrable F MeasureTheory.volume t₀ T := by
    intro T hT
    simpa [F, q, p] using hforce_integrable T hT
  have hF_majorant : ∀ s, t₀ ≤ s → F s ≤ (C * m s * ‖e s‖) * w s := by
    intro s hs
    have hs_pos : 0 < s := ht0_pos.trans_le hs
    have hms : 0 ≤ m s := hm_nonneg s hs
    have htime : s ≤ m s := hm_dominates_time s
    have hab : L * |a s * β s| ≤ m s := by
      dsimp [m]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have habeta : L * |a s| * β s ^ 2 ≤ m s := by
      dsimp [m]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hq : ‖q s‖ ≤ w s := hq_le_w s
    have hp : r * ‖p s‖ ≤ w s := hposition_seed s hs
    have hfirst : s * ‖q s‖ ≤ m s * w s := by
      calc
        s * ‖q s‖ ≤ m s * ‖q s‖ :=
          mul_le_mul_of_nonneg_right htime (norm_nonneg _)
        _ ≤ m s * w s := mul_le_mul_of_nonneg_left hq hms
    have hp' : ‖p s‖ ≤ r⁻¹ * w s := by
      have h : ‖p s‖ ≤ w s / r := (le_div_iff₀ hr).2 (by simpa [mul_comm] using hp)
      simpa [div_eq_mul_inv, mul_comm] using h
    have hsecond : L * |a s * β s| * ‖p s‖ ≤ r⁻¹ * m s * w s := by
      calc
        L * |a s * β s| * ‖p s‖ ≤ m s * ‖p s‖ :=
          mul_le_mul_of_nonneg_right hab (norm_nonneg _)
        _ ≤ m s * (r⁻¹ * w s) := mul_le_mul_of_nonneg_left hp' hms
        _ = r⁻¹ * m s * w s := by ring
    have hrecip : s⁻¹ ≤ t₀⁻¹ := by simpa [one_div] using one_div_le_one_div_of_le ht0_pos hs
    have hvel := hvelocity s
    have hdx : m s * ‖dx s‖ ≤ t₀⁻¹ * m s * (‖q s‖ + |b| * ‖p s‖) := by
      have hscale := mul_le_mul_of_nonneg_left hvel (div_nonneg hms hs_pos.le)
      have hleft : (m s / s) * (s * ‖dx s‖) = m s * ‖dx s‖ := by
        field_simp [ne_of_gt hs_pos]
      rw [hleft] at hscale
      calc
        m s * ‖dx s‖ ≤ (m s / s) * (‖q s‖ + |b| * ‖p s‖) := hscale
        _ = s⁻¹ * m s * (‖q s‖ + |b| * ‖p s‖) := by field_simp [ne_of_gt hs_pos]
        _ ≤ t₀⁻¹ * m s * (‖q s‖ + |b| * ‖p s‖) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hrecip hms
          · positivity
    have hq_p : ‖q s‖ + |b| * ‖p s‖ ≤ (1 + |b| * r⁻¹) * w s := by
      calc
        ‖q s‖ + |b| * ‖p s‖ ≤ w s + |b| * (r⁻¹ * w s) :=
          add_le_add hq (mul_le_mul_of_nonneg_left hp' (abs_nonneg _))
        _ = (1 + |b| * r⁻¹) * w s := by ring
    have hthird : L * |a s| * β s ^ 2 * ‖dx s‖ ≤
        t₀⁻¹ * (1 + |b| * r⁻¹) * m s * w s := by
      calc
        L * |a s| * β s ^ 2 * ‖dx s‖ ≤ m s * ‖dx s‖ := by
          convert mul_le_mul_of_nonneg_right habeta (norm_nonneg (dx s)) using 1
        _ ≤ t₀⁻¹ * m s * (‖q s‖ + |b| * ‖p s‖) := hdx
        _ ≤ t₀⁻¹ * m s * ((1 + |b| * r⁻¹) * w s) :=
          mul_le_mul_of_nonneg_left hq_p (mul_nonneg (by positivity) hms)
        _ = t₀⁻¹ * (1 + |b| * r⁻¹) * m s * w s := by ring
    have hsum : s * ‖q s‖ + L * |a s * β s| * ‖p s‖ +
        L * |a s| * β s ^ 2 * ‖dx s‖ ≤ C * m s * w s := by
      dsimp [C]
      nlinarith
    dsimp [F]
    convert mul_le_mul_of_nonneg_right hsum (norm_nonneg (e s)) using 1
    all_goals ring
  have hforce_w : ∀ t, t₀ ≤ t → E t ≤ E t₀ + ∫ s in t₀..t, (C * m s * ‖e s‖) * w s := by
    intro t ht
    have hmajor_int : IntervalIntegrable (fun s => (C * m s * ‖e s‖) * w s)
        MeasureTheory.volume t₀ t := by
      have htail : MeasureTheory.IntegrableOn (fun s => C * m s * ‖e s‖) (Set.Ici t₀) := by
        simpa [mul_assoc] using (hm_scalar_integrable.const_mul C)
      have hlocal : IntervalIntegrable (fun s => C * m s * ‖e s‖)
          MeasureTheory.volume t₀ t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
          (MeasureTheory.IntegrableOn.mono_set htail (by intro s hs; exact hs.1))
      simpa [mul_assoc] using hlocal.mul_continuousOn
        (hw_interval t ht)
    have hmono := intervalIntegral.integral_mono_on ht (hF_integrable t ht) hmajor_int
      (fun s hs => hF_majorant s hs.1)
    have hf : E t ≤ E t₀ + ∫ s in t₀..t, F s := by simpa [F, q, p] using hforce t ht
    exact hf.trans (by simpa [add_comm] using add_le_add_left hmono (E t₀))
  let c : ℝ := Real.sqrt (4 * E t₀)
  let M : ℝ → ℝ := fun s => 2 * C * m s * ‖e s‖
  have hE0 : 0 ≤ E t₀ := by
    have := hw_square t₀ le_rfl
    nlinarith [sq_nonneg (w t₀)]
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = 4 * E t₀ := by
    dsimp [c]
    exact Real.sq_sqrt (by positivity)
  have hgronwall_input : ∀ T u, t₀ ≤ T → t₀ ≤ u → u ≤ T →
      w u ^ 2 / 2 ≤ c ^ 2 / 2 + ∫ s in t₀..u, M s * w s := by
    intro T u hT hu huT
    have hsq := hw_square u hu
    have hf := hforce_w u hu
    have hcombine : w u ^ 2 / 2 ≤ c ^ 2 / 2 +
        2 * ∫ s in t₀..u, (C * m s * ‖e s‖) * w s := by
      have hsq2 : w u ^ 2 / 2 ≤ 2 * E u := by nlinarith [hsq]
      have hf2 : 2 * E u ≤ 2 * E t₀ +
          2 * ∫ s in t₀..u, (C * m s * ‖e s‖) * w s := by nlinarith [hf]
      calc
        w u ^ 2 / 2 ≤ 2 * E u := hsq2
        _ ≤ 2 * E t₀ + 2 * ∫ s in t₀..u, (C * m s * ‖e s‖) * w s := hf2
        _ = c ^ 2 / 2 + 2 * ∫ s in t₀..u, (C * m s * ‖e s‖) * w s := by rw [hc_sq]; ring
    have hrewrite : (∫ s in t₀..u, M s * w s) =
        2 * ∫ s in t₀..u, (C * m s * ‖e s‖) * w s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with s
      intro _
      simp [M]
      ring
    rw [hrewrite]
    exact hcombine
  have hM_nonneg : ∀ s, t₀ ≤ s → 0 ≤ M s := by
    intro s hs
    dsimp [M]
    positivity
  have hM_integrable : ∀ T, t₀ ≤ T → IntervalIntegrable M MeasureTheory.volume t₀ T := by
    intro T hT
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
    exact MeasureTheory.IntegrableOn.mono_set (s := Set.Icc t₀ T)
      (show MeasureTheory.IntegrableOn M (Set.Ici t₀) by
        simpa [M, mul_assoc] using (hm_scalar_integrable.const_mul (2 * C)))
      (by intro s hs; exact hs.1)
  have hw_finite : ∀ t, t₀ ≤ t → w t ≤ c + ∫ s in t₀..t, M s := by
    intro t ht
    have hG := local_gronwall_lemma t₀ t c M w hc
      (fun s hs _ => hM_nonneg s hs) (hM_integrable t ht)
      (by simpa [Set.uIcc_of_le ht] using hw_interval t ht)
      (fun u hu huT => hgronwall_input t u ht hu huT) t ht le_rfl
    simpa [abs_of_nonneg (hw_nonneg t)] using hG
  let B : ℝ := c + ∫ s in Set.Ici t₀, M s
  have hM_tail : MeasureTheory.IntegrableOn M (Set.Ici t₀) := by
    simpa [M, mul_assoc] using (hm_scalar_integrable.const_mul (2 * C))
  have hM_interval_le_tail : ∀ t, t₀ ≤ t → ∫ s in t₀..t, M s ≤ ∫ s in Set.Ici t₀, M s := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht]
    apply MeasureTheory.setIntegral_mono_set hM_tail
    · show 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ici t₀)] M
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
      exact hM_nonneg s hs
    · filter_upwards with s
      intro hs
      exact hs.1.le
  have hw_bound : ∀ t, t₀ ≤ t → w t ≤ B := by
    intro t ht
    change w t ≤ c + ∫ s in Set.Ici t₀, M s
    exact (hw_finite t ht).trans (by simpa [add_comm] using add_le_add_left (hM_interval_le_tail t ht) c)
  have hB_nonneg : 0 ≤ B := by
    have h := hw_bound t₀ le_rfl
    exact (hw_nonneg t₀).trans h
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨E t₀ + B * ∫ s in Set.Ici t₀, C * m s * ‖e s‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    have ht : t₀ ≤ (t : ℝ) := t.property
    have hcoeff_tail : MeasureTheory.IntegrableOn (fun s => C * m s * ‖e s‖)
        (Set.Ici t₀) := by simpa [mul_assoc] using (hm_scalar_integrable.const_mul C)
    have hcoeff_nonneg : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici t₀),
        0 ≤ C * m s * ‖e s‖ := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
      positivity
    have hprod_int : IntervalIntegrable (fun s => (C * m s * ‖e s‖) * w s)
        MeasureTheory.volume t₀ t := by
      have hloc := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
        (hcoeff_tail.mono_set (by intro s hs; exact hs.1))
      simpa [mul_assoc] using hloc.mul_continuousOn
        (hw_interval t ht)
    have hB_int : IntervalIntegrable (fun s => (C * m s * ‖e s‖) * B)
        MeasureTheory.volume t₀ t := by
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
        (hcoeff_tail.mono_set (by intro s hs; exact hs.1))).mul_const B
    have hpoint : ∀ s ∈ Set.Icc t₀ t, (C * m s * ‖e s‖) * w s ≤
        (C * m s * ‖e s‖) * B := by
      intro s hs
      exact mul_le_mul_of_nonneg_left (hw_bound s hs.1)
        (by positivity)
    have hmono := intervalIntegral.integral_mono_on ht hprod_int hB_int hpoint
    have htail : (∫ s in t₀..t, (C * m s * ‖e s‖) * B) ≤
        B * ∫ s in Set.Ici t₀, C * m s * ‖e s‖ := by
      rw [intervalIntegral.integral_of_le ht]
      calc
        (∫ s in Set.Ioc t₀ t, (C * m s * ‖e s‖) * B) =
            B * ∫ s in Set.Ioc t₀ t, C * m s * ‖e s‖ := by
              rw [← MeasureTheory.integral_const_mul]
              congr 1
              funext s
              ring
        _ ≤ B * ∫ s in Set.Ici t₀, C * m s * ‖e s‖ := mul_le_mul_of_nonneg_left
          (MeasureTheory.setIntegral_mono_set hcoeff_tail hcoeff_nonneg (by
            filter_upwards with s
            intro hs
            exact hs.1.le)) hB_nonneg
    exact (hforce_w t ht).trans (by linarith)
  · refine ⟨B + |b| * (B / r), ?_⟩
    rintro _ ⟨t, rfl⟩
    have ht := t.property
    have hpB : ‖p t‖ ≤ B / r := (le_div_iff₀ hr).2 (by
      simpa [mul_comm] using ((hposition_seed t ht).trans (hw_bound t ht)))
    calc
      t * ‖dx t‖ ≤ ‖q t‖ + |b| * ‖p t‖ := hvelocity t
      _ ≤ w t + |b| * (B / r) := add_le_add (hq_le_w t)
        (mul_le_mul_of_nonneg_left hpB (abs_nonneg _))
      _ ≤ B + |b| * (B / r) := add_le_add (hw_bound t ht) le_rfl
  · refine ⟨B / r, ?_⟩
    rintro _ ⟨t, rfl⟩
    apply (le_div_iff₀ hr).2
    simpa [p, mul_comm] using
      ((hposition_seed t t.property).trans (hw_bound t t.property))


private noncomputable def implicitEnergy32 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (α b : ℝ) (a β : ℝ → ℝ) (f : H → ℝ) (x v : ℝ → H) (z : H) (t : ℝ) : ℝ :=
  a t * (f (x t + β t • v t) - sInf (Set.range f)) +
    (1 / 2 : ℝ) * ‖b • (x t - z) + t • v t‖ ^ 2 +
    b * (α - 1 - b) / 2 * ‖x t - z‖ ^ 2

private def implicitEnergyForce32 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L b : ℝ) (a β : ℝ → ℝ) (e x v : ℝ → H) (z : H) (t : ℝ) : ℝ :=
  (t * ‖b • (x t - z) + t • v t‖ + L * |a t * β t| * ‖x t - z‖ +
    L * |a t| * β t ^ 2 * ‖v t‖) * ‖e t‖

private theorem implicit_convex_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u) (u z : H) :
    f u - f z ≤ inner ℝ (g u) (u - z) := by
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap u z
  have hc : ConvexOn ℝ Set.univ (f ∘ line) := by
    simpa using hf.comp_affineMap line
  have hline : HasDerivAt line (z - u) 0 := by
    rw [show (line : ℝ → H) = fun s ↦ s • (z - u) + u from
      funext (AffineMap.lineMap_apply_module' u z)]
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (z - u)).add_const u
  have hd : HasDerivAt (f ∘ line) (inner ℝ (g u) (z - u)) 0 := by
    have hu : line 0 = u := AffineMap.lineMap_apply_zero _ _
    have h : HasFDerivAt f (InnerProductSpace.toDual ℝ H (g u)) (line 0) := by
      simpa only [hu] using (hg u).hasFDerivAt
    simpa only [InnerProductSpace.toDual_apply_apply] using h.comp_hasDerivAt 0 hline
  have h := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
  have h' : inner ℝ (g u) (z - u) ≤ f z - f u := by
    simpa [slope_def_field, line, Function.comp_def] using h
  rw [← neg_sub, inner_neg_right] at h'
  linarith

/-- The dissipation calculation of Lemma 3.1 with a finite forcing primitive. -/
private theorem implicit_energy_force
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (s α L b : ℝ) (a β da dβ : ℝ → ℝ) (f : H → ℝ) (g : H → H)
    (e x v acc : ℝ → H) (z : H)
    (hL : 0 ≤ L) (hb : 0 ≤ b) (hba : b < α - 1)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hgLip : ∀ u w, ‖g u - g w‖ ≤ L * ‖u - w‖)
    (hz : ∀ u, f z ≤ f u) (he : ContinuousOn e (Set.Ici s))
    (hx : IsImplicitPerturbedTrajectory α s β f e x v acc)
    (hcoeff : ∀ t ∈ Set.Ici s,
      HasDerivWithinAt a (da t) (Set.Ici s) t ∧
      HasDerivWithinAt β (dβ t) (Set.Ici s) t ∧
      0 < a t ∧ 0 < β t ∧ da t ≤ b * t ∧
      a t * (1 + dβ t - α * (β t / t)) - t ^ 2 + b * t * β t = 0) :
    let E := implicitEnergy32 α b a β f x v z
    let F := implicitEnergyForce32 L b a β e x v z
    (∀ t, s ≤ t → IntervalIntegrable F MeasureTheory.volume s t) ∧
      (∀ t, s ≤ t → E t ≤ E s + ∫ u in s..t, F u) := by
  dsimp only
  let E := implicitEnergy32 α b a β f x v z
  let F := implicitEnergyForce32 L b a β e x v z
  let d := b * (α - 1 - b)
  let p (t : ℝ) := x t - z
  let q (t : ℝ) := b • p t + t • v t
  let Y (t : ℝ) := x t + β t • v t
  have hbelow : BddBelow (Set.range f) :=
    ⟨f z, fun _ ⟨u, hu⟩ ↦ hu ▸ hz u⟩
  have hmin : f z = sInf (Set.range f) := by
    refine le_antisymm (le_csInf ⟨f z, z, rfl⟩ ?_) (csInf_le hbelow ⟨z, rfl⟩)
    rintro _ ⟨u, rfl⟩
    exact hz u
  have hgzero : g z = 0 := by
    have hloc : IsLocalMin f z := IsMinOn.isLocalMin (s := Set.univ)
      (fun u _ ↦ hz u) Filter.univ_mem
    have hzero := hloc.fderiv_eq_zero
    rw [(hg z).hasFDerivAt.fderiv] at hzero
    apply (InnerProductSpace.toDual ℝ H).injective
    simpa only [map_zero] using hzero
  have hxc : ContinuousOn x (Set.Ici s) :=
    fun t ht ↦ (hx.2 t ht).1.continuousWithinAt
  have hvc : ContinuousOn v (Set.Ici s) :=
    fun t ht ↦ (hx.2 t ht).2.1.continuousWithinAt
  have hac : ContinuousOn a (Set.Ici s) :=
    fun t ht ↦ (hcoeff t ht).1.continuousWithinAt
  have hβc : ContinuousOn β (Set.Ici s) :=
    fun t ht ↦ (hcoeff t ht).2.1.continuousWithinAt
  have hpc : ContinuousOn p (Set.Ici s) := hxc.sub continuousOn_const
  have hqc : ContinuousOn q (Set.Ici s) :=
    (continuousOn_const.smul hpc).add (continuousOn_id.smul hvc)
  have hFc : ContinuousOn F (Set.Ici s) := by
    unfold F implicitEnergyForce32
    exact (((continuousOn_id.mul hqc.norm).add
      ((continuousOn_const.mul (hac.mul hβc).abs).mul hpc.norm)).add
      (((continuousOn_const.mul hac.abs).mul (hβc.pow 2)).mul hvc.norm)).mul he.norm
  have hFint (t : ℝ) (ht : s ≤ t) : IntervalIntegrable F MeasureTheory.volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact hFc.mono (fun _ h ↦ h.1)
  let Fext (t : ℝ) := F (max s t)
  have hFext : Continuous Fext :=
    hFc.comp_continuous (continuous_const.max continuous_id) (fun t ↦ le_max_left s t)
  let W (t : ℝ) := E t - ∫ u in s..t, Fext u
  have hW (t : ℝ) (ht : t ∈ Set.Ici s) :
      ∃ D ≤ 0, HasDerivWithinAt W D (Set.Ici s) t := by
    obtain ⟨hxt, hvt, _, hode⟩ := hx.2 t ht
    obtain ⟨hat, hβt, ha, hβ, hda, hcancel⟩ := hcoeff t ht
    have htpos : 0 < t := hx.1.trans_le ht
    have hode' : acc t = -((α / t) • v t + g (Y t) + e t) := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [Y, implicitFirstOrderVariable, (hg _).gradient, add_assoc] using hode
    have hY : HasDerivWithinAt Y (v t + (dβ t • v t + β t • acc t)) (Set.Ici s) t := by
      convert hxt.add (hβt.smul hvt) using 1 <;> module
    have hval : HasDerivWithinAt (fun t ↦ f (Y t) - sInf (Set.range f))
        (inner ℝ (g (Y t)) (v t + (dβ t • v t + β t • acc t))) (Set.Ici s) t := by
      simpa only [InnerProductSpace.toDual_apply_apply] using
        (((hg (Y t)).hasFDerivAt.comp_hasDerivWithinAt t hY).sub_const (sInf (Set.range f)))
    have hp := hxt.sub_const z
    have hq : HasDerivWithinAt q ((b + 1) • v t + t • acc t) (Set.Ici s) t := by
      have ht' : HasDerivWithinAt (fun u : ℝ ↦ u) 1 (Set.Ici s) t :=
        (hasDerivAt_id t).hasDerivWithinAt
      convert (hp.const_smul b).add (ht'.smul hvt) using 1 <;> module
    have hE := ((hat.mul hval).add (hq.norm_sq.const_mul (1 / 2 : ℝ))).add
      (hp.norm_sq.const_mul (d / 2))
    let R := da t * (f (Y t) - sInf (Set.range f)) +
      a t * inner ℝ (g (Y t)) (v t + (dβ t • v t + β t • acc t)) +
      inner ℝ (q t) ((b + 1) • v t + t • acc t) + d * inner ℝ (p t) (v t)
    have hEd : HasDerivWithinAt E R (Set.Ici s) t := by
      convert hE using 1
      dsimp [R]
      ring
    have hFprim : HasDerivWithinAt (fun t ↦ ∫ u in s..t, Fext u) (F t) (Set.Ici s) t := by
      simpa only [Fext, max_eq_right (show s ≤ t from ht)] using
        (intervalIntegral.integral_hasDerivAt_right (hFext.intervalIntegrable s t)
          hFext.aestronglyMeasurable.stronglyMeasurableAtFilter hFext.continuousAt).hasDerivWithinAt
    refine ⟨R - F t, sub_nonpos.mpr ?_, hEd.sub hFprim⟩
    have hYz : Y t - z = p t + β t • v t := by
      dsimp [Y, p]
      module
    have hR : R =
        da t * (f (Y t) - sInf (Set.range f)) - a t * β t * ‖g (Y t)‖ ^ 2 +
        t * (b + 1 - α) * ‖v t‖ ^ 2 - b * t * inner ℝ (g (Y t)) (Y t - z) -
        t * inner ℝ (q t) (e t) - a t * β t * inner ℝ (g (Y t)) (e t) +
        (a t * (1 + dβ t - α * (β t / t)) - t ^ 2 + b * t * β t) *
          inner ℝ (g (Y t)) (v t) := by
      rw [hYz]
      dsimp only [R]
      rw [hode']
      dsimp only [q, d]
      simp only [smul_neg, smul_add, smul_smul, inner_add_left, inner_add_right,
        inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm]
      field_simp [ne_of_gt htpos] <;> ring
    have hgap : 0 ≤ f (Y t) - sInf (Set.range f) := by rw [← hmin]; exact sub_nonneg.mpr (hz _)
    have hsupport := implicit_convex_support hf hg (Y t) z
    rw [hmin] at hsupport
    have hsupp := mul_le_mul_of_nonneg_left hsupport (mul_nonneg hb htpos.le)
    have hdec₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hda) hgap
    have hdec₂ : 0 ≤ a t * β t * ‖g (Y t)‖ ^ 2 := by positivity
    have hdec₃ : t * (b + 1 - α) * ‖v t‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos htpos.le (by linarith)) (sq_nonneg _)
    have hgY : ‖g (Y t)‖ ≤ L * (‖p t‖ + |β t| * ‖v t‖) := by
      calc
        ‖g (Y t)‖ ≤ L * ‖Y t - z‖ := by simpa only [hgzero, sub_zero] using hgLip (Y t) z
        _ ≤ L * (‖p t‖ + |β t| * ‖v t‖) := by
          apply mul_le_mul_of_nonneg_left _ hL
          rw [hYz, ← Real.norm_eq_abs, ← norm_smul]
          exact norm_add_le _ _
    have hu := mul_le_mul_of_nonneg_left
      (neg_le_of_abs_le (abs_real_inner_le_norm (q t) (e t))) htpos.le
    have hv := mul_le_mul_of_nonneg_left
      (neg_le_of_abs_le (abs_real_inner_le_norm (g (Y t)) (e t)))
      (mul_nonneg ha.le hβ.le)
    have hv' := mul_le_mul_of_nonneg_left hgY
      (show 0 ≤ a t * β t * ‖e t‖ by positivity)
    rw [abs_of_pos hβ] at hv'
    unfold F implicitEnergyForce32
    change R ≤ (t * ‖q t‖ + L * |a t * β t| * ‖p t‖ +
      L * |a t| * β t ^ 2 * ‖v t‖) * ‖e t‖
    rw [hR, hcancel, zero_mul, add_zero, abs_of_pos (mul_pos ha hβ), abs_of_pos ha]
    linarith only [hu, hv, hv', hsupp, hdec₁, hdec₂, hdec₃]
  have hWc : ContinuousOn W (Set.Ici s) := by
    intro t ht
    obtain ⟨D, _, hD⟩ := hW t ht
    exact hD.continuousWithinAt
  have hant : AntitoneOn W (Set.Ici s) := by
    let D (t : ℝ) := derivWithin W (Set.Ici s) t
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s) hWc (f' := D) ?_ ?_
    · intro t ht
      have ht' := interior_subset ht
      obtain ⟨dW, _, hdW⟩ := hW t ht'
      rw [show D t = dW from hdW.derivWithin (uniqueDiffOn_Ici s t ht')]
      exact hdW.mono interior_subset
    · intro t ht
      have ht' := interior_subset ht
      obtain ⟨dW, hn, hdW⟩ := hW t ht'
      rwa [show D t = dW from hdW.derivWithin (uniqueDiffOn_Ici s t ht')]
  refine ⟨hFint, fun t ht ↦ ?_⟩
  have hcomp := hant (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have heq : (∫ u in s..t, Fext u) = ∫ u in s..t, F u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    exact congrArg F (max_eq_right hu.1)
  dsimp [W] at hcomp
  rw [heq, intervalIntegral.integral_same, sub_zero] at hcomp
  linarith

/-- The finite energy comparison used in the earlier formulation of Lemma 3.2. -/
theorem lemma_3_2 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α γ κ L b : ℝ) (a β : ℝ → ℝ) (f : H → ℝ) (gradf : H → H)
    (e x dx ddx : ℝ → H) (xstar : H) (E : ℝ → ℝ)
    (_hα : 3 < α) (_hγ : 0 < γ) (hL : 0 ≤ L)
    (hparameters : 2 < b ∧ b < α - 1 ∧ ∀ t,
      β t = γ + κ / t ∧
      a t = t^2 * (1 + ((α - b) * γ * t - κ * (α + 1 - b)) /
        (t^2 - α * γ * t - κ * (α + 1))))
    (_hgradf : ∀ z, HasGradientAt f (gradf z) z)
  (_hxstar : f xstar = sInf (Set.range f))
    (htrajectory : IsImplicitPerturbedDynamics (fun _ => α) β gradf e x dx ddx)
    (_hgrad_lipschitz : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (_he_continuous : Continuous e)
    (ht0_pos : 0 < t₀) (ha_pos : ∀ t, t₀ ≤ t → 0 < a t)
    (_hbeta_pos : ∀ t, t₀ ≤ t → 0 < β t)
    (_hsupport : ∀ u z, f u + inner ℝ (gradf u) (z - u) ≤ f z)
    (_hmin : f xstar = sInf (Set.range f)) (hbounded_below : BddBelow (Set.range f))
    (henergy : ∀ t, E t = a t * (f (x t + β t • dx t) - sInf (Set.range f)) +
      (1 / 2 : ℝ) * ‖b • (x t - xstar) + t • dx t‖ ^ 2 +
      b * (α - 1 - b) / 2 * ‖x t - xstar‖ ^ 2)
    (hforce : ∀ t, t₀ ≤ t → E t ≤ E t₀ + ∫ s in t₀..t,
      (s * ‖b • (x s - xstar) + s • dx s‖ +
        L * |a s * β s| * ‖x s - xstar‖ + L * |a s| * (β s) ^ 2 * ‖dx s‖) * ‖e s‖)
    (hforce_integrable : ∀ T, t₀ ≤ T → IntervalIntegrable (fun s =>
      (s * ‖b • (x s - xstar) + s • dx s‖ +
        L * |a s * β s| * ‖x s - xstar‖ + L * |a s| * (β s) ^ 2 * ‖dx s‖) * ‖e s‖)
      MeasureTheory.volume t₀ T)
    (hme_integrable : MeasureTheory.IntegrableOn
      (fun t => max t (max (L * |a t * β t|) (L * |a t| * β t^2)) • e t) (Set.Ici t₀)) :
    BddAbove (Set.range (fun t : Set.Ici t₀ => E t)) ∧
      BddAbove (Set.range (fun t : Set.Ici t₀ => t * ‖dx t‖)) ∧
      BddAbove (Set.range (fun t : Set.Ici t₀ => ‖x t - xstar‖)) :=
  implicit_energy_bounds t₀ α L b a β f e x dx xstar E hparameters.1 hparameters.2.1 hL
    (fun t _ => (htrajectory.1 t).continuousAt.continuousWithinAt)
    (fun t _ => (htrajectory.2.1 t).continuousAt.continuousWithinAt)
    ht0_pos ha_pos hbounded_below henergy hforce hforce_integrable hme_integrable


private def implicitEnergyNumerator (b γ κ u : ℝ) : ℝ :=
  1 - b * γ * u - b * κ * u ^ 2

private def implicitEnergyDenominator (α γ κ u : ℝ) : ℝ :=
  1 - α * γ * u - (α + 1) * κ * u ^ 2

private noncomputable def implicitEnergyCoefficient (α b γ κ t : ℝ) : ℝ :=
  t ^ 2 * (implicitEnergyNumerator b γ κ t⁻¹ / implicitEnergyDenominator α γ κ t⁻¹)

private theorem implicit_energy_coefficients
    (t₀ α b γ κ : ℝ) (ht₀ : 0 < t₀) (hb : 2 < b) (hγ : 0 < γ)
    (hκ : 0 ≤ κ) :
    ∃ s ≥ t₀, ∃ da dβ : ℝ → ℝ, ∀ t ∈ Set.Ici s,
      let a := implicitEnergyCoefficient α b γ κ
      let β := fun t : ℝ ↦ γ + κ / t
      HasDerivWithinAt a (da t) (Set.Ici s) t ∧
      HasDerivWithinAt β (dβ t) (Set.Ici s) t ∧
      0 < a t ∧ 0 < β t ∧ da t ≤ b * t ∧
      a t * (1 + dβ t - α * (β t / t)) - t ^ 2 + b * t * β t = 0 := by
  let N := implicitEnergyNumerator b γ κ
  let D := implicitEnergyDenominator α γ κ
  let dN (u : ℝ) := -b * γ - b * κ * (2 * u)
  let dD (u : ℝ) := -α * γ - (α + 1) * κ * (2 * u)
  let A (u : ℝ) := N u / D u
  let dA (u : ℝ) := (dN u * D u - N u * dD u) / D u ^ 2
  have hN : Continuous N := by unfold N implicitEnergyNumerator; fun_prop
  have hD : Continuous D := by unfold D implicitEnergyDenominator; fun_prop
  have hdN : Continuous dN := by unfold dN; fun_prop
  have hdD : Continuous dD := by unfold dD; fun_prop
  have hD0 : D 0 = 1 := by simp [D, implicitEnergyDenominator]
  have hA : ContinuousAt A 0 := hN.continuousAt.div hD.continuousAt (by rw [hD0]; norm_num)
  have hdA : ContinuousAt dA 0 :=
    ((hdN.continuousAt.mul hD.continuousAt).sub (hN.continuousAt.mul hdD.continuousAt)).div
      (hD.continuousAt.pow 2) (by rw [hD0]; norm_num)
  have hDlim : Tendsto (fun t : ℝ ↦ D t⁻¹) atTop (𝓝 1) := by
    rw [← hD0]
    exact hD.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hAlim : Tendsto (fun t : ℝ ↦ A t⁻¹) atTop (𝓝 1) := by
    have hA0 : A 0 = 1 := by simp [A, N, implicitEnergyNumerator, hD0]
    rw [← hA0]
    exact hA.tendsto.comp tendsto_inv_atTop_zero
  have hlim : Tendsto (fun t : ℝ ↦ 2 * A t⁻¹ - t⁻¹ * dA t⁻¹) atTop (𝓝 2) := by
    have hconst : Tendsto (fun _ : ℝ ↦ (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have h := (hconst.mul hAlim).sub
      (tendsto_inv_atTop_zero.mul (hdA.tendsto.comp tendsto_inv_atTop_zero))
    simpa only [mul_one, zero_mul, sub_zero, Function.comp_apply] using h
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hDlim.eventually_const_lt zero_lt_one).and
      ((hAlim.eventually_const_lt zero_lt_one).and (hlim.eventually_lt_const hb)))
  let s := max t₀ T
  refine ⟨s, le_max_left _ _, (fun t ↦ t * (2 * A t⁻¹ - t⁻¹ * dA t⁻¹)),
    (fun t ↦ -(κ / t ^ 2)), ?_⟩
  intro t ht
  have htpos : 0 < t := ht₀.trans_le ((le_max_left t₀ T).trans ht)
  have ht0 := ne_of_gt htpos
  obtain ⟨hDt, hAt, hlt⟩ := hT t ((le_max_right t₀ T).trans ht)
  have hda : HasDerivAt A (dA t⁻¹) t⁻¹ := by
    let u := t⁻¹
    have hu : HasDerivAt (fun u : ℝ ↦ u) 1 u := hasDerivAt_id u
    have hNu : HasDerivAt N (dN u) u := by
      convert ((hu.const_mul (b * γ)).const_sub 1).sub
        ((hu.pow 2).const_mul (b * κ)) using 1 <;>
        simp [N, dN, implicitEnergyNumerator, Nat.cast_ofNat, pow_one] <;> ring
    have hDu : HasDerivAt D (dD u) u := by
      convert ((hu.const_mul (α * γ)).const_sub 1).sub
        ((hu.pow 2).const_mul ((α + 1) * κ)) using 1 <;>
        simp [D, dD, implicitEnergyDenominator, Nat.cast_ofNat, pow_one] <;> ring
    exact hNu.div hDu (ne_of_gt hDt)
  have hi := (hasDerivAt_id t).inv ht0
  have ha : HasDerivAt (implicitEnergyCoefficient α b γ κ)
      (t * (2 * A t⁻¹ - t⁻¹ * dA t⁻¹)) t := by
    have hcomp := hda.comp t hi
    have hmul := ((hasDerivAt_id t).pow 2).mul hcomp
    convert hmul using 1
    simp only [id_eq, Nat.cast_ofNat, mul_one, Function.comp_apply, Pi.pow_apply]
    field_simp [ht0] <;> ring
  have hβ : HasDerivAt (fun t : ℝ ↦ γ + κ / t) (-(κ / t ^ 2)) t := by
    convert (hi.const_mul κ).const_add γ using 1
    simp only [id_eq, div_eq_mul_inv]
    ring
  refine ⟨ha.hasDerivWithinAt, hβ.hasDerivWithinAt, mul_pos (sq_pos_of_pos htpos) hAt,
    add_pos_of_pos_of_nonneg hγ (div_nonneg hκ htpos.le), ?_, ?_⟩
  · simpa only [mul_comm b t] using mul_le_mul_of_nonneg_left hlt.le htpos.le
  · have hcoef : 1 + -(κ / t ^ 2) - α * ((γ + κ / t) / t) = D t⁻¹ := by
      dsimp [D, implicitEnergyDenominator]
      field_simp [ht0] <;> ring
    rw [hcoef]
    change t ^ 2 * (N t⁻¹ / D t⁻¹) * D t⁻¹ - t ^ 2 + b * t * (γ + κ / t) = 0
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hDt)]
    dsimp [N, implicitEnergyNumerator]
    field_simp [ht0] <;> ring

/-- Lemma 3.2 with the coefficient determined by the cancellation in (41). -/
theorem lemma_3_2_corrected {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α γ κ L b : ℝ) (f : H → ℝ) (g : H → H) (e x v acc : ℝ → H) (z : H)
    (_hα : 3 < α) (hγ : 0 < γ) (hκ : 0 ≤ κ) (hb : 2 < b) (hba : b < α - 1) (hL : 0 ≤ L)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ u, HasGradientAt f (g u) u)
    (hgLip : ∀ u w, ‖g u - g w‖ ≤ L * ‖u - w‖)
    (hz : ∀ u, f z ≤ f u) (he : ContinuousOn e (Set.Ici t₀))
    (hx : IsImplicitPerturbedTrajectory α t₀ (fun t ↦ γ + κ / t) f e x v acc)
    (hpole : ∀ t ∈ Set.Ici t₀, implicitEnergyDenominator α γ κ t⁻¹ ≠ 0)
    (hme : let a := implicitEnergyCoefficient α b γ κ
           let β := fun t : ℝ ↦ γ + κ / t
           IntegrableOn (fun t ↦ max t (max (L * |a t * β t|) (L * |a t| * β t ^ 2)) • e t)
             (Set.Ici t₀)) :
    let a := implicitEnergyCoefficient α b γ κ
    let β := fun t : ℝ ↦ γ + κ / t
    let E := implicitEnergy32 α b a β f x v z
    BddAbove (Set.range (fun t : Set.Ici t₀ ↦ E t)) ∧
      BddAbove (Set.range (fun t : Set.Ici t₀ ↦ t * ‖v t‖)) ∧
      BddAbove (Set.range (fun t : Set.Ici t₀ ↦ ‖x t - z‖)) := by
  dsimp only at hme ⊢
  let a := implicitEnergyCoefficient α b γ κ
  let β := fun t : ℝ ↦ γ + κ / t
  let E := implicitEnergy32 α b a β f x v z
  obtain ⟨s, hs, da, dβ, hcoeff⟩ := implicit_energy_coefficients t₀ α b γ κ hx.1 hb hγ hκ
  have hsub : Set.Ici s ⊆ Set.Ici t₀ := fun _ ht ↦ hs.trans ht
  have hspos := hx.1.trans_le hs
  have hxt : IsImplicitPerturbedTrajectory α s β f e x v acc := by
    refine ⟨hspos, fun t ht ↦ ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hx.2 t (hsub ht)
    exact ⟨h₁.mono hsub, h₂.mono hsub, h₃, h₄⟩
  have hxc : ContinuousOn x (Set.Ici t₀) := fun t ht ↦ (hx.2 t ht).1.continuousWithinAt
  have hvc : ContinuousOn v (Set.Ici t₀) := fun t ht ↦ (hx.2 t ht).2.1.continuousWithinAt
  have ht_ne (t : ℝ) (ht : t ∈ Set.Ici t₀) : t ≠ 0 := ne_of_gt (hx.1.trans_le ht)
  have ha : ContinuousOn a (Set.Ici t₀) := by
    have hi : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Ici t₀) := continuousOn_id.inv₀ ht_ne
    have hN : Continuous (implicitEnergyNumerator b γ κ) := by
      unfold implicitEnergyNumerator
      fun_prop
    have hD : Continuous (implicitEnergyDenominator α γ κ) := by
      unfold implicitEnergyDenominator
      fun_prop
    exact (continuousOn_id.pow 2).mul
      ((hN.comp_continuousOn hi).div (hD.comp_continuousOn hi) hpole)
  have hβ : ContinuousOn β (Set.Ici t₀) :=
    continuousOn_const.add (continuousOn_const.div continuousOn_id ht_ne)
  have hbelow : BddBelow (Set.range f) := ⟨f z, fun _ ⟨u, hu⟩ ↦ hu ▸ hz u⟩
  obtain ⟨hint, hforce⟩ :=
    implicit_energy_force s α L b a β da dβ f g e x v acc z hL (by linarith) hba hf hg hgLip
      hz (he.mono hsub) hxt hcoeff
  have htail := implicit_energy_bounds s α L b a β f e x v z E hb hba hL
    (hxc.mono hsub) (hvc.mono hsub) hspos (fun t ht ↦ (hcoeff t ht).2.2.1) hbelow
    (fun _ ↦ rfl) hforce hint (hme.mono_set hsub)
  have hEc : ContinuousOn E (Set.Ici t₀) := by
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun u ↦
      (hg u).hasFDerivAt.continuousAt
    have hpc := hxc.sub (continuousOn_const (c := z))
    have hqc := (continuousOn_const (c := b)).smul hpc |>.add (continuousOn_id.smul hvc)
    exact ((ha.mul ((hfc.comp_continuousOn (hxc.add (hβ.smul hvc))).sub continuousOn_const)).add
       (continuousOn_const.mul (hqc.norm.pow 2))).add
      (continuousOn_const.mul (hpc.norm.pow 2))
  have extend_bound (F : ℝ → ℝ) (hFc : ContinuousOn F (Set.Ici t₀))
      (hF : BddAbove (Set.range (fun t : Set.Ici s ↦ F t))) :
      BddAbove (Set.range (fun t : Set.Ici t₀ ↦ F t)) := by
    obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (hFc.mono (fun _ ht ↦ ht.1))
    obtain ⟨M, hM⟩ := hF
    refine ⟨max K M, ?_⟩
    rintro _ ⟨t, rfl⟩
    rcases le_total (t : ℝ) s with ht | ht
    · exact (hK ⟨t, ⟨t.property, ht⟩, rfl⟩).trans (le_max_left _ _)
    · exact (hM ⟨⟨t, ht⟩, rfl⟩).trans (le_max_right _ _)
  exact ⟨extend_bound E hEc htail.1,
    extend_bound _ (continuousOn_id.mul hvc.norm) htail.2.1,
    extend_bound _ (hxc.sub continuousOn_const).norm htail.2.2⟩

end AttouchFadiliKungurtsevHessianDamping2023
