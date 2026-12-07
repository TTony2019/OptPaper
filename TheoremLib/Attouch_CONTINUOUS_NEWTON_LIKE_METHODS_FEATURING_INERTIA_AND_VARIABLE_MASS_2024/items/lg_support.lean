import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.existence_support
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.asymptotic_support

set_option maxHeartbeats 3000000
namespace AttouchContinuousNewton

private theorem linear_plane_norm_bound (a b c d : ℝ) (q : ℝ × ℝ) :
    ‖(a * q.2 + b * q.1, c * q.2 + d * q.1)‖ ≤
      (|a| + |b| + |c| + |d|) * ‖q‖ := by
  have h1 : |q.1| ≤ ‖q‖ := norm_fst_le q
  have h2 : |q.2| ≤ ‖q‖ := norm_snd_le q
  have hA := mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
  have hB := mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
  have hC := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  have hD := mul_le_mul_of_nonneg_left h1 (abs_nonneg d)
  rw [Prod.norm_def]
  apply max_le
  · have hh := abs_add_le (a * q.2) (b * q.1)
    rw [abs_mul, abs_mul] at hh
    change |a * q.2 + b * q.1| ≤ _
    nlinarith [mul_nonneg (abs_nonneg c) (norm_nonneg q),
      mul_nonneg (abs_nonneg d) (norm_nonneg q)]
  · have hh := abs_add_le (c * q.2) (d * q.1)
    rw [abs_mul, abs_mul] at hh
    change |c * q.2 + d * q.1| ≤ _
    nlinarith [mul_nonneg (abs_nonneg a) (norm_nonneg q),
      mul_nonneg (abs_nonneg b) (norm_nonneg q)]

/-- A continuous two-dimensional linear system has a unique global forward
solution, with uniqueness stated on the physical time ray. -/
theorem linear_plane_global_solution
    (a b c d : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (q₀ : ℝ × ℝ) :
    ∃ q : ℝ → ℝ × ℝ, q 0 = q₀ ∧
      (∀ t, 0 ≤ t → HasDerivAt q
        (a t * (q t).2 + b t * (q t).1, c t * (q t).2 + d t * (q t).1) t) ∧
      ∀ w : ℝ → ℝ × ℝ, w 0 = q₀ →
        (∀ t, 0 ≤ t → HasDerivAt w
          (a t * (w t).2 + b t * (w t).1, c t * (w t).2 + d t * (w t).1) t) →
        ∀ t, 0 ≤ t → w t = q t := by
  let F := NewtonMomentumField (fun x : ℝ => x) a b c d
  have hFc : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2) := by
    dsimp [F, NewtonMomentumField]
    fun_prop
  have hFl := newton_momentum_uniform_local_lipschitz (fun x : ℝ => x) contDiff_id a b c d ha hb hc hd
  apply cauchy_lipschitz_global_of_apriori_bound F q₀ hFc hFl
  intro T hT q hq0 hq
  let B := fun t => |a t| + |b t| + |c t| + |d t|
  have hBc : Continuous B := ((ha.abs.add hb.abs).add hc.abs).add hd.abs
  obtain ⟨K, hK, hKb⟩ := (isCompact_Icc.image hBc).isBounded.exists_pos_norm_le
  have hFb : ∀ t ∈ Set.Icc 0 T, ∀ Q : ℝ × ℝ, ‖F t Q‖ ≤ K * ‖Q‖ := by
    intro t ht Q
    have hh : B t ≤ K := (le_abs_self _).trans (hKb _ ⟨t, ht, rfl⟩)
    exact (linear_plane_norm_bound (a t) (b t) (c t) (d t) Q).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg Q))
  refine ⟨‖q₀‖ * Real.exp (K * T) + 1, by positivity, ?_⟩
  intro t ht htT
  have hcq : ContinuousOn q (Set.Icc 0 t) := fun s hs =>
    (hq s hs.1 (hs.2.trans_lt htT)).continuousAt.continuousWithinAt
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0) (K := K) (δ := ‖q₀‖) hcq
    (fun s hs => (hq s hs.1 (hs.2.trans htT)).hasDerivWithinAt)
    (show ‖q 0‖ ≤ ‖q₀‖ by rw [hq0])
    (fun s hs => (hFb s ⟨hs.1, hs.2.le.trans htT.le⟩ (q s)).trans_eq (by ring)) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0] at hh
  have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT.le hK.le)
  have hfinal := mul_le_mul_of_nonneg_left hex (norm_nonneg q₀)
  simp only [sub_zero] at hh
  linarith

/-- Continuous scalar integral Grönwall estimate, in the error form needed
by the Liouville--Green method. -/
theorem volterra_error_bound
    (δ k : ℝ → ℝ) (hk : Continuous k) (hδ : Continuous δ)
    (hkpos : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hbound : ∀ t, 0 ≤ t → |δ t| ≤ ∫ s in (0:ℝ)..t, k s * (1 + |δ s|)) :
    ∀ t, 0 ≤ t → |δ t| ≤ Real.exp (∫ s in (0:ℝ)..t, k s) - 1 := by
  let H := fun t => 1 + ∫ s in (0:ℝ)..t, k s * (1 + |δ s|)
  let K := fun t => ∫ s in (0:ℝ)..t, k s
  have hH : ∀ t, HasDerivAt H (k t * (1 + |δ t|)) t := by
    intro t
    have hc : Continuous (fun s => k s * (1 + |δ s|)) := hk.mul (continuous_const.add hδ.abs)
    simpa only [H, zero_add] using (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add 1
  have hK : ∀ t, HasDerivAt K (k t) t := fun t => (hk.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd : ∀ t, HasDerivAt (fun s => Real.exp (-K s) * H s)
      (Real.exp (-K t) * (k t * (1 + |δ t|) - k t * H t)) t := by
    intro t
    convert ((hK t).neg.exp.mul (hH t)) using 1 <;> simp only [Pi.neg_apply] <;> ring
  have hanti : AntitoneOn (fun s => Real.exp (-K s) * H s) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ))
      ((continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)).continuousOn)
    · intro t ht
      exact (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      have hb : 1 + |δ t| ≤ H t := by have hh := hbound t (interior_subset ht); dsimp [H]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hb (hkpos t (interior_subset ht))))
  intro t ht
  have hh := hanti (show (0:ℝ) ∈ Set.Ici 0 by simp) ht ht
  have hzero : Real.exp (-K 0) * H 0 = 1 := by simp [K, H]
  change Real.exp (-K t) * H t ≤ Real.exp (-K 0) * H 0 at hh
  rw [hzero] at hh
  have hpos := Real.exp_pos (K t)
  have hmul := mul_le_mul_of_nonneg_left hh hpos.le
  have he : Real.exp (K t) * Real.exp (-K t) = 1 := by rw [← Real.exp_add]; simp
  rw [← mul_assoc, he, one_mul, mul_one] at hmul
  have hb := hbound t ht
  dsimp [H, K] at hmul
  linarith
/-- Relative LG errors in the stable normalized system satisfy the Volterra
error estimate. The second bound controls the normalized derivative as well. -/
theorem stable_normalized_lg_error
    (a φ Y V : ℝ → ℝ) (ha : Continuous a) (hφ : Continuous φ)
    (hY : Continuous Y) (hV : Continuous V)
    (hap : ∀ t, 0 ≤ t → 0 ≤ a t) (hY0 : Y 0 = 1) (hV0 : V 0 = 0)
    (hYd : ∀ t, 0 < t → HasDerivAt Y (a t * V t) t)
    (hVd : ∀ t, 0 < t → HasDerivAt V (φ t * Y t - 2 * a t * V t) t) :
    ∀ t, 0 ≤ t →
      |Y t - 1| ≤ Real.exp ((∫ s in (0:ℝ)..t, |φ s|) / 2) - 1 ∧
      |V t| ≤ 2 * (Real.exp ((∫ s in (0:ℝ)..t, |φ s|) / 2) - 1) := by
  let A := fun t => ∫ s in (0:ℝ)..t, a s
  have hAd : ∀ t, HasDerivAt A (a t) t := fun t => (ha.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 (fun t => (hAd t).continuousAt)
  have hVformula : ∀ t, 0 ≤ t → V t =
      ∫ s in (0:ℝ)..t, Real.exp (-2 * (A t - A s)) * (φ s * Y s) := by
    intro t ht
    have hd : ∀ s, 0 < s → HasDerivAt (fun u => Real.exp (2 * A u) * V u)
        (Real.exp (2 * A s) * (φ s * Y s)) s := by
      intro s hs
      convert (((hAd s).const_mul 2).exp.mul (hVd s hs)) using 1 <;>
        dsimp only [Pi.mul_apply] <;> ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((hAc.const_mul 2).rexp.mul hV).continuousOn
      (fun s hs => hd s hs.1)
      (((hAc.const_mul 2).rexp.mul (hφ.mul hY)).intervalIntegrable 0 t)
    simp only [Pi.mul_apply, hV0, mul_zero, sub_zero] at hi
    have hh := congrArg (fun z => Real.exp (-2 * A t) * z) hi
    simp only [hV0, mul_zero, sub_zero] at hh
    have he : Real.exp (-2 * A t) * Real.exp (2 * A t) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    rw [← mul_assoc, he, one_mul, ← intervalIntegral.integral_const_mul] at hh
    rw [← hh]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hδformula : ∀ t, 0 ≤ t → Y t - 1 =
      ∫ s in (0:ℝ)..t, (1 - Real.exp (-2 * (A t - A s))) / 2 * (φ s * Y s) := by
    intro t ht
    have hd : ∀ s, 0 < s → HasDerivAt (fun u => Y u + V u / 2)
        (φ s * Y s / 2) s := by
      intro s hs
      convert (hYd s hs).add ((hVd s hs).div_const 2) using 1 <;> ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hY.add (hV.div_const 2)).continuousOn (fun s hs => hd s hs.1)
      ((hφ.mul hY).div_const 2 |>.intervalIntegrable 0 t)
    simp only [Pi.add_apply, Pi.div_apply, hY0, hV0] at hi
    have heq : Y t - 1 = (∫ s in (0:ℝ)..t, φ s * Y s / 2) - V t / 2 := by linarith
    rw [heq, hVformula t ht, ← intervalIntegral.integral_div]
    have hc1 : Continuous (fun s => φ s * Y s / 2) := (hφ.mul hY).div_const 2
    have hc2 : Continuous (fun s => Real.exp (-2 * (A t - A s)) * (φ s * Y s) / 2) := by fun_prop
    have hi' : (∫ s in (0:ℝ)..t, φ s * Y s / 2 - Real.exp (-2 * (A t - A s)) * (φ s * Y s) / 2) =
        (∫ s in (0:ℝ)..t, φ s * Y s / 2) -
        (∫ s in (0:ℝ)..t, Real.exp (-2 * (A t - A s)) * (φ s * Y s) / 2) :=
      intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)
    rw [← hi']
    apply intervalIntegral.integral_congr
    intro s hs
    ring
  have hkernel : ∀ t s, 0 ≤ s → s ≤ t →
      0 ≤ Real.exp (-2 * (A t - A s)) ∧ Real.exp (-2 * (A t - A s)) ≤ 1 := by
    intro t s hs hst
    have hAs : A s ≤ A t := by
      dsimp [A]
      apply intervalIntegral.integral_mono_interval le_rfl hs hst
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        exact hap u hu.1.le
      · exact ha.intervalIntegrable 0 t
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hvolterra : ∀ t, 0 ≤ t → |Y t - 1| ≤
      ∫ s in (0:ℝ)..t, (|φ s| / 2) * (1 + |Y s - 1|) := by
    intro t ht
    rw [hδformula t ht]
    change ‖∫ s in (0:ℝ)..t, (1 - Real.exp (-2 * (A t - A s))) / 2 * (φ s * Y s)‖ ≤ _
    apply intervalIntegral.norm_integral_le_of_norm_le ht
    · filter_upwards [] with s hs
      obtain ⟨hk0, hk1⟩ := hkernel t s hs.1.le hs.2
      have hYb : |Y s| ≤ 1 + |Y s - 1| := by
        have hh := abs_sub_le (Y s) 1 0
        simpa only [sub_zero, abs_one, add_comm] using hh
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg (sub_nonneg.2 hk1) (by norm_num : (0:ℝ) ≤ 2))]
      calc
        (1 - Real.exp (-2 * (A t - A s))) / 2 * (|φ s| * |Y s|) ≤
            (1 / 2 : ℝ) * (|φ s| * |Y s|) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = |φ s| / 2 * |Y s| := by ring
        _ ≤ |φ s| / 2 * (1 + |Y s - 1|) :=
          mul_le_mul_of_nonneg_left hYb (by positivity)
    · exact ((hφ.abs.div_const 2).mul (continuous_const.add ((hY.sub continuous_const).abs))).intervalIntegrable 0 t
  have hδbound := volterra_error_bound (fun t => Y t - 1) (fun t => |φ t| / 2)
    (hφ.abs.div_const 2) (hY.sub continuous_const) (fun t ht => by positivity) hvolterra
  have hYbound : ∀ t, 0 ≤ t → |Y t| ≤ Real.exp ((∫ s in (0:ℝ)..t, |φ s|) / 2) := by
    intro t ht
    have hh := hδbound t ht
    rw [intervalIntegral.integral_div] at hh
    have htri := abs_sub_le (Y t) 1 0
    simp only [sub_zero, abs_one] at htri
    linarith
  intro t ht
  refine ⟨by simpa only [intervalIntegral.integral_div] using hδbound t ht, ?_⟩
  rw [hVformula t ht]
  let Φ := fun s => (∫ u in (0:ℝ)..s, |φ u|) / 2
  have hΦd : ∀ s, HasDerivAt Φ (|φ s| / 2) s := fun s =>
    ((hφ.abs.integral_hasStrictDerivAt 0 s).hasDerivAt.div_const 2)
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 (fun s => (hΦd s).continuousAt)
  have hnorm : |∫ s in (0:ℝ)..t, Real.exp (-2 * (A t - A s)) * (φ s * Y s)| ≤
      ∫ s in (0:ℝ)..t, |φ s| * Real.exp (Φ s) := by
    change ‖∫ s in (0:ℝ)..t, Real.exp (-2 * (A t - A s)) * (φ s * Y s)‖ ≤ _
    apply intervalIntegral.norm_integral_le_of_norm_le ht
    · filter_upwards [] with s hs
      obtain ⟨hk0, hk1⟩ := hkernel t s hs.1.le hs.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk0]
      have hy := hYbound s hs.1.le
      dsimp [Φ]
      calc
        Real.exp (-2 * (A t - A s)) * (|φ s| * |Y s|) ≤ |φ s| * |Y s| :=
          mul_le_of_le_one_left (by positivity) hk1
        _ ≤ |φ s| * Real.exp ((∫ u in (0:ℝ)..s, |φ u|) / 2) := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    · exact (hφ.abs.mul hΦc.rexp).intervalIntegrable 0 t
  have hd : ∀ s, HasDerivAt (fun u => 2 * Real.exp (Φ u))
      (|φ s| * Real.exp (Φ s)) s := by
    intro s
    convert ((hΦd s).exp.const_mul 2) using 1 <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s) ((hφ.abs.mul hΦc.rexp).intervalIntegrable 0 t)
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  rw [hi, hΦ0, Real.exp_zero] at hnorm
  dsimp [Φ] at hnorm
  linarith
/-- A linear system with continuous coefficients also has a solution for all
real times. Forward and backward solutions are glued with matching derivatives. -/
theorem linear_plane_entire_solution
    (a b c d : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (q₀ : ℝ × ℝ) :
    ∃ q : ℝ → ℝ × ℝ, q 0 = q₀ ∧ Continuous q ∧ ∀ t, HasDerivAt q
      (a t * (q t).2 + b t * (q t).1, c t * (q t).2 + d t * (q t).1) t := by
  obtain ⟨u, hu0, hu, _⟩ := linear_plane_global_solution a b c d ha hb hc hd q₀
  obtain ⟨v, hv0, hv, _⟩ := linear_plane_global_solution
    (fun t => -a (-t)) (fun t => -b (-t)) (fun t => -c (-t)) (fun t => -d (-t))
    (ha.comp continuous_neg |>.neg) (hb.comp continuous_neg |>.neg)
    (hc.comp continuous_neg |>.neg) (hd.comp continuous_neg |>.neg) q₀
  let w := fun t => v (-t)
  have hw : ∀ t, t ≤ 0 → HasDerivAt w
      (a t * (w t).2 + b t * (w t).1, c t * (w t).2 + d t * (w t).1) t := by
    intro t ht
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := by simpa using (hasDerivAt_id t).neg
    have hh := (hv (-t) (by linarith)).scomp t hneg
    convert hh using 1 <;> simp [w, Prod.smul_mk, smul_eq_mul] <;> ring <;> simp
  let q := fun t => if 0 ≤ t then u t else w t
  have hq0 : q 0 = q₀ := by simp [q, hu0]
  have hq : ∀ t, HasDerivAt q
      (a t * (q t).2 + b t * (q t).1, c t * (q t).2 + d t * (q t).1) t := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have heq : q =ᶠ[nhds t] w := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        change s < 0 at hs
        simp [q, not_le.mpr hs]
      have hh := (hw t ht.le).congr_of_eventuallyEq heq
      simpa only [q, if_neg (not_le.mpr ht)] using hh
    · have hu' := hu 0 le_rfl
      have hw' := hw 0 le_rfl
      have hup : HasDerivWithinAt q
          (a 0 * q₀.2 + b 0 * q₀.1, c 0 * q₀.2 + d 0 * q₀.1) (Set.Ici 0) 0 := by
        rw [hu0] at hu'
        apply hu'.hasDerivWithinAt.congr
        · intro s hs
          change 0 ≤ s at hs
          simp [q, hs]
        · simp [q]
      have hwp : HasDerivWithinAt q
          (a 0 * q₀.2 + b 0 * q₀.1, c 0 * q₀.2 + d 0 * q₀.1) (Set.Iic 0) 0 := by
        have hw0 : w 0 = q₀ := by simp [w, hv0]
        rw [hw0] at hw'
        apply hw'.hasDerivWithinAt.congr
        · intro s hs
          change s ≤ 0 at hs
          rcases eq_or_lt_of_le hs with h | h
          · subst s; simp [q, w, hu0, hv0]
          · simp [q, not_le.mpr h]
        · simp [q, w, hu0, hv0]
      have hh := hup.union hwp
      rw [Set.Ici_union_Iic] at hh
      simpa only [hq0] using hh.hasDerivAt (by simp)
    · have heq : q =ᶠ[nhds t] u := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        change 0 < s at hs
        simp [q, hs.le]
      have hh := (hu t ht.le).congr_of_eventuallyEq heq
      simpa only [q, if_pos ht.le] using hh
  exact ⟨q, hq0, continuous_iff_continuousAt.2 (fun t => (hq t).continuousAt), hq⟩
/-- Normalized recessive solution with terminal data at an arbitrary finite
endpoint. This corrects the sign of the tail error estimate. -/
theorem terminal_normalized_lg_solution
    (a φ : ℝ → ℝ) (ha : Continuous a) (hφ : Continuous φ)
    (hap : ∀ t, 0 ≤ a t) (T : ℝ) :
    ∃ Y V : ℝ → ℝ, Continuous Y ∧ Continuous V ∧ Y T = 1 ∧ V T = 0 ∧
      (∀ t, HasDerivAt Y (a t * V t) t) ∧
      (∀ t, HasDerivAt V (φ t * Y t + 2 * a t * V t) t) ∧
      ∀ t, t ≤ T →
        |Y t - 1| ≤ Real.exp ((∫ s in t..T, |φ s|) / 2) - 1 ∧
        |V t| ≤ 2 * (Real.exp ((∫ s in t..T, |φ s|) / 2) - 1) := by
  obtain ⟨q, hq0, hqc, hq⟩ := linear_plane_entire_solution
    (fun t => a (t + T)) (fun _ => 0) (fun t => 2 * a (t + T)) (fun t => φ (t + T))
    (ha.comp (continuous_id.add continuous_const)) continuous_const
    (continuous_const.mul (ha.comp (continuous_id.add continuous_const)))
    (hφ.comp (continuous_id.add continuous_const)) (1, 0)
  let Y := fun t => (q (t - T)).1
  let V := fun t => (q (t - T)).2
  have hY : Continuous Y := continuous_fst.comp (hqc.comp (continuous_id.sub continuous_const))
  have hV : Continuous V := continuous_snd.comp (hqc.comp (continuous_id.sub continuous_const))
  have hYT : Y T = 1 := by simp [Y, hq0]
  have hVT : V T = 0 := by simp [V, hq0]
  have hYd : ∀ t, HasDerivAt Y (a t * V t) t := by
    intro t
    have hshift : HasDerivAt (fun s : ℝ => s - T) 1 t := by simpa using (hasDerivAt_id t).sub_const T
    have hh := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (t - T) (hq (t - T))).comp t hshift
    convert hh using 1 <;> simp [Y, V]
  have hVd : ∀ t, HasDerivAt V (φ t * Y t + 2 * a t * V t) t := by
    intro t
    have hshift : HasDerivAt (fun s : ℝ => s - T) 1 t := by simpa using (hasDerivAt_id t).sub_const T
    have hh := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (t - T) (hq (t - T))).comp t hshift
    convert hh using 1 <;> simp [Y, V, add_comm]
  refine ⟨Y, V, hY, hV, hYT, hVT, hYd, hVd, ?_⟩
  let Yr := fun s => Y (T - s)
  let Vr := fun s => -V (T - s)
  have hYr : Continuous Yr := hY.comp (continuous_const.sub continuous_id)
  have hVr : Continuous Vr := (hV.comp (continuous_const.sub continuous_id)).neg
  have hYrd : ∀ s, 0 < s → HasDerivAt Yr (a (T - s) * Vr s) s := by
    intro s hs
    have hshift : HasDerivAt (fun u : ℝ => T - u) (-1) s := by simpa using (hasDerivAt_id s).const_sub T
    convert (hYd (T - s)).comp s hshift using 1 <;> simp [Yr, Vr] <;> ring
  have hVrd : ∀ s, 0 < s → HasDerivAt Vr (φ (T - s) * Yr s - 2 * a (T - s) * Vr s) s := by
    intro s hs
    have hshift : HasDerivAt (fun u : ℝ => T - u) (-1) s := by simpa using (hasDerivAt_id s).const_sub T
    convert ((hVd (T - s)).comp s hshift).neg using 1 <;> simp [Yr, Vr] <;> ring
  have hb := stable_normalized_lg_error (fun s => a (T - s)) (fun s => φ (T - s)) Yr Vr
    (ha.comp (continuous_const.sub continuous_id)) (hφ.comp (continuous_const.sub continuous_id))
    hYr hVr (fun s hs => hap (T - s)) (by simpa [Yr] using hYT)
    (by simp [Vr, hVT]) hYrd hVrd
  intro t ht
  have hh := hb (T - t) (sub_nonneg.2 ht)
  have hi : (∫ s in (0:ℝ)..(T - t), |φ (T - s)|) = ∫ s in t..T, |φ s| := by
    simpa only [sub_sub_cancel, sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun s => |φ s|) T (a := 0) (b := T - t)
  rw [hi] at hh
  simpa only [Yr, Vr, sub_sub_cancel, abs_neg] using hh
/-- Superposition for the normalized LG system, proved using uniqueness of
its continuous linear initial-value problem. -/
theorem normalized_lg_superposition
    (a φ : ℝ → ℝ) (ha : Continuous a) (hφ : Continuous φ) (σ : ℝ)
    (q q₁ q₂ : ℝ → ℝ × ℝ)
    (hq : ∀ t, HasDerivAt q (a t * (q t).2, φ t * (q t).1 - 2 * σ * a t * (q t).2) t)
    (hq₁ : ∀ t, HasDerivAt q₁ (a t * (q₁ t).2, φ t * (q₁ t).1 - 2 * σ * a t * (q₁ t).2) t)
    (hq₂ : ∀ t, HasDerivAt q₂ (a t * (q₂ t).2, φ t * (q₂ t).1 - 2 * σ * a t * (q₂ t).2) t)
    (h₁0 : q₁ 0 = (1, 0)) (h₂0 : q₂ 0 = (0, 1)) :
    ∀ t, 0 ≤ t → q t = (q 0).1 • q₁ t + (q 0).2 • q₂ t := by
  let w := fun t => (q 0).1 • q₁ t + (q 0).2 • q₂ t
  have hw0 : w 0 = q 0 := by simp [w, h₁0, h₂0, Prod.smul_mk, Prod.ext_iff, smul_eq_mul]
  have hw : ∀ t, HasDerivAt w
      (a t * (w t).2, φ t * (w t).1 - 2 * σ * a t * (w t).2) t := by
    intro t
    convert ((hq₁ t).const_smul (q 0).1).add ((hq₂ t).const_smul (q 0).2) using 1
    ext <;> simp [w, Prod.smul_mk, smul_eq_mul] <;> ring
  obtain ⟨z, hz0, hz, huniq⟩ := linear_plane_global_solution a (fun _ => 0)
    (fun t => -2 * σ * a t) φ ha continuous_const (continuous_const.mul ha) hφ (q 0)
  have hqz := huniq q rfl (by intro t ht; convert hq t using 1 <;> simp <;> ring)
  have hwz := huniq w hw0 (by intro t ht; convert hw t using 1 <;> simp <;> ring)
  exact fun t ht => (hqz t ht).trans (hwz t ht).symm
/-- The recessive normalized LG solution on the infinite ray is obtained as a
limit of terminal initial-value problems. No asymptotic error is assumed. -/
theorem infinite_normalized_lg_solution
    (a φ : ℝ → ℝ) (ha : Continuous a) (hφ : Continuous φ)
    (hap : ∀ t, 0 ≤ a t)
    (hi : MeasureTheory.IntegrableOn (fun t => |φ t|) (Set.Ici 0)) :
    ∃ Y V : ℝ → ℝ, Continuous Y ∧ Continuous V ∧
      (∀ t, HasDerivAt Y (a t * V t) t) ∧
      (∀ t, HasDerivAt V (φ t * Y t + 2 * a t * V t) t) ∧
      ∀ t, 0 ≤ t →
        |Y t - 1| ≤ Real.exp ((∫ s in Set.Ici t, |φ s|) / 2) - 1 ∧
        |V t| ≤ 2 * (Real.exp ((∫ s in Set.Ici t, |φ s|) / 2) - 1) := by
  classical
  have hex : ∀ N : ℕ, ∃ Y V : ℝ → ℝ, Continuous Y ∧ Continuous V ∧ Y N = 1 ∧ V N = 0 ∧
      (∀ t, HasDerivAt Y (a t * V t) t) ∧
      (∀ t, HasDerivAt V (φ t * Y t + 2 * a t * V t) t) ∧
      ∀ t : ℝ, t ≤ (N : ℝ) →
        |Y t - 1| ≤ Real.exp ((∫ s in t..(N:ℝ), |φ s|) / 2) - 1 ∧
        |V t| ≤ 2 * (Real.exp ((∫ s in t..(N:ℝ), |φ s|) / 2) - 1) :=
    fun N => terminal_normalized_lg_solution a φ ha hφ hap N
  choose Y V hY hV hYN hVN hYd hVd hbound using hex
  let q := fun N t => (Y N t, V N t)
  have hqd : ∀ N t, HasDerivAt (q N)
      (a t * (q N t).2, φ t * (q N t).1 + 2 * a t * (q N t).2) t :=
    fun N t => (hYd N t).prodMk (hVd N t)
  obtain ⟨q₁, h₁0, h₁c, h₁d⟩ := linear_plane_entire_solution a (fun _ => 0)
    (fun t => 2 * a t) φ ha continuous_const (continuous_const.mul ha) hφ (1, 0)
  obtain ⟨q₂, h₂0, h₂c, h₂d⟩ := linear_plane_entire_solution a (fun _ => 0)
    (fun t => 2 * a t) φ ha continuous_const (continuous_const.mul ha) hφ (0, 1)
  have hsuper : ∀ N t, 0 ≤ t → q N t = Y N 0 • q₁ t + V N 0 • q₂ t := by
    intro N
    apply normalized_lg_superposition a φ ha hφ (-1) (q N) q₁ q₂
    · intro t; convert hqd N t using 1 <;> simp <;> ring
    · intro t; convert h₁d t using 1 <;> simp <;> ring
    · intro t; convert h₂d t using 1 <;> simp <;> ring
    · exact h₁0
    · exact h₂0
  let I := ∫ s in Set.Ici (0:ℝ), |φ s|
  have hI : 0 ≤ I := MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
  have hintle : ∀ N : ℕ, (∫ s in (0:ℝ)..(N:ℝ), |φ s|) ≤ I := by
    intro N
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
    exact MeasureTheory.setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      (Filter.Eventually.of_forall (fun s hs => hs.1.le))
  let B := 3 * Real.exp (I / 2) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hqB : ∀ N, q N 0 ∈ Metric.closedBall (0 : ℝ × ℝ) B := by
    intro N
    have h := hbound N 0 (Nat.cast_nonneg N)
    have he := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hintle N) (by norm_num : (0:ℝ) ≤ 2))
    have hYtri : |Y N 0| ≤ |Y N 0 - 1| + 1 := by
      simpa using abs_sub_le (Y N 0) 1 0
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (by change |Y N 0| ≤ B; dsimp [B]; linarith [Real.exp_pos (I/2)])
      (by change |V N 0| ≤ B; dsimp [B]; linarith [Real.exp_pos (I/2)])
  obtain ⟨L, hLB, ρ, hρ, hlim⟩ := (isCompact_closedBall (0 : ℝ × ℝ) B).tendsto_subseq hqB
  let Q := fun t => L.1 • q₁ t + L.2 • q₂ t
  have hQc : Continuous Q := (h₁c.const_smul L.1).add (h₂c.const_smul L.2)
  have hQd : ∀ t, HasDerivAt Q
      (a t * (Q t).2, φ t * (Q t).1 + 2 * a t * (Q t).2) t := by
    intro t
    convert ((h₁d t).const_smul L.1).add ((h₂d t).const_smul L.2) using 1
    ext <;> simp [Q, smul_eq_mul] <;> ring
  have hpoint : ∀ t, 0 ≤ t → Filter.Tendsto (fun N => q (ρ N) t) Filter.atTop (nhds (Q t)) := by
    intro t ht
    have hh := (((continuous_fst.tendsto L).comp hlim).smul_const (q₁ t)).add (((continuous_snd.tendsto L).comp hlim).smul_const (q₂ t))
    apply hh.congr'
    exact Filter.Eventually.of_forall (fun N => (hsuper (ρ N) t ht).symm)
  refine ⟨fun t => (Q t).1, fun t => (Q t).2,
    continuous_fst.comp hQc, continuous_snd.comp hQc, ?_, ?_, ?_⟩
  · intro t
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hQd t)
  · intro t
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hQd t)
  · intro t ht
    have hρtop : Filter.Tendsto (fun N => (ρ N : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hρ.tendsto_atTop
    have htail := MeasureTheory.intervalIntegral_tendsto_integral_Ioi t
      (hi.mono_set (fun s hs => ht.trans hs.le)) hρtop
    rw [← MeasureTheory.integral_Ici_eq_integral_Ioi] at htail
    have hboundlim := ((htail.div_const 2).rexp.sub_const 1)
    have hev : ∀ᶠ N in Filter.atTop, t ≤ (ρ N : ℝ) :=
      hρtop.eventually (Filter.eventually_ge_atTop t)
    constructor
    · apply le_of_tendsto_of_tendsto ((((continuous_fst.tendsto (Q t)).comp (hpoint t ht)).sub_const 1).abs) hboundlim
      filter_upwards [hev] with N hN
      exact (hbound (ρ N) t hN).1
    · apply le_of_tendsto_of_tendsto (((continuous_snd.tendsto (Q t)).comp (hpoint t ht)).abs) (hboundlim.const_mul 2)
      filter_upwards [hev] with N hN
      exact (hbound (ρ N) t hN).2
/-- Undoing the normalized LG system gives an exact solution of `z'' = r z`.
The identity is local on the positive ray and hence imposes no conditions on
an irrelevant negative-time extension of `r`. -/
theorem normalized_lg_to_scalar_ode
    (r φ Y V : ℝ → ℝ) (σ : ℝ) (hσ : σ^2 = 1)
    (hr : ∀ t, 0 ≤ t → 0 < r t)
    (hrC : ∀ t, 0 < t → ContDiffAt ℝ 2 r t)
    (hY : ∀ t, 0 < t → HasDerivAt Y (Real.sqrt (r t) * V t) t)
    (hV : ∀ t, 0 < t → HasDerivAt V
      (φ t * Y t - 2 * σ * Real.sqrt (r t) * V t) t)
    (hφ : ∀ t, 0 < t → φ t =
      (4 * r t * deriv (deriv r) t - 5 * (deriv r t)^2) / (16 * (r t)^(5/2:ℝ)))
    (hc : ContinuousOn r (Set.Ici 0)) :
    let z := fun t => (r t)^(-1/4:ℝ) *
      Real.exp (σ * ∫ s in (0:ℝ)..t, Real.sqrt (r s)) * Y t
    ∀ t, 0 < t → HasDerivAt z (deriv z t) t ∧
      HasDerivAt (deriv z) (r t * z t) t := by
  intro z
  let A := fun t => ∫ s in (0:ℝ)..t, Real.sqrt (r s)
  let B := fun t => (r t)^(-1/4:ℝ) * Real.exp (σ * A t)
  let c := fun t => -(deriv r t) / (4 * r t)
  let a := fun t => Real.sqrt (r t)
  have hAd : ∀ t, 0 < t → HasDerivAt A (a t) t := by
    intro t ht
    have hs : ContinuousOn (fun s => Real.sqrt (r s)) (Set.Ici 0) :=
      Real.continuous_sqrt.comp_continuousOn hc
    exact intervalIntegral.integral_hasDerivAt_right
      (hs.mono Set.Icc_subset_Ici_self |>.intervalIntegrable_of_Icc ht.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hs.mono Set.Ioi_subset_Ici_self) t ht)
      (hs.continuousAt (Ici_mem_nhds ht))
  have hb : ∀ t, 0 < t → HasDerivAt B (B t * (c t + σ * a t)) t := by
    intro t ht
    have hp := ((hrC t ht).differentiableAt (by norm_num)).hasDerivAt
    have hh := (hp.rpow_const (p := (-1/4:ℝ)) (Or.inl (hr t ht.le).ne')).mul
      ((hAd t ht).const_mul σ).exp
    convert hh using 1
    dsimp [B, c]
    have he : (r t)^(-1/4-1:ℝ) = (r t)^(-1/4:ℝ) / r t := by
      rw [Real.rpow_sub (hr t ht.le), Real.rpow_one]
    rw [he]
    ring
  have ha : ∀ t, 0 < t → HasDerivAt a (deriv r t / (2 * a t)) t := by
    intro t ht
    exact (((hrC t ht).differentiableAt (by norm_num)).hasDerivAt).sqrt (hr t ht.le).ne'
  have hc' : ∀ t, 0 < t → HasDerivAt c
      (-(deriv (deriv r) t) / (4 * r t) + (deriv r t)^2 / (4 * (r t)^2)) t := by
    intro t ht
    have hp := ((hrC t ht).differentiableAt (by norm_num)).hasDerivAt
    have hpp := (((hrC t ht).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    convert hpp.neg.div (hp.const_mul 4) (by have h := hr t ht.le; positivity) using 1
    dsimp [c]
    field_simp
    ring
  let Z₁ := fun t => B t * ((c t + σ * a t) * Y t + a t * V t)
  have hz : ∀ t, 0 < t → HasDerivAt z (Z₁ t) t := by
    intro t ht
    convert (hb t ht).mul (hY t ht) using 1 <;> dsimp [z, Z₁, B, A, a] <;> ring
  have hZ₁ : ∀ t, 0 < t → HasDerivAt Z₁ (r t * z t) t := by
    intro t ht
    have hh := (hb t ht).mul ((((hc' t ht).add ((ha t ht).const_mul σ)).mul (hY t ht)).add
      ((ha t ht).mul (hV t ht)))
    convert hh using 1
    dsimp [Z₁, z, B, A, c, a]
    rw [hφ t ht]
    have hs : Real.sqrt (r t)^2 = r t := Real.sq_sqrt (hr t ht.le).le
    have hp5 : (r t)^(5/2:ℝ) = (r t)^2 * Real.sqrt (r t) := by
      rw [show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add (hr t ht.le),
        Real.rpow_two, ← Real.sqrt_eq_rpow]
    rw [hp5]
    field_simp [(hr t ht.le).ne', (Real.sqrt_pos.2 (hr t ht.le)).ne']
    ring_nf
    simp only [hσ, hs]
    rw [show Real.sqrt (r t)^3 = r t * Real.sqrt (r t) by rw [pow_succ, hs]]
    ring
  intro t ht
  refine ⟨by simpa only [(hz t ht).deriv] using hz t ht, ?_⟩
  apply (hZ₁ t ht).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (hz s hs).deriv
/-- Grönwall with an initial error allowance. -/
theorem volterra_error_bound_with_initial
    (δ k : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hk : Continuous k) (hδ : Continuous δ)
    (hkpos : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hbound : ∀ t, 0 ≤ t → |δ t| ≤ c + ∫ s in (0:ℝ)..t, k s * (1 + |δ s|)) :
    ∀ t, 0 ≤ t → |δ t| ≤ (1 + c) * Real.exp (∫ s in (0:ℝ)..t, k s) - 1 := by
  let H := fun t => 1 + c + ∫ s in (0:ℝ)..t, k s * (1 + |δ s|)
  let K := fun t => ∫ s in (0:ℝ)..t, k s
  have hH : ∀ t, HasDerivAt H (k t * (1 + |δ t|)) t := by
    intro t
    have hx : Continuous (fun s => k s * (1 + |δ s|)) := hk.mul (continuous_const.add hδ.abs)
    simpa only [H, zero_add] using (hx.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (1+c)
  have hK : ∀ t, HasDerivAt K (k t) t := fun t => (hk.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hd : ∀ t, HasDerivAt (fun s => Real.exp (-K s) * H s)
      (Real.exp (-K t) * (k t * (1 + |δ t|) - k t * H t)) t := by
    intro t
    convert ((hK t).neg.exp.mul (hH t)) using 1 <;> simp only [Pi.neg_apply] <;> ring
  have hanti : AntitoneOn (fun s => Real.exp (-K s) * H s) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ))
      ((continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)).continuousOn)
    · intro t ht; exact (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      have hb : 1 + |δ t| ≤ H t := by have hh := hbound t (interior_subset ht); dsimp [H]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hb (hkpos t (interior_subset ht))))
  intro t ht
  have hh := hanti (show (0:ℝ) ∈ Set.Ici 0 by simp) ht ht
  change Real.exp (-K t) * H t ≤ Real.exp (-K 0) * H 0 at hh
  have hzero : Real.exp (-K 0) * H 0 = 1+c := by simp [K, H]
  rw [hzero] at hh
  have hmul := mul_le_mul_of_nonneg_left hh (Real.exp_pos (K t)).le
  have he : Real.exp (K t) * Real.exp (-K t) = 1 := by rw [← Real.exp_add]; simp
  rw [← mul_assoc, he, one_mul] at hmul
  have hb := hbound t ht
  dsimp [H, K] at hmul
  nlinarith only [hmul, hb]

/-- The growing normalized mode allows an arbitrary initial companion. This
permits selection of a genuine basis even if the zero-companion mode happens
to coincide with the recessive solution. -/
theorem stable_lg_error_with_initial_companion
    (a φ Y V : ℝ → ℝ) (ha : Continuous a) (hφ : Continuous φ)
    (hY : Continuous Y) (hV : Continuous V)
    (hap : ∀ t, 0 ≤ t → 0 ≤ a t) (hY0 : Y 0 = 1)
    (hYd : ∀ t, 0 < t → HasDerivAt Y (a t * V t) t)
    (hVd : ∀ t, 0 < t → HasDerivAt V (φ t * Y t - 2 * a t * V t) t) :
    ∀ t, 0 ≤ t → |Y t - 1| ≤
      (1 + |V 0| / 2) * Real.exp ((∫ s in (0:ℝ)..t, |φ s|) / 2) - 1 := by
  let A := fun t => ∫ s in (0:ℝ)..t, a s
  have hAd : ∀ t, HasDerivAt A (a t) t := fun t => (ha.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 (fun t => (hAd t).continuousAt)
  have hVformula : ∀ t, 0 ≤ t → V t = Real.exp (-2 * A t) * V 0 +
      ∫ s in (0:ℝ)..t, Real.exp (-2 * (A t - A s)) * (φ s * Y s) := by
    intro t ht
    have hd : ∀ s, 0 < s → HasDerivAt (fun u => Real.exp (2 * A u) * V u)
        (Real.exp (2 * A s) * (φ s * Y s)) s := by
      intro s hs
      convert (((hAd s).const_mul 2).exp.mul (hVd s hs)) using 1 <;> dsimp only [Pi.mul_apply] <;> ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((hAc.const_mul 2).rexp.mul hV).continuousOn (fun s hs => hd s hs.1)
      (((hAc.const_mul 2).rexp.mul (hφ.mul hY)).intervalIntegrable 0 t)
    simp only [Pi.mul_apply] at hi
    have hh := congrArg (fun z => Real.exp (-2 * A t) * z) hi
    have he : Real.exp (-2 * A t) * Real.exp (2 * A t) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    have hA0 : A 0 = 0 := by simp [A]
    dsimp only at hh
    rw [hA0, mul_zero, Real.exp_zero, one_mul, mul_sub, ← mul_assoc, he, one_mul,
      ← intervalIntegral.integral_const_mul] at hh
    have hk : (∫ s in (0:ℝ)..t, Real.exp (-2 * A t) * (Real.exp (2 * A s) * (φ s * Y s))) =
        ∫ s in (0:ℝ)..t, Real.exp (-2 * (A t - A s)) * (φ s * Y s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hk] at hh
    linarith
  have hδformula : ∀ t, 0 ≤ t → Y t - 1 =
      V 0 / 2 * (1 - Real.exp (-2 * A t)) +
      ∫ s in (0:ℝ)..t, (1 - Real.exp (-2 * (A t - A s))) / 2 * (φ s * Y s) := by
    intro t ht
    have hd : ∀ s, 0 < s → HasDerivAt (fun u => Y u + V u / 2) (φ s * Y s / 2) s := by
      intro s hs
      convert (hYd s hs).add ((hVd s hs).div_const 2) using 1 <;> ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hY.add (hV.div_const 2)).continuousOn (fun s hs => hd s hs.1)
      ((hφ.mul hY).div_const 2 |>.intervalIntegrable 0 t)
    simp only [Pi.add_apply, hY0] at hi
    have hraw : Y t - 1 = (∫ s in (0:ℝ)..t, φ s * Y s / 2) + V 0 / 2 - V t / 2 := by linarith
    rw [hraw, hVformula t ht]
    have hc1 : Continuous (fun s => φ s * Y s / 2) := (hφ.mul hY).div_const 2
    have hc2 : Continuous (fun s => Real.exp (-2 * (A t - A s)) * (φ s * Y s) / 2) := by fun_prop
    have heq : (∫ s in (0:ℝ)..t, (1 - Real.exp (-2 * (A t - A s))) / 2 * (φ s * Y s)) =
        (∫ s in (0:ℝ)..t, φ s * Y s / 2) -
          (∫ s in (0:ℝ)..t, Real.exp (-2 * (A t - A s)) * (φ s * Y s)) / 2 := by
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub
        (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
      apply intervalIntegral.integral_congr
      intro s hs
      ring
    rw [heq]
    ring
  have hkernel : ∀ t s, 0 ≤ s → s ≤ t →
      0 ≤ Real.exp (-2 * (A t - A s)) ∧ Real.exp (-2 * (A t - A s)) ≤ 1 := by
    intro t s hs hst
    have hAs : A s ≤ A t := by
      apply intervalIntegral.integral_mono_interval le_rfl hs hst
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        exact hap u hu.1.le
      · exact ha.intervalIntegrable 0 t
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hb : ∀ t, 0 ≤ t → |Y t - 1| ≤ |V 0| / 2 +
      ∫ s in (0:ℝ)..t, (|φ s| / 2) * (1 + |Y s - 1|) := by
    intro t ht
    have hk0 := hkernel t 0 le_rfl ht
    have hA0 : A 0 = 0 := by simp [A]
    rw [hA0, sub_zero] at hk0
    have hinit : |V 0 / 2 * (1 - Real.exp (-2 * A t))| ≤ |V 0| / 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_nonneg (by linarith : 0 ≤ 1 - Real.exp (-2 * A t))]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    have hint : ‖∫ s in (0:ℝ)..t, (1 - Real.exp (-2 * (A t - A s))) / 2 * (φ s * Y s)‖ ≤
        ∫ s in (0:ℝ)..t, (|φ s| / 2) * (1 + |Y s - 1|) := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht
      · filter_upwards [] with s hs
        obtain ⟨hk0, hk1⟩ := hkernel t s hs.1.le hs.2
        have hYb : |Y s| ≤ 1 + |Y s - 1| := by simpa only [sub_zero, abs_one, add_comm] using abs_sub_le (Y s) 1 0
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (div_nonneg (sub_nonneg.2 hk1) (by norm_num : (0:ℝ) ≤ 2))]
        calc
          _ ≤ (1/2:ℝ) * (|φ s| * |Y s|) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = |φ s| / 2 * |Y s| := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hYb (by positivity)
      · exact ((hφ.abs.div_const 2).mul (continuous_const.add ((hY.sub continuous_const).abs))).intervalIntegrable 0 t
    rw [hδformula t ht]
    have htri := abs_add_le (V 0 / 2 * (1 - Real.exp (-2 * A t)))
      (∫ s in (0:ℝ)..t, (1 - Real.exp (-2 * (A t - A s))) / 2 * (φ s * Y s))
    change |∫ s in (0:ℝ)..t, (1 - Real.exp (-2 * (A t - A s))) / 2 * (φ s * Y s)| ≤ _ at hint
    linarith
  have hh := volterra_error_bound_with_initial (fun t => Y t - 1) (fun t => |φ t| / 2)
    (|V 0|/2) (by positivity) (hφ.abs.div_const 2) (hY.sub continuous_const)
    (fun t ht => by positivity) hb
  simpa only [intervalIntegral.integral_div] using hh
/-- Integrable tails vanish, including the endpoint convention used by LG. -/
theorem lg_tail_integral_tendsto_zero
    (f : ℝ → ℝ) (hi : MeasureTheory.IntegrableOn f (Set.Ici 0)) :
    Filter.Tendsto (fun t => ∫ s in Set.Ici t, f s) Filter.atTop (nhds 0) := by
  have hi0 : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hi
  have hprefix := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hi0
    (Filter.tendsto_id : Filter.Tendsto (fun t : ℝ => t) Filter.atTop Filter.atTop)
  have hh : Filter.Tendsto (fun t => (∫ s in Set.Ioi (0:ℝ), f s) - ∫ s in (0:ℝ)..t, f s)
      Filter.atTop (nhds 0) := by simpa only [id_eq, sub_self] using (tendsto_const_nhds (x := ∫ s in Set.Ioi (0:ℝ), f s)).sub hprefix
  apply hh.congr'
  filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
  have hit : MeasureTheory.IntegrableOn f (Set.Ioi t) := hi.mono_set (fun s hs => ht.trans hs.le)
  have he := intervalIntegral.integral_interval_add_Ioi hi0 hit
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  linarith

/-- A normalized recessive mode with vanishing tail errors cannot have zero
position and companion simultaneously at the initial time. -/
theorem normalized_recessive_initial_nonzero
    (a φ Y V : ℝ → ℝ) (ha : Continuous a) (hφ : Continuous φ)
    (hi : MeasureTheory.IntegrableOn (fun t => |φ t|) (Set.Ici 0))
    (hYd : ∀ t, 0 ≤ t → HasDerivAt Y (a t * V t) t)
    (hVd : ∀ t, 0 ≤ t → HasDerivAt V (φ t * Y t + 2 * a t * V t) t)
    (he : ∀ t, 0 ≤ t → |Y t - 1| ≤ Real.exp ((∫ s in Set.Ici t, |φ s|) / 2) - 1) :
    Y 0 ≠ 0 ∨ V 0 ≠ 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨hY0, hV0⟩ := hn
  obtain ⟨q, hq0, hqd, huniq⟩ := linear_plane_global_solution a (fun _ => 0)
    (fun t => 2*a t) φ ha continuous_const (continuous_const.mul ha) hφ (0,0)
  have hyq := huniq (fun t => (Y t, V t)) (by simp [hY0, hV0]) (by
    intro t ht
    simpa only [zero_mul, add_zero, add_comm] using (hYd t ht).prodMk (hVd t ht))
  have hzq := huniq (fun _ => (0,0)) rfl (by intro t ht; simpa using hasDerivAt_const t (0:ℝ × ℝ))
  have hyzero : ∀ t, 0 ≤ t → Y t = 0 := by
    intro t ht
    exact congrArg Prod.fst ((hyq t ht).trans (hzq t ht).symm)
  have he0 : Filter.Tendsto (fun t => Real.exp ((∫ s in Set.Ici t, |φ s|) / 2) - 1)
      Filter.atTop (nhds 0) := by
    simpa using (((lg_tail_integral_tendsto_zero (fun t => |φ t|) hi).div_const 2).rexp.sub_const 1)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (he0.eventually_lt_const (by norm_num : (0:ℝ) < 1))
  have hb := he (max T 0) (le_max_right T 0)
  rw [hyzero (max T 0) (le_max_right T 0)] at hb
  have hh := hT (max T 0) (le_max_left T 0)
  norm_num at hb
  linarith

end AttouchContinuousNewton
