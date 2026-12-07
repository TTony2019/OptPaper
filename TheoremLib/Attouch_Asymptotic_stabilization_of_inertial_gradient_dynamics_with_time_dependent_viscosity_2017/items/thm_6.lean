import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_thm_2

set_option maxHeartbeats 600000

/-- The elementary algebraic form of the distance inequality used in Theorem 3.12. -/
private theorem distance_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t₀ minimum : ℝ) (γ W h : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ) (xbar : H)
    (hdistance : ∀ t > t₀,
      deriv (deriv h) t + γ t * deriv h t ≤ ‖deriv x t‖ ^ 2 - (Phi (x t) - minimum))
    (hW : ∀ t ≥ t₀,
      W t = (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + Phi (x t) - minimum) :
    ∀ t > t₀,
      deriv (deriv h) t + γ t * deriv h t + W t ≤ (3 / 2 : ℝ) * ‖deriv x t‖ ^ 2 := by
  intro t ht
  rw [hW t ht.le]
  nlinarith [hdistance t ht]

/-- The derivative of the squared-distance functional is controlled by the
mechanical energy at a strong minimizer. -/
private theorem hdot_abs_le_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t₀ minimum η : ℝ) (W h : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ) (xbar : H)
    (hηpos : 0 < η) (hxbar : Phi xbar = minimum)
    (hstrong : ∀ z : H, Phi z ≥ Phi xbar + η / 2 * ‖z - xbar‖ ^ 2)
    (hW : ∀ t ≥ t₀,
      W t = (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + Phi (x t) - minimum)
    (hhdot : ∀ t > t₀, deriv h t = @inner ℝ H _ (deriv x t) (x t - xbar))
    (hgap : ∀ t ≥ t₀, 0 ≤ Phi (x t) - minimum) :
    ∀ t > t₀, |deriv h t| ≤ max 1 (1 / η) * W t := by
  intro t ht
  have hi : |@inner ℝ H _ (deriv x t) (x t - xbar)| ≤ ‖deriv x t‖ * ‖x t - xbar‖ :=
    abs_real_inner_le_norm _ _
  have hyoung : ‖deriv x t‖ * ‖x t - xbar‖ ≤
      (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + (1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2 := by
    nlinarith [sq_nonneg (‖deriv x t‖ - ‖x t - xbar‖)]
  have hs := hstrong (x t)
  rw [hxbar] at hs
  have hdist : (1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2 ≤ (1 / η) * (Phi (x t) - minimum) := by
    have he : η / 2 * ‖x t - xbar‖ ^ 2 ≤ Phi (x t) - minimum := by linarith
    have hmul : ((1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2) * η ≤ Phi (x t) - minimum := by
      nlinarith [he]
    have hdiv := (le_div_iff₀ hηpos).mpr hmul
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have hA1 : 1 ≤ max 1 (1 / η) := le_max_left _ _
  have hAη : 1 / η ≤ max 1 (1 / η) := le_max_right _ _
  rw [hhdot t ht, hW t ht.le]
  have hk : 0 ≤ (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 := by positivity
  have hP : (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 ≤
      max 1 (1 / η) * ((1 / 2 : ℝ) * ‖deriv x t‖ ^ 2) := by
    simpa using mul_le_mul_of_nonneg_right hA1 hk
  have hQ : (1 / η) * (Phi (x t) - minimum) ≤
      max 1 (1 / η) * (Phi (x t) - minimum) :=
    mul_le_mul_of_nonneg_right hAη (hgap t ht.le)
  nlinarith [hi, hyoung, hdist]

/-- A positive exponential of an interval integral is absolutely continuous. -/
private theorem ac_exp_pos_intervalIntegral (a b : ℝ) (g : ℝ → ℝ) (hab : a ≤ b)
    (hg : MeasureTheory.IntegrableOn g (Set.Icc a b)) :
    AbsolutelyContinuousOnInterval (fun x : ℝ =>
      Real.exp ((2 / 3 : ℝ) * ∫ s in a..x, g s)) a b := by
  have hgII : IntervalIntegrable g MeasureTheory.volume a b := by
    rw [← Set.uIcc_of_le hab] at hg
    exact hg.intervalIntegrable
  have hD_ac : AbsolutelyContinuousOnInterval (fun x : ℝ => ∫ s in a..x, g s) a b :=
    hgII.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  obtain ⟨C, hC⟩ := hD_ac.exists_bound
  have hD_mem : ∀ x ∈ Set.uIcc a b, (∫ s in a..x, g s) ∈ Set.Icc (-C) C := by
    intro x hx
    have hxC := hC x hx
    rw [Real.norm_eq_abs] at hxC
    constructor <;> linarith [le_abs_self (∫ s in a..x, g s),
      neg_le_abs (∫ s in a..x, g s)]
  have hexp_lip : ∀ x y, x ∈ Set.Icc (-C) C → y ∈ Set.Icc (-C) C →
      ‖Real.exp ((2 / 3 : ℝ) * y) - Real.exp ((2 / 3 : ℝ) * x)‖ ≤
        ((2 / 3 : ℝ) * Real.exp ((2 / 3 : ℝ) * C)) * ‖y - x‖ := by
    intro x y hx hy
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun z : ℝ => Real.exp ((2 / 3 : ℝ) * z))
      (s := Set.Icc (-C) C) (C := (2 / 3 : ℝ) * Real.exp ((2 / 3 : ℝ) * C))
      (fun z _ => ((Real.hasDerivAt_exp ((2 / 3 : ℝ) * z)).comp z
        ((hasDerivAt_id z).const_mul (2 / 3 : ℝ))).differentiableAt)
      (fun z hz => by
        have hz' : HasDerivAt (fun z : ℝ => Real.exp ((2 / 3 : ℝ) * z))
            ((2 / 3 : ℝ) * Real.exp ((2 / 3 : ℝ) * z)) z := by
          convert (Real.hasDerivAt_exp ((2 / 3 : ℝ) * z)).comp z
            ((hasDerivAt_id z).const_mul (2 / 3 : ℝ)) using 1 <;> ring
        rw [hz'.deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hzC : (2 / 3 : ℝ) * z ≤ (2 / 3 : ℝ) * C :=
          mul_le_mul_of_nonneg_left hz.2 (by norm_num)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hzC) (by norm_num))
      (convex_Icc (-C) C) hx hy
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨d, hdpos, hd⟩ :=
    (absolutelyContinuousOnInterval_iff _ _ _).mp hD_ac
      (ε / (((2 / 3 : ℝ) * Real.exp ((2 / 3 : ℝ) * C)) + 1)) (by positivity)
  refine ⟨d, hdpos, ?_⟩
  intro E hE_disj hE_length
  have hDsum := hd E hE_disj hE_length
  calc
    ∑ i ∈ Finset.range E.1,
        dist (Real.exp ((2 / 3 : ℝ) * ∫ s in a..(E.2 i).1, g s))
          (Real.exp ((2 / 3 : ℝ) * ∫ s in a..(E.2 i).2, g s))
      ≤ ∑ i ∈ Finset.range E.1,
          ((2 / 3 : ℝ) * Real.exp ((2 / 3 : ℝ) * C)) *
            dist (∫ s in a..(E.2 i).1, g s) (∫ s in a..(E.2 i).2, g s) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hi_mem := hE_disj.left i hi
          simpa only [Real.dist_eq, norm_sub_rev] using
            hexp_lip _ _ (hD_mem _ hi_mem.left) (hD_mem _ hi_mem.right)
    _ = ((2 / 3 : ℝ) * Real.exp ((2 / 3 : ℝ) * C)) *
          ∑ i ∈ Finset.range E.1,
            dist (∫ s in a..(E.2 i).1, g s) (∫ s in a..(E.2 i).2, g s) := by
          rw [Finset.mul_sum]
    _ < ε := by
      let D : ℝ := (2 / 3 : ℝ) * Real.exp ((2 / 3 : ℝ) * C)
      have hDpos : 0 < D := by dsimp [D]; positivity
      calc
        D * ∑ i ∈ Finset.range E.1,
            dist (∫ s in a..(E.2 i).1, g s) (∫ s in a..(E.2 i).2, g s)
            < D * (ε / (D + 1)) := mul_lt_mul_of_pos_left hDsum hDpos
        _ < ε := by
          have : D < D + 1 := by linarith
          calc
            D * (ε / (D + 1)) < (D + 1) * (ε / (D + 1)) := by gcongr
            _ = ε := by field_simp

/-- A nonnegative absolutely continuous tail with integrably bounded positive derivative
has a finite nonnegative limit. -/
private theorem tail_tendsto_of_deriv_le_integrable (a : ℝ) (F q : ℝ → ℝ)
    (hF_ac : ∀ ⦃u v : ℝ⦄, a ≤ u → u ≤ v → AbsolutelyContinuousOnInterval F u v)
    (hF_hasDeriv : ∀ t ∈ Set.Ioi a, HasDerivAt F (deriv F t) t)
    (hF_nonneg : ∀ t ≥ a, 0 ≤ F t) (hq_nonneg : ∀ t ≥ a, 0 ≤ q t)
    (hq_int : MeasureTheory.IntegrableOn q (Set.Ici a))
    (hF_deriv_le : ∀ t ∈ Set.Ioi a, deriv F t ≤ q t) :
    ∃ l ≥ 0, Filter.Tendsto F Filter.atTop (nhds l) := by
  let Q : ℝ → ℝ := fun t => ∫ s in a..t, q s
  let G : ℝ → ℝ := fun t => F t - Q t
  have hqIoi : MeasureTheory.IntegrableOn q (Set.Ioi a) :=
    hq_int.mono_set Set.Ioi_subset_Ici_self
  have hQlim : Filter.Tendsto Q Filter.atTop (nhds (∫ s in Set.Ioi a, q s)) := by
    simpa [Q] using MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hqIoi Filter.tendsto_id
  have hGanti : ∀ ⦃u v : ℝ⦄, a ≤ u → u ≤ v → G v ≤ G u := by
    intro u v hau huv
    have hqIcc : MeasureTheory.IntegrableOn q (Set.Icc u v) :=
      hq_int.mono_set (fun s hs => le_trans hau hs.1)
    have hqII : IntervalIntegrable q MeasureTheory.volume u v := by
      have hqU : MeasureTheory.IntegrableOn q (Set.uIcc u v) := by
        simpa only [Set.uIcc_of_le huv] using hqIcc
      exact hqU.intervalIntegrable
    have hqIccav : MeasureTheory.IntegrableOn q (Set.Icc a v) :=
      hq_int.mono_set (fun s hs => hs.1)
    have hqIIav : IntervalIntegrable q MeasureTheory.volume a v := by
      have hqU : MeasureTheory.IntegrableOn q (Set.uIcc a v) := by
        simpa only [Set.uIcc_of_le (le_trans hau huv)] using hqIccav
      exact hqU.intervalIntegrable
    have hQacfull : AbsolutelyContinuousOnInterval Q a v := by
      simpa [Q] using hqIIav.absolutelyContinuousOnInterval_intervalIntegral (c := a)
        (by rw [Set.uIcc_of_le (le_trans hau huv)]; exact ⟨le_rfl, le_trans hau huv⟩)
    have hQac : AbsolutelyContinuousOnInterval Q u v := by
      apply hQacfull.mono
      rw [Set.uIcc_of_le huv, Set.uIcc_of_le (le_trans hau huv)]
      exact Set.Icc_subset_Icc hau le_rfl
    have hGac : AbsolutelyContinuousOnInterval G u v := by
      simpa [G] using (hF_ac hau huv).sub hQac
    have hGderiv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc u v), deriv G s ≤ 0 := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hne : ∀ᵐ s : ℝ, s ≠ a := by simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
      filter_upwards [hne, hqIIav.ae_hasDerivAt_integral] with s hsne hQ
      intro hsu
      have hsa : a < s := lt_of_le_of_ne (le_trans hau hsu.1) (Ne.symm hsne)
      have hQ' : HasDerivAt Q (q s) s := by
        dsimp [Q]
        have hsav : s ∈ Set.uIcc a v := by
          simpa only [Set.uIcc_of_le (le_trans hau huv)] using
            (show s ∈ Set.Icc a v from ⟨le_trans hau hsu.1, hsu.2⟩)
        exact hQ hsav a (by simp)
      have hF' := hF_hasDeriv s hsa
      change deriv (F - Q) s ≤ 0
      rw [(hF'.sub hQ').deriv]
      linarith [hF_deriv_le s hsa]
    have hInt : ∫ x in u..v, deriv G x ≤ 0 := by
      have hzero : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume u v :=
        intervalIntegrable_const
      simpa using intervalIntegral.integral_mono_ae_restrict huv hGac.intervalIntegrable_deriv
        hzero hGderiv
    rw [hGac.integral_deriv_eq_sub] at hInt
    linarith
  have hQupper : ∀ t ≥ a, Q t ≤ ∫ s in Set.Ici a, q s := by
    intro t hat
    dsimp [Q]
    rw [intervalIntegral.integral_of_le hat]
    apply MeasureTheory.setIntegral_mono_set
    · exact hq_int.mono_set (fun s hs => hs)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
      exact hq_nonneg s hs
    · exact (show Set.Ioc a t ⊆ Set.Ici a from fun s hs => le_of_lt hs.1).eventuallyLE
  let Gmax : ℝ → ℝ := fun t => G (max a t)
  have hGmaxanti : Antitone Gmax := by
    intro u v huv
    dsimp [Gmax]
    exact hGanti (le_max_left _ _) (max_le_max_left _ huv)
  have hGmaxlower : ∀ t, -(∫ s in Set.Ici a, q s) ≤ Gmax t := by
    intro t
    dsimp [Gmax, G]
    have hma : a ≤ max a t := le_max_left _ _
    linarith [hF_nonneg _ hma, hQupper _ hma]
  have hGmaxbdd : BddBelow (Set.range Gmax) := by
    refine ⟨-(∫ s in Set.Ici a, q s), ?_⟩
    rintro y ⟨t, rfl⟩
    exact hGmaxlower t
  let Lg : ℝ := sInf (Set.range Gmax)
  have hGmaxlim : Filter.Tendsto Gmax Filter.atTop (nhds Lg) := by
    simpa [Lg] using tendsto_atTop_ciInf hGmaxanti hGmaxbdd
  have hGlim : Filter.Tendsto G Filter.atTop (nhds Lg) := by
    apply hGmaxlim.congr'
    filter_upwards [Filter.eventually_ge_atTop a] with t ht
    change G (max a t) = G t
    rw [max_eq_right ht]
  have hFlim : Filter.Tendsto F Filter.atTop
      (nhds (Lg + ∫ s in Set.Ioi a, q s)) := by
    have := hGlim.add hQlim
    simpa [G, Q, sub_add_cancel] using this
  refine ⟨Lg + ∫ s in Set.Ioi a, q s, ?_, hFlim⟩
  by_contra hnonneg
  have hlt : Lg + ∫ s in Set.Ioi a, q s < 0 := lt_of_not_ge hnonneg
  have hevlt := (tendsto_order.1 hFlim).2 0 hlt
  rcases (hevlt.and (Filter.eventually_ge_atTop a)).exists with ⟨t, ht, hta⟩
  linarith [hF_nonneg t hta]

private theorem ac_of_integrable_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hint : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  have hint' : IntervalIntegrable (deriv f) MeasureTheory.volume a b := by
    rw [← Set.uIcc_of_le hab] at hint
    exact hint.intervalIntegrable
  have hac := hint'.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hFTC : ∀ t ∈ Set.uIcc a b, (∫ s in a..t, deriv f s) = f t - f a := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hsub : Set.uIcc a t ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc le_rfl ht.2
    exact intervalIntegral.integral_deriv_eq_sub (fun s hs => hdiff s (hsub hs))
      (hint.mono_set hsub).intervalIntegrable
  rw [absolutelyContinuousOnInterval_iff] at hac ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hac ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  convert h E hE hlen using 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_mem := hE.left i hi
  rw [hFTC _ hi_mem.left, hFTC _ hi_mem.right, Real.dist_eq, Real.dist_eq]
  congr 1
  ring

/-- Decay from the interior differential identities of the mechanical energy. -/
private theorem decay_of_energy_identities {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t₀ minimum : ℝ) (γ W h : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ) (xbar : H)
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hγ_to_zero : Filter.Tendsto γ Filter.atTop (nhds 0))
    (hxbar : Phi xbar = minimum)
    (hstrong : ∃ η > 0, ∀ z : H, Phi z ≥ Phi xbar + η / 2 * ‖z - xbar‖ ^ 2)
    (hW : ∀ t ≥ t₀,
      W t = (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + Phi (x t) - minimum)
    (henergy_deriv : ∀ t > t₀, deriv W t = -γ t * ‖deriv x t‖ ^ 2)
    (hdistance : ∀ t > t₀,
      deriv (deriv h) t + γ t * deriv h t ≤ ‖deriv x t‖ ^ 2 - (Phi (x t) - minimum))
    (hhdot : ∀ t > t₀, deriv h t = @inner ℝ H _ (deriv x t) (x t - xbar))
    (hW_ac : ∀ ⦃a b⦄, t₀ < a → a ≤ b → AbsolutelyContinuousOnInterval W a b)
    (hhdot_ac : ∀ ⦃a b⦄, t₀ < a → a ≤ b →
      AbsolutelyContinuousOnInterval (deriv h) a b)
    (hW_hasDeriv : ∀ t ∈ Set.Ioi t₀, HasDerivAt W (deriv W t) t)
    (hγ_hasDeriv : ∀ t ∈ Set.Ioi t₀, HasDerivAt γ (deriv γ t) t)
    (hhdot_hasDeriv : ∀ t ∈ Set.Ioi t₀,
      HasDerivAt (deriv h) (deriv (deriv h) t) t)
    (hγ_integrable_Icc : ∀ ⦃a b⦄, t₀ ≤ a → a ≤ b →
      MeasureTheory.IntegrableOn γ (Set.Icc a b)) :
    ((∀ ε > 0, ∀ᶠ t in Filter.atTop, |deriv γ t| ≤ ε * γ t) →
      ∀ m, 0 < m → m < 2 / 3 → ∃ t₁ ≥ t₀, ∃ C ≥ 0, ∀ t ≥ t₁,
        W t ≤ C * Real.exp (-m * ∫ s in t₀..t, γ s) ∧
        Phi (x t) - minimum ≤ C * Real.exp (-m * ∫ s in t₀..t, γ s) ∧
        ‖x t - xbar‖ ^ 2 ≤ C * Real.exp (-m * ∫ s in t₀..t, γ s) ∧
        ‖deriv x t‖ ^ 2 ≤ C * Real.exp (-m * ∫ s in t₀..t, γ s)) ∧
    (MeasureTheory.IntegrableOn (deriv γ) (Set.Ici t₀) →
      MeasureTheory.IntegrableOn (fun t => γ t ^ 2) (Set.Ici t₀) →
      ∃ l ≥ 0, Filter.Tendsto
        (fun t => Real.exp ((2 / 3 : ℝ) * ∫ s in t₀..t, γ s) * W t) Filter.atTop (nhds l) ∧
        ∃ t₁ ≥ t₀, ∃ C ≥ 0, ∀ t ≥ t₁,
          W t ≤ C * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) ∧
          Phi (x t) - minimum ≤ C * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) ∧
          ‖x t - xbar‖ ^ 2 ≤ C * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) ∧
          ‖deriv x t‖ ^ 2 ≤ C * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s)) := by
  have hthree_halves := distance_ineq t₀ minimum γ W h x Phi xbar hdistance hW
  have h22 : ∀ t > t₀,
      (2 / 3 : ℝ) * γ t * (deriv (deriv h) t + γ t * deriv h t) + deriv W t +
        (2 / 3 : ℝ) * γ t * W t ≤ 0 := by
    intro t ht
    have hmul := mul_le_mul_of_nonneg_left (hthree_halves t ht)
      (mul_nonneg (show 0 ≤ (2 / 3 : ℝ) by norm_num) (hγnonneg t ht.le))
    rw [henergy_deriv t ht]
    nlinarith [hmul]
  let Wtilde : ℝ → ℝ := fun t => W t + (2 / 3 : ℝ) * γ t * deriv h t
  have hWtilde_ac : ∀ ⦃a b⦄, t₀ < a → a ≤ b → AbsolutelyContinuousOnInterval γ a b →
      AbsolutelyContinuousOnInterval Wtilde a b := by
    intro a b ha hab hγac
    dsimp [Wtilde]
    simpa [mul_assoc] using (hW_ac ha hab).add
      (hγac.mul (hhdot_ac ha hab) |>.const_mul (2 / 3 : ℝ))
  have hWtilde_deriv : ∀ t ∈ Set.Ioi t₀,
      HasDerivAt Wtilde (deriv W t + (2 / 3 : ℝ) *
        (deriv γ t * deriv h t + γ t * deriv (deriv h) t)) t := by
    intro t ht
    have hcalc := (hW_hasDeriv t ht).add
      (((hγ_hasDeriv t ht).mul (hhdot_hasDeriv t ht)).const_mul (2 / 3 : ℝ))
    simpa [Wtilde, mul_assoc, mul_comm, mul_left_comm] using hcalc
  have hWtilde_hasDeriv : ∀ t ∈ Set.Ioi t₀,
      HasDerivAt Wtilde (deriv Wtilde t) t :=
    fun t ht => (hWtilde_deriv t ht).differentiableAt.hasDerivAt
  have h23 : ∀ t > t₀,
      deriv Wtilde t + (2 / 3 : ℝ) * γ t * Wtilde t ≤
        (2 / 3 : ℝ) * (deriv γ t - (1 / 3 : ℝ) * γ t ^ 2) * deriv h t := by
    intro t ht
    rw [(hWtilde_deriv t ht).deriv]
    dsimp [Wtilde]
    nlinarith [h22 t ht]
  rcases hstrong with ⟨η, hηpos, hstrong⟩
  have hgap_nonneg : ∀ t ≥ t₀, 0 ≤ Phi (x t) - minimum := by
    intro t ht
    have hs := hstrong (x t)
    rw [hxbar] at hs
    have hsq : 0 ≤ ‖x t - xbar‖ ^ 2 := sq_nonneg _
    nlinarith
  have hW_nonneg : ∀ t ≥ t₀, 0 ≤ W t := by
    intro t ht
    rw [hW t ht]
    have hkin : 0 ≤ ‖deriv x t‖ ^ 2 := sq_nonneg _
    nlinarith [hgap_nonneg t ht]
  have hgap_le_W : ∀ t ≥ t₀, Phi (x t) - minimum ≤ W t := by
    intro t ht
    rw [hW t ht]
    have hkin : 0 ≤ ‖deriv x t‖ ^ 2 := sq_nonneg _
    nlinarith
  have hhdot_bound : ∀ t > t₀, |deriv h t| ≤ max 1 (1 / η) * W t :=
    hdot_abs_le_energy t₀ minimum η W h x Phi xbar hηpos hxbar hstrong hW hhdot hgap_nonneg
  have hWtilde_compare : ∃ T > t₀, ∀ t ≥ T,
      (1 / 2 : ℝ) * W t ≤ Wtilde t ∧ Wtilde t ≤ (3 / 2 : ℝ) * W t ∧
        0 ≤ Wtilde t ∧ W t ≤ 2 * Wtilde t := by
    let A : ℝ := max 1 (1 / η)
    have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop (u := γ) (a := (0 : ℝ))).mp hγ_to_zero
      (3 / (4 * A)) (by positivity)
    refine ⟨max (t₀ + 1) T, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    intro t ht
    have ht₀' : t₀ < t := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) ht)
    have ht₀ : t₀ ≤ t := ht₀'.le
    have hTt : T ≤ t := le_trans (le_max_right _ _) ht
    have hγsmall : γ t < 3 / (4 * A) := by
      have := hT t hTt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hγnonneg t ht₀)] at this
      exact this
    have hAw : 0 ≤ A * W t := mul_nonneg hApos.le (hW_nonneg t ht₀)
    have hγdh : γ t * |deriv h t| ≤ γ t * (A * W t) := by
      exact mul_le_mul_of_nonneg_left (by simpa [A] using hhdot_bound t ht₀') (hγnonneg t ht₀)
    have hγAw : γ t * (A * W t) ≤ (3 / (4 * A)) * (A * W t) :=
      mul_le_mul_of_nonneg_right hγsmall.le hAw
    have hcross : |(2 / 3 : ℝ) * γ t * deriv h t| ≤ (1 / 2 : ℝ) * W t := by
      have hAne : A ≠ 0 := ne_of_gt hApos
      calc
        |(2 / 3 : ℝ) * γ t * deriv h t| = (2 / 3 : ℝ) * (γ t * |deriv h t|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hγnonneg t ht₀)]
          ring
        _ ≤ (2 / 3 : ℝ) * (γ t * (A * W t)) := by
          gcongr
        _ ≤ (2 / 3 : ℝ) * ((3 / (4 * A)) * (A * W t)) := by gcongr
        _ = (1 / 2 : ℝ) * W t := by field_simp [hAne]; ring
    change (1 / 2 : ℝ) * W t ≤ W t + (2 / 3 : ℝ) * γ t * deriv h t ∧
      W t + (2 / 3 : ℝ) * γ t * deriv h t ≤ (3 / 2 : ℝ) * W t ∧
        0 ≤ W t + (2 / 3 : ℝ) * γ t * deriv h t ∧
          W t ≤ 2 * (W t + (2 / 3 : ℝ) * γ t * deriv h t)
    have hW0 := hW_nonneg t ht₀
    have hcross' := (abs_le.mp hcross)
    constructor
    · nlinarith [hcross'.1]
    constructor
    · nlinarith [hcross'.2]
    constructor
    · nlinarith [hcross'.1]
    · nlinarith [hcross'.1]
  constructor
  · intro hlittle m hm0 hm
    let A : ℝ := max 1 (1 / η)
    let r : ℝ := (2 / 3 : ℝ) - m
    let ε : ℝ := r / (8 * A)
    have hA1 : 1 ≤ A := le_max_left _ _
    have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
    have hrpos : 0 < r := by dsimp [r]; linarith
    have hεpos : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨Tcmp, hTcmp, hcmp⟩ := hWtilde_compare
    have hsmall' := hlittle ε hεpos
    obtain ⟨Tderiv, hTderiv⟩ := (Filter.eventually_atTop.1 hsmall')
    obtain ⟨Tgamma, hTgamma⟩ :=
      (Metric.tendsto_atTop (u := γ) (a := (0 : ℝ))).mp hγ_to_zero
        (3 * ε) (by positivity)
    let t₁ : ℝ := max Tcmp (max Tderiv Tgamma)
    have ht₁₀' : t₀ < t₁ := lt_of_lt_of_le hTcmp (le_max_left _ _)
    have ht₁₀ : t₀ ≤ t₁ := ht₁₀'.le
    have hTcmp_t₁ : Tcmp ≤ t₁ := by
      dsimp [t₁]
      exact le_max_left _ _
    have htail : ∀ t ≥ t₁, deriv Wtilde t ≤ (-m * γ t) * Wtilde t := by
      intro t ht
      have ht₀' : t₀ < t := lt_of_lt_of_le ht₁₀' ht
      have ht₀ : t₀ ≤ t := ht₀'.le
      have htcmp : Tcmp ≤ t := le_trans (le_max_left _ _) ht
      have htderiv : Tderiv ≤ t := le_trans
        (le_trans (le_max_left _ _) (le_max_right _ _)) ht
      have htgamma : Tgamma ≤ t := le_trans
        (le_trans (le_max_right _ _) (le_max_right _ _)) ht
      have hγ0 : 0 ≤ γ t := hγnonneg t ht₀
      have hγsmall : γ t ≤ 3 * ε := by
        have hdist := hTgamma t htgamma
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hγ0] at hdist
        exact hdist.le
      have hγ' : |deriv γ t| ≤ ε * γ t := hTderiv t htderiv
      have hsq : (1 / 3 : ℝ) * γ t ^ 2 ≤ ε * γ t := by
        have hmul : γ t * γ t ≤ (3 * ε) * γ t :=
          mul_le_mul_of_nonneg_right hγsmall hγ0
        nlinarith
      have hq : |deriv γ t - (1 / 3 : ℝ) * γ t ^ 2| ≤ 2 * ε * γ t := by
        calc
          |deriv γ t - (1 / 3 : ℝ) * γ t ^ 2| ≤
              |deriv γ t| + |(1 / 3 : ℝ) * γ t ^ 2| := by
            simpa only [sub_zero, zero_sub, abs_neg] using
              abs_sub_le (deriv γ t) 0 ((1 / 3 : ℝ) * γ t ^ 2)
          _ = |deriv γ t| + (1 / 3 : ℝ) * γ t ^ 2 := by
            have hnonneg : 0 ≤ (1 / 3 : ℝ) * γ t ^ 2 :=
              mul_nonneg (by norm_num) (sq_nonneg _)
            rw [abs_of_nonneg hnonneg]
          _ ≤ ε * γ t + ε * γ t := add_le_add hγ' hsq
          _ = 2 * ε * γ t := by ring
      have hdh : |deriv h t| ≤ A * W t := by simpa [A] using hhdot_bound t ht₀'
      have hcomp := hcmp t htcmp
      have hWt0 : 0 ≤ Wtilde t := hcomp.2.2.1
      have hWle : W t ≤ 2 * Wtilde t := hcomp.2.2.2
      have hAW : 0 ≤ A * W t := mul_nonneg hApos.le (hW_nonneg t ht₀)
      have hAWle : A * W t ≤ A * (2 * Wtilde t) :=
        mul_le_mul_of_nonneg_left hWle hApos.le
      have herr : (2 / 3 : ℝ) * (deriv γ t - (1 / 3 : ℝ) * γ t ^ 2) * deriv h t ≤
          r * γ t * Wtilde t := by
        have hc : 0 ≤ (2 / 3 : ℝ) := by norm_num
        have hq0 : 0 ≤ 2 * ε * γ t := by positivity
        have hdh0 : 0 ≤ |deriv h t| := abs_nonneg _
        have hleft : (2 / 3 : ℝ) * |deriv γ t - (1 / 3 : ℝ) * γ t ^ 2| ≤
            (2 / 3 : ℝ) * (2 * ε * γ t) :=
          mul_le_mul_of_nonneg_left hq hc
        have hleft' : (2 / 3 : ℝ) * |deriv γ t - (1 / 3 : ℝ) * γ t ^ 2| *
            |deriv h t| ≤ (2 / 3 : ℝ) * (2 * ε * γ t) * |deriv h t| :=
          mul_le_mul_of_nonneg_right hleft hdh0
        have hright : (2 / 3 : ℝ) * (2 * ε * γ t) * |deriv h t| ≤
            (2 / 3 : ℝ) * (2 * ε * γ t) * (A * W t) :=
          mul_le_mul_of_nonneg_left hdh (mul_nonneg hc hq0)
        have hAWle' : (2 / 3 : ℝ) * (2 * ε * γ t) * (A * W t) ≤
            (2 / 3 : ℝ) * (2 * ε * γ t) * (A * (2 * Wtilde t)) :=
          mul_le_mul_of_nonneg_left hAWle (mul_nonneg hc hq0)
        calc
          (2 / 3 : ℝ) * (deriv γ t - (1 / 3 : ℝ) * γ t ^ 2) * deriv h t ≤
              |(2 / 3 : ℝ) * (deriv γ t - (1 / 3 : ℝ) * γ t ^ 2) * deriv h t| :=
            le_abs_self _
          _ = (2 / 3 : ℝ) * |deriv γ t - (1 / 3 : ℝ) * γ t ^ 2| * |deriv h t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
          _ ≤ (2 / 3 : ℝ) * (2 * ε * γ t) * |deriv h t| := hleft'
          _ ≤ (2 / 3 : ℝ) * (2 * ε * γ t) * (A * W t) := hright
          _ ≤ (2 / 3 : ℝ) * (2 * ε * γ t) * (A * (2 * Wtilde t)) := hAWle'
          _ = (r / 3) * γ t * Wtilde t := by
            dsimp [ε]
            field_simp [ne_of_gt hApos]
            ring
          _ ≤ r * γ t * Wtilde t := by
            have hprod : 0 ≤ γ t * Wtilde t := mul_nonneg hγ0 hWt0
            nlinarith
      have h23' := h23 t ht₀'
      have hmain := le_trans h23' herr
      dsimp [r] at hmain
      nlinarith [hmain]
    let CW : ℝ := 2 * Wtilde t₁ * Real.exp (m * ∫ s in t₀..t₁, γ s)
    have hCW0 : 0 ≤ CW := by
      dsimp [CW]
      exact mul_nonneg (mul_nonneg (by norm_num) ((hcmp t₁ hTcmp_t₁).2.2.1))
        (Real.exp_pos _).le
    have hWdecay : ∀ t ≥ t₁, W t ≤ CW * Real.exp (-m * ∫ s in t₀..t, γ s) := by
      intro t ht
      have hδ : MeasureTheory.IntegrableOn (fun s => -m * γ s) (Set.Icc t₁ t) := by
        simpa [mul_comm] using (hγ_integrable_Icc ht₁₀ ht).const_mul (-m)
      have hnonneg : ∀ s ∈ Set.Icc t₁ t, 0 ≤ Wtilde s := by
        intro s hs
        have hTcmp_s : Tcmp ≤ s := le_trans hTcmp_t₁ hs.1
        exact (hcmp s hTcmp_s).2.2.1
      have hderiv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₁ t),
          deriv Wtilde s ≤ (-m * γ s) * Wtilde s := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards with s hs
        exact htail s hs.1
      have hγ_ac : AbsolutelyContinuousOnInterval γ t₁ t := by
        refine ac_of_integrable_deriv ht
          (fun s hs => (hγ_hasDeriv s (lt_of_lt_of_le ht₁₀' hs.1)).differentiableAt) ?_
        have hc : MeasureTheory.IntegrableOn (fun _ : ℝ => ε * (3 * ε)) (Set.Icc t₁ t) :=
          MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        apply hc.integrable.mono' (stronglyMeasurable_deriv γ).aestronglyMeasurable
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
        have hder := hTderiv s ((le_max_left Tderiv Tgamma).trans
          ((le_max_right Tcmp _).trans hs.1))
        have hsmall := hTgamma s ((le_max_right Tderiv Tgamma).trans
          ((le_max_right Tcmp _).trans hs.1))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hγnonneg s (ht₁₀.trans hs.1))] at hsmall
        rw [Real.norm_eq_abs]
        exact hder.trans (mul_le_mul_of_nonneg_left hsmall.le hεpos.le)
      have hG := ext_thm_2 t₁ t Wtilde (fun s => -m * γ s) ht
        (hWtilde_ac ht₁₀' ht hγ_ac) hδ hnonneg hderiv t ⟨ht, le_rfl⟩
      have h01 : IntervalIntegrable γ MeasureTheory.volume t₀ t₁ := by
        have hU : MeasureTheory.IntegrableOn γ (Set.uIcc t₀ t₁) := by
          simpa only [Set.uIcc_of_le ht₁₀] using hγ_integrable_Icc le_rfl ht₁₀
        exact hU.intervalIntegrable
      have h12 : IntervalIntegrable γ MeasureTheory.volume t₁ t := by
        have hU : MeasureTheory.IntegrableOn γ (Set.uIcc t₁ t) := by
          simpa only [Set.uIcc_of_le ht] using hγ_integrable_Icc ht₁₀ ht
        exact hU.intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h01 h12
      have hexp : Real.exp (-m * ∫ s in t₁..t, γ s) =
          Real.exp (m * ∫ s in t₀..t₁, γ s) *
            Real.exp (-m * ∫ s in t₀..t, γ s) := by
        have heq : -m * ∫ s in t₁..t, γ s =
            (m * ∫ s in t₀..t₁, γ s) + (-m * ∫ s in t₀..t, γ s) := by
          have h2 : (∫ s in t₀..t, γ s) - (∫ s in t₀..t₁, γ s) = ∫ s in t₁..t, γ s := by
            linarith [hsplit]
          have h3 : -m * ((∫ s in t₀..t, γ s) - (∫ s in t₀..t₁, γ s)) =
              -m * ∫ s in t₁..t, γ s :=
            congrArg (fun x => -m * x) h2
          calc
            -m * ∫ s in t₁..t, γ s = -m * ((∫ s in t₀..t, γ s) - (∫ s in t₀..t₁, γ s)) := h3.symm
            _ = (m * ∫ s in t₀..t₁, γ s) + (-m * ∫ s in t₀..t, γ s) := by ring
        calc
          Real.exp (-m * ∫ s in t₁..t, γ s) =
              Real.exp ((m * ∫ s in t₀..t₁, γ s) + (-m * ∫ s in t₀..t, γ s)) := congrArg Real.exp heq
          _ = Real.exp (m * ∫ s in t₀..t₁, γ s) *
              Real.exp (-m * ∫ s in t₀..t, γ s) := Real.exp_add _ _
      have hWt : Wtilde t ≤ Wtilde t₁ * Real.exp (-m * ∫ s in t₁..t, γ s) := by
        simpa [intervalIntegral.integral_const_mul, mul_assoc, mul_left_comm, mul_comm] using hG
      calc
        W t ≤ 2 * Wtilde t := (hcmp t (le_trans hTcmp_t₁ ht)).2.2.2
        _ ≤ 2 * (Wtilde t₁ * Real.exp (-m * ∫ s in t₁..t, γ s)) := by gcongr
        _ = CW * Real.exp (-m * ∫ s in t₀..t, γ s) := by
          dsimp [CW]
          rw [hexp]
          ring
    let C : ℝ := max CW (max ((2 / η) * CW) (2 * CW))
    refine ⟨t₁, ht₁₀, C, ?_, ?_⟩
    · dsimp [C]
      exact le_trans hCW0 (le_max_left _ _)
    intro t ht
    have hC_W : CW ≤ C := by dsimp [C]; exact le_max_left _ _
    have hC_dist : (2 / η) * CW ≤ C := by dsimp [C]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hC_vel : 2 * CW ≤ C := by dsimp [C]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hE0 : 0 ≤ Real.exp (-m * ∫ s in t₀..t, γ s) := (Real.exp_pos _).le
    have hE := hWdecay t ht
    have hgap : Phi (x t) - minimum ≤ CW * Real.exp (-m * ∫ s in t₀..t, γ s) :=
      le_trans (hgap_le_W t (le_trans ht₁₀ ht)) hE
    have hdist : ‖x t - xbar‖ ^ 2 ≤ (2 / η) * CW * Real.exp (-m * ∫ s in t₀..t, γ s) := by
      have hs := hstrong (x t)
      rw [hxbar] at hs
      have hη : η / 2 * ‖x t - xbar‖ ^ 2 ≤ Phi (x t) - minimum := by linarith
      have hη' : η * ‖x t - xbar‖ ^ 2 ≤ 2 * (Phi (x t) - minimum) := by
        calc
          η * ‖x t - xbar‖ ^ 2 = 2 * (η / 2 * ‖x t - xbar‖ ^ 2) := by ring
          _ ≤ 2 * (Phi (x t) - minimum) :=
            mul_le_mul_of_nonneg_left hη (by norm_num)
      have hbound : η * ‖x t - xbar‖ ^ 2 ≤
          2 * (CW * Real.exp (-m * ∫ s in t₀..t, γ s)) :=
        le_trans hη' (mul_le_mul_of_nonneg_left hgap (by norm_num))
      have hdiv : ‖x t - xbar‖ ^ 2 ≤
          (2 * (CW * Real.exp (-m * ∫ s in t₀..t, γ s))) / η :=
        (le_div_iff₀ hηpos).2 (by
          calc
            ‖x t - xbar‖ ^ 2 * η = η * ‖x t - xbar‖ ^ 2 := by ring
            _ ≤ 2 * (CW * Real.exp (-m * ∫ s in t₀..t, γ s)) := hbound)
      calc
        ‖x t - xbar‖ ^ 2 ≤ (2 * (CW * Real.exp (-m * ∫ s in t₀..t, γ s))) / η := hdiv
        _ = (2 / η) * CW * Real.exp (-m * ∫ s in t₀..t, γ s) := by
          rw [div_eq_mul_inv]
          ring
    have hvel : ‖deriv x t‖ ^ 2 ≤ 2 * CW * Real.exp (-m * ∫ s in t₀..t, γ s) := by
      have hkinhalf : (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 ≤ W t := by
        rw [hW t (le_trans ht₁₀ ht)]
        linarith [hgap_nonneg t (le_trans ht₁₀ ht)]
      have hkin : ‖deriv x t‖ ^ 2 ≤ 2 * W t := by
        calc
          ‖deriv x t‖ ^ 2 = 2 * ((1 / 2 : ℝ) * ‖deriv x t‖ ^ 2) := by ring
          _ ≤ 2 * W t := mul_le_mul_of_nonneg_left hkinhalf (by norm_num)
      calc
        ‖deriv x t‖ ^ 2 ≤ 2 * W t := hkin
        _ ≤ 2 * (CW * Real.exp (-m * ∫ s in t₀..t, γ s)) :=
          mul_le_mul_of_nonneg_left hE (by norm_num)
        _ = 2 * CW * Real.exp (-m * ∫ s in t₀..t, γ s) := by ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_trans hE (mul_le_mul_of_nonneg_right hC_W hE0)
    · exact le_trans hgap (mul_le_mul_of_nonneg_right hC_W hE0)
    · exact le_trans hdist (by
        calc
          (2 / η) * CW * Real.exp (-m * ∫ s in t₀..t, γ s) =
              ((2 / η) * CW) * Real.exp (-m * ∫ s in t₀..t, γ s) := by ring
          _ ≤ C * Real.exp (-m * ∫ s in t₀..t, γ s) :=
            mul_le_mul_of_nonneg_right hC_dist hE0)
    · exact le_trans hvel (by
        calc
          2 * CW * Real.exp (-m * ∫ s in t₀..t, γ s) =
              (2 * CW) * Real.exp (-m * ∫ s in t₀..t, γ s) := by ring
          _ ≤ C * Real.exp (-m * ∫ s in t₀..t, γ s) :=
            mul_le_mul_of_nonneg_right hC_vel hE0)
  · intro hγL1 hγL2
    let δ : ℝ → ℝ := fun t => (2 / 3 : ℝ) *
      (|deriv γ t| + (1 / 3 : ℝ) * γ t ^ 2)
    have hδnonneg : ∀ t, 0 ≤ δ t := by
      intro t
      dsimp [δ]
      positivity
    have hderiv_abs : MeasureTheory.IntegrableOn (fun t => |deriv γ t|) (Set.Ici t₀) := by
      simpa only [Real.norm_eq_abs] using hγL1.norm
    have hδint : MeasureTheory.IntegrableOn δ (Set.Ici t₀) := by
      have hsum := hderiv_abs.add ((hγL2.const_mul (1 / 3 : ℝ)))
      have hscaled := hsum.const_mul (2 / 3 : ℝ)
      simpa [δ, mul_add, mul_assoc] using hscaled
    let A : ℝ := max 1 (1 / η)
    let B : ℝ := 2 * A
    have hApos : 0 < A := by
      dsimp [A]
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨Tcmp, hTcmp, hcmp⟩ := hWtilde_compare
    let t₁ : ℝ := max (t₀ + 1) Tcmp
    have ht₁₀' : t₀ < t₁ := by
      dsimp [t₁]
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht₁₀ : t₀ ≤ t₁ := ht₁₀'.le
    have hTcmp_t₁ : Tcmp ≤ t₁ := by
      dsimp [t₁]
      exact le_max_right _ _
    have hcrit : ∀ t ≥ t₁,
        deriv Wtilde t ≤ (B * δ t - (2 / 3 : ℝ) * γ t) * Wtilde t := by
      intro t ht
      have ht₀' : t₀ < t := lt_of_lt_of_le ht₁₀' ht
      have hTcmp_t : Tcmp ≤ t := le_trans hTcmp_t₁ ht
      have hWt0 : 0 ≤ Wtilde t := (hcmp t hTcmp_t).2.2.1
      have hWle : W t ≤ 2 * Wtilde t := (hcmp t hTcmp_t).2.2.2
      have hdh : |deriv h t| ≤ A * W t := by
        simpa [A] using hhdot_bound t ht₀'
      have hdh' : |deriv h t| ≤ A * (2 * Wtilde t) := by
        exact le_trans hdh (mul_le_mul_of_nonneg_left hWle hApos.le)
      have hq : |deriv γ t - (1 / 3 : ℝ) * γ t ^ 2| ≤
          |deriv γ t| + (1 / 3 : ℝ) * γ t ^ 2 := by
        calc
          |deriv γ t - (1 / 3 : ℝ) * γ t ^ 2| ≤
              |deriv γ t| + |(1 / 3 : ℝ) * γ t ^ 2| := by
                simpa only [sub_zero, zero_sub, abs_neg] using
                  abs_sub_le (deriv γ t) 0 ((1 / 3 : ℝ) * γ t ^ 2)
          _ = |deriv γ t| + (1 / 3 : ℝ) * γ t ^ 2 := by
            have hnonneg : 0 ≤ (1 / 3 : ℝ) * γ t ^ 2 :=
              mul_nonneg (by norm_num) (sq_nonneg _)
            rw [abs_of_nonneg hnonneg]
      have herr : (2 / 3 : ℝ) * (deriv γ t - (1 / 3 : ℝ) * γ t ^ 2) * deriv h t ≤
          B * δ t * Wtilde t := by
        calc
          (2 / 3 : ℝ) * (deriv γ t - (1 / 3 : ℝ) * γ t ^ 2) * deriv h t ≤
              |(2 / 3 : ℝ) * (deriv γ t - (1 / 3 : ℝ) * γ t ^ 2) * deriv h t| := le_abs_self _
          _ = (2 / 3 : ℝ) * |deriv γ t - (1 / 3 : ℝ) * γ t ^ 2| * |deriv h t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
          _ ≤ (2 / 3 : ℝ) * (|deriv γ t| + (1 / 3 : ℝ) * γ t ^ 2) *
              (A * (2 * Wtilde t)) := by gcongr
          _ = B * δ t * Wtilde t := by
            dsimp [B, δ]
            ring
      have hmain := le_trans (h23 t ht₀') herr
      nlinarith [hmain]
    let I : ℝ → ℝ := fun t => ∫ s in t₁..t, γ s
    let E : ℝ → ℝ := fun t => Real.exp ((2 / 3 : ℝ) * I t)
    let F : ℝ → ℝ := fun t => E t * Wtilde t
    have hEpos : ∀ t, 0 < E t := fun t => Real.exp_pos _
    have hFnonneg : ∀ t ≥ t₁, 0 ≤ F t := by
      intro t ht
      exact mul_nonneg (hEpos t).le ((hcmp t (le_trans hTcmp_t₁ ht)).2.2.1)
    have hFac : ∀ ⦃u v : ℝ⦄, t₁ ≤ u → u ≤ v → AbsolutelyContinuousOnInterval F u v := by
      intro u v hu huv
      have hγuv : MeasureTheory.IntegrableOn γ (Set.Icc u v) :=
        hγ_integrable_Icc (le_trans ht₁₀ hu) huv
      have hEac : AbsolutelyContinuousOnInterval E u v := by
        have hγ1v : MeasureTheory.IntegrableOn γ (Set.Icc t₁ v) :=
          hγ_integrable_Icc ht₁₀ (le_trans hu huv)
        have hEfull := ac_exp_pos_intervalIntegral t₁ v γ (le_trans hu huv) hγ1v
        apply hEfull.mono
        rw [Set.uIcc_of_le huv, Set.uIcc_of_le (le_trans hu huv)]
        exact Set.Icc_subset_Icc hu le_rfl
      have hγac : AbsolutelyContinuousOnInterval γ u v := by
        refine ac_of_integrable_deriv huv
          (fun s hs => (hγ_hasDeriv s (lt_of_lt_of_le ht₁₀' (hu.trans hs.1))).differentiableAt) ?_
        exact hγL1.mono_set (fun s hs => ht₁₀.trans (hu.trans hs.1))
      simpa [F] using hEac.fun_mul (hWtilde_ac (lt_of_lt_of_le ht₁₀' hu) huv hγac)
    have hF_formula : ∀ t ∈ Set.Ioi t₁,
        HasDerivAt F (E t * (deriv Wtilde t + (2 / 3 : ℝ) * γ t * Wtilde t)) t := by
      intro t ht
      have ht₀ : t₀ < t := lt_of_le_of_lt ht₁₀ ht
      have hγint : IntervalIntegrable γ MeasureTheory.volume t₁ t := by
        have hU : MeasureTheory.IntegrableOn γ (Set.uIcc t₁ t) := by
          simpa only [Set.uIcc_of_le (Set.mem_Ioi.mp ht).le] using
            hγ_integrable_Icc ht₁₀ (Set.mem_Ioi.mp ht).le
        exact hU.intervalIntegrable
      have hγcont : ContinuousAt γ t := (hγ_hasDeriv t ht₀).continuousAt
      have hI' : HasDerivAt I (γ t) t := by
        dsimp [I]
        exact intervalIntegral.integral_hasDerivAt_right hγint
          (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
            (fun x hx => (hγ_hasDeriv x hx).continuousAt) t ht₀) hγcont
      have hE' : HasDerivAt E ((2 / 3 : ℝ) * γ t * E t) t := by
        dsimp [E]
        convert (Real.hasDerivAt_exp ((2 / 3 : ℝ) * I t)).comp t
          (hI'.const_mul (2 / 3 : ℝ)) using 1 <;> ring
      have hW' := hWtilde_hasDeriv t ht₀
      have hprod := hE'.mul hW'
      change HasDerivAt (E * Wtilde)
          (E t * (deriv Wtilde t + (2 / 3 : ℝ) * γ t * Wtilde t)) t
      rw [show E t * (deriv Wtilde t + (2 / 3 : ℝ) * γ t * Wtilde t) =
          (2 / 3 : ℝ) * γ t * E t * Wtilde t + E t * deriv Wtilde t by ring]
      exact hprod
    have hF_hasDeriv : ∀ t ∈ Set.Ioi t₁, HasDerivAt F (deriv F t) t := by
      intro t ht
      rw [(hF_formula t ht).deriv]
      exact hF_formula t ht
    have hFderiv_strict : ∀ t ∈ Set.Ioi t₁, deriv F t ≤ B * δ t * F t := by
      intro t ht
      rw [(hF_formula t ht).deriv]
      have hmul := mul_le_mul_of_nonneg_left (hcrit t ht.le) (hEpos t).le
      dsimp [F]
      nlinarith [hmul]
    have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
    have hBδnonneg : ∀ t, 0 ≤ B * δ t := fun t => mul_nonneg hBnonneg (hδnonneg t)
    have hBδint : MeasureTheory.IntegrableOn (fun t => B * δ t) (Set.Ici t₁) := by
      apply (hδint.mono_set ((Set.Ici_subset_Ici).mpr ht₁₀)).const_mul B
    let M : ℝ := F t₁ * Real.exp (∫ s in Set.Ici t₁, B * δ s)
    have hMnonneg : 0 ≤ M := by
      dsimp [M]
      exact mul_nonneg (hFnonneg t₁ le_rfl) (Real.exp_pos _).le
    have hFbound : ∀ t ≥ t₁, F t ≤ M := by
      intro t ht
      have hBδIcc : MeasureTheory.IntegrableOn (fun s => B * δ s) (Set.Icc t₁ t) :=
        hBδint.mono_set (fun s hs => hs.1)
      have hderiv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₁ t),
          deriv F s ≤ (B * δ s) * F s := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        have hne : ∀ᵐ s : ℝ, s ≠ t₁ := by
          simp [MeasureTheory.ae_iff, MeasureTheory.measure_singleton]
        filter_upwards [hne] with s hsne hs
        have hst : t₁ < s := lt_of_le_of_ne hs.1 (Ne.symm hsne)
        simpa [mul_assoc] using hFderiv_strict s hst
      have hG := ext_thm_2 t₁ t F (fun s => B * δ s) ht (hFac le_rfl ht) hBδIcc
        (fun s hs => hFnonneg s hs.1) hderiv t ⟨ht, le_rfl⟩
      have hInt : ∫ s in t₁..t, B * δ s ≤ ∫ s in Set.Ici t₁, B * δ s := by
        rw [intervalIntegral.integral_of_le ht]
        apply MeasureTheory.setIntegral_mono_set
        · exact hBδint.mono_set (fun s hs => hs)
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
          exact hBδnonneg s
        · exact (show Set.Ioc t₁ t ⊆ Set.Ici t₁ from fun s hs => le_of_lt hs.1).eventuallyLE
      have hExp := Real.exp_le_exp.mpr hInt
      calc
        F t ≤ F t₁ * Real.exp (∫ s in t₁..t, B * δ s) := by simpa [mul_comm] using hG
        _ ≤ F t₁ * Real.exp (∫ s in Set.Ici t₁, B * δ s) :=
          mul_le_mul_of_nonneg_left hExp (hFnonneg t₁ le_rfl)
        _ = M := rfl
    have hqint : MeasureTheory.IntegrableOn (fun t => B * M * δ t) (Set.Ici t₁) := by
      simpa [mul_assoc] using hδint.mono_set ((Set.Ici_subset_Ici).mpr ht₁₀) |>.const_mul (B * M)
    have hqnonneg : ∀ t ≥ t₁, 0 ≤ B * M * δ t := by
      intro t _
      exact mul_nonneg (mul_nonneg hBnonneg hMnonneg) (hδnonneg t)
    obtain ⟨L, hLnonneg, hFlim⟩ := tail_tendsto_of_deriv_le_integrable t₁ F
      (fun t => B * M * δ t) hFac hF_hasDeriv hFnonneg hqnonneg hqint (by
        intro t ht
        have h := hFderiv_strict t ht
        have hmul := mul_le_mul_of_nonneg_left (hFbound t (le_of_lt ht)) (hBδnonneg t)
        nlinarith [h, hmul])
    let S : ℝ → ℝ := fun t => Real.exp ((2 / 3 : ℝ) * ∫ s in t₀..t, γ s)
    let K : ℝ := Real.exp ((2 / 3 : ℝ) * ∫ s in t₀..t₁, γ s)
    have hscaled : ∀ t ≥ t₁, S t * Wtilde t = K * F t := by
      intro t ht
      have h01 : IntervalIntegrable γ MeasureTheory.volume t₀ t₁ := by
        have hU : MeasureTheory.IntegrableOn γ (Set.uIcc t₀ t₁) := by
          simpa only [Set.uIcc_of_le ht₁₀] using hγ_integrable_Icc le_rfl ht₁₀
        exact hU.intervalIntegrable
      have h12 : IntervalIntegrable γ MeasureTheory.volume t₁ t := by
        have hU : MeasureTheory.IntegrableOn γ (Set.uIcc t₁ t) := by
          simpa only [Set.uIcc_of_le ht] using hγ_integrable_Icc ht₁₀ ht
        exact hU.intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h01 h12
      have hExp : S t = K * E t := by
        dsimp [S, K, E, I]
        rw [← Real.exp_add]
        congr 1
        rw [← hsplit]
        ring
      rw [hExp]
      dsimp [F]
      ring
    have hscaledlim : Filter.Tendsto (fun t => S t * Wtilde t) Filter.atTop (nhds (K * L)) := by
      apply (tendsto_const_nhds.mul hFlim).congr'
      filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
      exact (hscaled t ht).symm
    have hRbound : ∀ᶠ t in Filter.atTop,
        |S t * W t - S t * Wtilde t| ≤ (4 / 3 : ℝ) * A * K * M * γ t := by
      filter_upwards [Filter.eventually_ge_atTop t₁] with t ht
      have ht₀ : t₀ ≤ t := le_trans ht₁₀ ht
      have hcomp := hcmp t (le_trans hTcmp_t₁ ht)
      have hWle : W t ≤ 2 * Wtilde t := hcomp.2.2.2
      have hdh : |deriv h t| ≤ A * W t := by
        simpa [A] using hhdot_bound t (lt_of_lt_of_le ht₁₀' ht)
      have hdh' : |deriv h t| ≤ 2 * A * Wtilde t := by
        calc
          |deriv h t| ≤ A * W t := hdh
          _ ≤ A * (2 * Wtilde t) := mul_le_mul_of_nonneg_left hWle hApos.le
          _ = 2 * A * Wtilde t := by ring
      have hcross : |W t - Wtilde t| ≤ (4 / 3 : ℝ) * A * γ t * Wtilde t := by
        change |W t - (W t + (2 / 3 : ℝ) * γ t * deriv h t)| ≤ _
        rw [show W t - (W t + (2 / 3 : ℝ) * γ t * deriv h t) =
          -(2 / 3 : ℝ) * γ t * deriv h t by ring, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg (by norm_num), abs_of_nonneg (hγnonneg t ht₀)]
        calc
          (2 / 3 : ℝ) * γ t * |deriv h t| ≤ (2 / 3 : ℝ) * γ t *
              (2 * A * Wtilde t) := by
            exact mul_le_mul_of_nonneg_left hdh' (mul_nonneg (by norm_num) (hγnonneg t ht₀))
          _ = (4 / 3 : ℝ) * A * γ t * Wtilde t := by ring
      have hSpos : 0 < S t := by dsimp [S]; positivity
      have hSM : S t * Wtilde t ≤ K * M := by
        rw [hscaled t ht]
        exact mul_le_mul_of_nonneg_left (hFbound t ht) (by dsimp [K]; positivity)
      calc
        |S t * W t - S t * Wtilde t| = S t * |W t - Wtilde t| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hSpos.le]
        _ ≤ S t * ((4 / 3 : ℝ) * A * γ t * Wtilde t) :=
          mul_le_mul_of_nonneg_left hcross hSpos.le
        _ = (4 / 3 : ℝ) * A * γ t * (S t * Wtilde t) := by ring
        _ ≤ (4 / 3 : ℝ) * A * γ t * (K * M) := by
          exact mul_le_mul_of_nonneg_left hSM (mul_nonneg (by positivity) (hγnonneg t ht₀))
        _ = (4 / 3 : ℝ) * A * K * M * γ t := by ring
    have hHlim : Filter.Tendsto (fun t => (4 / 3 : ℝ) * A * K * M * γ t)
        Filter.atTop (nhds 0) := by
      convert (((tendsto_const_nhds.mul tendsto_const_nhds).mul tendsto_const_nhds).mul hγ_to_zero)
        using 1 <;> ring
    have hRlim : Filter.Tendsto (fun t => S t * W t - S t * Wtilde t)
        Filter.atTop (nhds 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Real.norm_eq_abs] using
        squeeze_zero' (Filter.Eventually.of_forall fun t => abs_nonneg _) hRbound hHlim
    have hWcrit : ∀ t ≥ t₁,
        W t ≤ (2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) := by
      intro t ht
      have hWt : W t ≤ 2 * Wtilde t := (hcmp t (le_trans hTcmp_t₁ ht)).2.2.2
      have hSW : S t * W t ≤ 2 * (K * M) := by
        calc
          S t * W t ≤ S t * (2 * Wtilde t) :=
            mul_le_mul_of_nonneg_left hWt (by dsimp [S]; positivity)
          _ = 2 * (S t * Wtilde t) := by ring
          _ ≤ 2 * (K * M) := mul_le_mul_of_nonneg_left (by
            rw [hscaled t ht]
            exact mul_le_mul_of_nonneg_left (hFbound t ht) (by dsimp [K]; positivity)) (by norm_num)
      calc
        W t = Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) * (S t * W t) := by
          dsimp [S]
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
          simp
        _ ≤ Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) * (2 * (K * M)) :=
          mul_le_mul_of_nonneg_left hSW (Real.exp_pos _).le
        _ = (2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) := by ring
    refine ⟨K * L, mul_nonneg (by dsimp [K]; positivity) hLnonneg, ?_, ?_⟩
    have hsum := hscaledlim.add hRlim
    · simpa [S, sub_add_cancel] using hsum
    · let C : ℝ := max (2 * K * M) (max ((2 / η) * (2 * K * M)) (2 * (2 * K * M)))
      have hKM0 : 0 ≤ 2 * K * M := by
        exact mul_nonneg (mul_nonneg (by norm_num) (by dsimp [K]; positivity)) hMnonneg
      refine ⟨t₁, ht₁₀, C, ?_, ?_⟩
      · dsimp [C]
        exact le_trans hKM0 (le_max_left _ _)
      intro t ht
      have hC_W : 2 * K * M ≤ C := by dsimp [C]; exact le_max_left _ _
      have hC_dist : (2 / η) * (2 * K * M) ≤ C := by
        dsimp [C]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      have hC_vel : 2 * (2 * K * M) ≤ C := by
        dsimp [C]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hE0 : 0 ≤ Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) := (Real.exp_pos _).le
      have hE := hWcrit t ht
      have ht₀ : t₀ ≤ t := le_trans ht₁₀ ht
      have hgap : Phi (x t) - minimum ≤
          (2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) :=
        le_trans (hgap_le_W t ht₀) hE
      have hdist : ‖x t - xbar‖ ^ 2 ≤
          (2 / η) * (2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) := by
        have hs := hstrong (x t)
        rw [hxbar] at hs
        have hη : η / 2 * ‖x t - xbar‖ ^ 2 ≤ Phi (x t) - minimum := by linarith
        have hη' : η * ‖x t - xbar‖ ^ 2 ≤ 2 * (Phi (x t) - minimum) := by
          calc
            η * ‖x t - xbar‖ ^ 2 = 2 * (η / 2 * ‖x t - xbar‖ ^ 2) := by ring
            _ ≤ 2 * (Phi (x t) - minimum) :=
              mul_le_mul_of_nonneg_left hη (by norm_num)
        have hbound : η * ‖x t - xbar‖ ^ 2 ≤
            2 * ((2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s)) :=
          le_trans hη' (mul_le_mul_of_nonneg_left hgap (by norm_num))
        have hdiv : ‖x t - xbar‖ ^ 2 ≤
            (2 * ((2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s))) / η :=
          (le_div_iff₀ hηpos).2 (by
            calc
              ‖x t - xbar‖ ^ 2 * η = η * ‖x t - xbar‖ ^ 2 := by ring
              _ ≤ 2 * ((2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s)) := hbound)
        calc
          ‖x t - xbar‖ ^ 2 ≤
              (2 * ((2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s))) / η := hdiv
          _ = (2 / η) * (2 * K * M) *
              Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) := by
            rw [div_eq_mul_inv]
            ring
      have hvel : ‖deriv x t‖ ^ 2 ≤
          2 * (2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) := by
        have hkinhalf : (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 ≤ W t := by
          rw [hW t ht₀]
          linarith [hgap_nonneg t ht₀]
        have hkin : ‖deriv x t‖ ^ 2 ≤ 2 * W t := by
          calc
            ‖deriv x t‖ ^ 2 = 2 * ((1 / 2 : ℝ) * ‖deriv x t‖ ^ 2) := by ring
            _ ≤ 2 * W t := mul_le_mul_of_nonneg_left hkinhalf (by norm_num)
        calc
          ‖deriv x t‖ ^ 2 ≤ 2 * W t := hkin
          _ ≤ 2 * ((2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s)) :=
            mul_le_mul_of_nonneg_left hE (by norm_num)
          _ = 2 * (2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) := by ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact le_trans hE (mul_le_mul_of_nonneg_right hC_W hE0)
      · exact le_trans hgap (mul_le_mul_of_nonneg_right hC_W hE0)
      · exact le_trans hdist (by
          calc
            (2 / η) * (2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) =
                ((2 / η) * (2 * K * M)) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) := by ring
            _ ≤ C * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) :=
              mul_le_mul_of_nonneg_right hC_dist hE0)
      · exact le_trans hvel (by
          calc
            2 * (2 * K * M) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) =
                (2 * (2 * K * M)) * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) := by ring
            _ ≤ C * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) :=
              mul_le_mul_of_nonneg_right hC_vel hE0)

private theorem convex_gradient_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Phi : H → ℝ}
    (hconvex : ConvexOn ℝ Set.univ Phi) {z : H} (hdiff : DifferentiableAt ℝ Phi z)
    (y : H) : inner ℝ (gradient Phi z) (y - z) ≤ Phi y - Phi z := by
  let L : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z y
  have hconvex' : ConvexOn ℝ Set.univ (Phi ∘ L) := by
    simpa using hconvex.comp_affineMap L
  have hdL : HasDerivAt L (y - z) 0 := by
    change HasDerivAt (fun u : ℝ => AffineMap.lineMap z y u) (y - z) 0
    simp only [AffineMap.lineMap_apply_module']
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).add_const z)
  have hdPhi : HasFDerivAt Phi (fderiv ℝ Phi z) (L 0) := by
    simpa [L] using hdiff.hasFDerivAt
  have hline := hdPhi.comp_hasDerivAt 0 hdL
  have hsupport := hconvex'.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hline
  simpa [L, Function.comp_def, slope_def_field, inner_gradient_left hdiff] using hsupport

/-- Theorem 3.12: subcritical exponential decay and the critical scaled limit. -/
theorem thm_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ) (xbar : H)
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀))
    (hγ_to_zero : Filter.Tendsto γ Filter.atTop (nhds 0))
    (hPhi : ContDiff ℝ 1 Phi) (hconvex : ConvexOn ℝ Set.univ Phi)
    (htraj : ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
      ∀ t ∈ Set.Ici t₀,
        let v := derivWithin x (Set.Ici t₀)
        derivWithin v (Set.Ici t₀) t + γ t • v t + gradient Phi (x t) = 0)
    (hstrong : ∃ η > 0, ∀ z : H, Phi z ≥ Phi xbar + η / 2 * ‖z - xbar‖ ^ 2) :
    let minimum := Phi xbar
    let W := fun t => (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + Phi (x t) - minimum
    ((∀ ε > 0, ∀ᶠ t in Filter.atTop, |deriv γ t| ≤ ε * γ t) →
      ∀ m, 0 < m → m < 2 / 3 → ∃ t₁ ≥ t₀, ∃ C ≥ 0, ∀ t ≥ t₁,
        W t ≤ C * Real.exp (-m * ∫ s in t₀..t, γ s) ∧
        Phi (x t) - minimum ≤ C * Real.exp (-m * ∫ s in t₀..t, γ s) ∧
        ‖x t - xbar‖ ^ 2 ≤ C * Real.exp (-m * ∫ s in t₀..t, γ s) ∧
        ‖deriv x t‖ ^ 2 ≤ C * Real.exp (-m * ∫ s in t₀..t, γ s)) ∧
    (MeasureTheory.IntegrableOn (deriv γ) (Set.Ici t₀) →
      MeasureTheory.IntegrableOn (fun t => γ t ^ 2) (Set.Ici t₀) →
      ∃ l ≥ 0, Filter.Tendsto
        (fun t => Real.exp ((2 / 3 : ℝ) * ∫ s in t₀..t, γ s) * W t) Filter.atTop (nhds l) ∧
        ∃ t₁ ≥ t₀, ∃ C ≥ 0, ∀ t ≥ t₁,
          W t ≤ C * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) ∧
          Phi (x t) - minimum ≤ C * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) ∧
          ‖x t - xbar‖ ^ 2 ≤ C * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s) ∧
          ‖deriv x t‖ ^ 2 ≤ C * Real.exp (-(2 / 3 : ℝ) * ∫ s in t₀..t, γ s)) := by
  intro minimum W
  have hargmin : xbar ∈ Optimization.argminSet Phi := by
    obtain ⟨η, hη, hs⟩ := hstrong
    intro z
    linarith [hs z, show 0 ≤ η / 2 * ‖z - xbar‖ ^ 2 by positivity]
  let h := squaredDistance Phi x xbar hargmin
  have hPhiD : Differentiable ℝ Phi := hPhi.differentiable (by norm_num)
  have hx : ContDiffOn ℝ 2 x (Set.Ioi t₀) := htraj.1.mono Set.Ioi_subset_Ici_self
  have hv : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hx).2.2
  have hx' : ContDiffOn ℝ 1 x (Set.Ioi t₀) := hx.of_le (by norm_num)
  have hxD : ∀ t > t₀, HasDerivAt x (deriv x t) t :=
    fun t ht => ((hx.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hvD : ∀ t > t₀, HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    fun t ht => ((hv.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  have hγD : ∀ t ∈ Set.Ioi t₀, HasDerivAt γ (deriv γ t) t :=
    fun t ht => ((hγdiff t (show t₀ ≤ t from (show t₀ < t from ht).le)).differentiableAt
      (Ici_mem_nhds ht)).hasDerivAt
  have hODE : ∀ t > t₀, deriv (deriv x) t + γ t • deriv x t + gradient Phi (x t) = 0 := by
    intro t ht
    have heq := htraj.2 t ht.le
    dsimp only at heq
    have hvEq : derivWithin x (Set.Ici t₀) =ᶠ[nhds t] deriv x := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact derivWithin_of_mem_nhds (Ici_mem_nhds hs)
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht), hvEq.deriv_eq,
      derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at heq
  have hWdiff : ContDiffOn ℝ 1 W (Set.Ioi t₀) := by
    exact (((hv.norm_sq ℝ).const_smul (1 / 2 : ℝ)).add
      (hPhi.contDiffOn.comp hx' (Set.mapsTo_univ _ _))).sub contDiffOn_const
  have hW_ac : ∀ ⦃a b⦄, t₀ < a → a ≤ b → AbsolutelyContinuousOnInterval W a b := by
    intro a b ha hab
    apply ContDiffOn.absolutelyContinuousOnInterval
    refine hWdiff.mono ?_
    rw [Set.uIcc_of_le hab]
    exact fun t ht => lt_of_lt_of_le ha ht.1
  have hhdot : ∀ t > t₀, deriv h t = inner ℝ (deriv x t) (x t - xbar) := by
    intro t ht
    have hd := (((hxD t ht).sub_const xbar).norm_sq).const_mul (1 / 2 : ℝ)
    change deriv (fun s => (1 / 2 : ℝ) * ‖x s - xbar‖ ^ 2) t = _
    rw [hd.deriv, real_inner_comm]
    ring
  have hhdot_diff : ContDiffOn ℝ 1 (deriv h) (Set.Ioi t₀) :=
    (hv.inner ℝ (hx'.sub contDiffOn_const)).congr hhdot
  have hhdot_ac : ∀ ⦃a b⦄, t₀ < a → a ≤ b →
      AbsolutelyContinuousOnInterval (deriv h) a b := by
    intro a b ha hab
    apply ContDiffOn.absolutelyContinuousOnInterval
    refine hhdot_diff.mono ?_
    rw [Set.uIcc_of_le hab]
    exact fun t ht => lt_of_lt_of_le ha ht.1
  have henergy : ∀ t > t₀, deriv W t = -γ t * ‖deriv x t‖ ^ 2 := by
    intro t ht
    have hP := hPhiD (x t)
    have hP' := hP.hasFDerivAt.comp_hasDerivAt t (hxD t ht)
    have hd := ((((hvD t ht).norm_sq).const_mul (1 / 2 : ℝ)).add hP').sub_const minimum
    have hdW : HasDerivAt W _ t := hd
    rw [hdW.deriv, ← inner_gradient_left hP]
    have hi := congrArg (fun u : H => inner ℝ u (deriv x t)) (hODE t ht)
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_zero_left] at hi
    rw [real_inner_comm (deriv (deriv x) t) (deriv x t)]
    linarith
  have hdistance : ∀ t > t₀,
      deriv (deriv h) t + γ t * deriv h t ≤ ‖deriv x t‖ ^ 2 - (Phi (x t) - minimum) := by
    intro t ht
    have heq : deriv h =ᶠ[nhds t] fun s => inner ℝ (deriv x s) (x s - xbar) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hhdot s hs
    rw [heq.deriv_eq, ((hvD t ht).inner ℝ ((hxD t ht).sub_const xbar)).deriv,
      hhdot t ht, real_inner_self_eq_norm_sq]
    have hi := congrArg (fun u : H => inner ℝ u (x t - xbar)) (hODE t ht)
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hi
    have hsupport := convex_gradient_support hconvex (hPhiD (x t)) xbar
    rw [show xbar - x t = -(x t - xbar) by abel, inner_neg_right] at hsupport
    change _ ≤ ‖deriv x t‖ ^ 2 - (Phi (x t) - Phi xbar)
    linarith
  exact decay_of_energy_identities t₀ minimum γ W h x Phi xbar hγnonneg hγ_to_zero rfl hstrong
    (fun _ _ => rfl) henergy hdistance hhdot hW_ac hhdot_ac
    (fun t ht => ((hWdiff.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt)
    hγD
    (fun t ht => ((hhdot_diff.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt)
    (by
      intro a b ha _
      have hc : ContinuousOn γ (Set.Icc a b) :=
        hγdiff.continuousOn.mono (fun _ hs => ha.trans hs.1)
      exact hc.integrableOn_Icc)
