import Mathlib

private lemma AbsolutelyContinuousOnInterval.comp_lipschitzOn
    {a b : ℝ} {f g : ℝ → ℝ} {K : NNReal}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : LipschitzOnWith K g (f '' Set.uIcc a b)) :
    AbsolutelyContinuousOnInterval (g ∘ f) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := hf (ε / ((K : ℝ) + 1)) (by positivity)
  refine ⟨δ, hδ, fun (n, I) hnI hsum ↦ ?_⟩
  calc
    ∑ i ∈ Finset.range n, dist ((g ∘ f) (I i).1) ((g ∘ f) (I i).2)
        ≤ ∑ i ∈ Finset.range n, (K : ℝ) * dist (f (I i).1) (f (I i).2) := by
          apply Finset.sum_le_sum
          intro i hi
          have h₁ : f (I i).1 ∈ f '' Set.uIcc a b :=
            ⟨(I i).1, (hnI.left i hi).left, rfl⟩
          have h₂ : f (I i).2 ∈ f '' Set.uIcc a b :=
            ⟨(I i).2, (hnI.left i hi).right, rfl⟩
          have h := hg h₁ h₂
          apply ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (edist_ne_top _ _)) at h
          simpa [Function.comp_apply, ENNReal.toReal_mul, ← dist_edist] using h
    _ = (K : ℝ) * ∑ i ∈ Finset.range n, dist (f (I i).1) (f (I i).2) := by
          rw [Finset.mul_sum]
    _ ≤ ((K : ℝ) + 1) * ∑ i ∈ Finset.range n, dist (f (I i).1) (f (I i).2) := by
          gcongr
          linarith
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := by
          gcongr
          exact hδ_bound _ hnI hsum
    _ = ε := by field

private theorem ac_exp_neg_intervalIntegral {a b : ℝ} {m : ℝ → ℝ}
    (hm : IntervalIntegrable m MeasureTheory.volume a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (- (∫ s in a..x, m s))) a b := by
  let B : ℝ → ℝ := fun x => ∫ s in a..x, m s
  have hB : AbsolutelyContinuousOnInterval B a b := by
    simpa [B] using hm.absolutelyContinuousOnInterval_intervalIntegral (by simp : a ∈ Set.uIcc a b)
  have hcont : ContinuousOn B (Set.uIcc a b) := hB.continuousOn
  obtain ⟨M, -, hM⟩ := (isCompact_uIcc.bddAbove_image hcont).exists_ge 0
  obtain ⟨m', -, hm'⟩ := (isCompact_uIcc.bddBelow_image hcont).exists_le 0
  have hrange : B '' Set.uIcc a b ⊆ Set.Icc m' M := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨hm' _ ⟨x, hx, rfl⟩, hM _ ⟨x, hx, rfl⟩⟩
  have hexp : ContDiffOn ℝ 1 (fun x : ℝ => Real.exp (-x)) (Set.Icc m' M) := by
    fun_prop
  obtain ⟨K, hK⟩ := hexp.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  simpa [B, Function.comp_def] using hB.comp_lipschitzOn (hK.mono hrange)

private theorem ac_mul_exp_neg_primitive {a b c : ℝ} {m w : ℝ → ℝ}
    (hm : IntervalIntegrable m MeasureTheory.volume a b)
    (hmw : IntervalIntegrable (fun s => m s * w s) MeasureTheory.volume a b) :
    AbsolutelyContinuousOnInterval
      (fun x => Real.exp (- (∫ s in a..x, m s)) * (c + ∫ s in a..x, m s * w s)) a b := by
  have h2 : AbsolutelyContinuousOnInterval (fun x => c + ∫ s in a..x, m s * w s) a b := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b := by
      rw [absolutelyContinuousOnInterval_iff]
      intro δ hδ
      refine ⟨1, zero_lt_one, ?_⟩
      intro n hI hsum
      simpa using hδ
    simpa using hconst.add
      (hmw.absolutelyContinuousOnInterval_intervalIntegral (by simp : a ∈ Set.uIcc a b))
  exact (ac_exp_neg_intervalIntegral hm).mul h2

theorem integral_gronwall_nonnegative_coefficient (u b : ℝ → ℝ) (a t0 : ℝ)
    (hu : ∀ t, 0 ≤ u t)
    (hucont : Continuous u) (hbi : MeasureTheory.IntegrableOn b (Set.Ici t0))
    (hb_nonneg : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ici t0)), 0 ≤ b s)
    (hineq : ∀ t ≥ t0, u t ≤ a + ∫ s in t0..t, b s * u s) :
    ∀ t ≥ t0, u t ≤ a * Real.exp (∫ s in t0..t, b s) := by
  intro t ht
  have hb_int : IntervalIntegrable b MeasureTheory.volume t0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact hbi.mono_set Set.Icc_subset_Ici_self
  have hbu_int : IntervalIntegrable (fun s => b s * u s) MeasureTheory.volume t0 t := by
    apply hb_int.mul_continuousOn
    simpa [Set.uIcc_of_le ht] using hucont.continuousOn
  let B : ℝ → ℝ := fun x => ∫ s in t0..x, b s
  let v : ℝ → ℝ := fun x => a + ∫ s in t0..x, b s * u s
  let q : ℝ → ℝ := fun x => Real.exp (- B x) * v x
  have hq_ac : AbsolutelyContinuousOnInterval q t0 t := by
    simpa [q, B, v] using ac_mul_exp_neg_primitive (c := a) hb_int hbu_int
  have hb_nonneg_on : ∀ᵐ x : ℝ, x ∈ Set.Ici t0 → 0 ≤ b x :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ici).mp hb_nonneg
  have hderiv : ∀ᵐ x : ℝ ∂MeasureTheory.volume.restrict (Set.Icc t0 t), deriv q x ≤ 0 := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hb_int.ae_hasDerivAt_integral, hbu_int.ae_hasDerivAt_integral,
      hb_nonneg_on] with x hB hv hb hx
    have hB' : HasDerivAt B (b x) x := by
      simpa [B] using hB (by simpa [Set.uIcc_of_le ht] using hx) t0
        (by simpa [Set.uIcc_of_le ht])
    have hv' : HasDerivAt v (b x * u x) x := by
      simpa [v, add_comm, add_left_comm, add_assoc] using
        (hv (by simpa [Set.uIcc_of_le ht] using hx) t0
          (by simpa [Set.uIcc_of_le ht])).const_add a
    have huv : u x ≤ v x := by
      simpa [v] using hineq x hx.1
    have hmul : b x * u x ≤ b x * v x :=
      mul_le_mul_of_nonneg_left huv (hb hx.1)
    have hq' := ((hB'.neg.exp).mul hv')
    change deriv ((fun y => Real.exp (-B y)) * v) x ≤ 0
    rw [show deriv ((fun y => Real.exp (-B y)) * v) x =
      Real.exp (-B x) * -b x * v x + Real.exp (-B x) * (b x * u x) by
        simpa only [Pi.neg_apply] using hq'.deriv]
    calc
      Real.exp (-B x) * -b x * v x + Real.exp (-B x) * (b x * u x)
          = Real.exp (-B x) * (b x * u x - b x * v x) := by ring
      _ ≤ Real.exp (-B x) * 0 := by gcongr; linarith
      _ = 0 := by ring
  have hmono : (∫ x in t0..t, deriv q x) ≤ ∫ x in t0..t, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_ae_restrict ht
    · exact hq_ac.intervalIntegrable_deriv
    · exact intervalIntegrable_const
    · exact hderiv
  have hftc : (∫ x in t0..t, deriv q x) = q t - q t0 :=
    hq_ac.integral_deriv_eq_sub
  have hq : q t ≤ q t0 := by
    rw [hftc] at hmono
    simpa using hmono
  have hq0 : q t0 = a := by simp [q, B, v]
  rw [hq0] at hq
  have hmulq := mul_le_mul_of_nonneg_left hq (Real.exp_nonneg (B t))
  have hv_bound : v t ≤ a * Real.exp (B t) := by
    calc
      v t = Real.exp (B t) * (Real.exp (-B t) * v t) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp (B t) * a := hmulq
      _ = a * Real.exp (B t) := by ring
  exact (hineq t ht).trans (by simpa [v, B] using hv_bound)
