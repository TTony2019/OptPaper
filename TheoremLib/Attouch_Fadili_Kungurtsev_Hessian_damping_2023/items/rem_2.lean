import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.lem_2

namespace AttouchFadiliKungurtsevHessianDamping2023

open Set MeasureTheory

private theorem integrableOn_ray_of_tail {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {t₀ T : ℝ} (hT : t₀ ≤ T) {u : ℝ → H} (hu : ContinuousOn u (Ici t₀))
    (hint : IntegrableOn u (Ici T)) : IntegrableOn u (Ici t₀) := by
  have hc : IntegrableOn u (Icc t₀ T) :=
    (hu.mono fun _ ht => ht.1).integrableOn_compact isCompact_Icc
  have hcover : Icc t₀ T ∪ Ici T = Ici t₀ := by
    ext t
    constructor
    · rintro (ht | ht)
      · exact ht.1
      · exact hT.trans ht
    · intro ht
      exact (le_total t T).elim (fun h => Or.inl ⟨ht, h⟩) Or.inr
  simpa only [hcover] using hc.union hint

set_option maxHeartbeats 1000000 in
/-- Corrected coefficient estimates and the corresponding weighted integrability test. -/
theorem remark_3_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ α b γ κ L : ℝ) (e : ℝ → H)
    (ht₀ : 0 < t₀) (hα : 3 < α) (hb : 2 < b) (hba : b < α - 1)
    (hγ : 0 < γ) (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hpole : ∀ t ∈ Ici t₀, t^2 - α * γ * t - (α + 1) * κ ≠ 0)
    (he : ContinuousOn e (Ici t₀)) :
    let a : ℝ → ℝ := fun t => t^2 * (t^2 - b * γ * t - b * κ) /
      (t^2 - α * γ * t - (α + 1) * κ)
    let β : ℝ → ℝ := fun t => γ + κ / t
    let β₀ := γ + |κ| / t₀
    let m : ℝ → ℝ := fun t => max t (max (L * |a t * β t|) (L * |a t| * β t^2))
    (∃ C T : ℝ, 0 ≤ C ∧ t₀ ≤ T ∧ ∀ t ≥ T,
      t^2 ≤ a t ∧ a t ≤ (t + C)^2 ∧ γ / 2 ≤ β t ∧ β t ≤ β₀ ∧
      (0 < L → max 1 (γ / 2) * L * (γ / 2) * t^2 ≤ m t ∧
        m t ≤ max 1 β₀ * L * β₀ * (t + C)^2)) ∧
    (0 < L → (IntegrableOn (fun t => m t • e t) (Ici t₀) ↔
      IntegrableOn (fun t => t^2 • e t) (Ici t₀))) ∧
    (L = 0 → EqOn m id (Ici t₀)) := by
  dsimp only
  let D (t : ℝ) := t^2 - α * γ * t - (α + 1) * κ
  let a (t : ℝ) := t^2 * (t^2 - b * γ * t - b * κ) / D t
  let β (t : ℝ) := γ + κ / t
  let β₀ := γ + |κ| / t₀
  let m (t : ℝ) := max t (max (L * |a t * β t|) (L * |a t| * β t^2))
  let U := max 1 β₀ * L * β₀
  let c := max 1 (γ / 2) * L * (γ / 2)
  let C := (α - b) * γ + (α + 1 - b) * κ
  let T := max t₀ (max (1 + 2 * (α * γ + (α + 1) * κ)) (1 / U))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (mul_nonneg (by linarith) hγ.le)
      (mul_nonneg (by linarith) hκ)
  have hT : t₀ ≤ T := le_max_left _ _
  have hβbounds : ∀ t ≥ t₀, γ / 2 ≤ β t ∧ β t ≤ β₀ := by
    intro t ht
    have htpos := ht₀.trans_le ht
    dsimp [β, β₀]
    rw [abs_of_nonneg hκ]
    have h₁ := div_nonneg hκ htpos.le
    exact ⟨by linarith, add_le_add_right (div_le_div_of_nonneg_left hκ ht₀ ht) _⟩
  have hβ₀ : 0 < β₀ := add_pos_of_pos_of_nonneg hγ (div_nonneg (abs_nonneg κ) ht₀.le)
  have hU (h : 0 < L) : 0 < U := by
    exact mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h) hβ₀
  have hc (h : 0 < L) : 0 < c := by
    exact mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h) (by linarith)
  have hbounds : ∀ t ≥ T, t^2 ≤ a t ∧ a t ≤ (t + C)^2 ∧
      γ / 2 ≤ β t ∧ β t ≤ β₀ ∧
      (0 < L → c * t^2 ≤ m t ∧ m t ≤ U * (t + C)^2) := by
    intro t ht
    have hthreshold : 1 + 2 * (α * γ + (α + 1) * κ) ≤ t :=
      (le_max_left _ _).trans ((le_max_right t₀ _).trans ht)
    have hterm₁ : 0 ≤ α * γ := mul_nonneg (by linarith) hγ.le
    have hterm₂ : 0 ≤ (α + 1) * κ := mul_nonneg (by linarith) hκ
    have ht1 : 1 ≤ t := by linarith
    have htpos : 0 < t := by linarith
    have hD : t^2 / 2 ≤ D t := by
      dsimp [D]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hterm₂,
        mul_nonneg (sub_nonneg.mpr hthreshold) htpos.le]
    have hDp : 0 < D t := lt_of_lt_of_le (by positivity) hD
    let N := (α - b) * γ * t + (α + 1 - b) * κ
    have hN : 0 ≤ N :=
      add_nonneg (mul_nonneg (mul_nonneg (by linarith) hγ.le) htpos.le)
        (mul_nonneg (by linarith) hκ)
    have hNt : N ≤ C * t := by
      dsimp [N, C]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1)
        (show 0 ≤ (α + 1 - b) * κ from mul_nonneg (by linarith) hκ)]
    have haeq : a t = t^2 + t^2 / D t * N := by
      dsimp [a, N]
      field_simp [hDp.ne']
      dsimp [D]
      ring
    have haratio : t^2 / D t ≤ 2 := (div_le_iff₀ hDp).2 (by linarith)
    have halow : t^2 ≤ a t := by
      rw [haeq]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hN)
    have haup : a t ≤ (t + C)^2 := by
      rw [haeq]
      have := (mul_le_mul_of_nonneg_right haratio hN).trans
        (mul_le_mul_of_nonneg_left hNt (by norm_num))
      nlinarith [sq_nonneg C]
    obtain ⟨hβlo, hβhi⟩ := hβbounds t (hT.trans ht)
    refine ⟨halow, haup, hβlo, hβhi, fun hLp => ?_⟩
    have ha0 : 0 ≤ a t := (sq_nonneg t).trans halow
    have hβ0 : 0 ≤ β t := by linarith
    have hm : m t = max t (L * a t * (β t * max 1 (β t))) := by
      dsimp [m]
      rw [abs_of_nonneg (mul_nonneg ha0 hβ0), abs_of_nonneg ha0]
      congr 1
      rcases le_total (β t) 1 with h | h
      · rw [max_eq_left h, mul_one, max_eq_left]
        · ring
        · have hsq : β t ^ 2 ≤ β t := by nlinarith [mul_nonneg hβ0 (sub_nonneg.mpr h)]
          have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hL ha0)
          linarith only [this, show L * (a t * β t) = L * a t * β t by ring]
      · rw [max_eq_right h, max_eq_right]
        · ring
        · have hsq : β t ≤ β t ^ 2 := by nlinarith [mul_nonneg hβ0 (sub_nonneg.mpr h)]
          have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hL ha0)
          linarith only [this, show L * (a t * β t) = L * a t * β t by ring]
    have hprodlo : (γ / 2) * max 1 (γ / 2) ≤ β t * max 1 (β t) :=
      mul_le_mul hβlo (max_le_max le_rfl hβlo)
        ((zero_le_one' ℝ).trans (le_max_left _ _)) hβ0
    have hprodhi : β t * max 1 (β t) ≤ β₀ * max 1 β₀ :=
      mul_le_mul hβhi (max_le_max le_rfl hβhi)
        ((zero_le_one' ℝ).trans (le_max_left _ _)) hβ₀.le
    rw [hm]
    constructor
    · apply le_trans _ (le_max_right _ _)
      dsimp [c]
      have := mul_le_mul (mul_le_mul_of_nonneg_left halow hL) hprodlo
        (show 0 ≤ γ / 2 * max 1 (γ / 2) by positivity) (mul_nonneg hL ha0)
      linarith only [this,
        show max 1 (γ / 2) * L * (γ / 2) * t^2 = L * t^2 * (γ / 2 * max 1 (γ / 2)) by ring]
    · apply max_le
      · have hUt : 1 / U ≤ t := (le_max_right _ _).trans ((le_max_right t₀ _).trans ht)
        have hUt' : 1 ≤ U * t := by
          have := (div_le_iff₀ (hU hLp)).1 hUt
          linarith only [this, mul_comm U t]
        have hmultiply : t ≤ U * t^2 := by
          simpa only [one_mul, pow_two, mul_assoc] using
            mul_le_mul_of_nonneg_right hUt' htpos.le
        have hsq : t^2 ≤ (t + C)^2 := by
          exact pow_le_pow_left₀ htpos.le (le_add_of_nonneg_right hC) 2
        exact hmultiply.trans (mul_le_mul_of_nonneg_left hsq (hU hLp).le)
      · have := mul_le_mul (mul_le_mul_of_nonneg_left haup hL) hprodhi
          (mul_nonneg hβ0 ((zero_le_one' ℝ).trans (le_max_left _ _)))
          (mul_nonneg hL (sq_nonneg _))
        dsimp [U]
        linarith only [this,
          show L * (t + C)^2 * (β₀ * max 1 β₀) = max 1 β₀ * L * β₀ * (t + C)^2 by ring]
  refine ⟨⟨C, T, hC, hT, hbounds⟩, ?_, ?_⟩
  · intro hLp
    have hβc : ContinuousOn β (Ici t₀) :=
      continuousOn_const.add (continuousOn_const.div continuousOn_id
        fun _ ht => (ht₀.trans_le ht).ne')
    have haC : ContinuousOn a (Ici t₀) := by
      dsimp [a]
      apply ContinuousOn.div _ (Continuous.continuousOn ?_) hpole
      · exact (continuousOn_id.pow 2).mul
          (((continuousOn_id.pow 2).sub (continuousOn_const.mul continuousOn_id)).sub
            continuousOn_const)
      · dsimp [D]
        fun_prop
    have hmC : ContinuousOn m (Ici t₀) := by
      dsimp [m]
      exact continuousOn_id.sup
        ((continuousOn_const.mul (haC.mul hβc).abs).sup
          ((continuousOn_const.mul haC.abs).mul (hβc.pow 2)))
    have hmc := hmC.smul he
    have htc := (continuousOn_id.pow 2).smul he
    have hcomp (t : ℝ) (ht : t ∈ Ici T) :
        c * t^2 ≤ m t ∧ m t ≤ (U * (1 + C)^2) * t^2 := by
      have ht1 : 1 ≤ t := by
        have hh : 1 + 2 * (α * γ + (α + 1) * κ) ≤ t :=
          (le_max_left _ _).trans ((le_max_right t₀ _).trans ht)
        linarith [mul_nonneg (show 0 ≤ α by linarith) hγ.le,
          mul_nonneg (show 0 ≤ α + 1 by linarith) hκ]
      obtain ⟨hlo, hhi⟩ := (hbounds t ht).2.2.2.2 hLp
      refine ⟨hlo, hhi.trans ?_⟩
      have hlin : t + C ≤ (1 + C) * t := by nlinarith [mul_nonneg hC (sub_nonneg.mpr ht1)]
      have hsq := pow_le_pow_left₀ (show 0 ≤ t + C by linarith) hlin 2
      calc
        U * (t + C)^2 ≤ U * ((1 + C) * t)^2 := mul_le_mul_of_nonneg_left hsq (hU hLp).le
        _ = _ := by ring
    have hset : Ici T ⊆ Ici t₀ := fun _ ht => hT.trans ht
    constructor
    · intro hint
      apply integrableOn_ray_of_tail hT htc
      have hmajor := ((hint.mono_set hset).norm.const_mul c⁻¹)
      apply Integrable.mono' hmajor ((htc.mono hset).aestronglyMeasurable measurableSet_Ici)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      change ‖t^2 • e t‖ ≤ c⁻¹ * ‖m t • e t‖
      have hmpos : 0 ≤ m t := (mul_nonneg (hc hLp).le (sq_nonneg t)).trans (hcomp t ht).1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg t), Real.norm_of_nonneg hmpos,
        ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ (hc hLp)).2 (by simpa only [mul_comm] using (hcomp t ht).1)
    · intro hint
      apply integrableOn_ray_of_tail hT hmc
      have hmajor := ((hint.mono_set hset).norm.const_mul (U * (1 + C)^2))
      apply Integrable.mono' hmajor ((hmc.mono hset).aestronglyMeasurable measurableSet_Ici)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      change ‖m t • e t‖ ≤ (U * (1 + C)^2) * ‖t^2 • e t‖
      have hmpos : 0 ≤ m t := (mul_nonneg (hc hLp).le (sq_nonneg t)).trans (hcomp t ht).1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg t), Real.norm_of_nonneg hmpos,
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcomp t ht).2 (norm_nonneg _)
  · intro hzero t ht
    change m t = t
    simp [m, hzero, max_eq_left (ht₀.le.trans ht)]

end AttouchFadiliKungurtsevHessianDamping2023
