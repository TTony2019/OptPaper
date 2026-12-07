import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_4
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_5
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.thm_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_2
namespace AttouchBalhagChbaniRiahi2022

set_option maxHeartbeats 800000

-- At the left endpoint the paper's derivative is the right derivative.
noncomputable def wCoefficientOn (t₀ : ℝ) (b β : ℝ → ℝ) (t : ℝ) : ℝ :=
  b t - derivWithin β (Set.Ici t₀) t - β t / t

/-- Theorem 3.2 on the solution interval. -/
theorem theorem_3_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α : ℝ) (f : H → ℝ) (x : ℝ → H) (β b : ℝ → ℝ) (z : H)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f) (hz : z ∈ Optimization.argminSet f)
    (hx : IsClassicalIGSSolution t₀ f x (fun t => α / t) β b)
    (ht₀_pos : 0 < t₀) (hα : 1 < α)
    (hβ : ContDiffOn ℝ 1 β (Set.Ici t₀)) (hb : ContDiffOn ℝ 1 b (Set.Ici t₀))
    (hw : DifferentiableOn ℝ (wCoefficientOn t₀ b β) (Set.Ici t₀))
    (hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t) (hβ_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hG2 : ∀ t ∈ Set.Ici t₀, derivWithin β (Set.Ici t₀) t + β t / t < b t)
    (hG3 : ∀ t ∈ Set.Ici t₀,
      t * derivWithin (wCoefficientOn t₀ b β) (Set.Ici t₀) t ≤
        (α - 3) * wCoefficientOn t₀ b β t) :
    (∀ t ∈ Set.Ici t₀, 0 < wCoefficientOn t₀ b β t) ∧
    HasRate (fun t => f (x t) - Optimization.minimumValue f)
      (fun t => (t ^ 2 * wCoefficientOn t₀ b β t)⁻¹) ∧
    TailIntegrable t₀ (fun t =>
      t * ((α - 3) * wCoefficientOn t₀ b β t -
        t * derivWithin (wCoefficientOn t₀ b β) (Set.Ici t₀) t) *
        (f (x t) - Optimization.minimumValue f)) ∧
    TailIntegrable t₀ (fun t => t ^ 2 * β t * wCoefficientOn t₀ b β t * ‖gradient f (x t)‖ ^ 2) := by
  let I := Set.Ici t₀
  let a := α - 1
  let Γ := fun t => t / a
  let w := wCoefficientOn t₀ b β
  let γ := fun t => α / t
  let θ := fun t => Γ t ^ 2
  let σ := fun t => (Γ t)⁻¹
  let W := fun t => θ t * w t
  let c := fun t => Real.sqrt (W t / b t)
  let F₁ := fun t => β t * Γ t
  let F₂ := fun t => W t + F₁ t
  have ha : 0 < a := sub_pos.mpr hα
  have ht_pos (t : ℝ) (ht : t ∈ I) : 0 < t := ht₀_pos.trans_le ht
  have hΓ_pos (t : ℝ) (ht : t ∈ I) : 0 < Γ t := div_pos (ht_pos t ht) ha
  have hσ_ne (t : ℝ) (ht : t ∈ I) : σ t ≠ 0 := inv_ne_zero (hΓ_pos t ht).ne'
  have hw_pos (t : ℝ) (ht : t ∈ I) : 0 < w t := by
    dsimp [w, wCoefficientOn]
    linarith [hG2 t ht]
  have hW_pos (t : ℝ) (ht : t ∈ I) : 0 < W t :=
    mul_pos (sq_pos_of_pos (hΓ_pos t ht)) (hw_pos t ht)
  have hγ : ContDiffOn ℝ 1 γ I :=
    contDiffOn_const.div contDiffOn_id (fun t ht => (ht_pos t ht).ne')
  have hu := uniqueDiffOn_Ici t₀
  have hβd := hβ.differentiableOn one_ne_zero
  have hΓ' (t : ℝ) : HasDerivAt Γ (1 / a) t := by
    simpa only [Γ, id_eq] using (hasDerivAt_id t).div_const a
  have hΓd : DifferentiableOn ℝ Γ I := fun t _ => (hΓ' t).differentiableAt.differentiableWithinAt
  have hθd : DifferentiableOn ℝ θ I := hΓd.pow 2
  have hweight : Set.EqOn (fun t => c t ^ 2 * b t) W I := by
    intro t ht
    dsimp [c]
    rw [Real.sq_sqrt (div_nonneg (hW_pos t ht).le (hb_pos t ht).le)]
    field_simp [(hb_pos t ht).ne']
  have hK : Set.EqOn (fun t => θ t * σ t) Γ I := by
    intro t ht
    dsimp [θ, σ]
    field_simp [(hΓ_pos t ht).ne']
  have hKt (t : ℝ) (ht : t ∈ I) : θ t * σ t = Γ t := hK ht
  have hWt (t : ℝ) (ht : t ∈ I) : c t ^ 2 * b t = W t := hweight ht
  have hA : Set.EqOn (fun t => θ t * σ t ^ 2 + (0 : ℝ)) (fun _ => 1) I := by
    intro t ht
    dsimp [θ, σ]
    field_simp [(hΓ_pos t ht).ne'] <;> ring
  have hF₁ : Set.EqOn (fun t => β t * θ t * σ t) F₁ I := by
    intro t ht
    change β t * θ t * σ t = β t * Γ t
    rw [mul_assoc, hKt t ht]
  have hF₂ : Set.EqOn (fun t => c t ^ 2 * b t + β t * θ t * σ t) F₂ I := by
    intro t ht
    exact congrArg₂ (· + ·) (hweight ht) (hF₁ ht)
  have hF₁d : DifferentiableOn ℝ F₁ I := hβd.mul hΓd
  have hF₂d : DifferentiableOn ℝ F₂ I := (hθd.mul hw).add hF₁d
  have hθ' (t : ℝ) : HasDerivWithinAt θ (2 * Γ t * (1 / a)) I t := by
    simpa only [θ, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one] using
      ((hΓ' t).hasDerivWithinAt (s := I)).pow 2
  have d₁ (t : ℝ) (ht : t ∈ I) :
      derivWithin F₁ I t = derivWithin β I t * Γ t + β t * (1 / a) := by
    simpa only [Pi.mul_apply] using
      ((hβd t ht).hasDerivWithinAt.mul (hΓ' t).hasDerivWithinAt).derivWithin (hu t ht)
  have d₂ (t : ℝ) (ht : t ∈ I) :
      derivWithin F₂ I t =
        (2 * Γ t * (1 / a) * w t + θ t * derivWithin w I t) +
          (derivWithin β I t * Γ t + β t * (1 / a)) := by
    have hWd := (hθ' t).mul (hw t ht).hasDerivWithinAt
    have hF₁' := (hβd t ht).hasDerivWithinAt.mul (hΓ' t).hasDerivWithinAt
    simpa only [Pi.mul_apply, Pi.add_apply] using (hWd.add hF₁').derivWithin (hu t ht)
  have hvalue (t : ℝ) (ht : t ∈ I) :
      θ t * b t * σ t - derivWithin F₂ I t =
        (t / a ^ 2) * ((α - 3) * w t - t * derivWithin w I t) := by
    rw [d₂ t ht, mul_comm (θ t) (b t), mul_assoc, hKt t ht]
    dsimp [θ, Γ]
    conv_rhs => rw [show α - 3 = a - 2 by dsimp [a]; ring]
    have hw_eq : w t = b t - derivWithin β I t - β t / t := rfl
    rw [hw_eq]
    field_simp [ha.ne', (ht_pos t ht).ne'] <;> ring
  have hgradient (t : ℝ) (ht : t ∈ I) :
      b t * θ t * β t - derivWithin (fun s => θ s * β s ^ 2) I t / 2 =
        θ t * β t * w t := by
    have hd : derivWithin (fun s => θ s * β s ^ 2) I t =
        2 * Γ t * (1 / a) * β t ^ 2 + θ t * (2 * β t * derivWithin β I t) := by
      simpa only [Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one] using
        ((hθ' t).mul ((hβd t ht).hasDerivWithinAt.pow 2)).derivWithin (hu t ht)
    rw [hd]
    dsimp [θ, Γ, w, wCoefficientOn]
    field_simp [ha.ne', (ht_pos t ht).ne'] <;> ring
  have hL : LyapunovConditionsOn t₀ γ β b c θ σ 0 := by
    refine ⟨hF₁d.congr hF₁, hF₂d.congr hF₂, hβd.mul hθd, hΓd.congr hK, ?_, hθd, hβd, ?_⟩
    · simp only [Pi.zero_apply]
      exact (differentiableOn_const (1 : ℝ)).congr hA
    intro t ht
    have htn := (ht_pos t ht).ne'
    have ha_ne := ha.ne'
    have hΓne := (hΓ_pos t ht).ne'
    have dθ := (hθ' t).derivWithin (hu t ht)
    have hdelta : σ t - γ t = -1 / t := by
      dsimp [σ, γ, Γ, a]
      field_simp [htn]
      <;> ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [derivWithin_congr hF₁ (hF₁ ht), d₁ t ht,
        mul_comm (θ t) (b t), mul_assoc, hKt t ht]
      have heq : derivWithin β I t * Γ t + β t * (1 / a) - b t * Γ t =
          - (Γ t * w t) := by
        dsimp [Γ, w, wCoefficientOn]
        field_simp [ha_ne, htn] <;> ring
      rw [heq]
      exact neg_nonpos.mpr (mul_nonneg (hΓ_pos t ht).le (hw_pos t ht).le)
    · rw [derivWithin_congr hF₂ (hF₂ ht)]
      have hn : 0 ≤ (t / a ^ 2) * ((α - 3) * w t - t * derivWithin w I t) :=
        mul_nonneg (div_nonneg (ht_pos t ht).le (sq_nonneg _)) (sub_nonneg.mpr (hG3 t ht))
      linarith only [hvalue t ht, hn]
    · have dβθ : derivWithin (fun s => β s * θ s) I t =
          derivWithin β I t * θ t + β t * (2 * Γ t * (1 / a)) := by
        simpa only [Pi.mul_apply] using
          ((hβd t ht).hasDerivWithinAt.mul (hθ' t)).derivWithin (hu t ht)
      have hbc : b t * (c t ^ 2 - θ t) = W t - b t * θ t := by
        calc
          _ = c t ^ 2 * b t - b t * θ t := by ring
        _ = _ := by rw [hWt t ht]
      rw [hbc, hdelta, dβθ]
      dsimp [W, θ, Γ, w, wCoefficientOn]
      field_simp [ha_ne, htn] <;> ring
    · rw [derivWithin_congr hK (hK ht), (hΓ' t).hasDerivWithinAt.derivWithin (hu t ht),
        hKt t ht, hdelta]
      simp only [Pi.zero_apply, add_zero, Γ]
      field_simp [ha_ne, htn] <;> ring
    · simp only [Pi.zero_apply]
      rw [derivWithin_congr hA (hA ht)]
      simp only [derivWithin_fun_const, Pi.zero_apply, le_refl]
    · rw [dθ, hdelta]
      have heq : 2 * Γ t * (1 / a) + 2 * (-1 / t) * θ t = 0 := by
        dsimp [Γ, θ]
        field_simp [ha_ne, htn] <;> ring
      rw [heq]
    · rw [dθ]
      have heq : β t * (β t * (2 * Γ t * (1 / a)) +
          2 * (derivWithin β I t - b t) * θ t) = -(2 * β t * θ t * w t) := by
        dsimp [θ, Γ, w, wCoefficientOn]
        field_simp [ha_ne, htn] <;> ring
      rw [heq]
      exact neg_nonpos.mpr (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (hβ_nonneg t ht)) (sq_nonneg _))
        (hw_pos t ht).le)
  have hden (t : ℝ) (ht : t ∈ I) : 0 < c t ^ 2 * b t := by
    rw [hWt t ht]
    exact hW_pos t ht
  let E := fun t : Set.Ici t₀ => lyapunovEnergyOn t₀ f x z hz b c θ σ 0 β t
    (hx.1.differentiableOn (by norm_num) t t.property) (hf.2 (x t)) (hσ_ne t t.property)
  obtain ⟨_, _, hpoint, hvi, hgi⟩ :=
    theorem_2_1_on t₀ f x γ β b c θ σ 0 z hf hz hx hL hγ hβ hb
      (fun t _ => sq_nonneg (Γ t)) (fun _ _ => le_rfl) hσ_ne hden
  have hminimum := Optimization.minimumValue_eq_of_mem_argminSet f hz
  refine ⟨hw_pos, ?_, ?_, ?_⟩
  · rw [HasRate, Asymptotics.isBigO_iff]
    refine ⟨E ⟨t₀, Set.self_mem_Ici⟩ * a ^ 2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    have hq : 0 < t ^ 2 * w t := mul_pos (sq_pos_of_pos (ht_pos t ht)) (hw_pos t ht)
    rw [hminimum, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hz (x t))),
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq.le), ← div_eq_mul_inv]
    apply (le_div_iff₀ hq).mpr
    have hp := hpoint ⟨t, ht⟩
    change c t ^ 2 * b t * (f (x t) - f z) ≤ E ⟨t₀, Set.self_mem_Ici⟩ at hp
    rw [hWt t ht] at hp
    have heq : W t = t ^ 2 * w t / a ^ 2 := by
      dsimp [W, θ, Γ]
      rw [div_pow, div_mul_eq_mul_div]
    rw [heq] at hp
    have hbound := (div_le_iff₀ (sq_pos_of_pos ha)).mp (show
        (t ^ 2 * w t * (f (x t) - f z)) / a ^ 2 ≤ E ⟨t₀, Set.self_mem_Ici⟩ by
      simpa only [div_mul_eq_mul_div] using hp)
    linarith only [hbound]
  · unfold TailIntegrable at hvi ⊢
    apply (hvi.const_mul (a ^ 2)).congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    change a ^ 2 * ((θ t * b t * σ t -
      derivWithin (fun s => c s ^ 2 * b s + β s * θ s * σ s) I t) *
        (f (x t) - Optimization.minimumValue f)) =
      t * ((α - 3) * w t - t * derivWithin w I t) * (f (x t) - Optimization.minimumValue f)
    rw [derivWithin_congr hF₂ (hF₂ ht), hvalue t ht]
    field_simp [ha.ne'] <;> ring
  · unfold TailIntegrable at hgi ⊢
    apply (hgi.const_mul (a ^ 2)).congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    change a ^ 2 * ((b t * θ t * β t - derivWithin (fun s => θ s * β s ^ 2) I t / 2) *
      ‖gradient f (x t)‖ ^ 2) = t ^ 2 * β t * w t * ‖gradient f (x t)‖ ^ 2
    rw [hgradient t ht]
    dsimp [θ, Γ]
    field_simp [ha.ne'] <;> ring

end AttouchBalhagChbaniRiahi2022
