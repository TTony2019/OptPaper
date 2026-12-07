import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.thm_1


namespace Comparative2024
noncomputable def energyCounterState : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | n+1 => let v := energyCounterState n
           (v.2,(1/2 : ℝ)*(v.2+(1-3/((n+1 : ℕ) : ℝ))*(v.2-v.1)))
noncomputable def energyCounterX : ℕ → ℝ
  | 0 => 0
  | n+1 => (energyCounterState n).2
noncomputable def energyCounterY (k : ℕ) : ℝ :=
  energyCounterX k+(1-3/(k : ℝ))*(energyCounterX k-energyCounterX (k-1))

theorem energyCounter_pair (n : ℕ) :
    energyCounterState n = (energyCounterX n,energyCounterX (n+1)) := by
  cases n with
  | zero => simp [energyCounterState,energyCounterX]
  | succ n => simp [energyCounterState,energyCounterX]

theorem energyCounter_generated :
    IsNAG 3 (1/2) (fun v : ℝ => v) energyCounterX energyCounterY := by
  intro k hk
  refine ⟨by simp [energyCounterY,smul_eq_mul],?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hp := energyCounter_pair n
  have hp1 := congrArg Prod.fst hp
  have hp2 := congrArg Prod.snd hp
  dsimp at hp1 hp2
  simp only [energyCounterX,energyCounterState,energyCounterY,Nat.add_sub_cancel,Nat.succ_sub_one,Nat.cast_succ,
    smul_eq_mul]
  simp only [energyCounterX] at hp1
  rw [hp1]
  ring

theorem initial_energy_counterexample :
    nagEnergy 3 (1/2) (fun u : ℝ => u^2/2) energyCounterX 0 1 = 0 ∧
    nagEnergy 3 (1/2) (fun u : ℝ => u^2/2) energyCounterX 0 2 = 3/32 := by
  norm_num [nagEnergy,nagTime,energyCounterX,energyCounterState,Real.norm_eq_abs]


theorem energyCounter_problem :
    IsConvexSmoothMinimization (fun u : ℝ => u^2/2) (fun u => u) 1 0 := by
  refine ⟨?_,?_,⟨by norm_num,?_⟩,?_⟩
  · simpa only [div_eq_mul_inv,smul_eq_mul,mul_comm] using
      ((Even.convexOn_pow (𝕜 := ℝ) (show Even 2 by decide)).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹))
  · intro u
    apply hasGradientAt_iff_hasFDerivAt.mpr
    have hd := ((hasDerivAt_id u).pow 2).div_const 2
    have hd' : HasDerivAt (fun v : ℝ => v^2/2) u u := by convert hd using 1 <;> simp [id] <;> ring
    convert hd'.hasFDerivAt using 1 <;> ext v <;> simp [innerSL_apply,real_inner_comm,mul_comm]
  · intro u v
    simp
  · intro u
    norm_num
    positivity

/-- A fully admissible problem and generated sequence refute the original
all-index energy claim, while leaving all asymptotic conclusions intact. -/
theorem all_index_energy_claim_false :
    ¬(∀ (f : ℝ → ℝ) (g : ℝ → ℝ) (L a s : ℝ) (x y : ℕ → ℝ) (z : ℝ),
      IsConvexSmoothMinimization f g L z → IsNAG a s g x y →
      3 ≤ a → 0 < s → s < 1/L → ∀ k : ℕ, 1 ≤ k →
        nagEnergy a s f x z (k+1) ≤ nagEnergy a s f x z k) := by
  intro h
  have he := h (fun u => u^2/2) (fun u => u) 1 3 (1/2)
    energyCounterX energyCounterY 0 energyCounter_problem energyCounter_generated
    (by norm_num) (by norm_num) (by norm_num) 1 le_rfl
  obtain ⟨h1,h2⟩ := initial_energy_counterexample
  norm_num at he
  rw [h1,h2] at he
  norm_num at he
end Comparative2024
