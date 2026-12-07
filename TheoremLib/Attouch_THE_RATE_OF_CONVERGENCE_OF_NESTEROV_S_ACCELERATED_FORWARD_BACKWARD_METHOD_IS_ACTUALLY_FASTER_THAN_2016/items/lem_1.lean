import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_3
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_thm_1

namespace AttouchRate

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (hyp : HypothesisH H) {alpha : ℝ}
  (run : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha) (halpha : 3 ≤ alpha)
  (xstar : H) (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))

local notation "Θ" => (fun u => hyp.psi u + (hyp.phi u : EReal))
local notation "G" => forwardBackwardResidual hyp.phi run.differentiable_phi run.proximal_mapping
local notation "Z" => zSequence run.x run.y alpha (lt_of_lt_of_le (by norm_num) halpha)
local notation "E" => lyapunovEnergy hyp run halpha xstar hxstar

private lemma objective_ne_bot (u : H) : Θ u ≠ ⊥ := by
  exact EReal.add_ne_bot_iff.mpr ⟨hyp.psi_proper.1 u, EReal.coe_ne_bot _⟩

include hxstar in
private lemma minimum_objective_lt_top : Θ xstar < ⊤ := by
  obtain ⟨u, hu⟩ := hyp.psi_proper.2
  exact (hxstar u).trans_lt (EReal.add_lt_top (ne_of_lt hu) (EReal.coe_ne_top _))

private lemma next_iterate_objective_lt_top (k : ℕ) (hk : 1 ≤ k) :
    Θ (run.x (k + 1)) < ⊤ := by
  rw [run.update k hk]
  let u := run.y k - hyp.s • gradient hyp.phi (run.y k)
  let p := run.proximal_mapping.prox u
  have hsub := run.proximal_mapping.optimality u
  rw [ERealFunction.mem_subdifferential_iff] at hsub
  obtain ⟨v, hv⟩ := hyp.psi_proper.2
  have hp : hyp.psi p < ⊤ := by
    by_contra! h
    have htop : hyp.psi p = ⊤ := top_le_iff.mp h
    have hc := hsub v
    rw [htop] at hc
    have he : (⊤ : EReal) ≤ hyp.psi v := by
      simpa only [EReal.top_add_coe, add_comm] using hc
    exact (not_le_of_gt hv) he
  exact EReal.add_lt_top hp.ne (EReal.coe_ne_top _)

private lemma energy_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ E k hk := by
  have ha : 0 ≤ alpha - 1 := by linarith
  have hw : 0 ≤ (2 * hyp.s / (alpha - 1)) * ((k : ℝ) + alpha - 2) ^ 2 := by
    have := hyp.s_pos
    positivity
  have hgap : 0 ≤ Θ (run.x k) - Θ xstar :=
    (EReal.sub_nonneg
      (Or.inr (minimum_objective_lt_top hyp xstar hxstar).ne)
      (Or.inr (objective_ne_bot hyp xstar))).mpr (hxstar (run.x k))
  unfold lyapunovEnergy minimumValue
  exact add_nonneg (mul_nonneg (EReal.coe_nonneg.mpr hw) hgap)
    (EReal.coe_nonneg.mpr (mul_nonneg ha (sq_nonneg _)))

/-- Equation (11), with the update in equation (10) supplied by item `def_3`. -/
private lemma energy_z_succ (k : ℕ) (hk : 1 ≤ k) :
    Z (k + 1) = Z k -
      (hyp.s * ((k : ℝ) + alpha - 1) / (alpha - 1)) • G (run.y k) := by
  rw [run.zSequence_eq_iterate halpha (k + 1) (by omega),
    show k + 1 - 1 = k by omega, accelerated_update_eq_residual run k hk]
  unfold zSequence
  push_cast
  simp only [add_sub_cancel_right, smul_sub, smul_smul]
  have ha : alpha - 1 ≠ 0 := by linarith
  have hy : 1 + (k : ℝ) / (alpha - 1) = ((k : ℝ) + alpha - 1) / (alpha - 1) := by
    field_simp [ha]
    <;> ring
  have hg : hyp.s + (k : ℝ) / (alpha - 1) * hyp.s =
      hyp.s * ((k : ℝ) + alpha - 1) / (alpha - 1) := by
    field_simp [ha]
    <;> ring
  calc
    _ = (1 + (k : ℝ) / (alpha - 1)) • run.y k -
        ((k : ℝ) / (alpha - 1)) • run.x k -
        (hyp.s + (k : ℝ) / (alpha - 1) * hyp.s) • G (run.y k) := by
      simp only [add_smul, one_smul]
      abel
    _ = _ := by rw [hy, hg]

/-- Identify the run's residual with the one in the descent inequality. -/
private lemma energy_residual_eq_descent_residual (y : H) :
    let prox := ProximalMapping.ofProper hyp.s_pos hyp.psi_proper hyp.psi_lsc
      (by
        intro u v t ht0 ht1
        simpa only [add_comm] using hyp.psi_convex v u t ht0 ht1)
    G y = hyp.s⁻¹ • (y - prox.prox (y - hyp.s • hyp.gradPhi y)) := by
  intro prox
  have hgrad : HasGradientAt hyp.phi (hyp.gradPhi y) y :=
    hasGradientAt_iff_hasFDerivAt.mpr (hyp.gradPhi_is_gradient y)
  let u := y - hyp.s • hyp.gradPhi y
  have heq : prox.prox u = run.proximal_mapping.prox u :=
    run.proximal_mapping.unique u _ (prox.optimality u)
  unfold forwardBackwardResidual
  rw [hgrad.gradient]
  change hyp.s⁻¹ • (y - run.proximal_mapping.prox u) = hyp.s⁻¹ • (y - prox.prox u)
  rw [heq]

include hxstar in
/-- The weighted comparison in equation (15) on the finite part of the domain. -/
private lemma energy_weighted_comparison (k : ℕ) (hk : 1 ≤ k)
    (hfinite : Θ (run.x k) < ⊤) :
    let a := alpha - 1
    let t := (k : ℝ) + a
    let g := G (run.y k)
    (Θ (run.x (k + 1))).toReal - (Θ xstar).toReal ≤
      ((k : ℝ) / t) * ((Θ (run.x k)).toReal - (Θ xstar).toReal) +
        (a / t) * inner ℝ g (Z k - xstar) - (hyp.s / 2) * ‖g‖ ^ 2 := by
  dsimp only
  let a := alpha - 1
  let t := (k : ℝ) + a
  let g := G (run.y k)
  have ha : 0 < a := by dsimp [a]; linarith
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have ht : 0 < t := add_pos_of_nonneg_of_pos hk0 ha
  have hconv (u v : H) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
      hyp.psi (r • u + (1 - r) • v) ≤
        (r : EReal) * hyp.psi u + (1 - r : EReal) * hyp.psi v := by
    simpa only [add_comm, EReal.coe_sub, EReal.coe_one] using hyp.psi_convex v u r hr0 hr1
  have hnext := EReal.coe_toReal (next_iterate_objective_lt_top hyp run k hk).ne
    (objective_ne_bot hyp (run.x (k + 1)))
  have hmin := EReal.coe_toReal (minimum_objective_lt_top hyp xstar hxstar).ne
    (objective_ne_bot hyp xstar)
  have hcur := EReal.coe_toReal hfinite.ne (objective_ne_bot hyp (run.x k))
  have hcompare (u : H) (hu : ((Θ u).toReal : EReal) = Θ u) :
      (Θ (run.x (k + 1))).toReal ≤
        (Θ u).toReal + inner ℝ g (run.y k - u) - hyp.s / 2 * ‖g‖ ^ 2 := by
    have h := forward_backward_descent_inequality hyp.psi hyp.phi hyp.gradPhi hyp.L hyp.s
      hyp.psi_proper hyp.psi_lsc (fun {u v r} => hconv u v r) hyp.phi_convex
      hyp.gradPhi_is_gradient hyp.L_pos ⟨hyp.s_pos, hyp.s_le_inv_L⟩ hyp.grad_lipschitz u (run.y k)
    change Θ (run.y k - hyp.s • _) ≤ Θ u + _ - _ at h
    rw [← energy_residual_eq_descent_residual hyp run (run.y k),
      ← accelerated_update_eq_residual run k hk, ← hnext, ← hu,
      ← EReal.coe_add, ← EReal.coe_sub] at h
    exact EReal.coe_le_coe_iff.mp h
  have hweight : (k : ℝ) / t + a / t = 1 := by rw [← add_div]; exact div_self ht.ne'
  have hvec : ((k : ℝ) / t) • (run.y k - run.x k) +
      (a / t) • (run.y k - xstar) = (a / t) • (Z k - xstar) := by
    unfold zSequence
    rw [show ((k : ℝ) + alpha - 1) / (alpha - 1) = t / a by
      congr 1
      dsimp [t, a]
      ring]
    change ((k : ℝ) / t) • (run.y k - run.x k) + (a / t) • (run.y k - xstar) =
      (a / t) • ((t / a) • run.y k - ((k : ℝ) / a) • run.x k - xstar)
    have hy : a / t * (t / a) = 1 := by field_simp [ha.ne', ht.ne']
    have hx : a / t * ((k : ℝ) / a) = (k : ℝ) / t := by field_simp [ha.ne', ht.ne']
    simp only [smul_sub, smul_smul, hy, hx, one_smul]
    calc
      _ = ((k : ℝ) / t + a / t) • run.y k -
          ((k : ℝ) / t) • run.x k - (a / t) • xstar := by
        rw [add_smul]
        abel
      _ = _ := by rw [hweight, one_smul]
  have hinner := congrArg (fun v : H => inner ℝ g v) hvec
  simp only [inner_add_right, real_inner_smul_right] at hinner
  have h₁ := mul_le_mul_of_nonneg_left (hcompare (run.x k) hcur) (div_nonneg hk0 ht.le)
  have h₂ := mul_le_mul_of_nonneg_left (hcompare xstar hmin) (div_nonneg ha.le ht.le)
  change (Θ (run.x (k + 1))).toReal - (Θ xstar).toReal ≤
    ((k : ℝ) / t) * ((Θ (run.x k)).toReal - (Θ xstar).toReal) +
      (a / t) * inner ℝ g (Z k - xstar) - hyp.s / 2 * ‖g‖ ^ 2
  have hw₁ := congrArg (fun r : ℝ => r * (Θ (run.x (k + 1))).toReal) hweight
  have hw₂ := congrArg (fun r : ℝ => r * (hyp.s / 2 * ‖g‖ ^ 2)) hweight
  have hw₃ := congrArg (fun r : ℝ => r * (Θ xstar).toReal) hweight
  dsimp only at h₁ h₂ hw₁ hw₂ hw₃ ⊢
  linarith only [h₁, h₂, hw₁, hw₂, hw₃, hinner]

/-- Equation (16) for a finite current objective. -/
private lemma energy_descent_finite (k : ℕ) (hk : 1 ≤ k)
    (hfinite : Θ (run.x k) < ⊤) :
    E (k + 1) (by omega) +
        ((2 * hyp.s * ((alpha - 3) / (alpha - 1)) * (k : ℝ) *
          ((Θ (run.x k)).toReal - (Θ xstar).toReal) : ℝ) : EReal) ≤ E k hk := by
  let a := alpha - 1
  let t := (k : ℝ) + a
  let g := G (run.y k)
  let d := (Θ (run.x k)).toReal - (Θ xstar).toReal
  let dn := (Θ (run.x (k + 1))).toReal - (Θ xstar).toReal
  let v := Z k - xstar
  have ha : 0 < a := by dsimp [a]; linarith
  have hs := hyp.s_pos
  have ht : 0 < t := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) ha
  have hmin := EReal.coe_toReal (minimum_objective_lt_top hyp xstar hxstar).ne
    (objective_ne_bot hyp xstar)
  have hcur := EReal.coe_toReal hfinite.ne (objective_ne_bot hyp (run.x k))
  have hnext := EReal.coe_toReal (next_iterate_objective_lt_top hyp run k hk).ne
    (objective_ne_bot hyp (run.x (k + 1)))
  have hd : 0 ≤ d := by
    apply sub_nonneg.mpr
    apply EReal.coe_le_coe_iff.mp
    rw [hmin, hcur]
    exact hxstar (run.x k)
  have hz : Z (k + 1) - xstar = v - (hyp.s * t / a) • g := by
    rw [energy_z_succ hyp run halpha k hk]
    have hc : (k : ℝ) + alpha - 1 = t := by dsimp [t, a]; ring
    rw [hc]
    dsimp only [v, g, a]
    abel
  have hn : ‖Z (k + 1) - xstar‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * (hyp.s * t / a) * inner ℝ g v +
        (hyp.s * t / a) ^ 2 * ‖g‖ ^ 2 := by
    rw [hz, norm_sub_sq_real, real_inner_smul_right, real_inner_comm g v, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hc : (↑(k + 1) : ℝ) + alpha - 2 = t := by push_cast; dsimp [t, a]; ring
  have hc' : (k : ℝ) + alpha - 2 = t - 1 := by dsimp [t, a]; ring
  have hcompare : dn ≤ (k : ℝ) / t * d + a / t * inner ℝ g v - hyp.s / 2 * ‖g‖ ^ 2 :=
    energy_weighted_comparison hyp run halpha xstar hxstar k hk hfinite
  have hscaled := mul_le_mul_of_nonneg_left hcompare
    (show 0 ≤ 2 * hyp.s / a * t ^ 2 by positivity)
  have hscaled' : 2 * hyp.s / a * t ^ 2 * dn ≤
      (2 * hyp.s / a) * ((k : ℝ) * t) * d +
        2 * hyp.s * t * inner ℝ g v - hyp.s ^ 2 * t ^ 2 / a * ‖g‖ ^ 2 := by
    convert hscaled using 1 <;> field_simp [ha.ne', ht.ne'] <;> ring
  have hcoeff : (t - 1) ^ 2 - (k : ℝ) * t - (alpha - 3) * (k : ℝ) =
      (alpha - 2) ^ 2 := by dsimp [t, a]; ring
  simp only [lyapunovEnergy, minimumValue]
  dsimp only at hcur hnext hmin
  rw [hc, hc', hn, ← hcur, ← hnext, ← hmin]
  simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  change 2 * hyp.s / a * t ^ 2 * dn +
      a * (‖v‖ ^ 2 - 2 * (hyp.s * t / a) * inner ℝ g v +
        (hyp.s * t / a) ^ 2 * ‖g‖ ^ 2) +
      2 * hyp.s * ((alpha - 3) / a) * (k : ℝ) * d ≤
    2 * hyp.s / a * (t - 1) ^ 2 * d + a * ‖v‖ ^ 2
  have hcancel : a * (‖v‖ ^ 2 - 2 * (hyp.s * t / a) * inner ℝ g v +
      (hyp.s * t / a) ^ 2 * ‖g‖ ^ 2) =
      a * ‖v‖ ^ 2 - 2 * hyp.s * t * inner ℝ g v + hyp.s ^ 2 * t ^ 2 / a * ‖g‖ ^ 2 := by
    field_simp [ha.ne']
  rw [hcancel]
  calc
    _ ≤ (2 * hyp.s / a * ((k : ℝ) * t) * d +
          2 * hyp.s * t * inner ℝ g v - hyp.s ^ 2 * t ^ 2 / a * ‖g‖ ^ 2) +
          (a * ‖v‖ ^ 2 - 2 * hyp.s * t * inner ℝ g v + hyp.s ^ 2 * t ^ 2 / a * ‖g‖ ^ 2) +
          2 * hyp.s * ((alpha - 3) / a) * (k : ℝ) * d :=
      add_le_add (add_le_add hscaled' (le_refl _)) (le_refl _)
    _ = 2 * hyp.s / a * ((k : ℝ) * t + (alpha - 3) * (k : ℝ)) * d + a * ‖v‖ ^ 2 := by
      ring
    _ ≤ _ := by
      have hcoefle : (k : ℝ) * t + (alpha - 3) * (k : ℝ) ≤ (t - 1) ^ 2 := by
        linarith only [hcoeff, sq_nonneg (alpha - 2)]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoefle (by positivity)) hd)
        (le_refl _)

/-- Fact 1: the extended-real Lyapunov energy decreases from index 1 and has a finite limit. -/
theorem energy_nonincreasing_and_converges :
    (∀ (k : ℕ) (hk : 1 ≤ k), E (k + 1) (by omega) ≤ E k hk) ∧
      ∃ l : ℝ, Filter.Tendsto (fun n : ℕ => E (n + 1) (by omega))
        Filter.atTop (nhds (l : EReal)) := by
  have hmin := EReal.coe_toReal (minimum_objective_lt_top hyp xstar hxstar).ne
    (objective_ne_bot hyp xstar)
  have ha : 0 < alpha - 1 := by linarith
  have hs := hyp.s_pos
  have hstep (k : ℕ) (hk : 1 ≤ k) : E (k + 1) (by omega) ≤ E k hk := by
    by_cases hfinite : Θ (run.x k) < ⊤
    · have hgap : 0 ≤ (Θ (run.x k)).toReal - (Θ xstar).toReal := by
        apply sub_nonneg.mpr
        apply EReal.coe_le_coe_iff.mp
        rw [hmin, EReal.coe_toReal hfinite.ne (objective_ne_bot hyp _)]
        exact hxstar (run.x k)
      have hα : 0 ≤ alpha - 3 := by linarith
      refine le_trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr ?_))
        (energy_descent_finite hyp run halpha xstar hxstar k hk hfinite)
      positivity
    · have htop : Θ (run.x k) = ⊤ := top_le_iff.mp (not_lt.mp hfinite)
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk' : 0 < (k : ℝ) + alpha - 2 := by linarith
      have hw : 0 < (2 * hyp.s / (alpha - 1)) * ((k : ℝ) + alpha - 2) ^ 2 := by positivity
      simp only [lyapunovEnergy, minimumValue]
      dsimp only at htop hmin
      rw [htop, ← hmin, EReal.top_sub_coe,
        EReal.mul_top_of_pos (EReal.coe_pos.mpr hw), EReal.top_add_coe]
      exact le_top
  refine ⟨hstep, ?_⟩
  let f : ℕ → EReal := fun n => E (n + 1) (by omega)
  have hanti : Antitone f := antitone_nat_of_succ_le (fun n => hstep (n + 1) (by omega))
  have hinf0 : 0 ≤ ⨅ n, f n := le_iInf (fun n => energy_nonneg hyp run halpha xstar hxstar _ _)
  have hinftop : (⨅ n, f n) < ⊤ := by
    refine (iInf_le f 1).trans_lt ?_
    have htwo := EReal.coe_toReal (next_iterate_objective_lt_top hyp run 1 (by omega)).ne
      (objective_ne_bot hyp (run.x (1 + 1)))
    change E (1 + 1) (by omega) < ⊤
    simp only [lyapunovEnergy, minimumValue]
    dsimp only at htwo hmin
    rw [← htwo, ← hmin, ← EReal.coe_sub,
      ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_lt_top _
  refine ⟨(⨅ n, f n).toReal, ?_⟩
  rw [EReal.coe_toReal hinftop.ne (ne_of_gt (EReal.bot_lt_coe 0 |>.trans_le hinf0))]
  exact tendsto_atTop_iInf hanti

end

end AttouchRate
